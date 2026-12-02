import LimitTheorems.BrownianMotion
import LimitTheorems.WeakConvergenceC01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import LimitTheorems.MartingaleFCLT
import EMFErgodicStationary.MDS
import EMFAsymptotics.MaxBound
import EMFAsymptotics.StochasticOrder
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.LLN
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.Ergodic
import EMFErgodicStationary.ErgodicTheorem
import EMFErgodicStationary.LinearProcess
import EMFErgodicStationary.CovarianceStationary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecificLimits.Basic
import EMFErgodicStationary.LinearCLT
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HAYFiniteSampleOLS.Partitioned
import EMFMatrixAlgebra.Partitioned
import EMFAsymptotics.Slutsky
import Mathlib.Analysis.Matrix.MeasurableSpace
import EMFErgodicStationary.GordinAR1
import EMFErgodicStationary.Gordin
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Wiener process and its demeaned and detrended versions

Hayashi, *Econometrics*, §9.2, pp. 567–570: Definition 9.3 (the standard Wiener process), the
demeaned standard Wiener process (9.2.15) and the detrended standard Wiener process (9.2.17).

A standard Wiener process is the identity on the path space `C([0,1], ℝ)` under Meyn–Tweedie's
`wienerMeasure` (DynamicProgramming `LimitTheorems`): its properties (1)–(3) of Definition 9.3 are
`brownian_zero`, `indepFun_brownian_increment`, `gaussSeq_map_brownian_sub` and
`continuous_brownian` there; here they are restated for the identity process
(`def_9_3_zero`, `def_9_3_increment`, `def_9_3_one`).

The functionals of a path `f` used in Proposition 9.2 are defined through the extension
`pathExt f` of `f` to `ℝ` (constant outside `[0,1]`) and interval integrals over `[0,1]`:
`wInt f = ∫₀¹ f`, `wLinInt f = ∫₀¹ r f(r) dr`, `wSqInt f = ∫₀¹ f²`. All are continuous on the
path space (`continuous_wInt`, `continuous_wLinInt`, `continuous_wSqInt`).

* (9.2.15): `demeanPath f = f − ∫₀¹ f`; `wSqInt_demeanPath` gives `∫(W^μ)² = ∫W² − (∫W)²`.
* (9.2.17): `detrendA f = ∫₀¹ (4 − 6s) f(s) ds`, `detrendD f = ∫₀¹ (−6 + 12s) f(s) ds`
  (`detrendA_eq`, `detrendD_eq`), `detrendPath f = f − a − d·r`. The book says `a`, `d` are the
  limits of the OLS coefficients; here they are shown to be the `L²[0,1]` projection
  coefficients of `f` on `(1, r)` (`wInt_detrendPath`, `wLinInt_detrendPath`: the residual is
  orthogonal to `1` and `r`), and `∫(W^τ)² = ∫W² − a∫W − d∫rW` (`wSqInt_detrendPath`).
* The denominators of the Dickey–Fuller limits are almost surely positive:
  `wienerMeasure_wSqInt_eq_zero`, `wienerMeasure_wSqInt_demeanPath_eq_zero`,
  `wienerMeasure_wSqInt_detrendPath_eq_zero`.
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems
open scoped NNReal

/-- A path `f ∈ C([0,1], ℝ)` extended to `ℝ`, constant outside `[0,1]`. -/
noncomputable def pathExt (f : C(unitInterval, ℝ)) (r : ℝ) : ℝ :=
  Set.IccExtend zero_le_one f r

/-- On `[0,1]` the extension is the path. -/
theorem pathExt_coe (f : C(unitInterval, ℝ)) (t : unitInterval) : pathExt f t = f t := by
  simp only [pathExt, Set.IccExtend_val]

/-- `pathExt` is jointly continuous in the path and the time. -/
theorem continuous_pathExt_uncurry :
    Continuous fun p : C(unitInterval, ℝ) × ℝ => pathExt p.1 p.2 := by
  unfold pathExt
  exact Continuous.IccExtend (f := fun p : C(unitInterval, ℝ) × ℝ => (p.1 : unitInterval → ℝ))
    (continuous_eval.comp (continuous_fst.prodMap continuous_id)) continuous_snd

/-- Each extended path is continuous. -/
theorem continuous_pathExt (f : C(unitInterval, ℝ)) : Continuous (pathExt f) :=
  continuous_pathExt_uncurry.comp (continuous_const.prodMk continuous_id)

/-- The extended path is bounded by the sup norm. -/
theorem abs_pathExt_le (f : C(unitInterval, ℝ)) (r : ℝ) : |pathExt f r| ≤ ‖f‖ := by
  unfold pathExt
  rw [Set.IccExtend_apply]
  exact (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)

/-- The extension is linear: subtraction. -/
theorem pathExt_sub (f g : C(unitInterval, ℝ)) (r : ℝ) :
    pathExt (f - g) r = pathExt f r - pathExt g r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.sub_apply]

/-- The extension is linear: scalar multiples. -/
theorem pathExt_smul (c : ℝ) (f : C(unitInterval, ℝ)) (r : ℝ) :
    pathExt (c • f) r = c * pathExt f r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- `∫₀¹ W(r) dr`. -/
noncomputable def wInt (f : C(unitInterval, ℝ)) : ℝ := ∫ r in (0 : ℝ)..1, pathExt f r

/-- `∫₀¹ r W(r) dr`. -/
noncomputable def wLinInt (f : C(unitInterval, ℝ)) : ℝ := ∫ r in (0 : ℝ)..1, r * pathExt f r

/-- `∫₀¹ W(r)² dr`. -/
noncomputable def wSqInt (f : C(unitInterval, ℝ)) : ℝ := ∫ r in (0 : ℝ)..1, pathExt f r ^ 2

/-- `f ↦ ∫₀¹ f` is continuous on the path space. -/
theorem continuous_wInt : Continuous wInt :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f r => pathExt f r) continuous_pathExt_uncurry 0 1

/-- `f ↦ ∫₀¹ r f(r) dr` is continuous on the path space. -/
theorem continuous_wLinInt : Continuous wLinInt :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f r => r * pathExt f r)
    (continuous_snd.mul continuous_pathExt_uncurry) 0 1

/-- `f ↦ ∫₀¹ f²` is continuous on the path space. -/
theorem continuous_wSqInt : Continuous wSqInt :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f r => pathExt f r ^ 2) (by
      have h := continuous_pathExt_uncurry
      have h2 : Continuous fun p : C(unitInterval, ℝ) × ℝ => pathExt p.1 p.2 ^ 2 := by fun_prop
      exact h2) 0 1

/-! ### Integral algebra for a continuous function on `[0,1]` -/

/-- `∫₀¹ (g − a − d r) = ∫ g − a − d/2`. -/
theorem wiener_integral_lin {g : ℝ → ℝ} (hg : Continuous g) (a d : ℝ) :
    ∫ r in (0 : ℝ)..1, (g r - a - d * r) = (∫ r in (0 : ℝ)..1, g r) - a - d / 2 := by
  rw [intervalIntegral.integral_sub (f := fun r => g r - a) (g := fun r => d * r)
      ((hg.sub continuous_const).intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := g) (g := fun _ => a) (hg.intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- `∫₀¹ r (g − a − d r) = ∫ r g − a/2 − d/3`. -/
theorem wiener_integral_r_lin {g : ℝ → ℝ} (hg : Continuous g) (a d : ℝ) :
    ∫ r in (0 : ℝ)..1, r * (g r - a - d * r) =
      (∫ r in (0 : ℝ)..1, r * g r) - a / 2 - d / 3 := by
  have e : (fun r : ℝ => r * (g r - a - d * r)) =
      fun r => (r * g r - a * r) - d * r ^ 2 := by
    funext r; ring
  rw [e, intervalIntegral.integral_sub (f := fun r => r * g r - a * r) (g := fun r => d * r ^ 2)
      (((continuous_id.mul hg).sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun r => r * g r) (g := fun r => a * r)
      ((continuous_id.mul hg).intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- `∫₀¹ (g − a − d r)² = ∫g² − 2a∫g − 2d∫rg + a² + ad + d²/3`. -/
theorem wiener_integral_sq {g : ℝ → ℝ} (hg : Continuous g) (a d : ℝ) :
    ∫ r in (0 : ℝ)..1, (g r - a - d * r) ^ 2 =
      (∫ r in (0 : ℝ)..1, g r ^ 2) - 2 * a * (∫ r in (0 : ℝ)..1, g r)
        - 2 * d * (∫ r in (0 : ℝ)..1, r * g r) + a ^ 2 + a * d + d ^ 2 / 3 := by
  have e : (fun r : ℝ => (g r - a - d * r) ^ 2) =
      fun r => ((g r ^ 2 - 2 * a * g r) - 2 * d * (r * g r)) +
        ((a ^ 2 + 2 * a * d * r) + d ^ 2 * r ^ 2) := by
    funext r; ring
  have h1 : Continuous fun r => g r ^ 2 := hg.pow 2
  have h2 : Continuous fun r => r * g r := continuous_id.mul hg
  rw [e, intervalIntegral.integral_add
      (f := fun r => g r ^ 2 - 2 * a * g r - 2 * d * (r * g r))
      (g := fun r => a ^ 2 + 2 * a * d * r + d ^ 2 * r ^ 2)
      (((h1.sub (continuous_const.mul hg)).sub (continuous_const.mul h2)).intervalIntegrable _ _)
      (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun r => g r ^ 2 - 2 * a * g r)
      (g := fun r => 2 * d * (r * g r))
      ((h1.sub (continuous_const.mul hg)).intervalIntegrable _ _)
      ((continuous_const.mul h2).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun r => g r ^ 2) (g := fun r => 2 * a * g r)
      (h1.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun r => a ^ 2 + 2 * a * d * r)
      (g := fun r => d ^ 2 * r ^ 2)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun _ => a ^ 2) (g := fun r => 2 * a * d * r)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, integral_pow]
  simp only [smul_eq_mul]
  ring

/-! ### Demeaned and detrended Wiener processes -/

/-- The path `r ↦ r` on `[0,1]`. -/
def idPath : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The extension of `idPath` is the identity on `[0,1]`. -/
theorem pathExt_idPath {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : pathExt idPath r = r := by
  simp only [pathExt, Set.IccExtend_of_mem _ _ hr]
  rfl

/-- Hayashi, (9.2.15), p. 568: the demeaned standard Wiener process
`W^μ(r) = W(r) − ∫₀¹ W(s) ds`. -/
noncomputable def demeanPath (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - ContinuousMap.const unitInterval (wInt f)

/-- Hayashi, (9.2.17), p. 570: the coefficient `a = ∫₀¹ (4 − 6s) W(s) ds`, written as
`4∫W − 6∫sW` (`detrendA_eq`). -/
noncomputable def detrendA (f : C(unitInterval, ℝ)) : ℝ := 4 * wInt f - 6 * wLinInt f

/-- Hayashi, (9.2.17), p. 570: the coefficient `d = ∫₀¹ (−6 + 12s) W(s) ds`, written as
`−6∫W + 12∫sW` (`detrendD_eq`). -/
noncomputable def detrendD (f : C(unitInterval, ℝ)) : ℝ := -6 * wInt f + 12 * wLinInt f

/-- Hayashi, (9.2.17), p. 570: the detrended standard Wiener process
`W^τ(r) = W(r) − a − d·r`. -/
noncomputable def detrendPath (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - ContinuousMap.const unitInterval (detrendA f) - detrendD f • idPath

/-- Hayashi, (9.2.17), p. 570: `a = ∫₀¹ (4 − 6s) W(s) ds`. -/
theorem detrendA_eq (f : C(unitInterval, ℝ)) :
    detrendA f = ∫ s in (0 : ℝ)..1, (4 - 6 * s) * pathExt f s := by
  have hg := continuous_pathExt f
  have e : (fun s : ℝ => (4 - 6 * s) * pathExt f s) =
      fun s => 4 * pathExt f s - 6 * (s * pathExt f s) := by
    funext s; ring
  rw [e, intervalIntegral.integral_sub (f := fun s => 4 * pathExt f s)
    (g := fun s => 6 * (s * pathExt f s)) ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.mul hg)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- Hayashi, (9.2.17), p. 570: `d = ∫₀¹ (−6 + 12s) W(s) ds`. -/
theorem detrendD_eq (f : C(unitInterval, ℝ)) :
    detrendD f = ∫ s in (0 : ℝ)..1, (-6 + 12 * s) * pathExt f s := by
  have hg := continuous_pathExt f
  have e : (fun s : ℝ => (-6 + 12 * s) * pathExt f s) =
      fun s => -6 * pathExt f s + 12 * (s * pathExt f s) := by
    funext s; ring
  rw [e, intervalIntegral.integral_add (f := fun s => -6 * pathExt f s)
    (g := fun s => 12 * (s * pathExt f s)) ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.mul hg)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- On `[0,1]` the demeaned path is `f − ∫ f`. -/
theorem pathExt_demeanPath (f : C(unitInterval, ℝ)) (r : ℝ) :
    pathExt (demeanPath f) r = pathExt f r - wInt f := by
  simp only [demeanPath, pathExt, Set.IccExtend_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply]

/-- On `[0,1]` the detrended path is `f − a − d r`. -/
theorem pathExt_detrendPath (f : C(unitInterval, ℝ)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    pathExt (detrendPath f) r = pathExt f r - detrendA f - detrendD f * r := by
  rw [detrendPath, pathExt_sub, pathExt_sub, pathExt_smul, pathExt_idPath hr]
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.const_apply]

/-- The integrals over `[0,1]` only see `[0,1]`. -/
theorem wiener_integral_congr {g h : ℝ → ℝ} (hgh : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r = h r) :
    ∫ r in (0 : ℝ)..1, g r = ∫ r in (0 : ℝ)..1, h r :=
  intervalIntegral.integral_congr fun r hr => by
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact hgh r hr

/-- The demeaned path has mean zero: `∫₀¹ W^μ = 0`. -/
theorem wInt_demeanPath (f : C(unitInterval, ℝ)) : wInt (demeanPath f) = 0 := by
  have h := wiener_integral_lin (continuous_pathExt f) (wInt f) 0
  simp only [zero_mul, sub_zero, zero_div] at h
  unfold wInt
  simp only [pathExt_demeanPath]
  rw [h]
  unfold wInt
  ring

/-- `∫₀¹ (W^μ)² = ∫₀¹ W² − (∫₀¹ W)²`. -/
theorem wSqInt_demeanPath (f : C(unitInterval, ℝ)) :
    wSqInt (demeanPath f) = wSqInt f - wInt f ^ 2 := by
  have h := wiener_integral_sq (continuous_pathExt f) (wInt f) 0
  simp only [zero_mul, sub_zero, mul_zero, add_zero, zero_pow two_ne_zero, zero_div] at h
  unfold wSqInt
  simp only [pathExt_demeanPath]
  rw [h]
  unfold wInt
  ring

/-- The detrended path is orthogonal to the constant: `∫₀¹ W^τ = 0` (the OLS normal equation
for the intercept). -/
theorem wInt_detrendPath (f : C(unitInterval, ℝ)) : wInt (detrendPath f) = 0 := by
  unfold wInt
  rw [wiener_integral_congr (h := fun r => pathExt f r - detrendA f - detrendD f * r)
    fun r hr => pathExt_detrendPath f hr, wiener_integral_lin (continuous_pathExt f)]
  unfold detrendA detrendD wInt
  ring

/-- The detrended path is orthogonal to the trend: `∫₀¹ r W^τ(r) dr = 0` (the OLS normal equation
for the time coefficient). -/
theorem wLinInt_detrendPath (f : C(unitInterval, ℝ)) : wLinInt (detrendPath f) = 0 := by
  unfold wLinInt
  rw [wiener_integral_congr (h := fun r => r * (pathExt f r - detrendA f - detrendD f * r))
    fun r hr => by rw [pathExt_detrendPath f hr], wiener_integral_r_lin (continuous_pathExt f)]
  unfold detrendA detrendD wLinInt wInt
  ring

/-- `∫₀¹ (W^τ)² = ∫₀¹ W² − a ∫₀¹ W − d ∫₀¹ r W(r) dr`. -/
theorem wSqInt_detrendPath (f : C(unitInterval, ℝ)) :
    wSqInt (detrendPath f) = wSqInt f - detrendA f * wInt f - detrendD f * wLinInt f := by
  unfold wSqInt
  rw [wiener_integral_congr (h := fun r => (pathExt f r - detrendA f - detrendD f * r) ^ 2)
    fun r hr => by rw [pathExt_detrendPath f hr], wiener_integral_sq (continuous_pathExt f)]
  unfold detrendA detrendD wLinInt wInt
  ring

/-- `∫₀¹ W = a + d/2`: the fitted line passes through the mean. -/
theorem wInt_eq_detrendA_add (f : C(unitInterval, ℝ)) :
    wInt f = detrendA f + detrendD f / 2 := by
  unfold detrendA detrendD
  ring

/-- The values of `W^μ` at the endpoints. -/
theorem demeanPath_apply (f : C(unitInterval, ℝ)) (t : unitInterval) :
    demeanPath f t = f t - wInt f := rfl

/-- The values of `W^τ`. -/
theorem detrendPath_apply (f : C(unitInterval, ℝ)) (t : unitInterval) :
    detrendPath f t = f t - detrendA f - detrendD f * t := rfl

/-! ### Definition 9.3 for the identity process under Wiener measure -/

variable [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]

/-- Hayashi, **Definition 9.3 (1)** (p. 567): `W(0) = 0` almost surely under Wiener measure. -/
theorem def_9_3_zero : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 0 = 0 := by
  have h := wienerMeasure_map_eval (0 : unitInterval)
  simp only [Set.Icc.coe_zero, Real.toNNReal_zero, gaussianReal_zero_var] at h
  have hm : Measurable fun f : C(unitInterval, ℝ) => f 0 := (continuous_eval_const 0).measurable
  have hS : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  rw [ae_iff]
  have := Measure.map_apply hm hS (μ := wienerMeasure)
  rw [h, Measure.dirac_apply' _ hS] at this
  simp only [Set.indicator_of_notMem (show (0 : ℝ) ∉ {x : ℝ | x ≠ 0} by simp)] at this
  simpa [Set.preimage] using this.symm

/-- Hayashi, **Definition 9.3 (2)** (p. 567): `W(s) − W(t) ~ N(0, s − t)` for `t ≤ s`, and in
particular `W(1) ~ N(0, 1)`. -/
theorem def_9_3_increment (s t : unitInterval) :
    wienerMeasure.map (fun f : C(unitInterval, ℝ) => f s - f t) =
      gaussianReal 0 (|(s : ℝ) - t|).toNNReal := by
  have h := wienerMeasure_fidiLin ![s, t] ![1, -1]
  have hf : fidiLin ![s, t] ![1, -1] = fun f : C(unitInterval, ℝ) => f s - f t := by
    funext f; simp [fidiLin_apply, Fin.sum_univ_two]; ring
  rw [hf] at h
  rw [h]
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases le_total (s : ℝ) t with hst | hst
  · rw [min_eq_left hst, min_eq_right hst, abs_of_nonpos (by linarith), min_self, min_self]
    ring
  · rw [min_eq_right hst, min_eq_left hst, abs_of_nonneg (by linarith), min_self, min_self]
    ring

/-- Hayashi, **Definition 9.3 (2)** (p. 567): `W(1) ~ N(0, 1)`. -/
theorem def_9_3_one :
    wienerMeasure.map (fun f : C(unitInterval, ℝ) => f 1) = gaussianReal 0 1 :=
  wienerMeasure_map_eval_one

omit [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] in
/-- Hayashi, **Definition 9.3 (3)** (p. 567): the paths of the Lévy–Ciesielski Brownian motion,
whose law is `wienerMeasure`, are continuous (here every path). -/
theorem def_9_3_continuous (ω : ℕ → ℝ) : Continuous fun t => brownian t ω :=
  continuous_brownian ω

/-- `W(1) = 0` has probability zero. -/
theorem wienerMeasure_eval_one_eq_zero :
    (wienerMeasure : Measure C(unitInterval, ℝ)) {f | f 1 = 0} = 0 := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f 1 := (continuous_eval_const 1).measurable
  have h := Measure.map_apply hm (measurableSet_singleton (0 : ℝ)) (μ := wienerMeasure)
  rw [def_9_3_one] at h
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_singleton] at h
  exact h.symm

omit [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] in
/-- If `∫₀¹ g² = 0` for a continuous `g` then `g = 0` on `[0,1]`. -/
theorem wiener_eq_zero_of_integral_sq {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∫ r in (0 : ℝ)..1, g r ^ 2 = 0) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : g c = 0 := by
  by_contra hne
  have hpos : 0 < ∫ r in (0 : ℝ)..1, g r ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one (hg.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ⟨c, hc, by positivity⟩
  linarith

/-- The denominator of `DF_ρ`, `DF_t` is almost surely positive: `∫₀¹ W² = 0` has probability
zero. -/
theorem wienerMeasure_wSqInt_eq_zero :
    (wienerMeasure : Measure C(unitInterval, ℝ)) {f | wSqInt f = 0} = 0 := by
  refine measure_mono_null (fun f hf => ?_) wienerMeasure_eval_one_eq_zero
  have h := wiener_eq_zero_of_integral_sq (continuous_pathExt f) hf
    (c := 1) ⟨zero_le_one, le_rfl⟩
  have e := pathExt_coe f 1
  simp only [Set.Icc.coe_one] at e
  rw [e] at h
  exact h

/-- The denominator of `DF^μ_ρ`, `DF^μ_t` is almost surely positive: `∫₀¹ (W^μ)² = 0` has
probability zero. -/
theorem wienerMeasure_wSqInt_demeanPath_eq_zero :
    (wienerMeasure : Measure C(unitInterval, ℝ)) {f | wSqInt (demeanPath f) = 0} = 0 := by
  have h0 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 0 = 0 := def_9_3_zero
  rw [ae_iff] at h0
  refine measure_mono_null (fun f hf => ?_)
    (measure_union_null wienerMeasure_eval_one_eq_zero h0)
  by_cases hf0 : f 0 = 0
  · left
    have h1 := wiener_eq_zero_of_integral_sq (continuous_pathExt (demeanPath f)) hf
      (c := 1) ⟨zero_le_one, le_rfl⟩
    have h2 := wiener_eq_zero_of_integral_sq (continuous_pathExt (demeanPath f)) hf
      (c := 0) ⟨le_rfl, zero_le_one⟩
    have e1 := pathExt_coe (demeanPath f) 1
    have e2 := pathExt_coe (demeanPath f) 0
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at e1 e2
    rw [e1, demeanPath_apply] at h1
    rw [e2, demeanPath_apply, hf0] at h2
    change f 1 = 0
    linarith
  · right
    exact hf0

/-- The value `W(1/2) − W(1)/2` is `N(0, 1/4)` under Wiener measure. -/
theorem wienerMeasure_map_half_sub :
    wienerMeasure.map (fun f : C(unitInterval, ℝ) => f ⟨1 / 2, by norm_num, by norm_num⟩ -
      f 1 / 2) = gaussianReal 0 (1 / 4 : ℝ).toNNReal := by
  have h := wienerMeasure_fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -1 / 2]
  have hf : fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -1 / 2] =
      fun f : C(unitInterval, ℝ) => f ⟨1 / 2, by norm_num, by norm_num⟩ - f 1 / 2 := by
    funext f; simp [fidiLin_apply, Fin.sum_univ_two]; ring
  rw [hf] at h
  rw [h]
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.Icc.coe_one]
  norm_num

/-- The denominator of `DF^τ_ρ`, `DF^τ_t` is almost surely positive: `∫₀¹ (W^τ)² = 0` has
probability zero (on that event `W` is affine, so `W(1/2) = (W(0) + W(1))/2`). -/
theorem wienerMeasure_wSqInt_detrendPath_eq_zero :
    (wienerMeasure : Measure C(unitInterval, ℝ)) {f | wSqInt (detrendPath f) = 0} = 0 := by
  have h0 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 0 = 0 := def_9_3_zero
  rw [ae_iff] at h0
  have hm : Measurable fun f : C(unitInterval, ℝ) =>
      f ⟨1 / 2, by norm_num, by norm_num⟩ - f 1 / 2 :=
    ((continuous_eval_const _).sub ((continuous_eval_const _).div_const _)).measurable
  have hh := Measure.map_apply hm (measurableSet_singleton (0 : ℝ)) (μ := wienerMeasure)
  rw [wienerMeasure_map_half_sub] at hh
  have : NullSingletonClass (gaussianReal 0 (1 / 4 : ℝ).toNNReal) :=
    nullSingletonClass_gaussianReal (by norm_num)
  rw [measure_singleton] at hh
  refine measure_mono_null (fun f hf => ?_) (measure_union_null hh.symm h0)
  by_cases hf0 : f 0 = 0
  · left
    have hc : ∀ c ∈ Set.Icc (0 : ℝ) 1, pathExt (detrendPath f) c = 0 := fun c hc =>
      wiener_eq_zero_of_integral_sq (continuous_pathExt (detrendPath f)) hf hc
    have k0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have k1 := hc 1 ⟨zero_le_one, le_rfl⟩
    have kh := hc (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [pathExt_detrendPath f ⟨le_rfl, zero_le_one⟩] at k0
    rw [pathExt_detrendPath f ⟨zero_le_one, le_rfl⟩] at k1
    rw [pathExt_detrendPath f ⟨by norm_num, by norm_num⟩] at kh
    have e0 := pathExt_coe f 0
    have e1 := pathExt_coe f 1
    have eh := pathExt_coe f ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at e0 e1 eh
    rw [e0, hf0] at k0
    rw [e1] at k1
    rw [eh] at kh
    change f ⟨1 / 2, by norm_num, by norm_num⟩ - f 1 / 2 = 0
    linarith
  · right
    exact hf0

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The functional CLT and the partial-sum process

Hayashi, *Econometrics*, §9.2, pp. 567–572 ("the FCLT", Figure 9.2, and the proof of
Proposition 9.2 that the book cites to Stock 1994).

The partial-sum process of a sample `ξ_0, …, ξ_T` is the polygonal path through
`(k/T, ξ_k/√T)`, `polygonal T (ξ/√T)` (Meyn–Tweedie's `polygonal`, DynamicProgramming
`LimitTheorems`). The results:

* `psum_riemann_bound`, `psum_polygonal_near`, `psum_abs_le_norm`: deterministic Riemann-sum
  bounds; for a polygonal path `f` through `s_0, …, s_T` the sample moments
  `(1/T) Σ_{k<T} s_k`, `(1/T) Σ (k/T) s_k`, `(1/T) Σ s_k²` differ from `∫₀¹ f`, `∫₀¹ r f`,
  `∫₀¹ f²` by at most `D`, `D + ‖f‖/T`, `2‖f‖ D` with `D = (1/T) Σ_{k<T} |s_{k+1} − s_k|`
  (`psum_wInt_sub`, `psum_wLinInt_sub`, `psum_wSqInt_sub`), and `D² ≤ (1/T) · (1/T) Σ Δs_k²`
  by Cauchy–Schwarz (`psum_sum_abs_sq_le`).
* `fclt_iid` (Donsker's theorem, "the FCLT" of p. 568): for an i.i.d. sequence with mean zero
  and variance `σ² > 0`, `polygonal T (S/(σ√T)) ⇒ W`, a corollary of Meyn–Tweedie's
  `theorem_D_6_4_identDistrib` with the natural filtration (F5's `mds_homoskedastic_of_iid`).
* `fclt_I1`: an I(1) sample `ξ_k = Y + c Σ_{i<k} e_i + R_k` with i.i.d. `e`, any initial value
  `Y` and a remainder with `max_{k ≤ T} |R_k| = o_p(√T)` has `polygonal T (ξ/√T) ⇒ cσ W`.
  The Beveridge–Nelson decomposition (module `BeveridgeNelson`) puts every linear I(1) process
  in this form.
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

/-! ### Riemann sums of polygonal paths -/

/-- A Riemann-sum bound: if `|φ(r) − c_k| ≤ B_k` on `[k/T, (k+1)/T]` for each `k < T`, then
`|∫₀¹ φ − (1/T) Σ_{k<T} c_k| ≤ (1/T) Σ_{k<T} B_k`. -/
theorem psum_riemann_bound {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℕ} (hT : 0 < T)
    (c B : ℕ → ℝ)
    (h : ∀ k < T, ∀ r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T), |φ r - c k| ≤ B k) :
    |(∫ r in (0 : ℝ)..1, φ r) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, c k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, B k := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set a : ℕ → ℝ := fun k => (k : ℝ) / T with ha
  have hsum : ∑ k ∈ Finset.range T, ∫ r in a k..a (k + 1), φ r = ∫ r in a 0..a T, φ r :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hφ.intervalIntegrable _ _
  have ha0 : a 0 = 0 := by simp [ha]
  have haT : a T = 1 := by simp only [ha]; exact div_self hTpos.ne'
  rw [ha0, haT] at hsum
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  have hlen : a (k + 1) - a k = 1 / T := by
    simp only [ha]; push_cast; field_simp; ring
  have hle : a k ≤ a (k + 1) := by linarith [show (0 : ℝ) < 1 / T by positivity]
  have e : (1 / (T : ℝ)) * c k = ∫ _ in a k..a (k + 1), c k := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  rw [e, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
    (f := fun r => φ r - c k) (C := B k) fun r hr => by
      rw [Set.uIoc_of_le hle] at hr
      rw [Real.norm_eq_abs]
      refine h k hk' r ⟨hr.1.le, ?_⟩
      have := hr.2
      simp only [ha] at this
      push_cast at this
      exact this
  rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.2 hTpos)] at hb
  calc _ ≤ B k * (1 / T) := hb
    _ = 1 / T * B k := by ring

/-- On the cell `[k/T, (k+1)/T]` the polygonal path is within `|s_{k+1} − s_k|` of `s_k`. -/
theorem psum_polygonal_near {T k : ℕ} (hk : k < T) (s : ℕ → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T)) :
    |pathExt (polygonal T s) r - s k| ≤ |s (k + 1) - s k| := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hkT : (k : ℝ) + 1 ≤ T := by exact_mod_cast hk
  have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
  have hr1 : r ≤ 1 := hr.2.trans (by rw [div_le_one hTpos]; exact hkT)
  have hmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1⟩
  set t : unitInterval := ⟨r, hmem⟩ with ht
  have hext : pathExt (polygonal T s) r = polygonal T s t := by
    simp only [pathExt, Set.IccExtend_of_mem _ _ hmem]
    rfl
  rw [hext]
  have hlo : (k : ℝ) ≤ T * r := by
    have := hr.1; rw [div_le_iff₀ hTpos] at this; linarith
  have hhi : (T : ℝ) * r ≤ k + 1 := by
    have := hr.2; rw [le_div_iff₀ hTpos] at this; linarith
  rcases hhi.lt_or_eq with hlt | heq
  · have hfl : ⌊(T : ℝ) * t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨hlo, hlt⟩
    have hb := polygonal_mem_between T s t
    rw [hfl] at hb
    rcases le_total (s k) (s (k + 1)) with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1] at hb
      rw [abs_of_nonneg (by linarith [hb.1]), abs_of_nonneg (by linarith)]
      linarith [hb.2]
    · rw [min_eq_right h1, max_eq_left h1] at hb
      rw [abs_of_nonpos (by linarith [hb.2]), abs_of_nonpos (by linarith)]
      linarith [hb.1]
  · have hv : polygonal T s t = s (k + 1) :=
      polygonal_apply_of_mul_eq s t (by push_cast; exact heq)
    rw [hv]

/-- Grid values are bounded by the sup norm of the polygonal path. -/
theorem psum_abs_le_norm {T k : ℕ} (hk : k ≤ T) (s : ℕ → ℝ) : |s k| ≤ ‖polygonal T s‖ := by
  rw [← polygonal_grid s hk, ← Real.norm_eq_abs]
  exact (polygonal T s).norm_coe_le_norm _

/-- `|∫₀¹ f − (1/T) Σ_{k<T} s_k| ≤ (1/T) Σ_{k<T} |s_{k+1} − s_k|` for `f = polygonal T s`. -/
theorem psum_wInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, s k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| :=
  psum_riemann_bound (continuous_pathExt _) hT s _
    fun _k hk _r hr => psum_polygonal_near hk s hr

/-- `|∫₀¹ r f(r) dr − (1/T) Σ_{k<T} (k/T) s_k| ≤ (1/T) Σ_{k<T} |s_{k+1} − s_k| + ‖f‖/T`. -/
theorem psum_wLinInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wLinInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ((k : ℝ) / T) * s k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| +
        ‖polygonal T s‖ / T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h := psum_riemann_bound (φ := fun r => r * pathExt (polygonal T s) r)
    (continuous_id.mul (continuous_pathExt _)) hT (fun k => ((k : ℝ) / T) * s k)
    (fun k => |s (k + 1) - s k| + ‖polygonal T s‖ / T) fun k hk r hr => by
      have hkT : (k : ℝ) + 1 ≤ T := by exact_mod_cast hk
      have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
      have hr1 : r ≤ 1 := hr.2.trans (by rw [div_le_one hTpos]; exact hkT)
      have hn := psum_polygonal_near hk s hr
      have hsk := psum_abs_le_norm (T := T) hk.le s
      have hd : |r - (k : ℝ) / T| ≤ 1 / T := by
        rw [abs_of_nonneg (by linarith [hr.1])]
        have := hr.2
        have e : ((k : ℝ) + 1) / T = (k : ℝ) / T + 1 / T := by ring
        linarith
      have e : r * pathExt (polygonal T s) r - (k : ℝ) / T * s k =
          r * (pathExt (polygonal T s) r - s k) + (r - (k : ℝ) / T) * s k := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      have h1 : r * |pathExt (polygonal T s) r - s k| ≤ |s (k + 1) - s k| :=
        (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hn
      have h2 : |r - (k : ℝ) / T| * |s k| ≤ 1 / T * ‖polygonal T s‖ :=
        mul_le_mul hd hsk (abs_nonneg _) (by positivity)
      have e2 : 1 / (T : ℝ) * ‖polygonal T s‖ = ‖polygonal T s‖ / T := by ring
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have e : (1 / (T : ℝ)) * (∑ k ∈ Finset.range T, |s (k + 1) - s k| +
      T * (‖polygonal T s‖ / T)) =
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| + ‖polygonal T s‖ / T := by
    field_simp
  rw [e] at h
  exact h

/-- `|∫₀¹ f² − (1/T) Σ_{k<T} s_k²| ≤ 2‖f‖ (1/T) Σ_{k<T} |s_{k+1} − s_k|`. -/
theorem psum_wSqInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wSqInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, s k ^ 2| ≤
      2 * ‖polygonal T s‖ * ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) := by
  have h := psum_riemann_bound (φ := fun r => pathExt (polygonal T s) r ^ 2)
    ((continuous_pathExt _).pow 2) hT (fun k => s k ^ 2)
    (fun k => 2 * ‖polygonal T s‖ * |s (k + 1) - s k|) fun k hk r hr => by
      have hn := psum_polygonal_near hk s hr
      have hsk := psum_abs_le_norm (T := T) hk.le s
      have hf := abs_pathExt_le (polygonal T s) r
      have e : pathExt (polygonal T s) r ^ 2 - s k ^ 2 =
          (pathExt (polygonal T s) r - s k) * (pathExt (polygonal T s) r + s k) := by ring
      rw [e, abs_mul]
      have h2 : |pathExt (polygonal T s) r + s k| ≤ 2 * ‖polygonal T s‖ :=
        (abs_add_le _ _).trans (by linarith)
      calc |pathExt (polygonal T s) r - s k| * |pathExt (polygonal T s) r + s k|
          ≤ |s (k + 1) - s k| * (2 * ‖polygonal T s‖) :=
            mul_le_mul hn h2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 * ‖polygonal T s‖ * |s (k + 1) - s k| := by ring
  rw [← Finset.mul_sum] at h
  have e : (1 / (T : ℝ)) * (2 * ‖polygonal T s‖ * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) =
      2 * ‖polygonal T s‖ * ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) := by
    ring
  rw [e] at h
  exact h

/-- Cauchy–Schwarz for the mean absolute increment:
`((1/T) Σ_{k<T} |a_k|)² ≤ (1/T) Σ_{k<T} a_k²`. -/
theorem psum_sum_abs_sq_le {T : ℕ} (hT : 0 < T) (a : ℕ → ℝ) :
    ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |a k|) ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, a k ^ 2 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := fun k => |a k|)
  simp only [Finset.card_range, sq_abs] at h
  rw [mul_pow, div_pow, one_pow]
  calc 1 / (T : ℝ) ^ 2 * (∑ k ∈ Finset.range T, |a k|) ^ 2
      ≤ 1 / (T : ℝ) ^ 2 * (T * ∑ k ∈ Finset.range T, a k ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, a k ^ 2 := by field_simp

/-! ### Donsker's theorem -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The functional CLT** (Hayashi, §9.2, p. 568; Donsker's theorem): for an i.i.d. sequence
`e` with `E e = 0` and `σ² = E e² > 0`, the normalised partial-sum process
`polygonal T (S/(σ√T))`, `S_k = e_0 + ⋯ + e_{k−1}`, converges in distribution to a standard
Wiener process. A corollary of Meyn–Tweedie's martingale FCLT `theorem_D_6_4_identDistrib`, the
conditional variance being `σ²` (F5's `mds_homoskedastic_of_iid`). -/
theorem fclt_iid [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω =>
      polygonal T (fun k => (√((∫ ω, e 0 ω ^ 2 ∂P) * T))⁻¹ * ∑ i ∈ Finset.range k, e i ω))
      atTop id (fun _ => P) wienerMeasure := by
  have hH := mds_homoskedastic_of_iid he hL h0
  refine theorem_D_6_4_identDistrib hH.1.1 (fun k => (he.identDistrib k).memLp_iff.2 hL)
    hH.1.2.2 he.identDistrib hσ ?_
  filter_upwards [ae_all_iff.2 hH.2] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finset.sum_congr rfl fun k _ => hω k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit mΩ in
/-- The sup of `|Y + R_k|`, `k ≤ T`, is at most `|Y| + maxNorm R (T+1)`. -/
theorem psum_abs_add_le_maxNorm (R : ℕ → Ω → ℝ) (Y : Ω → ℝ) {T k : ℕ} (hk : k ≤ T) (ω : Ω) :
    |Y ω + R k ω| ≤ |Y ω| + maxNorm R (T + 1) ω := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Real.norm_eq_abs]
  exact maxbound_norm_le_maxNorm R (by omega) ω

/-- **The FCLT for I(1) samples** (Hayashi, §9.2, (9.2.8)–(9.2.9) and p. 572): if
`ξ_k = Y + c (e_0 + ⋯ + e_{k−1}) + R_k` with `e` i.i.d., `E e = 0`, `σ² = E e² > 0`, an
arbitrary initial value `Y` and a remainder with `max_{k ≤ T} |R_k| / √T →p 0`, then the
partial-sum process `polygonal T (ξ/√T)` converges in distribution to `λ W` with
`λ = c σ` (the identity under Wiener measure, scaled). For a linear I(0) process `c = ψ(1)`,
`R_k = η_k − η_0` (Beveridge–Nelson), and `λ² = σ²ψ(1)²` is the long-run variance (9.2.4). -/
theorem fclt_I1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {ξ R : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (c : ℝ) (hY : Measurable Y) (hRm : ∀ k, Measurable (R k))
    (hξ : ∀ k ω, ξ k ω = Y ω + c * ∑ i ∈ Finset.range k, e i ω + R k ω)
    (hR : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω) atTop 0) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => (c * √(∫ ω, e 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  set lam := c * √σ2 with hlam
  have hF := (fclt_iid he hL h0 hσ).continuous_comp (g := fun f : C(unitInterval, ℝ) => lam • f)
    (continuous_const_smul lam)
  simp only [← hσ2] at hF
  have hem : ∀ i, Measurable (e i) := he.measurable
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have : ξ k = fun ω => Y ω + c * ∑ i ∈ Finset.range k, e i ω + R k ω := funext (hξ k)
    rw [this]
    exact (hY.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hem i))).add (hRm k)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun T =>
    (measurable_polygonal_comp (fun k => (hξm k).div_const _) T).aemeasurable
  -- the difference is the polygonal path of `(Y + R_k)/√T`
  have hdiff : ∀ (T : ℕ) ω, T ≠ 0 → polygonal T (fun k => ξ k ω / √(T : ℝ)) -
      (fun f => lam • f) (polygonal T (fun k => (√(σ2 * T))⁻¹ *
        ∑ i ∈ Finset.range k, e i ω)) =
      polygonal T (fun k => (Y ω + R k ω) / √(T : ℝ)) := by
    intro T ω hT
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
    have hs : 0 < √σ2 := Real.sqrt_pos.2 hσ
    have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
    simp only
    rw [← polygonal_smul, ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hξ k ω, hlam]
    rw [Real.sqrt_mul hσ.le]
    field_simp
    ring
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [tendstoInMeasure_iff_norm] at hR
  -- bound: `‖diff‖ ≤ |Y|/√T + maxNorm R (T+1)/√T`
  have hYT : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * |Y ω|) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
      (continuous_abs.measurable.comp hY)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop))
      exact this
    simpa using h1.mul_const |Y ω|
  rw [tendstoInMeasure_iff_norm] at hYT
  have hsum := Tendsto.add (hYT (ε / 2) (by positivity)) (hR (ε / 2) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero,
    Function.comp_apply] at hω ⊢
  rw [hdiff T ω hT] at hω
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
  have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  have hb : ‖polygonal T (fun k => (Y ω + R k ω) / √(T : ℝ))‖ ≤
      (√(T : ℝ))⁻¹ * |Y ω| + (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω := by
    refine norm_polygonal_le fun k hk => ?_
    rw [abs_div, abs_of_pos hsT, div_eq_inv_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (psum_abs_add_le_maxNorm R Y hk ω) (by positivity)
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne
  have h1 : ‖(√(T : ℝ))⁻¹ * |Y ω|‖ = (√(T : ℝ))⁻¹ * |Y ω| :=
    Real.norm_of_nonneg (by positivity)
  have h2 : ‖(√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω‖ = (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))
  rw [h1] at hne
  rw [h2] at hne
  linarith [hne.1, hne.2]

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample moments of I(1) series: demeaning, detrending and their algebra

Hayashi, *Econometrics*, §9.2, pp. 568–572: the demeaned series (9.2.14), the detrended series
(9.2.16) and the statistics of Proposition 9.2,
`T⁻² Σ_{t=1}^T z_{t−1}²` (`urSq`) and `T⁻¹ Σ_{t=1}^T Δξ_t z_{t−1}` (`urCross`), for
`z = ξ, ξ^μ, ξ^τ`. A sample is a sequence `ξ : ℕ → ℝ` read at dates `0, …, T`; the sums over
`t = 1, …, T` of the book are sums over `k = t − 1 ∈ {0, …, T − 1}`.

* `demeanSeq T ξ k = ξ_k − (ξ_0 + ⋯ + ξ_{T−1})/T`, (9.2.14).
* `trendSlope`, `trendIntercept`: the OLS coefficients `δ̂`, `α̂` of the regression of `ξ_t` on
  `(1, t)`, `t = 0, …, T − 1`; `detrendSeq T ξ k = ξ_k − α̂ − δ̂ k`, (9.2.16). They are the OLS
  coefficients: the residuals satisfy the normal equations (`detrend_normal_one`,
  `detrend_normal_t`) whenever `T ≥ 2`.
* The sums `Σ_{k<T} k = T(T−1)/2`, `Σ k² = (T−1)T(2T−1)/6` (`smom_sum_id`, `smom_sum_sq`),
  summation by parts (`smom_sum_mul_diff`) and the identity
  `Δξ_t ξ_{t−1} = ½ (ξ_t² − ξ_{t−1}² − (Δξ_t)²)` summed (`smom_sum_diff_mul`), the algebra
  behind Analytical Exercise 1.
* `smom_urCross_eq`: `T⁻¹ Σ Δξ_t ξ_{t−1} = (ξ_T² − ξ_0²)/(2T) − (1/(2T)) Σ (Δξ_t)²`.
* Review Questions 9.2.4 and 9.2.5: the demeaned series does not depend on `ξ_0` (an added
  constant), the detrended series does not depend on an added linear trend `α + δ t`
  (`demeanSeq_add_const`, `detrendSeq_add_trend`).
-/

namespace Hayashi.UnitRoots

open Finset

/-- `T⁻² Σ_{t=1}^T z_{t−1}²`. -/
noncomputable def urSq (T : ℕ) (z : ℕ → ℝ) : ℝ := (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, z k ^ 2

/-- `T⁻¹ Σ_{t=1}^T Δξ_t z_{t−1}`. -/
noncomputable def urCross (T : ℕ) (ξ z : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) - ξ k) * z k

/-- `T⁻¹ Σ_{t=1}^T (Δξ_t)²`, the sample second moment of the increments. -/
noncomputable def incrSq (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2

/-- The mean `(ξ_0 + ⋯ + ξ_{T−1})/T` of the lagged values. -/
noncomputable def lagMean (T : ℕ) (ξ : ℕ → ℝ) : ℝ := (1 / (T : ℝ)) * ∑ k ∈ range T, ξ k

/-- Hayashi, (9.2.14), p. 568: the demeaned series `ξ_t^μ = ξ_t − (ξ_0 + ⋯ + ξ_{T−1})/T`. -/
noncomputable def demeanSeq (T : ℕ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ := ξ k - lagMean T ξ

/-- The OLS slope `δ̂` of `ξ_t` on `(1, t)`, `t = 0, …, T − 1`:
`δ̂ = (Σ t ξ_t − t̄ Σ ξ_t)/Σ (t − t̄)²` with `t̄ = (T − 1)/2`, `Σ (t − t̄)² = T(T² − 1)/12`. -/
noncomputable def trendSlope (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, (k : ℝ) * ξ k - ((T : ℝ) - 1) / 2 * ∑ k ∈ range T, ξ k) /
    ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12)

/-- The OLS intercept `α̂ = ξ̄ − δ̂ t̄`. -/
noncomputable def trendIntercept (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  lagMean T ξ - trendSlope T ξ * (((T : ℝ) - 1) / 2)

/-- Hayashi, (9.2.16), p. 568: the detrended series `ξ_t^τ = ξ_t − α̂ − δ̂ t`. -/
noncomputable def detrendSeq (T : ℕ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ξ k - trendIntercept T ξ - trendSlope T ξ * k

/-! ### Elementary sums -/

/-- `Σ_{k<T} k = T(T − 1)/2`. -/
theorem smom_sum_id (T : ℕ) : ∑ k ∈ range T, (k : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Σ_{k<T} k² = (T − 1) T (2T − 1)/6`. -/
theorem smom_sum_sq (T : ℕ) :
    ∑ k ∈ range T, (k : ℝ) ^ 2 = ((T : ℝ) - 1) * T * (2 * T - 1) / 6 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Telescoping: `Σ_{k<T} (ξ_{k+1} − ξ_k) = ξ_T − ξ_0`. -/
theorem smom_sum_diff (T : ℕ) (ξ : ℕ → ℝ) : ∑ k ∈ range T, (ξ (k + 1) - ξ k) = ξ T - ξ 0 :=
  sum_range_sub ξ T

/-- Summation by parts: `Σ_{k<T} k (ξ_{k+1} − ξ_k) = T ξ_T − Σ_{k<T} ξ_k − ξ_T + ξ_0`. -/
theorem smom_sum_mul_diff (T : ℕ) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (k : ℝ) * (ξ (k + 1) - ξ k) =
      T * ξ T - ∑ k ∈ range T, ξ k - ξ T + ξ 0 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

/-- The identity behind Analytical Exercise 1 (Hayashi, p. 607):
`Σ_{t=1}^T Δξ_t ξ_{t−1} = ½ (ξ_T² − ξ_0²) − ½ Σ_{t=1}^T (Δξ_t)²`. -/
theorem smom_sum_diff_mul (T : ℕ) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (ξ (k + 1) - ξ k) * ξ k =
      (ξ T ^ 2 - ξ 0 ^ 2) / 2 - (∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2) / 2 := by
  have h : ∀ k, (ξ (k + 1) - ξ k) * ξ k =
      ((ξ (k + 1) ^ 2 - ξ k ^ 2) - (ξ (k + 1) - ξ k) ^ 2) / 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => h k, ← sum_div, sum_sub_distrib,
    sum_range_sub (fun k => ξ k ^ 2)]
  ring

/-- `T⁻¹ Σ Δξ_t ξ_{t−1} = (ξ_T² − ξ_0²)/(2T) − ½ T⁻¹ Σ (Δξ_t)²`. -/
theorem smom_urCross_eq (T : ℕ) (ξ : ℕ → ℝ) :
    urCross T ξ ξ = (1 / (T : ℝ)) * ((ξ T ^ 2 - ξ 0 ^ 2) / 2) - incrSq T ξ / 2 := by
  unfold urCross incrSq
  rw [smom_sum_diff_mul]
  ring

/-! ### Normal equations of the detrending regression -/

/-- The detrended residuals sum to zero (the normal equation for the intercept), `T ≥ 2`. -/
theorem detrend_normal_one {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k = 0 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, ← mul_sum, smom_sum_id]
  simp only [nsmul_eq_mul]
  field_simp
  ring

/-- The detrended residuals are orthogonal to the trend (the normal equation for the time
coefficient), `T ≥ 2`. -/
theorem detrend_normal_t {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (k : ℝ) * detrendSeq T ξ k = 0 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  have e : ∀ k : ℕ, (k : ℝ) * (ξ k - ((1 / (T : ℝ)) * ∑ j ∈ range T, ξ j -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (((T : ℝ) - 1) / 2)) -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * k) =
      (k : ℝ) * ξ k - ((1 / (T : ℝ)) * ∑ j ∈ range T, ξ j -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (((T : ℝ) - 1) / 2)) * k -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (k : ℝ) ^ 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    smom_sum_id, smom_sum_sq]
  field_simp
  ring

/-! ### Review Questions 9.2.4–9.2.5 -/

/-- Hayashi, **Review Question 9.2.4** (p. 572): the demeaned series does not depend on the
initial value: adding a constant `c` to every `ξ_t` (as a change of `ξ_0` does in
`ξ_t = ξ_0 + u_1 + ⋯ + u_t`) leaves `ξ_t^μ` unchanged (answer: No). -/
theorem demeanSeq_add_const {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    demeanSeq T (fun j => ξ j + c) k = demeanSeq T ξ k := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold demeanSeq lagMean
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Hayashi, **Review Question 9.2.5** (p. 572): the detrended series does not depend on an
added linear trend `α + δ t` (answer: No), `T ≥ 2`. -/
theorem detrendSeq_add_trend {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) (α δ : ℝ) (k : ℕ) :
    detrendSeq T (fun j => ξ j + α + δ * j) k = detrendSeq T ξ k := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  have e1 : ∀ j : ℕ, (j : ℝ) * (ξ j + α + δ * j) = (j : ℝ) * ξ j + α * j + δ * (j : ℝ) ^ 2 :=
    fun j => by ring
  rw [sum_congr rfl fun j _ => e1 j, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    smom_sum_id, smom_sum_sq]
  field_simp
  ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 9.2: limits of sample moments of I(1) series

Hayashi, *Econometrics*, §9.2, Proposition 9.2, pp. 570–572 (the proof is cited to Stock 1994;
"a rather mechanical application of the FCLT and … the continuous mapping theorem").

For a sample `ξ_0, …, ξ_T` the six statistics of Proposition 9.2 are
`(a) T⁻²Σ ξ_{t−1}²`, `(b) T⁻¹Σ Δξ_t ξ_{t−1}`, `(c) T⁻²Σ (ξ^μ_{t−1})²`,
`(d) T⁻¹Σ Δξ_t ξ^μ_{t−1}`, `(e) T⁻²Σ (ξ^τ_{t−1})²`, `(f) T⁻¹Σ Δξ_t ξ^τ_{t−1}` (`prop92Stats`),
and their limits are `λ²∫W²`, `(λ²/2) W(1)² − γ₀/2`, `λ²∫(W^μ)²`,
`(λ²/2)[W^μ(1)² − W^μ(0)²] − γ₀/2`, `λ²∫(W^τ)²`, `(λ²/2)[W^τ(1)² − W^τ(0)²] − γ₀/2`
(`prop92Limit`), with `W` the identity process under `wienerMeasure`.

**The proof.** All six statistics are polynomials in five sample moments of the scaled sample
`s_k = ξ_k/√T` (`baseStats`: `s_0`, `s_T`, `T⁻¹Σ s_k`, `T⁻¹Σ (k/T) s_k`, `T⁻¹Σ s_k²`) and in
four nuisance quantities, `T⁻¹ Σ (Δξ_t)²` and three deterministic sequences
(`nuisStat`; `prop92Stats_eq_map`, the FWL/OLS algebra of (9.2.14) and (9.2.16)). The five
moments are within `(2‖F‖ + 1) D + ‖F‖/T` of the continuous functionals
`(f(0), f(1), ∫f, ∫rf, ∫f²)` (`pathStats`) of the partial-sum process `F = polygonal T s`,
where `D = T⁻¹Σ|Δs_k| ≤ (T⁻¹ · T⁻¹Σ(Δξ_t)²)^{1/2}` (`p92_baseStats_sub_le`). So, given

* the **FCLT** `polygonal T (ξ/√T) ⇒ λW` and
* the **law of large numbers** `T⁻¹ Σ (Δξ_t)² →p γ₀`,

the continuous mapping theorem, Slutsky's theorem (joint convergence with the constants) and the
converging-together lemma give the joint convergence (`prop_9_2_of_fclt`). The FCLT holds for
linear I(1) processes by the Beveridge–Nelson decomposition (`fclt_I1`, module
`BeveridgeNelson`); the random-walk case is `prop_9_2_randomWalk`.

The limit of (b) is `(λ²/2)(W(1)² − W(0)²) − γ₀/2` for every path and equals the book's
`(λ²/2) W(1)² − γ₀/2` almost surely (`W(0) = 0`, `def_9_3_zero`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-! ### The statistics and their limits -/

/-- The six statistics (a)–(f) of Proposition 9.2 for a sample `ξ_0, …, ξ_T`. -/
noncomputable def prop92Stats (T : ℕ) (ξ : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (urSq T ξ, urCross T ξ ξ, urSq T (demeanSeq T ξ), urCross T ξ (demeanSeq T ξ),
    urSq T (detrendSeq T ξ), urCross T ξ (detrendSeq T ξ))

/-- The six limits (a)–(f) of Proposition 9.2, functions of the Wiener path `f`. -/
noncomputable def prop92Limit (lam γ0 : ℝ) (f : C(unitInterval, ℝ)) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (lam ^ 2 * wSqInt f, lam ^ 2 / 2 * f 1 ^ 2 - γ0 / 2, lam ^ 2 * wSqInt (demeanPath f),
    lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2,
    lam ^ 2 * wSqInt (detrendPath f),
    lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2)

/-- The five sample moments of a scaled sample `s`: `s_0`, `s_T`, `T⁻¹Σ s_k`,
`T⁻¹Σ (k/T) s_k`, `T⁻¹Σ s_k²` (sums over `k < T`). -/
noncomputable def baseStats (T : ℕ) (s : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (s 0, s T, (1 / (T : ℝ)) * ∑ k ∈ range T, s k,
    (1 / (T : ℝ)) * ∑ k ∈ range T, ((k : ℝ) / T) * s k,
    (1 / (T : ℝ)) * ∑ k ∈ range T, s k ^ 2)

/-- The continuous functionals `(f(0), f(1), ∫₀¹ f, ∫₀¹ r f, ∫₀¹ f²)` of a path. -/
noncomputable def pathStats (f : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (f 0, f 1, wInt f, wLinInt f, wSqInt f)

/-- The nuisance quantities: `q = T⁻¹Σ(Δξ)²`, `t̄/T = (T − 1)/(2T)`,
`T²/Σ(t − t̄)² · T = 12T²/(T² − 1)` and `1/T`. -/
noncomputable def nuisStat (T : ℕ) (q : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q, ((T : ℝ) - 1) / (2 * T), 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1), 1 / (T : ℝ))

/-- The limits of the nuisance quantities. -/
noncomputable def nuisLimit (γ0 : ℝ) : ℝ × ℝ × ℝ × ℝ := (γ0, 1 / 2, 12, 0)

/-- `(b)` as a function of the moments: `(z_T² − z_0²)/2 − q/2`. -/
noncomputable def p92b (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (x.2.1 ^ 2 - x.1 ^ 2) / 2 - n.1 / 2

/-- The scaled OLS time coefficient `√T δ̂ = κ (m₁ − r̄ m₀)`. -/
noncomputable def p92dh (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  n.2.2.1 * (x.2.2.2.1 - n.2.1 * x.2.2.1)

/-- The scaled OLS intercept `α̂/√T = m₀ − (√T δ̂) r̄`. -/
noncomputable def p92ah (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.2.2.1 - p92dh x n * n.2.1

/-- The six statistics as polynomials in the moments and the nuisance quantities. -/
noncomputable def prop92Map (v : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (v.1.2.2.2.2, p92b v.1 v.2, v.1.2.2.2.2 - v.1.2.2.1 ^ 2,
    p92b v.1 v.2 - v.1.2.2.1 * (v.1.2.1 - v.1.1),
    v.1.2.2.2.2 - p92ah v.1 v.2 * v.1.2.2.1 - p92dh v.1 v.2 * v.1.2.2.2.1,
    p92b v.1 v.2 - p92ah v.1 v.2 * (v.1.2.1 - v.1.1) - p92dh v.1 v.2 * (v.1.2.1 - v.1.2.2.1)
      - p92dh v.1 v.2 * (v.1.1 - v.1.2.1) * v.2.2.2.2)

/-- `prop92Map` is continuous (a polynomial). -/
theorem continuous_prop92Map : Continuous prop92Map := by
  unfold prop92Map p92ah
  unfold p92b p92dh
  fun_prop

/-- `pathStats` is continuous on the path space. -/
theorem continuous_pathStats : Continuous pathStats := by
  unfold pathStats
  exact (continuous_eval_const 0).prodMk ((continuous_eval_const 1).prodMk
    (continuous_wInt.prodMk (continuous_wLinInt.prodMk continuous_wSqInt)))

/-! ### The algebra -/

/-- Expansion of the detrended sum of squares. -/
theorem p92_sum_sq_trend (T : ℕ) (ξ : ℕ → ℝ) (a d : ℝ) :
    ∑ k ∈ range T, (ξ k - a - d * k) ^ 2 =
      ∑ k ∈ range T, ξ k ^ 2 - 2 * a * ∑ k ∈ range T, ξ k
        - 2 * d * ∑ k ∈ range T, (k : ℝ) * ξ k + T * a ^ 2
        + 2 * a * d * ((T : ℝ) * ((T : ℝ) - 1) / 2)
        + d ^ 2 * (((T : ℝ) - 1) * T * (2 * T - 1) / 6) := by
  rw [← smom_sum_id, ← smom_sum_sq]
  have e : ∀ k : ℕ, (ξ k - a - d * k) ^ 2 =
      ξ k ^ 2 - 2 * a * ξ k - 2 * d * ((k : ℝ) * ξ k) + a ^ 2 + 2 * a * d * k
        + d ^ 2 * (k : ℝ) ^ 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => e k]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]

/-- Expansion of the detrended cross product. -/
theorem p92_sum_cross_trend (T : ℕ) (ξ : ℕ → ℝ) (a d : ℝ) :
    ∑ k ∈ range T, (ξ (k + 1) - ξ k) * (ξ k - a - d * k) =
      (ξ T ^ 2 - ξ 0 ^ 2) / 2 - (∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2) / 2
        - a * (ξ T - ξ 0) - d * (T * ξ T - ∑ k ∈ range T, ξ k - ξ T + ξ 0) := by
  rw [← smom_sum_diff_mul, ← smom_sum_diff, ← smom_sum_mul_diff]
  have e : ∀ k : ℕ, (ξ (k + 1) - ξ k) * (ξ k - a - d * k) =
      (ξ (k + 1) - ξ k) * ξ k - a * (ξ (k + 1) - ξ k) - d * ((k : ℝ) * (ξ (k + 1) - ξ k)) :=
    fun k => by ring
  rw [sum_congr rfl fun k _ => e k]
  simp only [sum_sub_distrib, ← mul_sum]

/-- **The algebra of Proposition 9.2**: for `T ≥ 2` the six statistics are `prop92Map` of the
moments of `s = ξ/√T` and of the nuisance quantities. -/
theorem prop92Stats_eq_map {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    prop92Stats T ξ = prop92Map (baseStats T (fun k => ξ k / √(T : ℝ)),
      nuisStat T (incrSq T ξ)) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hT1' : (T : ℝ) - 1 ≠ 0 := by linarith
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  set u := √(T : ℝ) with hu_def
  set S0 := ∑ k ∈ range T, ξ k with hS0
  set S1 := ∑ k ∈ range T, (k : ℝ) * ξ k with hS1
  set S2 := ∑ k ∈ range T, ξ k ^ 2 with hS2
  set Q := ∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2 with hQ
  have b0 : ∑ k ∈ range T, ξ k / u = S0 / u := (sum_div _ _ _).symm
  have b1 : ∑ k ∈ range T, (k : ℝ) / T * (ξ k / u) = S1 / (T * u) := by
    rw [hS1, sum_div]
    exact sum_congr rfl fun k _ => by field_simp
  have b2 : ∑ k ∈ range T, (ξ k / u) ^ 2 = S2 / u ^ 2 := by
    rw [hS2, sum_div]
    exact sum_congr rfl fun k _ => by rw [div_pow]
  have hX : ∑ k ∈ range T, (ξ (k + 1) - ξ k) * ξ k = (ξ T ^ 2 - ξ 0 ^ 2) / 2 - Q / 2 :=
    smom_sum_diff_mul T ξ
  have hdm : ∀ k, demeanSeq T ξ k = ξ k - lagMean T ξ - 0 * (k : ℝ) := fun k => by
    unfold demeanSeq; ring
  have hdt : ∀ k, detrendSeq T ξ k = ξ k - trendIntercept T ξ - trendSlope T ξ * (k : ℝ) :=
    fun k => rfl
  simp only [prop92Stats, prop92Map, baseStats, nuisStat, p92b, p92dh, p92ah, urSq, urCross,
    incrSq, b0, b1, b2, hX]
  simp only [hdm, hdt, p92_sum_sq_trend, p92_sum_cross_trend, trendIntercept, trendSlope,
    lagMean, ← hS0, ← hS1, ← hS2, ← hQ]
  rw [← hu]
  have hu2 : u ^ 2 - 1 ≠ 0 := by rw [hu]; linarith
  have hu4 : (u ^ 2) ^ 2 - 1 ≠ 0 := by rw [hu]; exact hT1
  have hu1 : u ^ 4 - 1 ≠ 0 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact hu4
  have hu1' : -1 + u ^ 4 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact hu1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    simp only <;> field_simp <;> ring

/-! ### The limits -/

/-- `∫₀¹ c f = c ∫₀¹ f`. -/
theorem wInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wInt (c • f) = c * wInt f := by
  unfold wInt
  simp only [pathExt_smul, intervalIntegral.integral_const_mul]

/-- `∫₀¹ r (c f)(r) dr = c ∫₀¹ r f(r) dr`. -/
theorem wLinInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wLinInt (c • f) = c * wLinInt f := by
  unfold wLinInt
  simp only [pathExt_smul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- `∫₀¹ (c f)² = c² ∫₀¹ f²`. -/
theorem wSqInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wSqInt (c • f) = c ^ 2 * wSqInt f := by
  unfold wSqInt
  simp only [pathExt_smul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- The limit of the moment map at `(λ f, n₀)`: the book's limits, with `(b)` read as
`(λ²/2)(W(1)² − W(0)²) − γ₀/2`. -/
theorem prop92Map_limit (lam γ0 : ℝ) (f : C(unitInterval, ℝ)) :
    prop92Map (pathStats (lam • f), nuisLimit γ0) =
      (lam ^ 2 * wSqInt f, lam ^ 2 / 2 * (f 1 ^ 2 - f 0 ^ 2) - γ0 / 2,
        lam ^ 2 * wSqInt (demeanPath f),
        lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2,
        lam ^ 2 * wSqInt (detrendPath f),
        lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) := by
  simp only [prop92Map, pathStats, nuisLimit, p92b, p92dh, p92ah, wInt_smul, wLinInt_smul,
    wSqInt_smul, ContinuousMap.smul_apply, smul_eq_mul, wSqInt_demeanPath, wSqInt_detrendPath,
    demeanPath_apply, detrendPath_apply, Set.Icc.coe_one, Set.Icc.coe_zero, detrendA, detrendD]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    simp only <;> ring

/-! ### Converging together -/

/-- The moments of `s` are within `(2‖F‖ + 1) D + ‖F‖/T` of the path functionals of
`F = polygonal T s`, `D = T⁻¹ Σ_{k<T} |s_{k+1} − s_k|`. -/
theorem p92_baseStats_sub_le {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    ‖baseStats T s - pathStats (polygonal T s)‖ ≤
      (2 * ‖polygonal T s‖ + 1) * ((1 / (T : ℝ)) * ∑ k ∈ range T, |s (k + 1) - s k|)
        + ‖polygonal T s‖ / T := by
  set F := polygonal T s
  set D := (1 / (T : ℝ)) * ∑ k ∈ range T, |s (k + 1) - s k| with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hFT : 0 ≤ ‖F‖ / T := by positivity
  have h0 := psum_wInt_sub hT s
  have h1 := psum_wLinInt_sub hT s
  have h2 := psum_wSqInt_sub hT s
  simp only [baseStats, pathStats, Prod.mk_sub_mk, F, polygonal_zero_point, polygonal_one_point,
    sub_self]
  simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
  refine max_le (by positivity) (max_le (by positivity) (max_le ?_ (max_le ?_ ?_)))
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith

/-- Convergence in probability of a deterministic sequence. -/
theorem p92_tendstoInMeasure_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {a : ℕ → E} {c : E} (h : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun n (_ : Ω) => a n) atTop (fun _ => c) :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => h)

/-- The deterministic nuisance quantities converge: `(T − 1)/(2T) → 1/2`,
`12T²/(T² − 1) → 12`, `1/T → 0`. -/
theorem p92_tendsto_nuis :
    Tendsto (fun T : ℕ => (((T : ℝ) - 1) / (2 * T), 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1),
      1 / (T : ℝ))) atTop (𝓝 (1 / 2, 12, 0)) := by
  have hinv : Tendsto (fun T : ℕ => 1 / (T : ℝ)) atTop (𝓝 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun T : ℕ => ((T : ℝ) - 1) / (2 * T)) atTop (𝓝 (1 / 2)) := by
    have : Tendsto (fun T : ℕ => 1 / 2 - (1 / 2) * (1 / (T : ℝ))) atTop (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with T hT
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    field_simp
  have h2 : Tendsto (fun T : ℕ => 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1)) atTop (𝓝 12) := by
    have : Tendsto (fun T : ℕ => 12 / (1 - (1 / (T : ℝ)) ^ 2)) atTop (𝓝 (12 / (1 - 0 ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (hinv.pow 2)) (by norm_num)
    rw [show (12 : ℝ) / (1 - 0 ^ 2) = 12 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  exact h1.prodMk_nhds (h2.prodMk_nhds hinv)

/-- Convergence in distribution is unaffected by changing finitely many terms. -/
theorem p92_congr_eventually {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E}
    {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hY : ∀ n, AEMeasurable (Y n) P) (heq : ∀ᶠ n in atTop, X n = Y n) :
    TendstoInDistribution Y atTop Z (fun _ => P) P' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr' (heq.mono fun n hn => Subtype.ext (by simp only [hn]))

/-! ### Proposition 9.2 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The joint convergence behind Proposition 9.2: if the partial-sum process of the sample
converges to `λ W` and `T⁻¹ Σ (Δξ_t)² →p γ₀`, then the five sample moments of `ξ/√T` and the
nuisance quantities converge jointly to `(pathStats (λ W), (γ₀, 1/2, 12, 0))`. -/
theorem prop92_base_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (baseStats T (fun k => ξ k ω / √(T : ℝ)),
      nuisStat T (incrSq T (fun k => ξ k ω)))) atTop
      (fun f => (pathStats (lam • f), nuisLimit γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set F : ℕ → Ω → C(unitInterval, ℝ) := fun T ω => polygonal T (fun k => ξ k ω / √(T : ℝ))
    with hFdef
  set q : ℕ → Ω → ℝ := fun T ω => incrSq T (fun k => ξ k ω) with hqdef
  have hFm : ∀ T, Measurable (F T) := fun T =>
    measurable_polygonal_comp (fun k => (hξm k).div_const _) T
  have hqm : ∀ T, Measurable (q T) := fun T => by
    simp only [hqdef, incrSq]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      ((hξm (k + 1)).sub (hξm k)).pow_const 2)
  -- the nuisance quantities converge in probability to constants
  have hN : TendstoInMeasure P (fun T ω => nuisStat T (q T ω)) atTop
      (fun _ => nuisLimit γ0) := by
    have h := theorem_6_6_pair (g := id) hq (p92_tendstoInMeasure_const p92_tendsto_nuis)
      continuousAt_id
    exact h
  have hNm : ∀ T, AEMeasurable (fun ω => nuisStat T (q T ω)) P := fun T =>
    ((hqm T).prodMk measurable_const).aemeasurable
  -- the path functionals and the joint convergence with the constants
  have hΦ := hF.continuous_comp continuous_pathStats
  have hJ := hΦ.prodMk_of_tendstoInMeasure_const _ (fun T ω => nuisStat T (q T ω)) _ hN hNm
  -- the sample moments
  set B : ℕ → Ω → ℝ × ℝ × ℝ × ℝ × ℝ := fun T ω => baseStats T (fun k => ξ k ω / √(T : ℝ))
    with hBdef
  have hBm : ∀ T, Measurable (B T) := fun T => by
    simp only [hBdef, baseStats]
    refine ((hξm 0).div_const _).prodMk (((hξm T).div_const _).prodMk
      ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hξm k).div_const _)).prodMk
      ((measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((hξm k).div_const _))).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((hξm k).div_const _).pow_const 2)))))
  -- the discrepancy tends to zero in probability
  have hD : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) *
      ∑ k ∈ range T, |ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)|) atTop 0 := by
    have hqT : TendstoInMeasure P (fun (T : ℕ) ω => q T ω * (1 / (T : ℝ))) atTop (fun _ => 0) := by
      have h := cmt_plim_mul hq (p92_tendstoInMeasure_const (P := P)
        (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat)
      rw [mul_zero] at h
      exact h
    have hsq := theorem_6_6 hqT (g := fun x => √|x|) (by fun_prop)
    simp only [abs_zero, Real.sqrt_zero] at hsq
    rw [tendstoInMeasure_iff_norm] at hsq ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsq ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    refine hω.trans ?_
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hu : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
    have hCS := psum_sum_abs_sq_le hT (fun k => ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ))
    have he : (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)) ^ 2
        = q T ω * (1 / (T : ℝ)) := by
      simp only [hqdef, incrSq, ← sub_div, div_pow, Real.sq_sqrt hTpos.le, ← sum_div]
      ring
    rw [he] at hCS
    have hnn : 0 ≤ (1 / (T : ℝ)) *
        ∑ k ∈ range T, |ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)| :=
      mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
    rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (hCS.trans (le_abs_self _))
  -- `‖F‖` is bounded in probability
  have hOp : IsOpOne P (fun T ω => 2 * ‖F T ω‖ + 1) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => 2 * ‖f‖ + 1) (by fun_prop))
  have hOp' : IsOpOne P (fun T ω => ‖F T ω‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  have hE1 := stochorder_isop_mul_isOpOne hD hOp
  have hE2 := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P)
    (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat) hOp'
  have hE := stochorder_isop_add hE1 hE2
  have hdiff : TendstoInMeasure P
      ((fun T ω => (B T ω, nuisStat T (q T ω))) -
        fun T ω => (pathStats (F T ω), nuisStat T (q T ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hE ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hE ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Pi.sub_apply, Prod.mk_sub_mk,
      sub_self] at hω ⊢
    refine hω.trans ?_
    have hb := p92_baseStats_sub_le hT (fun k => ξ k ω / √(T : ℝ))
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    refine hb.trans (le_trans ?_ (le_abs_self _))
    have e : ‖polygonal T (fun k => ξ k ω / √(T : ℝ))‖ / T =
        1 / (T : ℝ) * ‖F T ω‖ := by simp only [hFdef]; ring
    rw [e, mul_comm]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hJ hdiff
    fun T => ((hBm T).prodMk ((hqm T).prodMk measurable_const)).aemeasurable

/-- **Proposition 9.2 from the FCLT** (Hayashi, p. 570): if the partial-sum process of the
sample converges to `λ W` and `T⁻¹ Σ (Δξ_t)² →p γ₀`, then the six statistics (a)–(f)
converge jointly in distribution to the limits of Proposition 9.2. -/
theorem prop_9_2_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit lam γ0) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hM := hY.continuous_comp continuous_prop92Map
  -- identify the statistics and the limit
  have hlim : (prop92Map ∘ fun f => (pathStats (lam • f), nuisLimit γ0)) =ᵐ[wienerMeasure]
      prop92Limit lam γ0 := by
    filter_upwards [def_9_3_zero] with f hf0
    simp only [Function.comp_apply, prop92Map_limit, prop92Limit, hf0]
    ring_nf
  have hM' := hM.congr (fun _ => ae_of_all _ fun _ => rfl) hlim
  refine p92_congr_eventually hM' (fun T => ?_) ?_
  · have hc : Continuous (prop92Stats T) := by
      unfold prop92Stats urSq urCross demeanSeq detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hξm)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    simp only [Function.comp_apply]
    exact (prop92Stats_eq_map hT _).symm

/-! ### The random-walk case -/

/-- For a random walk `ξ_k = Y + e_0 + ⋯ + e_{k−1}` with i.i.d. square-integrable increments,
`T⁻¹ Σ (Δξ_t)² → E e² ` in probability (the strong law, F4's `theorem_6_2`). -/
theorem prop92_rw_incrSq [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) {Y : Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ k ω, ξ k ω = Y ω + ∑ i ∈ range k, e i ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have h := (theorem_6_2 he (h := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).1
  refine h.congr_left fun T => ae_of_all _ fun ω => ?_
  simp only [sampleMean, incrSq, hξ, smul_eq_mul, one_div, sum_range_succ]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- The remainder `0` is negligible. -/
theorem prop92_maxNorm_zero [IsProbabilityMeasure P] : TendstoInMeasure P
    (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (T + 1) ω)
    atTop 0 := by
  have h0 : ∀ (T : ℕ) (ω : Ω), maxNorm (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (T + 1) ω = 0 := by
    intro T ω
    simp [maxNorm]
  simp only [h0, mul_zero]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_const_nhds)

/-- **Proposition 9.2 for a driftless random walk** (Hayashi, pp. 570–571, the case discussed
around (9.2.18)): `ξ_k = ξ_0 + e_1 + ⋯ + e_k` with i.i.d. increments, `E e = 0`,
`σ² = E e² > 0` and any initial value; then `λ² = γ₀ = σ²` and (a)–(f) hold jointly. -/
theorem prop_9_2_randomWalk [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ}
    (he : RandomSample P e) (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : Ω → ℝ} (hY : Measurable Y) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ k ω, ξ k ω = Y ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit (√(∫ ω, e 0 ω ^ 2 ∂P)) (∫ ω, e 0 ω ^ 2 ∂P)) (fun _ => P)
      wienerMeasure := by
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have : ξ k = fun ω => Y ω + ∑ i ∈ range k, e i ω := funext (hξ k)
    rw [this]
    exact hY.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := ξ) (R := fun _ _ => 0) 1 hY (fun _ => measurable_const)
    (fun k ω => by rw [hξ, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  exact prop_9_2_of_fclt hξm _ _ hF (prop92_rw_incrSq he hL hξ)

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Dickey–Fuller tests: the AR(1) model without intercept

Hayashi, *Econometrics*, §9.3, pp. 573–577: the OLS estimate (9.3.2)–(9.3.3), the DF `ρ`
statistic (9.3.4)–(9.3.6), the `t`-value (9.3.7)–(9.3.9) and **Proposition 9.3**.

The generic tools first:

* `df_measure_eq_zero_tendsto`: if `D_T ⇒ D` and `P(D = 0) = 0` then `P(D_T = 0) → 0`
  (portmanteau, closed set `{0}`).
* `df_limit`: the continuous mapping theorem with a null discontinuity set (F4's
  `theorem_6_7`) for a statistic that equals `H(Y_T)` off events whose probability tends to
  zero. The DF statistics are ratios, and the OLS formulas only agree with the ratios of the
  Proposition 9.2 statistics where the denominators do not vanish.

Then, for a sample `y_0, …, y_T` (`dfRho`, `dfS2`, `dfT`):

* (9.3.3): `T (ρ̂ − 1) = [T⁻¹ Σ Δy_t y_{t−1}] / [T⁻² Σ y_{t−1}²]` (`eq_9_3_3`);
* (9.3.7): `t = [T⁻¹ Σ Δy_t y_{t−1}] / (s √(T⁻² Σ y_{t−1}²))` (`eq_9_3_7`), with
  `s² = (T/(T − 1)) (T⁻¹ Σ (Δy_t)² − T⁻¹ b²/a)` (`df_s2_eq`);
* **Proposition 9.3** (`prop_9_3_rho`, `prop_9_3_t`): for a driftless random walk with i.i.d.
  increments and any initial value, `T(ρ̂ − 1) ⇒ DF_ρ = ½(W(1)² − 1)/∫W²` and
  `t ⇒ DF_t = ½(W(1)² − 1)/√∫W²`;
* `df_rho_of_fclt`, `df_t_of_fclt`: the same for a general driftless I(1) process satisfying the
  FCLT, with limits `(½)(W(1)² − γ₀/λ²)/∫W²` (Review Question 9.3.2) and
  `(λ²W(1)² − γ₀)/(2λ√γ₀ √∫W²)`; `df_s2_of_fclt`: `s² →p γ₀` (Review Question 9.3.3).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-! ### Generic tools -/

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- If `D_T ⇒ D` and `P(D = 0) = 0` then `P(D_T = 0) → 0`. -/
theorem df_measure_eq_zero_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {D : ℕ → Ω → ℝ} {D' : Ω' → ℝ} (h : TendstoInDistribution D atTop D' (fun _ => P) P')
    (h0 : P' {ω | D' ω = 0} = 0) :
    Tendsto (fun n => P {ω | D n ω = 0}) atTop (𝓝 0) := by
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_singleton (x := (0 : ℝ)))
  simp only [ProbabilityMeasure.coe_mk] at hport
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit (measurableSet_singleton 0)] at hport
  have e0 : P' (D' ⁻¹' {0}) = 0 := h0
  rw [e0] at hport
  have heq : ∀ n, (P.map (D n)) {0} = P {ω | D n ω = 0} := fun n =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (measurableSet_singleton 0)
  simp only [heq] at hport
  exact tendsto_of_le_liminf_of_limsup_le zero_le hport

/-- If `R_T = Y_T` off `{D_T = 0}` (eventually in `T`) and `P(D_T = 0) → 0`, then
`R_T − Y_T →p 0`. -/
theorem df_tendstoInMeasure_sub_of_eq_off {E : Type*} [NormedAddCommGroup E]
    {R Y : ℕ → Ω → E} {D : ℕ → Ω → ℝ} (hD : Tendsto (fun n => P {ω | D n ω = 0}) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω, D n ω ≠ 0 → R n ω = Y n ω) :
    TendstoInMeasure P (R - Y) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun ω hω => ?_
  by_contra hne
  have e := hn ω hne
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, e, sub_self,
    norm_zero] at hω
  exact absurd hω (not_le.2 hε)

/-- **Continuous mapping for the DF statistics**: if `Y_T ⇒ Y'`, `H` is measurable and continuous
at almost every limit point, and the statistic `R_T` equals `H(Y_T)` off `{D_T = 0}` with
`P(D_T = 0) → 0`, then `R_T ⇒ H(Y')`. -/
theorem df_limit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E} {Y' : Ω' → E}
    (hY : TendstoInDistribution Y atTop Y' (fun _ => P) P') {H : E → ℝ} (hH : Measurable H)
    (hc : P' (Y' ⁻¹' {x | ¬ContinuousAt H x}) = 0) {D : ℕ → Ω → ℝ}
    (hD : Tendsto (fun n => P {ω | D n ω = 0}) atTop (𝓝 0)) {R : ℕ → Ω → ℝ}
    (hRm : ∀ n, AEMeasurable (R n) P) (hR : ∀ᶠ n in atTop, ∀ ω, D n ω ≠ 0 → R n ω = H (Y n ω)) :
    TendstoInDistribution R atTop (fun ω => H (Y' ω)) (fun _ => P) P' :=
  tendstoInDistribution_of_tendstoInMeasure_sub R _ (theorem_6_7 hY hH hc)
    (df_tendstoInMeasure_sub_of_eq_off (Y := fun n ω => H (Y n ω)) hD hR) hRm

/-! ### The AR(1) regression without intercept -/

/-- Hayashi, (9.3.2), p. 573: the OLS estimate `ρ̂ = Σ y_t y_{t−1} / Σ y_{t−1}²` in the
regression of `y_t` on `y_{t−1}`, `t = 1, …, T`. -/
noncomputable def dfRho (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, y (k + 1) * y k) / ∑ k ∈ range T, y k ^ 2

/-- Hayashi, (9.3.8), p. 575: `s² = (T − 1)⁻¹ Σ (y_t − ρ̂ y_{t−1})²`. -/
noncomputable def dfS2 (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / ((T : ℝ) - 1)) * ∑ k ∈ range T, (y (k + 1) - dfRho T y * y k) ^ 2

/-- Hayashi, (9.3.7), p. 575: the `t`-value `(ρ̂ − 1)/(s ÷ √Σ y_{t−1}²)` for `ρ = 1`. -/
noncomputable def dfT (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRho T y - 1) / (√(dfS2 T y) / √(∑ k ∈ range T, y k ^ 2))

/-- Hayashi, (9.3.2), p. 573: under the null, the sampling error is
`ρ̂ − 1 = Σ Δy_t y_{t−1} / Σ y_{t−1}²` (when `Σ y_{t−1}² ≠ 0`). -/
theorem eq_9_3_2 {T : ℕ} (y : ℕ → ℝ) (h : ∑ k ∈ range T, y k ^ 2 ≠ 0) :
    dfRho T y - 1 = (∑ k ∈ range T, (y (k + 1) - y k) * y k) / ∑ k ∈ range T, y k ^ 2 := by
  unfold dfRho
  rw [div_sub_one h]
  congr 1
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Hayashi, (9.3.3), p. 573: `T (ρ̂ − 1) = [T⁻¹ Σ Δy_t y_{t−1}] / [T⁻² Σ y_{t−1}²]`. -/
theorem eq_9_3_3 {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T y ≠ 0) :
    (T : ℝ) * (dfRho T y - 1) = urCross T y y / urSq T y := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  rw [eq_9_3_2 y hS]
  unfold urCross urSq
  field_simp

/-- The residual sum of squares: `s² = (T/(T − 1)) (T⁻¹Σ(Δy_t)² − T⁻¹ b²/a)`, with
`a = T⁻²Σ y_{t−1}²`, `b = T⁻¹Σ Δy_t y_{t−1}` (`T ≥ 2`, `a ≠ 0`). -/
theorem df_s2_eq {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (h : urSq T y ≠ 0) :
    dfS2 T y = (incrSq T y - (1 / (T : ℝ)) * (urCross T y y ^ 2 / urSq T y)) /
      (1 - 1 / (T : ℝ)) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hS : ∑ k ∈ range T, y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hρ := eq_9_3_2 y hS
  set ρ := dfRho T y
  set S := ∑ k ∈ range T, y k ^ 2 with hSdef
  set X := ∑ k ∈ range T, (y (k + 1) - y k) * y k with hX
  set Q := ∑ k ∈ range T, (y (k + 1) - y k) ^ 2 with hQ
  have e : ∀ k, (y (k + 1) - ρ * y k) ^ 2 =
      (y (k + 1) - y k) ^ 2 - 2 * (ρ - 1) * ((y (k + 1) - y k) * y k) + (ρ - 1) ^ 2 * y k ^ 2 :=
    fun k => by ring
  unfold dfS2 incrSq urCross urSq
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← hX, ← hQ, ← hSdef, hρ]
  field_simp
  ring

/-- Hayashi, (9.3.7), p. 575: `t = [T⁻¹ Σ Δy_t y_{t−1}] / (s √(T⁻² Σ y_{t−1}²))`. -/
theorem eq_9_3_7 {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T y ≠ 0) :
    dfT T y = urCross T y y / (√(urSq T y) * √(dfS2 T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  unfold dfT
  rw [eq_9_3_2 y hS]
  have hsq : √(urSq T y) = √(∑ k ∈ range T, y k ^ 2) / T := by
    unfold urSq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hTp.le,
      Real.sqrt_one]
    ring
  rw [hsq]
  set S := ∑ k ∈ range T, y k ^ 2 with hSdef
  have hr : 0 < √S := Real.sqrt_pos.2 hSp
  set r := √S with hrdef
  have hSr : S = r ^ 2 := (Real.sq_sqrt hSp.le).symm
  unfold urCross
  rcases eq_or_ne (√(dfS2 T y)) 0 with h0 | h0
  · rw [h0]; simp
  · rw [hSr]
    field_simp


/-! ### Generic limits of `ρ`- and `t`-type statistics -/


/-- The space of moments and nuisance quantities of Proposition 9.2. -/
abbrev DFSpace : Type := (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

/-- A `t`-type statistic as a function of the moments: `b/(√a · √s²)` with
`s² = (q − h (E + b²/a))/(1 − p h)` (`q = T⁻¹Σ(Δy)²`, `h = 1/T`, `p` regressors). -/
noncomputable def dfTMap (a b E : DFSpace → ℝ) (p : ℝ) (v : DFSpace) : ℝ :=
  b v / (√(a v) * √((v.2.1 - v.2.2.2.2 * (E v + b v ^ 2 / a v)) / (1 - p * v.2.2.2.2)))

/-- The `s²` part of `dfTMap`. -/
noncomputable def dfS2Map (a b E : DFSpace → ℝ) (p : ℝ) (v : DFSpace) : ℝ :=
  (v.2.1 - v.2.2.2.2 * (E v + b v ^ 2 / a v)) / (1 - p * v.2.2.2.2)

/-- `dfS2Map` is continuous where `a ≠ 0` and `h = 0`. -/
theorem df_continuousAt_s2 {a b E : DFSpace → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hE : Continuous E) (p : ℝ) {v : DFSpace} (hav : a v ≠ 0) (hh : v.2.2.2.2 = 0) :
    ContinuousAt (dfS2Map a b E p) v := by
  unfold dfS2Map
  have hd : 1 - p * v.2.2.2.2 ≠ 0 := by rw [hh]; norm_num
  refine ContinuousAt.div ?_ ?_ hd
  · refine (continuous_fst.comp continuous_snd).continuousAt.sub
      (ContinuousAt.mul ?_
        (hE.continuousAt.add ((hb.pow 2).continuousAt.div ha.continuousAt hav)))
    exact (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  · exact (continuous_const.sub (continuous_const.mul (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))).continuousAt

/-- `dfTMap` is continuous where `a > 0`, `h = 0` and `q > 0`. -/
theorem df_continuousAt_t {a b E : DFSpace → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hE : Continuous E) (p : ℝ) {v : DFSpace} (hav : 0 < a v) (hh : v.2.2.2.2 = 0)
    (hq : 0 < v.2.1) : ContinuousAt (dfTMap a b E p) v := by
  have hs := df_continuousAt_s2 ha hb hE p hav.ne' hh
  have hsv : dfS2Map a b E p v = v.2.1 := by unfold dfS2Map; rw [hh]; ring
  unfold dfTMap
  refine hb.continuousAt.div ((Real.continuous_sqrt.comp ha).continuousAt.mul
    (Real.continuous_sqrt.continuousAt.comp hs)) ?_
  have h2 : (0 : ℝ) < √(dfS2Map a b E p v) := Real.sqrt_pos.2 (by rw [hsv]; exact hq)
  exact (mul_pos (Real.sqrt_pos.2 hav) h2).ne'

/-- `dfTMap` is measurable. -/
theorem df_measurable_t {a b E : DFSpace → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hE : Continuous E) (p : ℝ) : Measurable (dfTMap a b E p) := by
  unfold dfTMap
  have h4 : Measurable fun v : DFSpace => v.2.2.2.2 :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
  have h1 : Measurable fun v : DFSpace => v.2.1 := (continuous_fst.comp continuous_snd).measurable
  refine hb.measurable.div ((Real.continuous_sqrt.measurable.comp ha.measurable).mul
    (Real.continuous_sqrt.measurable.comp ?_))
  exact (h1.sub (h4.mul (hE.measurable.add ((hb.measurable.pow_const 2).div ha.measurable)))).div
    (measurable_const.sub (measurable_const.mul h4))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The generic `ρ`-type limit** under the hypotheses of Proposition 9.2: a statistic equal
to `b(Y_T)/a(Y_T)` (eventually, where `a(Y_T) ≠ 0`) converges to `b/a` at the limit, if
`a ≠ 0` almost surely at the limit. -/
theorem df_rho_generic [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) {a b : DFSpace → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | a (pathStats (lam • f), nuisLimit γ0) = 0} = 0)
    {R : ℕ → Ω → ℝ} (hRm : ∀ T, Measurable (R T))
    (hR : ∀ᶠ T in atTop, ∀ ω, a (baseStats T (fun k => ξ k ω / √(T : ℝ)),
        nuisStat T (incrSq T (fun k => ξ k ω))) ≠ 0 →
      R T ω = b (baseStats T (fun k => ξ k ω / √(T : ℝ)), nuisStat T (incrSq T (fun k => ξ k ω)))
        / a (baseStats T (fun k => ξ k ω / √(T : ℝ)), nuisStat T (incrSq T (fun k => ξ k ω)))) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution R atTop
      (fun f => b (pathStats (lam • f), nuisLimit γ0) / a (pathStats (lam • f), nuisLimit γ0))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hD := df_measure_eq_zero_tendsto (hY.continuous_comp ha) ha0
  refine df_limit hY (H := fun v => b v / a v) (hb.measurable.div ha.measurable) ?_ hD
    (fun T => (hRm T).aemeasurable) hR
  refine measure_mono_null (fun f hf => ?_) ha0
  by_contra hne
  exact hf (hb.continuousAt.div ha.continuousAt hne)

/-- **The generic `t`-type limit** under the hypotheses of Proposition 9.2 with `γ₀ > 0`: a
statistic equal to `dfTMap a b E p (Y_T)` (eventually, where `a(Y_T) ≠ 0`) converges to
`b/(√a √γ₀)` at the limit, if `a > 0` almost surely at the limit. -/
theorem df_t_generic [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam : ℝ) {γ0 : ℝ}
    (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) {a b E : DFSpace → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hE : Continuous E) (p : ℝ)
    (ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | a (pathStats (lam • f), nuisLimit γ0) ≤ 0} = 0)
    {R : ℕ → Ω → ℝ} (hRm : ∀ T, Measurable (R T))
    (hR : ∀ᶠ T in atTop, ∀ ω, a (baseStats T (fun k => ξ k ω / √(T : ℝ)),
        nuisStat T (incrSq T (fun k => ξ k ω))) ≠ 0 →
      R T ω = dfTMap a b E p (baseStats T (fun k => ξ k ω / √(T : ℝ)),
        nuisStat T (incrSq T (fun k => ξ k ω)))) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution R atTop
      (fun f => b (pathStats (lam • f), nuisLimit γ0) /
        (√(a (pathStats (lam • f), nuisLimit γ0)) * √γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have ha0' : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | a (pathStats (lam • f), nuisLimit γ0) = 0} = 0 :=
    measure_mono_null (fun f hf => by
      change a (pathStats (lam • f), nuisLimit γ0) ≤ 0
      exact le_of_eq hf) ha0
  have hD := df_measure_eq_zero_tendsto (hY.continuous_comp ha) ha0'
  have hL := df_limit hY (df_measurable_t ha hb hE p) ?_ hD (fun T => (hRm T).aemeasurable) hR
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [dfTMap, nuisLimit]
    ring_nf
  · refine measure_mono_null (fun f hf => ?_) ha0
    by_contra hne
    exact hf (df_continuousAt_t ha hb hE p (not_le.1 hne) rfl hγ)

/-! ### Proposition 9.3 -/

/-- `DF_ρ = ½(W(1)² − 1)/∫₀¹ W²`, (9.3.6). -/
noncomputable def dfRhoLimit (f : C(unitInterval, ℝ)) : ℝ := (1 / 2 * (f 1 ^ 2 - 1)) / wSqInt f

/-- `DF_t = ½(W(1)² − 1)/√(∫₀¹ W²)`, (9.3.9). -/
noncomputable def dfTLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (f 1 ^ 2 - 1)) / √(wSqInt f)

/-- `T (ρ̂ − 1)` is a measurable function of the sample. -/
theorem df_measurable_rho (T : ℕ) :
    Measurable fun y : ℕ → ℝ => (T : ℝ) * (dfRho T y - 1) := by
  unfold dfRho
  have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
    continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
  have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
    continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
  exact measurable_const.mul ((h1.measurable.div h2.measurable).sub measurable_const)

/-- The `t`-value is a measurable function of the sample. -/
theorem df_measurable_t_stat (T : ℕ) : Measurable fun y : ℕ → ℝ => dfT T y := by
  unfold dfT dfS2 dfRho
  have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
    continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
  have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
    continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
  have hρ := h1.measurable.div h2.measurable
  have hs : Measurable fun y : ℕ → ℝ => (1 / ((T : ℝ) - 1)) * ∑ k ∈ range T,
      (y (k + 1) - (∑ j ∈ range T, y (j + 1) * y j) / (∑ j ∈ range T, y j ^ 2) * y k) ^ 2 :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (((measurable_pi_apply _).sub (hρ.mul (measurable_pi_apply _))).pow_const 2))
  exact (hρ.sub measurable_const).div ((Real.continuous_sqrt.measurable.comp hs).div
    (Real.continuous_sqrt.measurable.comp h2.measurable))

/-- The DF `ρ` statistic for a general driftless I(1) process (Hayashi, **Review Question 9.3.2**,
p. 583): under the FCLT `ξ/√T ⇒ λW` (`λ ≠ 0`) and `T⁻¹Σ(Δξ)² →p γ₀`,
`T(ρ̂ − 1) ⇒ ½(W(1)² − γ₀/λ²)/∫W²`. -/
theorem df_rho_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRho T (fun k => ξ k ω) - 1)) atTop
      (fun f => (1 / 2 * (f 1 ^ 2 - γ0 / lam ^ 2)) / wSqInt f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).1 :=
    continuous_fst.comp continuous_prop92Map
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_prop92Map)
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hL := df_rho_generic hξm lam γ0 hF hq ha hb ha0
    (R := fun (T : ℕ) ω => (T : ℝ) * (dfRho T (fun k => ξ k ω) - 1))
    (fun T => (df_measurable_rho T).comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit, hf0]
    rcases eq_or_ne (wSqInt f) 0 with hw | hw
    · simp [hw]
    · field_simp
      ring
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    exact eq_9_3_3 (by omega) _ hω

/-- The DF `t` statistic for a general driftless I(1) process: under the FCLT `ξ/√T ⇒ λW`
(`λ ≠ 0`) and `T⁻¹Σ(Δξ)² →p γ₀ > 0`, `t ⇒ (λ²W(1)²/2 − γ₀/2)/(√(λ²∫W²) √γ₀)`. -/
theorem df_t_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfT T (fun k => ξ k ω)) atTop
      (fun f => (lam ^ 2 / 2 * f 1 ^ 2 - γ0 / 2) / (√(lam ^ 2 * wSqInt f) * √γ0))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha : Continuous fun v : DFSpace => (prop92Map v).1 :=
    continuous_fst.comp continuous_prop92Map
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_prop92Map)
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).1 ≤ 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    have hw : 0 ≤ wSqInt f := intervalIntegral.integral_nonneg zero_le_one
      fun r _ => sq_nonneg _
    have : lam ^ 2 * wSqInt f = 0 := le_antisymm hf (by positivity)
    exact (mul_eq_zero.1 this).resolve_left hl2.ne'
  have hL := df_t_generic hξm lam hγ hF hq ha hb (E := fun _ => 0) continuous_const 1 ha0
    (R := fun (T : ℕ) ω => dfT T (fun k => ξ k ω))
    (fun T => (df_measurable_t_stat T).comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit, hf0]
    ring_nf
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω
    simp only [dfTMap]
    rw [← prop92Stats_eq_map hT]
    simp only [nuisStat, zero_add, one_mul]
    rw [eq_9_3_7 (by omega) _ hω, df_s2_eq hT _ hω]
    rfl

/-- **Proposition 9.3, DF `ρ` statistic** (Hayashi, p. 575): for a driftless random walk
`y_t = y_0 + ε_1 + ⋯ + ε_t` with i.i.d. increments, `E ε = 0`, `0 < E ε² < ∞`, and any initial
value, the regression of `y_t` on `y_{t−1}` gives `T(ρ̂ − 1) ⇒ DF_ρ`. -/
theorem prop_9_3_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRho T (fun k => y k ω) - 1)) atTop
      dfRhoLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => y0 ω + ∑ i ∈ range k, e i ω := funext (hy k)
    rw [this]
    exact hy0.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := y) (R := fun _ _ => 0) 1 hy0 (fun _ => measurable_const)
    (fun k ω => by rw [hy, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  have h := df_rho_of_fclt hym (Real.sqrt_pos.2 hσ).ne' _ hF (prop92_rw_incrSq he hL hy)
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [dfRhoLimit, Real.sq_sqrt hσ.le, div_self hσ.ne']

/-- **Proposition 9.3, DF `t` statistic** (Hayashi, p. 575): for a driftless random walk with
i.i.d. increments and any initial value, the `t`-value for `ρ = 1` satisfies `t ⇒ DF_t`. -/
theorem prop_9_3_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfT T (fun k => y k ω)) atTop
      dfTLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => y0 ω + ∑ i ∈ range k, e i ω := funext (hy k)
    rw [this]
    exact hy0.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := y) (R := fun _ _ => 0) 1 hy0 (fun _ => measurable_const)
    (fun k ω => by rw [hy, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  have h := df_t_of_fclt hym (Real.sqrt_pos.2 hσ).ne' hσ hF (prop92_rw_incrSq he hL hy)
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P
  have hs : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  simp only [dfTLimit, hs]
  have hw : 0 ≤ wSqInt f := intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
  rw [Real.sqrt_mul hσ.le]
  have hsσ : √σ2 * √σ2 = σ2 := Real.mul_self_sqrt hσ.le
  have hsp : 0 < √σ2 := Real.sqrt_pos.2 hσ
  rcases eq_or_ne (√(wSqInt f)) 0 with hw0 | hw0
  · simp [hw0]
  · field_simp
    rw [hs]
    ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Dickey–Fuller tests with an intercept and with a time trend

Hayashi, *Econometrics*, §9.3, pp. 577–583: the AR(1) model with intercept (9.3.10)–(9.3.14)
and **Proposition 9.4**, the AR(1) model with trend (9.3.15)–(9.3.20) and **Proposition 9.5**,
and the numerical invariance of the statistics.

**OLS through Frisch–Waugh.** The regression of `y_t` on `(1, y_{t−1})` is computed as
`ρ̂^μ = Σ y^μ_{t−1} y_t / Σ (y^μ_{t−1})²`, `α̂ = ȳ − ρ̂^μ ȳ_{−1}` (`dfRhoMu`, `dfAlphaMu`), and
the regression of `y_t` on `(1, t, y_{t−1})` as `ρ̂^τ = Σ y^τ_{t−1} y_t / Σ (y^τ_{t−1})²` with
`(α̂, δ̂)` the OLS coefficients of `y_t − ρ̂^τ y_{t−1}` on `(1, t − 1)` (`dfRhoTau`,
`dfResidTau`). That these are the OLS estimates is shown by the normal equations
(`dfMu_normal_one`, `dfMu_normal_y`, `dfTau_normal_one`, `dfTau_normal_t`, `dfTau_normal_y`):
the residuals are orthogonal to every regressor. (Using `t − 1` instead of `t` as the trend
regressor changes `α̂` by `δ̂` and nothing else.) The `t`-values use the FWL standard error
`s/√Σ (y^μ_{t−1})²` (resp. `y^τ`), the `(2,2)` (resp. `(3,3)`) element of `s²(X'X)⁻¹`; for the
intercept model the scalar identity is `exercise_9_2_e`.

* Analytical Exercise 2(a), 3(a): `T(ρ̂^μ − 1) = T⁻¹Σ Δy_t y^μ_{t−1} / T⁻²Σ (y^μ_{t−1})²`
  (`exercise_9_2_a`) and the same with `y^τ` (`exercise_9_3_a`).
* `dfMu_s2_eq`, `dfTau_s2_eq`: `s² = (q − h(E + b²/a))/(1 − p h)` with `p = 2, 3`.
* **Proposition 9.4** (`prop_9_4_rho`, `prop_9_4_t`) and **Proposition 9.5** (`prop_9_5_rho`,
  `prop_9_5_t`, for a random walk with or without drift).
* Invariance (pp. 579–583): `ρ̂^μ`, `t^μ` do not depend on `α` (adding a constant);
  `ρ̂^τ`, `t^τ` do not depend on `(α, δ)` (`dfRhoMu_add_const`, `dfTMu_add_const`,
  `dfRhoTau_add_trend`, `dfTTau_add_trend`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-! ### Demeaning and detrending: orthogonality facts -/

/-- `Σ_{k<T} ξ^μ_k = 0`. -/
theorem demean_sum_zero {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k = 0 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold demeanSeq lagMean
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ ξ^μ_k z_k = Σ ξ^μ_k (z_k − c)` for every constant `c`. -/
theorem demean_sum_mul_sub {T : ℕ} (hT : 0 < T) (ξ z : ℕ → ℝ) (c : ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k * (z k - c) = ∑ k ∈ range T, demeanSeq T ξ k * z k := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, demean_sum_zero hT, zero_mul, sub_zero]

/-- `Σ ξ^μ_k ξ_k = Σ (ξ^μ_k)²`. -/
theorem demean_sum_mul_self {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k * ξ k = ∑ k ∈ range T, demeanSeq T ξ k ^ 2 := by
  rw [← demean_sum_mul_sub hT ξ ξ (lagMean T ξ)]
  exact sum_congr rfl fun k _ => by unfold demeanSeq; ring

/-- `Σ ξ^τ_k (z_k − a − b k) = Σ ξ^τ_k z_k` (`T ≥ 2`). -/
theorem detrend_sum_mul_sub {T : ℕ} (hT : 2 ≤ T) (ξ z : ℕ → ℝ) (a b : ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k * (z k - a - b * k) =
      ∑ k ∈ range T, detrendSeq T ξ k * z k := by
  have e : ∀ k : ℕ, detrendSeq T ξ k * (z k - a - b * k) =
      detrendSeq T ξ k * z k - a * detrendSeq T ξ k - b * ((k : ℝ) * detrendSeq T ξ k) :=
    fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    detrend_normal_one hT, detrend_normal_t hT]
  ring

/-- `Σ ξ^τ_k ξ_k = Σ (ξ^τ_k)²` (`T ≥ 2`). -/
theorem detrend_sum_mul_self {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k * ξ k = ∑ k ∈ range T, detrendSeq T ξ k ^ 2 := by
  rw [← detrend_sum_mul_sub hT ξ ξ (trendIntercept T ξ) (trendSlope T ξ)]
  exact sum_congr rfl fun k _ => by unfold detrendSeq; ring

/-- Detrending is linear: `(a − c b)^τ = a^τ − c b^τ`. -/
theorem detrendSeq_sub_smul (T : ℕ) (a b : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    detrendSeq T (fun j => a j - c * b j) k = detrendSeq T a k - c * detrendSeq T b k := by
  unfold detrendSeq trendIntercept trendSlope lagMean
  simp only [mul_sub, sum_sub_distrib, ← mul_sum]
  have e : ∀ j : ℕ, (j : ℝ) * (c * b j) = c * ((j : ℝ) * b j) := fun j => by ring
  simp only [e, ← mul_sum]
  ring

/-! ### The regression with intercept -/

/-- Hayashi, p. 579: the OLS estimate `ρ̂^μ` of `ρ` in (9.3.11), by Frisch–Waugh
`Σ y^μ_{t−1} y_t / Σ (y^μ_{t−1})²`. -/
noncomputable def dfRhoMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, demeanSeq T y k * y (k + 1)) / ∑ k ∈ range T, demeanSeq T y k ^ 2

/-- The OLS intercept `α̂* = ȳ − ρ̂^μ ȳ_{−1}` in (9.3.11). -/
noncomputable def dfAlphaMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + 1) - dfRhoMu T y * lagMean T y

/-- The OLS residual of (9.3.11). -/
noncomputable def dfResidMu (T : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  y (k + 1) - dfAlphaMu T y - dfRhoMu T y * y k

/-- `s² = (T − 2)⁻¹ Σ (residuals)²` for (9.3.11). -/
noncomputable def dfS2Mu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / ((T : ℝ) - 2)) * ∑ k ∈ range T, dfResidMu T y k ^ 2

/-- The `t`-value `t^μ = (ρ̂^μ − 1)/(s/√Σ (y^μ_{t−1})²)`. -/
noncomputable def dfTMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoMu T y - 1) / (√(dfS2Mu T y) / √(∑ k ∈ range T, demeanSeq T y k ^ 2))

/-- The normal equation for the intercept: the residuals of (9.3.11) sum to zero. -/
theorem dfMu_normal_one {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) :
    ∑ k ∈ range T, dfResidMu T y k = 0 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold dfResidMu dfAlphaMu lagMean
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp
  ring

/-- The normal equation for `y_{t−1}`: the residuals of (9.3.11) are orthogonal to `y_{t−1}`
(when `Σ (y^μ_{t−1})² ≠ 0`). -/
theorem dfMu_normal_y {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ)
    (h : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0) :
    ∑ k ∈ range T, dfResidMu T y k * y k = 0 := by
  have hz := dfMu_normal_one hT y
  have e : ∑ k ∈ range T, dfResidMu T y k * y k =
      ∑ k ∈ range T, dfResidMu T y k * demeanSeq T y k := by
    have : ∀ k, dfResidMu T y k * y k =
        dfResidMu T y k * demeanSeq T y k + lagMean T y * dfResidMu T y k := fun k => by
      unfold demeanSeq; ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
  rw [e]
  have e2 : ∀ k, dfResidMu T y k * demeanSeq T y k =
      demeanSeq T y k * (y (k + 1) - dfAlphaMu T y) - dfRhoMu T y * (demeanSeq T y k * y k) :=
    fun k => by unfold dfResidMu; ring
  rw [sum_congr rfl fun k _ => e2 k, sum_sub_distrib, ← mul_sum, demean_sum_mul_sub hT,
    demean_sum_mul_self hT]
  unfold dfRhoMu
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 2(a)** (p. 607):
`T(ρ̂^μ − 1) = [T⁻¹ Σ Δy_t y^μ_{t−1}] / [T⁻² Σ (y^μ_{t−1})²]`. -/
theorem exercise_9_2_a {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    (T : ℝ) * (dfRhoMu T y - 1) = urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have e : ∑ k ∈ range T, demeanSeq T y k * y (k + 1) =
      ∑ k ∈ range T, demeanSeq T y k ^ 2 + ∑ k ∈ range T, (y (k + 1) - y k) * demeanSeq T y k := by
    rw [← demean_sum_mul_self hT, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold dfRhoMu urCross urSq
  rw [e]
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 2(e)** (p. 608), the scalar identity behind the standard
error: the `(2,2)` element of `(X'X)⁻¹` for `X = (1, y_{t−1})`, `T/(T Σy² − (Σy)²)`, equals
`1/Σ (y^μ_{t−1})²`. -/
theorem exercise_9_2_e {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) :
    (T : ℝ) / (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) =
      1 / ∑ k ∈ range T, demeanSeq T y k ^ 2 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have e : ∑ k ∈ range T, demeanSeq T y k ^ 2 =
      (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) / T := by
    rw [← demean_sum_mul_self hT]
    unfold demeanSeq lagMean
    rw [sum_congr rfl fun k _ => show (y k - 1 / (T : ℝ) * ∑ j ∈ range T, y j) * y k =
      y k ^ 2 - (1 / (T : ℝ) * ∑ j ∈ range T, y j) * y k by ring, sum_sub_distrib, ← mul_sum]
    field_simp
  rw [e]
  rcases eq_or_ne (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- The residual sum of squares of (9.3.11):
`s² = (q − h((y_T − y_0)²/T + d²/c))/(1 − 2h)` with `q = T⁻¹Σ(Δy)²`, `h = 1/T`,
`c = T⁻²Σ(y^μ)²`, `d = T⁻¹ΣΔy y^μ` (`T ≥ 3`, `c ≠ 0`). -/
theorem dfMu_s2_eq {T : ℕ} (hT : 3 ≤ T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    dfS2Mu T y = (incrSq T y - (1 / (T : ℝ)) * ((y T / √(T : ℝ) - y 0 / √(T : ℝ)) ^ 2 +
      urCross T y (demeanSeq T y) ^ 2 / urSq T (demeanSeq T y))) / (1 - 2 * (1 / (T : ℝ))) := by
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hρ := exercise_9_2_a (by omega) y h
  -- the residual in deviation form
  set mD := (1 / (T : ℝ)) * ∑ k ∈ range T, (y (k + 1) - y k) with hmD
  have he : ∀ k, dfResidMu T y k =
      (y (k + 1) - y k - mD) - (dfRhoMu T y - 1) * demeanSeq T y k := by
    intro k
    unfold dfResidMu dfAlphaMu demeanSeq
    rw [hmD, sum_sub_distrib]
    unfold lagMean
    ring
  set X := ∑ k ∈ range T, (y (k + 1) - y k) * demeanSeq T y k with hX
  set S := ∑ k ∈ range T, demeanSeq T y k ^ 2 with hSdef
  set Q := ∑ k ∈ range T, (y (k + 1) - y k) ^ 2 with hQ
  have hρ' : dfRhoMu T y - 1 = X / S := by
    have hc : urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) = (T : ℝ) * (X / S) := by
      unfold urCross urSq; rw [← hX, ← hSdef]; field_simp
    rw [hc] at hρ
    exact mul_left_cancel₀ hT0 hρ
  have hSD : ∑ k ∈ range T, (y (k + 1) - y k) = y T - y 0 := smom_sum_diff T y
  have hcross : ∑ k ∈ range T, (y (k + 1) - y k - mD) * demeanSeq T y k = X := by
    have h1 := demean_sum_mul_sub (T := T) (by omega) y (fun k => y (k + 1) - y k) mD
    calc ∑ k ∈ range T, (y (k + 1) - y k - mD) * demeanSeq T y k
        = ∑ k ∈ range T, demeanSeq T y k * (y (k + 1) - y k - mD) :=
          sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ range T, demeanSeq T y k * (y (k + 1) - y k) := h1
      _ = X := sum_congr rfl fun k _ => by ring
  have hsq : ∑ k ∈ range T, (y (k + 1) - y k - mD) ^ 2 = Q - (y T - y 0) ^ 2 / T := by
    have e : ∀ k, (y (k + 1) - y k - mD) ^ 2 =
        (y (k + 1) - y k) ^ 2 - 2 * mD * (y (k + 1) - y k) + mD ^ 2 := fun k => by ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, hSD,
      sum_const, card_range, nsmul_eq_mul, hmD, hSD]
    field_simp
    ring
  have hSSR : ∑ k ∈ range T, dfResidMu T y k ^ 2 = Q - (y T - y 0) ^ 2 / T - X ^ 2 / S := by
    have e : ∀ k, dfResidMu T y k ^ 2 = (y (k + 1) - y k - mD) ^ 2
        - 2 * (dfRhoMu T y - 1) * ((y (k + 1) - y k - mD) * demeanSeq T y k)
        + (dfRhoMu T y - 1) ^ 2 * demeanSeq T y k ^ 2 := fun k => by rw [he k]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hcross, hsq, hρ', ← hSdef]
    field_simp
    ring
  unfold dfS2Mu incrSq urCross urSq
  rw [hSSR, ← hX, ← hSdef, ← hQ, div_sub_div_same, div_pow, hu]
  field_simp
  ring

/-- Hayashi, (9.3.14)'s statistic: `t^μ = [T⁻¹ Σ Δy_t y^μ_{t−1}] / (√(T⁻²Σ(y^μ_{t−1})²) s)`
(Analytical Exercise 2(e)). -/
theorem dfTMu_eq {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    dfTMu T y = urCross T y (demeanSeq T y) /
      (√(urSq T (demeanSeq T y)) * √(dfS2Mu T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, demeanSeq T y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hρ := exercise_9_2_a hT y h
  have hρ' : dfRhoMu T y - 1 = urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) / T := by
    rw [← hρ]; field_simp
  unfold dfTMu
  rw [hρ']
  have hsq : √(urSq T (demeanSeq T y)) = √(∑ k ∈ range T, demeanSeq T y k ^ 2) / T := by
    unfold urSq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hTp.le,
      Real.sqrt_one]
    ring
  rw [hsq]
  set S := ∑ k ∈ range T, demeanSeq T y k ^ 2 with hSdef
  have hr : 0 < √S := Real.sqrt_pos.2 hSp
  set r := √S with hrdef
  have hSr : S = r ^ 2 := (Real.sq_sqrt hSp.le).symm
  have hu : urSq T (demeanSeq T y) = r ^ 2 / T ^ 2 := by
    unfold urSq; rw [← hSdef, hSr]; ring
  rw [hu]
  rcases eq_or_ne (√(dfS2Mu T y)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp


/-- Hayashi, p. 579: adding a constant `α` to `y_t` does not change `ρ̂^μ`. -/
theorem dfRhoMu_add_const (T : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    dfRhoMu T (fun j => y j + c) = dfRhoMu T y := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp [dfRhoMu]
  unfold dfRhoMu
  simp only [demeanSeq_add_const hT y c]
  congr 1
  rw [← demean_sum_mul_sub hT y (fun k => y (k + 1) + c) c]
  exact sum_congr rfl fun k _ => by ring

/-- Hayashi, p. 579: adding a constant does not change the residuals of (9.3.11). -/
theorem dfResidMu_add_const {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    dfResidMu T (fun j => y j + c) k = dfResidMu T y k := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold dfResidMu dfAlphaMu lagMean
  rw [dfRhoMu_add_const, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Hayashi, p. 579 (and p. 580, invariance to `y_0`): `t^μ` does not depend on `α`. -/
theorem dfTMu_add_const {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (c : ℝ) :
    dfTMu T (fun j => y j + c) = dfTMu T y := by
  unfold dfTMu dfS2Mu
  simp only [dfRhoMu_add_const, dfResidMu_add_const hT, demeanSeq_add_const hT y c]

/-! ### The regression with trend -/

/-- Hayashi, p. 582: the OLS estimate `ρ̂^τ` of `ρ` in (9.3.17), by Frisch–Waugh
`Σ y^τ_{t−1} y_t / Σ (y^τ_{t−1})²`. -/
noncomputable def dfRhoTau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, detrendSeq T y k * y (k + 1)) / ∑ k ∈ range T, detrendSeq T y k ^ 2

/-- The OLS residual of (9.3.17): `y_t − ρ̂^τ y_{t−1}` detrended on `(1, t − 1)`. -/
noncomputable def dfResidTau (T : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  detrendSeq T (fun j => y (j + 1) - dfRhoTau T y * y j) k

/-- `s² = (T − 3)⁻¹ Σ (residuals)²` for (9.3.17). -/
noncomputable def dfS2Tau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / ((T : ℝ) - 3)) * ∑ k ∈ range T, dfResidTau T y k ^ 2

/-- The `t`-value `t^τ = (ρ̂^τ − 1)/(s/√Σ (y^τ_{t−1})²)`. -/
noncomputable def dfTTau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoTau T y - 1) / (√(dfS2Tau T y) / √(∑ k ∈ range T, detrendSeq T y k ^ 2))

/-- The normal equations for the intercept and the trend of (9.3.17). -/
theorem dfTau_normal_one {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    ∑ k ∈ range T, dfResidTau T y k = 0 ∧ ∑ k ∈ range T, (k : ℝ) * dfResidTau T y k = 0 :=
  ⟨detrend_normal_one hT _, detrend_normal_t hT _⟩

/-- The normal equation for `y_{t−1}` of (9.3.17) (when `Σ (y^τ_{t−1})² ≠ 0`). -/
theorem dfTau_normal_y {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ)
    (h : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0) :
    ∑ k ∈ range T, dfResidTau T y k * y k = 0 := by
  have e1 : ∑ k ∈ range T, dfResidTau T y k * y k =
      ∑ k ∈ range T, dfResidTau T y k *
        (detrendSeq T y k + trendIntercept T y + trendSlope T y * k) := by
    exact sum_congr rfl fun k _ => by unfold detrendSeq; ring
  have e2 : ∀ k, dfResidTau T y k * (detrendSeq T y k + trendIntercept T y +
      trendSlope T y * k) = detrendSeq T y k * dfResidTau T y k +
        trendIntercept T y * dfResidTau T y k + trendSlope T y * ((k : ℝ) * dfResidTau T y k) :=
    fun k => by ring
  rw [e1, sum_congr rfl fun k _ => e2 k, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    (dfTau_normal_one hT y).1, (dfTau_normal_one hT y).2, mul_zero, mul_zero, add_zero,
    add_zero]
  set w : ℕ → ℝ := fun j => y (j + 1) - dfRhoTau T y * y j with hw
  have e3 : ∀ k, detrendSeq T y k * dfResidTau T y k = detrendSeq T y k *
      (w k - trendIntercept T w - trendSlope T w * k) := fun k => rfl
  rw [sum_congr rfl fun k _ => e3 k, detrend_sum_mul_sub hT y w]
  simp only [hw]
  rw [sum_congr rfl fun k _ => show detrendSeq T y k * (y (k + 1) - dfRhoTau T y * y k) =
    detrendSeq T y k * y (k + 1) - dfRhoTau T y * (detrendSeq T y k * y k) by ring,
    sum_sub_distrib, ← mul_sum, detrend_sum_mul_self hT]
  unfold dfRhoTau
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 3(a)** (p. 608):
`T(ρ̂^τ − 1) = [T⁻¹ Σ Δy_t y^τ_{t−1}] / [T⁻² Σ (y^τ_{t−1})²]`. -/
theorem exercise_9_3_a {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    (T : ℝ) * (dfRhoTau T y - 1) = urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have e : ∑ k ∈ range T, detrendSeq T y k * y (k + 1) =
      ∑ k ∈ range T, detrendSeq T y k ^ 2 +
        ∑ k ∈ range T, (y (k + 1) - y k) * detrendSeq T y k := by
    rw [← detrend_sum_mul_self hT, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold dfRhoTau urCross urSq
  rw [e]
  field_simp
  ring

/-- The detrended series is unchanged by adding `α + δ t` (any `T ≥ 2`), function form. -/
theorem detrendSeq_add_trend_fun {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) (α δ : ℝ) :
    detrendSeq T (fun j => ξ j + α + δ * j) = detrendSeq T ξ :=
  funext fun k => detrendSeq_add_trend hT ξ α δ k

/-- Hayashi, p. 583 (numerical invariance): adding `α + δ t` to `y_t` does not change `ρ̂^τ`. -/
theorem dfRhoTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfRhoTau T (fun j => y j + α + δ * j) = dfRhoTau T y := by
  unfold dfRhoTau
  rw [detrendSeq_add_trend_fun hT]
  congr 1
  have h := detrend_sum_mul_sub hT y (fun k => y (k + 1) + α + δ * ((k : ℝ) + 1)) (α + δ) δ
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← h]
  exact sum_congr rfl fun k _ => by ring

/-- Hayashi, p. 583: adding `α + δ t` to `y_t` does not change the residuals of (9.3.17). -/
theorem dfResidTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfResidTau T (fun j => y j + α + δ * j) = dfResidTau T y := by
  funext k
  unfold dfResidTau
  rw [dfRhoTau_add_trend hT]
  have e : (fun j : ℕ => (y (j + 1) + α + δ * ((j + 1 : ℕ) : ℝ)) -
      dfRhoTau T y * (y j + α + δ * j)) = fun j : ℕ => (y (j + 1) - dfRhoTau T y * y j) +
        (α + δ - dfRhoTau T y * α) + (δ - dfRhoTau T y * δ) * j := by
    funext j; push_cast; ring
  rw [e, detrendSeq_add_trend hT]

/-- Hayashi, p. 583 (numerical invariance): `t^τ` does not depend on `(α, δ)`. -/
theorem dfTTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfTTau T (fun j => y j + α + δ * j) = dfTTau T y := by
  unfold dfTTau dfS2Tau
  rw [dfRhoTau_add_trend hT, dfResidTau_add_trend hT, detrendSeq_add_trend_fun hT]

/-- The correction term of `s²` for (9.3.17), as a function of the moments: with
`G = z_T − m₀ − h(z_T − z_0) − r̄ (z_T − z_0)`, `E = (z_T − z_0)² + κ G²`. -/
noncomputable def dfTauE (v : DFSpace) : ℝ :=
  (v.1.2.1 - v.1.1) ^ 2 + v.2.2.2.1 *
    (v.1.2.1 - v.1.2.2.1 - v.2.2.2.2 * (v.1.2.1 - v.1.1) - v.2.2.1 * (v.1.2.1 - v.1.1)) ^ 2

/-- The correction term of `s²` for (9.3.11): `E = (z_T − z_0)²`. -/
noncomputable def dfMuE (v : DFSpace) : ℝ := (v.1.2.1 - v.1.1) ^ 2

/-- The residual sum of squares of (9.3.17): `s² = (q − h(E + f²/e))/(1 − 3h)` with
`e = T⁻²Σ(y^τ)²`, `f = T⁻¹ΣΔy y^τ` (`T ≥ 4`, `e ≠ 0`). -/
theorem dfTau_s2_eq {T : ℕ} (hT : 4 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    dfS2Tau T y = (incrSq T y - (1 / (T : ℝ)) *
      (dfTauE (baseStats T (fun k => y k / √(T : ℝ)), nuisStat T (incrSq T y)) +
        urCross T y (detrendSeq T y) ^ 2 / urSq T (detrendSeq T y))) /
      (1 - 3 * (1 / (T : ℝ))) := by
  have hT' : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hT2 : 2 ≤ T := by omega
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT3 : (T : ℝ) - 3 ≠ 0 := by linarith
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hρ := exercise_9_3_a hT2 y h
  set D : ℕ → ℝ := fun k => y (k + 1) - y k with hDdef
  set X := ∑ k ∈ range T, (y (k + 1) - y k) * detrendSeq T y k with hX
  set S := ∑ k ∈ range T, detrendSeq T y k ^ 2 with hSdef
  set Q := ∑ k ∈ range T, (y (k + 1) - y k) ^ 2 with hQ
  have hρ' : dfRhoTau T y - 1 = X / S := by
    have hc : urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) = (T : ℝ) * (X / S) := by
      unfold urCross urSq; rw [← hX, ← hSdef]; field_simp
    rw [hc] at hρ
    exact mul_left_cancel₀ hT0 hρ
  -- the residual is `Δ^τ − (ρ̂ − 1) y^τ`
  have he : ∀ k, dfResidTau T y k = detrendSeq T D k - (dfRhoTau T y - 1) * detrendSeq T y k := by
    intro k
    unfold dfResidTau
    rw [← detrendSeq_sub_smul]
    congr 1
    funext j
    simp only [hDdef]
    ring
  have hcross : ∑ k ∈ range T, detrendSeq T D k * detrendSeq T y k = X := by
    have h1 := detrend_sum_mul_sub hT2 y D (trendIntercept T D) (trendSlope T D)
    calc ∑ k ∈ range T, detrendSeq T D k * detrendSeq T y k
        = ∑ k ∈ range T, detrendSeq T y k * (D k - trendIntercept T D - trendSlope T D * k) :=
          sum_congr rfl fun k _ => by unfold detrendSeq; ring
      _ = ∑ k ∈ range T, detrendSeq T y k * D k := h1
      _ = X := sum_congr rfl fun k _ => by simp only [hDdef]; ring
  -- the detrended increments
  have hDsq : ∑ k ∈ range T, detrendSeq T D k ^ 2 =
      Q - (y T - y 0) ^ 2 / T - (T * y T - ∑ k ∈ range T, y k - y T + y 0
        - ((T : ℝ) - 1) / 2 * (y T - y 0)) ^ 2 / ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) := by
    rw [← detrend_sum_mul_self hT2 D]
    have e : ∀ k, detrendSeq T D k * D k =
        D k ^ 2 - trendIntercept T D * D k - trendSlope T D * ((k : ℝ) * D k) := fun k => by
      unfold detrendSeq; ring
    rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have hA : ∑ k ∈ range T, D k = y T - y 0 := smom_sum_diff T y
    have hB : ∑ k ∈ range T, (k : ℝ) * D k = T * y T - ∑ k ∈ range T, y k - y T + y 0 :=
      smom_sum_mul_diff T y
    unfold trendIntercept trendSlope lagMean
    rw [hA, hB]
    simp only [hDdef, ← hQ]
    field_simp
    ring
  have hSSR : ∑ k ∈ range T, dfResidTau T y k ^ 2 =
      ∑ k ∈ range T, detrendSeq T D k ^ 2 - X ^ 2 / S := by
    have e : ∀ k, dfResidTau T y k ^ 2 = detrendSeq T D k ^ 2
        - 2 * (dfRhoTau T y - 1) * (detrendSeq T D k * detrendSeq T y k)
        + (dfRhoTau T y - 1) ^ 2 * detrendSeq T y k ^ 2 := fun k => by rw [he k]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hcross, hρ', ← hSdef]
    field_simp
    ring
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hm0 : ∑ k ∈ range T, y k / √(T : ℝ) = (∑ k ∈ range T, y k) / √(T : ℝ) :=
    (sum_div _ _ _).symm
  unfold dfS2Tau incrSq urCross urSq dfTauE baseStats nuisStat
  simp only
  rw [hSSR, hDsq, hm0, ← hX, ← hSdef, ← hQ]
  set S0 := ∑ k ∈ range T, y k
  set u := √(T : ℝ)
  rw [← hu]
  have hu1 : (u ^ 2) ^ 2 - 1 ≠ 0 := by rw [hu]; exact hT1
  have hu4 : u ^ 4 - 1 ≠ 0 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact hu1
  have hu3 : u ^ 2 - 3 ≠ 0 := by rw [hu]; exact hT3
  field_simp
  ring

/-- `t^τ = [T⁻¹ Σ Δy_t y^τ_{t−1}] / (√(T⁻²Σ(y^τ_{t−1})²) s)`. -/
theorem dfTTau_eq {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    dfTTau T y = urCross T y (detrendSeq T y) /
      (√(urSq T (detrendSeq T y)) * √(dfS2Tau T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, detrendSeq T y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hρ := exercise_9_3_a hT y h
  have hρ' : dfRhoTau T y - 1 = urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) / T := by
    rw [← hρ]; field_simp
  unfold dfTTau
  rw [hρ']
  set S := ∑ k ∈ range T, detrendSeq T y k ^ 2 with hSdef
  have hr : 0 < √S := Real.sqrt_pos.2 hSp
  set r := √S with hrdef
  have hSr : S = r ^ 2 := (Real.sq_sqrt hSp.le).symm
  have hu : urSq T (detrendSeq T y) = r ^ 2 / T ^ 2 := by
    unfold urSq; rw [← hSdef, hSr]; ring
  have hsq : √(r ^ 2 / (T : ℝ) ^ 2) = r / T := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le, Real.sqrt_sq hTp.le]
  rw [hu, hsq]
  rcases eq_or_ne (√(dfS2Tau T y)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp


/-! ### Measurability -/

/-- The statistics of this module are measurable functions of the sample. -/
theorem dfTrend_measurable (T : ℕ) :
    Measurable (fun y : ℕ → ℝ => (T : ℝ) * (dfRhoMu T y - 1)) ∧
      Measurable (fun y : ℕ → ℝ => dfTMu T y) ∧
      Measurable (fun y : ℕ → ℝ => (T : ℝ) * (dfRhoTau T y - 1)) ∧
      Measurable (fun y : ℕ → ℝ => dfTTau T y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dfRhoMu demeanSeq lagMean
    fun_prop
  · unfold dfTMu dfS2Mu dfResidMu dfAlphaMu dfRhoMu demeanSeq lagMean
    fun_prop
  · unfold dfRhoTau detrendSeq trendIntercept trendSlope lagMean
    fun_prop
  · unfold dfTTau dfS2Tau dfResidTau dfRhoTau detrendSeq trendIntercept trendSlope lagMean
    fun_prop

/-! ### Propositions 9.4 and 9.5 -/

/-- `DF^μ_ρ = ½([W^μ(1)]² − [W^μ(0)]² − 1)/∫₀¹ (W^μ)²`, (9.3.13). -/
noncomputable def dfRhoMuLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) / wSqInt (demeanPath f)

/-- `DF^μ_t = ½([W^μ(1)]² − [W^μ(0)]² − 1)/√(∫₀¹ (W^μ)²)`, (9.3.14). -/
noncomputable def dfTMuLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) / √(wSqInt (demeanPath f))

/-- `DF^τ_ρ = ½([W^τ(1)]² − [W^τ(0)]² − 1)/∫₀¹ (W^τ)²`, (9.3.19). -/
noncomputable def dfRhoTauLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1)) / wSqInt (detrendPath f)

/-- `DF^τ_t = ½([W^τ(1)]² − [W^τ(0)]² − 1)/√(∫₀¹ (W^τ)²)`, (9.3.20). -/
noncomputable def dfTTauLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1)) / √(wSqInt (detrendPath f))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The DF `ρ^μ` statistic for a general driftless I(1) process satisfying the FCLT (`λ ≠ 0`):
`T(ρ̂^μ − 1) ⇒ ((λ²/2)([W^μ(1)]² − [W^μ(0)]²) − γ₀/2)/(λ²∫(W^μ)²)`. -/
theorem df_rhoMu_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => ξ k ω) - 1)) atTop
      (fun f => (lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2) /
        (lam ^ 2 * wSqInt (demeanPath f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_prop92Map)))
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_demeanPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hL := df_rho_generic hξm lam γ0 hF hq ha hb ha0
    (R := fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => ξ k ω) - 1))
    (fun T => (dfTrend_measurable T).1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    exact exercise_9_2_a (by omega) _ hω

/-- The DF `t^μ` statistic for a general driftless I(1) process satisfying the FCLT
(`λ ≠ 0`, `γ₀ > 0`). -/
theorem df_tMu_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTMu T (fun k => ξ k ω)) atTop
      (fun f => (lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2) /
        (√(lam ^ 2 * wSqInt (demeanPath f)) * √γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_prop92Map)))
  have hE : Continuous dfMuE := by unfold dfMuE; fun_prop
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.1 ≤ 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_demeanPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    have hw : 0 ≤ wSqInt (demeanPath f) :=
      intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    have : lam ^ 2 * wSqInt (demeanPath f) = 0 := le_antisymm hf (by positivity)
    exact (mul_eq_zero.1 this).resolve_left hl2.ne'
  have hL := df_t_generic hξm lam hγ hF hq ha hb hE 2 ha0
    (R := fun (T : ℕ) ω => dfTMu T (fun k => ξ k ω))
    (fun T => (dfTrend_measurable T).2.1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 3] with T hT ω hω
    rw [← prop92Stats_eq_map (by omega)] at hω
    simp only [dfTMap]
    rw [← prop92Stats_eq_map (by omega)]
    simp only [nuisStat, dfMuE, baseStats]
    rw [dfTMu_eq (by omega) _ hω, dfMu_s2_eq hT _ hω]
    rfl

/-- The DF `ρ^τ` statistic for a general driftless I(1) process satisfying the FCLT. -/
theorem df_rhoTau_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => ξ k ω) - 1)) atTop
      (fun f => (lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) /
        (lam ^ 2 * wSqInt (detrendPath f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.2.2.1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_detrendPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hL := df_rho_generic hξm lam γ0 hF hq ha hb ha0
    (R := fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => ξ k ω) - 1))
    (fun T => (dfTrend_measurable T).2.2.1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    exact exercise_9_3_a hT _ hω

/-- The DF `t^τ` statistic for a general driftless I(1) process satisfying the FCLT
(`λ ≠ 0`, `γ₀ > 0`). -/
theorem df_tTau_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTTau T (fun k => ξ k ω)) atTop
      (fun f => (lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) /
        (√(lam ^ 2 * wSqInt (detrendPath f)) * √γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hE : Continuous dfTauE := by unfold dfTauE; fun_prop
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.2.2.1 ≤ 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_detrendPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    have hw : 0 ≤ wSqInt (detrendPath f) :=
      intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    have : lam ^ 2 * wSqInt (detrendPath f) = 0 := le_antisymm hf (by positivity)
    exact (mul_eq_zero.1 this).resolve_left hl2.ne'
  have hL := df_t_generic hξm lam hγ hF hq ha hb hE 3 ha0
    (R := fun (T : ℕ) ω => dfTTau T (fun k => ξ k ω))
    (fun T => (dfTrend_measurable T).2.2.2.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 4] with T hT ω hω
    rw [← prop92Stats_eq_map (by omega)] at hω
    simp only [dfTMap]
    rw [← prop92Stats_eq_map (by omega)]
    rw [dfTTau_eq (by omega) _ hω, dfTau_s2_eq hT _ hω]
    rfl

/-- The random-walk FCLT hypotheses, collected: for `y_k = y_0 + e_0 + ⋯ + e_{k−1}` with i.i.d.
increments, `polygonal T (y/√T) ⇒ σW` and `T⁻¹Σ(Δy)² →p σ²`. -/
theorem df_rw_hyps [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    (∀ k, Measurable (y k)) ∧
    (haveI := isProbabilityMeasure_wienerMeasure;
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => y k ω / √(T : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure) ∧
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => y k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => y0 ω + ∑ i ∈ range k, e i ω := funext (hy k)
    rw [this]
    exact hy0.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := y) (R := fun _ _ => 0) 1 hy0 (fun _ => measurable_const)
    (fun k ω => by rw [hy, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  exact ⟨hym, hF, prop92_rw_incrSq he hL hy⟩

/-- **Proposition 9.4, DF `ρ^μ` statistic** (Hayashi, p. 579): for a driftless random walk with
i.i.d. increments and any initial value (`y_0 = α + z_0`), the regression of `y_t` on
`(1, y_{t−1})` gives `T(ρ̂^μ − 1) ⇒ DF^μ_ρ`. -/
theorem prop_9_4_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => y k ω) - 1)) atTop
      dfRhoMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hym, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 hy
  have h := df_rhoMu_of_fclt hym (Real.sqrt_pos.2 hσ).ne' _ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [dfRhoMuLimit, Real.sq_sqrt hσ.le]
  rcases eq_or_ne (wSqInt (demeanPath f)) 0 with hw | hw
  · simp [hw]
  · field_simp

/-- **Proposition 9.4, DF `t^μ` statistic** (Hayashi, p. 580): `t^μ ⇒ DF^μ_t`. -/
theorem prop_9_4_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTMu T (fun k => y k ω)) atTop
      dfTMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hym, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 hy
  have h := df_tMu_of_fclt hym (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P
  have hs : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  simp only [dfTMuLimit, hs]
  rw [Real.sqrt_mul hσ.le]
  have hsp : 0 < √σ2 := Real.sqrt_pos.2 hσ
  rcases eq_or_ne (√(wSqInt (demeanPath f))) 0 with hw0 | hw0
  · simp [hw0]
  · field_simp
    rw [hs]
    ring

/-- **Proposition 9.5, DF `ρ^τ` statistic** (Hayashi, p. 582): for a random walk with or
without drift, `y_t = y_0 + δ t + ε_1 + ⋯ + ε_t`, with i.i.d. increments and any initial value,
the regression of `y_t` on `(1, t, y_{t−1})` gives `T(ρ̂^τ − 1) ⇒ DF^τ_ρ`. -/
theorem prop_9_5_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    (δ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + δ * k + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => y k ω) - 1)) atTop
      dfRhoTauLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set ξ : ℕ → Ω → ℝ := fun k ω => y0 ω + ∑ i ∈ range k, e i ω with hξ
  obtain ⟨hξm, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 (y := ξ) fun k ω => rfl
  have h := df_rhoTau_of_fclt hξm (Real.sqrt_pos.2 hσ).ne' _ hF hq
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => ξ k ω + 0 + δ * k := funext fun ω => by rw [hy]; simp only [hξ]; ring
    rw [this]
    exact ((hξm k).add measurable_const).add measurable_const
  refine p92_congr_eventually (h.congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun f => ?_)) (fun T => ((dfTrend_measurable T).2.2.1.comp
      (measurable_pi_iff.2 hym)).aemeasurable) ?_
  · simp only [dfRhoTauLimit, Real.sq_sqrt hσ.le]
    rcases eq_or_ne (wSqInt (detrendPath f)) 0 with hw | hw
    · simp [hw]
    · field_simp
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    have e : (fun k => y k ω) = fun k => ξ k ω + 0 + δ * k := funext fun k => by
      rw [hy]; simp only [hξ]; ring
    rw [e, dfRhoTau_add_trend hT]

/-- **Proposition 9.5, DF `t^τ` statistic** (Hayashi, p. 582): `t^τ ⇒ DF^τ_t` for a random walk
with or without drift. -/
theorem prop_9_5_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    (δ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + δ * k + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTTau T (fun k => y k ω)) atTop
      dfTTauLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set ξ : ℕ → Ω → ℝ := fun k ω => y0 ω + ∑ i ∈ range k, e i ω with hξ
  obtain ⟨hξm, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 (y := ξ) fun k ω => rfl
  have h := df_tTau_of_fclt hξm (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => ξ k ω + 0 + δ * k := funext fun ω => by rw [hy]; simp only [hξ]; ring
    rw [this]
    exact ((hξm k).add measurable_const).add measurable_const
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P
  have hs : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  refine p92_congr_eventually (h.congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun f => ?_)) (fun T => ((dfTrend_measurable T).2.2.2.comp
      (measurable_pi_iff.2 hym)).aemeasurable) ?_
  · simp only [dfTTauLimit, hs]
    rw [Real.sqrt_mul hσ.le]
    have hsp : 0 < √σ2 := Real.sqrt_pos.2 hσ
    rcases eq_or_ne (√(wSqInt (detrendPath f))) 0 with hw0 | hw0
    · simp [hw0]
    · field_simp
      rw [hs]
      ring
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    have e : (fun k => y k ω) = fun k => ξ k ω + 0 + δ * k := funext fun k => by
      rw [hy]; simp only [hξ]; ring
    rw [e, dfTTau_add_trend hT]

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear I(0) processes and the Beveridge–Nelson decomposition

Hayashi, *Econometrics*, §9.2, pp. 563–566: Definition 9.2 (linear I(0) processes,
(9.2.1)–(9.2.3)), the Beveridge–Nelson identity (9.2.5)–(9.2.6), Proposition 9.1 and (9.2.7),
Analytical Exercise 7 and Review Questions 9.2.1 and 9.2.3.

The MA(∞) process `u_t = Σ_j ψ_j ε_{t−j}` is F5's pointwise series `asFilt ψ ε t` (almost
surely absolutely convergent, strictly stationary and ergodic for i.i.d. `ε`: F5's
`prop_6_1_d`, `theorem_14_6`).

* `IsOneSummable ψ`: `Σ_j j|ψ_j| < ∞`, (9.2.3a); `psiOne ψ = ψ(1) = Σ_j ψ_j`.
* `bnAlpha ψ j = α_j = −(ψ_{j+1} + ψ_{j+2} + ⋯)`, (9.2.5).
* `exercise_9_7`: one-summability gives `Σ_j |α_j| ≤ Σ_j j|ψ_j| < ∞` (Analytical Exercise 7).
* `eq_9_2_5`: the coefficients of `ψ(L) = ψ(1) + (1 − L)α(L)`: `ψ_0 = ψ(1) + α_0`,
  `ψ_j = α_j − α_{j−1}` (`j ≥ 1`).
* `bn_series_eq`, `eq_9_2_6`: `u_t = ψ(1) ε_t + η_t − η_{t−1}` with `η_t = α(L) ε_t`, wherever
  the three series converge absolutely, hence almost surely (`eq_9_2_6_ae`).
* `prop_9_1`: `u_1 + ⋯ + u_t = ψ(1)(ε_1 + ⋯ + ε_t) + η_t − η_0` almost surely, with `η`
  strictly stationary and ergodic (`prop_9_1_eta`); (9.2.7) adds `δ t + ξ_0` (`eq_9_2_7`).
* Review Questions 9.2.1 (`review_9_2_1_ma1`, `review_9_2_1_ar1`) and 9.2.3 (`review_9_2_3`:
  the stationary component of `u_t = ψ_0 ε_t − 2ε_{t−1} + ε_{t−2}` has `α(1) = 0`, so its
  long-run variance `σ² α(1)²` is zero).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.ErgodicStationary

/-- Hayashi, (9.2.3a), p. 564: the one-summability condition `Σ_j j|ψ_j| < ∞`. -/
def IsOneSummable (ψ : ℕ → ℝ) : Prop := Summable fun j : ℕ => (j : ℝ) * |ψ j|

/-- `ψ(1) = Σ_j ψ_j`. -/
noncomputable def psiOne (ψ : ℕ → ℝ) : ℝ := ∑' j, ψ j

/-- Hayashi, (9.2.5), p. 564: the Beveridge–Nelson coefficients
`α_j = −(ψ_{j+1} + ψ_{j+2} + ⋯)`. -/
noncomputable def bnAlpha (ψ : ℕ → ℝ) (j : ℕ) : ℝ := -∑' i, ψ (i + (j + 1))

/-- One-summability implies absolute summability. -/
theorem bn_abs_summable {ψ : ℕ → ℝ} (h : IsOneSummable ψ) : Summable fun j => |ψ j| := by
  have h1 : Summable fun j => ((j + 1 : ℕ) : ℝ) * |ψ (j + 1)| :=
    (summable_nat_add_iff 1).2 h
  refine (summable_nat_add_iff 1).1 (h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_)
  have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact le_mul_of_one_le_left (abs_nonneg _) this

/-- The tail `Σ_{n>j} |ψ_n|` written as a sum over all `n` with an indicator. -/
theorem bn_tail_eq {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) :
    ∑' i, |ψ (i + (j + 1))| = ∑' n, if j < n then |ψ n| else 0 := by
  have hs : Summable fun n => if j < n then |ψ n| else 0 :=
    hψ.of_nonneg_of_le (fun n => by split_ifs <;> simp) fun n => by
      split_ifs <;> simp
  rw [← hs.sum_add_tsum_nat_add (j + 1)]
  have h0 : ∑ n ∈ range (j + 1), (if j < n then |ψ n| else 0) = 0 :=
    sum_eq_zero fun n hn => by
      have : ¬ j < n := by have := mem_range.1 hn; omega
      simp [this]
  rw [h0, zero_add]
  exact tsum_congr fun i => by simp [show j < i + (j + 1) by omega]

/-- Hayashi, **Analytical Exercise 7** (p. 611): under one-summability `α(L)` is absolutely
summable, `Σ_j |α_j| ≤ Σ_j Σ_{i>j} |ψ_i| = Σ_i i|ψ_i|`. -/
theorem exercise_9_7 {ψ : ℕ → ℝ} (h : IsOneSummable ψ) :
    Summable (fun j => |bnAlpha ψ j|) ∧ ∑' j, |bnAlpha ψ j| ≤ ∑' j : ℕ, (j : ℝ) * |ψ j| := by
  have hψ := bn_abs_summable h
  set τ : ℕ → ℝ := fun j => ∑' i, |ψ (i + (j + 1))| with hτ
  have hα : ∀ j, |bnAlpha ψ j| ≤ τ j := fun j => by
    unfold bnAlpha
    rw [abs_neg, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [Real.norm_eq_abs] using (summable_nat_add_iff (j + 1)).2 hψ
    · simp only [Real.norm_eq_abs, hτ]
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => tsum_nonneg fun _ => abs_nonneg _
  have hpart : ∀ J, ∑ j ∈ range J, τ j ≤ ∑' n : ℕ, (n : ℝ) * |ψ n| := by
    intro J
    have e : ∑ j ∈ range J, τ j = ∑' n, ∑ j ∈ range J, (if j < n then |ψ n| else 0) := by
      simp only [hτ, bn_tail_eq hψ]
      rw [Summable.tsum_finsetSum]
      intro j _
      exact hψ.of_nonneg_of_le (fun n => by split_ifs <;> simp) fun n => by split_ifs <;> simp
    rw [e]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ h
    · rw [← sum_filter]
      calc ∑ j ∈ (range J).filter (fun j => j < n), |ψ n|
          = (((range J).filter (fun j => j < n)).card : ℝ) * |ψ n| := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * |ψ n| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have : ((range J).filter (fun j => j < n)) ⊆ range n := fun j hj => by
              simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
            exact_mod_cast (card_le_card this).trans (card_range n).le
    · exact h.of_nonneg_of_le (fun n => sum_nonneg fun j _ => by split_ifs <;> simp)
        fun n => by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have : ((range J).filter (fun j => j < n)) ⊆ range n := fun j hj => by
            simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (card_le_card this).trans (card_range n).le
  have hsτ : Summable τ := summable_of_sum_range_le hτ0 hpart
  refine ⟨hsτ.of_nonneg_of_le (fun _ => abs_nonneg _) hα, ?_⟩
  exact (Summable.tsum_le_tsum hα (hsτ.of_nonneg_of_le (fun _ => abs_nonneg _) hα) hsτ).trans
    (Real.tsum_le_of_sum_range_le hτ0 hpart)

/-- Hayashi, (9.2.5), p. 564, coefficient form of `ψ(L) = ψ(1) + (1 − L)α(L)`:
`ψ_0 = ψ(1) + α_0` and `ψ_{j+1} = α_{j+1} − α_j`. -/
theorem eq_9_2_5 {ψ : ℕ → ℝ} (hψ : Summable ψ) :
    ψ 0 = psiOne ψ + bnAlpha ψ 0 ∧ ∀ j, ψ (j + 1) = bnAlpha ψ (j + 1) - bnAlpha ψ j := by
  refine ⟨?_, fun j => ?_⟩
  · unfold psiOne bnAlpha
    rw [hψ.tsum_eq_zero_add]
    ring
  · unfold bnAlpha
    have hs : Summable fun i => ψ (i + (j + 1)) := (summable_nat_add_iff (j + 1)).2 hψ
    rw [hs.tsum_eq_zero_add]
    have e : ∀ i, ψ (i + 1 + (j + 1)) = ψ (i + (j + 1 + 1)) := fun i => by
      congr 1; omega
    simp only [e, zero_add]
    ring

/-- The Beveridge–Nelson identity for a series: if `Σ ψ_j x_j`, `Σ α_j x_j` and
`Σ α_j x_{j+1}` converge, then `Σ_j ψ_j x_j = ψ(1) x_0 + Σ_j α_j x_j − Σ_j α_j x_{j+1}`. -/
theorem bn_series_eq {ψ : ℕ → ℝ} (hψ : Summable ψ) {x : ℕ → ℝ}
    (h1 : Summable fun j => ψ j * x j) (h2 : Summable fun j => bnAlpha ψ j * x j)
    (h3 : Summable fun j => bnAlpha ψ j * x (j + 1)) :
    ∑' j, ψ j * x j = psiOne ψ * x 0 + ∑' j, bnAlpha ψ j * x j -
      ∑' j, bnAlpha ψ j * x (j + 1) := by
  obtain ⟨h0, hs⟩ := eq_9_2_5 hψ
  rw [h1.tsum_eq_zero_add, h2.tsum_eq_zero_add]
  have e : ∀ j, ψ (j + 1) * x (j + 1) =
      bnAlpha ψ (j + 1) * x (j + 1) - bnAlpha ψ j * x (j + 1) := fun j => by rw [hs j]; ring
  simp only [e]
  rw [Summable.tsum_sub ((summable_nat_add_iff 1).2 h2) h3, h0]
  ring

/-- Hayashi, (9.2.6), p. 565, pointwise: `u_t = ψ(1) ε_t + η_t − η_{t−1}` with
`u = asFilt ψ ε`, `η = asFilt α ε`, wherever the three series converge. -/
theorem eq_9_2_6 {ψ : ℕ → ℝ} (hψ : Summable ψ) {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω)
    (h1 : Summable fun j : ℕ => ψ j * ε (t - j) ω)
    (h2 : Summable fun j : ℕ => bnAlpha ψ j * ε (t - j) ω)
    (h3 : Summable fun j : ℕ => bnAlpha ψ j * ε (t - 1 - j) ω) :
    asFilt ψ ε t ω = psiOne ψ * ε t ω + asFilt (bnAlpha ψ) ε t ω -
      asFilt (bnAlpha ψ) ε (t - 1) ω := by
  have e : ∀ j : ℕ, ε (t - 1 - j) ω = ε (t - ((j + 1 : ℕ) : ℤ)) ω := fun j => by
    congr 1; push_cast; ring
  have h3' : Summable fun j : ℕ => bnAlpha ψ j * ε (t - ((j + 1 : ℕ) : ℤ)) ω := by
    simpa only [e] using h3
  have h := bn_series_eq hψ (x := fun j : ℕ => ε (t - j) ω) h1 h2 h3'
  unfold asFilt
  simp only [Nat.cast_zero, sub_zero] at h
  rw [h]
  congr 1
  exact tsum_congr fun j => by rw [e]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The three series of (9.2.6) converge absolutely almost surely when `ε` is strictly
stationary and integrable and `ψ` is one-summable. -/
theorem bn_summable_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => ψ j * ε (t - j) ω) ∧
      Summable (fun j : ℕ => bnAlpha ψ j * ε (t - j) ω) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [(theorem_14_3 hε hst hint (bn_abs_summable h)).1 t,
    (theorem_14_3 hε hst hint (exercise_9_7 h).1).1 t] with ω h1 h2
  exact ⟨h1.of_abs, h2.of_abs⟩

/-- Hayashi, (9.2.6), p. 565, almost surely: `u_t = ψ(1) ε_t + η_t − η_{t−1}` for every `t`. -/
theorem eq_9_2_6_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, asFilt ψ ε t ω = psiOne ψ * ε t ω + asFilt (bnAlpha ψ) ε t ω -
      asFilt (bnAlpha ψ) ε (t - 1) ω := by
  filter_upwards [bn_summable_ae hε hst hint h] with ω hω t
  exact eq_9_2_6 (bn_abs_summable h).of_abs ε t ω (hω t).1 (hω t).2 (hω (t - 1)).2

/-- **Proposition 9.1 (Beveridge–Nelson decomposition)** (Hayashi, p. 565): for a zero-mean
linear I(0) process `u = ψ(L)ε` with one-summable `ψ` and strictly stationary integrable `ε`,
almost surely, for every `t ≥ 0`,
`u_1 + ⋯ + u_t = ψ(1)(ε_1 + ⋯ + ε_t) + η_t − η_0` with `η_t = α(L) ε_t`. -/
theorem prop_9_1 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω =
      psiOne ψ * ∑ s ∈ range t, ε ((s : ℤ) + 1) ω + asFilt (bnAlpha ψ) ε t ω -
        asFilt (bnAlpha ψ) ε 0 ω := by
  filter_upwards [eq_9_2_6_ae hε hst hint h] with ω hω t
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, hω ((n : ℤ) + 1)]
    push_cast
    ring_nf

/-- Proposition 9.1: `η_t = α(L) ε_t` is strictly stationary and ergodic (Proposition 6.1(d),
F5's `theorem_14_6`, since `α` is absolutely summable by Analytical Exercise 7). -/
theorem prop_9_1_eta [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hint : Integrable (ε 0) P)
    {ψ : ℕ → ℝ} (h : IsOneSummable ψ) :
    IsStrictlyStationary P (asFilt (bnAlpha ψ) ε) ∧ IsErgodicProc P (asFilt (bnAlpha ψ) ε) :=
  (theorem_14_6 hε hst herg hint (exercise_9_7 h).1).2

/-- Hayashi, (9.2.7), p. 565: with `Δξ_t = δ + u_t`,
`ξ_t = δ t + ψ(1)(ε_1 + ⋯ + ε_t) + η_t + (ξ_0 − η_0)` almost surely. -/
theorem eq_9_2_7 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) (δ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + δ * t + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ξ t ω = δ * t + psiOne ψ * ∑ s ∈ range t, ε ((s : ℤ) + 1) ω +
      asFilt (bnAlpha ψ) ε t ω + (ξ 0 ω - asFilt (bnAlpha ψ) ε 0 ω) := by
  filter_upwards [prop_9_1 hε hst hint h] with ω hω t
  rw [hξ, hω]
  ring

/-! ### Review Questions 9.2.1 and 9.2.3 -/

/-- Hayashi, **Review Question 9.2.1** (p. 572), `ψ(L) = 1 + ψ₁L`: `ψ(1) = 1 + ψ₁`,
`α_0 = −ψ₁`, `α_j = 0` for `j ≥ 1`, and (9.2.5) holds. -/
theorem review_9_2_1_ma1 (ψ1 : ℝ) :
    let ψ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then ψ1 else 0
    psiOne ψ = 1 + ψ1 ∧ bnAlpha ψ 0 = -ψ1 ∧ (∀ j, 1 ≤ j → bnAlpha ψ j = 0) ∧
      ψ 0 = psiOne ψ + bnAlpha ψ 0 ∧ ∀ j, ψ (j + 1) = bnAlpha ψ (j + 1) - bnAlpha ψ j := by
  intro ψ
  have hψs : Summable ψ := summable_of_ne_finset_zero (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj
    simp only [ψ, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  have h1 : psiOne ψ = 1 + ψ1 := by
    unfold psiOne
    rw [tsum_eq_sum (s := range 2) fun j hj => by
      simp only [mem_range, not_lt] at hj
      simp only [ψ, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]]
    simp [ψ, sum_range_succ]
  have hα : ∀ j, bnAlpha ψ j = if j = 0 then -ψ1 else 0 := fun j => by
    unfold bnAlpha
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [tsum_eq_single 0 fun i hi => by simp [ψ, hi]]
      simp [ψ]
    · have hz : (fun i => ψ (i + (j + 1))) = fun _ => 0 := funext fun i => by
        simp [ψ, show i + (j + 1) ≠ 1 by omega]
      rw [hz, tsum_zero]
      simp [show j ≠ 0 by omega]
  obtain ⟨h5a, h5b⟩ := eq_9_2_5 hψs
  exact ⟨h1, by rw [hα]; simp, fun j hj => by rw [hα]; simp [show j ≠ 0 by omega], h5a, h5b⟩

/-- Hayashi, **Review Question 9.2.1** (p. 572), `ψ(L) = (1 − φL)⁻¹`, `|φ| < 1`:
`ψ(1) = 1/(1 − φ)` and `α_j = −φ^{j+1}/(1 − φ)`. -/
theorem review_9_2_1_ar1 {φ : ℝ} (hφ : |φ| < 1) :
    psiOne (fun j => φ ^ j) = 1 / (1 - φ) ∧
      ∀ j, bnAlpha (fun j => φ ^ j) j = -(φ ^ (j + 1) / (1 - φ)) := by
  have h1 : 1 - φ ≠ 0 := by linarith [le_abs_self φ]
  refine ⟨?_, fun j => ?_⟩
  · unfold psiOne
    rw [tsum_geometric_of_abs_lt_one hφ, one_div]
  · unfold bnAlpha
    simp only [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hφ]
    field_simp

/-- Hayashi, **Review Question 9.2.3** (p. 572): for `u_t = ψ_0 ε_t − 2ε_{t−1} + ε_{t−2}`,
`α_0 = 1`, `α_1 = −1`, `α_j = 0` for `j ≥ 2`, so `α(1) = Σ_j α_j = 0` and the long-run variance
`σ² α(1)²` of the stationary component `η_t = ε_t − ε_{t−1}` is zero. -/
theorem review_9_2_3 (ψ0 : ℝ) :
    let ψ : ℕ → ℝ := fun j => if j = 0 then ψ0 else if j = 1 then -2 else if j = 2 then 1 else 0
    bnAlpha ψ 0 = 1 ∧ bnAlpha ψ 1 = -1 ∧ (∀ j, 2 ≤ j → bnAlpha ψ j = 0) ∧
      ∑' j, bnAlpha ψ j = 0 := by
  intro ψ
  have hz : ∀ i, 3 ≤ i → ψ i = 0 := fun i hi => by
    simp [ψ, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hα : ∀ j, bnAlpha ψ j = if j = 0 then 1 else if j = 1 then -1 else 0 := fun j => by
    unfold bnAlpha
    rw [tsum_eq_sum (s := range 2) fun i hi => by
      simp only [mem_range, not_lt] at hi; exact hz _ (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h
    · subst h; simp [ψ]; norm_num
    · subst h; simp [ψ]
    · rw [hz (j + 1) (by omega), hz (1 + (j + 1)) (by omega)]
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  refine ⟨by rw [hα]; simp, by rw [hα]; simp, fun j hj => by
    rw [hα]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega], ?_⟩
  rw [tsum_eq_sum (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj
    rw [hα]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega]]
  simp [sum_range_succ, hα]

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 9.2 for linear I(1) processes

Hayashi, *Econometrics*, §9.2, pp. 564–572: Proposition 9.2 in the book's generality, a driftless
I(1) process `ξ_t = ξ_0 + u_1 + ⋯ + u_t` whose increments are a linear I(0) process
`u_t = ψ(L) ε_t` (Definition 9.2) with one-summable `ψ` and independent white noise `ε`.

The proof is the book's: by the Beveridge–Nelson decomposition (Proposition 9.1)
`ξ_t = ξ_0 + ψ(1)(ε_1 + ⋯ + ε_t) + (η_t − η_0)`. The stochastic trend obeys Donsker's FCLT
(`fclt_iid`); the stationary component is negligible because a stationary `L²` sequence has
`max_{t ≤ T} |η_t| = o_p(√T)` (F4's `theorem_6_15`, applied to the identically distributed
`η_t`); so `ξ/√T ⇒ λW` with `λ = ψ(1)σ` (`fclt_linearI1`), the square root of the long-run
variance `λ² = σ² ψ(1)²` of (9.2.4). The ergodic theorem (F5's `ergthm_comp`) gives
`T⁻¹ Σ (Δξ_t)² → γ₀ = Var(u_t)`. `prop_9_2_of_fclt` then gives the joint convergence
(`prop_9_2`), and the Dickey–Fuller corollaries give Review Question 9.3.2 (`review_9_3_2`).

Non-vacuity: `li1_instance`, i.i.d. standard Gaussian `ε` and the AR(1) coefficients
`ψ_j = φ^j`, `|φ| < 1`, which are one-summable with `ψ(1) = 1/(1 − φ) ≠ 0`.
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The pointwise MA(∞) series is measurable. -/
theorem li1_measurable_asFilt {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (a : ℕ → ℝ)
    (t : ℤ) : Measurable (asFilt a ε t) := by
  have e : asFilt a ε t = (fun z : ℕ → ℝ => ∑' j, a j * z j) ∘
      (fun ω => fun j : ℕ => ε (t - j) ω) := rfl
  rw [e]
  exact (as_measurable_coeff a).comp (measurable_pi_iff.2 fun j => hε _)

/-- The pointwise MA(∞) series of i.i.d. white noise with absolutely summable coefficients is
square integrable (it is a.s. the mean-square limit, F5's `prop_6_1_d`). -/
theorem li1_memLp_asFilt [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) : MemLp (asFilt a ε t) 2 P := by
  have h := (prop_6_1_d hε hind hid hwn ha 0).2.2 t
  have hm := (prop_6_1_a hwn ha 0).1.1 t
  refine hm.ae_eq (h.symm.trans (ae_of_all _ fun ω => ?_))
  simp only [zero_add]

omit [MeasurableSpace Ω] in
/-- `maxNorm` is bounded by any bound of the terms. -/
theorem li1_maxNorm_le {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i < n, ‖Y i ω‖ ≤ c) : maxNorm Y n ω ≤ c := by
  unfold maxNorm
  have : (range n).sup (fun i => ‖Y i ω‖₊) ≤ ⟨c, hc⟩ :=
    Finset.sup_le fun i hi => by
      have := h i (mem_range.1 hi)
      exact_mod_cast this
  exact_mod_cast this

/-- If `(1/n) Σ_{k<n} v_k → L` then `(1/n) Σ_{k<n} v_{k+1} → L`. -/
theorem li1_cesaro_shift {v : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ range n, v (k + 1)) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ∑ k ∈ range (n + 1), v k) atTop (𝓝 L) := by
    have := h.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have h3 : Tendsto (fun n : ℕ => v 0 * (1 / (n : ℝ))) atTop (𝓝 (v 0 * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
  have h4 := (h2.mul h1).sub h3
  rw [one_mul, mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sum_range_succ']
  field_simp
  ring

/-- **The FCLT for linear I(1) processes** (Hayashi, (9.2.8)–(9.2.9) and p. 572): for
`ξ_t = ξ_0 + u_1 + ⋯ + u_t`, `u = ψ(L)ε` with one-summable `ψ` and i.i.d. white noise `ε`,
`σ² = E ε² > 0`, the partial-sum process `polygonal T (ξ/√T)` converges to `λ W`,
`λ = ψ(1) σ`. -/
theorem fclt_linearI1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ0 : Measurable (ξ 0))
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  -- the i.i.d. innovations `e_i = ε_{i+1}`
  set e : ℕ → Ω → ℝ := fun i => ε ((i : ℤ) + 1) with he_def
  have he : RandomSample P e := ⟨fun i => hε _,
    hind.precomp (g := fun i : ℕ => (i : ℤ) + 1) fun a b h => by
      have : (a : ℤ) = b := by linarith
      exact_mod_cast this,
    fun i => (hid _).trans (hid 1).symm⟩
  have hL : MemLp (e 0) 2 P := hwn.1.1 _
  have h0 : ∫ ω, e 0 ω ∂P = 0 := hwn.2.1 _
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = ∫ ω, ε 0 ω ^ 2 ∂P :=
    ((hid _).comp (measurable_id.pow_const 2)).integral_eq
  -- the stationary component
  set η : ℤ → Ω → ℝ := asFilt (bnAlpha ψ) ε with hη
  have hηm : ∀ t, Measurable (η t) := li1_measurable_asFilt hε _
  have hηst := (prop_9_1_eta hε hst herg hint hψ).1
  set R : ℕ → Ω → ℝ := fun k ω => η k ω - η 0 ω with hR_def
  set ξ' : ℕ → Ω → ℝ := fun k ω => ξ 0 ω + psiOne ψ * ∑ i ∈ range k, e i ω + R k ω with hξ'
  have hBN : ∀ᵐ ω ∂P, ∀ k, ξ k ω = ξ' k ω := by
    filter_upwards [prop_9_1 hε hst hint hψ] with ω hω k
    rw [hξ, hω k]
    simp only [hξ', hR_def, he_def, hη]
    ring
  -- negligibility of the stationary component
  have hR : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω)
      atTop 0 := by
    set η' : ℕ → Ω → ℝ := fun n => η n with hη'
    have hidη : ∀ i, IdentDistrib (fun ω => ‖η' i ω‖) (fun ω => ‖η' 0 ω‖) P P := fun i =>
      (stat_identDistrib hηm hηst (i : ℤ)).comp measurable_norm
    have hL2 : MemLp (η 0) 2 P :=
      li1_memLp_asFilt hε hind hid hwn (exercise_9_7 hψ).1 0
    have hint2 : Integrable (fun ω => ‖η' 0 ω‖ ^ (2 : ℝ)) P := by
      have := hL2.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [hη'] using this
    have h615 := theorem_6_15 (fun i => (hηm i).norm) (r := 2) (by norm_num)
      (maxbound_asympUI_of_identDistrib hidη hint2)
    have hc := h615.comp (tendsto_add_atTop_nat 1)
    have hY0 : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * |η 0 ω|) atTop 0 := by
      refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
        (continuous_abs.measurable.comp (hηm 0))).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have h1 : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const |η 0 ω|
    have hc2 : TendstoInMeasure P (fun (T : ℕ) ω => √2 * (((T + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)⁻¹) *
        maxNorm η' (T + 1) ω)) atTop 0 := by
      have h := theorem_6_6 (c := (0 : ℝ)) hc (g := fun x => √2 * x) (by fun_prop)
      simp only [mul_zero] at h
      exact h
    have hsum := stochorder_isop_add hc2 hY0
    rw [tendstoInMeasure_iff_norm] at hsum ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum δ hδ)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    refine hω.trans ?_
    have hTp : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hM0 : 0 ≤ maxNorm η' (T + 1) ω := by unfold maxNorm; positivity
    have hMR : maxNorm R (T + 1) ω ≤ maxNorm η' (T + 1) ω + |η 0 ω| :=
      li1_maxNorm_le R (T + 1) ω (by positivity) fun i hi => by
        simp only [hR_def, Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        exact maxbound_norm_le_maxNorm η' hi ω
    have hpow : ((T + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)⁻¹) = (√((T : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      push_cast
      norm_num
    have hineq : (√(T : ℝ))⁻¹ ≤ √2 * (√((T : ℝ) + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), inv_mul_eq_div,
        div_le_iff₀ hsT, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
    refine le_trans ?_ (le_abs_self _)
    rw [hpow]
    calc (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω
        ≤ (√(T : ℝ))⁻¹ * (maxNorm η' (T + 1) ω + |η 0 ω|) :=
          mul_le_mul_of_nonneg_left hMR (by positivity)
      _ = (√(T : ℝ))⁻¹ * maxNorm η' (T + 1) ω + (√(T : ℝ))⁻¹ * |η 0 ω| := by ring
      _ ≤ √2 * ((√((T : ℝ) + 1))⁻¹ * maxNorm η' (T + 1) ω) + (√(T : ℝ))⁻¹ * |η 0 ω| := by
          have := mul_le_mul_of_nonneg_right hineq hM0
          linarith
  have hRm : ∀ k, Measurable (R k) := fun k => (hηm _).sub (hηm _)
  have hF' := fclt_I1 he hL h0 (by rw [hσe]; exact hσ) (psiOne ψ) hξ0 hRm
    (ξ := ξ') (fun k ω => rfl) hR
  rw [hσe] at hF'
  refine hF'.congr (fun T => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [hBN] with ω hω
  simp only [hω]

/-- `T⁻¹ Σ (Δξ_t)² → γ₀ = E u_0²` for a linear I(1) process (the ergodic theorem). -/
theorem li1_incrSq [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  have hψa := bn_abs_summable hψ
  obtain ⟨hust, huerg⟩ := (theorem_14_6 hε hst herg hint hψa).2
  set u : ℕ → Ω → ℝ := fun n => asFilt ψ ε n with hu
  have hum : ∀ n, Measurable (u n) := fun n => li1_measurable_asFilt hε ψ _
  have hL := li1_memLp_asFilt hε hind hid hwn hψa 0
  have herg' := ergthm_comp hum (stat_restrict (fun t => li1_measurable_asFilt hε ψ t) hust)
    (erg_restrict huerg) (f := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    (by simpa [hu] using hL.integrable_sq)
  have hEq : ∀ (T : ℕ) ω, incrSq T (fun k => ξ k ω) =
      (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 := by
    intro T ω
    simp only [incrSq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hξ (k + 1), hξ k, sum_range_succ]
    simp only [hu]
    push_cast
    ring
  have hae : ∀ᵐ ω ∂P, Tendsto (fun (T : ℕ) => incrSq T (fun k => ξ k ω)) atTop
      (𝓝 (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P)) := by
    filter_upwards [herg'.1] with ω hω
    have h := li1_cesaro_shift (v := fun k => u k ω ^ 2) (L := ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P)
      (by simpa [sampleMean, hu] using hω)
    exact h.congr fun T => (hEq T ω).symm
  refine tendstoInMeasure_of_tendsto_ae (fun T => ?_) hae
  have hm : Measurable fun ω => (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => (hum _).pow_const 2)
  have e : (fun ω => incrSq T (fun k => ξ k ω)) =
      fun ω => (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 := funext (hEq T)
  rw [e]
  exact hm.aestronglyMeasurable


/-- **Proposition 9.2** (Hayashi, p. 570), in the book's generality: let `ξ` be driftless I(1),
`ξ_t = ξ_0 + u_1 + ⋯ + u_t` with `u = ψ(L)ε` a zero-mean linear I(0) process (Definition 9.2:
one-summable `ψ`, i.i.d. white noise `ε` with `σ² > 0`; `ψ(1) ≠ 0` is not needed for the
convergence) and any measurable initial value. Then the statistics (a)–(f) converge jointly in
distribution to the functionals of Proposition 9.2 with `λ = ψ(1) σ` (so `λ² = σ²ψ(1)²`, the
long-run variance (9.2.4)) and `γ₀ = E u_t² = Var(Δξ_t)`. -/
theorem prop_9_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ0 : Measurable (ξ 0))
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P))
      (fun _ => P) wienerMeasure := by
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have e : ξ k = fun ω => ξ 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hξ k)
    rw [e]
    exact hξ0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  exact prop_9_2_of_fclt hξm _ _ (fclt_linearI1 hε hind hid hwn hσ hψ hξ0 hξ)
    (li1_incrSq hε hind hid hwn hψ hξ)

/-- Hayashi, **Review Question 9.3.2** (p. 583): in the AR(1) regression without intercept,
for a general driftless I(1) process with linear I(0) increments (`ψ(1) ≠ 0`),
`T(ρ̂ − 1) ⇒ ½(W(1)² − γ₀/λ²)/∫₀¹ W²`, `λ² = σ²ψ(1)²`, `γ₀ = Var(Δy_t)`. -/
theorem review_9_3_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) (hψ1 : psiOne ψ ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRho T (fun k => y k ω) - 1)) atTop
      (fun f => (1 / 2 * (f 1 ^ 2 - (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) /
        (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2)) / wSqInt f) (fun _ => P) wienerMeasure := by
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  exact df_rho_of_fclt hym (mul_ne_zero hψ1 (Real.sqrt_pos.2 hσ).ne') _
    (fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy) (li1_incrSq hε hind hid hwn hψ hy)

/-- **Non-vacuity of Definition 9.2 and Proposition 9.2**: i.i.d. standard Gaussian `ε_t`,
`t ∈ ℤ` (coordinates under `⊗ N(0,1)`), and the AR(1) coefficients `ψ_j = φ^j`, `|φ| < 1`,
satisfy every hypothesis: white noise with `σ² = 1`, one-summable `ψ`, `ψ(1) = 1/(1 − φ) ≠ 0`
(the I(0) process `u_t = φ u_{t−1} + ε_t`). -/
theorem li1_instance {φ : ℝ} (hφ : |φ| < 1) :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) ∧
      (∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)) ∧
      IsWhiteNoise (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2
        ∂(Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) = 1 ∧
      IsOneSummable (fun j => φ ^ j) ∧ psiOne (fun j => φ ^ j) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := as_gaussian_iid
  refine ⟨h1, h2, h3, as_gaussian_whiteNoise.1, ?_, ?_, ?_⟩
  · have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℤ => gaussianReal 0 1) 0
    have e : ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2
        ∂(Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) =
        ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply 0).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)]
    rw [e]
    have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
      aemeasurable_id (by simp [integral_id_gaussianReal])
    rw [variance_id_gaussianReal] at hv
    simpa using hv.symm
  · unfold IsOneSummable
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |φ|) (by simpa using hφ)
    refine h.congr fun j => ?_
    rw [pow_one, abs_pow]
  · rw [(review_9_2_1_ar1 hφ).1]
    have : 1 - φ ≠ 0 := by linarith [le_abs_self φ]
    exact one_div_ne_zero this

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Modeling trends

Hayashi, *Econometrics*, §9.1, pp. 557–563: integrated processes, the difference operator, the
I(−1) example, I(1) processes in levels, and the forecasting algebra of trend-stationary and
difference-stationary processes.

* (9.1.2): `trendsDiff` (`Δξ_t = ξ_t − ξ_{t−1}`) and `eq_9_1_2` for `Δ²`.
* (9.1.4): an I(1) process in levels, `ξ_t = ξ_0 + δ t + u_1 + ⋯ + u_t` (`eq_9_1_4`).
* Footnote 1 (p. 558): `u_t = d_t ε_t`, `d_t ∈ {1, 2}` alternating, is not covariance stationary
  although it has no trend (`trends_footnote_1`).
* Review Question 9.1.1 (p. 563): for a process with constant second moments the first
  difference has `Var(√T v̄) = E[((u_T − u_0)/√T)²] → 0`, so its long-run variance (defined as
  that limit) is zero (`review_9_1_1`); the autocovariances of `Δu` are
  `2γ_j − γ_{j+1} − γ_{j−1}` (`review_9_1_1_autocov`), so `Δu` is covariance stationary.
* Forecasts (9.1.6)–(9.1.13): the iteration `z_{t+s} = ρ^s z_t + Σ_{j<s} ρ^j ε_{t+s−j}`
  (`eq_9_1_8_iter`), the conditional expectation `E(z_{t+s} | ℱ_t) = ρ^s z_t` when the future
  innovations have conditional mean zero (`eq_9_1_8`), the forecast of `y_t = α + δt + z_t`
  (`eq_9_1_9`), its mean-square convergence to the trend for `|ρ| < 1` (`eq_9_1_10`) and the
  random-walk-with-drift forecast `δ s + y_t` for `ρ = 1` (`eq_9_1_13`).
* The reparameterisations (9.3.12) and (9.3.18) of the trend models of §9.3
  (`eq_9_3_12`, `eq_9_3_18`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.ErgodicStationary

/-- Hayashi, (9.1.2), p. 559: the difference operator `Δξ_t = (1 − L)ξ_t = ξ_t − ξ_{t−1}`. -/
def trendsDiff (ξ : ℤ → ℝ) (t : ℤ) : ℝ := ξ t - ξ (t - 1)

/-- Hayashi, (9.1.2), p. 559: `Δ²ξ_t = (ξ_t − ξ_{t−1}) − (ξ_{t−1} − ξ_{t−2})`. -/
theorem eq_9_1_2 (ξ : ℤ → ℝ) (t : ℤ) :
    trendsDiff (trendsDiff ξ) t = (ξ t - ξ (t - 1)) - (ξ (t - 1) - ξ (t - 2)) := by
  unfold trendsDiff
  ring_nf

/-- Hayashi, (9.1.4), p. 559: if `Δξ_t = δ + u_t` for `t ≥ 1` then
`ξ_t = ξ_0 + δ t + (u_1 + ⋯ + u_t)`. -/
theorem eq_9_1_4 (ξ u : ℕ → ℝ) (δ : ℝ) (h : ∀ t, ξ (t + 1) - ξ t = δ + u (t + 1)) (t : ℕ) :
    ξ t = ξ 0 + δ * t + ∑ s ∈ range t, u (s + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := h n
    push_cast
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, footnote 1, p. 558: let `ε_t` have mean zero and unit variance and
`u_t = d_t ε_t` with `d_t = 2` for even `t` and `1` for odd `t`. Then `{u_t}` is not covariance
stationary (its variance depends on `t`) although it has no trend. -/
theorem trends_footnote_1 [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (ε t) P) (hv : ∀ t, variance (ε t) P = 1) :
    ¬ IsCovStationary P (fun t ω => (if Even t then (2 : ℝ) else 1) * ε t ω) := by
  intro h
  have h1 := h.2.2 1 0
  simp only [add_zero] at h1
  rw [covariance_self ((hm 1).const_mul _), covariance_self ((hm 0).const_mul _)] at h1
  have e1 : (fun ω => (if Even 1 then (2 : ℝ) else 1) * ε 1 ω) = (1 : ℝ) • ε 1 := by
    funext ω; simp
  have e0 : (fun ω => (if Even 0 then (2 : ℝ) else 1) * ε 0 ω) = (2 : ℝ) • ε 0 := by
    funext ω; simp
  have e1' : (fun ω => (if Even 1 then (2 : ℝ) else 1) * ε 1 ω) = fun ω => 1 * ε 1 ω := by
    funext ω; simp
  have e0' : (fun ω => (if Even 0 then (2 : ℝ) else 1) * ε 0 ω) = fun ω => 2 * ε 0 ω := by
    funext ω; simp
  rw [e1', e0', variance_const_mul, variance_const_mul, hv, hv] at h1
  norm_num at h1

/-- Hayashi, **Review Question 9.1.1** (p. 563): if `E u_t² = E u_0²` for all `t` (as for a
covariance-stationary `u` with mean zero), then for `v_t = Δu_t`,
`Var(√T v̄) = E[((v_1 + ⋯ + v_T)/√T)²] = E[((u_T − u_0)/√T)²] → 0`: the long-run variance of
the first difference is zero. -/
theorem review_9_1_1 {u : ℕ → Ω → ℝ} (hL : ∀ t, MemLp (u t) 2 P)
    (hs : ∀ t, ∫ ω, u t ω ^ 2 ∂P = ∫ ω, u 0 ω ^ 2 ∂P) :
    Tendsto (fun T : ℕ => ∫ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) / √(T : ℝ)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hint : ∀ t, Integrable (fun ω => u t ω ^ 2) P := fun t => (hL t).integrable_sq
  have hbound : ∀ T : ℕ, 0 < T → ∫ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) /
      √(T : ℝ)) ^ 2 ∂P ≤ 4 * (∫ ω, u 0 ω ^ 2 ∂P) * (1 / (T : ℝ)) := by
    intro T hT
    have hTp : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have e : ∀ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) / √(T : ℝ)) ^ 2 =
        (u T ω - u 0 ω) ^ 2 * (1 / (T : ℝ)) := fun ω => by
      rw [sum_range_sub (fun t => u t ω), div_pow, Real.sq_sqrt hTp.le]
      ring
    simp only [e]
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∫ ω, (u T ω - u 0 ω) ^ 2 ∂P ≤ ∫ ω, 2 * (u T ω ^ 2 + u 0 ω ^ 2) ∂P := by
          refine integral_mono ((hL T).sub (hL 0)).integrable_sq
            (((hint T).add (hint 0)).const_mul 2) fun ω => ?_
          nlinarith [sq_nonneg (u T ω + u 0 ω)]
      _ = 4 * ∫ ω, u 0 ω ^ 2 ∂P := by
          rw [integral_const_mul, integral_add (hint T) (hint 0), hs T]
          ring
  have hlim : Tendsto (fun T : ℕ => 4 * (∫ ω, u 0 ω ^ 2 ∂P) * (1 / (T : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (4 * ∫ ω, u 0 ω ^ 2 ∂P)
    simpa only [mul_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun T => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact hbound T hT

/-- Hayashi, **Review Question 9.1.1** (p. 563): if `E(u_t u_s) = γ(t − s)` then
`E(Δu_{t+j} Δu_t) = 2γ(j) − γ(j + 1) − γ(j − 1)` depends only on `j`, so `Δu` is covariance
stationary (with mean zero when `u` has mean zero). -/
theorem review_9_1_1_autocov {u : ℕ → Ω → ℝ} (hL : ∀ t, MemLp (u t) 2 P) {γ : ℤ → ℝ}
    (hγ : ∀ t s : ℕ, ∫ ω, u t ω * u s ω ∂P = γ ((t : ℤ) - s)) (t j : ℕ) :
    ∫ ω, (u (t + j + 1) ω - u (t + j) ω) * (u (t + 1) ω - u t ω) ∂P =
      2 * γ j - γ (j + 1) - γ (j - 1) := by
  have hi : ∀ a b, Integrable (fun ω => u a ω * u b ω) P := fun a b =>
    (hL a).integrable_mul (hL b)
  have e : ∀ ω, (u (t + j + 1) ω - u (t + j) ω) * (u (t + 1) ω - u t ω) =
      (u (t + j + 1) ω * u (t + 1) ω - u (t + j + 1) ω * u t ω) -
        (u (t + j) ω * u (t + 1) ω - u (t + j) ω * u t ω) := fun ω => by ring
  simp only [e]
  rw [integral_sub (f := fun ω => u (t + j + 1) ω * u (t + 1) ω - u (t + j + 1) ω * u t ω)
      (g := fun ω => u (t + j) ω * u (t + 1) ω - u (t + j) ω * u t ω)
      ((hi _ _).sub (hi _ _)) ((hi _ _).sub (hi _ _)),
    integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _), hγ, hγ, hγ, hγ]
  push_cast
  ring_nf

/-! ### Forecasts -/

/-- Hayashi, (9.1.8), p. 561, the iteration behind it: if `z_{t+1} = ρ z_t + ε_{t+1}` then
`z_{t+s} = ρ^s z_t + Σ_{j<s} ρ^j ε_{t+s−j}`. -/
theorem eq_9_1_8_iter {z ε : ℕ → ℝ} {ρ : ℝ} (h : ∀ t, z (t + 1) = ρ * z t + ε (t + 1))
    (t s : ℕ) :
    z (t + s) = ρ ^ s * z t + ∑ j ∈ range s, ρ ^ j * ε (t + s - j) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [show t + (n + 1) = (t + n) + 1 by omega, h, ih, sum_range_succ', pow_zero, one_mul,
      show t + n + 1 - 0 = t + n + 1 by omega, mul_add, mul_sum]
    have e : ∀ j ∈ range n, ρ * (ρ ^ j * ε (t + n - j)) = ρ ^ (j + 1) * ε (t + n + 1 - (j + 1)) :=
      fun j _ => by
        rw [show t + n + 1 - (j + 1) = t + n - j by omega]
        ring
    rw [sum_congr rfl e]
    ring

/-- The iterates `z_{t+n}` of `z_{t+1} = ρ z_t + ε_{t+1}` are integrable. -/
theorem trends_integrable_iter {z ε : ℕ → Ω → ℝ} {ρ : ℝ}
    (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω) {t : ℕ} (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (n : ℕ) : Integrable (z (t + n)) P := by
  induction n with
  | zero => simpa using hzi
  | succ n ih =>
    have e : z (t + (n + 1)) = fun ω => ρ * z (t + n) ω + ε (t + n + 1) ω := funext (h _)
    rw [e]
    exact (ih.const_mul ρ).add (hεi _)

/-- Hayashi, (9.1.8), p. 561: if `z_{t+1} = ρ z_t + ε_{t+1}`, `z_t` is `ℱ_t`-measurable and the
future innovations have conditional mean zero, `E(ε_{t+j} | ℱ_t) = 0` (`j ≥ 1`; e.g. independent
white noise), then `E(z_{t+s} | ℱ_t) = ρ^s z_t`. -/
theorem eq_9_1_8 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε : ℕ → Ω → ℝ}
    {ρ : ℝ} (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[z (t + s) | ℱ t] =ᵐ[P] fun ω => ρ ^ s * z t ω := by
  have hint : ∀ n, Integrable (z (t + n)) P := trends_integrable_iter h hzi hεi
  induction s with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    exact (condExp_of_stronglyMeasurable (ℱ.le t) hzm hzi).eventuallyEq
  | succ n ih =>
    have e : z (t + (n + 1)) = (fun ω => ρ * z (t + n) ω) + ε (t + (n + 1)) := funext (h _)
    rw [e]
    filter_upwards [condExp_add ((hint n).const_mul ρ) (hεi _) (ℱ t),
      condExp_smul (μ := P) ρ (z (t + n)) (ℱ t), ih, hε (n + 1) (by omega)] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h4]
    have h2' : P[fun ω => ρ * z (t + n) ω | ℱ t] ω = ρ * P[z (t + n) | ℱ t] ω := by
      have e2 : (fun ω => ρ * z (t + n) ω) = ρ • z (t + n) := rfl
      rw [e2, h2]
      rfl
    rw [h2', h3]
    simp only [Pi.zero_apply]
    ring

/-- Hayashi, (9.1.9), p. 561: for `y_t = α + δ t + z_t`,
`E(y_{t+s} | ℱ_t) = α + δ(t + s) + ρ^s (y_t − α − δ t)`. -/
theorem eq_9_1_9 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε y : ℕ → Ω → ℝ}
    {ρ α δ : ℝ} (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω)
    (hy : ∀ t ω, y t ω = α + δ * t + z t ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[y (t + s) | ℱ t] =ᵐ[P]
      fun ω => α + δ * ((t : ℝ) + s) + ρ ^ s * (y t ω - α - δ * t) := by
  have hint : Integrable (z (t + s)) P := trends_integrable_iter h hzi hεi s
  have e : y (t + s) = (fun _ => α + δ * ((t : ℝ) + s)) + z (t + s) := by
    funext ω; rw [hy]; push_cast; simp only [Pi.add_apply]
  rw [e]
  filter_upwards [condExp_add (integrable_const _) hint (ℱ t), eq_9_1_8 h hzm hzi hεi hε s]
    with ω h1 h2
  rw [h1, Pi.add_apply, h2, condExp_const (ℱ.le t), hy]
  ring

/-- Hayashi, (9.1.10), p. 561: for `|ρ| < 1` the forecast error relative to the trend,
`ρ^s z_t`, tends to zero in mean square: `E[(ρ^s z_t)²] → 0` as `s → ∞`. -/
theorem eq_9_1_10 {z : Ω → ℝ} {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (fun s : ℕ => ∫ ω, (ρ ^ s * z ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have e : ∀ s : ℕ, ∫ ω, (ρ ^ s * z ω) ^ 2 ∂P = (ρ ^ 2) ^ s * ∫ ω, z ω ^ 2 ∂P := fun s => by
    rw [← integral_const_mul]
    congr 1; funext ω; ring
  simp only [e]
  have h2 : |ρ ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hρ two_ne_zero
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).mul_const (∫ ω, z ω ^ 2 ∂P)

/-- Hayashi, (9.1.13), p. 561: for `ρ = 1` (a random walk with drift),
`E(y_{t+s} | ℱ_t) = δ s + y_t`. -/
theorem eq_9_1_13 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε y : ℕ → Ω → ℝ}
    {α δ : ℝ} (h : ∀ t ω, z (t + 1) ω = 1 * z t ω + ε (t + 1) ω)
    (hy : ∀ t ω, y t ω = α + δ * t + z t ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[y (t + s) | ℱ t] =ᵐ[P] fun ω => δ * s + y t ω := by
  filter_upwards [eq_9_1_9 h hy hzm hzi hεi hε s] with ω hω
  rw [hω, one_pow]
  ring


/-! ### The AR(1) models of §9.3 -/

/-- Hayashi, (9.3.10)–(9.3.12), p. 578: eliminating `z` from `y_t = α + z_t`,
`z_t = ρ z_{t−1} + ε_t` gives `y_t = α* + ρ y_{t−1} + ε_t` with `α* = (1 − ρ)α`. -/
theorem eq_9_3_12 {α ρ yt ylag zt zlag εt : ℝ} (hy : yt = α + zt) (hylag : ylag = α + zlag)
    (hz : zt = ρ * zlag + εt) : yt = (1 - ρ) * α + ρ * ylag + εt := by
  rw [hy, hylag, hz]; ring

/-- Hayashi, (9.3.15)–(9.3.18), p. 581: eliminating `z` from `y_t = α + δ t + z_t`,
`z_t = ρ z_{t−1} + ε_t` gives `y_t = α* + δ* t + ρ y_{t−1} + ε_t` with
`α* = (1 − ρ)α + ρδ`, `δ* = (1 − ρ)δ`. -/
theorem eq_9_3_18 {α δ ρ t yt ylag zt zlag εt : ℝ} (hy : yt = α + δ * t + zt)
    (hylag : ylag = α + δ * (t - 1) + zlag) (hz : zt = ρ * zlag + εt) :
    yt = ((1 - ρ) * α + ρ * δ) + (1 - ρ) * δ * t + ρ * ylag + εt := by
  rw [hy, hylag, hz]; ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions of §9.3

Hayashi, *Econometrics*, §9.3, Review Questions 9.3.1–9.3.7, pp. 583–585, and Review Question
9.2.2 (p. 572). Review Questions 9.1.1 (`Trends`), 9.2.1, 9.2.3 (`BeveridgeNelson`),
9.2.4–9.2.5 (`SampleMoments`) and 9.3.2 (`LinearI1`) are proved where their material is.

* 9.2.2: the CLT for linear processes (Proposition 6.9) under one-summability, as the corollary
  of F5's `prop_6_9` (`review_9_2_2`).
* 9.3.1: superconsistency, `T^{1−η}(ρ̂ − 1) →p 0` for `0 < η` (`review_9_3_1`).
* 9.3.3: `s² →p γ₀` under the I(1) null (`review_9_3_3`).
* 9.3.4: the `t`-value from the regression of `Δy_t` on `y_{t−1}` is numerically the DF `t`
  (`review_9_3_4`), so it has the `DF_t` limit, not the normal one.
* 9.3.5: consistency of the DF tests against I(0) alternatives: for a stationary ergodic `y`
  with `E y_t y_{t−1} < E y_t²`, `ρ̂ → E(y_t y_{t−1})/E(y_{t−1}²)` and `T(ρ̂ − 1) → −∞` almost
  surely (`review_9_3_5_a`); for (b), `√T x_T → −∞` when `x_T → c < 0`
  (`rq_sqrt_mul_atBot`), the remaining step being the a.s. limit of `s`.
* 9.3.6: the initial value does not affect `ρ̂^μ`, `t^μ` when `ρ = 1` (`review_9_3_6`), but it
  does when `ρ < 1` (`review_9_3_6_counterexample`).
* 9.3.7: the Sargan–Bhargava statistic. As printed, (a) "SB is the reciprocal of the
  Durbin–Watson statistic" is false (`review_9_3_7_a_false`); `SB = 1/(T · DW)`
  (`review_9_3_7_a`). (b) `SB ⇒ ∫W²` for a driftless random walk (`review_9_3_7_b`);
  (c) `SB → 0` under a stationary ergodic I(0) alternative (`review_9_3_7_c`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 9.2.2** (p. 572): the paragraph below Proposition 9.1 proves
Proposition 6.9 under one-summability: `√n ū →d N(0, σ²ψ(1)²)`. This is F5's `prop_6_9` (which
needs only absolute summability); one-summability implies absolute summability
(`bn_abs_summable`). -/
theorem review_9_2_2 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (autocov P ε 0 * (psiOne ψ) ^ 2).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) * (sampleMean (fun (k : ℕ) ω => 0 + asFilt ψ ε k ω) n ω - 0)) atTop Z
      (fun _ => P) Q' :=
  prop_6_9 hε hind hid hwn (bn_abs_summable hψ) 0 hZ

/-- Hayashi, **Review Question 9.3.1** (p. 583), superconsistency: under the random-walk null,
`T^{1−η}(ρ̂ − 1) →p 0` for every `η > 0` (in particular `0 < η < 1`). -/
theorem review_9_3_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) {η : ℝ} (hη : 0 < η) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ) ^ (1 - η) * (dfRho T (fun k => y k ω) - 1))
      atTop 0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hD := prop_9_3_rho he hL h0 hσ hy0 hy
  have hOp := stochorder_isOpOne_of_tendstoInDistribution hD
  have hdet : Tendsto (fun T : ℕ => (T : ℝ) ^ (-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  have h := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P) hdet) hOp
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl h
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine ae_of_all _ fun ω => ?_
  have hTp : (0 : ℝ) < T := Nat.cast_pos.2 hT
  simp only
  rw [← mul_assoc, ← Real.rpow_add_one hTp.ne']
  ring_nf

set_option maxHeartbeats 1000000 in
-- elaborating the `df_limit` instance through the moment map needs more heartbeats
/-- Hayashi, **Review Question 9.3.3** (p. 584): under the hypotheses of Proposition 9.2
(driftless I(1), `λ ≠ 0`), `s² →p γ₀ = Var(Δy_t)`; for the random walk `γ₀ = Var(ε_t)`. -/
theorem review_9_3_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    TendstoInMeasure P (fun (T : ℕ) ω => dfS2 T (fun k => ξ k ω)) atTop (fun _ => γ0) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).1 :=
    continuous_fst.comp continuous_prop92Map
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_prop92Map)
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hD := df_measure_eq_zero_tendsto (hY.continuous_comp ha) ha0
  have hm : ∀ T, Measurable fun ω => dfS2 T (fun k => ξ k ω) := fun T => by
    have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
    have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
    have hρm : Measurable fun y : ℕ → ℝ => dfRho T y := h1.measurable.div h2.measurable
    have h : Measurable fun y : ℕ → ℝ => dfS2 T y :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply _).sub (hρm.mul (measurable_pi_apply _))).pow_const 2)
    exact h.comp (measurable_pi_iff.2 hξm)
  have hE : Continuous fun _ : DFSpace => (0 : ℝ) := continuous_const
  have hmeas : Measurable (dfS2Map (fun v : DFSpace => (prop92Map v).1)
      (fun v : DFSpace => (prop92Map v).2.1) (fun _ => 0) 1) := by
    unfold dfS2Map
    have h4 : Measurable fun v : DFSpace => v.2.2.2.2 :=
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
    have h1 : Measurable fun v : DFSpace => v.2.1 :=
      (continuous_fst.comp continuous_snd).measurable
    exact (h1.sub (h4.mul (measurable_const.add ((hb.measurable.pow_const 2).div
      ha.measurable)))).div (measurable_const.sub (measurable_const.mul h4))
  have hL := df_limit hY hmeas ?_ hD (fun T => (hm T).aemeasurable)
    (R := fun (T : ℕ) ω => dfS2 T (fun k => ξ k ω)) ?_
  · have hc : (fun f : C(unitInterval, ℝ) => dfS2Map (fun v : DFSpace => (prop92Map v).1)
        (fun v : DFSpace => (prop92Map v).2.1) (fun _ => 0) 1
        (pathStats (lam • f), nuisLimit γ0)) = fun _ => γ0 := by
      funext f; simp only [dfS2Map, nuisLimit]; ring
    rw [hc] at hL
    exact (lemma_2_2_c (fun T => (hm T).aemeasurable)).1 hL
  · refine measure_mono_null (fun f hf => ?_) ha0
    by_contra hne
    exact hf (df_continuousAt_s2 ha hb hE 1 hne rfl)
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    simp only [Function.comp_apply] at hω
    rw [← prop92Stats_eq_map hT] at hω
    simp only [dfS2Map]
    rw [← prop92Stats_eq_map hT]
    simp only [nuisStat, zero_add, one_mul]
    exact df_s2_eq hT _ hω

/-- Hayashi, **Review Question 9.3.4** (p. 584): in the regression of `Δy_t` on `y_{t−1}` the
coefficient is `ρ̂ − 1` and the residuals are those of the regression of `y_t` on `y_{t−1}`, so
its `t`-value is numerically the DF `t` statistic; it converges to `DF_t`
(Proposition 9.3), not to `N(0, 1)`. -/
theorem review_9_3_4 (T : ℕ) (y : ℕ → ℝ) :
    let c := (∑ k ∈ range T, (y (k + 1) - y k) * y k) / ∑ k ∈ range T, y k ^ 2
    let s2 := (1 / ((T : ℝ) - 1)) * ∑ k ∈ range T, ((y (k + 1) - y k) - c * y k) ^ 2
    (∑ k ∈ range T, y k ^ 2 ≠ 0) →
      c / (√s2 / √(∑ k ∈ range T, y k ^ 2)) = dfT T y := by
  intro c s2 hS
  have hc : c = dfRho T y - 1 := (eq_9_3_2 y hS).symm
  have hs : s2 = dfS2 T y := by
    simp only [s2, dfS2]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hc]; ring
  rw [hc, hs]
  rfl

/-- Hayashi, **Review Question 9.3.5(a)** (p. 584), consistency of the DF `ρ` test against
zero-mean I(0) alternatives: for a strictly stationary ergodic `y` with `E y_0² < ∞`,
`E y_0² > 0` and `E(y_1 y_0) < E y_0²`, almost surely `ρ̂ → E(y_1 y_0)/E(y_0²)` and
`T(ρ̂ − 1) → −∞`. -/
theorem review_9_3_5_a [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} (hym : ∀ t, Measurable (y t))
    (hst : IsStrictlyStationary P y) (herg : IsErgodicProc P y) (hL : MemLp (y 0) 2 P)
    (hpos : 0 < ∫ ω, y 0 ω ^ 2 ∂P) (hlt : ∫ ω, y 1 ω * y 0 ω ∂P < ∫ ω, y 0 ω ^ 2 ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun T => dfRho T (fun k => y k ω)) atTop
        (𝓝 ((∫ ω, y 1 ω * y 0 ω ∂P) / ∫ ω, y 0 ω ^ 2 ∂P)) ∧
      Tendsto (fun T : ℕ => (T : ℝ) * (dfRho T (fun k => y k ω) - 1)) atTop atBot := by
  have hL1 : MemLp (y 1) 2 P := (stat_identDistrib hym hst 1).memLp_iff.2 hL
  have hφ1 : Measurable fun x : ℕ → ℝ => x 1 * x 0 :=
    (measurable_pi_apply 1).mul (measurable_pi_apply 0)
  have hφ2 : Measurable fun x : ℕ → ℝ => x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
  have h1 := ergthm_path hym hst herg hφ1 (hL1.integrable_mul hL)
  have h2 := ergthm_path hym hst herg hφ2 hL.integrable_sq
  filter_upwards [h1, h2] with ω hω1 hω2
  have hA : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y (t + 1) ω * y t ω) atTop
      (𝓝 (∫ ω, y 1 ω * y 0 ω ∂P)) := by
    simpa only [procPath, tshift, add_zero, add_comm 1] using hω1
  have hB : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y t ω ^ 2) atTop
      (𝓝 (∫ ω, y 0 ω ^ 2 ∂P)) := by
    simpa only [procPath, tshift, add_zero] using hω2
  set γ1 := ∫ ω, y 1 ω * y 0 ω ∂P
  set γ0 := ∫ ω, y 0 ω ^ 2 ∂P
  have hρ : Tendsto (fun T => dfRho T (fun k => y k ω)) atTop (𝓝 (γ1 / γ0)) := by
    refine (hA.div hB hpos.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [Pi.div_apply]
    unfold dfRho
    rw [mul_div_mul_left _ _ (inv_ne_zero hT0)]
  refine ⟨hρ, ?_⟩
  have hneg : γ1 / γ0 - 1 < 0 := by
    rw [div_sub_one hpos.ne']
    exact div_neg_of_neg_of_pos (by linarith) hpos
  have hd : Tendsto (fun T => dfRho T (fun k => y k ω) - 1) atTop (𝓝 (γ1 / γ0 - 1)) :=
    hρ.sub_const 1
  exact Tendsto.atTop_mul_neg hneg tendsto_natCast_atTop_atTop hd

/-- A real sequence `T ↦ T x_T` with `x_T → c < 0` tends to `−∞`; with `√T`. -/
theorem rq_sqrt_mul_atBot {x : ℕ → ℝ} {c : ℝ} (hc : c < 0) (h : Tendsto x atTop (𝓝 c)) :
    Tendsto (fun T : ℕ => √(T : ℝ) * x T) atTop atBot :=
  Tendsto.atTop_mul_neg hc (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) h

/-- Hayashi, **Review Question 9.3.6** (p. 585): when `ρ = 1` a change of the initial value
adds the same constant to every `y_t`, so `ρ̂^μ` and `t^μ` do not change. -/
theorem review_9_3_6 {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (c : ℝ) :
    dfRhoMu T (fun j => y j + c) = dfRhoMu T y ∧ dfTMu T (fun j => y j + c) = dfTMu T y :=
  ⟨dfRhoMu_add_const T y c, dfTMu_add_const hT y c⟩

/-- Hayashi, **Review Question 9.3.6** (p. 585), "does this hold when `ρ < 1`? No": with
`ρ = 0`, `ε_1 = 1`, `ε_2 = ε_3 = 0` and `T = 3`, the initial values `y_0 = 0` and `y_0 = 1` give
`ρ̂^μ = −1/2` and `ρ̂^μ = 1/2`. -/
theorem review_9_3_6_counterexample :
    dfRhoMu 3 (fun t => if t = 1 then 1 else 0) = -1 / 2 ∧
      dfRhoMu 3 (fun t => if t = 0 then 1 else if t = 1 then 1 else 0) = 1 / 2 := by
  constructor <;>
    simp [dfRhoMu, demeanSeq, lagMean, sum_range_succ] <;> norm_num

/-- The Sargan–Bhargava statistic `SB = T⁻² Σ_{t=0}^T y_t² / (T⁻¹ Σ_{t=1}^T (Δy_t)²)`. -/
noncomputable def sbStat (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  ((1 / (T : ℝ) ^ 2) * ∑ t ∈ range (T + 1), y t ^ 2) / incrSq T y

/-- The Durbin–Watson statistic of the series `y_0, …, y_T`,
`DW = Σ_{t=1}^T (Δy_t)² / Σ_{t=0}^T y_t²`. -/
noncomputable def dwStat (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, (y (k + 1) - y k) ^ 2) / ∑ t ∈ range (T + 1), y t ^ 2

/-- Hayashi, **Review Question 9.3.7(a)** (p. 585), corrected: `SB = 1/(T · DW)`. -/
theorem review_9_3_7_a {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) :
    sbStat T y = 1 / ((T : ℝ) * dwStat T y) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold sbStat dwStat incrSq
  rcases eq_or_ne (∑ k ∈ range T, (y (k + 1) - y k) ^ 2) 0 with h1 | h1
  · rw [h1]; simp
  rcases eq_or_ne (∑ t ∈ range (T + 1), y t ^ 2) 0 with h2 | h2
  · rw [h2]; simp
  field_simp

/-- Hayashi, **Review Question 9.3.7(a)** (p. 585) as printed is false: `SB` is not the
reciprocal of `DW` (here `T = 2`, `y = (0, 1, 2)`: `SB = 5/4`, `1/DW = 5/2`). -/
theorem review_9_3_7_a_false : ¬ ∀ (T : ℕ) (y : ℕ → ℝ), sbStat T y = 1 / dwStat T y := by
  intro h
  have := h 2 (fun t => t)
  simp [sbStat, dwStat, incrSq, sum_range_succ] at this
  norm_num at this

/-- Hayashi, **Review Question 9.3.7(b)** (p. 585): for a driftless random walk with i.i.d.
increments and any initial value, `SB ⇒ ∫₀¹ W²`. -/
theorem review_9_3_7_b [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => sbStat T (fun k => y k ω)) atTop wSqInt
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hym, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 hy
  have hY := prop92_base_of_fclt hym _ _ hF hq
  set H : DFSpace → ℝ := fun v => ((prop92Map v).1 + v.2.2.2.2 * v.1.2.1 ^ 2) / v.2.1 with hH
  have hHc : Continuous fun v : DFSpace => (prop92Map v).1 + v.2.2.2.2 * v.1.2.1 ^ 2 :=
    (continuous_fst.comp continuous_prop92Map).add
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        ((continuous_fst.comp continuous_fst.snd).pow 2))
  have hq1 : Continuous fun v : DFSpace => v.2.1 := continuous_fst.comp continuous_snd
  have hm : ∀ T, Measurable fun ω => sbStat T (fun k => y k ω) := fun T => by
    have h1 : Continuous fun z : ℕ → ℝ => (1 / (T : ℝ) ^ 2) * ∑ t ∈ range (T + 1), z t ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2)
    have h2 : Continuous fun z : ℕ → ℝ => incrSq T z := by unfold incrSq; fun_prop
    exact (h1.measurable.div h2.measurable).comp (measurable_pi_iff.2 hym)
  have hL' := df_limit hY (H := H) (hHc.measurable.div hq1.measurable) ?_
    (D := fun _ _ => (1 : ℝ)) (by simp) (fun T => (hm T).aemeasurable) ?_
  · refine hL'.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [hH]
    rw [prop92Map_limit]
    simp only [nuisLimit, zero_mul, add_zero, Real.sq_sqrt hσ.le]
    field_simp
  · refine measure_mono_null (fun f hf => ?_) (measure_empty (μ := wienerMeasure))
    exact hf (hHc.continuousAt.div hq1.continuousAt (by simpa only [nuisLimit] using hσ.ne'))
  · filter_upwards [eventually_ge_atTop 2] with T hT ω _
    simp only [hH]
    rw [← prop92Stats_eq_map hT]
    simp only [prop92Stats, nuisStat, baseStats, sbStat, urSq, sum_range_succ]
    have hTp : (0 : ℝ) < T := by positivity
    rw [div_pow, Real.sq_sqrt hTp.le]
    congr 1
    field_simp

/-- Hayashi, **Review Question 9.3.7(c)** (p. 585): under a stationary ergodic alternative with
`E y² < ∞` and `E(Δy)² ≠ 0`, `SB → 0` almost surely (hence in probability). -/
theorem review_9_3_7_c [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} (hym : ∀ t, Measurable (y t))
    (hst : IsStrictlyStationary P y) (herg : IsErgodicProc P y) (hL : MemLp (y 0) 2 P)
    (hΔ : ∫ ω, (y 1 ω - y 0 ω) ^ 2 ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun T => sbStat T (fun k => y k ω)) atTop (𝓝 0) := by
  have hL1 : MemLp (y 1) 2 P := (stat_identDistrib hym hst 1).memLp_iff.2 hL
  have hφ1 : Measurable fun x : ℕ → ℝ => (x 1 - x 0) ^ 2 :=
    ((measurable_pi_apply 1).sub (measurable_pi_apply 0)).pow_const 2
  have hφ2 : Measurable fun x : ℕ → ℝ => x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
  have h1 := ergthm_path hym hst herg hφ1 (hL1.sub hL).integrable_sq
  have h2 := ergthm_path hym hst herg hφ2 hL.integrable_sq
  filter_upwards [h1, h2] with ω hω1 hω2
  simp only [procPath, tshift, add_zero] at hω1 hω2
  -- `T⁻¹ Σ_{t ≤ T} y_t² → E y²`
  have h3 : Tendsto (fun T : ℕ => (1 / (T : ℝ)) * ∑ t ∈ range (T + 1), y t ω ^ 2) atTop
      (𝓝 (∫ ω, y 0 ω ^ 2 ∂P)) := by
    have hs := li1_cesaro_shift (v := fun t => y t ω ^ 2) hω2
    have hadd := hs.add ((tendsto_one_div_atTop_nhds_zero_nat).mul_const (y 0 ω ^ 2))
    rw [zero_mul, add_zero] at hadd
    refine hadd.congr fun T => ?_
    rw [sum_range_succ']
    ring
  have h5 : Tendsto (fun T : ℕ => incrSq T (fun k => y k ω)) atTop
      (𝓝 (∫ ω, (y 1 ω - y 0 ω) ^ 2 ∂P)) :=
    hω1.congr fun T => by simp only [incrSq, one_div]
  have h4 := (tendsto_one_div_atTop_nhds_zero_nat.mul h3).div h5 hΔ
  rw [zero_mul, zero_div] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [Pi.div_apply]
  unfold sbStat
  congr 1
  field_simp

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises of Chapter 9

Hayashi, *Econometrics*, Analytical Exercises 1–7, pp. 605–611. Exercises 2(a), 2(e), 3(a)
(`DickeyFullerTrend`) and 7 (`BeveridgeNelson`) are proved where their material is; 2(b)–(c)
and 3(b)–(c) are `df_rhoMu_of_fclt`, `prop_9_4_rho`, `df_rhoTau_of_fclt`, `prop_9_5_rho`;
2(e)'s limit is `prop_9_4_t`.

* Exercise 1: Proposition 9.2(b) without the FCLT, from the identity (∗) on p. 606, a CLT for
  `(ξ_T − ξ_0)/√T` and the law of large numbers for `(Δξ_t)²` (`exercise_9_1`).
* Exercise 2(d): `s² →p γ₀` in the regression with intercept (`exercise_9_2_d`). The book's
  display (5) divides by `T − 1`; with two regressors the standard error of regression divides
  by `T − 2` (Hayashi's own convention, (9.3.8) and p. 35); the limit is the same.
* Exercise 6 (Phillips tests): (a) `Z_ρ = (T⁻¹ΣΔy y_{−1} − ½(λ̂² − γ̂₀))/(T⁻²Σy²_{−1})`
  (`exercise_9_6_a_rho`) and `Z_t = (s/λ̂) t − ½(λ̂² − γ̂₀)/(λ̂ √(T⁻²Σy²_{−1}))`
  (`exercise_9_6_a_t`), using `σ̂_ρ/s = 1/√Σy²_{−1}`; (b) `Z_ρ ⇒ DF_ρ` (`exercise_9_6_b_rho`)
  for every driftless I(1) process satisfying the FCLT, given consistent `λ̂²`, `γ̂₀`; the
  denominators vanish with probability tending to zero (`ex6_denominators`).
* (9.2.18) with `ξ_0 = 0` (`eq_9_2_18`) and its failure for `ξ_0 = 1` (`eq_9_2_18_initial`);
  (9.2.19) (`eq_9_2_19`); Empirical Exercise (f)'s limit `1/4` (`ee_9_f`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Analytical Exercise 1** (p. 605): Proposition 9.2(b) from the identity
`T⁻¹ Σ Δξ_t ξ_{t−1} = ½(ξ_T/√T)² − ½(ξ_0/√T)² − (2T)⁻¹ Σ(Δξ_t)²` (∗): if
`(ξ_T − ξ_0)/√T →d Z` (Proposition 6.9 gives `Z ~ N(0, λ²)`) and `T⁻¹ Σ (Δξ_t)² →p γ₀` (the
ergodic theorem), then `T⁻¹ Σ Δξ_t ξ_{t−1} →d Z²/2 − γ₀/2`. -/
theorem exercise_9_1 [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k))
    {Z : Ω' → ℝ} (hZ : TendstoInDistribution (fun (T : ℕ) ω => (ξ T ω - ξ 0 ω) / √(T : ℝ))
      atTop Z (fun _ => P) P') {γ0 : ℝ}
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    TendstoInDistribution (fun (T : ℕ) ω => urCross T (fun k => ξ k ω) (fun k => ξ k ω)) atTop
      (fun ω => Z ω ^ 2 / 2 - γ0 / 2) (fun _ => P) P' := by
  have h0 : TendstoInMeasure P (fun (T : ℕ) ω => ξ 0 ω / √(T : ℝ)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun T => ((hξm 0).div_const _).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv, mul_comm] using h1.const_mul (ξ 0 ω)
  have hN : TendstoInMeasure P (fun (T : ℕ) ω => (ξ 0 ω / √(T : ℝ),
      incrSq T (fun k => ξ k ω))) atTop (fun _ => ((0 : ℝ), γ0)) :=
    theorem_6_6_pair (g := id) h0 hq continuousAt_id
  have hqm : ∀ T, Measurable fun ω => incrSq T (fun k => ξ k ω) := fun T => by
    simp only [incrSq]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      ((hξm (k + 1)).sub (hξm k)).pow_const 2)
  have hJ := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × (ℝ × ℝ) => ((p.1 + p.2.1) ^ 2 - p.2.1 ^ 2) / 2 - p.2.2 / 2)
    (by fun_prop) hN (fun T => (((hξm 0).div_const _).prodMk (hqm T)).aemeasurable)
  refine p92_congr_eventually (hJ.congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun ω => by ring)) (fun T => ?_) ?_
  · have hc : Continuous fun y : ℕ → ℝ => urCross T y y := by unfold urCross; fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hξm)).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with T hT
    funext ω
    have hTp : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt hTp.le
    have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hTp).ne'
    rw [smom_urCross_eq]
    unfold incrSq
    field_simp
    rw [hu]
    ring

/-- The `s²`-map of the intercept regression: `(q − h(E + d²/c))/(1 − 2h)`. -/
noncomputable def exS2MuMap : DFSpace → ℝ :=
  dfS2Map (fun v => (prop92Map v).2.2.1) (fun v => (prop92Map v).2.2.2.1) dfMuE 2

set_option maxHeartbeats 1000000 in
-- elaborating the `df_limit` instance through the moment map needs more heartbeats
/-- Hayashi, **Analytical Exercise 2(d)** (p. 607): in the AR(1) regression with intercept,
`s² →p γ₀` under the driftless I(1) null (for every process satisfying the FCLT, `λ ≠ 0`). -/
theorem exercise_9_2_d [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    TendstoInMeasure P (fun (T : ℕ) ω => dfS2Mu T (fun k => ξ k ω)) atTop (fun _ => γ0) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_prop92Map)))
  have hE : Continuous dfMuE := by unfold dfMuE; fun_prop
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_demeanPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hD := df_measure_eq_zero_tendsto (hY.continuous_comp ha) ha0
  have hm : ∀ T, Measurable fun ω => dfS2Mu T (fun k => ξ k ω) := fun T => by
    have h : Measurable fun y : ℕ → ℝ => dfS2Mu T y := by
      unfold dfS2Mu dfResidMu dfAlphaMu dfRhoMu demeanSeq lagMean
      fun_prop
    exact h.comp (measurable_pi_iff.2 hξm)
  have hmeas : Measurable exS2MuMap := by
    unfold exS2MuMap dfS2Map
    have h4 : Measurable fun v : DFSpace => v.2.2.2.2 :=
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
    have h1 : Measurable fun v : DFSpace => v.2.1 :=
      (continuous_fst.comp continuous_snd).measurable
    exact (h1.sub (h4.mul (hE.measurable.add ((hb.measurable.pow_const 2).div
      ha.measurable)))).div (measurable_const.sub (measurable_const.mul h4))
  have hL := df_limit hY hmeas ?_ hD (fun T => (hm T).aemeasurable)
    (R := fun (T : ℕ) ω => dfS2Mu T (fun k => ξ k ω)) ?_
  · have hc : (fun f : C(unitInterval, ℝ) => exS2MuMap
        (pathStats (lam • f), nuisLimit γ0)) = fun _ => γ0 := by
      funext f; simp only [exS2MuMap, dfS2Map, nuisLimit]; ring
    rw [hc] at hL
    exact (lemma_2_2_c (fun T => (hm T).aemeasurable)).1 hL
  · refine measure_mono_null (fun f hf => ?_) ha0
    by_contra hne
    exact hf (df_continuousAt_s2 ha hb hE 2 hne rfl)
  · filter_upwards [eventually_ge_atTop 3] with T hT ω hω
    simp only [Function.comp_apply] at hω
    rw [← prop92Stats_eq_map (by omega)] at hω
    simp only [exS2MuMap, dfS2Map]
    rw [← prop92Stats_eq_map (by omega)]
    simp only [nuisStat, dfMuE, baseStats]
    exact dfMu_s2_eq hT _ hω

/-! ### Analytical Exercise 6: the Phillips tests -/

/-- The standard error `σ̂_ρ = s/√Σ y_{t−1}²` of `ρ̂` in the regression without intercept. -/
noncomputable def phSE (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  √(dfS2 T y) / √(∑ k ∈ range T, y k ^ 2)

/-- Hayashi, Analytical Exercise 6 (p. 610): Phillips' `Z_ρ` statistic,
`Z_ρ = T(ρ̂ − 1) − ½ (T² σ̂_ρ²/s²)(λ̂² − γ̂₀)`. -/
noncomputable def phZrho (T : ℕ) (y : ℕ → ℝ) (l2 g0 : ℝ) : ℝ :=
  (T : ℝ) * (dfRho T y - 1) - 1 / 2 * ((T : ℝ) ^ 2 * phSE T y ^ 2 / dfS2 T y) * (l2 - g0)

/-- Hayashi, Analytical Exercise 6 (p. 610): Phillips' `Z_t` statistic,
`Z_t = (s/λ̂) t − ½ (T σ̂_ρ/(s λ̂))(λ̂² − γ̂₀)`. -/
noncomputable def phZt (T : ℕ) (y : ℕ → ℝ) (l g0 : ℝ) : ℝ :=
  √(dfS2 T y) / l * dfT T y - 1 / 2 * ((T : ℝ) * phSE T y / (√(dfS2 T y) * l)) * (l ^ 2 - g0)

/-- Hayashi, **Analytical Exercise 6(a)** (p. 611), the `Z_ρ` form:
`Z_ρ = (T⁻¹ΣΔy_t y_{t−1} − ½(λ̂² − γ̂₀))/(T⁻²Σ y_{t−1}²)` (when `Σ y_{t−1}² ≠ 0`, `s² ≠ 0`). -/
theorem exercise_9_6_a_rho {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T y ≠ 0)
    (hs : dfS2 T y ≠ 0) (l2 g0 : ℝ) :
    phZrho T y l2 g0 = (urCross T y y - 1 / 2 * (l2 - g0)) / urSq T y := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hsp : 0 ≤ dfS2 T y := by
    unfold dfS2
    rcases le_or_gt (T : ℝ) 1 with h1 | h1
    · have : (T : ℝ) = 1 := le_antisymm h1 (by exact_mod_cast hT)
      rw [this]; simp
    · exact mul_nonneg (by have : 0 < (T : ℝ) - 1 := by linarith
                           positivity) (sum_nonneg fun k _ => sq_nonneg _)
  unfold phZrho phSE
  rw [eq_9_3_3 hT y h, div_pow, Real.sq_sqrt hsp, Real.sq_sqrt hSp.le]
  unfold urSq
  field_simp

/-- Hayashi, **Analytical Exercise 6(a)** (p. 611), the `Z_t` form:
`Z_t = (s/λ̂) t − ½(λ̂² − γ̂₀)/(λ̂ √(T⁻²Σ y_{t−1}²))` (when `Σ y_{t−1}² ≠ 0`, `s² ≠ 0`). -/
theorem exercise_9_6_a_t {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T y ≠ 0)
    (hs : dfS2 T y ≠ 0) (l g0 : ℝ) :
    phZt T y l g0 = √(dfS2 T y) / l * dfT T y -
      1 / 2 * (l ^ 2 - g0) / (l * √(urSq T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hsq : √(urSq T y) = √(∑ k ∈ range T, y k ^ 2) / T := by
    unfold urSq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hTp.le,
      Real.sqrt_one]
    ring
  have hr : 0 < √(∑ k ∈ range T, y k ^ 2) := Real.sqrt_pos.2 hSp
  unfold phZt phSE
  rw [hsq]
  rcases eq_or_ne (√(dfS2 T y)) 0 with h0 | h0
  · exact absurd (Real.sqrt_eq_zero'.1 h0) (by
      intro hle
      exact hs (le_antisymm hle (by
        unfold dfS2
        rcases le_or_gt (T : ℝ) 1 with h1 | h1
        · have : (T : ℝ) = 1 := le_antisymm h1 (by exact_mod_cast hT)
          rw [this]; simp
        · exact mul_nonneg (by have : 0 < (T : ℝ) - 1 := by linarith
                               positivity) (sum_nonneg fun k _ => sq_nonneg _))))
  rcases eq_or_ne l 0 with hl | hl
  · rw [hl]; simp
  field_simp


/-! ### Further displays: (9.2.18), (9.2.19) and Empirical Exercise (f) -/

/-- Hayashi, (9.2.18), p. 571, with `ξ_0 = 0`: for `ξ_t = ε_1 + ⋯ + ε_t` with i.i.d. increments,
`E ε = 0`, `E ε² = σ²`, `E[Σ_{t=1}^T ξ_{t−1}²] = σ² Σ_{t=1}^T (t − 1) = σ² T(T − 1)/2`. -/
theorem eq_9_2_18 [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (T : ℕ) :
    ∫ ω, ∑ k ∈ range T, (∑ i ∈ range k, e i ω) ^ 2 ∂P =
      (∫ ω, e 0 ω ^ 2 ∂P) * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by
  have hL' : ∀ k, MemLp (e k) 2 P := fun k => (he.identDistrib k).memLp_iff.2 hL
  have hS : ∀ k, MemLp (fun ω => ∑ i ∈ range k, e i ω) 2 P := fun k =>
    memLp_finsetSum (range k) fun i _ => hL' i
  have hmean : ∀ k, ∫ ω, ∑ i ∈ range k, e i ω ∂P = 0 := fun k => by
    rw [integral_finsetSum _ fun i _ => (hL' i).integrable one_le_two]
    exact sum_eq_zero fun i _ => ((he.identDistrib i).integral_eq).trans h0
  have hvar : ∀ k, ∫ ω, (∑ i ∈ range k, e i ω) ^ 2 ∂P = k * ∫ ω, e 0 ω ^ 2 ∂P := fun k => by
    have h1 := variance_of_integral_eq_zero (hS k).aestronglyMeasurable.aemeasurable (hmean k)
    have h2 := mds_randomWalk_variance he hL k
    have h3 := variance_of_integral_eq_zero (hL' 0).aestronglyMeasurable.aemeasurable h0
    have e1 : randomWalk e k = fun ω => ∑ i ∈ range k, e i ω := rfl
    rw [e1, h1, h3] at h2
    exact h2
  rw [integral_finsetSum _ fun k _ => (hS k).integrable_sq]
  simp only [hvar]
  rw [← sum_mul, smom_sum_id]
  ring

/-- Hayashi, (9.2.18), p. 571, with the initial value `ξ_0 = 1`: the mean is
`T + σ² T(T − 1)/2`, not `σ² T(T − 1)/2` (the display needs `ξ_0 = 0`). -/
theorem eq_9_2_18_initial [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (T : ℕ) :
    ∫ ω, ∑ k ∈ range T, (1 + ∑ i ∈ range k, e i ω) ^ 2 ∂P =
      T + (∫ ω, e 0 ω ^ 2 ∂P) * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by
  have hL' : ∀ k, MemLp (e k) 2 P := fun k => (he.identDistrib k).memLp_iff.2 hL
  have hS : ∀ k, MemLp (fun ω => ∑ i ∈ range k, e i ω) 2 P := fun k =>
    memLp_finsetSum (range k) fun i _ => hL' i
  have hmean : ∀ k, ∫ ω, ∑ i ∈ range k, e i ω ∂P = 0 := fun k => by
    rw [integral_finsetSum _ fun i _ => (hL' i).integrable one_le_two]
    exact sum_eq_zero fun i _ => ((he.identDistrib i).integral_eq).trans h0
  have e1 : ∀ ω, ∑ k ∈ range T, (1 + ∑ i ∈ range k, e i ω) ^ 2 =
      ∑ k ∈ range T, (1 + 2 * ∑ i ∈ range k, e i ω) +
        ∑ k ∈ range T, (∑ i ∈ range k, e i ω) ^ 2 := fun ω => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  simp only [e1]
  rw [integral_add (f := fun ω => ∑ k ∈ range T, (1 + 2 * ∑ i ∈ range k, e i ω))
      (g := fun ω => ∑ k ∈ range T, (∑ i ∈ range k, e i ω) ^ 2)
      (integrable_finsetSum _ fun k _ => (integrable_const 1).add
      (((hS k).integrable one_le_two).const_mul 2))
    (integrable_finsetSum _ fun k _ => (hS k).integrable_sq), eq_9_2_18 he hL h0]
  have hfirst : ∫ ω, ∑ k ∈ range T, (1 + 2 * ∑ i ∈ range k, e i ω) ∂P = T := by
    rw [integral_finsetSum (range T) (f := fun k ω => 1 + 2 * ∑ i ∈ range k, e i ω)
      fun k _ => (integrable_const 1).add (((hS k).integrable one_le_two).const_mul 2)]
    have hk : ∀ k, ∫ ω, (1 + 2 * ∑ i ∈ range k, e i ω) ∂P = 1 := fun k => by
      rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => 2 * ∑ i ∈ range k, e i ω)
        (integrable_const 1) (((hS k).integrable one_le_two).const_mul 2), integral_const,
        integral_const_mul, hmean]
      simp
    simp only [hk, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hfirst]

/-- Hayashi, (9.2.19), p. 572: `W(1)² ` has the law of `Z²`, `Z ~ N(0, 1)`, i.e. `χ²(1)` (F3's
`chisq_sq_gaussian`). -/
theorem eq_9_2_19 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    (wienerMeasure : Measure C(unitInterval, ℝ)).map (fun f => f 1 ^ 2) =
      (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f 1 := (continuous_eval_const 1).measurable
  rw [← def_9_3_one, Measure.map_map (continuous_pow 2).measurable hm]
  rfl

/-- Hayashi, Empirical Exercise (f), p. 618, the limit: the correlation
`(n² − 1)/(2(2n² + 1))` of successive changes of the time-averaged random walk tends to `1/4`
(an ordinary limit; the book writes `→d`). -/
theorem ee_9_f :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 - 1) / (2 * (2 * (n : ℝ) ^ 2 + 1))) atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun n : ℕ => (1 - (1 / (n : ℝ)) ^ 2) / (2 * (2 + (1 / (n : ℝ)) ^ 2))) atTop
      (𝓝 ((1 - 0 ^ 2) / (2 * (2 + 0 ^ 2)))) :=
    (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.pow 2)).div
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.pow 2)))
      (by norm_num)
  rw [show ((1 : ℝ) - 0 ^ 2) / (2 * (2 + 0 ^ 2)) = 1 / 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp


/-- Under the hypotheses of Proposition 9.2 (`λ ≠ 0`, `γ₀ > 0`) the denominators of the
Phillips statistics vanish with probability tending to zero:
`P(T⁻²Σy²_{−1} · s² = 0) → 0`. -/
theorem ex6_denominators [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    Tendsto (fun T => P {ω | urSq T (fun k => ξ k ω) * dfS2 T (fun k => ξ k ω) = 0}) atTop
      (𝓝 0) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hA := (prop_9_2_of_fclt hξm lam γ0 hF hq).continuous_comp continuous_fst
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Limit lam γ0 f).1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have h1 := df_measure_eq_zero_tendsto hA ha0
  have hs := review_9_3_3 hξm hlam γ0 hF hq
  rw [tendstoInMeasure_iff_dist] at hs
  have h2 := hs γ0 hγ
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun T => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, mul_eq_zero, Function.comp_apply, prop92Stats] at hω ⊢
  rcases hω with h | h
  · left; exact h
  · right
    change γ0 ≤ dist (dfS2 T fun k => ξ k ω) γ0
    rw [h, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hγ]

set_option maxHeartbeats 1000000 in
-- elaborating the `df_limit` instance through the moment map needs more heartbeats
/-- Hayashi, **Analytical Exercise 6(b)** (p. 611), `Z_ρ ⇒ DF_ρ`: for a driftless I(1) process
satisfying the FCLT (`λ ≠ 0`, `γ₀ > 0`) and consistent estimators `λ̂² →p λ²`, `γ̂₀ →p γ₀`. -/
theorem exercise_9_6_b_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) {l2 g0 : ℕ → Ω → ℝ} (hl2m : ∀ T, Measurable (l2 T))
    (hg0m : ∀ T, Measurable (g0 T)) (hl2 : TendstoInMeasure P l2 atTop (fun _ => lam ^ 2))
    (hg0 : TendstoInMeasure P g0 atTop (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => phZrho T (fun k => ξ k ω) (l2 T ω) (g0 T ω))
      atTop dfRhoLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2' : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hJ := hY.prodMk_of_tendstoInMeasure_const _ (fun T ω => (l2 T ω, g0 T ω)) _
    (theorem_6_6_pair (g := id) hl2 hg0 continuousAt_id)
    (fun T => ((hl2m T).prodMk (hg0m T)).aemeasurable)
  have ha : Continuous fun w : DFSpace × (ℝ × ℝ) => (prop92Map w.1).1 :=
    continuous_fst.comp (continuous_prop92Map.comp continuous_fst)
  have hn : Continuous fun w : DFSpace × (ℝ × ℝ) =>
      (prop92Map w.1).2.1 - 1 / 2 * (w.2.1 - w.2.2) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_prop92Map.comp continuous_fst))).sub
      (continuous_const.mul ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)))
  have hm : ∀ T, Measurable fun ω => phZrho T (fun k => ξ k ω) (l2 T ω) (g0 T ω) := fun T => by
    have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
    have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
    have hρm : Measurable fun y : ℕ → ℝ => dfRho T y := h1.measurable.div h2.measurable
    have hs : Measurable fun y : ℕ → ℝ => dfS2 T y :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply _).sub (hρm.mul (measurable_pi_apply _))).pow_const 2)
    have hse : Measurable fun y : ℕ → ℝ => phSE T y :=
      (Real.continuous_sqrt.measurable.comp hs).div
        (Real.continuous_sqrt.measurable.comp h2.measurable)
    have hy := measurable_pi_iff.2 hξm
    unfold phZrho
    exact (measurable_const.mul ((hρm.comp hy).sub measurable_const)).sub
      ((measurable_const.mul ((measurable_const.mul ((hse.comp hy).pow_const 2)).div
        (hs.comp hy))).mul ((hl2m T).sub (hg0m T)))
  have hD := ex6_denominators hξm hlam hγ hF hq
  have hL := df_limit hJ (H := fun w => ((prop92Map w.1).2.1 - 1 / 2 * (w.2.1 - w.2.2)) /
      (prop92Map w.1).1) (hn.measurable.div ha.measurable) ?_ hD (fun T => (hm T).aemeasurable)
    (R := fun (T : ℕ) ω => phZrho T (fun k => ξ k ω) (l2 T ω) (g0 T ω)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit, hf0, dfRhoLimit, id]
    rcases eq_or_ne (wSqInt f) 0 with hw | hw
    · simp [hw]
    · field_simp
      ring
  · refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    by_contra hne
    apply hf
    refine hn.continuousAt.div ha.continuousAt ?_
    simp only [prop92Map_limit]
    exact mul_ne_zero hl2' hne
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    have h1 : urSq T (fun k => ξ k ω) ≠ 0 := left_ne_zero_of_mul hω
    have h2 : dfS2 T (fun k => ξ k ω) ≠ 0 := right_ne_zero_of_mul hω
    rw [exercise_9_6_a_rho (by omega) _ h1 h2, ← prop92Stats_eq_map hT]
    rfl

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Augmented Dickey–Fuller tests: the algebra

Hayashi, *Econometrics*, §9.4, pp. 585–601: the augmented autoregression (9.4.3)–(9.4.5), the
scaling-matrix algebra (9.4.10)–(9.4.13), (9.4.18), the passage (9.4.20)–(9.4.22), and Review
Questions 9.4.1–9.4.3 and 9.4.5.

* (9.4.4)–(9.4.5): with `ρ = φ_1 + ⋯ + φ_{p+1}` and `ζ_j = −(φ_{j+1} + ⋯ + φ_{p+1})`,
  `ρ y_{t−1} + Σ_j ζ_j Δy_{t−j} = Σ_i φ_i y_{t−i}` for every sequence (`eq_9_4_5`); the `φ` are
  recovered from `(ρ, ζ)` (`eq_9_4_5_recover`), so (9.4.3) and (9.4.4) are the same model.
* Review Question 9.4.1 (`review_9_4_1`), 9.4.2 (`review_9_4_2`: `ρ > 1` gives a real root of
  `φ(z) = 0` in `(0, 1)`), and its converse used in 9.4.5: under the stationarity condition
  `φ(1) > 0`, so `ψ(1) = 1/φ(1) > 0` and `√(ψ(1)²) = ψ(1)` (`adf_phi_one_pos`,
  `review_9_4_5`).
* (9.4.10)–(9.4.13): `Υ(b − β) = A⁻¹c` with `A = Υ⁻¹(X'X)Υ⁻¹`, `c = Υ⁻¹X'ε` for any
  nonsingular `Υ` (`eq_9_4_10`), and the entries of `A_T` for `Υ_T = diag(T, √T)`
  (`eq_9_4_13`).
* (9.2.11): geometrically bounded MA coefficients are one-summable (`eq_9_2_11`).
* (9.4.18) `ψ(1) = 1/(1 − ζ_1)` (`eq_9_4_18`); (9.4.20)–(9.4.22): `λ²/(σ²ψ(1)) = ψ(1)`
  (`eq_9_4_22_ratio`).
* Review Question 9.4.3: `T⁻¹ Σ Δy_t y_t ⇒ (λ²/2) W(1)² + γ₀/2` (`review_9_4_3`), the hint's
  form of the limit of (9.4.14).

The limiting distributions of Propositions 9.6–9.8, (9.4.16), (9.4.19), (9.4.21), (9.4.27) and
Review Questions 9.4.4 and 9.4.6 are not formalised here (see the source map).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-- Hayashi, (9.4.5), p. 586: `ζ_j = −(φ_{j+1} + ⋯ + φ_{p+1})`; here `φ k` is the coefficient of
`y_{t−1−k}` (`k = 0, …, p`) and `adfZeta φ p j` the coefficient of `Δy_{t−1−j}`
(`j = 0, …, p − 1`). -/
noncomputable def adfZeta (φ : ℕ → ℝ) (p j : ℕ) : ℝ := -∑ k ∈ Ico (j + 1) (p + 1), φ k

/-- `ζ` for order `p + 1` from `ζ` for order `p`. -/
theorem adfZeta_succ (φ : ℕ → ℝ) {p j : ℕ} (hj : j ≤ p) :
    adfZeta φ (p + 1) j = adfZeta φ p j - φ (p + 1) := by
  unfold adfZeta
  rw [sum_Ico_succ_top (by omega)]
  ring

/-- Hayashi, (9.4.4)–(9.4.5), p. 586: the augmented autoregression and the AR(p+1) agree:
`ρ x_0 + Σ_{j<p} ζ_j (x_j − x_{j+1}) = Σ_{k ≤ p} φ_k x_k` for `x_k = y_{t−1−k}`,
`ρ = Σ_{k ≤ p} φ_k`. -/
theorem eq_9_4_5 (φ : ℕ → ℝ) (p : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ range (p + 1), φ k) * x 0 + ∑ j ∈ range p, adfZeta φ p j * (x j - x (j + 1)) =
      ∑ k ∈ range (p + 1), φ k * x k := by
  induction p with
  | zero => simp
  | succ n ih =>
    have hz : adfZeta φ n n = 0 := by simp [adfZeta]
    have hζ : ∀ j ∈ range (n + 1), adfZeta φ (n + 1) j * (x j - x (j + 1)) =
        adfZeta φ n j * (x j - x (j + 1)) - φ (n + 1) * (x j - x (j + 1)) := fun j hj => by
      rw [adfZeta_succ φ (by have := mem_range.1 hj; omega)]; ring
    rw [sum_congr rfl hζ, sum_sub_distrib, ← mul_sum, sum_range_sub' (fun j => x j),
      sum_range_succ (fun j => adfZeta φ n j * (x j - x (j + 1))) n, hz, zero_mul, add_zero,
      sum_range_succ φ (n + 1), sum_range_succ (fun k => φ k * x k) (n + 1), ← ih]
    ring

/-- Hayashi, (9.4.5), p. 586, the inverse map: `φ_0 = ρ + ζ_0` and
`φ_{j+1} = ζ_{j+1} − ζ_j` (`j + 1 < p`), `φ_p = −ζ_{p−1}`; so `(ρ, ζ)` determines `φ`. -/
theorem eq_9_4_5_recover (φ : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    φ 0 = ∑ k ∈ range (p + 1), φ k + adfZeta φ p 0 ∧
      (∀ j, j + 1 < p → φ (j + 1) = adfZeta φ p (j + 1) - adfZeta φ p j) ∧
      φ p = -adfZeta φ p (p - 1) := by
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · unfold adfZeta
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    ring
  · unfold adfZeta
    rw [sum_eq_sum_Ico_succ_bot (show j + 1 < p + 1 by omega)]
    ring
  · unfold adfZeta
    rw [show p - 1 + 1 = p by omega, sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    ring

/-- Hayashi, **Review Question 9.4.1** (p. 600): for `p = 2`,
`a_1 y_{t−1} + a_2(y_{t−1} − y_{t−2}) + a_3(y_{t−1} − y_{t−3}) = φ_1 y_{t−1} + φ_2 y_{t−2} +
φ_3 y_{t−3}` with `a_1 = φ_1 + φ_2 + φ_3 = ρ`, `a_2 = −φ_2`, `a_3 = −φ_3`: the
reparameterisation is invertible, `y_{t−1}` is the driftless I(1) regressor and the differences
are zero-mean I(0). -/
theorem review_9_4_1 (φ1 φ2 φ3 y1 y2 y3 : ℝ) :
    (φ1 + φ2 + φ3) * y1 + (-φ2) * (y1 - y2) + (-φ3) * (y1 - y3) =
      φ1 * y1 + φ2 * y2 + φ3 * y3 := by ring

/-- The AR polynomial `φ(z) = 1 − φ_1 z − ⋯ − φ_{p+1} z^{p+1}`. -/
noncomputable def adfPoly (φ : ℕ → ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  1 - ∑ k ∈ range (p + 1), φ k * z ^ (k + 1)

/-- `φ(1) = 1 − ρ`. -/
theorem adfPoly_one (φ : ℕ → ℝ) (p : ℕ) : adfPoly φ p 1 = 1 - ∑ k ∈ range (p + 1), φ k := by
  simp [adfPoly]

/-- The AR polynomial is continuous. -/
theorem continuous_adfPoly (φ : ℕ → ℝ) (p : ℕ) : Continuous (adfPoly φ p) := by
  unfold adfPoly; fun_prop

/-- Hayashi, **Review Question 9.4.2** (p. 600): if `ρ = φ_1 + ⋯ + φ_{p+1} > 1` then
`φ(z) = 0` has a real root in `(0, 1)`, inside the unit circle (`φ(0) = 1 > 0 > φ(1)`). -/
theorem review_9_4_2 (φ : ℕ → ℝ) (p : ℕ) (hρ : 1 < ∑ k ∈ range (p + 1), φ k) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, adfPoly φ p z = 0 := by
  have h := intermediate_value_Ioo' (zero_le_one' ℝ) (continuous_adfPoly φ p).continuousOn
  have h0 : adfPoly φ p 0 = 1 := by simp [adfPoly]
  rw [h0, adfPoly_one] at h
  obtain ⟨z, hz, hz0⟩ := h ⟨by linarith, zero_lt_one⟩
  exact ⟨z, hz, hz0⟩

/-- The stationarity condition (no root of `φ` on `[0, 1]`) gives `φ(1) = 1 − ρ > 0`. -/
theorem adf_phi_one_pos (φ : ℕ → ℝ) (p : ℕ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, adfPoly φ p z ≠ 0) :
    0 < adfPoly φ p 1 := by
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · have := intermediate_value_Ioo' (zero_le_one' ℝ) (continuous_adfPoly φ p).continuousOn
    have h0 : adfPoly φ p 0 = 1 := by simp [adfPoly]
    rw [h0] at this
    obtain ⟨z, hz, hz0⟩ := this ⟨hlt, zero_lt_one⟩
    exact h z (Set.Ioo_subset_Icc_self hz) hz0
  · exact h 1 ⟨zero_le_one, le_rfl⟩ heq

/-- Hayashi, **Review Question 9.4.5** (p. 601): under the stationarity condition
`ψ(1) = 1/φ(1) > 0`, so `√(ψ(1)²) = ψ(1)`; then the limit of the `t`-value,
`(ψ(1)⁻¹ N/w)/(1/√(ψ(1)² w)) = N/√w`, is `DF_t` (9.4.24) (`w = ∫W² > 0`). -/
theorem review_9_4_5 (φ : ℕ → ℝ) (p : ℕ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, adfPoly φ p z ≠ 0)
    (N : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < 1 / adfPoly φ p 1 ∧ √((1 / adfPoly φ p 1) ^ 2) = 1 / adfPoly φ p 1 ∧
      ((1 / adfPoly φ p 1)⁻¹ * N / w) / (1 / √((1 / adfPoly φ p 1) ^ 2 * w)) = N / √w := by
  have hpos := one_div_pos.2 (adf_phi_one_pos φ p h)
  set ψ1 := 1 / adfPoly φ p 1
  refine ⟨hpos, Real.sqrt_sq hpos.le, ?_⟩
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have hsw : 0 < √w := Real.sqrt_pos.2 hw
  set r := √w with hr
  have hsw2 : w = r ^ 2 := (Real.sq_sqrt hw.le).symm
  rw [hsw2]
  field_simp

/-- Hayashi, (9.4.18), p. 589: for `Δy_t = ζ_1 Δy_{t−1} + ε_t`, `|ζ_1| < 1`,
`ψ(L) = (1 − ζ_1 L)⁻¹` and `ψ(1) = 1/(1 − ζ_1)`. -/
theorem eq_9_4_18 {ζ1 : ℝ} (h : |ζ1| < 1) : psiOne (fun j => ζ1 ^ j) = 1 / (1 - ζ1) :=
  (review_9_2_1_ar1 h).1

/-- Hayashi, (9.4.20)–(9.4.22), p. 590: with `λ² = σ²ψ(1)²` (9.2.4), the correction factor
`λ²/(σ²ψ(1))` equals `ψ(1)`, estimated by `1/(1 − ζ̂_1)`. -/
theorem eq_9_4_22_ratio {σ2 ψ1 : ℝ} (hσ : σ2 ≠ 0) (hψ : ψ1 ≠ 0) :
    (σ2 * ψ1 ^ 2) / (σ2 * ψ1) = ψ1 := by
  field_simp

/-- Hayashi, (9.4.10)–(9.4.11), p. 587: for a nonsingular scaling matrix `Υ` and nonsingular
`X'X = M` (the identity needs only `Υ` nonsingular),
`Υ (M⁻¹ v) = (Υ⁻¹ M Υ⁻¹)⁻¹ (Υ⁻¹ v)`, i.e. `Υ_T(b − β) = A_T⁻¹ c_T` with
`A_T = Υ⁻¹(X'X)Υ⁻¹`, `c_T = Υ⁻¹ Σ x_t ε_t`. -/
theorem eq_9_4_10 {n : Type*} [Fintype n] [DecidableEq n] (M Υ : Matrix n n ℝ)
    (hΥ : IsUnit Υ.det) (v : n → ℝ) :
    Υ.mulVec (M⁻¹.mulVec v) = ((Υ⁻¹ * M * Υ⁻¹)⁻¹).mulVec (Υ⁻¹.mulVec v) := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hΥ,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hΥ, Matrix.mul_one]

/-- Hayashi, (9.4.12)–(9.4.13), p. 588: with the diagonal scaling `Υ_T = diag(d)`
(`d = (T, √T)`), the entries of `A_T = Υ_T⁻¹(X'X)Υ_T⁻¹` are `(X'X)_{ij}/(d_i d_j)`. -/
theorem eq_9_4_13 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) (i j : n) :
    ((Matrix.diagonal d)⁻¹ * M * (Matrix.diagonal d)⁻¹) i j = M i j / (d i * d j) := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
    rw [Matrix.inv_diagonal]
    have : IsUnit d := Pi.isUnit_iff.2 fun i => (hd i).isUnit
    simp [Ring.inverse, this, Pi.inv_def]
  rw [hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [hd i, hd j]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 9.4.3** (p. 600), in the hint's form: for a driftless I(1) process
satisfying the FCLT, `T⁻¹ Σ_{t=1}^T Δy_t y_t ⇒ (λ²/2) W(1)² + γ₀/2` (since
`Δy_t y_t = Δy_t y_{t−1} + (Δy_t)²` and Proposition 9.2(b)); this is the limit of (9.4.14). -/
theorem review_9_4_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (1 / (T : ℝ)) *
        ∑ k ∈ range T, (ξ (k + 1) ω - ξ k ω) * ξ (k + 1) ω) atTop
      (fun f => lam ^ 2 / 2 * f 1 ^ 2 + γ0 / 2) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hH : Continuous fun v : DFSpace => (prop92Map v).2.1 + v.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_prop92Map)).add
      (continuous_fst.comp continuous_snd)
  have hM := hY.continuous_comp hH
  refine p92_congr_eventually (hM.congr (fun _ => ae_of_all _ fun _ => rfl) ?_) (fun T => ?_) ?_
  · filter_upwards [def_9_3_zero] with f hf0
    simp only [Function.comp_apply]
    rw [prop92Map_limit]
    simp only [nuisLimit, hf0]
    ring
  · have hc : Continuous fun y : ℕ → ℝ =>
        (1 / (T : ℝ)) * ∑ k ∈ range T, (y (k + 1) - y k) * y (k + 1) := by fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hξm)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    simp only [Function.comp_apply]
    rw [← prop92Stats_eq_map hT]
    simp only [prop92Stats, nuisStat, urCross, incrSq]
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring


/-- Hayashi, (9.2.10)–(9.2.11), p. 566: MA coefficients bounded by a geometric sequence,
`|ψ_j| ≤ C bʲ` with `0 ≤ b < 1` (as for a stationary ARMA process, Proposition 6.4(a)), are
one-summable, so the ARMA process is a linear I(0) process when `θ(1) ≠ 0`. -/
theorem eq_9_2_11 {ψ : ℕ → ℝ} {C b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1)
    (h : ∀ j, |ψ j| ≤ C * b ^ j) : IsOneSummable ψ := by
  unfold IsOneSummable
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := b)
    (by rw [Real.norm_of_nonneg hb0]; exact hb)).mul_left C
  refine hs.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _))
    fun j => ?_
  calc (j : ℝ) * |ψ j| ≤ (j : ℝ) * (C * b ^ j) :=
        mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg j)
    _ = C * ((j : ℝ) ^ 1 * b ^ j) := by ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The augmented autoregression: OLS algebra under the unit-root null

Hayashi, *Econometrics*, §9.4, pp. 586–591: the OLS estimate of the augmented autoregression
(9.4.3), `y_t = ρ y_{t−1} + ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t`, its sampling error
(9.4.8)–(9.4.11) with the scaling `Υ_T = diag(T, √T, …, √T)` of (9.4.12), the `t`-value
(9.4.23), and the standard error of regression.

The regression is written for an arbitrary design: `n` observations, the lagged changes as a
matrix `Z` (columns indexed by `κ`, `p` of them in the book) and the lagged level as a vector `L`,
so that the same algebra serves the regressions with intercept and trend (Props 9.7–9.8) after
the deterministic regressors have been partialled out. The design is `X = [Z ⋮ L]` (`adfDesign`):
the level regressor is placed last, which only relabels the coefficients (the book's `ρ̂` is
`adfRhoHat`, its `ζ̂` is `adfZetaHat`).

With `c = n` (the sample size `T`), the rescaled moments of (9.4.13) are
`a = c⁻² L'L`, `b = c⁻¹ L'ε` (the first element of `c_T`), `m = c⁻¹ Z'L` (√T times the
off-diagonal block of `A_T`), `G = c⁻¹ Z'Z` (the lower-right block of `A_T`), `v = c⁻¹ Z'ε`.
Under the null `Y = L + Zζ + ε` (`ρ = 1`) the normal equations give, wherever `G` and the
Schur complement `a − c⁻¹ m'G⁻¹m` are nonsingular (`adf_ols_null`):

* `X'X` is nonsingular;
* `T(ρ̂ − 1) = (b − m'G⁻¹v)/(a − T⁻¹ m'G⁻¹m)`, the first row of `A_T⁻¹ c_T` (9.4.10);
* `ζ̂ − ζ = G⁻¹(v − (ρ̂ − 1) m)`;
* the `(ρ, ρ)` element of `(X'X)⁻¹` is `1/(T² (a − T⁻¹ m'G⁻¹m))`, so that
  `t = T(ρ̂ − 1) √(a − T⁻¹m'G⁻¹m)/s` (9.4.23);
* `e'e = ε'ε − T v'(ζ̂ − ζ) − T b (ρ̂ − 1)`.

The proofs use the partitioned normal equations (Hayashi, Analytical Exercise 1.4(a),
`fwl_normal_equations`), the Schur-complement determinant and the partitioned inverse
(`part_inv_block_22`).
-/

namespace Hayashi.UnitRoots

open Finset
open Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
open scoped Matrix

variable {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]

/-- Hayashi, (9.4.7), p. 587: the design `X = [Z ⋮ L]` of the augmented autoregression, lagged
changes `Z` first and the lagged level `L` last. -/
noncomputable def adfDesign (Z : Matrix n κ ℝ) (L : n → ℝ) : Matrix n (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols Z (Matrix.replicateCol (Fin 1) L)

/-- Hayashi, (9.4.8), p. 587: the OLS estimate `ρ̂` of the coefficient of `y_{t−1}`. -/
noncomputable def adfRhoHat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  olsCoef (adfDesign Z L) Y (Sum.inr 0)

/-- Hayashi, (9.4.8), p. 587: the OLS estimates `ζ̂_j` of the coefficients of the lagged
changes. -/
noncomputable def adfZetaHat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : κ → ℝ :=
  fun j => olsCoef (adfDesign Z L) Y (Sum.inl j)

/-- Hayashi, p. 591: the OLS `s² = e'e/(T − K)` of the augmented autoregression. -/
noncomputable def adfS2 (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ := olsS2 (adfDesign Z L) Y

/-- Hayashi, (9.4.23), p. 591: the `t`-value for `ρ = 1`,
`(ρ̂ − 1)/(s √((ρ, ρ) element of (X'X)⁻¹))`. -/
noncomputable def adfTStat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  (adfRhoHat Z L Y - 1) / (√(adfS2 Z L Y) *
    √((((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0)))

/-- Hayashi, (9.4.13), p. 588: `G = T⁻¹ Σ z_t z_t'`, the lower-right block of `A_T`. -/
noncomputable def adfG (Z : Matrix n κ ℝ) : Matrix κ κ ℝ := (Fintype.card n : ℝ)⁻¹ • (Zᵀ * Z)

/-- Hayashi, (9.4.13), p. 588: `T⁻¹ Σ z_t w_t` (for `w = L`, `√T` times the off-diagonal block
of `A_T`; for `w = ε`, `T^{−1/2}` times the second block of `c_T`). -/
noncomputable def adfM (Z : Matrix n κ ℝ) (w : n → ℝ) : κ → ℝ :=
  (Fintype.card n : ℝ)⁻¹ • (Zᵀ *ᵥ w)

/-- Hayashi, (9.4.13), p. 588: the `(1, 1)` element `T⁻² Σ y_{t−1}²` of `A_T`. -/
noncomputable def adfA (L : n → ℝ) : ℝ := ((Fintype.card n : ℝ) ^ 2)⁻¹ * (L ⬝ᵥ L)

/-- Hayashi, (9.4.13), p. 588: the first element `T⁻¹ Σ y_{t−1} ε_t` of `c_T`. -/
noncomputable def adfB (L ε : n → ℝ) : ℝ := (Fintype.card n : ℝ)⁻¹ * (L ⬝ᵥ ε)

/-- The Schur complement `a − T⁻¹ m'G⁻¹m` (`T⁻²` times `y'M_Z y`). -/
noncomputable def adfDen (Z : Matrix n κ ℝ) (L : n → ℝ) : ℝ :=
  adfA L - (Fintype.card n : ℝ)⁻¹ * (adfM Z L ⬝ᵥ ((adfG Z)⁻¹ *ᵥ adfM Z L))

/-- `b − m'G⁻¹v` (`T⁻¹` times `y'M_Z ε`). -/
noncomputable def adfNum (Z : Matrix n κ ℝ) (L ε : n → ℝ) : ℝ :=
  adfB L ε - adfM Z L ⬝ᵥ ((adfG Z)⁻¹ *ᵥ adfM Z ε)

omit [Fintype κ] [DecidableEq κ] in
/-- `X'X` in blocks. -/
theorem adf_gram_eq (Z : Matrix n κ ℝ) (L : n → ℝ) :
    (adfDesign Z L)ᵀ * adfDesign Z L = Matrix.fromBlocks (Zᵀ * Z)
      (Zᵀ * Matrix.replicateCol (Fin 1) L) ((Matrix.replicateCol (Fin 1) L)ᵀ * Z)
      ((Matrix.replicateCol (Fin 1) L)ᵀ * Matrix.replicateCol (Fin 1) L) := by
  rw [adfDesign, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]

/-- A `1 × 1` matrix is the constant matrix of its entry, and its inverse has entry `x⁻¹`. -/
theorem adf_inv_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']

omit [DecidableEq κ] in
/-- `L'(Zδ) = (Z'L)'δ`. -/
theorem adf_dot_mulVec (Z : Matrix n κ ℝ) (L : n → ℝ) (δ : κ → ℝ) :
    L ⬝ᵥ (Z *ᵥ δ) = (Zᵀ *ᵥ L) ⬝ᵥ δ := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- **The augmented autoregression under the null** (Hayashi, (9.4.8)–(9.4.13), (9.4.23),
pp. 587–591). For `Y = L + Zζ + ε` (`ρ = 1`), `T = n > 0`, `det G ≠ 0` and Schur complement
`D = a − T⁻¹ m'G⁻¹m ≠ 0`: `X'X` is nonsingular, `T(ρ̂ − 1) = (b − m'G⁻¹v)/D`,
`ζ̂ − ζ = G⁻¹(v − (ρ̂ − 1)m)`, the `(ρ, ρ)` element of `(X'X)⁻¹` is `1/(T² D)`, and
`e'e = ε'ε − T v'(ζ̂ − ζ) − T b (ρ̂ − 1)`. -/
theorem adf_ols_null (Z : Matrix n κ ℝ) (L ε : n → ℝ) (ζ : κ → ℝ)
    (hn : 0 < Fintype.card n) (hG : (adfG Z).det ≠ 0) (hD : adfDen Z L ≠ 0) :
    ((adfDesign Z L)ᵀ * adfDesign Z L).det ≠ 0 ∧
      (Fintype.card n : ℝ) * (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) =
        adfNum Z L ε / adfDen Z L ∧
      adfZetaHat Z L (L + Z *ᵥ ζ + ε) - ζ = (adfG Z)⁻¹ *ᵥ
        (adfM Z ε - (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) • adfM Z L) ∧
      (((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0) =
        1 / ((Fintype.card n : ℝ) ^ 2 * adfDen Z L) ∧
      olsResid (adfDesign Z L) (L + Z *ᵥ ζ + ε) ⬝ᵥ olsResid (adfDesign Z L) (L + Z *ᵥ ζ + ε) =
        ε ⬝ᵥ ε - (Fintype.card n : ℝ) * (adfM Z ε ⬝ᵥ (adfZetaHat Z L (L + Z *ᵥ ζ + ε) - ζ)) -
          (Fintype.card n : ℝ) * adfB L ε * (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) := by
  set c : ℝ := (Fintype.card n : ℝ) with hc_def
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set S : Matrix κ κ ℝ := Zᵀ * Z with hS_def
  set Lc : Matrix n (Fin 1) ℝ := Matrix.replicateCol (Fin 1) L with hLc
  have hGS : adfG Z = c⁻¹ • S := rfl
  have hSdet : S.det ≠ 0 := by
    rw [hGS, Matrix.det_smul] at hG
    exact right_ne_zero_of_mul hG
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hSdet
  have hGinv : (adfG Z)⁻¹ = c • S⁻¹ := by
    rw [hGS]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hSu]
  set u : κ → ℝ := Zᵀ *ᵥ L with hu
  set w : κ → ℝ := Zᵀ *ᵥ ε with hw
  set K : ℝ := L ⬝ᵥ L - u ⬝ᵥ (S⁻¹ *ᵥ u) with hK
  have hDK : adfDen Z L = (c ^ 2)⁻¹ * K := by
    simp only [adfDen, adfA, adfM, hGinv, ← hu, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hK]
    field_simp
    ring
  have hNK : adfNum Z L ε = c⁻¹ * (L ⬝ᵥ ε - u ⬝ᵥ (S⁻¹ *ᵥ w)) := by
    simp only [adfNum, adfB, adfM, hGinv, ← hu, ← hw, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hKne : K ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDK
    exact hD hDK
  -- the Schur complement as a `1 × 1` matrix
  have hSc : (Lcᵀ * Lc - Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)) 0 0 = K := by
    have e1 : (Lcᵀ * Lc) 0 0 = L ⬝ᵥ L := by
      rw [hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mul_replicateCol_apply]
    have e2 : (Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)) 0 0 = u ⬝ᵥ (S⁻¹ *ᵥ u) := by
      rw [hLc, Matrix.transpose_replicateCol, ← Matrix.replicateCol_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
        ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol_apply,
        adf_dot_mulVec]
    rw [Matrix.sub_apply, e1, e2]
  have hScdet : (Lcᵀ * Lc - Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)).det ≠ 0 := by
    rw [Matrix.det_fin_one, hSc]; exact hKne
  have hXX := adf_gram_eq Z L
  have hdet : ((adfDesign Z L)ᵀ * adfDesign Z L).det ≠ 0 := by
    rw [hXX]
    let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hSu
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact mul_ne_zero hSdet hScdet
  -- the normal equations in blocks
  set Y := L + Z *ᵥ ζ + ε with hY
  set b := olsCoef (adfDesign Z L) Y with hb
  set r : ℝ := b (Sum.inr 0) - 1 with hr
  set δ : κ → ℝ := (b ∘ Sum.inl) - ζ with hδ
  obtain ⟨hn1, hn2⟩ := fwl_normal_equations Z Lc hdet Y
  change (Zᵀ * Z) *ᵥ (b ∘ Sum.inl) + (Zᵀ * Lc) *ᵥ (b ∘ Sum.inr) = Zᵀ *ᵥ Y at hn1
  change (Lcᵀ * Z) *ᵥ (b ∘ Sum.inl) + (Lcᵀ * Lc) *ᵥ (b ∘ Sum.inr) = Lcᵀ *ᵥ Y at hn2
  have hbinr : (b ∘ Sum.inr) = fun _ => b (Sum.inr 0) := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  have hZL : (Zᵀ * Lc) *ᵥ (b ∘ Sum.inr) = b (Sum.inr 0) • u := by
    rw [hbinr, ← Matrix.mulVec_mulVec, hLc]
    have : Matrix.replicateCol (Fin 1) L *ᵥ (fun _ => b (Sum.inr 0)) = b (Sum.inr 0) • L := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this, Matrix.mulVec_smul]
  have hE1 : S *ᵥ δ + r • u = w := by
    have h := hn1
    have e : Zᵀ *ᵥ Y = u + S *ᵥ ζ + w := by
      rw [hY, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [hZL, e] at h
    rw [hδ, Matrix.mulVec_sub, hr, sub_smul, one_smul]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  have hE2 : u ⬝ᵥ δ + r * (L ⬝ᵥ L) = L ⬝ᵥ ε := by
    have h := congrFun hn2 0
    have e1 : ((Lcᵀ * Z) *ᵥ (b ∘ Sum.inl)) 0 = L ⬝ᵥ (Z *ᵥ (b ∘ Sum.inl)) := by
      rw [← Matrix.mulVec_mulVec, hLc, Matrix.transpose_replicateCol,
        Matrix.replicateRow_mulVec_eq_const]
      rfl
    have e2 : ((Lcᵀ * Lc) *ᵥ (b ∘ Sum.inr)) 0 = b (Sum.inr 0) * (L ⬝ᵥ L) := by
      rw [hbinr, hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mul_replicateCol]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      ring
    have e3 : (Lcᵀ *ᵥ Y) 0 = L ⬝ᵥ L + L ⬝ᵥ (Z *ᵥ ζ) + L ⬝ᵥ ε := by
      rw [hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mulVec_eq_const]
      simp only [Function.const_apply, hY, dotProduct_add]
    rw [Pi.add_apply, e1, e2, e3, adf_dot_mulVec, adf_dot_mulVec] at h
    rw [hδ, dotProduct_sub, hr]
    linarith
  -- solve
  have hδeq : δ = S⁻¹ *ᵥ (w - r • u) := by
    rw [← hE1, add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSu,
      Matrix.one_mulVec]
  have hrK : r * K = L ⬝ᵥ ε - u ⬝ᵥ (S⁻¹ *ᵥ w) := by
    rw [hδeq, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hE2
    rw [hK]
    linarith
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · change c * r = _
    rw [hNK, hDK, ← hrK]
    field_simp
  · change δ = _
    rw [hδeq, hGinv]
    change S⁻¹ *ᵥ (w - r • u) = (c • S⁻¹) *ᵥ (c⁻¹ • w - r • c⁻¹ • u)
    rw [smul_comm r c⁻¹ u, ← smul_sub, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  · have hb22 := part_inv_block_22 S (Zᵀ * Lc) (Lcᵀ * Z) (Lcᵀ * Lc) hSdet hScdet
    have e : (((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0) =
        (Matrix.fromBlocks S (Zᵀ * Lc) (Lcᵀ * Z) (Lcᵀ * Lc))⁻¹.toBlocks₂₂ 0 0 := by
      rw [hXX]; rfl
    rw [e, hb22, adf_inv_fin_one, hSc, hDK]
    field_simp
  · -- `e'e = e'ε` and `e = ε − Zδ − rL`
    set X := adfDesign Z L with hX
    have hne := (eq_1_2_3 X hdet Y).2
    have he : olsResid X Y = ε - Z *ᵥ δ - r • L := by
      have hcol : Matrix.replicateCol (Fin 1) L *ᵥ (b ∘ Sum.inr) = b (Sum.inr 0) • L := by
        rw [hbinr]; funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      have hXb : X *ᵥ b = Z *ᵥ (b ∘ Sum.inl) + b (Sum.inr 0) • L := by
        rw [hX, adfDesign, Matrix.fromCols_mulVec, hcol]
      have e0 : olsResid X Y = Y - X *ᵥ b := rfl
      rw [e0, hXb, hδ, hr, Matrix.mulVec_sub, sub_smul, one_smul, hY]
      abel
    have hee : olsResid X Y ⬝ᵥ olsResid X Y = olsResid X Y ⬝ᵥ ε := by
      have h1 : olsResid X Y ⬝ᵥ (X *ᵥ b) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hne, zero_dotProduct]
      have h2 : Y = X *ᵥ b + olsResid X Y := by rw [olsResid]; abel
      have h3 : olsResid X Y ⬝ᵥ Y = olsResid X Y ⬝ᵥ ε := by
        have hXc : X *ᵥ Sum.elim ζ (fun _ => 1) = L + Z *ᵥ ζ := by
          rw [hX, adfDesign, Matrix.fromCols_mulVec_sumElim]
          have : Matrix.replicateCol (Fin 1) L *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = L := by
            funext i; simp [Matrix.mulVec, dotProduct]
          rw [this, add_comm]
        have h4 : olsResid X Y ⬝ᵥ (X *ᵥ Sum.elim ζ (fun _ => 1)) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hne, zero_dotProduct]
        have hYeq : Y = X *ᵥ Sum.elim ζ (fun _ => 1) + ε := by rw [hXc]
        calc olsResid X Y ⬝ᵥ Y = olsResid X Y ⬝ᵥ (X *ᵥ Sum.elim ζ (fun _ => 1) + ε) := by
              rw [← hYeq]
          _ = olsResid X Y ⬝ᵥ ε := by rw [dotProduct_add, h4, zero_add]
      calc olsResid X Y ⬝ᵥ olsResid X Y = olsResid X Y ⬝ᵥ (Y - X *ᵥ b) := by
            rw [olsResid]
        _ = olsResid X Y ⬝ᵥ ε := by rw [dotProduct_sub, h1, sub_zero, h3]
    rw [hee, he, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (Z *ᵥ δ) ε, adf_dot_mulVec, adfM, adfB, smul_dotProduct, smul_eq_mul,
      dotProduct_comm L ε]
    change _ = ε ⬝ᵥ ε - c * (c⁻¹ * (w ⬝ᵥ δ)) - c * (c⁻¹ * (ε ⬝ᵥ L)) * r
    field_simp
    ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The augmented autoregression: the limit theorem

Hayashi, *Econometrics*, §9.4, pp. 587–591: the asymptotics of the OLS estimate of the augmented
autoregression under the unit-root null, (9.4.13)–(9.4.15), (9.4.20), (9.4.22)–(9.4.24) and the
consistency of `ζ̂` and of `s²`, as a theorem about an arbitrary sequence of designs.

For each sample size `T` the observations are indexed by `Fin T`; the lagged changes form the
matrix `Z_T` (columns indexed by `κ`), the lagged level the vector `L_T`, the errors `ε_T`, and the
regressand is `Y_T = L_T + Z_T ζ + ε_T` (`ρ = 1`). The hypotheses are the convergence statements
that the book establishes for the elements of `A_T` and `c_T` (9.4.13):

* `(T⁻² Σ y_{t−1}², T⁻¹ Σ y_{t−1}ε_t) ⇒ (A, B)` jointly, `A > 0` a.s. (the `(1,1)` element of
  `A_T` and the first element of `c_T`; Proposition 9.2(a) and (9.4.16));
* `T⁻¹ Σ Δy_{t−j} y_{t−1} = O_p(1)` (so that the off-diagonal blocks of `A_T`, `T^{−1/2}`
  times it, vanish: (9.4.14));
* `G_T = T⁻¹ Σ z_t z_t' →p Γ` nonsingular (the lower-right block, ergodic stationarity);
* `T⁻¹ Σ z_t ε_t →p 0` and `T⁻¹ Σ ε_t² →p σ² > 0`.

The joint convergence of `(A_T, c_T)` that the book's footnote 5 (p. 589) obtains from Chan and Wei
(1988) is not needed: `T(ρ̂ − 1)` is the ratio `(b − m'G⁻¹v)/(a − T⁻¹m'G⁻¹m)`
(`adf_ols_null`), whose correction terms are `o_p(1)` by the product rules for stochastic orders.
The conclusions (`adf_limit`):

* `T(ρ̂ − 1) ⇒ B/A` ((9.4.20) in the book's case);
* `ζ̂ →p ζ` (consistency, used in (9.4.22));
* `s² →p σ²`;
* `t ⇒ B/(σ √A)` ((9.4.24) in the book's case);
* `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ B/(A (1 − ζ_1 − ⋯ − ζ_p))` when `Σ ζ_j ≠ 1` ((9.4.22),
  (9.4.25)).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics Hayashi.FiniteSampleOLS
open scoped Matrix ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-! ### Measurability -/

/-- Matrix inversion is measurable (`A⁻¹ = (det A)⁻¹ adj A`). -/
theorem adfl_measurable_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun M : Matrix ι ι ℝ => M⁻¹ := by
  have h : (fun M : Matrix ι ι ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

/-- The design `[Z ⋮ L]` depends continuously on `(Z, L)`. -/
theorem adfl_continuous_design {n κ : Type*} :
    Continuous fun p : Matrix n κ ℝ × (n → ℝ) => adfDesign p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases j with j | j
  · exact continuous_fst.matrix_elem i j
  · exact (continuous_apply i).comp continuous_snd

/-- A statistic `F((g D)⁻¹, D)` of the data `D = (Z, L, ε)`, with `g`, `F` continuous, is
measurable when the data are. -/
theorem adfl_measurable_stat {n κ ι E : Type*} [Finite n] [Finite κ] [Fintype ι]
    [DecidableEq ι] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {g : Matrix n κ ℝ × (n → ℝ) × (n → ℝ) → Matrix ι ι ℝ} (hg : Continuous g)
    {F : Matrix ι ι ℝ → Matrix n κ ℝ × (n → ℝ) × (n → ℝ) → E}
    (hF : Continuous fun p : Matrix ι ι ℝ × (Matrix n κ ℝ × (n → ℝ) × (n → ℝ)) => F p.1 p.2)
    {Z : Ω → Matrix n κ ℝ} {L ε : Ω → n → ℝ} (hZ : Measurable Z) (hL : Measurable L)
    (hε : Measurable ε) :
    Measurable fun ω => F (g (Z ω, L ω, ε ω))⁻¹ (Z ω, L ω, ε ω) := by
  have : SecondCountableTopology (Matrix n κ ℝ) :=
    inferInstanceAs (SecondCountableTopology (n → κ → ℝ))
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hX : Measurable fun ω => (Z ω, L ω, ε ω) := hZ.prodMk (hL.prodMk hε)
  exact hF.measurable2 (adfl_measurable_inv.comp (hg.measurable.comp hX)) hX

/-! ### Stochastic-order bookkeeping -/

/-- A sequence converging in probability to a constant is `O_p(1)`. -/
theorem adfl_isOpOne_of_plim {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P X atTop (fun _ => c)) : IsOpOne P X := by
  have h0 : TendstoInMeasure P (fun n ω => X n ω - c) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 h
  have hc : IsOpOne P (fun (_ : ℕ) (_ : Ω) => c) := fun ε _ =>
    ⟨|c|, Eventually.of_forall fun n => by simp⟩
  have := stochorder_isOpOne_add_isop h0 hc
  simpa using this

/-- A finite sum of `O_p(1)` sequences is `O_p(1)`. -/
theorem adfl_sum_isOpOne {α : Type*} (s : Finset α) {u : α → ℕ → Ω → ℝ}
    (hu : ∀ a ∈ s, IsOpOne P (u a)) : IsOpOne P (fun n ω => ∑ a ∈ s, u a n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact adfl_isOpOne_of_plim (c := 0)
      (modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ => (0 : ℝ))
        tendsto_const_nhds)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact stochorder_isOpOne_add (hu a (Finset.mem_insert_self a s))
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

/-- `T⁻¹ → 0` as a degenerate sequence of random variables. -/
theorem adfl_inv_nat : TendstoInMeasure P (fun (T : ℕ) (_ : Ω) => (T : ℝ)⁻¹) atTop
    (fun _ => 0) :=
  modes_tendstoInMeasure_of_tendsto_const (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- `M_T →p M₀` and `x_T →p 0` (entrywise) give `M_T x_T →p 0`. -/
theorem adfl_mulVec_plim_zero {ι κ : Type*} [Fintype κ] {M : ℕ → Ω → Matrix ι κ ℝ}
    {M₀ : Matrix ι κ ℝ} (hM : PlimMat P M M₀) {x : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, TendstoInMeasure P (fun n ω => x n ω k) atTop (fun _ => 0)) (i : ι) :
    TendstoInMeasure P (fun n ω => (M n ω *ᵥ x n ω) i) atTop (fun _ => 0) := by
  have h := slutsky_isop_finset_sum (P := P) Finset.univ
    (u := fun k n ω => M n ω i k * x n ω k) fun k _ => by
      have := cmt_plim_mul (hM i k) (hx k)
      rw [mul_zero] at this
      exact this
  exact h

/-- `M_T →p M₀` and `x_T = O_p(1)` (entrywise) give `M_T x_T = O_p(1)`. -/
theorem adfl_mulVec_isOpOne {ι κ : Type*} [Fintype κ] {M : ℕ → Ω → Matrix ι κ ℝ}
    {M₀ : Matrix ι κ ℝ} (hM : PlimMat P M M₀) {x : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, IsOpOne P (fun n ω => x n ω k)) (i : ι) :
    IsOpOne P (fun n ω => (M n ω *ᵥ x n ω) i) :=
  adfl_sum_isOpOne (P := P) Finset.univ (u := fun k n ω => M n ω i k * x n ω k) fun k _ =>
    stochorder_isOpOne_mul (adfl_isOpOne_of_plim (hM i k)) (hx k)

/-- `x_T = O_p(1)` and `y_T →p 0` (entrywise) give `x_T'y_T →p 0`. -/
theorem adfl_dot_plim_zero {κ : Type*} [Fintype κ] {x y : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, IsOpOne P (fun n ω => x n ω k))
    (hy : ∀ k, TendstoInMeasure P (fun n ω => y n ω k) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => x n ω ⬝ᵥ y n ω) atTop (fun _ => 0) := by
  have h := slutsky_isop_finset_sum (P := P) Finset.univ
    (u := fun k n ω => y n ω k * x n ω k) fun k _ => stochorder_isop_mul_isOpOne (hy k) (hx k)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dotProduct, mul_comm]

/-! ### The limit theorem -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The augmented autoregression under the unit-root null** (Hayashi, (9.4.13)–(9.4.24),
pp. 587–591, for an arbitrary number of lagged changes and an arbitrary design). Under the
hypotheses listed in the module docstring:
(1) `T(ρ̂ − 1) ⇒ B/A`; (2) `ζ̂ →p ζ`; (3) `s² →p σ²`; (4) `t ⇒ B/(σ √A)`; (5) when
`ζ_1 + ⋯ + ζ_p ≠ 1`, `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ B/(A (1 − ζ_1 − ⋯ − ζ_p))`. -/
theorem adf_limit [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : (T : ℕ) → Ω → Matrix (Fin T) κ ℝ} {L ε : (T : ℕ) → Ω → Fin T → ℝ}
    (hZm : ∀ T, Measurable (Z T)) (hLm : ∀ T, Measurable (L T)) (hεm : ∀ T, Measurable (ε T))
    (ζ : κ → ℝ) {A B : Ω' → ℝ}
    (hAB : TendstoInDistribution (fun T ω => (adfA (L T ω), adfB (L T ω) (ε T ω))) atTop
      (fun x => (A x, B x)) (fun _ => P) P')
    (hA : ∀ᵐ x ∂P', 0 < A x)
    (hm : ∀ i, IsOpOne P (fun T ω => adfM (Z T ω) (L T ω) i))
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.det ≠ 0) (hG : PlimMat P (fun T ω => adfG (Z T ω)) Γ)
    (hv : ∀ i, TendstoInMeasure P (fun T ω => adfM (Z T ω) (ε T ω) i) atTop (fun _ => 0))
    {σ2 : ℝ} (hσ : 0 < σ2)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (ε T ω ⬝ᵥ ε T ω)) atTop (fun _ => σ2)) :
    TendstoInDistribution
        (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) - 1))
        atTop (fun x => B x / A x) (fun _ => P) P' ∧
      (∀ j, TendstoInMeasure P
        (fun T ω => adfZetaHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) j) atTop
        (fun _ => ζ j)) ∧
      TendstoInMeasure P (fun T ω => adfS2 (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω))
        atTop (fun _ => σ2) ∧
      TendstoInDistribution
        (fun T ω => adfTStat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω))
        atTop (fun x => B x / (√σ2 * √(A x))) (fun _ => P) P' ∧
      (∑ j, ζ j ≠ 1 → TendstoInDistribution
        (fun (T : ℕ) ω => (T : ℝ) *
          (adfRhoHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) - 1) /
          (1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) j))
        atTop (fun x => B x / A x / (1 - ∑ j, ζ j)) (fun _ => P) P') := by
  -- notation
  set Y : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => L T ω + Z T ω *ᵥ ζ + ε T ω with hY
  set Gi : ℕ → Ω → Matrix κ κ ℝ := fun T ω => (adfG (Z T ω))⁻¹ with hGi_def
  set m : ℕ → Ω → κ → ℝ := fun T ω => adfM (Z T ω) (L T ω) with hm_def
  set v : ℕ → Ω → κ → ℝ := fun T ω => adfM (Z T ω) (ε T ω) with hv_def
  set Den : ℕ → Ω → ℝ := fun T ω => adfDen (Z T ω) (L T ω) with hDen_def
  set Num : ℕ → Ω → ℝ := fun T ω => adfNum (Z T ω) (L T ω) (ε T ω) with hNum_def
  have hcard : ∀ T : ℕ, (Fintype.card (Fin T) : ℝ) = T := fun T => by simp
  -- measurability
  have hcG : ∀ T, Continuous fun D : Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ) =>
      adfG D.1 := fun T => by unfold adfG; fun_prop
  have hcX : ∀ T, Continuous fun D : Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ) =>
      (adfDesign D.1 D.2.1)ᵀ * adfDesign D.1 D.2.1 := fun T => by
    have h := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    exact (h.matrix_transpose).matrix_mul h
  have hDenm : ∀ T, Measurable (Den T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M D => adfA D.2.1 -
      (Fintype.card (Fin T) : ℝ)⁻¹ * (adfM D.1 D.2.1 ⬝ᵥ (M *ᵥ adfM D.1 D.2.1)))
      (by unfold adfA adfM; fun_prop) (hZm T) (hLm T) (hεm T)
  have hNumm : ∀ T, Measurable (Num T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M D => adfB D.2.1 D.2.2 -
      adfM D.1 D.2.1 ⬝ᵥ (M *ᵥ adfM D.1 D.2.2))
      (by unfold adfB adfM; fun_prop) (hZm T) (hLm T) (hεm T)
  have hGim : ∀ T, Measurable (Gi T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M _ => M) (by fun_prop) (hZm T) (hLm T) (hεm T)
  have hdetm : ∀ T, Measurable fun ω => (adfG (Z T ω)).det := fun T =>
    (continuous_id.matrix_det.measurable).comp ((hcG T).measurable.comp
      ((hZm T).prodMk ((hLm T).prodMk (hεm T))))
  have hcoefm : ∀ T, Measurable fun ω =>
      olsCoef (adfDesign (Z T ω) (L T ω)) (Y T ω) := fun T => by
    have hd := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    refine adfl_measurable_stat (hcX T)
      (F := fun M D => M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2)))
      ?_ (hZm T) (hLm T) (hεm T)
    have hd' := hd.comp (continuous_snd (X := Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))
    exact continuous_fst.matrix_mulVec ((hd'.matrix_transpose).matrix_mulVec (by fun_prop))
  have hrhom : ∀ T, Measurable fun ω => adfRhoHat (Z T ω) (L T ω) (Y T ω) := fun T =>
    measurable_pi_apply (Sum.inr 0) |>.comp (hcoefm T)
  have hzetam : ∀ T j, Measurable fun ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) j := fun T j =>
    measurable_pi_apply (Sum.inl j) |>.comp (hcoefm T)
  have hs2m : ∀ T, Measurable fun ω => adfS2 (Z T ω) (L T ω) (Y T ω) := fun T => by
    have hd := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    refine adfl_measurable_stat (hcX T)
      (F := fun M D => (((D.2.1 + D.1 *ᵥ ζ + D.2.2) - adfDesign D.1 D.2.1 *ᵥ
        (M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2)))) ⬝ᵥ
        ((D.2.1 + D.1 *ᵥ ζ + D.2.2) - adfDesign D.1 D.2.1 *ᵥ
        (M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2))))) /
        ((Fintype.card (Fin T) : ℝ) - Fintype.card (κ ⊕ Fin 1)))
      ?_ (hZm T) (hLm T) (hεm T)
    have hd' := hd.comp (continuous_snd (X := Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))
    have hy : Continuous fun p : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ ×
        (Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ)) =>
        p.2.2.1 + p.2.1 *ᵥ ζ + p.2.2.2 := by fun_prop
    have hr := hy.sub (hd'.matrix_mulVec (continuous_fst.matrix_mulVec
      ((hd'.matrix_transpose).matrix_mulVec hy)))
    exact (hr.dotProduct hr).div_const _
  have hentm : ∀ T, Measurable fun ω =>
      (((adfDesign (Z T ω) (L T ω))ᵀ * adfDesign (Z T ω) (L T ω))⁻¹) (Sum.inr 0) (Sum.inr 0) :=
    fun T => adfl_measurable_stat (hcX T) (F := fun M _ => M (Sum.inr 0) (Sum.inr 0))
      (by fun_prop) (hZm T) (hLm T) (hεm T)
  -- Step 1: `G⁻¹ →p Γ⁻¹`
  have hGinv : PlimMat P Gi Γ⁻¹ := cmt_plimMat_comp hG (cmt_continuousAt_matrix_inv hΓ)
  -- Step 2: `G⁻¹ v →p 0`, `m'G⁻¹v →p 0`, `T⁻¹ m'G⁻¹m →p 0`
  have hGv : ∀ i, TendstoInMeasure P (fun T ω => (Gi T ω *ᵥ v T ω) i) atTop (fun _ => 0) :=
    adfl_mulVec_plim_zero hGinv hv
  have hGm : ∀ i, IsOpOne P (fun T ω => (Gi T ω *ᵥ m T ω) i) := adfl_mulVec_isOpOne hGinv hm
  have hmGv : TendstoInMeasure P (fun T ω => m T ω ⬝ᵥ (Gi T ω *ᵥ v T ω)) atTop (fun _ => 0) :=
    adfl_dot_plim_zero hm hGv
  have hmGm : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (m T ω ⬝ᵥ (Gi T ω *ᵥ m T ω))) atTop
      (fun _ => 0) := by
    have h := adfl_dot_plim_zero (P := P) hm (y := fun (T : ℕ) ω => (T : ℝ)⁻¹ • (Gi T ω *ᵥ m T ω))
      fun k => stochorder_isop_mul_isOpOne adfl_inv_nat (hGm k)
    refine h.congr_left fun T => Eventually.of_forall fun ω => ?_
    simp only [dotProduct_smul, smul_eq_mul]
    rfl
  -- Step 3: `(Den, Num) ⇒ (A, B)`
  have hDenNum : TendstoInDistribution (fun T ω => (Den T ω, Num T ω)) atTop
      (fun x => (A x, B x)) (fun _ => P) P' := by
    have hsub : TendstoInMeasure P (fun T ω => (Den T ω - adfA (L T ω),
        Num T ω - adfB (L T ω) (ε T ω))) atTop (fun _ => ((0 : ℝ), (0 : ℝ))) := by
      refine cmt_plim_prod ?_ ?_
      · have h := theorem_6_6 hmGm (g := fun x : ℝ => -x) continuous_neg.continuousAt
        refine (h.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right ?_
        · simp only [hDen_def, adfDen, hcard]; ring
        · exact Eventually.of_forall fun _ => by simp
      · have h := theorem_6_6 hmGv (g := fun x : ℝ => -x) continuous_neg.continuousAt
        refine (h.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right ?_
        · simp only [hNum_def, adfNum]; ring
        · exact Eventually.of_forall fun _ => by simp
    have hAm : ∀ T, Measurable fun ω => adfA (L T ω) := fun T =>
      (by unfold adfA; fun_prop : Continuous fun l : Fin T → ℝ => adfA l).measurable.comp (hLm T)
    have hBm : ∀ T, Measurable fun ω => adfB (L T ω) (ε T ω) := fun T =>
      (by unfold adfB; fun_prop : Continuous fun p : (Fin T → ℝ) × (Fin T → ℝ) =>
        adfB p.1 p.2).measurable.comp ((hLm T).prodMk (hεm T))
    have h := lemma_2_4_a hAB hsub fun T =>
      (((hDenm T).sub (hAm T)).prodMk ((hNumm T).sub (hBm T))).aemeasurable
    refine h.congr (fun T => ae_of_all _ fun ω => ?_) (ae_of_all _ fun x => ?_)
    · simp
    · simp
  -- Step 4: the bad events `det G · Den = 0` have vanishing probability
  have hdetG : TendstoInMeasure P (fun T ω => (adfG (Z T ω)).det) atTop (fun _ => Γ.det) := by
    have hc : Continuous fun M : Matrix κ κ ℝ => (Matrix.of fun (_ _ : Fin 1) => M.det) :=
      continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det
    exact cmt_plimMat_comp hG hc.continuousAt 0 0
  set Dz : ℕ → Ω → ℝ := fun T ω => (adfG (Z T ω)).det * Den T ω with hDz
  have hDz_dist : TendstoInDistribution Dz atTop (fun x => Γ.det * A x) (fun _ => P) P' := by
    have h := (hDenNum.prodMk_of_tendstoInMeasure_const _ _ _ hdetG
      fun T => (hdetm T).aemeasurable).continuous_comp
      (g := fun p : (ℝ × ℝ) × ℝ => p.2 * p.1.1) (by fun_prop)
    exact h
  have hAnull : P' {x | ¬ 0 < A x} = 0 := ae_iff.1 hA
  have hP0 : Tendsto (fun T => P {ω | Dz T ω = 0}) atTop (𝓝 0) :=
    df_measure_eq_zero_tendsto hDz_dist (measure_mono_null
      (fun x (hx : Γ.det * A x = 0) (hA0 : 0 < A x) => mul_ne_zero hΓ hA0.ne' hx) hAnull)
  have hgood : ∀ T, 1 ≤ T → ∀ ω, Dz T ω ≠ 0 →
      (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) = Num T ω / Den T ω ∧
      adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ = Gi T ω *ᵥ
        (v T ω - (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) • m T ω) ∧
      (((adfDesign (Z T ω) (L T ω))ᵀ * adfDesign (Z T ω) (L T ω))⁻¹) (Sum.inr 0) (Sum.inr 0) =
        1 / ((T : ℝ) ^ 2 * Den T ω) ∧
      olsResid (adfDesign (Z T ω) (L T ω)) (Y T ω) ⬝ᵥ
          olsResid (adfDesign (Z T ω) (L T ω)) (Y T ω) =
        ε T ω ⬝ᵥ ε T ω - (T : ℝ) * (v T ω ⬝ᵥ (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ)) -
          (T : ℝ) * adfB (L T ω) (ε T ω) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) := by
    intro T hT ω hne
    obtain ⟨-, h2, h3, h4, h5⟩ := adf_ols_null (Z T ω) (L T ω) (ε T ω) ζ
      (by rw [Fintype.card_fin]; omega) (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [hcard] at h2 h4 h5
    exact ⟨h2, h3, h4, h5⟩
  -- Step 5: `T(ρ̂ − 1) ⇒ B/A`
  have hρ : TendstoInDistribution
      (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) atTop
      (fun x => B x / A x) (fun _ => P) P' := by
    refine df_limit hDenNum (H := fun p : ℝ × ℝ => p.2 / p.1) (measurable_snd.div measurable_fst)
      ?_ hP0 (fun T => (measurable_const.mul ((hrhom T).sub_const 1)).aemeasurable) ?_
    · have hsub : (fun x => (A x, B x)) ⁻¹'
          {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.2 / p.1) p} ⊆ {x | ¬ 0 < A x} :=
        fun x hx hA0 => hx (continuousAt_snd.div continuousAt_fst hA0.ne')
      exact measure_mono_null hsub hAnull
    · filter_upwards [eventually_ge_atTop 1] with T hT ω hne
      exact (hgood T hT ω hne).1
  -- Step 6: `ζ̂ →p ζ`
  have hρO : IsOpOne P (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) :=
    stochorder_isOpOne_of_tendstoInDistribution hρ
  have hr0 : TendstoInMeasure P (fun (T : ℕ) ω =>
      (T : ℝ)⁻¹ * ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1))) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hρO
  have hinvmul : ∀ T : ℕ, 1 ≤ T → ∀ x : ℝ, (T : ℝ)⁻¹ * ((T : ℝ) * x) = x := fun T hT x => by
    have : (T : ℝ) ≠ 0 := by positivity
    field_simp
  have hδ : ∀ j, TendstoInMeasure P
      (fun T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) atTop (fun _ => 0) := by
    intro j
    set Rz : ℕ → Ω → ℝ := fun T ω => (Gi T ω *ᵥ v T ω) j - (T : ℝ)⁻¹ *
      ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) * (Gi T ω *ᵥ m T ω) j with hRz
    have hR0 : TendstoInMeasure P Rz atTop (fun _ => 0) := by
      have h := theorem_6_6_pair (hGv j) (stochorder_isop_mul_isOpOne hr0 (hGm j))
        (g := fun p : ℝ × ℝ => p.1 - p.2) (continuous_fst.sub continuous_snd).continuousAt
      exact h.congr_right (Eventually.of_forall fun _ => by
        change (0 : ℝ) - 0 = 0; ring)
    have hsub := df_tendstoInMeasure_sub_of_eq_off (P := P)
      (R := fun T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) (Y := Rz) hP0 (by
        filter_upwards [eventually_ge_atTop 1] with T hT ω hne
        rw [(hgood T hT ω hne).2.1, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        simp only [hRz]
        rw [hinvmul T hT])
    have h := stochorder_isop_add hsub hR0
    refine h.congr_left fun T => Eventually.of_forall fun ω => ?_
    simp
  have hζ : ∀ j, TendstoInMeasure P
      (fun T ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) j) atTop (fun _ => ζ j) := fun j =>
    modes_tendstoInMeasure_iff_sub.2 (hδ j)
  -- Step 7: `s² →p σ²`
  set K : ℝ := (Fintype.card (κ ⊕ Fin 1) : ℝ) with hK
  have hcT : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) - K)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℕ => (T : ℝ) - K) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun T : ℕ => 1 + K / ((T : ℝ) - K)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with T hT
    field_simp
    ring
  have hbO : IsOpOne P (fun T ω => adfB (L T ω) (ε T ω)) :=
    stochorder_isOpOne_of_tendstoInDistribution (hAB.continuous_comp continuous_snd)
  have hvO : ∀ k, IsOpOne P (fun T ω => v T ω k) := fun k => stochorder_isOpOne_of_isop (hv k)
  set Rs : ℕ → Ω → ℝ := fun T ω => (T : ℝ) / ((T : ℝ) - K) * ((T : ℝ)⁻¹ * (ε T ω ⬝ᵥ ε T ω) -
    v T ω ⬝ᵥ (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) - adfB (L T ω) (ε T ω) *
    ((T : ℝ)⁻¹ * ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)))) with hRs_def
  have hRs : TendstoInMeasure P Rs atTop (fun _ => σ2) := by
    have h1 := adfl_dot_plim_zero (P := P) hvO
      (y := fun T ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) hδ
    have h2 := stochorder_isop_mul_isOpOne hr0 hbO
    have h3 := theorem_6_6_pair (theorem_6_6_pair hq h1 (g := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt) h2
      (g := fun p : ℝ × ℝ => p.1 - p.2) (continuous_fst.sub continuous_snd).continuousAt
    have h4 := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P) hcT) h3
    refine (h4.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right
      (Eventually.of_forall fun _ => by change (1 : ℝ) * (σ2 - 0 - 0) = σ2; ring)
    simp only [hRs_def]
    ring
  have hs2 : TendstoInMeasure P (fun T ω => adfS2 (Z T ω) (L T ω) (Y T ω)) atTop
      (fun _ => σ2) := by
    have hsub := df_tendstoInMeasure_sub_of_eq_off (P := P)
      (R := fun T ω => adfS2 (Z T ω) (L T ω) (Y T ω)) (Y := Rs) hP0 (by
        filter_upwards [eventually_gt_atTop (Fintype.card (κ ⊕ Fin 1))] with T hT ω hne
        have hT1 : 1 ≤ T := by omega
        have hTK : (T : ℝ) - K ≠ 0 := by
          rw [hK, sub_ne_zero]; exact_mod_cast hT.ne'
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        simp only [hRs_def]
        rw [adfS2, olsS2, (hgood T hT1 ω hne).2.2.2, Fintype.card_fin, ← hK,
          hinvmul T hT1]
        field_simp)
    have h := stochorder_isop_add hsub (modes_tendstoInMeasure_iff_sub.1 hRs)
    refine modes_tendstoInMeasure_iff_sub.2 (h.congr_left fun T => Eventually.of_forall
      fun ω => ?_)
    simp
  -- Step 8: `t ⇒ B/(σ √A)`
  have hY3 : TendstoInDistribution
      (fun T ω => ((Den T ω, Num T ω), adfS2 (Z T ω) (L T ω) (Y T ω))) atTop
      (fun x => ((A x, B x), σ2)) (fun _ => P) P' :=
    hDenNum.prodMk_of_tendstoInMeasure_const _ _ _ hs2 fun T => (hs2m T).aemeasurable
  have ht : TendstoInDistribution (fun T ω => adfTStat (Z T ω) (L T ω) (Y T ω)) atTop
      (fun x => (B x / A x) / (√σ2 * √(1 / A x))) (fun _ => P) P' := by
    refine df_limit hY3 (H := fun p : (ℝ × ℝ) × ℝ => (p.1.2 / p.1.1) / (√p.2 * √(1 / p.1.1)))
      (((measurable_fst.snd).div measurable_fst.fst).div
        ((Real.continuous_sqrt.measurable.comp measurable_snd).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst.fst))))
      ?_ hP0 (fun T => (((hrhom T).sub_const 1).div
        ((Real.continuous_sqrt.measurable.comp (hs2m T)).mul
          (Real.continuous_sqrt.measurable.comp (hentm T)))).aemeasurable) ?_
    · have hsub : (fun x => ((A x, B x), σ2)) ⁻¹' {p : (ℝ × ℝ) × ℝ | ¬ContinuousAt
          (fun p : (ℝ × ℝ) × ℝ => (p.1.2 / p.1.1) / (√p.2 * √(1 / p.1.1))) p} ⊆
          {x | ¬ 0 < A x} := by
        intro x hx hA0
        have hA0' : A x ≠ 0 := hA0.ne'
        refine hx ((continuousAt_fst.snd.div continuousAt_fst.fst hA0').div
          ((Real.continuous_sqrt.continuousAt.comp continuousAt_snd).mul
            (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_const.div continuousAt_fst.fst hA0'))) ?_)
        exact mul_ne_zero (Real.sqrt_pos.2 hσ).ne' (Real.sqrt_pos.2 (one_div_pos.2 hA0)).ne'
      exact measure_mono_null hsub hAnull
    · filter_upwards [eventually_ge_atTop 1] with T hT ω hne
      obtain ⟨h2, -, h4, -⟩ := hgood T hT ω hne
      have hT0 : (T : ℝ) ≠ 0 := by positivity
      have hr : adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1 = (Num T ω / Den T ω) / T := by
        rw [← h2]; field_simp
      have hsq : √(1 / ((T : ℝ) ^ 2 * Den T ω)) = √(1 / Den T ω) / T := by
        rw [show 1 / ((T : ℝ) ^ 2 * Den T ω) = (1 / Den T ω) / (T : ℝ) ^ 2 by
          field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg T)]
      simp only [adfTStat]
      rw [h4, hr, hsq, mul_div_assoc', div_div_div_cancel_right₀ hT0]
  have ht' : TendstoInDistribution (fun T ω => adfTStat (Z T ω) (L T ω) (Y T ω)) atTop
      (fun x => B x / (√σ2 * √(A x))) (fun _ => P) P' := by
    refine ht.congr (fun T => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [hA] with x hx
    have hs : 0 < √(A x) := Real.sqrt_pos.2 hx
    have hσs : 0 < √σ2 := Real.sqrt_pos.2 hσ
    have hAx : A x = √(A x) * √(A x) := (Real.mul_self_sqrt hx.le).symm
    rw [one_div, Real.sqrt_inv]
    calc B x / A x / (√σ2 * (√(A x))⁻¹) =
          B x / (√(A x) * √(A x)) / (√σ2 * (√(A x))⁻¹) := by rw [← hAx]
      _ = B x / (√σ2 * √(A x)) := by field_simp
  -- Step 9: the ADF `ρ` statistic
  have hadf : ∑ j, ζ j ≠ 1 → TendstoInDistribution
      (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) /
        (1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (Y T ω) j))
      atTop (fun x => B x / A x / (1 - ∑ j, ζ j)) (fun _ => P) P' := by
    intro hζ1
    have hc0 : 1 - ∑ j, ζ j ≠ 0 := sub_ne_zero.2 (Ne.symm hζ1)
    have hs := slutsky_isop_finset_sum (P := P) Finset.univ
      (u := fun j T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) fun j _ => hδ j
    have hden := theorem_6_6 hs (g := fun s : ℝ => 1 - ∑ j, ζ j - s)
      (continuous_const.sub continuous_id).continuousAt
    have hden' : TendstoInMeasure P (fun (T : ℕ) ω =>
        1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (Y T ω) j) atTop (fun _ => 1 - ∑ j, ζ j) := by
      refine (hden.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right
        (Eventually.of_forall fun _ => by change 1 - ∑ j, ζ j - 0 = 1 - ∑ j, ζ j; ring)
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      ring
    have hpair := hρ.prodMk_of_tendstoInMeasure_const _ _ _ hden'
      fun T => (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        hzetam T j)).aemeasurable
    have hD : P' ((fun x => (B x / A x, 1 - ∑ j, ζ j)) ⁻¹'
        {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) p}) = 0 := by
      have he : (fun x => (B x / A x, 1 - ∑ j, ζ j)) ⁻¹'
          {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) p} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact continuousAt_fst.div continuousAt_snd hc0
      rw [he, measure_empty]
    exact theorem_6_7 hpair (measurable_fst.div measurable_snd) hD
  exact ⟨hρ, hζ, hs2, ht', hadf⟩

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Tools for the augmented Dickey–Fuller asymptotics

Hayashi, *Econometrics*, §9.4, pp. 585–591: the probabilistic facts behind the elements of `A_T`
and `c_T` (9.4.13) for a driftless I(1) process whose first difference is a stationary AR(p)
(9.4.1), `Δy_t = ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t` with i.i.d. `ε`.

* `adfb_erg_lln`: the ergodic theorem for sample means of `φ(ε_s, ε_{s−1}, …)` over any window
  `s = c, …, c + T − 1` (Hansen's Theorem 14.5 and the ergodic theorem, F5), the source of the
  convergence of the stationary blocks of `A_T` and of `T⁻¹ Σ Δy_{t−j} ε_t`, `T⁻¹ Σ ε_t²`;
* `adfb_mean_zero`: `E[φ(ε_{−1}, ε_{−2}, …) ε_0] = 0`, i.e. a function of the past times the
  current innovation is a martingale difference with mean zero (Review Question 9.4.4);
* `adfb_isOpOne_fixed`, `adfb_div_sqrt_ident`: a fixed random variable is `O_p(1)`, and an
  identically distributed sequence divided by `√T` is `o_p(1)`;
* (9.4.2), (9.4.18): the MA(∞) coefficients `ψ` of `(1 − ζ_1L − ⋯ − ζ_pL^p)⁻¹`, given by
  `ψ_0 = 1`, `ψ_{k+1} = Σ_{j ≤ k} ζ_{j+1} ψ_{k−j}`, satisfy `ψ(1)(1 − ζ_1 − ⋯ − ζ_p) = 1`
  (`eq_9_4_18_general`), and the linear process `ψ(L)ε` solves the AR(p) equation almost surely
  (`adfb_ar_eq`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `(1/n) Σ_{k<n} v_k → L` then `(1/n) Σ_{k<n} v_{k+c} → L`. -/
theorem adfb_cesaro_shift {v : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v k) atTop (𝓝 L)) (c : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v (k + c)) atTop (𝓝 L) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    have := li1_cesaro_shift (v := fun k => v (k + c)) ih
    refine this.congr fun n => ?_
    rw [one_div]
    congr 1
    exact sum_congr rfl fun k _ => by rw [add_right_comm, add_assoc]

/-- **The ergodic theorem for functions of i.i.d. innovations** (Hansen, Theorems 14.5 and 14.9;
Hayashi, p. 102): for measurable `φ` with `E|φ(ε_0, ε_{−1}, …)| < ∞`,
`T⁻¹ Σ_{t<T} φ(ε_{t+c}, ε_{t+c−1}, …) →p E φ(ε_0, ε_{−1}, …)`. -/
theorem adfb_erg_lln [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) {φ : (ℕ → ℝ) → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun ω => φ (pastPath (procPath ε ω) 0)) P)
    (c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω =>
        (T : ℝ)⁻¹ * ∑ t ∈ range T, φ (pastPath (procPath ε ω) ((t + c : ℕ) : ℤ))) atTop
      (fun _ => ∫ ω, φ (pastPath (procPath ε ω) 0) ∂P) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  obtain ⟨hst', herg'⟩ := theorem_14_5 hε hst herg hφ
  have hpm : ∀ t : ℤ, Measurable fun ω => pastPath (procPath ε ω) t := fun t =>
    measurable_pi_iff.2 fun j => hε _
  have hWm : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath ε ω) t) := fun t =>
    hφ.comp (hpm t)
  have hae := ergthm_ae (X := fun (n : ℕ) ω => φ (pastPath (procPath ε ω) n))
    (fun n => hWm n) (stat_restrict hWm hst') (erg_restrict herg') (by simpa using hint)
  refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
    (Finset.measurable_sum _ fun t _ => hWm _)).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  have h := adfb_cesaro_shift (v := fun n : ℕ => φ (pastPath (procPath ε ω) n))
    (L := ∫ ω, φ (pastPath (procPath ε ω) 0) ∂P) (by simpa [sampleMean] using hω) c
  exact h

/-- Hayashi, **Review Question 9.4.4** (p. 600), the mean-zero part: for a square-integrable
function `φ(ε_{−1}, ε_{−2}, …)` of the past of i.i.d. white noise,
`E[φ(ε_{−1}, ε_{−2}, …) ε_0] = 0`. -/
theorem adfb_mean_zero [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hwn : IsWhiteNoise P ε) {φ : (ℕ → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (pastPath (procPath ε ω) (-1)) * ε 0 ω ∂P = 0 := by
  have hI := gar_indep_past hε hind (r := 0) (s := -1) (by norm_num)
  have hle : MeasurableSpace.comap (fun ω => φ (pastPath (procPath ε ω) (-1))) inferInstance ≤
      gordinInfo ε (-1) :=
    (hφ.comp (comap_measurable _)).comap_le
  have hind' : IndepFun (ε 0) (fun ω => φ (pastPath (procPath ε ω) (-1))) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hI hle)
  have hpm : Measurable fun ω => pastPath (procPath ε ω) (-1) :=
    measurable_pi_iff.2 fun j => hε _
  have h := hind'.symm.integral_mul_eq_mul_integral (hφ.comp hpm).aestronglyMeasurable
    (hε 0).aestronglyMeasurable
  rw [show (fun ω => φ (pastPath (procPath ε ω) (-1)) * ε 0 ω) =
    (fun ω => φ (pastPath (procPath ε ω) (-1))) * ε 0 from rfl, h, hwn.2.1 0, mul_zero]

/-- A fixed random variable is `O_p(1)`. -/
theorem adfb_isOpOne_fixed [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsOpOne P (fun (_ : ℕ) ω => X ω) :=
  stochorder_isOpOne_of_tendstoInDistribution
    (tendstoInDistribution_const (l := atTop) hX.aemeasurable)

/-- `1/√T → 0`. -/
theorem adfb_tendsto_inv_sqrt : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- An identically distributed sequence divided by `√T` converges to zero in probability. -/
theorem adfb_div_sqrt_ident [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * X T ω) atTop (fun _ => 0) := by
  have h0 : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * X 0 ω) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne (modes_tendstoInMeasure_of_tendsto_const adfb_tendsto_inv_sqrt)
      (adfb_isOpOne_fixed (hX 0))
  rw [tendstoInMeasure_iff_norm] at h0 ⊢
  intro δ hδ
  refine (h0 δ hδ).congr fun T => ?_
  have hs : MeasurableSet {x : ℝ | δ ≤ ‖(√(T : ℝ))⁻¹ * x - 0‖} :=
    measurableSet_le measurable_const (by fun_prop)
  exact ((hid T).measure_mem_eq hs).symm

/-- Shifting a sum whose first `j` terms vanish: `Σ_k [j ≤ k] f(k − j) = Σ_m f(m)`. -/
theorem adfb_tsum_shift {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) :
    ∑' k, (if j ≤ k then f (k - j) else 0) = ∑' m, f m := by
  set g : ℕ → ℝ := fun k => if j ≤ k then f (k - j) else 0 with hg
  have hgj : (fun m => g (m + j)) = f := by
    funext m; simp [hg]
  have hsg : Summable g := (summable_nat_add_iff j).1 (by rw [hgj]; exact hf)
  rw [← hsg.sum_add_tsum_nat_add j, hgj]
  have : ∑ i ∈ range j, g i = 0 := sum_eq_zero fun i hi => by
    simp [hg, not_le.2 (mem_range.1 hi)]
  rw [this, zero_add]

/-- Summability of the shifted sequence. -/
theorem adfb_summable_shift {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) :
    Summable fun k => if j ≤ k then f (k - j) else 0 := by
  have hgj : (fun m => (fun k => if j ≤ k then f (k - j) else 0) (m + j)) = f := by
    funext m; simp
  exact (summable_nat_add_iff j).1 (by rw [hgj]; exact hf)

/-- Hayashi, (9.4.2) and (9.4.18), p. 586 and p. 589, for general `p`: if `ψ_0 = 1` and
`ψ_{k+1} = Σ_{j ≤ k, j < p} ζ_{j+1} ψ_{k−j}` (the coefficients of
`(1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹`) are absolutely summable, then `ψ(1)(1 − ζ_1 − ⋯ − ζ_p) = 1`. -/
theorem eq_9_4_18_general {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|)
    (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0) :
    psiOne ψ * (1 - ∑ j, ζ j) = 1 := by
  have hs : Summable ψ := hψ.of_abs
  have hterm : ∀ j : Fin p, Summable fun k => if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0 :=
    fun j => by
      have := (adfb_summable_shift hs j).mul_left (ζ j)
      refine this.congr fun k => ?_
      split_ifs <;> simp
  have hA : psiOne ψ = 1 + ∑' k, ψ (k + 1) := by
    unfold psiOne
    rw [hs.tsum_eq_zero_add, h0]
  have hB : ∑' k, ψ (k + 1) = ∑ j, ζ j * psiOne ψ := by
    rw [tsum_congr hrec, Summable.tsum_finsetSum fun j _ => hterm j]
    refine sum_congr rfl fun j _ => ?_
    rw [psiOne, ← adfb_tsum_shift hs j, ← tsum_mul_left]
    exact tsum_congr fun k => by split_ifs <;> simp
  have h1 : psiOne ψ = 1 + ∑ j, ζ j * psiOne ψ := by rw [hB] at hA; exact hA
  rw [← sum_mul] at h1
  linear_combination h1

/-- (9.4.1)–(9.4.2): with the coefficients of `eq_9_4_18_general`, the linear process
`u_s = Σ_k ψ_k ε_{s−k}` satisfies `u_s = ζ_1 u_{s−1} + ⋯ + ζ_p u_{s−p} + ε_s` at every `ω`
where the series for `u_{s}` and `u_{s−1−j}` converge absolutely. -/
theorem adfb_ar_eq_of_summable {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    {x : ℕ → ℝ} (hx : Summable fun k => ψ k * x k)
    (hxj : ∀ j : ℕ, Summable fun k => ψ k * x (k + j + 1)) :
    ∑' k, ψ k * x k = ∑ j : Fin p, ζ j * ∑' k, ψ k * x (k + j + 1) + x 0 := by
  have hterm : ∀ j : Fin p, Summable fun k =>
      if (j : ℕ) ≤ k then ζ j * (ψ (k - j) * x (k - j + j + 1)) else 0 := fun j => by
    have := (adfb_summable_shift (hxj j) j).mul_left (ζ j)
    refine this.congr fun k => ?_
    split_ifs <;> simp
  rw [hx.tsum_eq_zero_add, h0, one_mul, add_comm]
  congr 1
  have e : ∀ k, ψ (k + 1) * x (k + 1) = ∑ j : Fin p,
      if (j : ℕ) ≤ k then ζ j * (ψ (k - j) * x (k - j + j + 1)) else 0 := fun k => by
    rw [hrec, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [Nat.sub_add_cancel hj]; ring
    · simp
  rw [tsum_congr e, Summable.tsum_finsetSum fun j _ => hterm j]
  refine sum_congr rfl fun j _ => ?_
  rw [← adfb_tsum_shift (hxj j) j, ← tsum_mul_left]
  exact tsum_congr fun k => by split_ifs <;> simp

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 9.6: the augmented Dickey–Fuller test without intercept

Hayashi, *Econometrics*, §9.4, pp. 585–591, and Analytical Exercise 4 (p. 609).

The data are a driftless I(1) process `y` whose first difference is the linear I(0) process
`Δy_t = u_t = ψ(L) ε_t` with i.i.d. white noise `ε` and one-summable `ψ` (Definition 9.2), where
`ψ = (1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹` is given by its recursion (`ψ_0 = 1`,
`ψ_{k+1} = Σ_{j ≤ k} ζ_{j+1} ψ_{k−j}`), so that `u` is the stationary AR(p) process (9.4.1),
`u_t = ζ_1 u_{t−1} + ⋯ + ζ_p u_{t−p} + ε_t` almost surely (`adfc_ar_ae`).

The sample is `y_0, …, y_{T+p}` (the book's `y_{−p}, …, y_T`, shifted by `p`); observation
`t = 0, …, T − 1` of the augmented autoregression (9.4.3) has regressand `y_{t+p+1}`
(`adfDep`), level regressor `y_{t+p}` (`adfLevel`) and lagged changes
`y_{t+p−j} − y_{t+p−j−1}`, `j = 0, …, p − 1` (`adfLags`).

* `adfc_reg_eq`: under the null the regression error is the innovation `ε_{t+p+1}`;
* `exercise_9_4`: Analytical Exercise 4, (9.4.16), jointly with Proposition 9.2(a):
  `(T⁻² Σ y_{t−1}², T⁻¹ Σ y_{t−1} ε_t) ⇒ (λ² ∫W², ½ σ² ψ(1) (W(1)² − 1))`, `λ = σψ(1)`, by the
  Beveridge–Nelson decomposition `y_t = ψ(1) w_t + η_t + (y_0 − η_0)` as in the hint;
* **Proposition 9.6** (`prop_9_6`): `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF_ρ` (9.4.25),
  `t ⇒ DF_t` (9.4.26), together with the consistency of `ζ̂` and of `s²`.

Departure: the nonsingularity of the autocovariance matrix `Γ = (γ_{|j−k|})` of
`(Δy_{t−1}, …, Δy_{t−p})`, which the book uses implicitly in (9.4.15) and (9.4.27), is a
hypothesis here for general `p` (it is proved for `p = 1` in the instance).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open scoped Matrix ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The design of the augmented autoregression -/

/-- The lag index `p − 1 − j` of the `j`-th lagged change (`j = 0, …, p − 1`). -/
def adfLag {p : ℕ} (j : Fin p) : ℕ := p - 1 - j

/-- `adfLag j + j + 1 = p`. -/
theorem adfLag_add {p : ℕ} (j : Fin p) : adfLag j + j + 1 = p := by
  unfold adfLag; omega

/-- Hayashi, (9.4.3), p. 586: the level regressor `y_{t−1}` (here `y_{t+p}`). -/
noncomputable def adfLevel (p T : ℕ) (y : ℕ → ℝ) : Fin T → ℝ := fun t => y (t + p)

/-- Hayashi, (9.4.3), p. 586: the lagged changes `Δy_{t−1−j}` (here
`y_{t+p−j} − y_{t+p−j−1}`). -/
noncomputable def adfLags (p T : ℕ) (y : ℕ → ℝ) : Matrix (Fin T) (Fin p) ℝ :=
  Matrix.of fun t j => y (t + adfLag j + 1) - y (t + adfLag j)

/-- Hayashi, (9.4.3), p. 586: the regressand `y_t` (here `y_{t+p+1}`). -/
noncomputable def adfDep (p T : ℕ) (y : ℕ → ℝ) : Fin T → ℝ := fun t => y (t + p + 1)

omit [MeasurableSpace Ω] in
/-- The linear process at `s − j` as a function of the innovations' past at `s`. -/
theorem adfc_asFilt_past (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (s : ℤ) (j : ℕ) (ω : Ω) :
    asFilt a ε (s - j) ω = ∑' i, a i * pastPath (procPath ε ω) s (i + j) := by
  unfold asFilt
  refine tsum_congr fun i => ?_
  simp only [pastPath, procPath_apply]
  congr 2
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- The shifted coefficient map `z ↦ Σ_i a_i z_{i+j}` is measurable. -/
theorem adfc_measurable_coeffShift (a : ℕ → ℝ) (j : ℕ) :
    Measurable fun z : ℕ → ℝ => ∑' i, a i * z (i + j) :=
  (as_measurable_coeff a).comp (measurable_pi_iff.2 fun i => measurable_pi_apply (i + j))

/-- Hayashi, (9.4.1), p. 585: the linear process `u = ψ(L)ε` with the coefficients of
`(1 − ζ_1 L − ⋯ − ζ_p L^p)⁻¹` satisfies the AR(p) equation almost surely. -/
theorem adfc_ar_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0) :
    ∀ᵐ ω ∂P, ∀ s : ℤ, asFilt ψ ε s ω = ∑ j, ζ j * asFilt ψ ε (s - 1 - j) ω + ε s ω := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  have hsum := (theorem_14_6 hε hst herg hint hψ).1
  filter_upwards [ae_all_iff.2 hsum] with ω hω s
  have hx : Summable fun k => ψ k * ε (s - k) ω := (hω s).of_abs
  have hxj : ∀ j : ℕ, Summable fun k => ψ k * ε (s - ((k + j + 1 : ℕ) : ℤ)) ω := fun j => by
    refine ((hω (s - j - 1)).of_abs).congr fun k => ?_
    congr 2
    push_cast
    ring
  have h := adfb_ar_eq_of_summable ζ h0 hrec (x := fun k => ε (s - k) ω) hx hxj
  unfold asFilt
  rw [h]
  simp only [Nat.cast_zero, sub_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine tsum_congr fun k => ?_
  congr 2
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- Under the null, the augmented autoregression holds with error `ε_{t+p+1}`:
`y_{t+p+1} = y_{t+p} + Σ_j ζ_j (y_{t+p−j} − y_{t+p−j−1}) + ε_{t+p+1}`. -/
theorem adfc_reg_eq {p : ℕ} (ζ : Fin p → ℝ) {ψ : ℕ → ℝ} {ε : ℤ → Ω → ℝ} {y : ℕ → Ω → ℝ}
    (ω : Ω) (hy : ∀ t, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω)
    (hAR : ∀ s : ℤ, asFilt ψ ε s ω = ∑ j, ζ j * asFilt ψ ε (s - 1 - j) ω + ε s ω) (T : ℕ) :
    adfDep p T (fun k => y k ω) = adfLevel p T (fun k => y k ω) +
      adfLags p T (fun k => y k ω) *ᵥ ζ + fun t : Fin T => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω := by
  have hd : ∀ k, y (k + 1) ω - y k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k => by
    rw [hy (k + 1), hy k, sum_range_succ]; ring
  funext t
  simp only [adfDep, adfLevel, adfLags, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  have h1 := hd (t + p)
  have h2 := hAR (((t + p : ℕ) : ℤ) + 1)
  have h3 : ∀ j : Fin p, (y (t + adfLag j + 1) ω - y (t + adfLag j) ω) =
      asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω := fun j => by
    rw [hd]
    congr 1
    have := adfLag_add j
    push_cast
    omega
  simp only [h3]
  have e4 : ((t + p + 1 : ℕ) : ℤ) = ((t + p : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e4]
  have e5 : y (t + p + 1) ω = y (t + p) ω + asFilt ψ ε (((t + p : ℕ) : ℤ) + 1) ω := by
    rw [← h1]; ring
  rw [e5, h2]
  have : ∑ j : Fin p, asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω * ζ j =
      ∑ j : Fin p, ζ j * asFilt ψ ε (((t + p : ℕ) : ℤ) + 1 - 1 - j) ω :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  ring

/-! ### Stochastic-order helpers -/

/-- Domination: `|X_T| ≤ V_T` and `V_T →p 0` give `X_T →p 0`. -/
theorem adfc_plim_zero_of_abs_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, |X n ω| ≤ V n ω)
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hV ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV δ hδ)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((h n ω).trans (le_abs_self _))

/-- Domination for `O_p(1)`: `|X_T| ≤ V_T` and `V_T = O_p(1)` give `X_T = O_p(1)`. -/
theorem adfc_isOpOne_of_abs_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, |X n ω| ≤ V n ω)
    (hV : IsOpOne P V) : IsOpOne P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hV ε hε
  refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  exact hω.trans_le ((h n ω).trans (le_abs_self _))

/-- `X_T² ≤ V_T` and `V_T →p 0` give `X_T →p 0`. -/
theorem adfc_plim_zero_of_sq_le {X V : ℕ → Ω → ℝ} (h : ∀ n ω, X n ω ^ 2 ≤ V n ω)
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P X atTop (fun _ => 0) := by
  have hs := theorem_6_6 hV (g := Real.sqrt) Real.continuous_sqrt.continuousAt
  rw [Real.sqrt_zero] at hs
  refine adfc_plim_zero_of_abs_le (fun n ω => ?_) hs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h n ω)

/-- `O_p(1)` is preserved by pointwise equality. -/
theorem adfc_isOpOne_congr {X Y : ℕ → Ω → ℝ} (h : ∀ n ω, X n ω = Y n ω) (hY : IsOpOne P Y) :
    IsOpOne P X := by
  have e : X = Y := funext fun n => funext fun ω => h n ω
  rw [e]
  exact hY

/-- A constant multiple of an `O_p(1)` sequence is `O_p(1)`. -/
theorem adfc_isOpOne_const_mul (c : ℝ) {X : ℕ → Ω → ℝ} (hX : IsOpOne P X) :
    IsOpOne P (fun n ω => c * X n ω) :=
  stochorder_isOpOne_mul (adfl_isOpOne_of_plim (c := c)
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)) hX

/-- The difference of two `O_p(1)` sequences is `O_p(1)`. -/
theorem adfc_isOpOne_sub {X Y : ℕ → Ω → ℝ} (hX : IsOpOne P X) (hY : IsOpOne P Y) :
    IsOpOne P (fun n ω => X n ω - Y n ω) :=
  adfc_isOpOne_congr (fun n ω => by ring)
    (stochorder_isOpOne_add hX (adfc_isOpOne_const_mul (-1) hY))

/-! ### The Beveridge–Nelson reduction -/

/-- The Beveridge–Nelson reduction behind (9.4.16) (Hayashi, Analytical Exercise 4, p. 609): for
a driftless I(1) process with linear I(0) increments and any shift `c`, there are a random walk
`ς_k = ε_{c+1} + ⋯ + ε_{c+k}` and a remainder `R` with `y_{k+c} = ψ(1) ς_k + R_k` almost surely,
`T⁻¹ Σ R_k² = O_p(1)`, `T⁻¹ Σ R_k ε_{k+c+1} →p 0`, `T⁻¹ Σ ε_{k+c+1} →p 0`, and the statistics
of Proposition 9.2 for `ς` converge (with `λ = σ`, `γ₀ = σ²`). -/
theorem adfc_bn [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    ∃ ς R : ℕ → Ω → ℝ, (∀ k, Measurable (ς k)) ∧ (∀ k, Measurable (R k)) ∧
      (∀ k ω, ς (k + 1) ω - ς k ω = ε ((k + c + 1 : ℕ) : ℤ) ω) ∧
      (∀ᵐ ω ∂P, ∀ k, y (k + c) ω = psiOne ψ * ς k ω + R k ω) ∧
      IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
        ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
        ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) ∧
      TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ς k ω)) atTop
        (prop92Limit (√(∫ ω, ε 0 ω ^ 2 ∂P)) (∫ ω, ε 0 ω ^ 2 ∂P)) (fun _ => P)
        wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  -- the random walk `ς_k = ε_{c+1} + ⋯ + ε_{c+k}`
  set e : ℕ → Ω → ℝ := fun i => ε ((i + c + 1 : ℕ) : ℤ) with he_def
  have he : RandomSample P e := ⟨fun i => hε _,
    hind.precomp (g := fun i : ℕ => ((i + c + 1 : ℕ) : ℤ)) fun a b h => by
      have h' : ((a + c + 1 : ℕ) : ℤ) = ((b + c + 1 : ℕ) : ℤ) := h
      have : (a + c + 1 : ℕ) = b + c + 1 := by exact_mod_cast h'
      omega,
    fun i => (hid _).trans (hid _).symm⟩
  have hL : MemLp (e 0) 2 P := hwn.1.1 _
  have h0 : ∫ ω, e 0 ω ∂P = 0 := hwn.2.1 _
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = σ2 :=
    ((hid _).comp (measurable_id.pow_const 2)).integral_eq
  set ς : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ range k, e i ω with hς
  have hRW := prop_9_2_randomWalk he hL h0 (by rw [hσe]; exact hσ) (Y := fun _ => 0)
    measurable_const (ξ := ς) (fun k ω => by simp [hς])
  rw [hσe] at hRW
  -- the Beveridge–Nelson decomposition
  set α := bnAlpha ψ with hα
  have hαs : Summable fun j => |α j| := (exercise_9_7 hψ).1
  set η : ℤ → Ω → ℝ := asFilt α ε with hη
  have hηm : ∀ t, Measurable (η t) := li1_measurable_asFilt hε α
  set c0 : Ω → ℝ := fun ω => y 0 ω + ψ1 * ∑ s ∈ range c, ε ((s : ℤ) + 1) ω - η 0 ω with hc0
  have hc0m : Measurable c0 := (hy0.add (measurable_const.mul
    (Finset.measurable_sum _ fun s _ => hε _))).sub (hηm 0)
  set R : ℕ → Ω → ℝ := fun k ω => c0 ω + η ((k + c : ℕ) : ℤ) ω with hR
  have hBN : ∀ᵐ ω ∂P, ∀ k, y (k + c) ω = ψ1 * ς k ω + R k ω := by
    filter_upwards [prop_9_1 hε hst hint hψ] with ω hω k
    rw [hy, hω (k + c), add_comm k c, sum_range_add]
    simp only [hR, hc0, hς, he_def]
    have : ∑ x ∈ range k, ε (((c + x : ℕ) : ℤ) + 1) ω = ∑ i ∈ range k, ε ((i + c + 1 : ℕ) : ℤ) ω :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [this, add_comm c k]
    ring
  -- the LLN pieces
  have hηL : ∀ t, MemLp (η t) 2 P := li1_memLp_asFilt hε hind hid hwn hαs
  have hQ : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T,
      η ((k + c : ℕ) : ℤ) ω ^ 2) atTop (fun _ => ∫ ω, η 0 ω ^ 2 ∂P) := by
    have h := adfb_erg_lln hε hind hid (φ := fun z => (∑' i, α i * z (i + 0)) ^ 2)
      ((adfc_measurable_coeffShift α 0).pow_const 2) ?_ c
    · refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
        (ae_of_all _ fun _ => ?_)
      · congr 1
      · congr 1
    · refine ((hηL 0).integrable_sq).congr (ae_of_all _ fun ω => ?_)
      simp only
      rw [← adfc_asFilt_past, Nat.cast_zero, sub_zero]
  have hRsqO : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) := by
    refine adfc_isOpOne_of_abs_le (V := fun T ω => 2 * c0 ω ^ 2 +
      2 * ((T : ℝ)⁻¹ * ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω ^ 2)) (fun T ω => ?_) ?_
    · have hnn : 0 ≤ (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2 :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)) (sum_nonneg fun k _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        simp only [Nat.cast_zero, inv_zero, zero_mul, mul_zero, add_zero]
        positivity
      have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
      have hle : ∑ k ∈ range T, R k ω ^ 2 ≤ ∑ k ∈ range T,
          (2 * c0 ω ^ 2 + 2 * η ((k + c : ℕ) : ℤ) ω ^ 2) :=
        sum_le_sum fun k _ => by
          simp only [hR]; nlinarith [sq_nonneg (c0 ω - η ((k + c : ℕ) : ℤ) ω)]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hTpos.le)
      calc (T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2
          ≤ (T : ℝ)⁻¹ * (T * (2 * c0 ω ^ 2) + 2 * ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω ^ 2) :=
            this
        _ = _ := by field_simp
    · exact stochorder_isOpOne_add (stochorder_isOpOne_mul
        (adfl_isOpOne_of_plim (modes_tendstoInMeasure_of_tendsto_const (P := P)
          (tendsto_const_nhds (x := (2 : ℝ)))))
        (stochorder_isOpOne_mul (adfb_isOpOne_fixed hc0m) (adfb_isOpOne_fixed hc0m)) |>
          fun h => by simpa [sq, mul_assoc] using h)
        (stochorder_isOpOne_mul (adfl_isOpOne_of_plim (modes_tendstoInMeasure_of_tendsto_const
          (P := P) (tendsto_const_nhds (x := (2 : ℝ))))) (adfl_isOpOne_of_plim hQ))
  have heLLN : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ k ∈ range T, e k ω) atTop
      (fun _ => 0) := by
    have h := adfb_erg_lln hε hind hid (φ := fun z => z 0) (measurable_pi_apply 0)
      (by simpa [pastPath] using hint) (c + 1)
    refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
      (ae_of_all _ fun _ => ?_)
    · simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero, he_def]
      congr 1
    · simp [pastPath, hwn.2.1 0]
  have hηe : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ k ∈ range T, η ((k + c : ℕ) : ℤ) ω * e k ω) atTop (fun _ => 0) := by
    have hint2 : Integrable (fun ω => η (-1) ω * ε 0 ω) P :=
      (hηL (-1)).integrable_mul (hwn.1.1 0)
    have h := adfb_erg_lln hε hind hid (φ := fun z => (∑' i, α i * z (i + 1)) * z 0)
      ((adfc_measurable_coeffShift α 1).mul (measurable_pi_apply 0)) ?_ (c + 1)
    · refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
        (ae_of_all _ fun _ => ?_)
      · congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [← adfc_asFilt_past]
        simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero, he_def, hη]
        congr 2
        push_cast
        ring
      · have hm0 := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift α 0)
        rw [← hm0]
        congr 1
        funext ω
        simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
        congr 1
        refine tsum_congr fun i => ?_
        congr 2
        push_cast
        ring
    · refine hint2.congr (ae_of_all _ fun ω => ?_)
      change asFilt α ε (-1) ω * ε 0 ω = _
      rw [show (-1 : ℤ) = 0 - ((1 : ℕ) : ℤ) by norm_num, adfc_asFilt_past]
      simp [pastPath]
  have hRe : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω) atTop (fun _ => 0) := by
    have h1 := stochorder_isop_mul_isOpOne heLLN (adfb_isOpOne_fixed hc0m)
    have h := theorem_6_6_pair h1 hηe (g := fun q : ℝ × ℝ => q.1 + q.2) (by fun_prop)
    simp only [add_zero] at h
    refine h.congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hR, he_def, add_mul, sum_add_distrib, mul_add, ← mul_sum]
    ring
  have hςm : ∀ k, Measurable (ς k) := fun k =>
    Finset.measurable_sum _ fun i _ => hε _
  have hRm : ∀ k, Measurable (R k) := fun k => hc0m.add (hηm _)
  refine ⟨ς, R, hςm, hRm, fun k ω => ?_, hBN, hRsqO, hRe, heLLN, hRW⟩
  simp only [hς, sum_range_succ, add_sub_cancel_left, he_def]

/-! ### Analytical Exercise 4 -/

/-- Hayashi, **Analytical Exercise 4** (p. 609), the proof of (9.4.16), jointly with
Proposition 9.2(a): for a driftless I(1) process `y` with linear I(0) increments `u = ψ(L)ε`
(one-summable `ψ`, i.i.d. white noise `ε`, `σ² = E ε² > 0`, any initial value) and any shift
`c` of the sample,
`(T⁻² Σ_{k<T} y_{k+c}², T⁻¹ Σ_{k<T} y_{k+c} ε_{k+c+1}) ⇒ (ψ(1)² σ² ∫W², ψ(1)(σ²/2)(W(1)² − 1))`.
The proof is the hint's: by the Beveridge–Nelson decomposition `y_t = ψ(1) w_t + η_t + (y_0 − η_0)`,
`w_t = ε_1 + ⋯ + ε_t` (`adfc_bn`); the random-walk terms converge by Proposition 9.2, and
`T⁻¹ Σ η_{t−1} ε_t → E(η_{t−1} ε_t) = 0` (ergodic theorem), `T⁻¹ Σ ε_t →p 0`. -/
theorem exercise_9_4 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (urSq T (fun k => y (k + c) ω),
        (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω)) atTop
      (fun f => (psiOne ψ ^ 2 * ((∫ ω, ε 0 ω ^ 2 ∂P) * wSqInt f),
        psiOne ψ * ((∫ ω, ε 0 ω ^ 2 ∂P) / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨ς, R, -, -, hςd, hBN, hRsqO, hRe, -, hRW⟩ := adfc_bn hε hind hid hwn hσ hψ hy0 hy c
  rw [← hσ2] at hRW
  have hsq : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  have hRW2 : TendstoInDistribution (fun (T : ℕ) ω =>
      (ψ1 ^ 2 * urSq T (fun k => ς k ω), ψ1 * urCross T (fun k => ς k ω) (fun k => ς k ω)))
      atTop (fun f => (ψ1 ^ 2 * (σ2 * wSqInt f), ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    have h := hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (ψ1 ^ 2 * v.1, ψ1 * v.2.1)) (by fun_prop)
    refine h.congr (fun T => ae_of_all _ fun ω => rfl) (ae_of_all _ fun f => ?_)
    simp only [Function.comp_apply, prop92Limit, hsq]
    congr 2
    ring
  have hurSqO : IsOpOne P (fun (T : ℕ) ω => urSq T (fun k => ς k ω)) :=
    stochorder_isOpOne_of_tendstoInDistribution (hRW.continuous_comp continuous_fst)
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  -- the `y`-terms differ from the random-walk terms by `o_p(1)`
  have hRsq0 : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2)) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hRsqO
  have hcross : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, ς k ω * R k ω) atTop (fun _ => 0) := by
    refine adfc_plim_zero_of_sq_le (V := fun T ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2) * urSq T (fun k => ς k ω)) (fun T ω => ?_)
      (stochorder_isop_mul_isOpOne hRsq0 hurSqO)
    have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun k => ς k ω) (fun k => R k ω)
    simp only [urSq]
    rw [mul_pow]
    calc (1 / (T : ℝ) ^ 2) ^ 2 * (∑ k ∈ range T, ς k ω * R k ω) ^ 2
        ≤ (1 / (T : ℝ) ^ 2) ^ 2 * ((∑ k ∈ range T, ς k ω ^ 2) * ∑ k ∈ range T, R k ω ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp
  have hD1 : TendstoInMeasure P (fun (T : ℕ) ω => urSq T (fun k => y (k + c) ω) -
      ψ1 ^ 2 * urSq T (fun k => ς k ω)) atTop (fun _ => 0) := by
    have h := theorem_6_6_pair hcross hRsq0 (g := fun q : ℝ × ℝ => 2 * ψ1 * q.1 + q.2)
      (by fun_prop)
    simp only [mul_zero, add_zero] at h
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    simp only [urSq, hω]
    have hexp : ∑ k ∈ range T, (ψ1 * ς k ω + R k ω) ^ 2 = ψ1 ^ 2 * ∑ k ∈ range T, ς k ω ^ 2 +
        2 * ψ1 * ∑ k ∈ range T, ς k ω * R k ω + ∑ k ∈ range T, R k ω ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp
    · have : (T : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  have hD2 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) *
      ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω -
        ψ1 * urCross T (fun k => ς k ω) (fun k => ς k ω)) atTop (fun _ => 0) := by
    refine hRe.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    simp only [urCross, hω, hςd, one_div, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hYm : ∀ T : ℕ, AEMeasurable (fun ω => (urSq T (fun k => y (k + c) ω),
      (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + c) ω * ε ((k + c + 1 : ℕ) : ℤ) ω)) P := fun T =>
    ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hym _).pow_const 2)).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (hym _).mul (hε _)))).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hRW2 ?_ hYm
  exact cmt_plim_prod hD1 hD2

/-! ### The stationary blocks -/

/-- Sample cross moments of the linear process `u = ψ(L)ε` converge:
`T⁻¹ Σ_{t<T} u_{t+c−i} u_{t+c−j} →p E(u_{−i} u_{−j})` (the lower-right block of `A_T`,
(9.4.13), by ergodic stationarity). -/
theorem adfc_lln_uu [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (i j c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        asFilt ψ ε (((t + c : ℕ) : ℤ) - i) ω * asFilt ψ ε (((t + c : ℕ) : ℤ) - j) ω) atTop
      (fun _ => ∫ ω, asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω ∂P) := by
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have hint : Integrable (fun ω => asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω) P :=
    (hL _).integrable_mul (hL _)
  have hφ := (adfc_measurable_coeffShift ψ i).mul (adfc_measurable_coeffShift ψ j)
  have e0 : ∀ ω, asFilt ψ ε (-(i : ℤ)) ω * asFilt ψ ε (-(j : ℤ)) ω =
      (∑' k, ψ k * pastPath (procPath ε ω) 0 (k + i)) *
        ∑' k, ψ k * pastPath (procPath ε ω) 0 (k + j) := fun ω => by
    rw [← adfc_asFilt_past, ← adfc_asFilt_past, zero_sub, zero_sub]
  have h := adfb_erg_lln hε hind hid hφ (hint.congr (ae_of_all _ e0)) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp only [Pi.mul_apply]
    congr 1
    exact sum_congr rfl fun t _ => by rw [adfc_asFilt_past, adfc_asFilt_past]
  · simp only [Pi.mul_apply]
    congr 1
    funext ω
    exact (e0 ω).symm

/-- `T⁻¹ Σ_{t<T} u_{t+c−j−1} ε_{t+c} →p 0` (the second block of `c_T` divided by `√T`;
`E(Δy_{t−1−j} ε_t) = 0`). -/
theorem adfc_lln_ue [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        asFilt ψ ε (((t + c : ℕ) : ℤ) - (j + 1 : ℕ)) ω * ε ((t + c : ℕ) : ℤ) ω) atTop
      (fun _ => 0) := by
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have e0 : ∀ ω, asFilt ψ ε (0 - ((j + 1 : ℕ) : ℤ)) ω * ε 0 ω =
      (∑' k, ψ k * pastPath (procPath ε ω) 0 (k + (j + 1))) *
        pastPath (procPath ε ω) 0 0 := fun ω => by
    rw [← adfc_asFilt_past]; simp [pastPath]
  have hint : Integrable (fun ω => asFilt ψ ε (0 - ((j + 1 : ℕ) : ℤ)) ω * ε 0 ω) P :=
    (hL _).integrable_mul (hwn.1.1 0)
  have hφ := (adfc_measurable_coeffShift ψ (j + 1)).mul (measurable_pi_apply 0)
  have h := adfb_erg_lln hε hind hid hφ (hint.congr (ae_of_all _ e0)) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp only [Pi.mul_apply]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [adfc_asFilt_past]
    simp [pastPath]
  · have hm0 := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift ψ j)
    simp only [Pi.mul_apply]
    rw [← hm0]
    congr 1
    funext ω
    simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
    congr 1
    refine tsum_congr fun k => ?_
    congr 2
    push_cast
    ring

/-- `T⁻¹ Σ_{t<T} ε_{t+c}² →p σ²`. -/
theorem adfc_lln_ee [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (c : ℕ) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ε ((t + c : ℕ) : ℤ) ω ^ 2) atTop (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
  have h := adfb_erg_lln hε hind hid (φ := fun z => z 0 ^ 2) ((measurable_pi_apply 0).pow_const 2)
    (by simpa [pastPath] using (hwn.1.1 0).integrable_sq) c
  refine (h.congr_left fun T => ae_of_all _ fun ω => ?_).congr_right
    (ae_of_all _ fun _ => ?_)
  · simp [pastPath]
  · simp [pastPath]

/-- The scaled end point of the sample is tight: `y_{T+a}/√T = O_p(1)` (the FCLT for `y` and
`Δy_{T+i}/√T →p 0`). -/
theorem adfc_endpoint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (a : ℕ) :
    IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y (T + a) ω) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hψa := bn_abs_summable hψ
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst herg hint hψa).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set w : ℕ → Ω → ℝ := fun k ω => y (k + 1) ω - y k ω with hw_def
  have hw : ∀ k ω, w k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    simp only [hw_def]; rw [hy (k + 1), hy k, sum_range_succ]; ring
  -- the pieces
  have hFCLT := fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy
  have hpolyC := stochorder_isOpOne_of_tendstoInDistribution hFCLT
  have hpoly : IsOpOne P (fun (T : ℕ) ω => ‖polygonal T (fun k => y k ω / √(T : ℝ))‖) :=
    fun δ hδ => (hpolyC δ hδ).imp fun M hM => by simpa using hM
  have hwid : ∀ i : ℕ, TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * w (T + i) ω) atTop
      (fun _ => 0) := by
    intro i
    have hX : ∀ n : ℕ, (fun ω => w (n + i) ω) = asFilt ψ ε (((n + i : ℕ) : ℤ) + 1) :=
      fun n => funext fun ω => hw _ ω
    refine adfb_div_sqrt_ident (X := fun n ω => w (n + i) ω) (fun n => by rw [hX n]; exact hum _)
      fun n => ?_
    rw [hX n, hX 0]
    exact (stat_identDistrib hum hust _).trans (stat_identDistrib hum hust _).symm
  have hY : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y (T + a) ω) := by
    have htel : ∀ (T : ℕ) ω, y (T + a) ω = y T ω + ∑ i ∈ range a, w (T + i) ω := by
      intro T ω
      have := sum_range_sub (fun i => y (T + i) ω) a
      simp only [add_zero] at this
      have e : ∑ i ∈ range a, w (T + i) ω = ∑ i ∈ range a, (y (T + (i + 1)) ω - y (T + i) ω) :=
        sum_congr rfl fun i _ => rfl
      rw [e, this]
      ring
    have h1 : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * y T ω) :=
      adfc_isOpOne_of_abs_le (fun T ω => by
        have := psum_abs_le_norm (le_refl T) (fun k => y k ω / √(T : ℝ))
        rwa [div_eq_inv_mul] at this) hpoly
    have h2 := adfl_sum_isOpOne (P := P) (range a)
      (u := fun i (T : ℕ) ω => (√(T : ℝ))⁻¹ * w (T + i) ω)
      fun i _ => stochorder_isOpOne_of_isop (hwid i)
    refine adfc_isOpOne_congr (fun T ω => ?_) (stochorder_isOpOne_add h1 h2)
    rw [htel, mul_add, mul_sum]
  exact hY

/-- The scaled sample mean of the level is tight: `T^{−3/2} Σ_{t<T} y_{t+c} = O_p(1)` (bounded by
the sup norm of the partial-sum process at `T + c`, which converges by the FCLT). -/
theorem adfc_level_mean [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * ((T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω)) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hpolyC := stochorder_isOpOne_of_tendstoInDistribution
    (fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy)
  have hpoly : IsOpOne P (fun (T : ℕ) ω => ‖polygonal T (fun k => y k ω / √(T : ℝ))‖) :=
    fun δ hδ => (hpolyC δ hδ).imp fun M hM => by simpa using hM
  have hN : IsOpOne P (fun (T : ℕ) ω =>
      ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖) := fun δ hδ =>
    (hpoly δ hδ).imp fun M hM => (tendsto_add_atTop_nat c).eventually hM
  refine adfc_isOpOne_of_abs_le (V := fun (T : ℕ) ω => √(1 + c) *
    ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖) (fun T ω => ?_)
    (adfc_isOpOne_const_mul _ hN)
  set N := ‖polygonal (T + c) (fun k => y k ω / √((T + c : ℕ) : ℝ))‖ with hN_def
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul, abs_zero]; positivity
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsT : 0 < √((T + c : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hbd : ∀ t ∈ range T, |y (t + c) ω| ≤ √((T + c : ℕ) : ℝ) * N := fun t ht => by
    have h := psum_abs_le_norm (show t + c ≤ T + c by have := mem_range.1 ht; omega)
      (fun k => y k ω / √((T + c : ℕ) : ℝ))
    rw [abs_div, abs_of_pos hsT, div_le_iff₀ hsT] at h
    linarith
  have hsum : |(T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω| ≤ √((T + c : ℕ) : ℝ) * N := by
    rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith)), inv_mul_le_iff₀ (by linarith)]
    calc |∑ t ∈ range T, y (t + c) ω| ≤ ∑ t ∈ range T, |y (t + c) ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ range T, √((T + c : ℕ) : ℝ) * N := sum_le_sum hbd
      _ = T * (√((T + c : ℕ) : ℝ) * N) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hN0 : 0 ≤ N := norm_nonneg _
  have hratio : (√(T : ℝ))⁻¹ * √((T + c : ℕ) : ℝ) ≤ √(1 + c) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by linarith))]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_mul_le_iff₀ (by linarith)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  rw [abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith)))]
  calc (√(T : ℝ))⁻¹ * |(T : ℝ)⁻¹ * ∑ t ∈ range T, y (t + c) ω|
      ≤ (√(T : ℝ))⁻¹ * (√((T + c : ℕ) : ℝ) * N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((√(T : ℝ))⁻¹ * √((T + c : ℕ) : ℝ)) * N := by ring
    _ ≤ √(1 + c) * N := mul_le_mul_of_nonneg_right hratio hN0

/-- Hayashi, (9.4.14), p. 588: `T⁻¹ Σ Δy_{t−1−j} y_{t−1} = O_p(1)` for each lagged change, so the
off-diagonal blocks of `A_T` (`T^{−1/2}` times it) vanish. The proof is Review Question 9.4.3's:
`Δy_s y_s = ½(y_{s+1}² − y_s² − (Δy_{s+1})²)` turns the sum into `(y_{T+a}² − y_a²)/(2T)`
(tight by the FCLT) plus sample autocovariances (convergent by the ergodic theorem). -/
theorem adfc_m_isOpOne [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) {p : ℕ}
    (j : Fin p) :
    IsOpOne P (fun T ω =>
      adfM (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω)) j) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hψa := bn_abs_summable hψ
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst herg hint hψa).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set a := adfLag j with ha
  have hpa : a + j + 1 = p := adfLag_add j
  set w : ℕ → Ω → ℝ := fun k ω => y (k + 1) ω - y k ω with hw_def
  have hw : ∀ k ω, w k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    simp only [hw_def]; rw [hy (k + 1), hy k, sum_range_succ]; ring
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  -- the algebraic identity
  have hsplit : ∀ (T : ℕ) ω, adfM (adfLags p T (fun k => y k ω))
      (adfLevel p T (fun k => y k ω)) j =
      (1 / 2) * ((T : ℝ)⁻¹ * y (T + a) ω ^ 2) - (1 / 2) * ((T : ℝ)⁻¹ * y a ω ^ 2) -
        (1 / 2) * ((T : ℝ)⁻¹ * ∑ t ∈ range T, w (t + a + 0) ω * w (t + a) ω) +
        ∑ i ∈ range (j + 1), (T : ℝ)⁻¹ * ∑ t ∈ range T, w (t + a + i) ω * w (t + a) ω := by
    intro T ω
    have hlev : ∀ t, y (t + p) ω = y (t + a) ω + ∑ i ∈ range (j + 1), w (t + a + i) ω := by
      intro t
      rw [show t + p = t + a + (j + 1) by omega]
      have := sum_range_sub (fun i => y (t + a + i) ω) (j + 1)
      simp only [add_zero] at this
      have e : ∑ i ∈ range (j + 1), w (t + a + i) ω =
          ∑ i ∈ range (j + 1), (y (t + a + (i + 1)) ω - y (t + a + i) ω) :=
        sum_congr rfl fun i _ => rfl
      rw [e, this]
      ring
    have htel : ∑ t ∈ range T, (y (t + a + 1) ω ^ 2 - y (t + a) ω ^ 2) =
        y (T + a) ω ^ 2 - y a ω ^ 2 := by
      have := sum_range_sub (fun t => y (t + a) ω ^ 2) T
      simp only [zero_add] at this
      rw [← this]
      exact sum_congr rfl fun t _ => by rw [add_right_comm]
    simp only [adfM, adfLags, adfLevel, Fintype.card_fin, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t => (y (t + adfLag j + 1) ω - y (t + adfLag j) ω) *
      y (t + p) ω) T]
    simp only [← ha, hlev, add_zero]
    have hterm : ∀ t, (y (t + a + 1) ω - y (t + a) ω) *
        (y (t + a) ω + ∑ i ∈ range (j + 1), w (t + a + i) ω) =
        (1 / 2) * (y (t + a + 1) ω ^ 2 - y (t + a) ω ^ 2) - (1 / 2) * (w (t + a) ω * w (t + a) ω) +
          ∑ i ∈ range (j + 1), w (t + a + i) ω * w (t + a) ω := fun t => by
      rw [mul_add, mul_sum]
      simp only [hw_def]
      ring_nf
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, htel]
    rw [sum_comm]
    ring
  have hY := adfc_endpoint hε hind hid hwn hσ hψ hy0 hy a
  have hA1 : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * y (T + a) ω ^ 2) := by
    refine adfc_isOpOne_congr (fun T ω => ?_) (stochorder_isOpOne_mul hY hY)
    rw [show (T : ℝ)⁻¹ = (√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]]
    ring
  have hA2 : IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * y a ω ^ 2) :=
    stochorder_isOpOne_of_isop (stochorder_isop_mul_isOpOne adfl_inv_nat
      (adfb_isOpOne_fixed ((hym a).pow_const 2)))
  have hA4 : ∀ i : ℕ, IsOpOne P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ∑ t ∈ range T, w (t + a + i) ω * w (t + a) ω) := by
    intro i
    refine adfc_isOpOne_congr (fun T ω => ?_)
      (adfl_isOpOne_of_plim (adfc_lln_uu hε hind hid hwn hψa 0 i (a + i + 1)))
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hw, hw]
    congr 2 <;> (push_cast; ring)
  have hR := stochorder_isOpOne_add (adfc_isOpOne_sub (adfc_isOpOne_sub
    (adfc_isOpOne_const_mul (1 / 2) hA1) (adfc_isOpOne_const_mul (1 / 2) hA2))
    (adfc_isOpOne_const_mul (1 / 2) (hA4 0)))
    (adfl_sum_isOpOne (P := P) (range (j + 1)) fun i _ => hA4 i)
  exact adfc_isOpOne_congr hsplit hR

/-! ### Proposition 9.6 -/

/-- **Proposition 9.6** (Augmented Dickey–Fuller test of a unit root without intercept;
Hayashi, p. 591). Let `{y_t}` be ARIMA(p, 1, 0): `Δy_t = ψ(L)ε_t` with `ψ = (1 − ζ_1L − ⋯ −
ζ_pL^p)⁻¹` one-summable (given by its recursion), `ζ_1 + ⋯ + ζ_p < 1` (implied by the
stationarity condition), i.i.d. white noise `ε` with `σ² > 0`, any initial value, and the
autocovariance matrix `Γ` of `(Δy_{t−1}, …, Δy_{t−p})` nonsingular. In the augmented
autoregression (9.4.3) estimated by OLS on the sample `y_0, …, y_{T+p}`:
* `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF_ρ` (9.4.25);
* the `t`-value for `ρ = 1` satisfies `t ⇒ DF_t` (9.4.26);
* moreover `ζ̂ →p ζ` and `s² →p σ²`. -/
theorem prop_9_6 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {p : ℕ} (ζ : Fin p → ℝ) (hζ : ∑ j, ζ j < 1) {ψ : ℕ → ℝ}
    (hψ : IsOneSummable ψ) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    (hΓ : (Matrix.of fun j k : Fin p => ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P).det ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoHat (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaHat (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) j)) atTop dfRhoLimit (fun _ => P) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTStat (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω))) atTop dfTLimit
        (fun _ => P) wienerMeasure ∧
      (∀ j, TendstoInMeasure P (fun (T : ℕ) ω => adfZetaHat (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) j) atTop
        (fun _ => ζ j)) ∧
      TendstoInMeasure P (fun (T : ℕ) ω => adfS2 (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω))) atTop
        (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  have hψa := bn_abs_summable hψ
  have hψψ : ψ1 * (1 - ∑ j, ζ j) = 1 := eq_9_4_18_general ζ hψa h0 hrec
  have hd : 0 < 1 - ∑ j, ζ j := by linarith
  have hψpos : 0 < ψ1 := by
    have : 0 < ψ1 * (1 - ∑ j, ζ j) := by rw [hψψ]; exact one_pos
    exact (pos_iff_pos_of_mul_pos this).2 hd
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  -- the design
  set Z : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => adfLags p T (fun k => y k ω)
    with hZ
  set L : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfLevel p T (fun k => y k ω) with hL
  set E : (T : ℕ) → Ω → Fin T → ℝ := fun T ω t => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω with hE
  have hZm : ∀ T, Measurable (Z T) := fun T =>
    Measurable.of_eval_matrix _ fun t j => (hym _).sub (hym _)
  have hLm : ∀ T, Measurable (L T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hEm : ∀ T, Measurable (E T) := fun T => measurable_pi_iff.2 fun t => hε _
  have hdy : ∀ k ω, y (k + 1) ω - y k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    rw [hy (k + 1), hy k, sum_range_succ]; ring
  have hZu : ∀ (T : ℕ) ω (t : Fin T) (j : Fin p),
      Z T ω t j = asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω := by
    intro T ω t j
    simp only [hZ, adfLags, Matrix.of_apply]
    rw [hdy]
    congr 1
    have := adfLag_add j
    push_cast
    omega
  -- the hypotheses of `adf_limit`
  have hAB : TendstoInDistribution (fun T ω => (adfA (L T ω), adfB (L T ω) (E T ω))) atTop
      (fun f => (ψ1 ^ 2 * (σ2 * wSqInt f), ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    refine (exercise_9_4 hε hind hid hwn hσ hψ hy0 hy p).congr
      (fun T => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => rfl)
    simp only [adfA, adfB, urSq, Fintype.card_fin, dotProduct, hL, hE, adfLevel]
    rw [Fin.sum_univ_eq_sum_range (fun k => y (k + p) ω * y (k + p) ω) T,
      Fin.sum_univ_eq_sum_range (fun k => y (k + p) ω * ε ((k + p + 1 : ℕ) : ℤ) ω) T]
    simp [sq, one_div]
  have hW : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), 0 < wSqInt f := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), wSqInt f ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_eq_zero
    filter_upwards [hne] with f hf
    exact lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _)
      (Ne.symm hf)
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < ψ1 ^ 2 * (σ2 * wSqInt f) := by
    filter_upwards [hW] with f hf
    positivity
  have hG : PlimMat P (fun T ω => adfG (Z T ω)) (Matrix.of fun j k : Fin p =>
      ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω * asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P) := by
    intro j k
    refine (adfc_lln_uu hε hind hid hwn hψa j k p).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin, hZu]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (((t + p : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ω) T]
  have hv : ∀ j, TendstoInMeasure P (fun T ω => adfM (Z T ω) (E T ω) j) atTop (fun _ => 0) := by
    intro j
    refine (adfc_lln_ue hε hind hid hwn hψa j (p + 1)).congr_left
      fun T => ae_of_all _ fun ω => ?_
    simp only [adfM, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, Fintype.card_fin, hZu, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    congr 2
    push_cast
    ring
  have hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (E T ω ⬝ᵥ E T ω)) atTop
      (fun _ => σ2) := by
    refine (adfc_lln_ee hε hind hid hwn (p + 1)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [dotProduct, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => ε ((t + p + 1 : ℕ) : ℤ) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    exact sum_congr rfl fun t _ => by rw [sq, ← add_assoc]
  obtain ⟨-, hζ', hs2, ht, hadf⟩ := adf_limit hZm hLm hEm ζ hAB hA
    (fun j => adfc_m_isOpOne hε hind hid hwn hσ hψ hy0 hy j) hΓ hG hv hσ hq
  -- back to the data
  have hYeq : ∀ᵐ ω ∂P, ∀ T, adfDep p T (fun k => y k ω) = L T ω + Z T ω *ᵥ ζ + E T ω := by
    filter_upwards [adfc_ar_ae hε hind hid hwn ζ hψa h0 hrec] with ω hω T
    exact adfc_reg_eq ζ ω (fun t => hy t ω) hω T
  refine ⟨?_, ?_, fun j => ?_, ?_⟩
  · refine (hadf hζ.ne).congr (fun T => ?_) ?_
    · filter_upwards [hYeq] with ω hω
      simp only [hω T]
      rfl
    · filter_upwards [hW] with f hf
      simp only [dfRhoLimit]
      have hψ0 : ψ1 ≠ 0 := hψpos.ne'
      have hd0 : 1 - ∑ j, ζ j ≠ 0 := hd.ne'
      have hσ0 : σ2 ≠ 0 := hσ.ne'
      have hψd : ψ1 = 1 / (1 - ∑ j, ζ j) := by field_simp; linarith [hψψ]
      rw [hψd]
      field_simp
  · refine ht.congr (fun T => ?_) ?_
    · filter_upwards [hYeq] with ω hω
      simp only [hω T]
      rfl
    · filter_upwards [hW] with f hf
      simp only [dfTLimit]
      have hsq : √(ψ1 ^ 2 * (σ2 * wSqInt f)) = ψ1 * (√σ2 * √(wSqInt f)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hψpos.le, Real.sqrt_mul hσ.le]
      rw [hsq]
      have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ
      have hw0 : 0 < √(wSqInt f) := Real.sqrt_pos.2 hf
      have hσs : σ2 = √σ2 * √σ2 := (Real.mul_self_sqrt hσ.le).symm
      calc ψ1 * (σ2 / 2 * (f 1 ^ 2 - 1)) / (√σ2 * (ψ1 * (√σ2 * √(wSqInt f))))
          = ψ1 * (√σ2 * √σ2 / 2 * (f 1 ^ 2 - 1)) / (√σ2 * (ψ1 * (√σ2 * √(wSqInt f)))) := by
            rw [← hσs]
        _ = _ := by field_simp
  · refine (hζ' j).congr_left fun T => ?_
    filter_upwards [hYeq] with ω hω
    simp only [hω T]
    rfl
  · refine hs2.congr_left fun T => ?_
    filter_upwards [hYeq] with ω hω
    simp only [hω T]
    rfl

/-! ### Non-vacuity: the ARIMA(1,1,0) process -/

/-- The law of i.i.d. standard Gaussian innovations `ε_t`, `t ∈ ℤ` (the coordinates). -/
noncomputable abbrev adfGaussP : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The ARIMA(1,1,0) sample path `y_t = u_1 + ⋯ + u_t`, `u = (1 − ζL)⁻¹ ε`. -/
noncomputable abbrev adfGaussY (ζ0 : ℝ) (t : ℕ) (ω : ℤ → ℝ) : ℝ :=
  ∑ s ∈ range t, asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ((s : ℤ) + 1) ω

/-- **Non-vacuity of Proposition 9.6**: the ARIMA(1,1,0) process `Δy_t = ζ Δy_{t−1} + ε_t`,
`|ζ| < 1`, with i.i.d. `N(0, 1)` innovations and `y_0 = 0` satisfies every hypothesis of
`prop_9_6` with `p = 1`, `ψ_j = ζ^j`; in particular `Γ = γ₀ = E(Δy_t)² ≥ σ² = 1 > 0`. -/
theorem adf_instance {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) adfGaussP ∧
      (∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0) adfGaussP adfGaussP) ∧
      IsWhiteNoise adfGaussP (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      0 < ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2 ∂adfGaussP ∧
      ∑ j : Fin 1, (fun _ => ζ0) j < 1 ∧ IsOneSummable (fun j => ζ0 ^ j) ∧
      (fun j : ℕ => ζ0 ^ j) 0 = 1 ∧
      (∀ k, (fun j : ℕ => ζ0 ^ j) (k + 1) = ∑ j : Fin 1,
        if (j : ℕ) ≤ k then (fun _ => ζ0) j * (fun j : ℕ => ζ0 ^ j) (k - j) else 0) ∧
      (Matrix.of fun j k : Fin 1 => ∫ ω, asFilt (fun j => ζ0 ^ j)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) (-((j : ℕ) : ℤ)) ω *
        asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) (-((k : ℕ) : ℤ)) ω
          ∂adfGaussP).det ≠ 0 ∧
      Measurable (adfGaussY ζ0 0) ∧
      ∀ t ω, adfGaussY ζ0 t ω = adfGaussY ζ0 0 ω + ∑ s ∈ range t,
        asFilt (fun j => ζ0 ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ((s : ℤ) + 1) ω := by
  obtain ⟨hε, hind, hid, hwn, hσ1, hψ, -⟩ := li1_instance hζ0
  set ε : ℤ → (ℤ → ℝ) → ℝ := fun t ω => ω t with hε_def
  set ψ : ℕ → ℝ := fun j => ζ0 ^ j with hψ_def
  have hrec : ∀ k, ψ (k + 1) = ∑ j : Fin 1, if (j : ℕ) ≤ k then (fun _ => ζ0) j * ψ (k - j)
      else 0 := fun k => by
    simp [hψ_def, pow_succ, mul_comm]
  have hψa := bn_abs_summable hψ
  -- `γ₀ = E u_0² ≥ σ² = 1`
  have hΓ : 0 < ∫ ω, asFilt ψ ε 0 ω * asFilt ψ ε 0 ω ∂adfGaussP := by
    have hAR := adfc_ar_ae hε hind hid hwn (fun _ : Fin 1 => ζ0) hψa (by simp [hψ_def]) hrec
    have hL := li1_memLp_asFilt hε hind hid hwn hψa
    have hεL : MemLp (ε 0) 2 adfGaussP := hwn.1.1 0
    have e : (fun ω => asFilt ψ ε 0 ω * asFilt ψ ε 0 ω) =ᵐ[adfGaussP] fun ω =>
        ζ0 ^ 2 * (asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) +
          2 * ζ0 * (asFilt ψ ε (-1) ω * ε 0 ω) + ε 0 ω * ε 0 ω := by
      filter_upwards [hAR] with ω hω
      have h := hω 0
      simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, sub_zero, zero_sub] at h
      rw [h]
      ring
    have hm0 : ∫ ω, asFilt ψ ε (-1) ω * ε 0 ω ∂adfGaussP = 0 := by
      have := adfb_mean_zero hε hind hwn (adfc_measurable_coeffShift ψ 0)
      rw [← this]
      congr 1
    have i1 : Integrable (fun ω => asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) adfGaussP :=
      (hL _).integrable_mul (hL _)
    have i2 : Integrable (fun ω => asFilt ψ ε (-1) ω * ε 0 ω) adfGaussP :=
      (hL _).integrable_mul hεL
    have i3 : Integrable (fun ω => ε 0 ω * ε 0 ω) adfGaussP := hεL.integrable_mul hεL
    have i12 : Integrable (fun ω => ζ0 ^ 2 * (asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω) +
        2 * ζ0 * (asFilt ψ ε (-1) ω * ε 0 ω)) adfGaussP := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_congr_ae e, integral_add i12 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      hm0, mul_zero, add_zero]
    have h1 : 0 ≤ ∫ ω, asFilt ψ ε (-1) ω * asFilt ψ ε (-1) ω ∂adfGaussP :=
      integral_nonneg fun ω => mul_self_nonneg _
    have h2 : ∫ ω, ε 0 ω * ε 0 ω ∂adfGaussP = 1 := by
      rw [← hσ1]; congr 1; funext ω; ring
    rw [h2]
    positivity
  refine ⟨hε, hind, hid, hwn, by rw [hσ1]; exact one_pos, ?_, hψ, pow_zero ζ0, hrec, ?_,
    measurable_const, fun t ω => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    exact lt_of_le_of_lt (le_abs_self _) hζ0
  · rw [Matrix.det_fin_one]
    simpa using hΓ.ne'
  · rw [show adfGaussY ζ0 0 ω = 0 from Finset.sum_range_zero _, zero_add]

/-- Proposition 9.6 for the ARIMA(1,1,0) instance (`adf_instance`): the ADF `ρ` and `t`
statistics of the regression `y_t = ρ y_{t−1} + ζ Δy_{t−1} + ε_t` converge to `DF_ρ`, `DF_t`. -/
theorem prop_9_6_arima110 [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoHat (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) - 1) /
        (1 - ∑ j, adfZetaHat (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) j))
        atTop dfRhoLimit (fun _ => adfGaussP) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTStat
          (adfLags 1 T (fun k => adfGaussY ζ0 k ω)) (adfLevel 1 T (fun k => adfGaussY ζ0 k ω))
          (adfDep 1 T (fun k => adfGaussY ζ0 k ω))) atTop dfTLimit
        (fun _ => adfGaussP) wienerMeasure := by
  obtain ⟨hε, hind, hid, hwn, hσ, hζ, hψ, h0, hrec, hΓ, hy0, hy⟩ := adf_instance hζ0
  obtain ⟨h1, h2, -, -⟩ := prop_9_6 hε hind hid hwn hσ (fun _ : Fin 1 => ζ0) hζ hψ h0 hrec hΓ
    hy0 hy
  exact ⟨h1, h2⟩

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The augmented autoregression with deterministic regressors: Frisch–Waugh

Hayashi, *Econometrics*, §9.4, pp. 595–597, and Analytical Exercise 5 (p. 610, hint): the
augmented autoregression with intercept (9.4.33) or with intercept and trend (9.4.36) is the
regression of `y_t` on `[D ⋮ Z ⋮ y_{t−1}]` with deterministic regressors `D` (`adfDesignD`). By
the Frisch–Waugh theorem (Hayashi, Analytical Exercise 1.4, `fwl`) its estimates of
`(ζ, ρ)` are those of the regression of `M_D y` on `[M_D Z ⋮ M_D y_{t−1}]`, `M_D` the
annihilator of `D`, and the corresponding block of `(X'X)⁻¹` is the inverse of the transformed
`X'X` (partitioned inverse, `part_inv_block_22`). Hence:

* `adfd_coef_eq`: `ρ̂`, `ζ̂` of the full regression are those of the transformed regression (for
  every sample: when the transformed `X'X` is singular, so is the full one, and both estimates are
  the `0` of the Lean inverse);
* `adfd_t_eq`: the `t`-value of the full regression is the transformed one times
  `√((n − K − d)/(n − K))` (`K = p + 1` stochastic regressors, `d` deterministic ones), the
  degrees-of-freedom correction of `s²`;
* `adfd_gram_det`: `det X'X = det(D'D) · det(X̃'X̃)`.
-/

namespace Hayashi.UnitRoots

open Finset
open Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
open scoped Matrix

variable {n κ d : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Fintype d]
  [DecidableEq d]

omit [DecidableEq n] [Fintype κ] [DecidableEq κ] in
/-- `M [Z ⋮ L] = [MZ ⋮ ML]`. -/
theorem adfd_mul_design (M : Matrix n n ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) :
    M * adfDesign Z L = adfDesign (M * Z) (M *ᵥ L) := by
  rw [adfDesign, Matrix.mul_fromCols, ← Matrix.replicateCol_mulVec]
  rfl

/-- Hayashi, (9.4.33) and (9.4.36), pp. 595–597: the design `[D ⋮ Z ⋮ y_{t−1}]` with the
deterministic regressors `D` first. -/
noncomputable def adfDesignD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) :
    Matrix n (d ⊕ (κ ⊕ Fin 1)) ℝ :=
  Matrix.fromCols D (adfDesign Z L)

/-- The OLS `ρ̂` of the regression with deterministic regressors. -/
noncomputable def adfRhoD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  olsCoef (adfDesignD D Z L) Y (Sum.inr (Sum.inr 0))

/-- The OLS `ζ̂` of the regression with deterministic regressors. -/
noncomputable def adfZetaD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : κ → ℝ :=
  fun j => olsCoef (adfDesignD D Z L) Y (Sum.inr (Sum.inl j))

/-- The `t`-value for `ρ = 1` in the regression with deterministic regressors. -/
noncomputable def adfTD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  (adfRhoD D Z L Y - 1) / (√(olsS2 (adfDesignD D Z L) Y) *
    √((((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr (Sum.inr 0))
      (Sum.inr (Sum.inr 0))))

omit [Fintype κ] [DecidableEq κ] in
/-- `X'X` of the full design in blocks, and the Schur complement of `D'D` is `X̃'X̃` for
`X̃ = M_D [Z ⋮ L]`. -/
theorem adfd_schur (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) (hD : (Dᵀ * D).det ≠ 0) :
    (adfDesignD D Z L)ᵀ * adfDesignD D Z L = Matrix.fromBlocks (Dᵀ * D) (Dᵀ * adfDesign Z L)
      ((adfDesign Z L)ᵀ * D) ((adfDesign Z L)ᵀ * adfDesign Z L) ∧
    (adfDesign Z L)ᵀ * adfDesign Z L - (adfDesign Z L)ᵀ * D * (Dᵀ * D)⁻¹ *
        (Dᵀ * adfDesign Z L) =
      (adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ * adfDesign (annMat D * Z) (annMat D *ᵥ L) := by
  refine ⟨by rw [adfDesignD, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols], ?_⟩
  rw [← adfd_mul_design, Matrix.transpose_mul, idem_annMat_transpose,
    Matrix.mul_assoc ((adfDesign Z L)ᵀ) (annMat D), ← Matrix.mul_assoc (annMat D) (annMat D),
    idem_annMat_idempotent D hD, annMat, projMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- `det X'X = det(D'D) · det(X̃'X̃)`. -/
theorem adfd_gram_det (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ)
    (hD : (Dᵀ * D).det ≠ 0) :
    ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det = (Dᵀ * D).det *
      ((adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ *
        adfDesign (annMat D * Z) (annMat D *ᵥ L)).det := by
  obtain ⟨h1, h2⟩ := adfd_schur D Z L hD
  rw [h1]
  let _ : Invertible (Dᵀ * D) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hD)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, h2]

/-- **Frisch–Waugh for the augmented autoregression** (Hayashi, Analytical Exercise 5 hint,
p. 610): the estimates of `(ζ, ρ)` with deterministic regressors `D` are those of the regression
of `M_D Y` on `[M_D Z ⋮ M_D L]`, and the `(ζ, ρ)` block of `(X'X)⁻¹` is `(X̃'X̃)⁻¹`. -/
theorem adfd_coef_eq (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ)
    (hD : (Dᵀ * D).det ≠ 0) :
    (∀ i, olsCoef (adfDesignD D Z L) Y (Sum.inr i) =
      olsCoef (adfDesign (annMat D * Z) (annMat D *ᵥ L)) (annMat D *ᵥ Y) i) ∧
    ∀ i i', (((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr i) (Sum.inr i') =
      (((adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ *
        adfDesign (annMat D * Z) (annMat D *ᵥ L))⁻¹) i i' := by
  set X₂ := adfDesign Z L with hX₂
  set Xt := adfDesign (annMat D * Z) (annMat D *ᵥ L) with hXt
  by_cases hX : (Xtᵀ * Xt).det = 0
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det = 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt, hX, mul_zero]
    have hi1 := Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hfull]; exact not_isUnit_zero)
    have hi2 := Matrix.nonsing_inv_apply_not_isUnit (Xtᵀ * Xt)
      (by rw [hX]; exact not_isUnit_zero)
    refine ⟨fun i => ?_, fun i i' => ?_⟩
    · simp only [olsCoef, hi1, hi2, Matrix.zero_mulVec, Pi.zero_apply]
    · rw [hi1, hi2]; rfl
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det ≠ 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt]; exact mul_ne_zero hD hX
    obtain ⟨h1, h2⟩ := adfd_schur D Z L hD
    refine ⟨fun i => ?_, fun i i' => ?_⟩
    · have h := congrFun (fwl D X₂ hD hfull Y).1 i
      rw [adfd_mul_design] at h
      exact h
    · have hb := part_inv_block_22 (Dᵀ * D) (Dᵀ * X₂) (X₂ᵀ * D) (X₂ᵀ * X₂) hD
        (by rw [h2, ← hXt]; exact hX)
      rw [h2] at hb
      have e : (((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr i) (Sum.inr i') =
          (Matrix.fromBlocks (Dᵀ * D) (Dᵀ * X₂) (X₂ᵀ * D) (X₂ᵀ * X₂))⁻¹.toBlocks₂₂ i i' := by
        rw [h1]; rfl
      rw [e, hb]

/-- The `t`-value with deterministic regressors is the transformed `t`-value times the
degrees-of-freedom factor `√((n − K − d)/(n − K))`, `K = card κ + 1`, `d = card d`. -/
theorem adfd_t_eq (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) (hD : (Dᵀ * D).det ≠ 0)
    (hn : Fintype.card κ + 1 + Fintype.card d < Fintype.card n) :
    adfTD D Z L Y = adfTStat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) *
      √(((Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d) /
        ((Fintype.card n : ℝ) - (Fintype.card κ + 1))) := by
  set Xt := adfDesign (annMat D * Z) (annMat D *ᵥ L) with hXt
  obtain ⟨hc, hi⟩ := adfd_coef_eq D Z L Y hD
  have hρ : adfRhoD D Z L Y = adfRhoHat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) :=
    hc (Sum.inr 0)
  have hv := hi (Sum.inr 0) (Sum.inr 0)
  unfold adfTD adfTStat
  rw [hρ, hv]
  set v := ((Xtᵀ * Xt)⁻¹) (Sum.inr 0) (Sum.inr 0)
  set r := adfRhoHat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) - 1
  have hN1 : (0 : ℝ) < (Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d := by
    have : ((Fintype.card κ + 1 + Fintype.card d : ℕ) : ℝ) < Fintype.card n := by exact_mod_cast hn
    push_cast at this; linarith
  have hN2 : (0 : ℝ) < (Fintype.card n : ℝ) - (Fintype.card κ + 1) := by
    have := (Nat.cast_nonneg (α := ℝ) (Fintype.card d)); linarith
  by_cases hX : (Xtᵀ * Xt).det = 0
  · have hv0 : v = 0 := by
      have := Matrix.nonsing_inv_apply_not_isUnit (Xtᵀ * Xt) (by rw [hX]; exact not_isUnit_zero)
      simp only [v, this, Matrix.zero_apply]
    simp [hv0]
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det ≠ 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt]; exact mul_ne_zero hD hX
    have he := (fwl D (adfDesign Z L) hD hfull Y).2
    rw [adfd_mul_design] at he
    have he' : olsResid (adfDesignD D Z L) Y = olsResid Xt (annMat D *ᵥ Y) := he.symm
    have hs : olsS2 (adfDesignD D Z L) Y = adfS2 (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) *
        (((Fintype.card n : ℝ) - (Fintype.card κ + 1)) /
          ((Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d)) := by
      unfold adfS2 olsS2
      rw [he']
      simp only [Fintype.card_sum, Fintype.card_unique, Nat.cast_add, Nat.cast_one]
      set E := olsResid Xt (annMat D *ᵥ Y) ⬝ᵥ olsResid Xt (annMat D *ᵥ Y)
      set a : ℝ := (Fintype.card n : ℝ) - (Fintype.card κ + 1)
      rw [show (Fintype.card n : ℝ) - (Fintype.card d + (Fintype.card κ + 1)) =
        a - Fintype.card d by ring, div_mul_div_comm, mul_comm a,
        mul_div_mul_right _ _ hN2.ne']
    rw [hs]
    have hs0 : 0 ≤ adfS2 (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) := by
      unfold adfS2 olsS2
      refine div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
      simp only [Fintype.card_sum, Fintype.card_unique, Nat.cast_add, Nat.cast_one]
      linarith
    rw [Real.sqrt_mul hs0, Real.sqrt_div' _ hN1.le, Real.sqrt_div' _ hN2.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 9.7: the augmented Dickey–Fuller test with intercept

Hayashi, *Econometrics*, §9.4, pp. 595–596 ((9.4.33)–(9.4.35), Proposition 9.7), and Analytical
Exercise 5 (p. 610).

The regression is (9.4.33), `y_t = α* + ρ y_{t−1} + ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t`, on the
sample of `prop_9_6`. As the book indicates (and Analytical Exercise 5's hint spells out for
`p = 1`), the proof goes through the Frisch–Waugh theorem: `(ρ̂^μ, ζ̂)` are the estimates of the
regression of the demeaned `y_t` on the demeaned `y_{t−1}` and `Δy_{t−j}` (`adfd_coef_eq` with
`D = 1`), and the `t`-value differs from the demeaned regression's only by a degrees-of-freedom
factor tending to one (`adfd_t_eq`). The generic limit theorem `adf_limit` then applies to the
demeaned design, whose hypotheses are:

* `(T⁻² Σ (y^μ_{t−1})², T⁻¹ Σ y^μ_{t−1} ε_t) ⇒ (λ² ∫(W^μ)², ψ(1)(σ²/2)([W^μ(1)]² − [W^μ(0)]² − 1))`
  (`adfm_joint`: Proposition 9.2(c)–(d) for the random walk of the innovations and the
  Beveridge–Nelson reduction `adfc_bn`, as in Analytical Exercise 4; the hint of Exercise 5,
  "apply Proposition 9.2(c) and (d) with `ξ_t = y_t`", needs this extra step because the first
  element of `c_T` has `ε_t`, not `Δy_t`);
* the demeaned cross moments differ from the raw ones by products of sample means:
  `T⁻¹ Σ Δy^μ y^μ = T⁻¹ Σ Δy y − (Δȳ)(ȳ)`, with `√T Δȳ = (y_{T+a} − y_a)/√T = O_p(1)` and
  `ȳ/√T = O_p(1)`; `G^μ = G − Δȳ Δȳ' →p Γ`; `T⁻¹ Σ Δy^μ ε^μ = T⁻¹ Σ Δy ε − Δȳ ε̄ →p 0`;
  `T⁻¹ Σ (ε^μ)² = T⁻¹ Σ ε² − ε̄² →p σ²`.

**Proposition 9.7** (`prop_9_7`): `T(ρ̂^μ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF^μ_ρ` (9.4.34) and
`t^μ ⇒ DF^μ_t` (9.4.35); Analytical Exercise 5 is its case `p = 1` (`exercise_9_5`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.MatrixAlgebra
open scoped Matrix ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Finite-sample demeaning -/

/-- The sample mean over `Fin T`. -/
noncomputable def adfmMean {T : ℕ} (v : Fin T → ℝ) : ℝ := (T : ℝ)⁻¹ * ∑ t, v t

/-- Demeaning: `M₁ v = v − v̄`. -/
theorem adfm_center {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) :
    centering (Fin T) *ᵥ v = fun t => v t - adfmMean v := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [(fwl_centering_props v (0 : Matrix (Fin T) (Fin 1) ℝ)).2.2.1]
  funext t
  simp [adfmMean, Hayashi.FiniteSampleOLS.sampleMean, div_eq_inv_mul]

/-- Demeaning the columns: `(M₁ Z)_{tj} = Z_{tj} − z̄_j`. -/
theorem adfm_center_mat {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ) (t : Fin T)
    (j : κ) : (centering (Fin T) * Z) t j = Z t j - adfmMean (fun s => Z s j) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [(fwl_centering_props (fun _ => (0 : ℝ)) Z).2.2.2]
  simp [adfmMean, Hayashi.FiniteSampleOLS.sampleMean, div_eq_inv_mul]

/-- The sample covariance: `T⁻¹ Σ (x − x̄)(y − ȳ) = T⁻¹ Σ x y − x̄ ȳ`. -/
theorem adfm_cov {T : ℕ} (hT : 0 < T) (x y : Fin T → ℝ) :
    (T : ℝ)⁻¹ * ∑ t, (x t - adfmMean x) * (y t - adfmMean y) =
      (T : ℝ)⁻¹ * ∑ t, x t * y t - adfmMean x * adfmMean y := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  simp only [adfmMean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ (R − R̄)² ≤ Σ R²` (sums over `k < T`, `R̄ = lagMean T R`). -/
theorem adfm_sum_sq_demean_le (T : ℕ) (R : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T R k ^ 2 ≤ ∑ k ∈ range T, R k ^ 2 := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have h : ∑ k ∈ range T, demeanSeq T R k ^ 2 =
      ∑ k ∈ range T, R k ^ 2 - T * lagMean T R ^ 2 := by
    simp only [demeanSeq, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    simp only [lagMean]
    field_simp
    ring
  rw [h]
  nlinarith [sq_nonneg (lagMean T R), (Nat.cast_nonneg (α := ℝ) T)]

/-- `demeanSeq` is linear: `(a ς + R)^μ = a ς^μ + R^μ`. -/
theorem adfm_demean_lin (T : ℕ) (a : ℝ) (ς R : ℕ → ℝ) (k : ℕ) :
    demeanSeq T (fun k => a * ς k + R k) k = a * demeanSeq T ς k + demeanSeq T R k := by
  simp only [demeanSeq, lagMean, mul_add, sum_add_distrib, ← mul_sum]
  ring

/-! ### Stochastic-order helpers -/

/-- `O_p(1)` depends only on large `T`. -/
theorem adfm_isOpOne_congr_eventually {X Y : ℕ → Ω → ℝ}
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) (hY : IsOpOne P Y) : IsOpOne P X := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY δ hδ
  refine ⟨M, (hM.and h).mono fun n ⟨hn, he⟩ => ?_⟩
  have e : X n = Y n := funext he
  rw [e]
  exact hn

/-- Convergence in probability depends only on large `T`. -/
theorem adfm_plim_congr_eventually {X Y : ℕ → Ω → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) (hY : TendstoInMeasure P Y atTop (fun _ => c)) :
    TendstoInMeasure P X atTop (fun _ => c) := by
  intro δ hδ
  refine (hY δ hδ).congr' (h.mono fun n hn => ?_)
  simp only [hn]

/-! ### Analytical Exercise 5: the demeaned elements of `A_T` and `c_T` -/

/-- Hayashi, **Analytical Exercise 5** (p. 610), the joint limit of the `(1,1)` element of `A_T`
and the first element of `c_T` for the demeaned regression: for a driftless I(1) process with
linear I(0) increments and any shift `c`,
`(T⁻² Σ (y^μ_{k+c})², T⁻¹ Σ y^μ_{k+c} ε_{k+c+1}) ⇒
(ψ(1)² σ² ∫(W^μ)², ψ(1)(σ²/2)([W^μ(1)]² − [W^μ(0)]² − 1))`. -/
theorem adfm_joint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {y : ℕ → Ω → ℝ}
    (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) (c : ℕ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (urSq T (demeanSeq T (fun k => y (k + c) ω)),
        (1 / (T : ℝ)) * ∑ k ∈ range T,
          demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω)) atTop
      (fun f => (psiOne ψ ^ 2 * ((∫ ω, ε 0 ω ^ 2 ∂P) * wSqInt (demeanPath f)),
        psiOne ψ * ((∫ ω, ε 0 ω ^ 2 ∂P) / 2 *
          (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  obtain ⟨ς, R, hςm, hRm, hςd, hBN, hRsqO, hRe, heLLN, hRW⟩ :=
    adfc_bn hε hind hid hwn hσ hψ hy0 hy c
  rw [← hσ2] at hRW
  have hsq : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  have hRW2 : TendstoInDistribution (fun (T : ℕ) ω =>
      (ψ1 ^ 2 * urSq T (demeanSeq T (fun k => ς k ω)),
        ψ1 * urCross T (fun k => ς k ω) (demeanSeq T (fun k => ς k ω))))
      atTop (fun f => (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)),
        ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    have h := hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (ψ1 ^ 2 * v.2.2.1, ψ1 * v.2.2.2.1)) (by fun_prop)
    refine h.congr (fun T => ae_of_all _ fun ω => rfl) (ae_of_all _ fun f => ?_)
    simp only [Function.comp_apply, prop92Limit, hsq]
    congr 2
    ring
  have hurSqO : IsOpOne P (fun (T : ℕ) ω => urSq T (demeanSeq T (fun k => ς k ω))) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hRW.continuous_comp (g := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1) (by fun_prop))
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  -- the remainder
  have hRsq0 : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ *
      ((T : ℝ)⁻¹ * ∑ k ∈ range T, R k ω ^ 2)) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hRsqO
  have hRmu0 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) atTop (fun _ => 0) := by
    refine adfc_plim_zero_of_abs_le (fun T ω => ?_) hRsq0
    have h0 : 0 ≤ (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun k _ => sq_nonneg _)
    rw [abs_of_nonneg h0]
    calc (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2
        ≤ (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, R k ω ^ 2 :=
          mul_le_mul_of_nonneg_left (adfm_sum_sq_demean_le T _) (by positivity)
      _ = _ := by rw [one_div, ← mul_assoc, ← mul_inv, sq]
  have hcross : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k * demeanSeq T (fun k => R k ω) k) atTop
      (fun _ => 0) := by
    refine adfc_plim_zero_of_sq_le (V := fun (T : ℕ) ω => (1 / (T : ℝ) ^ 2) *
      (∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) *
        urSq T (demeanSeq T (fun k => ς k ω))) (fun T ω => ?_)
      (stochorder_isop_mul_isOpOne hRmu0 hurSqO)
    have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun k => demeanSeq T (fun k => ς k ω) k)
      (fun k => demeanSeq T (fun k => R k ω) k)
    simp only [urSq]
    rw [mul_pow]
    calc (1 / (T : ℝ) ^ 2) ^ 2 * (∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k *
          demeanSeq T (fun k => R k ω) k) ^ 2
        ≤ (1 / (T : ℝ) ^ 2) ^ 2 * ((∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k ^ 2) *
          ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  have hD1 : TendstoInMeasure P (fun (T : ℕ) ω => urSq T (demeanSeq T (fun k => y (k + c) ω)) -
      ψ1 ^ 2 * urSq T (demeanSeq T (fun k => ς k ω))) atTop (fun _ => 0) := by
    have h := theorem_6_6_pair hcross hRmu0 (g := fun q : ℝ × ℝ => 2 * ψ1 * q.1 + q.2)
      (by fun_prop)
    simp only [mul_zero, add_zero] at h
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    have hξ : (fun k => y (k + c) ω) = fun k => ψ1 * ς k ω + R k ω := funext hω
    simp only [urSq, hξ, adfm_demean_lin]
    have hexp : ∑ k ∈ range T, (ψ1 * demeanSeq T (fun k => ς k ω) k +
        demeanSeq T (fun k => R k ω) k) ^ 2 =
        ψ1 ^ 2 * ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k ^ 2 +
        2 * ψ1 * ∑ k ∈ range T, demeanSeq T (fun k => ς k ω) k * demeanSeq T (fun k => R k ω) k +
        ∑ k ∈ range T, demeanSeq T (fun k => R k ω) k ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    ring
  -- `R̄ = O_p(1)`
  have hRbar : IsOpOne P (fun (T : ℕ) ω => lagMean T (fun k => R k ω)) := by
    refine adfc_isOpOne_of_abs_le (V := fun (T : ℕ) ω => 1 + (T : ℝ)⁻¹ *
      ∑ k ∈ range T, R k ω ^ 2) (fun T ω => ?_)
      (stochorder_isOpOne_add (adfl_isOpOne_of_plim (c := 1)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)) hRsqO)
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp [lagMean]
    have hTp : (0 : ℝ) < T := by exact_mod_cast hT
    simp only [lagMean, one_div]
    rw [abs_mul, abs_of_pos (inv_pos.2 hTp)]
    have h1 : |∑ k ∈ range T, R k ω| ≤ ∑ k ∈ range T, (1 + R k ω ^ 2) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
        nlinarith [abs_nonneg (R k ω), sq_abs (R k ω), sq_nonneg (|R k ω| - 1)])
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    calc (T : ℝ)⁻¹ * |∑ k ∈ range T, R k ω| ≤ (T : ℝ)⁻¹ * (T + ∑ k ∈ range T, R k ω ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have hD2 : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) * ∑ k ∈ range T,
      demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω -
        ψ1 * urCross T (fun k => ς k ω) (demeanSeq T (fun k => ς k ω))) atTop
      (fun _ => 0) := by
    have h2 : TendstoInMeasure P (fun (T : ℕ) ω => ((T : ℝ)⁻¹ *
        ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω) * lagMean T (fun k => R k ω)) atTop
        (fun _ => 0) := stochorder_isop_mul_isOpOne heLLN hRbar
    have h := (theorem_6_6_pair hRe h2 (g := fun q : ℝ × ℝ => q.1 - q.2)
      (by fun_prop)).congr_right (g' := fun _ => (0 : ℝ))
        (Eventually.of_forall fun _ => by change (0 : ℝ) - 0 = 0; ring)
    refine h.congr_left fun T => ?_
    filter_upwards [hBN] with ω hω
    have hξ : (fun k => y (k + c) ω) = fun k => ψ1 * ς k ω + R k ω := funext hω
    simp only [urCross, hξ, adfm_demean_lin, hςd, one_div]
    set sμ : ℕ → ℝ := demeanSeq T (fun k => ς k ω) with hsμ
    have hsum : ∑ k ∈ range T, (ψ1 * sμ k + demeanSeq T (fun k => R k ω) k) *
        ε ((k + c + 1 : ℕ) : ℤ) ω =
        ψ1 * ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω * sμ k +
          ∑ k ∈ range T, R k ω * ε ((k + c + 1 : ℕ) : ℤ) ω -
          lagMean T (fun k => R k ω) * ∑ k ∈ range T, ε ((k + c + 1 : ℕ) : ℤ) ω := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [demeanSeq]; ring
    rw [hsum]
    ring
  have hYm : ∀ T : ℕ, AEMeasurable (fun ω => (urSq T (demeanSeq T (fun k => y (k + c) ω)),
      (1 / (T : ℝ)) * ∑ k ∈ range T,
        demeanSeq T (fun k => y (k + c) ω) k * ε ((k + c + 1 : ℕ) : ℤ) ω)) P := fun T => by
    have hd : ∀ k, Measurable fun ω => demeanSeq T (fun k => y (k + c) ω) k := fun k =>
      (hym _).sub (measurable_const.mul (Finset.measurable_sum _ fun i _ => hym _))
    exact ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hd k).pow_const 2)).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (hd k).mul (hε _)))).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hRW2 ?_ hYm
  exact cmt_plim_prod hD1 hD2

/-- The demeaned cross moments: `T⁻¹ Σ (z_j − z̄_j)(w − w̄) = T⁻¹ Σ z_j w − z̄_j w̄`. -/
theorem adfi_M_center {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ)
    (w : Fin T → ℝ) (j : κ) :
    adfM (centering (Fin T) * Z) (centering (Fin T) *ᵥ w) j =
      adfM Z w j - adfmMean (fun s => Z s j) * adfmMean w := by
  have key : ∀ (M : Matrix (Fin T) κ ℝ) (v : Fin T → ℝ),
      adfM M v j = (T : ℝ)⁻¹ * ∑ t, M t j * v t := fun M v => by
    simp only [adfM, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, Fintype.card_fin]
  rw [key, key, adfm_center hT w]
  simp only [adfm_center_mat hT]
  exact adfm_cov hT _ _

/-- The demeaned second moments: `T⁻¹ Σ (z_j − z̄_j)(z_k − z̄_k) = T⁻¹ Σ z_j z_k − z̄_j z̄_k`. -/
theorem adfi_G_center {T : ℕ} (hT : 0 < T) {κ : Type*} (Z : Matrix (Fin T) κ ℝ)
    (j k : κ) :
    adfG (centering (Fin T) * Z) j k =
      adfG Z j k - adfmMean (fun s => Z s j) * adfmMean (fun s => Z s k) := by
  have key : ∀ M : Matrix (Fin T) κ ℝ, adfG M j k = (T : ℝ)⁻¹ * ∑ t, M t j * M t k := fun M => by
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin]
  rw [key, key]
  simp only [adfm_center_mat hT]
  exact adfm_cov hT _ _

/-- `T⁻¹ Σ (w − w̄)² = T⁻¹ Σ w² − w̄²`. -/
theorem adfi_q_center {T : ℕ} (hT : 0 < T) (w : Fin T → ℝ) :
    (T : ℝ)⁻¹ * (centering (Fin T) *ᵥ w ⬝ᵥ centering (Fin T) *ᵥ w) =
      (T : ℝ)⁻¹ * (w ⬝ᵥ w) - adfmMean w * adfmMean w := by
  rw [adfm_center hT]
  simp only [dotProduct]
  exact adfm_cov hT _ _

/-! ### Measurability of the statistics with deterministic regressors -/

omit [MeasurableSpace Ω] in
/-- The design `[D ⋮ Z ⋮ L]` depends continuously on `(Z, L)`. -/
theorem adfi_continuous_designD {n κ d : Type*} (D : Matrix n d ℝ) :
    Continuous fun q : Matrix n κ ℝ × (n → ℝ) => adfDesignD D q.1 q.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases j with j | j
  · exact continuous_const
  · exact (continuous_apply j).comp ((continuous_apply i).comp adfl_continuous_design)

/-- The OLS coefficients, `s²` and the `(ρ, ρ)` element of `(X'X)⁻¹` of the regression with
deterministic regressors are measurable functions of measurable data. -/
theorem adfi_measurable {n κ d : Type*} [Fintype n] [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] (D : Matrix n d ℝ) {Z : Ω → Matrix n κ ℝ} {L Y : Ω → n → ℝ}
    (hZ : Measurable Z) (hL : Measurable L) (hY : Measurable Y) :
    (∀ i, Measurable fun ω => olsCoef (adfDesignD D (Z ω) (L ω)) (Y ω) i) ∧
      Measurable (fun ω => olsS2 (adfDesignD D (Z ω) (L ω)) (Y ω)) ∧
      Measurable (fun ω => (((adfDesignD D (Z ω) (L ω))ᵀ * adfDesignD D (Z ω) (L ω))⁻¹)
        (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0))) := by
  have hd := (adfi_continuous_designD D (κ := κ)).comp
    (continuous_fst.prodMk continuous_snd.fst) (X := Matrix n κ ℝ × (n → ℝ) × (n → ℝ))
  have hg : Continuous fun q : Matrix n κ ℝ × (n → ℝ) × (n → ℝ) =>
      (adfDesignD D q.1 q.2.1)ᵀ * adfDesignD D q.1 q.2.1 := hd.matrix_transpose.matrix_mul hd
  have hd' := hd.comp (continuous_snd (X := Matrix (d ⊕ (κ ⊕ Fin 1)) (d ⊕ (κ ⊕ Fin 1)) ℝ))
  have hy : Continuous fun q : Matrix (d ⊕ (κ ⊕ Fin 1)) (d ⊕ (κ ⊕ Fin 1)) ℝ ×
      (Matrix n κ ℝ × (n → ℝ) × (n → ℝ)) => q.2.2.2 := by fun_prop
  have hcoef := continuous_fst.matrix_mulVec (hd'.matrix_transpose.matrix_mulVec hy)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact adfl_measurable_stat hg (F := fun M q => (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2)) i)
      ((continuous_apply i).comp hcoef) hZ hL hY
  · have hr := hy.sub (hd'.matrix_mulVec hcoef)
    exact adfl_measurable_stat hg (F := fun M q => ((q.2.2 - adfDesignD D q.1 q.2.1 *ᵥ
      (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2))) ⬝ᵥ (q.2.2 - adfDesignD D q.1 q.2.1 *ᵥ
      (M *ᵥ ((adfDesignD D q.1 q.2.1)ᵀ *ᵥ q.2.2)))) /
        ((Fintype.card n : ℝ) - Fintype.card (d ⊕ (κ ⊕ Fin 1))))
      ((hr.dotProduct hr).div_const _) hZ hL hY
  · exact adfl_measurable_stat hg (F := fun M _ => M (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)))
      (by fun_prop) hZ hL hY

/-! ### Proposition 9.7 -/

/-- `Fin` means are `lagMean`s. -/
theorem adfi_mean_eq (T : ℕ) (f : ℕ → ℝ) :
    adfmMean (fun t : Fin T => f t) = lagMean T f := by
  simp only [adfmMean, lagMean, one_div]
  rw [Fin.sum_univ_eq_sum_range f T]

/-- The column mean of the lagged changes telescopes: `T⁻¹ Σ_t Δy_{t+a} = T⁻¹(y_{T+a} − y_a)`. -/
theorem adfi_zbar {p T : ℕ} (y : ℕ → ℝ) (j : Fin p) :
    adfmMean (fun t => adfLags p T y t j) = (T : ℝ)⁻¹ * (y (T + adfLag j) - y (adfLag j)) := by
  simp only [adfmMean, adfLags, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => y (t + adfLag j + 1) - y (t + adfLag j)) T]
  have := sum_range_sub (fun t => y (t + adfLag j)) T
  simp only [zero_add] at this
  rw [← this]
  congr 1
  exact sum_congr rfl fun t _ => by rw [add_right_comm]

/-- `T⁻² Σ (L − L̄)² = urSq T ξ^μ` for `L_t = ξ_t`. -/
theorem adfi_A_eq {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    adfA (centering (Fin T) *ᵥ fun t : Fin T => ξ t) = urSq T (demeanSeq T ξ) := by
  rw [adfm_center hT, adfi_mean_eq]
  simp only [adfA, urSq, demeanSeq, dotProduct, Fintype.card_fin, one_div, sq]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ξ k - lagMean T ξ) * (ξ k - lagMean T ξ)) T]

/-- `T⁻¹ Σ (L − L̄)(ε − ε̄) = T⁻¹ Σ ξ^μ_t ε_t`. -/
theorem adfi_B_eq {T : ℕ} (hT : 0 < T) (ξ e : ℕ → ℝ) :
    adfB (centering (Fin T) *ᵥ fun t : Fin T => ξ t) (centering (Fin T) *ᵥ fun t : Fin T => e t) =
      (1 / (T : ℝ)) * ∑ k ∈ range T, demeanSeq T ξ k * e k := by
  rw [adfm_center hT, adfm_center hT]
  simp only [adfB, dotProduct, Fintype.card_fin]
  rw [adfm_cov hT, adfi_mean_eq, adfi_mean_eq,
    Fin.sum_univ_eq_sum_range (fun k => ξ k * e k) T]
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  simp only [demeanSeq, lagMean, sub_mul, sum_sub_distrib, ← mul_sum, one_div]
  ring

/-- **Proposition 9.7** (Augmented Dickey–Fuller test of a unit root with intercept; Hayashi,
p. 595). Under the hypotheses of `prop_9_6` (so `y_t` may differ from the ARIMA(p, 1, 0) process
by any constant, through `y_0`), in the augmented autoregression with intercept (9.4.33):
* `T(ρ̂^μ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ DF^μ_ρ` (9.4.34);
* `t^μ ⇒ DF^μ_t` (9.4.35). -/
theorem prop_9_7 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {p : ℕ} (ζ : Fin p → ℝ) (hζ : ∑ j, ζ j < 1) {ψ : ℕ → ℝ}
    (hψ : IsOneSummable ψ) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin p, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    (hΓ : (Matrix.of fun j k : Fin p => ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P).det ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags p T (fun k => y k ω))
          (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) j))
        atTop dfRhoMuLimit (fun _ => P) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTD (oneCol (Fin T))
          (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
          (adfDep p T (fun k => y k ω))) atTop dfTMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  set ψ1 := psiOne ψ with hψ1
  have hψa := bn_abs_summable hψ
  have hψψ : ψ1 * (1 - ∑ j, ζ j) = 1 := eq_9_4_18_general ζ hψa h0 hrec
  have hd : 0 < 1 - ∑ j, ζ j := by linarith
  have hψpos : 0 < ψ1 := by
    have : 0 < ψ1 * (1 - ∑ j, ζ j) := by rw [hψψ]; exact one_pos
    exact (pos_iff_pos_of_mul_pos this).2 hd
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  -- the raw design
  set Z : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => adfLags p T (fun k => y k ω)
    with hZ
  set L : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfLevel p T (fun k => y k ω) with hL
  set E : (T : ℕ) → Ω → Fin T → ℝ := fun T ω t => ε (((t : ℕ) + p + 1 : ℕ) : ℤ) ω with hE
  set Y : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => adfDep p T (fun k => y k ω) with hYdef
  have hZm : ∀ T, Measurable (Z T) := fun T =>
    Measurable.of_eval_matrix _ fun t j => (hym _).sub (hym _)
  have hLm : ∀ T, Measurable (L T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hEm : ∀ T, Measurable (E T) := fun T => measurable_pi_iff.2 fun t => hε _
  have hYm : ∀ T, Measurable (Y T) := fun T => measurable_pi_iff.2 fun t => hym _
  have hdy : ∀ k ω, y (k + 1) ω - y k ω = asFilt ψ ε ((k : ℤ) + 1) ω := fun k ω => by
    rw [hy (k + 1), hy k, sum_range_succ]; ring
  have hZu : ∀ (T : ℕ) ω (t : Fin T) (j : Fin p),
      Z T ω t j = asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω := by
    intro T ω t j
    simp only [hZ, adfLags, Matrix.of_apply]
    rw [hdy]
    congr 1
    have := adfLag_add j
    push_cast
    omega
  -- the demeaned design
  set Zt : (T : ℕ) → Ω → Matrix (Fin T) (Fin p) ℝ := fun T ω => centering (Fin T) * Z T ω
    with hZt
  set Lt : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => centering (Fin T) *ᵥ L T ω with hLt
  set Et : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => centering (Fin T) *ᵥ E T ω with hEt
  have hZtm : ∀ T, Measurable (Zt T) := fun T =>
    (continuous_const.matrix_mul continuous_id).measurable.comp (hZm T)
  have hLtm : ∀ T, Measurable (Lt T) := fun T =>
    (continuous_const.matrix_mulVec continuous_id).measurable.comp (hLm T)
  have hEtm : ∀ T, Measurable (Et T) := fun T =>
    (continuous_const.matrix_mulVec continuous_id).measurable.comp (hEm T)
  -- the raw stationary blocks (as in `prop_9_6`)
  set Γ : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j k : Fin p => ∫ ω,
    asFilt ψ ε (-((j : ℕ) : ℤ)) ω * asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P with hΓdef
  have hGraw : ∀ j k, TendstoInMeasure P (fun T ω => adfG (Z T ω) j k) atTop (fun _ => Γ j k) := by
    intro j k
    refine (adfc_lln_uu hε hind hid hwn hψa j k p).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [adfG, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.card_fin, hZu]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (((t + p : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ω) T]
  have hvraw : ∀ j, TendstoInMeasure P (fun T ω => adfM (Z T ω) (E T ω) j) atTop
      (fun _ => 0) := by
    intro j
    refine (adfc_lln_ue hε hind hid hwn hψa j (p + 1)).congr_left
      fun T => ae_of_all _ fun ω => ?_
    simp only [adfM, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, Fintype.card_fin, hZu, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => asFilt ψ ε (((t + p : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    congr 2
    push_cast
    ring
  have hqraw : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (E T ω ⬝ᵥ E T ω)) atTop
      (fun _ => σ2) := by
    refine (adfc_lln_ee hε hind hid hwn (p + 1)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [dotProduct, hE]
    rw [Fin.sum_univ_eq_sum_range (fun t => ε ((t + p + 1 : ℕ) : ℤ) ω *
      ε ((t + p + 1 : ℕ) : ℤ) ω) T]
    congr 1
    exact sum_congr rfl fun t _ => by rw [sq, ← add_assoc]
  -- the sample means
  obtain ⟨_, _, -, -, -, -, -, -, heLLN, -⟩ := adfc_bn hε hind hid hwn hσ hψ hy0 hy p
  have hEbar : TendstoInMeasure P (fun T ω => adfmMean (E T ω)) atTop (fun _ => 0) := by
    refine heLLN.congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hE]
    rw [adfi_mean_eq T (fun k => ε ((k + p + 1 : ℕ) : ℤ) ω), lagMean, one_div]
  have hendO : ∀ j : Fin p, IsOpOne P (fun (T : ℕ) ω =>
      (√(T : ℝ))⁻¹ * (y (T + adfLag j) ω - y (adfLag j) ω)) := fun j =>
    adfc_isOpOne_congr (fun T ω => by ring) (adfc_isOpOne_sub
      (adfc_endpoint hε hind hid hwn hσ hψ hy0 hy (adfLag j))
      (stochorder_isOpOne_of_isop (stochorder_isop_mul_isOpOne
        (modes_tendstoInMeasure_of_tendsto_const adfb_tendsto_inv_sqrt)
        (adfb_isOpOne_fixed (hym (adfLag j))))))
  have hinv : ∀ T : ℕ, (T : ℝ)⁻¹ = (√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹ := fun T => by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  have hzbar : ∀ j : Fin p, TendstoInMeasure P (fun T ω => adfmMean (fun s => Z T ω s j)) atTop
      (fun _ => 0) := fun j => by
    refine (stochorder_isop_mul_isOpOne (modes_tendstoInMeasure_of_tendsto_const
      adfb_tendsto_inv_sqrt) (hendO j)).congr_left fun T => ae_of_all _ fun ω => ?_
    simp only [hZ, adfi_zbar, hinv T]
    ring
  have hLbarO : IsOpOne P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * adfmMean (L T ω)) := by
    refine adfc_isOpOne_congr (fun T ω => ?_) (adfc_level_mean hε hind hid hwn hσ hψ hy0 hy p)
    change (√(T : ℝ))⁻¹ * adfmMean (fun t : Fin T => y (t + p) ω) = _
    rw [adfi_mean_eq T (fun k => y (k + p) ω), lagMean, one_div]
  -- the hypotheses of `adf_limit` for the demeaned design
  have hAB : TendstoInDistribution (fun T ω => (adfA (Lt T ω), adfB (Lt T ω) (Et T ω))) atTop
      (fun f => (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)),
        ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1))))
      (fun _ => P) wienerMeasure := by
    refine p92_congr_eventually (adfm_joint hε hind hid hwn hσ hψ hy0 hy p)
      (fun T => (((by unfold adfA; fun_prop : Continuous fun l : Fin T → ℝ =>
        adfA l).measurable.comp
        (hLtm T)).prodMk ((by unfold adfB; fun_prop :
          Continuous fun q : (Fin T → ℝ) × (Fin T → ℝ) => adfB q.1 q.2).measurable.comp
          ((hLtm T).prodMk (hEtm T)))).aemeasurable) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    funext ω
    refine Prod.ext ?_ ?_
    · exact (adfi_A_eq hT (fun k => y (k + p) ω)).symm
    · exact (adfi_B_eq hT (fun k => y (k + p) ω) (fun k => ε ((k + p + 1 : ℕ) : ℤ) ω)).symm
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f)) := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
        wSqInt (demeanPath f) ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
    filter_upwards [hne] with f hf
    have := lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one
      fun r _ => sq_nonneg (pathExt (demeanPath f) r)) (Ne.symm hf)
    positivity
  have hm : ∀ j, IsOpOne P (fun T ω => adfM (Zt T ω) (Lt T ω) j) := by
    intro j
    refine adfm_isOpOne_congr_eventually (Y := fun (T : ℕ) ω => adfM (Z T ω) (L T ω) j -
      ((√(T : ℝ))⁻¹ * (y (T + adfLag j) ω - y (adfLag j) ω)) *
        ((√(T : ℝ))⁻¹ * adfmMean (L T ω))) ?_
      (adfc_isOpOne_sub (adfc_m_isOpOne hε hind hid hwn hσ hψ hy0 hy j)
        (stochorder_isOpOne_mul (hendO j) hLbarO))
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt, hLt]
    rw [adfi_M_center hT, hZ, adfi_zbar, hinv T]
    ring
  have hG : PlimMat P (fun T ω => adfG (Zt T ω)) Γ := by
    intro j k
    have h := (theorem_6_6_pair (hGraw j k) (cmt_plim_mul (hzbar j) (hzbar k))
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => Γ j k) (Eventually.of_forall fun _ => by
        change Γ j k - 0 * 0 = Γ j k; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt]
    rw [adfi_G_center hT]
  have hv : ∀ j, TendstoInMeasure P (fun T ω => adfM (Zt T ω) (Et T ω) j) atTop
      (fun _ => 0) := by
    intro j
    have h := (theorem_6_6_pair (hvraw j) (cmt_plim_mul (hzbar j) hEbar)
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => by
        change (0 : ℝ) - 0 * 0 = 0; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hZt, hEt]
    rw [adfi_M_center hT]
  have hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (Et T ω ⬝ᵥ Et T ω)) atTop
      (fun _ => σ2) := by
    have h := (theorem_6_6_pair hqraw (cmt_plim_mul hEbar hEbar)
      (g := fun q : ℝ × ℝ => q.1 - q.2)
      (continuous_fst.sub continuous_snd).continuousAt).congr_right
      (g' := fun _ => σ2) (Eventually.of_forall fun _ => by
        change σ2 - 0 * 0 = σ2; ring)
    refine adfm_plim_congr_eventually ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT ω
    simp only [hEt]
    rw [adfi_q_center hT]
  obtain ⟨-, -, -, ht, hadf⟩ := adf_limit hZtm hLtm hEtm ζ hAB hA hm hΓ hG hv hσ hq
  -- back to the data: `M₁ Y = L̃ + Z̃ ζ + ε̃` almost surely
  have hYeq : ∀ᵐ ω ∂P, ∀ T, Lt T ω + Zt T ω *ᵥ ζ + Et T ω = centering (Fin T) *ᵥ Y T ω := by
    filter_upwards [adfc_ar_ae hε hind hid hwn ζ hψa h0 hrec] with ω hω T
    rw [show Y T ω = L T ω + Z T ω *ᵥ ζ + E T ω from adfc_reg_eq ζ ω (fun t => hy t ω) hω T,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hDT : ∀ T : ℕ, 0 < T → ((oneCol (Fin T))ᵀ * oneCol (Fin T)).det ≠ 0 := fun T hT => by
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    exact (fwl_oneCol_gram (n := Fin T)).2
  have hmeasD := fun T : ℕ => adfi_measurable (oneCol (Fin T)) (hZm T) (hLm T) (hYm T)
  have hW' : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      0 < wSqInt (demeanPath f) := by
    have hne : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
        wSqInt (demeanPath f) ≠ 0 := by
      rw [ae_iff]
      simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
    filter_upwards [hne] with f hf
    exact lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one
      fun r _ => sq_nonneg (pathExt (demeanPath f) r)) (Ne.symm hf)
  refine ⟨?_, ?_⟩
  · have hρmu : TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoHat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω) - 1) /
        (1 - ∑ j, adfZetaHat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω) j)) atTop
        (fun f => ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
          (ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))) / (1 - ∑ j, ζ j))
        (fun _ => P) wienerMeasure :=
      (hadf hζ.ne).congr (fun T => by filter_upwards [hYeq] with ω hω; simp only [hω T])
        (ae_of_all _ fun _ => rfl)
    refine p92_congr_eventually (hρmu.congr (fun _ => ae_of_all _ fun _ => rfl) ?_)
      (fun T => ((measurable_const.mul (((hmeasD T).1 _).sub_const 1)).div
        (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
          (hmeasD T).1 _))).aemeasurable) ?_
    · filter_upwards [hW'] with f hf
      simp only [dfRhoMuLimit]
      have hψ0 : ψ1 ≠ 0 := hψpos.ne'
      have hd0 : 1 - ∑ j, ζ j ≠ 0 := hd.ne'
      have hσ0 : σ2 ≠ 0 := hσ.ne'
      have hψd : ψ1 = 1 / (1 - ∑ j, ζ j) := by field_simp; linarith [hψψ]
      rw [hψd]
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with T hT
      funext ω
      obtain ⟨hc, -⟩ := adfd_coef_eq (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) (hDT T hT)
      change _ = (T : ℝ) * (adfRhoD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) j)
      simp only [adfRhoD, adfZetaD, hc]
      rfl
  · have htmu : TendstoInDistribution (fun (T : ℕ) ω =>
        adfTStat (Zt T ω) (Lt T ω) (centering (Fin T) *ᵥ Y T ω)) atTop
        (fun f => ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
          (√σ2 * √(ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))))) (fun _ => P) wienerMeasure :=
      ht.congr (fun T => by filter_upwards [hYeq] with ω hω; simp only [hω T])
        (ae_of_all _ fun _ => rfl)
    set cT : ℕ → ℝ := fun T => √(((T : ℝ) - (p + 1) - 1) / ((T : ℝ) - (p + 1))) with hcT
    have hc1 : Tendsto cT atTop (𝓝 1) := by
      have h1 : Tendsto (fun T : ℕ => (T : ℝ) - (p + 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun T : ℕ => 1 - 1 / ((T : ℝ) - (p + 1))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
      rw [sub_zero] at h2
      have h3 := (Real.continuous_sqrt.tendsto 1).comp h2
      rw [Real.sqrt_one] at h3
      refine h3.congr' ?_
      filter_upwards [h1.eventually_gt_atTop 0] with T hT
      simp only [hcT, Function.comp_apply]
      congr 1
      field_simp
    have hprod := (htmu.prodMk_of_tendstoInMeasure_const _ _ _
      (modes_tendstoInMeasure_of_tendsto_const (P := P) hc1)
      fun _ => aemeasurable_const).continuous_comp (g := fun q : ℝ × ℝ => q.1 * q.2)
      (by fun_prop)
    refine p92_congr_eventually (hprod.congr (fun _ => ae_of_all _ fun _ => rfl) ?_)
      (fun T => ((((hmeasD T).1 _).sub_const 1).div
        ((Real.continuous_sqrt.measurable.comp (hmeasD T).2.1).mul
          (Real.continuous_sqrt.measurable.comp (hmeasD T).2.2))).aemeasurable) ?_
    · filter_upwards [hW'] with f hf
      simp only [Function.comp_apply, mul_one, dfTMuLimit]
      have hsq : √(ψ1 ^ 2 * (σ2 * wSqInt (demeanPath f))) =
          ψ1 * (√σ2 * √(wSqInt (demeanPath f))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hψpos.le, Real.sqrt_mul hσ.le]
      rw [hsq]
      have hs0 : 0 < √σ2 := Real.sqrt_pos.2 hσ
      have hw0 : 0 < √(wSqInt (demeanPath f)) := Real.sqrt_pos.2 hf
      have hσs : σ2 = √σ2 * √σ2 := (Real.mul_self_sqrt hσ.le).symm
      calc ψ1 * (σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
            (√σ2 * (ψ1 * (√σ2 * √(wSqInt (demeanPath f)))))
          = ψ1 * (√σ2 * √σ2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) /
            (√σ2 * (ψ1 * (√σ2 * √(wSqInt (demeanPath f))))) := by rw [← hσs]
        _ = _ := by field_simp
    · filter_upwards [eventually_gt_atTop (p + 2)] with T hT
      funext ω
      have hT1 : 0 < T := by omega
      have h := adfd_t_eq (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω) (hDT T hT1)
        (by simp only [Fintype.card_fin, Fintype.card_unique]; omega)
      simp only [Fintype.card_fin, Fintype.card_unique, Nat.cast_one] at h
      change _ = adfTD (oneCol (Fin T)) (Z T ω) (L T ω) (Y T ω)
      rw [h]
      rfl
/-- Hayashi, **Analytical Exercise 5** (p. 610): for `p = 1`, in the regression
`y_t = α* + ρ y_{t−1} + ζ_1 Δy_{t−1} + ε_t`, `T(ρ̂^μ − 1)/(1 − ζ̂_1) ⇒ DF^μ_ρ` (the case `p = 1` of
Proposition 9.7, proved through the hint's Frisch–Waugh route). -/
theorem exercise_9_5 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (ζ : Fin 1 → ℝ) (hζ : ∑ j, ζ j < 1) {ψ : ℕ → ℝ}
    (hψ : IsOneSummable ψ) (h0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k + 1) = ∑ j : Fin 1, if (j : ℕ) ≤ k then ζ j * ψ (k - j) else 0)
    (hΓ : (Matrix.of fun j k : Fin 1 => ∫ ω, asFilt ψ ε (-((j : ℕ) : ℤ)) ω *
      asFilt ψ ε (-((k : ℕ) : ℤ)) ω ∂P).det ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags 1 T (fun k => y k ω)) (adfLevel 1 T (fun k => y k ω))
          (adfDep 1 T (fun k => y k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags 1 T (fun k => y k ω))
          (adfLevel 1 T (fun k => y k ω)) (adfDep 1 T (fun k => y k ω)) j))
        atTop dfRhoMuLimit (fun _ => P) wienerMeasure :=
  (prop_9_7 hε hind hid hwn hσ ζ hζ hψ h0 hrec hΓ hy0 hy).1

/-- Proposition 9.7 for the ARIMA(1,1,0) instance (`adf_instance`): the ADF `ρ^μ` and `t^μ`
statistics converge to `DF^μ_ρ`, `DF^μ_t`. -/
theorem prop_9_7_arima110 [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {ζ0 : ℝ} (hζ0 : |ζ0| < 1) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) *
        (adfRhoD (oneCol (Fin T)) (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) - 1) /
        (1 - ∑ j, adfZetaD (oneCol (Fin T)) (adfLags 1 T (fun k => adfGaussY ζ0 k ω))
          (adfLevel 1 T (fun k => adfGaussY ζ0 k ω)) (adfDep 1 T (fun k => adfGaussY ζ0 k ω)) j))
        atTop dfRhoMuLimit (fun _ => adfGaussP) wienerMeasure ∧
      TendstoInDistribution (fun (T : ℕ) ω => adfTD (oneCol (Fin T))
          (adfLags 1 T (fun k => adfGaussY ζ0 k ω)) (adfLevel 1 T (fun k => adfGaussY ζ0 k ω))
          (adfDep 1 T (fun k => adfGaussY ζ0 k ω))) atTop dfTMuLimit
        (fun _ => adfGaussP) wienerMeasure := by
  obtain ⟨hε, hind, hid, hwn, hσ, hζ, hψ, h0, hrec, hΓ, hy0, hy⟩ := adf_instance hζ0
  exact prop_9_7 hε hind hid hwn hσ (fun _ : Fin 1 => ζ0) hζ hψ h0 hrec hΓ hy0 hy

end Hayashi.UnitRoots

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Augmented Dickey–Fuller tests: review questions, Example 9.2, the trend regression's `(3, 3)`
element

Hayashi, *Econometrics*, §9.3–9.4, pp. 582, 589, 596, 600.

* **Review Question 9.4.4** (`review_9_4_4`): `{Δy_{t−1−j} ε_t}` is a strictly stationary,
  ergodic martingale difference sequence (with respect to the innovations' past), with mean zero;
  for the book's `j = 0` this is the hypothesis of the CLT (9.4.19).
* **Example 9.2** (`example_9_2_rho`): the ADF `ρ^μ` statistic on the printed inputs.
* **Analytical Exercise 6(b)**, the `Z_t` part (`exercise_9_6_b_t`): Phillips' `Z_t ⇒ DF_t`
  for a driftless I(1) process satisfying the FCLT, given consistent `λ̂ →p λ > 0`, `γ̂₀ →p γ₀`.
* The `(3, 3)` element of `(X'X)⁻¹` for the regression on `(1, t, y_{t−1})` is
  `1/Σ (y^τ_{t−1})²` (`adfx_trend_inv33`), the standard error used in the `t^τ` statistic
  (9.3.17)–(9.3.20) (Frisch–Waugh with deterministic regressors `(1, t)`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.MatrixAlgebra
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 9.4.4** (p. 600): for a linear process `Δy = ψ(L)ε` of i.i.d.
white noise, `g_t = Δy_{t−1−j} ε_t` is strictly stationary and ergodic and a martingale difference
sequence with respect to `ℱ_t = σ(ε_s, s ≤ t − 1)`, hence `E g_t = 0` (for `j = 0` the book's
`Δy_{t−1} ε_t`). -/
theorem review_9_4_4 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) :
    IsStrictlyStationary P (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      IsErgodicProc P (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      IsMDS P (gordinFiltration ε hε) (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      ∀ n : ℕ, ∫ ω, asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω ∂P = 0 := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  set φ : (ℕ → ℝ) → ℝ := fun z => (∑' i, ψ i * z (i + (j + 1))) * z 0 with hφ_def
  have hφ : Measurable φ := (adfc_measurable_coeffShift ψ (j + 1)).mul (measurable_pi_apply 0)
  obtain ⟨hst', herg'⟩ := theorem_14_5 hε hst herg hφ
  have hWm : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath ε ω) t) := fun t =>
    hφ.comp (measurable_pi_iff.2 fun i => hε _)
  have e : (fun (n : ℕ) ω => φ (pastPath (procPath ε ω) n)) =
      fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω := by
    funext n ω
    simp only [hφ_def]
    rw [← adfc_asFilt_past]
    simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
    congr 2
    push_cast
    ring
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have hmds : IsMDS P (gordinFiltration ε hε)
      (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) := by
    refine mds_of_indep_mul (h := fun (n : ℕ) => asFilt ψ ε ((n : ℤ) - 1 - j))
      (ε := fun (n : ℕ) => ε n) (fun k => ?_) (fun k => ?_)
      (fun k => (hwn.1.1 _).integrable one_le_two) (fun k => (hL _).integrable_mul (hwn.1.1 _))
      (fun k => gar_indep_past hε hind (by omega)) (fun k => hwn.2.1 _)
    · have hm := (gar_measurable_info ψ ε ((k : ℤ) - 1 - j)).mono
        (gordin_info_mono ε (show (k : ℤ) - 1 - j ≤ (k : ℤ) - 1 by omega)) le_rfl
      exact hm.stronglyMeasurable
    · have hm : Measurable[gordinInfo ε (k : ℤ)] fun ω => pastPath (procPath ε ω) k 0 :=
        (measurable_pi_apply 0).comp (comap_measurable (fun ω => pastPath (procPath ε ω) (k : ℤ)))
      have e0 : (fun ω => pastPath (procPath ε ω) (k : ℤ) 0) = ε k := by
        funext ω; simp [pastPath]
      rw [e0] at hm
      have : gordinInfo ε (k : ℤ) = gordinFiltration ε hε (k + 1) := by
        change gordinInfo ε (k : ℤ) = gordinInfo ε (((k + 1 : ℕ) : ℤ) - 1)
        congr 1
        push_cast
        ring
      rw [this] at hm
      exact hm.stronglyMeasurable
  refine ⟨?_, ?_, hmds, fun n => mds_integral_eq_zero hmds n⟩
  · rw [← e]; exact stat_restrict hWm hst'
  · rw [← e]; exact erg_restrict herg'

/-- Hayashi, **Example 9.2** (p. 596): on the printed inputs the ADF `ρ^μ` statistic is
`221 × (0.97705 − 1)/(1 + 0.20) = −4.226625` (printed `−4.22`; corrections 18). -/
theorem example_9_2_rho : (221 : ℝ) * (0.97705 - 1) / (1 + 0.20) = -4.226625 := by norm_num

/-- Hayashi, **Example 9.2** (p. 596): the `t^μ` statistic `(0.97705 − 1)/0.0162 ≈ −1.42`
(`−1.4166…` on the printed inputs). -/
theorem example_9_2_t : -1.42 < ((0.97705 : ℝ) - 1) / 0.0162 ∧
    ((0.97705 : ℝ) - 1) / 0.0162 < -1.41 := by
  constructor <;> norm_num

/-- The deterministic regressors `(1, t)`, `t = 0, …, T − 1`. -/
noncomputable def adfxTrendD (T : ℕ) : Matrix (Fin T) (Fin 2) ℝ :=
  Matrix.of fun t i => if i = 0 then 1 else (t : ℝ)

/-- `(1, t)` has full column rank for `T ≥ 2`. -/
theorem adfx_trendD_det {T : ℕ} (hT : 2 ≤ T) :
    ((adfxTrendD T)ᵀ * adfxTrendD T).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  have h0 := congrFun hd ⟨0, by omega⟩
  have h1 := congrFun hd ⟨1, by omega⟩
  simp [adfxTrendD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, Pi.zero_apply]; linarith

/-- Detrending is the annihilator of `(1, t)`: `M_{(1,t)} y = y^τ`. -/
theorem adfx_ann_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    annMat (adfxTrendD T) *ᵥ (fun t : Fin T => y t) = fun t : Fin T => detrendSeq T y t := by
  set c : Fin 2 → ℝ := ![trendIntercept T y, trendSlope T y] with hc
  have hDc : ∀ t : Fin T, (adfxTrendD T *ᵥ c) t = trendIntercept T y + trendSlope T y * t := by
    intro t
    simp [adfxTrendD, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
    ring
  have hres : (fun t : Fin T => y t) - adfxTrendD T *ᵥ c = fun t : Fin T => detrendSeq T y t := by
    funext t
    simp only [Pi.sub_apply, hDc, detrendSeq]
    ring
  have hne : (adfxTrendD T)ᵀ *ᵥ ((fun t : Fin T => y t) - adfxTrendD T *ᵥ c) = 0 := by
    rw [hres]
    funext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adfxTrendD, Matrix.of_apply]
      simp only [Fin.zero_eta, ↓reduceIte, one_mul, Pi.zero_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k => detrendSeq T y k) T]
      exact detrend_normal_one hT y
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adfxTrendD, Matrix.of_apply]
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Pi.zero_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * detrendSeq T y k) T]
      exact detrend_normal_t hT y
  have hcoef := alg_normal_eq_unique' _ (adfx_trendD_det hT) _ hne
  rw [← (alg_resid_eq_ann _ _).1, olsResid, ← hcoef, hres]

/-- The `(3, 3)` element of `(X'X)⁻¹` for the regression of `y_t` on `(1, t − 1, y_{t−1})`
(Hayashi, (9.3.17)–(9.3.20), p. 582, and Analytical Exercise 3): it is `1/Σ (y^τ_{t−1})²`, so the
`t^τ`-value is `(ρ̂^τ − 1)/(s/√Σ (y^τ_{t−1})²)` (`dfTTau`). -/
theorem adfx_trend_inv33 {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    (((adfDesignD (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t))ᵀ *
      adfDesignD (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t))⁻¹)
        (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) =
      1 / ∑ k ∈ range T, detrendSeq T y k ^ 2 := by
  have hD := adfx_trendD_det hT
  rw [(adfd_coef_eq (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t) 0 hD).2,
    adfx_ann_trend hT, Matrix.mul_zero]
  set v : Fin T → ℝ := fun t : Fin T => detrendSeq T y t with hv
  have hsum : v ⬝ᵥ v = ∑ k ∈ range T, detrendSeq T y k ^ 2 := by
    simp only [hv, dotProduct, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun k => detrendSeq T y k ^ 2) T
  have hT0 : 0 < Fintype.card (Fin T) := by simp; omega
  have hG : (adfG (0 : Matrix (Fin T) (Fin 0) ℝ)).det ≠ 0 := by simp
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTr : (T : ℝ) ≠ 0 := by positivity
  by_cases h0 : ∑ k ∈ range T, detrendSeq T y k ^ 2 = 0
  · rw [h0, div_zero]
    have hX : ((adfDesign (0 : Matrix (Fin T) (Fin 0) ℝ) v)ᵀ *
        adfDesign (0 : Matrix (Fin T) (Fin 0) ℝ) v).det = 0 := by
      have hv0 : v = 0 := by
        have : v ⬝ᵥ v = 0 := by rw [hsum, h0]
        exact dotProduct_self_eq_zero.1 this
      rw [hv0]
      simp [adfDesign]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hX]; exact not_isUnit_zero)]
    rfl
  · have hDen : adfDen (0 : Matrix (Fin T) (Fin 0) ℝ) v ≠ 0 := by
      simp only [adfDen, adfA, Fintype.card_fin]
      have : (adfM (0 : Matrix (Fin T) (Fin 0) ℝ) v ⬝ᵥ
          ((adfG (0 : Matrix (Fin T) (Fin 0) ℝ))⁻¹ *ᵥ adfM 0 v)) = 0 := by
        simp [dotProduct]
      rw [this, mul_zero, sub_zero, hsum]
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hTr)) h0
    have h4 := (adf_ols_null (0 : Matrix (Fin T) (Fin 0) ℝ) v 0 0 hT0 hG hDen).2.2.2.1
    rw [h4]
    simp only [adfDen, adfA, Fintype.card_fin]
    have : (adfM (0 : Matrix (Fin T) (Fin 0) ℝ) v ⬝ᵥ
        ((adfG (0 : Matrix (Fin T) (Fin 0) ℝ))⁻¹ *ᵥ adfM 0 v)) = 0 := by
      simp [dotProduct]
    rw [this, mul_zero, sub_zero, hsum]
    field_simp

/-- Hayashi, **(9.4.19)**, p. 589, for any lag `j` (the book's `j = 0`): the second element of
`c_T`, `T^{−1/2} Σ_t Δy_{t−1−j} ε_t`, converges in distribution to `N(0, γ₀ σ²)`,
`γ₀ = E(Δy_t)²`, `σ² = E ε_t²` (the ergodic stationary martingale-difference CLT, F5's
`mdsclt_scalar`, applied to Review Question 9.4.4). -/
theorem eq_9_4_19 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Zl : Ω' → ℝ}
    (hZ : HasLaw Zl (gaussianReal 0 ((∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) *
      ∫ ω, ε 0 ω ^ 2 ∂P).toNNReal) Q) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ k ∈ range n, asFilt ψ ε ((k : ℤ) - 1 - j) ω * ε k ω) atTop Zl (fun _ => P) Q := by
  obtain ⟨hst, herg, hmds, -⟩ := review_9_4_4 hε hind hid hwn hψ j
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  obtain ⟨hst0, herg0⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst0 herg0 hint hψ).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set s : ℤ := ((0 : ℕ) : ℤ) - 1 - j with hs
  -- `E g_0² = E u_s² E ε_0² = γ₀ σ²`
  have hI := gar_indep_past hε hind (r := 0) (s := -1) (by norm_num)
  have hle : MeasurableSpace.comap (asFilt ψ ε s) inferInstance ≤ gordinInfo ε (-1) :=
    ((gar_measurable_info ψ ε s).mono (gordin_info_mono ε (by omega)) le_rfl).comap_le
  have hind' : IndepFun (ε 0) (asFilt ψ ε s) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hI hle)
  have hsqm : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have hsq := (hind'.comp hsqm hsqm).symm
  have hvar : ∫ ω, (asFilt ψ ε s ω * ε 0 ω) ^ 2 ∂P =
      (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) * ∫ ω, ε 0 ω ^ 2 ∂P := by
    have e1 : (fun ω => (asFilt ψ ε s ω * ε 0 ω) ^ 2) =
        ((fun x : ℝ => x ^ 2) ∘ asFilt ψ ε s) * ((fun x : ℝ => x ^ 2) ∘ ε 0) := by
      funext ω; simp [mul_pow]
    rw [e1, hsq.integral_mul_eq_mul_integral
      (hsqm.comp (hum s)).aestronglyMeasurable (hsqm.comp (hε 0)).aestronglyMeasurable]
    have e2 : ∫ ω, ((fun x : ℝ => x ^ 2) ∘ asFilt ψ ε s) ω ∂P = ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P :=
      ((stat_identDistrib hum hust s).comp hsqm).integral_eq
    simp only [Function.comp_apply] at e2 ⊢
    rw [e2]
  have hg0 : MemLp (fun ω => asFilt ψ ε s ω * ε 0 ω) 2 P := by
    refine (memLp_two_iff_integrable_sq ((hum s).mul (hε 0)).aestronglyMeasurable).2 ?_
    have hi := hsq.integrable_mul ((hL s).integrable_sq) ((hwn.1.1 0).integrable_sq)
    refine hi.congr (ae_of_all _ fun ω => ?_)
    simp [mul_pow]
  have hZ' : HasLaw Zl (gaussianReal 0 (∫ ω, (fun ω => asFilt ψ ε ((0 : ℕ) - 1 - j) ω *
      ε ((0 : ℕ) : ℤ) ω) ω ^ 2 ∂P).toNNReal) Q := by
    have e : ∫ ω, (fun ω => asFilt ψ ε ((0 : ℕ) - 1 - j) ω * ε ((0 : ℕ) : ℤ) ω) ω ^ 2 ∂P =
        (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) * ∫ ω, ε 0 ω ^ 2 ∂P := by
      rw [← hvar]; rfl
    rw [e]; exact hZ
  exact mdsclt_scalar hmds hst herg hg0 hZ'

set_option maxHeartbeats 1000000 in
-- elaborating the `df_limit` instance through the moment map needs more heartbeats
/-- Hayashi, **Analytical Exercise 6(b)** (p. 611), `Z_t ⇒ DF_t`: for a driftless I(1) process
satisfying the FCLT (`λ > 0`, `γ₀ > 0`) and consistent estimators `λ̂ →p λ`, `γ̂₀ →p γ₀`,
Phillips' `Z_t = (s/λ̂) t − ½(T σ̂_ρ̂/(s λ̂))(λ̂² − γ̂₀)` converges to `DF_t`. -/
theorem exercise_9_6_b_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : 0 < lam) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) {l g0 : ℕ → Ω → ℝ} (hlm : ∀ T, Measurable (l T))
    (hg0m : ∀ T, Measurable (g0 T)) (hl : TendstoInMeasure P l atTop (fun _ => lam))
    (hg0 : TendstoInMeasure P g0 atTop (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω))
      atTop dfTLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2' : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hJ := hY.prodMk_of_tendstoInMeasure_const _ (fun T ω => (l T ω, g0 T ω)) _
    (theorem_6_6_pair (g := id) hl hg0 continuousAt_id)
    (fun T => ((hlm T).prodMk (hg0m T)).aemeasurable)
  have ha : Continuous fun w : DFSpace × (ℝ × ℝ) => (prop92Map w.1).1 :=
    continuous_fst.comp (continuous_prop92Map.comp continuous_fst)
  have hn : Continuous fun w : DFSpace × (ℝ × ℝ) =>
      (prop92Map w.1).2.1 - 1 / 2 * (w.2.1 ^ 2 - w.2.2) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_prop92Map.comp continuous_fst))).sub
      (continuous_const.mul (((continuous_fst.comp continuous_snd).pow 2).sub
        (continuous_snd.comp continuous_snd)))
  have hd : Continuous fun w : DFSpace × (ℝ × ℝ) => w.2.1 * √((prop92Map w.1).1) :=
    (continuous_fst.comp continuous_snd).mul (Real.continuous_sqrt.comp ha)
  have hm : ∀ T, Measurable fun ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω) := fun T => by
    have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
    have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
    have hρm : Measurable fun y : ℕ → ℝ => dfRho T y := h1.measurable.div h2.measurable
    have hs : Measurable fun y : ℕ → ℝ => dfS2 T y :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply _).sub (hρm.mul (measurable_pi_apply _))).pow_const 2)
    have hse : Measurable fun y : ℕ → ℝ => phSE T y :=
      (Real.continuous_sqrt.measurable.comp hs).div
        (Real.continuous_sqrt.measurable.comp h2.measurable)
    have hy := measurable_pi_iff.2 hξm
    unfold phZt
    exact (((Real.continuous_sqrt.measurable.comp (hs.comp hy)).div (hlm T)).mul
      ((df_measurable_t_stat T).comp hy)).sub
      ((measurable_const.mul ((measurable_const.mul (hse.comp hy)).div
        ((Real.continuous_sqrt.measurable.comp (hs.comp hy)).mul (hlm T)))).mul
        (((hlm T).pow_const 2).sub (hg0m T)))
  have hD := ex6_denominators hξm hlam.ne' hγ hF hq
  have hL := df_limit hJ (H := fun w => ((prop92Map w.1).2.1 - 1 / 2 * (w.2.1 ^ 2 - w.2.2)) /
      (w.2.1 * √((prop92Map w.1).1))) (hn.measurable.div hd.measurable) ?_ hD
    (fun T => (hm T).aemeasurable)
    (R := fun (T : ℕ) ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit, hf0, dfTLimit, id]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
    rcases eq_or_ne (√(wSqInt f)) 0 with hw | hw
    · simp [hw]
    · field_simp
      ring
  · refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    by_contra hne
    apply hf
    refine hn.continuousAt.div hd.continuousAt ?_
    simp only [prop92Map_limit, id]
    refine mul_ne_zero hlam.ne' ?_
    have hw0 : 0 ≤ wSqInt f := intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    exact (Real.sqrt_pos.2 (mul_pos (by positivity) (lt_of_le_of_ne hw0 (Ne.symm hne)))).ne'
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    have h1 : urSq T (fun k => ξ k ω) ≠ 0 := left_ne_zero_of_mul hω
    have h2 : dfS2 T (fun k => ξ k ω) ≠ 0 := right_ne_zero_of_mul hω
    have hs0 : √(dfS2 T (fun k => ξ k ω)) ≠ 0 := by
      intro h0
      apply h2
      rcases Real.sqrt_eq_zero'.1 h0 |>.lt_or_eq with hlt | heq
      · exfalso
        have : 0 ≤ dfS2 T (fun k => ξ k ω) := by
          unfold dfS2
          have hT1 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
            have : (2 : ℝ) ≤ T := by exact_mod_cast hT
            linarith
          exact mul_nonneg (one_div_nonneg.2 hT1) (sum_nonneg fun k _ => sq_nonneg _)
        linarith
      · exact heq
    rw [exercise_9_6_a_t (by omega) _ h1 h2, eq_9_3_7 (by omega) _ h1]
    change _ = ((prop92Map (baseStats T (fun k => ξ k ω / √(T : ℝ)),
      nuisStat T (incrSq T (fun k => ξ k ω)))).2.1 - 1 / 2 * (l T ω ^ 2 - g0 T ω)) /
      (l T ω * √((prop92Map (baseStats T (fun k => ξ k ω / √(T : ℝ)),
        nuisStat T (incrSq T (fun k => ξ k ω)))).1))
    rw [← prop92Stats_eq_map hT]
    simp only [prop92Stats]
    set c := urCross T (fun k => ξ k ω) (fun k => ξ k ω)
    set a := √(urSq T (fun k => ξ k ω))
    set r := √(dfS2 T (fun k => ξ k ω))
    have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hs0
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (c * (l T ω)⁻¹ * a⁻¹) * hr1

/-- Hayashi, **Review Question 9.3.5(b)** (p. 584), consistency of the DF `t` test against
zero-mean I(0) alternatives: for a strictly stationary ergodic `y` with `E y_0² > 0` and
`|E(y_1 y_0)| < E y_0²`, almost surely `s² → γ₀ − γ₁²/γ₀ > 0` (the hint's positive limit of `s`)
and `t → −∞`. -/
theorem review_9_3_5_b [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} (hym : ∀ t, Measurable (y t))
    (hst : IsStrictlyStationary P y) (herg : IsErgodicProc P y) (hL : MemLp (y 0) 2 P)
    (hpos : 0 < ∫ ω, y 0 ω ^ 2 ∂P) (hlt : ∫ ω, y 1 ω * y 0 ω ∂P < ∫ ω, y 0 ω ^ 2 ∂P)
    (hgt : -∫ ω, y 0 ω ^ 2 ∂P < ∫ ω, y 1 ω * y 0 ω ∂P) :
    0 < (∫ ω, y 0 ω ^ 2 ∂P) - (∫ ω, y 1 ω * y 0 ω ∂P) ^ 2 / ∫ ω, y 0 ω ^ 2 ∂P ∧
    ∀ᵐ ω ∂P, Tendsto (fun T => dfS2 T (fun k => y k ω)) atTop
        (𝓝 ((∫ ω, y 0 ω ^ 2 ∂P) - (∫ ω, y 1 ω * y 0 ω ∂P) ^ 2 / ∫ ω, y 0 ω ^ 2 ∂P)) ∧
      Tendsto (fun T => dfT T (fun k => y k ω)) atTop atBot := by
  set γ1 := ∫ ω, y 1 ω * y 0 ω ∂P with hγ1
  set γ0 := ∫ ω, y 0 ω ^ 2 ∂P with hγ0
  have hv : 0 < γ0 - γ1 ^ 2 / γ0 := by
    rw [sub_pos, div_lt_iff₀ hpos]
    nlinarith
  refine ⟨hv, ?_⟩
  have hL1 : MemLp (y 1) 2 P := (stat_identDistrib hym hst 1).memLp_iff.2 hL
  have hφ1 : Measurable fun x : ℕ → ℝ => x 1 * x 0 :=
    (measurable_pi_apply 1).mul (measurable_pi_apply 0)
  have hφ2 : Measurable fun x : ℕ → ℝ => x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
  have h1 := ergthm_path hym hst herg hφ1 (hL1.integrable_mul hL)
  have h2 := ergthm_path hym hst herg hφ2 hL.integrable_sq
  filter_upwards [h1, h2, review_9_3_5_a hym hst herg hL hpos hlt] with ω hω1 hω2 hρ
  have hA : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y (t + 1) ω * y t ω) atTop
      (𝓝 γ1) := by
    simpa only [procPath, tshift, add_zero, add_comm 1] using hω1
  have hB : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y t ω ^ 2) atTop (𝓝 γ0) := by
    simpa only [procPath, tshift, add_zero] using hω2
  have hB' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y (t + 1) ω ^ 2) atTop
      (𝓝 γ0) := by
    have := adfb_cesaro_shift (v := fun t => y t ω ^ 2) hB 1
    exact this
  have hTT : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) - 1)) atTop (𝓝 1) := by
    have h1' : Tendsto (fun T : ℕ => (T : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2' : Tendsto (fun T : ℕ => 1 + 1 / ((T : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1')
    rw [add_zero] at h2'
    refine h2'.congr' ?_
    filter_upwards [h1'.eventually_gt_atTop 0] with T hT
    field_simp
    ring
  set r := γ1 / γ0 with hr
  have hs2 : Tendsto (fun T => dfS2 T (fun k => y k ω)) atTop (𝓝 (γ0 - γ1 ^ 2 / γ0)) := by
    have hlim := hTT.mul ((hB'.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (hρ.1.mul hA))).add
      ((hρ.1.pow 2).mul hB))
    have e : 1 * (γ0 - 2 * (r * γ1) + r ^ 2 * γ0) = γ0 - γ1 ^ 2 / γ0 := by
      rw [hr]; field_simp; ring
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    have hT1 : (T : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < T := by exact_mod_cast hT
      linarith
    unfold dfS2
    set ρ := dfRho T (fun k => y k ω)
    have hexp : ∑ k ∈ range T, (y (k + 1) ω - ρ * y k ω) ^ 2 = ∑ k ∈ range T, y (k + 1) ω ^ 2 -
        2 * (ρ * ∑ k ∈ range T, y (k + 1) ω * y k ω) + ρ ^ 2 * ∑ k ∈ range T, y k ω ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    field_simp
  refine ⟨hs2, ?_⟩
  -- `t = √T · (ρ̂ − 1) √(T⁻¹Σy²)/s`
  have hx : Tendsto (fun T => (dfRho T (fun k => y k ω) - 1) *
      √((T : ℝ)⁻¹ * ∑ t ∈ range T, y t ω ^ 2) / √(dfS2 T (fun k => y k ω))) atTop
      (𝓝 ((r - 1) * √γ0 / √(γ0 - γ1 ^ 2 / γ0))) :=
    ((hρ.1.sub_const 1).mul ((Real.continuous_sqrt.tendsto _).comp hB)).div
      ((Real.continuous_sqrt.tendsto _).comp hs2) (Real.sqrt_pos.2 hv).ne'
  have hneg : (r - 1) * √γ0 / √(γ0 - γ1 ^ 2 / γ0) < 0 := by
    have hr1 : r - 1 < 0 := by
      rw [hr, div_sub_one hpos.ne']; exact div_neg_of_neg_of_pos (by linarith) hpos
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr1 (Real.sqrt_pos.2 hpos))
      (Real.sqrt_pos.2 hv)
  refine (rq_sqrt_mul_atBot hneg hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  unfold dfT
  have e : √(∑ k ∈ range T, y k ω ^ 2) = √(T : ℝ) * √((T : ℝ)⁻¹ * ∑ t ∈ range T, y t ω ^ 2) := by
    rw [← Real.sqrt_mul hTp.le]
    congr 1
    field_simp
  rw [e]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end Hayashi.UnitRoots

set_option linter.style.longLine false
#print axioms Hayashi.UnitRoots.pathExt
#print axioms Hayashi.UnitRoots.pathExt_coe
#print axioms Hayashi.UnitRoots.continuous_pathExt_uncurry
#print axioms Hayashi.UnitRoots.continuous_pathExt
#print axioms Hayashi.UnitRoots.abs_pathExt_le
#print axioms Hayashi.UnitRoots.pathExt_sub
#print axioms Hayashi.UnitRoots.pathExt_smul
#print axioms Hayashi.UnitRoots.wInt
#print axioms Hayashi.UnitRoots.wLinInt
#print axioms Hayashi.UnitRoots.wSqInt
#print axioms Hayashi.UnitRoots.continuous_wInt
#print axioms Hayashi.UnitRoots.continuous_wLinInt
#print axioms Hayashi.UnitRoots.continuous_wSqInt
#print axioms Hayashi.UnitRoots.wiener_integral_lin
#print axioms Hayashi.UnitRoots.wiener_integral_r_lin
#print axioms Hayashi.UnitRoots.wiener_integral_sq
#print axioms Hayashi.UnitRoots.idPath
#print axioms Hayashi.UnitRoots.pathExt_idPath
#print axioms Hayashi.UnitRoots.demeanPath
#print axioms Hayashi.UnitRoots.detrendA
#print axioms Hayashi.UnitRoots.detrendD
#print axioms Hayashi.UnitRoots.detrendPath
#print axioms Hayashi.UnitRoots.detrendA_eq
#print axioms Hayashi.UnitRoots.detrendD_eq
#print axioms Hayashi.UnitRoots.pathExt_demeanPath
#print axioms Hayashi.UnitRoots.pathExt_detrendPath
#print axioms Hayashi.UnitRoots.wiener_integral_congr
#print axioms Hayashi.UnitRoots.wInt_demeanPath
#print axioms Hayashi.UnitRoots.wSqInt_demeanPath
#print axioms Hayashi.UnitRoots.wInt_detrendPath
#print axioms Hayashi.UnitRoots.wLinInt_detrendPath
#print axioms Hayashi.UnitRoots.wSqInt_detrendPath
#print axioms Hayashi.UnitRoots.wInt_eq_detrendA_add
#print axioms Hayashi.UnitRoots.demeanPath_apply
#print axioms Hayashi.UnitRoots.detrendPath_apply
#print axioms Hayashi.UnitRoots.def_9_3_zero
#print axioms Hayashi.UnitRoots.def_9_3_increment
#print axioms Hayashi.UnitRoots.def_9_3_one
#print axioms Hayashi.UnitRoots.def_9_3_continuous
#print axioms Hayashi.UnitRoots.wienerMeasure_eval_one_eq_zero
#print axioms Hayashi.UnitRoots.wiener_eq_zero_of_integral_sq
#print axioms Hayashi.UnitRoots.wienerMeasure_wSqInt_eq_zero
#print axioms Hayashi.UnitRoots.wienerMeasure_wSqInt_demeanPath_eq_zero
#print axioms Hayashi.UnitRoots.wienerMeasure_map_half_sub
#print axioms Hayashi.UnitRoots.wienerMeasure_wSqInt_detrendPath_eq_zero
#print axioms Hayashi.UnitRoots.psum_riemann_bound
#print axioms Hayashi.UnitRoots.psum_polygonal_near
#print axioms Hayashi.UnitRoots.psum_abs_le_norm
#print axioms Hayashi.UnitRoots.psum_wInt_sub
#print axioms Hayashi.UnitRoots.psum_wLinInt_sub
#print axioms Hayashi.UnitRoots.psum_wSqInt_sub
#print axioms Hayashi.UnitRoots.psum_sum_abs_sq_le
#print axioms Hayashi.UnitRoots.fclt_iid
#print axioms Hayashi.UnitRoots.psum_abs_add_le_maxNorm
#print axioms Hayashi.UnitRoots.fclt_I1
#print axioms Hayashi.UnitRoots.urSq
#print axioms Hayashi.UnitRoots.urCross
#print axioms Hayashi.UnitRoots.incrSq
#print axioms Hayashi.UnitRoots.lagMean
#print axioms Hayashi.UnitRoots.demeanSeq
#print axioms Hayashi.UnitRoots.trendSlope
#print axioms Hayashi.UnitRoots.trendIntercept
#print axioms Hayashi.UnitRoots.detrendSeq
#print axioms Hayashi.UnitRoots.smom_sum_id
#print axioms Hayashi.UnitRoots.smom_sum_sq
#print axioms Hayashi.UnitRoots.smom_sum_diff
#print axioms Hayashi.UnitRoots.smom_sum_mul_diff
#print axioms Hayashi.UnitRoots.smom_sum_diff_mul
#print axioms Hayashi.UnitRoots.smom_urCross_eq
#print axioms Hayashi.UnitRoots.detrend_normal_one
#print axioms Hayashi.UnitRoots.detrend_normal_t
#print axioms Hayashi.UnitRoots.demeanSeq_add_const
#print axioms Hayashi.UnitRoots.detrendSeq_add_trend
#print axioms Hayashi.UnitRoots.prop92Stats
#print axioms Hayashi.UnitRoots.prop92Limit
#print axioms Hayashi.UnitRoots.baseStats
#print axioms Hayashi.UnitRoots.pathStats
#print axioms Hayashi.UnitRoots.nuisStat
#print axioms Hayashi.UnitRoots.nuisLimit
#print axioms Hayashi.UnitRoots.p92b
#print axioms Hayashi.UnitRoots.p92dh
#print axioms Hayashi.UnitRoots.p92ah
#print axioms Hayashi.UnitRoots.prop92Map
#print axioms Hayashi.UnitRoots.continuous_prop92Map
#print axioms Hayashi.UnitRoots.continuous_pathStats
#print axioms Hayashi.UnitRoots.p92_sum_sq_trend
#print axioms Hayashi.UnitRoots.p92_sum_cross_trend
#print axioms Hayashi.UnitRoots.prop92Stats_eq_map
#print axioms Hayashi.UnitRoots.wInt_smul
#print axioms Hayashi.UnitRoots.wLinInt_smul
#print axioms Hayashi.UnitRoots.wSqInt_smul
#print axioms Hayashi.UnitRoots.prop92Map_limit
#print axioms Hayashi.UnitRoots.p92_baseStats_sub_le
#print axioms Hayashi.UnitRoots.p92_tendstoInMeasure_const
#print axioms Hayashi.UnitRoots.p92_tendsto_nuis
#print axioms Hayashi.UnitRoots.p92_congr_eventually
#print axioms Hayashi.UnitRoots.prop92_base_of_fclt
#print axioms Hayashi.UnitRoots.prop_9_2_of_fclt
#print axioms Hayashi.UnitRoots.prop92_rw_incrSq
#print axioms Hayashi.UnitRoots.prop92_maxNorm_zero
#print axioms Hayashi.UnitRoots.prop_9_2_randomWalk
#print axioms Hayashi.UnitRoots.df_measure_eq_zero_tendsto
#print axioms Hayashi.UnitRoots.df_tendstoInMeasure_sub_of_eq_off
#print axioms Hayashi.UnitRoots.df_limit
#print axioms Hayashi.UnitRoots.dfRho
#print axioms Hayashi.UnitRoots.dfS2
#print axioms Hayashi.UnitRoots.dfT
#print axioms Hayashi.UnitRoots.eq_9_3_2
#print axioms Hayashi.UnitRoots.eq_9_3_3
#print axioms Hayashi.UnitRoots.df_s2_eq
#print axioms Hayashi.UnitRoots.eq_9_3_7
#print axioms Hayashi.UnitRoots.DFSpace
#print axioms Hayashi.UnitRoots.dfTMap
#print axioms Hayashi.UnitRoots.dfS2Map
#print axioms Hayashi.UnitRoots.df_continuousAt_s2
#print axioms Hayashi.UnitRoots.df_continuousAt_t
#print axioms Hayashi.UnitRoots.df_measurable_t
#print axioms Hayashi.UnitRoots.df_rho_generic
#print axioms Hayashi.UnitRoots.df_t_generic
#print axioms Hayashi.UnitRoots.dfRhoLimit
#print axioms Hayashi.UnitRoots.dfTLimit
#print axioms Hayashi.UnitRoots.df_measurable_rho
#print axioms Hayashi.UnitRoots.df_measurable_t_stat
#print axioms Hayashi.UnitRoots.df_rho_of_fclt
#print axioms Hayashi.UnitRoots.df_t_of_fclt
#print axioms Hayashi.UnitRoots.prop_9_3_rho
#print axioms Hayashi.UnitRoots.prop_9_3_t
#print axioms Hayashi.UnitRoots.demean_sum_zero
#print axioms Hayashi.UnitRoots.demean_sum_mul_sub
#print axioms Hayashi.UnitRoots.demean_sum_mul_self
#print axioms Hayashi.UnitRoots.detrend_sum_mul_sub
#print axioms Hayashi.UnitRoots.detrend_sum_mul_self
#print axioms Hayashi.UnitRoots.detrendSeq_sub_smul
#print axioms Hayashi.UnitRoots.dfRhoMu
#print axioms Hayashi.UnitRoots.dfAlphaMu
#print axioms Hayashi.UnitRoots.dfResidMu
#print axioms Hayashi.UnitRoots.dfS2Mu
#print axioms Hayashi.UnitRoots.dfTMu
#print axioms Hayashi.UnitRoots.dfMu_normal_one
#print axioms Hayashi.UnitRoots.dfMu_normal_y
#print axioms Hayashi.UnitRoots.exercise_9_2_a
#print axioms Hayashi.UnitRoots.exercise_9_2_e
#print axioms Hayashi.UnitRoots.dfMu_s2_eq
#print axioms Hayashi.UnitRoots.dfTMu_eq
#print axioms Hayashi.UnitRoots.dfRhoMu_add_const
#print axioms Hayashi.UnitRoots.dfResidMu_add_const
#print axioms Hayashi.UnitRoots.dfTMu_add_const
#print axioms Hayashi.UnitRoots.dfRhoTau
#print axioms Hayashi.UnitRoots.dfResidTau
#print axioms Hayashi.UnitRoots.dfS2Tau
#print axioms Hayashi.UnitRoots.dfTTau
#print axioms Hayashi.UnitRoots.dfTau_normal_one
#print axioms Hayashi.UnitRoots.dfTau_normal_y
#print axioms Hayashi.UnitRoots.exercise_9_3_a
#print axioms Hayashi.UnitRoots.detrendSeq_add_trend_fun
#print axioms Hayashi.UnitRoots.dfRhoTau_add_trend
#print axioms Hayashi.UnitRoots.dfResidTau_add_trend
#print axioms Hayashi.UnitRoots.dfTTau_add_trend
#print axioms Hayashi.UnitRoots.dfTauE
#print axioms Hayashi.UnitRoots.dfMuE
#print axioms Hayashi.UnitRoots.dfTau_s2_eq
#print axioms Hayashi.UnitRoots.dfTTau_eq
#print axioms Hayashi.UnitRoots.dfTrend_measurable
#print axioms Hayashi.UnitRoots.dfRhoMuLimit
#print axioms Hayashi.UnitRoots.dfTMuLimit
#print axioms Hayashi.UnitRoots.dfRhoTauLimit
#print axioms Hayashi.UnitRoots.dfTTauLimit
#print axioms Hayashi.UnitRoots.df_rhoMu_of_fclt
#print axioms Hayashi.UnitRoots.df_tMu_of_fclt
#print axioms Hayashi.UnitRoots.df_rhoTau_of_fclt
#print axioms Hayashi.UnitRoots.df_tTau_of_fclt
#print axioms Hayashi.UnitRoots.df_rw_hyps
#print axioms Hayashi.UnitRoots.prop_9_4_rho
#print axioms Hayashi.UnitRoots.prop_9_4_t
#print axioms Hayashi.UnitRoots.prop_9_5_rho
#print axioms Hayashi.UnitRoots.prop_9_5_t
#print axioms Hayashi.UnitRoots.IsOneSummable
#print axioms Hayashi.UnitRoots.psiOne
#print axioms Hayashi.UnitRoots.bnAlpha
#print axioms Hayashi.UnitRoots.bn_abs_summable
#print axioms Hayashi.UnitRoots.bn_tail_eq
#print axioms Hayashi.UnitRoots.exercise_9_7
#print axioms Hayashi.UnitRoots.eq_9_2_5
#print axioms Hayashi.UnitRoots.bn_series_eq
#print axioms Hayashi.UnitRoots.eq_9_2_6
#print axioms Hayashi.UnitRoots.bn_summable_ae
#print axioms Hayashi.UnitRoots.eq_9_2_6_ae
#print axioms Hayashi.UnitRoots.prop_9_1
#print axioms Hayashi.UnitRoots.prop_9_1_eta
#print axioms Hayashi.UnitRoots.eq_9_2_7
#print axioms Hayashi.UnitRoots.review_9_2_1_ma1
#print axioms Hayashi.UnitRoots.review_9_2_1_ar1
#print axioms Hayashi.UnitRoots.review_9_2_3
#print axioms Hayashi.UnitRoots.li1_measurable_asFilt
#print axioms Hayashi.UnitRoots.li1_memLp_asFilt
#print axioms Hayashi.UnitRoots.li1_maxNorm_le
#print axioms Hayashi.UnitRoots.li1_cesaro_shift
#print axioms Hayashi.UnitRoots.fclt_linearI1
#print axioms Hayashi.UnitRoots.li1_incrSq
#print axioms Hayashi.UnitRoots.prop_9_2
#print axioms Hayashi.UnitRoots.review_9_3_2
#print axioms Hayashi.UnitRoots.li1_instance
#print axioms Hayashi.UnitRoots.trendsDiff
#print axioms Hayashi.UnitRoots.eq_9_1_2
#print axioms Hayashi.UnitRoots.eq_9_1_4
#print axioms Hayashi.UnitRoots.trends_footnote_1
#print axioms Hayashi.UnitRoots.review_9_1_1
#print axioms Hayashi.UnitRoots.review_9_1_1_autocov
#print axioms Hayashi.UnitRoots.eq_9_1_8_iter
#print axioms Hayashi.UnitRoots.trends_integrable_iter
#print axioms Hayashi.UnitRoots.eq_9_1_8
#print axioms Hayashi.UnitRoots.eq_9_1_9
#print axioms Hayashi.UnitRoots.eq_9_1_10
#print axioms Hayashi.UnitRoots.eq_9_1_13
#print axioms Hayashi.UnitRoots.eq_9_3_12
#print axioms Hayashi.UnitRoots.eq_9_3_18
#print axioms Hayashi.UnitRoots.review_9_2_2
#print axioms Hayashi.UnitRoots.review_9_3_1
#print axioms Hayashi.UnitRoots.review_9_3_3
#print axioms Hayashi.UnitRoots.review_9_3_4
#print axioms Hayashi.UnitRoots.review_9_3_5_a
#print axioms Hayashi.UnitRoots.rq_sqrt_mul_atBot
#print axioms Hayashi.UnitRoots.review_9_3_6
#print axioms Hayashi.UnitRoots.review_9_3_6_counterexample
#print axioms Hayashi.UnitRoots.sbStat
#print axioms Hayashi.UnitRoots.dwStat
#print axioms Hayashi.UnitRoots.review_9_3_7_a
#print axioms Hayashi.UnitRoots.review_9_3_7_a_false
#print axioms Hayashi.UnitRoots.review_9_3_7_b
#print axioms Hayashi.UnitRoots.review_9_3_7_c
#print axioms Hayashi.UnitRoots.exercise_9_1
#print axioms Hayashi.UnitRoots.exS2MuMap
#print axioms Hayashi.UnitRoots.exercise_9_2_d
#print axioms Hayashi.UnitRoots.phSE
#print axioms Hayashi.UnitRoots.phZrho
#print axioms Hayashi.UnitRoots.phZt
#print axioms Hayashi.UnitRoots.exercise_9_6_a_rho
#print axioms Hayashi.UnitRoots.exercise_9_6_a_t
#print axioms Hayashi.UnitRoots.eq_9_2_18
#print axioms Hayashi.UnitRoots.eq_9_2_18_initial
#print axioms Hayashi.UnitRoots.eq_9_2_19
#print axioms Hayashi.UnitRoots.ee_9_f
#print axioms Hayashi.UnitRoots.ex6_denominators
#print axioms Hayashi.UnitRoots.exercise_9_6_b_rho
#print axioms Hayashi.UnitRoots.adfZeta
#print axioms Hayashi.UnitRoots.adfZeta_succ
#print axioms Hayashi.UnitRoots.eq_9_4_5
#print axioms Hayashi.UnitRoots.eq_9_4_5_recover
#print axioms Hayashi.UnitRoots.review_9_4_1
#print axioms Hayashi.UnitRoots.adfPoly
#print axioms Hayashi.UnitRoots.adfPoly_one
#print axioms Hayashi.UnitRoots.continuous_adfPoly
#print axioms Hayashi.UnitRoots.review_9_4_2
#print axioms Hayashi.UnitRoots.adf_phi_one_pos
#print axioms Hayashi.UnitRoots.review_9_4_5
#print axioms Hayashi.UnitRoots.eq_9_4_18
#print axioms Hayashi.UnitRoots.eq_9_4_22_ratio
#print axioms Hayashi.UnitRoots.eq_9_4_10
#print axioms Hayashi.UnitRoots.eq_9_4_13
#print axioms Hayashi.UnitRoots.review_9_4_3
#print axioms Hayashi.UnitRoots.eq_9_2_11
#print axioms Hayashi.UnitRoots.adfDesign
#print axioms Hayashi.UnitRoots.adfRhoHat
#print axioms Hayashi.UnitRoots.adfZetaHat
#print axioms Hayashi.UnitRoots.adfS2
#print axioms Hayashi.UnitRoots.adfTStat
#print axioms Hayashi.UnitRoots.adfG
#print axioms Hayashi.UnitRoots.adfM
#print axioms Hayashi.UnitRoots.adfA
#print axioms Hayashi.UnitRoots.adfB
#print axioms Hayashi.UnitRoots.adfDen
#print axioms Hayashi.UnitRoots.adfNum
#print axioms Hayashi.UnitRoots.adf_gram_eq
#print axioms Hayashi.UnitRoots.adf_inv_fin_one
#print axioms Hayashi.UnitRoots.adf_dot_mulVec
#print axioms Hayashi.UnitRoots.adf_ols_null
#print axioms Hayashi.UnitRoots.adfl_measurable_inv
#print axioms Hayashi.UnitRoots.adfl_continuous_design
#print axioms Hayashi.UnitRoots.adfl_measurable_stat
#print axioms Hayashi.UnitRoots.adfl_isOpOne_of_plim
#print axioms Hayashi.UnitRoots.adfl_sum_isOpOne
#print axioms Hayashi.UnitRoots.adfl_inv_nat
#print axioms Hayashi.UnitRoots.adfl_mulVec_plim_zero
#print axioms Hayashi.UnitRoots.adfl_mulVec_isOpOne
#print axioms Hayashi.UnitRoots.adfl_dot_plim_zero
#print axioms Hayashi.UnitRoots.adf_limit
#print axioms Hayashi.UnitRoots.adfb_cesaro_shift
#print axioms Hayashi.UnitRoots.adfb_erg_lln
#print axioms Hayashi.UnitRoots.adfb_mean_zero
#print axioms Hayashi.UnitRoots.adfb_isOpOne_fixed
#print axioms Hayashi.UnitRoots.adfb_tendsto_inv_sqrt
#print axioms Hayashi.UnitRoots.adfb_div_sqrt_ident
#print axioms Hayashi.UnitRoots.adfb_tsum_shift
#print axioms Hayashi.UnitRoots.adfb_summable_shift
#print axioms Hayashi.UnitRoots.eq_9_4_18_general
#print axioms Hayashi.UnitRoots.adfb_ar_eq_of_summable
#print axioms Hayashi.UnitRoots.adfLag
#print axioms Hayashi.UnitRoots.adfLag_add
#print axioms Hayashi.UnitRoots.adfLevel
#print axioms Hayashi.UnitRoots.adfLags
#print axioms Hayashi.UnitRoots.adfDep
#print axioms Hayashi.UnitRoots.adfc_asFilt_past
#print axioms Hayashi.UnitRoots.adfc_measurable_coeffShift
#print axioms Hayashi.UnitRoots.adfc_ar_ae
#print axioms Hayashi.UnitRoots.adfc_reg_eq
#print axioms Hayashi.UnitRoots.adfc_plim_zero_of_abs_le
#print axioms Hayashi.UnitRoots.adfc_isOpOne_of_abs_le
#print axioms Hayashi.UnitRoots.adfc_plim_zero_of_sq_le
#print axioms Hayashi.UnitRoots.adfc_isOpOne_congr
#print axioms Hayashi.UnitRoots.adfc_isOpOne_const_mul
#print axioms Hayashi.UnitRoots.adfc_isOpOne_sub
#print axioms Hayashi.UnitRoots.adfc_bn
#print axioms Hayashi.UnitRoots.exercise_9_4
#print axioms Hayashi.UnitRoots.adfc_lln_uu
#print axioms Hayashi.UnitRoots.adfc_lln_ue
#print axioms Hayashi.UnitRoots.adfc_lln_ee
#print axioms Hayashi.UnitRoots.adfc_endpoint
#print axioms Hayashi.UnitRoots.adfc_level_mean
#print axioms Hayashi.UnitRoots.adfc_m_isOpOne
#print axioms Hayashi.UnitRoots.prop_9_6
#print axioms Hayashi.UnitRoots.adfGaussP
#print axioms Hayashi.UnitRoots.adfGaussY
#print axioms Hayashi.UnitRoots.adf_instance
#print axioms Hayashi.UnitRoots.prop_9_6_arima110
#print axioms Hayashi.UnitRoots.adfd_mul_design
#print axioms Hayashi.UnitRoots.adfDesignD
#print axioms Hayashi.UnitRoots.adfRhoD
#print axioms Hayashi.UnitRoots.adfZetaD
#print axioms Hayashi.UnitRoots.adfTD
#print axioms Hayashi.UnitRoots.adfd_schur
#print axioms Hayashi.UnitRoots.adfd_gram_det
#print axioms Hayashi.UnitRoots.adfd_coef_eq
#print axioms Hayashi.UnitRoots.adfd_t_eq
#print axioms Hayashi.UnitRoots.adfmMean
#print axioms Hayashi.UnitRoots.adfm_center
#print axioms Hayashi.UnitRoots.adfm_center_mat
#print axioms Hayashi.UnitRoots.adfm_cov
#print axioms Hayashi.UnitRoots.adfm_sum_sq_demean_le
#print axioms Hayashi.UnitRoots.adfm_demean_lin
#print axioms Hayashi.UnitRoots.adfm_isOpOne_congr_eventually
#print axioms Hayashi.UnitRoots.adfm_plim_congr_eventually
#print axioms Hayashi.UnitRoots.adfm_joint
#print axioms Hayashi.UnitRoots.adfi_M_center
#print axioms Hayashi.UnitRoots.adfi_G_center
#print axioms Hayashi.UnitRoots.adfi_q_center
#print axioms Hayashi.UnitRoots.adfi_continuous_designD
#print axioms Hayashi.UnitRoots.adfi_measurable
#print axioms Hayashi.UnitRoots.adfi_mean_eq
#print axioms Hayashi.UnitRoots.adfi_zbar
#print axioms Hayashi.UnitRoots.adfi_A_eq
#print axioms Hayashi.UnitRoots.adfi_B_eq
#print axioms Hayashi.UnitRoots.prop_9_7
#print axioms Hayashi.UnitRoots.exercise_9_5
#print axioms Hayashi.UnitRoots.prop_9_7_arima110
#print axioms Hayashi.UnitRoots.review_9_4_4
#print axioms Hayashi.UnitRoots.example_9_2_rho
#print axioms Hayashi.UnitRoots.example_9_2_t
#print axioms Hayashi.UnitRoots.adfxTrendD
#print axioms Hayashi.UnitRoots.adfx_trendD_det
#print axioms Hayashi.UnitRoots.adfx_ann_trend
#print axioms Hayashi.UnitRoots.adfx_trend_inv33
#print axioms Hayashi.UnitRoots.eq_9_4_19
#print axioms Hayashi.UnitRoots.exercise_9_6_b_t
#print axioms Hayashi.UnitRoots.review_9_3_5_b
