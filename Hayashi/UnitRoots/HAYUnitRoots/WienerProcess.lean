/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LimitTheorems.BrownianMotion
import LimitTheorems.WeakConvergenceC01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc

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
