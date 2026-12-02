/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.ExercisesB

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
