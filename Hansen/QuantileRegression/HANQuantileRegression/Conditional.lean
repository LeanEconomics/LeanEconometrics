/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Equivariance
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional medians and quantiles (Hansen §§24.2, 24.4, pp. 789–796)

The conditional distribution of `Y` given `X = x` is Mathlib's regular conditional distribution
`condDistrib Y X P x` (`κ x`); `E[g(Y) | X = x] = ∫ g dκ(x)`, and the conditional expectation
`E[g(X, Y) | X]` is a.e. `ω ↦ ∫ g(X ω, y) dκ(X ω)(y)` (`condExp_prod_ae_eq_integral_condDistrib`).

* **Definitions 24.1–24.2**: the conditional quantile `q_τ(x) = Q_τ[Y | X = x]`
  (`condQuantile`, the generalised inverse of `F(· | x)`), measurable in `x`
  (`measurable_condQuantile`); `P(Y ≤ q_τ(x) | X = x) = τ` when `F(· | x)` is continuous
  (`def_24_2`); monotone in `τ` (`condQuantile_mono`); equivariant
  (`condQuantile_comp`).
* **(24.13)** `E[ψ_τ(e) | X] = 0` and **(24.4)** `E[sgn(e) | X] = 0` (`theorem_24_2_eq_24_13`,
  `theorem_24_1_eq_24_4`); **(24.14)**, **(24.5)**: `q_τ(x)` minimises `E[ρ_τ(Y − θ) | X = x]`
  (`theorem_24_2_eq_24_14`, `theorem_24_1_eq_24_5`); **(24.15)**, **(24.6)**: in the linear
  model `Q_τ[Y | X] = X'β`, `β` minimises `E ρ_τ(Y − X'b)` (`theorem_24_2_eq_24_15`,
  `theorem_24_1_eq_24_6`). These hold for every conditional law (no continuity) once `E|Y| < ∞`
  and, for the linear case, `E‖X‖ < ∞` (corrections: Hansen assumes only `E|Y| < ∞`, under
  which `E ρ_τ(Y − X'b)` can be infinite).
* **First-order condition** (24.8)/(p. 796): if `β` minimises `E ρ_τ(Y − X'b)` and
  `P(Y = X'β) = 0`, then `E[Xψ_τ(e)] = 0` (`eq_24_16_foc`, `eq_24_8`); without the no-atom
  condition it fails (`eq_24_16_foc_needs_noatom`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile quantile_le_iff)

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → ℝ}

/-- **Definitions 24.1–24.2** (Hansen, pp. 789, 793): the conditional quantile
`q_τ(x) = Q_τ[Y | X = x]`, the generalised inverse of the conditional distribution function
`F(y | x)` (`condDistrib Y X P x`); the conditional median is `τ = 1/2`. -/
noncomputable def condQuantile (Y : Ω → ℝ) (X : Ω → E) (P : Measure Ω) [IsFiniteMeasure P]
    (τ : ℝ) (x : E) : ℝ :=
  quantile (cdf (condDistrib Y X P x)) τ

/-- The conditional quantile is measurable in `x` (`0 < τ < 1`). -/
theorem measurable_condQuantile {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Measurable (condQuantile Y X P τ) := by
  refine measurable_of_Iic fun z => ?_
  have e : condQuantile Y X P τ ⁻¹' Set.Iic z =
      {x | τ ≤ (condDistrib Y X P x).real (Set.Iic z)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, condQuantile]
    rw [quantile_le_iff (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hτ0 hτ1, cdf_eq_real]
  rw [e]
  exact measurableSet_le measurable_const
    ((condDistrib Y X P).measurable_coe measurableSet_Iic).ennreal_toReal

/-- **Definition 24.2** (Hansen, p. 793): if `F(· | x)` has no atoms then
`P(Y ≤ q_τ(x) | X = x) = τ`. -/
theorem def_24_2 {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {x : E}
    (hatom : ∀ y, condDistrib Y X P x {y} = 0) :
    (condDistrib Y X P x).real (Set.Iic (condQuantile Y X P τ x)) = τ := by
  rw [← cdf_eq_real]
  exact Econometrics.SamplingDistributions.cdf_quantile_eq (tendsto_cdf_atBot _)
    (tendsto_cdf_atTop _) (Econometrics.SamplingDistributions.quantile_cdf_continuous _ hatom)
    hτ0 hτ1

/-- Hansen, p. 793: `q_τ(x)` is monotonically increasing in `τ`. -/
theorem condQuantile_mono {τ τ' : ℝ} (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') (x : E) :
    condQuantile Y X P τ x ≤ condQuantile Y X P τ' x :=
  quantile_mono_tau hτ0 hτ' h

/-- **Equivariance** (Hansen, p. 794), conditional form: for nondecreasing, left-continuous,
measurable `φ`, `Q_τ[φ(Y) | X = x] = φ(Q_τ[Y | X = x])` for `P_X`-almost every `x` (the
conditional law of `φ(Y)` is the image of that of `Y`). -/
theorem condQuantile_comp (hX : Measurable X) (hY : Measurable Y) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ : Monotone φ) (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (φ ∘ Y) X P τ x = φ (condQuantile Y X P τ x) := by
  filter_upwards [condDistrib_comp hX.aemeasurable hY.aemeasurable hφm] with x hx
  unfold condQuantile
  rw [hx, Kernel.map_apply _ hφm]
  exact quantile_map_eq hφm hφ hlc hτ0 hτ1

/-- `ψ_τ` is measurable. -/
theorem measurable_psiTau (τ : ℝ) : Measurable (psiTau τ) := by
  unfold psiTau
  exact measurable_const.sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- `sgn` is measurable. -/
theorem measurable_sgnH : Measurable sgnH := by
  have e : sgnH = fun x => (Set.Ioi 0).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio 0).indicator (fun _ => (1 : ℝ)) x :=
    funext fun x => by simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
  rw [e]
  exact (measurable_const.indicator measurableSet_Ioi).sub
    (measurable_const.indicator measurableSet_Iio)

/-- `|sgn(x)| ≤ 1`. -/
theorem abs_sgnH_le (x : ℝ) : |sgnH x| ≤ 1 := by
  unfold sgnH
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-- **Theorem 24.2**, (24.13) (Hansen, p. 795; Exercise 24.6): if the conditional distribution
`F(y | x)` is continuous in `y` (for `P_X`-a.e. `x`), the conditional quantile error
`e = Y − q_τ(X)` satisfies `E[ψ_τ(e) | X] = 0` almost surely. -/
theorem theorem_24_2_eq_24_13 (hX : Measurable X) (hY : Measurable Y) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    P[fun ω => psiTau τ (Y ω - condQuantile Y X P τ (X ω)) | MeasurableSpace.comap X ‹_›]
      =ᵐ[P] 0 := by
  have hq := measurable_condQuantile (Y := Y) (X := X) (P := P) hτ0 hτ1
  set f : E × ℝ → ℝ := fun p => psiTau τ (p.2 - condQuantile Y X P τ p.1) with hf
  have hfm : Measurable f :=
    (measurable_psiTau τ).comp (measurable_snd.sub (hq.comp measurable_fst))
  have hfi : Integrable (fun ω => f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hfm.comp (hX.prodMk hY)).aestronglyMeasurable (|τ| + 1)
      (Eventually.of_forall fun ω => ?_)
    simp only [hf, Real.norm_eq_abs, psiTau]
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hfm.stronglyMeasurable hfi, ae_of_ae_map hX.aemeasurable hatom] with ω h1 h2
  rw [h1]
  exact pop_eq_24_11 h2 hτ0 hτ1

/-- **Theorem 24.1**, (24.4) (Hansen, p. 790; Exercise 24.1): if `F(y | x)` is continuous in
`y`, the conditional median error `e = Y − m(X)` satisfies `E[sgn(e) | X] = 0` almost surely. -/
theorem theorem_24_1_eq_24_4 (hX : Measurable X) (hY : Measurable Y)
    (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    P[fun ω => sgnH (Y ω - condQuantile Y X P (1 / 2) (X ω)) | MeasurableSpace.comap X ‹_›]
      =ᵐ[P] 0 := by
  have hq := measurable_condQuantile (Y := Y) (X := X) (P := P) (τ := 1 / 2) (by norm_num)
    (by norm_num)
  set f : E × ℝ → ℝ := fun p => sgnH (p.2 - condQuantile Y X P (1 / 2) p.1) with hf
  have hfm : Measurable f :=
    measurable_sgnH.comp (measurable_snd.sub (hq.comp measurable_fst))
  have hfi : Integrable (fun ω => f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hfm.comp (hX.prodMk hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    simp only [hf, Real.norm_eq_abs]
    exact abs_sgnH_le _
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hfm.stronglyMeasurable hfi, ae_of_ae_map hX.aemeasurable hatom] with ω h1 h2
  rw [h1]
  simp only [hf, Pi.zero_apply]
  rw [pop_integral_sgn_noatom (h2 _), condQuantile, quantile_Iio_eq h2 (by norm_num)
    (by norm_num)]
  norm_num

/-- `E|Y| < ∞` gives `E[|Y| | X = x] < ∞` for `P_X`-almost every `x`. -/
theorem condDistrib_integrable_id (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P) :
    ∀ᵐ x ∂(P.map X), Integrable id (condDistrib Y X P x) := by
  have h : Integrable (fun p : E × ℝ => p.2) (P.map fun ω => (X ω, Y ω)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX.prodMk hY).aemeasurable).2 hint
  filter_upwards [h.condDistrib_ae_map hX.aemeasurable hY.aemeasurable] with x hx
  exact hx

/-- The conditional expected check loss: `E[ρ_τ(Y − θ) | X] = ∫ ρ_τ(y − θ) dF(y | X)` a.s. -/
theorem cond_check_condExp (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P)
    (τ θ : ℝ) :
    P[fun ω => checkFn τ (Y ω - θ) | MeasurableSpace.comap X ‹_›] =ᵐ[P]
      fun ω => ∫ y, checkFn τ (y - θ) ∂(condDistrib Y X P (X ω)) := by
  have hc : Continuous fun y => checkFn τ (y - θ) :=
    (continuous_checkFn τ).comp (continuous_id.sub continuous_const)
  refine condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hc.measurable.stronglyMeasurable ?_
  refine Integrable.mono' ((hint.sub (integrable_const θ)).norm.const_mul (|τ| + 1))
    (hc.comp_aestronglyMeasurable hY.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (Y ω - θ)

/-- **Theorem 24.2**, (24.14) (Hansen, p. 795; Exercise 24.7): if `E|Y| < ∞`, the conditional
quantile `q_τ(x)` minimises `θ ↦ E[ρ_τ(Y − θ) | X = x]` for `P_X`-almost every `x`. -/
theorem theorem_24_2_eq_24_14 (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂(condDistrib Y X P x)) Set.univ
      (condQuantile Y X P τ x) := by
  filter_upwards [condDistrib_integrable_id hX hY hint] with x hx
  exact quantile_isMinOn hx hτ0 hτ1

/-- **Theorem 24.1**, (24.5) (Hansen, p. 790; Exercise 24.2): if `E|Y| < ∞`, the conditional
median minimises `θ ↦ E[|Y − θ| | X = x]` for `P_X`-almost every `x`. -/
theorem theorem_24_1_eq_24_5 (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P) :
    ∀ᵐ x ∂(P.map X), IsMinOn (fun θ => ∫ y, |y - θ| ∂(condDistrib Y X P x)) Set.univ
      (condQuantile Y X P (1 / 2) x) := by
  filter_upwards [theorem_24_2_eq_24_14 hX hY hint (τ := 1 / 2) (by norm_num) (by norm_num)]
    with x hx
  intro θ _
  have h := hx (Set.mem_univ θ)
  simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
  linarith

/-! ### Linear quantile regression -/

variable {k : ℕ} {Xk : Ω → Fin k → ℝ}

omit [IsProbabilityMeasure P] in
/-- `ρ_τ(Y − X'b)` is integrable when `E|Y| < ∞` and `E‖X‖ < ∞`. -/
theorem integrable_check_lin (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) (b : Fin k → ℝ) :
    Integrable (fun ω => checkFn τ (Y ω - Xk ω ⬝ᵥ b)) P := by
  have hlin : Integrable (fun ω => Xk ω ⬝ᵥ b) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ => (hXi j).mul_const (b j)
  have hm : Measurable fun ω => Y ω - Xk ω ⬝ᵥ b :=
    hY.sub (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j |>.comp hXk).mul_const _)
  refine Integrable.mono' ((hint.sub hlin).norm.const_mul (|τ| + 1))
    ((continuous_checkFn τ).measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (Y ω - Xk ω ⬝ᵥ b)

/-- The law of total expectation for the check loss:
`E ρ_τ(Y − X'b) = E[ ∫ ρ_τ(y − X'b) dF(y | X) ]`. -/
theorem check_lin_eq_iterated (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) (b : Fin k → ℝ) :
    ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P =
      ∫ x, ∫ y, checkFn τ (y - x ⬝ᵥ b) ∂(condDistrib Y Xk P x) ∂(P.map Xk) := by
  have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b) :=
    (continuous_checkFn τ).measurable.comp (measurable_snd.sub
      (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp measurable_fst).mul_const _))
  have hi : Integrable (fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b))
      (P.map fun ω => (Xk ω, Y ω)) :=
    (integrable_map_measure hfm.aestronglyMeasurable (hXk.prodMk hY).aemeasurable).2
      (integrable_check_lin hXk hY hint hXi τ b)
  rw [← integral_map (hXk.prodMk hY).aemeasurable hfm.aestronglyMeasurable,
    ← compProd_map_condDistrib hXk.aemeasurable hY.aemeasurable]
  rw [← compProd_map_condDistrib hXk.aemeasurable hY.aemeasurable] at hi
  exact Measure.integral_compProd hi

/-- **Theorem 24.2**, (24.15) (Hansen, p. 795): in the linear quantile regression model
`Q_τ[Y | X] = X'β` (for `P_X`-a.e. `x`), with `E|Y| < ∞` and `E‖X‖ < ∞`, `β` minimises
`b ↦ E ρ_τ(Y − X'b)`. No continuity of `Y` is needed. -/
theorem theorem_24_2_eq_24_15 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {β : Fin k → ℝ} (hlin : ∀ᵐ x ∂(P.map Xk), condQuantile Y Xk P τ x = x ⬝ᵥ β) :
    IsMinOn (fun b => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β := by
  intro b _
  simp only [Set.mem_ofPred_eq]
  rw [check_lin_eq_iterated hXk hY hint hXi, check_lin_eq_iterated hXk hY hint hXi]
  have hint' : ∀ b : Fin k → ℝ, Integrable
      (fun x => ∫ y, checkFn τ (y - x ⬝ᵥ b) ∂(condDistrib Y Xk P x)) (P.map Xk) := by
    intro b
    have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b) :=
      (continuous_checkFn τ).measurable.comp (measurable_snd.sub
        (Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply j).comp measurable_fst).mul_const _))
    exact ((integrable_map_measure hfm.aestronglyMeasurable (hXk.prodMk hY).aemeasurable).2
      (integrable_check_lin hXk hY hint hXi τ b)).integral_condDistrib_map hXk.aemeasurable
      hY.aemeasurable
  refine integral_mono_ae (hint' β) (hint' b) ?_
  filter_upwards [hlin, theorem_24_2_eq_24_14 hXk hY hint hτ0 hτ1] with x hx hmin
  rw [hx] at hmin
  exact hmin (Set.mem_univ (x ⬝ᵥ b))

/-- **Theorem 24.1**, (24.6) (Hansen, p. 790): in the linear median regression model
`med[Y | X] = X'β`, with `E|Y| < ∞` and `E‖X‖ < ∞`, `β` minimises `b ↦ E|Y − X'b|`. -/
theorem theorem_24_1_eq_24_6 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {β : Fin k → ℝ}
    (hlin : ∀ᵐ x ∂(P.map Xk), condQuantile Y Xk P (1 / 2) x = x ⬝ᵥ β) :
    IsMinOn (fun b => ∫ ω, |Y ω - Xk ω ⬝ᵥ b| ∂P) Set.univ β := by
  have h := theorem_24_2_eq_24_15 hXk hY hint hXi (τ := 1 / 2) (by norm_num) (by norm_num) hlin
  intro b _
  have h1 := h (Set.mem_univ b)
  simp only [Set.mem_ofPred_eq] at h1 ⊢
  have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - Xk ω ⬝ᵥ c| ∂P =
      2 * ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ c) ∂P := fun c => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
  rw [e, e]
  linarith

/-! ### The first-order condition of the best linear quantile predictor -/

omit [IsProbabilityMeasure P] in
/-- **First-order condition** (Hansen, (24.16) and p. 796, "`E[Xψ_τ(e)] = 0`"; (24.8) for the
median): if `β` minimises `b ↦ E ρ_τ(Y − X'b)` (`E|Y|, E‖X‖ < ∞`) and the error
`e = Y − X'β` has no atom at zero, then `E[X ψ_τ(e)] = 0`. -/
theorem eq_24_16_foc (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : P {ω | Y ω - Xk ω ⬝ᵥ β = 0} = 0) (j : Fin k) :
    ∫ ω, Xk ω j * psiTau τ (Y ω - Xk ω ⬝ᵥ β) ∂P = 0 := by
  set e : Ω → ℝ := fun ω => Y ω - Xk ω ⬝ᵥ β with he
  set M : ℝ → ℝ := fun t => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • Pi.single j 1)) ∂P with hM
  have hdot : ∀ ω t, Y ω - Xk ω ⬝ᵥ (β + t • Pi.single j 1) = e ω - t * Xk ω j := by
    intro ω t
    simp only [he, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hXjm : Measurable fun ω => Xk ω j := (measurable_pi_apply j).comp hXk
  have hem : Measurable e :=
    hY.sub (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i |>.comp hXk).mul_const _)
  have hint_c : ∀ t : ℝ, Integrable (fun ω => checkFn τ (e ω - t * Xk ω j)) P := by
    intro t
    have := integrable_check_lin hXk hY hint hXi τ (β + t • Pi.single j 1)
    simpa only [hdot] using this
  have hpsi_int : ∀ t : ℝ, Integrable (fun ω => Xk ω j * psiTau τ (e ω - t * Xk ω j)) P := by
    intro t
    refine Integrable.mono' ((hXi j).norm.const_mul (|τ| + 1))
      ((hXjm.mul ((measurable_psiTau τ).comp
        (hem.sub (measurable_const.mul hXjm)))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  -- the upper bound `M(t) − M(0) ≤ −t E[X_j ψ(e − tX_j)]`
  have hup : ∀ t : ℝ, 0 ≤ -t * ∫ ω, Xk ω j * psiTau τ (e ω - t * Xk ω j) ∂P := by
    intro t
    have hmt : ∫ ω, checkFn τ (e ω) ∂P ≤ ∫ ω, checkFn τ (e ω - t * Xk ω j) ∂P := by
      have h := hmin (Set.mem_univ (β + t • Pi.single j 1))
      simp only [Set.mem_ofPred_eq, hdot] at h
      simpa [he] using h
    have hle : ∀ ω, checkFn τ (e ω - t * Xk ω j) +
        psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j) ≤ checkFn τ (e ω) := by
      intro ω
      have := checkFn_subgrad τ (e ω - t * Xk ω j) (e ω)
      rwa [show e ω - (e ω - t * Xk ω j) = t * Xk ω j by ring] at this
    have hi : ∫ ω, (checkFn τ (e ω - t * Xk ω j) + psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j)) ∂P
        ≤ ∫ ω, checkFn τ (e ω) ∂P := by
      refine integral_mono ((hint_c t).add ?_) (by simpa using hint_c 0) hle
      have := (hpsi_int t).const_mul t
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only
      ring
    rw [integral_add (hint_c t)] at hi
    · have e2 : ∫ ω, psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j) ∂P =
          t * ∫ ω, Xk ω j * psiTau τ (e ω - t * Xk ω j) ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
      rw [e2] at hi
      nlinarith
    · have := (hpsi_int t).const_mul t
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only
      ring
  -- dominated convergence along `t = ±1/(n+1)`
  have hlim : ∀ s : ℝ, s ≠ 0 →
      Tendsto (fun n : ℕ => ∫ ω, Xk ω j * psiTau τ (e ω - s / ((n : ℝ) + 1) * Xk ω j) ∂P)
        atTop (𝓝 (∫ ω, Xk ω j * psiTau τ (e ω) ∂P)) := by
    intro s _
    refine tendsto_integral_of_dominated_convergence (fun ω => (|τ| + 1) * ‖Xk ω j‖)
      (fun n => (hpsi_int _).aestronglyMeasurable) ((hXi j).norm.const_mul _)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold psiTau
      split_ifs
      · exact (abs_sub _ _).trans (by simp)
      · simp
    · have hae : ∀ᵐ ω ∂P, e ω ≠ 0 := by
        rw [ae_iff]
        simpa [he] using hatom
      filter_upwards [hae] with ω hω
      have ht : Tendsto (fun n : ℕ => e ω - s / ((n : ℝ) + 1) * Xk ω j) atTop (𝓝 (e ω)) := by
        have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat s |>.comp (tendsto_add_atTop_nat 1) |>.congr
            (fun n => by simp)
        have := (tendsto_const_nhds (x := e ω)).sub (h0.mul_const (Xk ω j))
        simpa using this
      have hev : ∀ᶠ n : ℕ in atTop,
          psiTau τ (e ω - s / ((n : ℝ) + 1) * Xk ω j) = psiTau τ (e ω) := by
        rcases hω.lt_or_gt with h | h
        · filter_upwards [ht.eventually (Iio_mem_nhds h)] with n hn
          rw [psiTau_of_neg hn, psiTau_of_neg h]
        · filter_upwards [ht.eventually (Ioi_mem_nhds h)] with n hn
          rw [psiTau_of_nonneg (le_of_lt hn), psiTau_of_nonneg h.le]
      exact (tendsto_const_nhds.congr' (hev.mono fun n hn => by rw [hn])).const_mul _
  have hpos : 0 ≤ ∫ ω, Xk ω j * psiTau τ (e ω) ∂P := by
    refine ge_of_tendsto (hlim (-1) (by norm_num)) (Eventually.of_forall fun n => ?_)
    have h := hup (-1 / ((n : ℝ) + 1))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [show -(-1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) by ring] at h
    exact (mul_nonneg_iff_of_pos_left hp).1 h
  have hneg : ∫ ω, Xk ω j * psiTau τ (e ω) ∂P ≤ 0 := by
    refine le_of_tendsto (hlim 1 one_ne_zero) (Eventually.of_forall fun n => ?_)
    have h := hup (1 / ((n : ℝ) + 1))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hc
    push Not at hc
    have := mul_pos hp hc
    simp only [neg_mul] at h
    linarith
  exact le_antisymm hneg hpos

omit [IsProbabilityMeasure P] in
/-- Hansen, (24.8), p. 791: the best linear median predictor satisfies `E[X sgn(e)] = 0` when
`P(e = 0) = 0` (from `eq_24_16_foc` with `ψ_{1/2} = sgn/2` off zero). -/
theorem eq_24_8 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, |Y ω - Xk ω ⬝ᵥ b| ∂P) Set.univ β)
    (hatom : P {ω | Y ω - Xk ω ⬝ᵥ β = 0} = 0) (j : Fin k) :
    ∫ ω, Xk ω j * sgnH (Y ω - Xk ω ⬝ᵥ β) ∂P = 0 := by
  have hmin' : IsMinOn (fun b => ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β := by
    intro b _
    have h := hmin (Set.mem_univ b)
    have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - Xk ω ⬝ᵥ c| ∂P =
        2 * ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ c) ∂P := fun c => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
    simp only [Set.mem_ofPred_eq, e] at h ⊢
    linarith
  have h := eq_24_16_foc hXk hY hint hXi (1 / 2) hmin' hatom j
  have hae : ∀ᵐ ω ∂P, Xk ω j * sgnH (Y ω - Xk ω ⬝ᵥ β) =
      2 * (Xk ω j * psiTau (1 / 2) (Y ω - Xk ω ⬝ᵥ β)) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hatom
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hne
    rw [psiTau_half hne] at hω
    exact hω (by ring)
  rw [integral_congr_ae hae, integral_const_mul, h, mul_zero]

/-- The no-atom condition of `eq_24_16_foc` is needed: with `Y = 0`, `X = 1` (a point mass) and
`τ = 1/4`, `β = 0` minimises `E ρ_τ(Y − Xb) = ρ_τ(−b)` but `E[Xψ_τ(Y − Xβ)] = ψ_τ(0) = 1/4`. -/
theorem eq_24_16_foc_needs_noatom :
    IsMinOn (fun b : Fin 1 → ℝ => ∫ _ω, checkFn (1 / 4) (0 - (fun _ => (1 : ℝ)) ⬝ᵥ b)
      ∂(Measure.dirac ())) Set.univ 0 ∧
    ∫ _ω, (1 : ℝ) * psiTau (1 / 4) (0 - (fun _ => (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ))
      ∂(Measure.dirac ()) = 1 / 4 := by
  refine ⟨fun b _ => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, integral_const, probReal_univ, one_smul]
    simp only [dotProduct_zero, sub_zero]
    rw [show checkFn (1 / 4) 0 = 0 by simp [Hansen.MEstimators.checkFn]]
    exact Hansen.MEstimators.example_quantile_nonneg (τ := 1 / 4) (by norm_num) (by norm_num) _
  · simp [psiTau]

end Hansen.QuantileRegression
