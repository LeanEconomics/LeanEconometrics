import HAYUnitRoots.PartialSumProcess
import LimitTheorems.MartingaleFCLT
import LimitTheorems.MartingaleUI
import EMFErgodicStationary.MDSCLT
import EMFErgodicStationary.ErgodicTheorem
import HAYUnitRoots.BeveridgeNelson
import HAYCointegration.BNVector
import EMFErgodicStationary.CovarianceStationary
import Mathlib.RingTheory.PowerSeries.Basic
import HAYUnitRoots.LinearI1
import EMFErgodicStationary.VectorGordin
import HAYUnitRoots.Proposition92
import LimitTheorems.TightnessC01
import Mathlib.MeasureTheory.Measure.Portmanteau
import EMFErgodicStationary.ARMA
import EMFErgodicStationary.LinearCLT
import EMFErgodicStationary.SampleMean
import EMFErgodicStationary.VARHAC
import HAYUnitRoots.DickeyFullerTrend
import LimitTheorems.BrownianMotion
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.Modes
import Mathlib.Probability.Moments.Variance
import HAYCointegration.VAR
import HAYCointegration.Examples
import HANMultivariateRegression.ReducedRank
import Mathlib.Analysis.SpecialFunctions.Sqrt
import HAYUnitRoots.DickeyFuller
import HAYUnitRoots.ADFLinear
import HAYUnitRoots.ADFIntercept
import HAYUnitRoots.AugmentedDF
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.MDS
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Matrix.MeasurableSpace
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The partial-sum process and Brownian motion

Hansen, *Econometrics*, §16.2, pp. 549–551: the standardised partial-sum process, Definition 16.1
(Brownian motion) and Theorem 16.1 (weak convergence of the partial-sum process of a strictly
stationary ergodic martingale difference sequence).

Setting. As in Hayashi Chapter 9 (`HAYUnitRoots`), the partial-sum process of a sample
`s_0, …, s_n` is the polygonal path through `(k/n, s_k/√n)` in `C([0,1], ℝ)` (Meyn–Tweedie's
`polygonal`), and the standard Brownian motion `W` is the identity process under Meyn–Tweedie's
`wienerMeasure`; a Brownian motion with variance `σ²` is `B = σW`. Hansen's step function
`S_n(r) = n^{−1/2} S_{⌊nr⌋}` in `D[0,1]` agrees with the polygonal path at the grid points `r = k/n`
and differs from it by at most the largest normalised jump `n^{−1/2} max_t |e_t|`, which is
`o_p(1)` (`psp_max_jump`, Hansen's use of Theorem 6.15 on p. 549). The results are scalar
(`m = 1`); the vector FCLT is not available (see the source map).

* Definition 16.1: `def_16_1_zero`, `def_16_1_law`, `def_16_1_increment`, `def_16_1_continuous`.
* Theorem 16.1: `theorem_16_1_std` (standardised), `theorem_16_1` (`S_n ⇒ σW`), corollaries of
  Meyn–Tweedie's martingale FCLT (`martingale_fclt`), the variance condition by the ergodic
  theorem (F5 `ergthm_comp`) and uniform square integrability by identical distribution.
* The three limit properties of `S_n(r)`, p. 550: `psp_at_zero`, `psp_marginal`.
* `n^{−1/2} Y_{⌊nr⌋} = S_n(r) + o_p(1)` for any initial value (p. 551): `psp_initial`, from the
  converging-together lemma `psp_fclt_add`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Definition 16.1 -/

/-- Hansen, **Definition 16.1 (1)** (p. 551): a Brownian motion starts at zero, `B(0) = σW(0) = 0`
almost surely (Hayashi's `def_9_3_zero`). -/
theorem def_16_1_zero [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (σ : ℝ) : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), (σ • f) 0 = 0 := by
  filter_upwards [def_9_3_zero] with f hf
  simp [hf]

/-- Hansen, **Definition 16.1 (2)** (p. 551): `B(r) = σW(r) ∼ N(0, rσ²)`. -/
theorem def_16_1_law [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (σ : ℝ) (r : unitInterval) :
    wienerMeasure.map (fun f : C(unitInterval, ℝ) => (σ • f) r) =
      gaussianReal 0 (σ ^ 2 * (r : ℝ)).toNNReal := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f r := (continuous_eval_const r).measurable
  have e : (fun f : C(unitInterval, ℝ) => (σ • f) r) = (fun x => σ * x) ∘ fun f => f r := by
    funext f; simp
  rw [e, ← Measure.map_map (measurable_const_mul σ) hm, wienerMeasure_map_eval,
    gaussianReal_map_const_mul]
  congr 1
  · ring
  · have h0 : (0 : ℝ) ≤ r := r.2.1
    ext
    simp only [Real.coe_toNNReal _ h0, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _
      (mul_nonneg (sq_nonneg σ) h0)]

/-- Hansen, **Definition 16.1 (3)** (p. 551), the increment part: for `r₁ ≤ r₂` the increment
`B(r₂) − B(r₁)` of `B = σW` is `N(0, σ²(r₂ − r₁))` (Hayashi's `def_9_3_increment`); the
independence of increments over disjoint intervals is Meyn–Tweedie's `indepFun_brownian_increment`
for the Lévy–Ciesielski construction (corrections 1). -/
theorem def_16_1_increment [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (σ : ℝ) {r₁ r₂ : unitInterval} (h : (r₁ : ℝ) ≤ r₂) :
    wienerMeasure.map (fun f : C(unitInterval, ℝ) => (σ • f) r₂ - (σ • f) r₁) =
      gaussianReal 0 (σ ^ 2 * ((r₂ : ℝ) - r₁)).toNNReal := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f r₂ - f r₁ :=
    ((continuous_eval_const r₂).sub (continuous_eval_const r₁)).measurable
  have e : (fun f : C(unitInterval, ℝ) => (σ • f) r₂ - (σ • f) r₁) =
      (fun x => σ * x) ∘ fun f => f r₂ - f r₁ := by
    funext f; simp [mul_sub]
  rw [e, ← Measure.map_map (measurable_const_mul σ) hm, def_9_3_increment,
    gaussianReal_map_const_mul]
  congr 1
  · ring
  · have h0 : (0 : ℝ) ≤ (r₂ : ℝ) - r₁ := by linarith
    ext
    rw [abs_of_nonneg h0]
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h0,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) h0)]

omit mΩ in
/-- Hansen, p. 551: "a Brownian motion is continuous with probability one"; the paths of the
Lévy–Ciesielski construction whose law is `wienerMeasure` are continuous (here every path). -/
theorem def_16_1_continuous (σ : ℝ) (ω : ℕ → ℝ) : Continuous fun t => σ * brownian t ω :=
  continuous_const.mul (continuous_brownian ω)

/-! ### Theorem 16.1 -/

/-- Hansen, **Theorem 16.1** (p. 551), standardised form: if `(e_t, ℱ_t)` is a strictly
stationary and ergodic martingale difference sequence with `σ² = E e_t² ∈ (0, ∞)`, then the
partial-sum process of `e_t/σ` converges in distribution to a standard Brownian motion `W`. -/
theorem theorem_16_1_std [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (√((∫ ω, e 0 ω ^ 2 ∂P) * n))⁻¹ * ∑ i ∈ Finset.range k, e i ω))
      atTop id (fun _ => P) wienerMeasure := by
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hid : ∀ k, IdentDistrib (e k) (e 0) P P := stat_identDistrib hgm hst
  have hL' : ∀ k, MemLp (e k) 2 P := fun k => (hid k).memLp_iff.2 hL
  have hvar := (ergthm_comp hgm hst herg (f := fun x => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).1
  refine martingale_fclt hmds.1 hL' hmds.2.2 (isUnifSqIntegrable_of_identDistrib (hgm 0) hL hid)
    hσ ?_
  filter_upwards [hvar] with ω hω
  refine hω.congr fun n => ?_
  simp [sampleMean, div_eq_inv_mul]

/-- Hansen, **Theorem 16.1** (p. 551): under the conditions of `theorem_16_1_std`, as a function
over `r ∈ [0,1]` the partial-sum process `S_n(r) = n^{−1/2} S_{⌊nr⌋}` (here its polygonal
version) converges in distribution to `B = σW`, a Brownian motion with variance `σ² = E e_t²`. -/
theorem theorem_16_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (∑ i ∈ Finset.range k, e i ω) / √(n : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  have hF := (theorem_16_1_std hmds hst herg hL hσ).continuous_comp
    (g := fun f : C(unitInterval, ℝ) => √σ2 • f) (continuous_const_smul _)
  refine hF.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [Function.comp_apply]
  rw [← polygonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  have hs : 0 < √σ2 := Real.sqrt_pos.2 hσ
  rw [Real.sqrt_mul hσ.le, mul_inv, div_eq_mul_inv]
  field_simp

/-! ### The limit properties of `S_n(r)` (p. 550) -/

omit mΩ in
/-- Hansen, p. 550, property 1: `S_n(0) = 0`. -/
theorem psp_at_zero (n : ℕ) (e : ℕ → Ω → ℝ) (ω : Ω) :
    polygonal n (fun k => (∑ i ∈ Finset.range k, e i ω) / √(n : ℝ)) 0 = 0 := by
  rw [polygonal_zero_point]
  simp

/-- Hansen, p. 550, property 2: for each `r`, `S_n(r) →d N(0, rσ²)`. -/
theorem psp_marginal [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) (r : unitInterval) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (∑ i ∈ Finset.range k, e i ω) / √(n : ℝ)) r) atTop id
      (fun _ => P) (gaussianReal 0 ((∫ ω, e 0 ω ^ 2 ∂P) * (r : ℝ)).toNNReal) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hF := (theorem_16_1 hmds hst herg hL hσ).continuous_comp
    (g := fun f : C(unitInterval, ℝ) => f r) (continuous_eval_const r)
  refine tendstoInDistribution_congr_limit_law hF aemeasurable_id ?_
  rw [Measure.map_id]
  have h := def_16_1_law (√(∫ ω, e 0 ω ^ 2 ∂P)) r
  rw [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)] at h
  exact h

/-! ### Initial conditions and negligible remainders (p. 551) -/

/-- **Converging together for partial-sum processes**: if `polygonal n (s/√n) ⇒ L` and the
remainder satisfies `n^{−1/2} max_{k ≤ n} |R_k| →p 0`, then `polygonal n ((s + R)/√n) ⇒ L`. -/
theorem psp_fclt_add [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)} {s R : ℕ → Ω → ℝ}
    (hs : ∀ k, Measurable (s k)) (hR : ∀ k, Measurable (R k))
    (hF : TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => s k ω / √(n : ℝ)))
      atTop L (fun _ => P) Q)
    (hmax : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * maxNorm R (n + 1) ω) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => (s k ω + R k ω) / √(n : ℝ)))
      atTop L (fun _ => P) Q := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun n =>
    (measurable_polygonal_comp (fun k => ((hs k).add (hR k)).div_const _) n).aemeasurable
  have hdiff : ∀ (n : ℕ) ω, polygonal n (fun k => (s k ω + R k ω) / √(n : ℝ)) -
      polygonal n (fun k => s k ω / √(n : ℝ)) = polygonal n (fun k => R k ω / √(n : ℝ)) := by
    intro n ω
    rw [← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply]
    ring
  rw [tendstoInMeasure_iff_norm] at hmax ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmax ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
  rw [hdiff n ω] at hω
  refine hω.trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
  refine norm_polygonal_le fun k hk => ?_
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  exact maxbound_norm_le_maxNorm R (by omega) ω

/-- Hansen, p. 551: `n^{−1/2} Y_0 = o_p(1)` uniformly in `r`, so
`n^{−1/2} Y_{⌊nr⌋} = S_n(r) + o_p(1) ⇒ B` for the random walk `Y_t = Y_0 + S_t` with any
(measurable, a.s. finite) initial condition `Y_0`. -/
theorem psp_initial [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ Finset.range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have h := psp_fclt_add (R := fun _ => Y 0) (fun k => Finset.measurable_sum _ fun i _ => hgm i)
    (fun _ => hY0) (theorem_16_1 hmds hst herg hL hσ) ?_
  · refine h.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun _ => rfl)
    congr 1
    funext k
    rw [hY k ω, add_comm]
  · have hmax : ∀ (n : ℕ) ω, maxNorm (fun _ => Y 0) (n + 1) ω = |Y 0 ω| := by
      intro n ω
      unfold maxNorm
      rw [Finset.sup_const (Finset.nonempty_range_add_one)]
      simp
    simp only [hmax]
    refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
      (continuous_abs.measurable.comp hY0)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.mul_const |Y 0 ω|

/-- Hansen, p. 549: the largest jump of `S_n`, `n^{−1/2} max_{t ≤ n} |e_t|`, is `o_p(1)`
(Theorem 6.15, F4's `theorem_6_15`, for an identically distributed sequence with `E e_t² < ∞`). -/
theorem psp_max_jump [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : ∀ k, Measurable (e k))
    (hid : ∀ k, IdentDistrib (e k) (e 0) P P) (hL : MemLp (e 0) 2 P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * maxNorm e n ω) atTop 0 := by
  have hidn : ∀ i, IdentDistrib (fun ω => ‖e i ω‖) (fun ω => ‖e 0 ω‖) P P := fun i =>
    (hid i).comp measurable_norm
  have hint : Integrable (fun ω => ‖e 0 ω‖ ^ (2 : ℝ)) P := by
    simpa using hL.integrable_norm_rpow (by norm_num) (by norm_num)
  have h := theorem_6_15 (fun i => (he i).norm) (r := 2) (by norm_num)
    (maxbound_asympUI_of_identDistrib hidn hint)
  refine h.congr_left fun n => ae_of_all _ fun ω => ?_
  congr 1
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
  norm_num

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Beveridge–Nelson decomposition

Hansen, *Econometrics*, §16.3, pp. 551–553: Assumption 16.1, the factorisation (16.2)–(16.4)
`Θ(z) = Θ(1) + (1 − z)Θ*(z)` with `Θ*_j = −Σ_{ℓ > j} Θ_ℓ`, and Theorem 16.2.

Hansen's coefficient condition (16.1), `Σ_j ‖Σ_{ℓ>j} Θ_ℓ‖ < ∞`, is the absolute summability of
the Beveridge–Nelson coefficients `Θ*_j`; it presupposes that `Θ(1) = Σ Θ_ℓ` converges. It is
`IsBNSummable` here, and it is weaker than Hayashi's one-summability `Σ j|ψ_j| < ∞`
(`bns_of_oneSummable`, via Hayashi's Analytical Exercise 9.7). Theorem 16.2 is proved under
(16.1) itself: the pathwise identity is Hayashi's (9.2.6) (`eq_9_2_6`), which needs only the
convergence of the three series, and they converge absolutely almost surely for a strictly
stationary integrable `e` (F5's `theorem_14_3`, Hansen's Theorem 14.3).

* (16.2)–(16.4): `eq_16_2` (formal power series), `eq_16_2_coeff` (coefficients); vector version
  is Hayashi's (10.1.14) (`eq_10_1_14`, `lagBN`).
* Theorem 16.2: `theorem_16_2` (scalar, almost surely, every `t`), `theorem_16_2_white` (the
  permanent innovation `ξ_t = Θ(1)e_t` is white noise with variance `Θ(1)²σ²`),
  `theorem_16_2_vec` (vector: Hayashi's (10.1.16), `eq_10_1_16`).
* The MA(1) example, p. 553: `bn_ma1` (`ΔY_t = (I + Θ₁)e_t − Θ₁(e_t − e_{t−1})`, `U_t = −Θ₁e_t`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Finset
open Econometrics.ErgodicStationary Hayashi.UnitRoots Matrix
open scoped NNReal ENNReal

/-- Hansen, **Assumption 16.1**, condition (16.1) (p. 552): `Θ(1) = Σ_ℓ Θ_ℓ` converges and the
Beveridge–Nelson coefficients `Θ*_j = −Σ_{ℓ>j} Θ_ℓ` are absolutely summable,
`Σ_j |Σ_{ℓ>j} Θ_ℓ| < ∞`. -/
def IsBNSummable (θ : ℕ → ℝ) : Prop :=
  Summable θ ∧ Summable fun j => |bnAlpha θ j|

/-- Hansen, p. 552: "(16.1) is the same as `Σ_j ‖Θ*_j‖ < ∞`" (by definition of `Θ*`). -/
theorem bns_iff (θ : ℕ → ℝ) (hθ : Summable θ) :
    IsBNSummable θ ↔ Summable fun j => |∑' ℓ, θ (ℓ + (j + 1))| := by
  unfold IsBNSummable bnAlpha
  simp only [abs_neg]
  exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩

/-- Hayashi's one-summability `Σ j|θ_j| < ∞` implies Hansen's (16.1) (Hayashi, Analytical
Exercise 9.7, `exercise_9_7`). -/
theorem bns_of_oneSummable {θ : ℕ → ℝ} (h : IsOneSummable θ) : IsBNSummable θ :=
  ⟨(bn_abs_summable h).of_abs, (exercise_9_7 h).1⟩

/-- (16.1) implies absolute summability of `Θ` (Hansen, p. 552: "(16.1) is stronger than
absolute summability"): `Θ_0 = Θ(1) + Θ*_0` and `Θ_{j+1} = Θ*_{j+1} − Θ*_j`. -/
theorem bns_abs_summable {θ : ℕ → ℝ} (h : IsBNSummable θ) : Summable fun j => |θ j| := by
  have h5 := eq_9_2_5 h.1
  refine (summable_nat_add_iff 1).1 ?_
  refine (((summable_nat_add_iff 1).2 h.2).add h.2).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun j => ?_
  rw [h5.2 j]
  exact abs_sub _ _

/-- Hansen, **(16.2)–(16.4)** (p. 552), coefficientwise: `Θ_0 = Θ(1) + Θ*_0` and
`Θ_{j+1} = Θ*_{j+1} − Θ*_j`, i.e. the coefficients of `Θ(1) + (1 − z)Θ*(z)` (Hayashi's (9.2.5)). -/
theorem eq_16_2_coeff {θ : ℕ → ℝ} (hθ : Summable θ) :
    θ 0 = psiOne θ + bnAlpha θ 0 ∧ ∀ j, θ (j + 1) = bnAlpha θ (j + 1) - bnAlpha θ j :=
  eq_9_2_5 hθ

/-- Hansen, **(16.2)–(16.4)** (p. 552), as an identity of formal power series:
`Θ(z) = Θ(1) + (1 − z)Θ*(z)` with `Θ*(z) = Σ_j Θ*_j z^j`, `Θ*_j = −Σ_{ℓ>j} Θ_ℓ`. -/
theorem eq_16_2 {θ : ℕ → ℝ} (hθ : Summable θ) :
    PowerSeries.mk θ = PowerSeries.C (psiOne θ) +
      (1 - PowerSeries.X) * PowerSeries.mk (bnAlpha θ) := by
  have h := eq_9_2_5 hθ
  ext n
  rcases n with _ | j
  · simp [h.1, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, h.2 j]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hansen, **Theorem 16.2** (p. 552): under Assumption 16.1 (`e` strictly stationary and
integrable, (16.1)), almost surely, for every `t`,
`ΔY_t = ξ_t + U_t − U_{t−1}` with `ξ_t = Θ(1)e_t` and `U_t = Θ*(L)e_t`, and for `Y_t = Y_0 + ΔY_1 +
⋯ + ΔY_t`, `Y_t = S_t + U_t + V_0` with the random walk `S_t = ξ_1 + ⋯ + ξ_t` and the initial
condition `V_0 = Y_0 − U_0`; the transitory component `U_t` is strictly stationary (and ergodic
if `e` is). -/
theorem theorem_16_2 [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (hint : Integrable (e 0) P) {θ : ℕ → ℝ}
    (hθ : IsBNSummable θ) {Y : ℕ → Ω → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ e ((s : ℤ) + 1) ω) :
    (∀ᵐ ω ∂P, ∀ t : ℤ, asFilt θ e t ω = psiOne θ * e t ω + asFilt (bnAlpha θ) e t ω -
      asFilt (bnAlpha θ) e (t - 1) ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = psiOne θ * ∑ s ∈ range t, e ((s : ℤ) + 1) ω +
      asFilt (bnAlpha θ) e t ω + (Y 0 ω - asFilt (bnAlpha θ) e 0 ω)) ∧
    IsStrictlyStationary P (asFilt (bnAlpha θ) e) := by
  have h1 := (theorem_14_3 he hst hint (bns_abs_summable hθ)).1
  have h2 := (theorem_14_3 he hst hint hθ.2).1
  have hU : ∀ᵐ ω ∂P, ∀ t : ℤ, asFilt θ e t ω = psiOne θ * e t ω + asFilt (bnAlpha θ) e t ω -
      asFilt (bnAlpha θ) e (t - 1) ω := by
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ω hω1 hω2 t
    exact eq_9_2_6 hθ.1 e t ω (hω1 t).of_abs (hω2 t).of_abs (hω2 (t - 1)).of_abs
  refine ⟨hU, ?_, (theorem_14_3 he hst hint hθ.2).2⟩
  filter_upwards [hU] with ω hω t
  have hsum : ∀ t : ℕ, ∑ s ∈ range t, asFilt θ e ((s : ℤ) + 1) ω =
      psiOne θ * ∑ s ∈ range t, e ((s : ℤ) + 1) ω + asFilt (bnAlpha θ) e t ω -
        asFilt (bnAlpha θ) e 0 ω := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ, ih, hω]
      push_cast
      have e1 : (t : ℤ) + 1 - 1 = t := by ring
      rw [e1]
      ring
  rw [hY t ω, hsum t]
  ring

/-- Hansen, **Theorem 16.2** (p. 552): if `e` is white noise with variance `σ²`, the innovation
`ξ_t = Θ(1)e_t` of the random-walk component is white noise with variance `Θ(1)²σ²`. -/
theorem theorem_16_2_white {T : Type*} [AddZeroClass T] {e : T → Ω → ℝ} (hwn : IsWhiteNoise P e)
    (c : ℝ) :
    IsWhiteNoise P (fun t ω => c * e t ω) ∧
      autocov P (fun t ω => c * e t ω) 0 = c ^ 2 * autocov P e 0 := by
  have hcov : ∀ j t, cov[fun ω => c * e (t + j) ω, fun ω => c * e t ω; P] =
      c ^ 2 * cov[e (t + j), e t; P] := by
    intro j t
    rw [show (fun ω => c * e (t + j) ω) = c • e (t + j) from rfl,
      show (fun ω => c * e t ω) = c • e t from rfl,
      covariance_smul_left, covariance_smul_right]
    ring
  have hcov0 : ∀ j, cov[fun ω => c * e j ω, fun ω => c * e 0 ω; P] =
      c ^ 2 * cov[e j, e 0; P] := fun j => by simpa using hcov j 0
  refine ⟨⟨⟨fun t => (hwn.1.1 t).const_mul c, fun t => ?_, fun t j => ?_⟩, fun t => ?_,
    fun j hj => ?_⟩, ?_⟩
  · rw [integral_const_mul, integral_const_mul, hwn.1.2.1 t]
  · rw [hcov j t, hcov0 j, hwn.1.2.2 t j]
  · rw [integral_const_mul, hwn.2.1 t, mul_zero]
  · unfold autocov
    rw [hcov0 j]
    have := hwn.2.2 j hj
    unfold autocov at this
    rw [this, mul_zero]
  · unfold autocov
    exact hcov0 0

/-- Hansen, **Theorem 16.2** (p. 552), vector version: for `ΔY_t = Θ(L)e_t` with one-summable
`Θ`, almost surely `Y_t = Θ(1)S_t + U_t + V_0` with `S_t = e_1 + ⋯ + e_t`, `U_t = Θ*(L)e_t` and
`V_0 = Y_0 − U_0` (Hayashi's (10.1.16), `eq_10_1_16`, with no drift). -/
theorem theorem_16_2_vec {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {e : ℤ → Ω → ι → ℝ} (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e)
    (hint : ∀ l, Integrable (fun ω => e 0 ω l) P) {Θ : Matrix ι ι (PowerSeries ℝ)}
    (hΘ : Hayashi.Cointegration.LagOneSummable Θ) {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, Hayashi.Cointegration.vmaPath Θ e ((s : ℤ) + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = Hayashi.Cointegration.lagOne Θ *ᵥ ∑ s ∈ range t, e ((s : ℤ) + 1) ω +
      Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) e t ω +
      (Y 0 ω - Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) e 0 ω) := by
  classical
  have h := Hayashi.Cointegration.eq_10_1_16 he hst hint hΘ 0 (y := Y)
    (fun t ω => by rw [hY t ω]; simp)
  filter_upwards [h] with ω hω t
  rw [hω t]
  simp

/-- Hansen, p. 553, the MA(1) example: `ΔY_t = e_t + Θ₁e_{t−1}` has the decomposition
`ΔY_t = (I + Θ₁)e_t − Θ₁(e_t − e_{t−1})`, i.e. `Θ(1) = I + Θ₁` and `U_t = −Θ₁e_t`. -/
theorem bn_ma1 {ι : Type*} [Fintype ι] [DecidableEq ι] (Θ₁ : Matrix ι ι ℝ) (e : ℤ → ι → ℝ)
    (t : ℤ) :
    e t + Θ₁ *ᵥ e (t - 1) = (1 + Θ₁) *ᵥ e t + ((-Θ₁) *ᵥ e t - (-Θ₁) *ᵥ e (t - 1)) := by
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
  abel

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The functional CLT for unit-root processes

Hansen, *Econometrics*, §16.4, pp. 553–554: Theorem 16.3 (FCLT for a unit-root process whose
differences are a linear process in a martingale difference sequence), Theorem 16.4 (mixing) and
the decomposition `Ω = Σ + Λ + Λ'` of the long-run variance.

The proof is Hansen's: by Theorem 16.2, `Y_t = Θ(1)S_t + U_t + V_0`; the random walk part obeys
Theorem 16.1 (`theorem_16_1`), and `n^{−1/2} max_{t ≤ n} |U_t + V_0| = o_p(1)` because `U_t` is
strictly stationary with a finite variance (Hansen's use of Theorem 6.15, F4's `theorem_6_15`;
`fclt_remainder`). The finite variance of `U_t = Θ*(L)e_t` is Hansen's bound on p. 553,
`‖U_t‖₂ ≤ ‖e_0‖₂ Σ_j |Θ*_j|` (`fclt_eLpNorm_asFilt_le`, Minkowski and Fatou).

* `theorem_16_3` (scalar; MDS innovations, Hansen's (16.1)); `theorem_16_3_iid` (i.i.d.
  innovations, Hayashi's `fclt_linearI1`).
* `eq_16_5`: `Ω = Σ + Λ + Λ'` (F5's (6.5.6), `eq_6_5_6`).
* Theorem 16.4 (FCLT under mixing, cited by Hansen to Davidson 1994) is not formalised.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Moments of the transitory component -/

/-- Hansen, p. 553: for a strictly stationary `e` with `E e_0² < ∞` and `Σ|a_j| < ∞`, the linear
process `U_t = Σ_j a_j e_{t−j}` has `‖U_t‖₂ ≤ (Σ_j |a_j|) ‖e_0‖₂` (Minkowski for the partial sums
and Fatou's lemma along the almost sure limit). -/
theorem fclt_eLpNorm_asFilt_le [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (hL : MemLp (ε 0) 2 P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) :
    eLpNorm (asFilt a ε t) 2 P ≤ ENNReal.ofReal (∑' j, |a j|) * eLpNorm (ε 0) 2 P := by
  have hint : Integrable (ε 0) P := hL.integrable one_le_two
  have hs := (theorem_14_3 hε hst hint ha).1 t
  have hid : ∀ s, IdentDistrib (ε s) (ε 0) P P := stat_identDistrib hε hst
  set f : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ range n, a j * ε (t - j) ω with hf
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (hε _).const_mul _).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (asFilt a ε t ω)) := by
    filter_upwards [hs] with ω hω
    exact hω.of_abs.hasSum.tendsto_sum_nat
  have hbound : ∀ n, eLpNorm (f n) 2 P ≤ ENNReal.ofReal (∑' j, |a j|) * eLpNorm (ε 0) 2 P := by
    intro n
    have h1 : eLpNorm (f n) 2 P ≤ ∑ j ∈ range n, eLpNorm (fun ω => a j * ε (t - j) ω) 2 P := by
      have := eLpNorm_sum_le (f := fun j ω => a j * ε (t - j) ω) (s := range n) (μ := P)
        (p := 2) (by norm_num)
      convert this using 2
      funext ω
      simp [hf, Finset.sum_apply]
    have h2 : ∀ j, eLpNorm (fun ω => a j * ε (t - j) ω) 2 P =
        ENNReal.ofReal |a j| * eLpNorm (ε 0) 2 P := by
      intro j
      rw [show (fun ω => a j * ε (t - j) ω) = a j • ε (t - j) from rfl, eLpNorm_const_smul,
        (hid _).eLpNorm_eq, Real.enorm_eq_ofReal_abs]
    refine h1.trans ?_
    simp only [h2, ← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (ha.sum_le_tsum _ fun j _ => abs_nonneg _)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hfm _
    (li1_measurable_asFilt hε a t).aestronglyMeasurable hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- The transitory component `U_t = Σ_j a_j e_{t−j}` of a strictly stationary square-integrable
`e` with absolutely summable `a` is square integrable (Hansen, p. 553). -/
theorem fclt_memLp_asFilt [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (hL : MemLp (ε 0) 2 P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) : MemLp (asFilt a ε t) 2 P := by
  exact lt_of_le_of_lt (fclt_eLpNorm_asFilt_le hε hst hL ha t)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL)

omit mΩ in
/-- `(1/√n) ≤ √2 (1/√(n+1))` for `n ≥ 1`. -/
theorem fclt_inv_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    (√(n : ℝ))⁻¹ ≤ √2 * (√((n : ℝ) + 1))⁻¹ := by
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsT : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), inv_mul_eq_div,
    div_le_iff₀ hsT, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The remainder of Theorem 16.3: for a strictly stationary `U` with `E U_0² < ∞` and any
measurable `Y_0`, `n^{−1/2} max_{k ≤ n} |U_k + Y_0 − U_0| →p 0`. -/
theorem fclt_remainder [IsProbabilityMeasure P] {U : ℤ → Ω → ℝ} (hU : ∀ t, Measurable (U t))
    (hst : IsStrictlyStationary P U) (hL : MemLp (U 0) 2 P) {Y0 : Ω → ℝ} (hY0 : Measurable Y0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω) atTop 0 := by
  set U' : ℕ → Ω → ℝ := fun k => U k with hU'
  have hid : ∀ k, IdentDistrib (U' k) (U' 0) P P := fun k => stat_identDistrib hU hst (k : ℤ)
  have hmax := psp_max_jump (fun k => hU k) hid hL
  have hmax1 := hmax.comp (tendsto_add_atTop_nat 1)
  have hc : TendstoInMeasure P (fun (n : ℕ) ω => √2 * ((√(((n + 1 : ℕ) : ℝ)))⁻¹ *
      maxNorm U' (n + 1) ω)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hmax1 (g := fun x => √2 * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  have hY : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω|) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
      (continuous_abs.measurable.comp (hY0.sub (hU 0)))).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.mul_const |Y0 ω - U 0 ω|
  have hsum := stochorder_isop_add hc hY
  rw [tendstoInMeasure_iff_norm] at hsum ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  refine hω.trans ?_
  have hM0 : 0 ≤ maxNorm U' (n + 1) ω := by unfold maxNorm; positivity
  have hMR : maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω ≤
      maxNorm U' (n + 1) ω + |Y0 ω - U 0 ω| :=
    li1_maxNorm_le _ (n + 1) ω (by positivity) fun i hi => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [← Real.norm_eq_abs]
      exact maxbound_norm_le_maxNorm U' hi ω
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
  refine le_trans ?_ (le_abs_self _)
  have hineq := fclt_inv_sqrt_le hn
  push_cast
  calc (√(n : ℝ))⁻¹ * maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω
      ≤ (√(n : ℝ))⁻¹ * (maxNorm U' (n + 1) ω + |Y0 ω - U 0 ω|) :=
        mul_le_mul_of_nonneg_left hMR (by positivity)
    _ = (√(n : ℝ))⁻¹ * maxNorm U' (n + 1) ω + (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω| := by ring
    _ ≤ √2 * ((√((n : ℝ) + 1))⁻¹ * maxNorm U' (n + 1) ω) + (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω| := by
        have := mul_le_mul_of_nonneg_right hineq hM0
        linarith

/-! ### Theorem 16.3 -/

/-- The innovations `e_i = ε_{i+1}`, `i ∈ ℕ`, of a strictly stationary ergodic `ℤ`-indexed
process are strictly stationary and ergodic. -/
theorem fclt_shift_stat_erg [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) :
    IsStrictlyStationary P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) ∧
      IsErgodicProc P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) := by
  have hst' := stat_restrict hε hst
  have herg' := erg_restrict herg
  have hφ : Measurable fun x : ℕ → ℝ => x 1 := measurable_pi_apply 1
  have e : (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) =
      fun t ω => (fun x : ℕ → ℝ => x 1) (tshift t (procPath (fun (n : ℕ) => ε n) ω)) := by
    funext i ω
    simp
  rw [e]
  exact ⟨stat_comp_future (fun n => hε n) hst' hφ, erg_comp_future herg' hφ⟩

/-- Hansen, **Theorem 16.3** (p. 554), scalar case: let `ΔY_t = Θ(L)e_t` with Hansen's (16.1)
(`IsBNSummable`), where `e_t` is strictly stationary and ergodic with `σ² = E e_t² ∈ (0, ∞)` and
`(e_t, ℱ_t)` is a martingale difference sequence. Then, as a function over `r ∈ [0,1]`,
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` (its polygonal version) converges in distribution to `B = ωW`, a
Brownian motion with the long-run variance `ω² = Θ(1)²σ²`. The initial value `Y_0` is
arbitrary. -/
theorem theorem_16_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ℱ : Filtration ℕ mΩ}
    (hmds : IsMDS P ℱ (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω)) {θ : ℕ → ℝ} (hθ : IsBNSummable θ)
    {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set e : ℕ → Ω → ℝ := fun i ω => ε ((i : ℤ) + 1) ω with he
  obtain ⟨hste, herge⟩ := fclt_shift_stat_erg hε hst herg
  have hide : IdentDistrib (e 0) (ε 0) P P := stat_identDistrib hε hst _
  have hLe : MemLp (e 0) 2 P := hide.memLp_iff.2 hL
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = ∫ ω, ε 0 ω ^ 2 ∂P :=
    (hide.comp (measurable_id.pow_const 2)).integral_eq
  have hF := (theorem_16_1 hmds hste herge hLe (by rw [hσe]; exact hσ)).continuous_comp
    (g := fun f : C(unitInterval, ℝ) => psiOne θ • f) (continuous_const_smul _)
  rw [hσe] at hF
  -- the stationary component
  set U : ℤ → Ω → ℝ := asFilt (bnAlpha θ) ε with hU
  have hUm : ∀ t, Measurable (U t) := li1_measurable_asFilt hε _
  have hint : Integrable (ε 0) P := hL.integrable one_le_two
  obtain ⟨-, hBN, hUst⟩ := theorem_16_2 hε hst hint hθ hY
  have hUL : MemLp (U 0) 2 P := fclt_memLp_asFilt hε hst hL hθ.2 0
  have hR := fclt_remainder hUm hUst hUL hY0
  have hs : ∀ k, Measurable fun ω => psiOne θ * ∑ i ∈ range k, e i ω := fun k =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hε _)
  have hF' : TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (psiOne θ * ∑ i ∈ range k, e i ω) / √(n : ℝ))) atTop
      (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
    refine hF.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => ?_)
    · simp only [Function.comp_apply]
      rw [← polygonal_smul]
      congr 1
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Function.comp_apply, smul_smul]
  have hG := psp_fclt_add hs (fun k => (hUm k).add (hY0.sub (hUm 0))) hF' hR
  refine hG.congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [hBN] with ω hω
  congr 1
  funext k
  rw [hω k]
  simp only [he, hU, Pi.add_apply, Pi.sub_apply]
  ring

/-- Hansen, **Theorem 16.3** (p. 554) with i.i.d. innovations and Hayashi's one-summability:
Hayashi's FCLT for linear I(1) processes (`fclt_linearI1`). -/
theorem theorem_16_3_iid [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {θ : ℕ → ℝ} (hθ : IsOneSummable θ) {Y : ℕ → Ω → ℝ}
    (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure :=
  fclt_linearI1 hε hind hid hwn hσ hθ hY0 hY

/-! ### The long-run variance -/

/-- Hansen, (16.5) and p. 554: the long-run covariance matrix decomposes as
`Ω = Σ + Λ + Λ'` with `Σ = Γ(0) = var[ΔY_t]` and `Λ = Σ_{ℓ ≥ 1} E[ΔY_t ΔY_{t−ℓ}'] = Σ_{ℓ≥1} Γ(ℓ)`
(F5's (6.5.6), `eq_6_5_6`), entrywise. -/
theorem eq_16_5 {ι : Type*} [Fintype ι] {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P x) (hs : ∀ a b, Summable fun j : ℤ => autocovMat P x j a b)
    (a b : ι) :
    ∑' j : ℤ, autocovMat P x j a b = autocovMat P x 0 a b +
      ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) a b + ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) b a := by
  have h1 : ∀ a b, Summable fun l : ℕ => autocovMat P x ((l : ℤ) + 1) a b := fun a b =>
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  rw [eq_6_5_6 h hs a b, add_assoc, ← Summable.tsum_add (h1 a b) (h1 b a)]
  simp only [Matrix.transpose_apply]

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Means, trends, demeaning and detrending of unit-root processes

Hansen, *Econometrics* (2022), §§16.5–16.7, pp. 554–558.

Setting (as in `PartialSums`): the sample is `Y_0, …, Y_{n−1}` (with `Y_n` for the endpoint of
the partial-sum path), `Z_n = polygonal n (Y/√n)` is the polygonal version of Hansen's
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` in `C([0,1], ℝ)`, and the hypothesis is the FCLT
`Z_n ⇒ B = λW` (Theorem 16.3, `theorem_16_3`; Theorem 16.1 and `psp_initial` for a random walk).
The initial value `Y_0` is arbitrary throughout (Hansen assumes `Y_0 = 0`).

**The Riemann-sum step.** For a polygonal path `F = polygonal n s` the sample moments
`n⁻¹Σ s_k`, `n⁻¹Σ (k/n)s_k`, `n⁻¹Σ s_k²`, `n⁻¹Σ_{k<n/2} s_k` differ from `∫₀¹F`, `∫₀¹rF`,
`∫₀¹F²`, `∫₀^{1/2}F` by at most `(2‖F‖ + 1)D + ‖F‖/n` with
`D = n⁻¹Σ|s_{k+1} − s_k| ≤ w(F, 1/n)`, the modulus of continuity of `F` at `1/n`
(`trd_moments_sub_le`, `trd_absIncr_le_modulus`). If `F_n ⇒ L` in `C([0,1], ℝ)` then
`w(F_n, δ_n) →p 0` for every `δ_n → 0` (`trd_modulus_tendstoInMeasure`: the portmanteau theorem
for the closed set `{w(·, δ) ≥ ε}` plus `w(f, δ) → 0` for each continuous path), and
`(F_n, moments) ⇒ (L, path moments of L)` (`trd_joint_of_tendsto`). Every result below is a
continuous function of this pair. No law of large numbers for the increments is needed.

* §16.5: Definition 16.2 (`trdIsI0`, `trdIsI`, with `trdLRV` the long-run variance
  `Σ_{j∈ℤ}γ_j`) and Definition 16.3 (`trdIsFullRankI0`); white noise with `σ² > 0` is I(0)
  and a random walk is I(1) (`trd_whiteNoise_I0`, `trd_randomWalk_I1`); `ω² = b(1)²σ²` for
  `b(L)e_t` (`trd_ma_lrv`, with `trd_ma_summable`); over-differencing, `b(z) = (1 − z)a(z)`
  gives `ω² = 0` (`trd_overdiff`); ARMA, `ω² = σ²b(1)²/a(1)²` (`trd_arma_lrv`) and I(1) when
  `b(1) ≠ 0` (`trd_arma_I1`); VAR, `Ω = A(1)⁻¹ΣA(1)⁻¹'` (`trd_var_lrv`, F5's `varhac_lrv`).
* §16.6: `n^{−1/2}Ȳ_n →d ∫B` (`trd_sampleMean`); the sub-sample means
  `n^{−1/2}(Ȳ_{1n}, Ȳ_{2n}) →d (2∫₀^{1/2}B, 2∫_{1/2}^1 B)` jointly (`trd_subsampleMeans`); the
  trend-regression design `D_n⁻¹(n⁻¹ΣX_tX_t')D_n⁻¹ → ∫XX'` (`trd_design_limit`) with
  `(∫XX')⁻¹ = [[4, −6], [−6, 12]]` (`trd_design_inv`), and
  `(n^{−1/2}β̂₀, √n β̂₁) →d (∫(4 − 6r)B, ∫(−6 + 12r)B) = (∫XX')⁻¹∫XB` (`trd_trend_regression`).
* Theorem 16.5: `theorem_16_5_1` (demeaned, limit `B* = B − ∫B`, Hayashi's `demeanPath`),
  `theorem_16_5_2` (detrended, limit `B** = detrendPath B`), `theorem_16_5_3` (first-difference
  detrended, limit the Brownian bridge `V = B − rB(1)`, `trdBridge`); the random-walk case
  `theorem_16_5_rw`. Properties: `∫B* = 0` (Hayashi's `wInt_demeanPath`), `V(0) = V(1) = 0`
  (`trd_bridge_zero`, `trd_bridge_one`).

Departures. Paths are polygonal (in `C[0,1]`) instead of Hansen's step functions; the statistics
use `t = 0, …, n − 1` (Hansen mixes `t = 1, …, n` and `t = 0, …, n − 1`); the trend regressor is
`X_t = (1, t)` for `t = 0, …, n − 1` (Hayashi's `detrendSeq`, same span as Hansen's). Printed
error, p. 557: `Z_n*(r) = Z_n(r) − Z_n(1)` should read `Z_n(r) − ∫₀¹Z_n` (the limit printed
there, `B(r) − ∫B`, is the correct one).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### §16.5: orders of integration (Definitions 16.2 and 16.3) -/

/-- The long-run variance `ω² = Σ_{j∈ℤ} γ_j` of a scalar process (Hansen, §14.13). -/
noncomputable def trdLRV (P : Measure Ω) (X : ℤ → Ω → ℝ) : ℝ := ∑' j : ℤ, autocov P X j

/-- Hansen, **Definition 16.2.1** (p. 554): `X_t` is integrated of order zero, I(0), if it is
weakly stationary with (summable autocovariances and) positive long-run variance. -/
def trdIsI0 (P : Measure Ω) (X : ℤ → Ω → ℝ) : Prop :=
  IsCovStationary P X ∧ Summable (fun j : ℤ => autocov P X j) ∧ 0 < trdLRV P X

/-- The first difference `ΔY_t = Y_t − Y_{t−1}`. -/
def trdDiff (Y : ℤ → Ω → ℝ) : ℤ → Ω → ℝ := fun t ω => Y t ω - Y (t - 1) ω

/-- Hansen, **Definition 16.2.2** (p. 554): `Y_t` is integrated of order `d`, I(d), if
`Δ^d Y_t` is I(0). -/
def trdIsI (P : Measure Ω) (d : ℕ) (Y : ℤ → Ω → ℝ) : Prop := trdIsI0 P (trdDiff^[d] Y)

/-- Hansen, **Definition 16.3** (p. 555): a vector process is full rank I(0) if it is weakly
stationary with summable autocovariance matrices and positive definite long-run covariance
matrix `Ω = Σ_{j∈ℤ} Γ(j)`. -/
def trdIsFullRankI0 {ι : Type*} [Fintype ι] (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsCovStationaryVec P X ∧ (∀ a b, Summable fun j : ℤ => autocovMat P X j a b) ∧
    (Matrix.of fun a b => ∑' j : ℤ, autocovMat P X j a b).PosDef

/-- Hansen, p. 554: white noise with variance `σ² > 0` is I(0), with `ω² = σ²`. -/
theorem trd_whiteNoise_I0 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0) :
    trdIsI0 P ε ∧ trdLRV P ε = autocov P ε 0 := by
  have hz : ∀ j, j ≠ 0 → autocov P ε j = 0 := hwn.2.2
  have hs : Summable fun j : ℤ => autocov P ε j :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => hz j (by simpa using hj)
  have ht : trdLRV P ε = autocov P ε 0 := tsum_eq_single 0 hz
  exact ⟨⟨hwn.1, hs, by rw [ht]; exact hσ⟩, ht⟩

/-- Hansen, p. 555: a random walk, `ΔY_t = ε_t` white noise with `σ² > 0`, is I(1). -/
theorem trd_randomWalk_I1 {ε Y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (hY : ∀ t ω, Y t ω - Y (t - 1) ω = ε t ω) : trdIsI P 1 Y := by
  have h : trdDiff^[1] Y = ε := by
    funext t ω
    exact hY t ω
  unfold trdIsI
  rw [h]
  exact (trd_whiteNoise_I0 hwn hσ).1

/-- The autocovariances of an MA(∞) with absolutely summable coefficients are summable over
`ℤ` (`|γ_j| ≤ σ² Σ_k |ψ_{j+k}||ψ_k|`). -/
theorem trd_ma_summable [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    Summable fun j : ℤ => autocov P (maInf P μ ψ ε hwn.1.1) j := by
  have hcore := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  have hcs := hcore.1
  have hγ := hcore.2.2.2
  have hP : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.2) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have hG : Summable fun p : ℕ × ℕ => |ψ (p.1 + p.2)| * |ψ p.2| :=
    (hP.comp_injective hinj).congr fun p => rfl
  have hN : Summable fun j : ℕ => autocov P (maInf P μ ψ ε hwn.1.1) j := by
    refine Summable.of_norm_bounded (hG.prod.mul_left |autocov P ε 0|) fun j => ?_
    rw [hγ j, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hk : Summable fun k => |ψ (j + k)| * |ψ k| := hG.prod_factor j
    have hk' : Summable fun k => ‖ψ (j + k) * ψ k‖ := by
      simpa [Real.norm_eq_abs, abs_mul] using hk
    have h := norm_tsum_le_tsum_norm hk'
    simp only [Real.norm_eq_abs, abs_mul] at h
    exact h
  refine Summable.of_nat_of_neg_add_one hN ?_
  have h1 : Summable fun n : ℕ => autocov P (maInf P μ ψ ε hwn.1.1) ((n + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).2 hN
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)) = -(((n + 1 : ℕ) : ℤ)) := fun n => by push_cast; ring
  refine h1.congr fun n => ?_
  rw [e n, eq_2_2_2 hcs]

/-- Hansen, p. 555: if `ΔY_t = b(L)e_t` with `e_t` white noise of variance `σ²` and absolutely
summable `b`, the long-run variance is `ω² = b(1)²σ²` (F5's `review_6_5_2`, Hayashi's Review
Question 6.5.2, with `ω² = γ₀ + 2Σ_{j≥1}γ_j`, F5's `smean_lrv_int`). -/
theorem trd_ma_lrv [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    trdLRV P (maInf P μ ψ ε hwn.1.1) = autocov P ε 0 * (∑' k, ψ k) ^ 2 := by
  obtain ⟨hcs, -⟩ := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  rw [trdLRV, smean_lrv_int hcs (trd_ma_summable hwn hψ μ), review_6_5_2 hwn hψ μ]

/-- The coefficients of the differencing filter `1 − L`. -/
def trdDiffLag (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then -1 else 0

/-- Hansen, p. 554 (over-differencing): if `Y_t = a(L)e_t` with absolutely summable `a`, then
`ΔY_t = b(L)e_t` with `b(z) = (1 − z)a(z)`, so `b(1) = 0` and `ω² = b(1)²σ² = 0`: `ΔY_t` is
not I(0). -/
theorem trd_overdiff [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {a : ℕ → ℝ} (ha : Summable fun k => |a k|) (μ : ℝ) :
    trdLRV P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) = 0 ∧
      ¬ trdIsI0 P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) := by
  have hz : ∀ k, 2 ≤ k → trdDiffLag k = 0 := fun k hk => by
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [trdDiffLag, h0, h1]
  have hd : Summable fun k => |trdDiffLag k| := arma_summable_of_finite (N := 2) hz
  have hd1 : ∑' j, trdDiffLag j = 0 := by
    rw [tsum_eq_sum (s := range 2) fun k hk => hz k (by simp at hk; omega)]
    simp [trdDiffLag, sum_range_succ]
  have hb := filt_summable_conv hd ha
  have hL : trdLRV P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) = 0 := by
    rw [trd_ma_lrv hwn hb μ, filt_tsum_conv hd ha, hd1]
    ring
  exact ⟨hL, fun h => by linarith [h.2.2]⟩

/-- `a(1) = Σ_j a_j = 1 − φ₁ − ⋯ − φ_p` for the AR lag polynomial. -/
theorem trd_tsum_arLag (p : ℕ) (φ : ℕ → ℝ) :
    ∑' j, arLag p φ j = 1 - ∑ i ∈ range p, φ (i + 1) := by
  rw [tsum_eq_sum (s := range (p + 1)) fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    exact arma_arLag_zero hk, sum_range_succ']
  have e : ∀ i ∈ range p, arLag p φ (i + 1) = -φ (i + 1) := fun i hi => by
    have : i + 1 ≤ p := Finset.mem_range.1 hi
    simp [arLag, this]
  have h0 : arLag p φ 0 = 1 := by simp [arLag]
  rw [sum_congr rfl e, sum_neg_distrib, h0]
  ring

/-- Hansen, p. 555: for an ARMA process `a(L)ΔY_t = b(L)e_t` with stable `a` (the stationary
solution `ΔY_t = a(L)⁻¹b(L)e_t`, F5's `armaCoeff`), the long-run variance is
`ω² = σ² b(1)²/a(1)²`. -/
theorem trd_arma_lrv [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) (μ : ℝ) :
    trdLRV P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) =
      autocov P ε 0 * (∑' j, maLag q θ j) ^ 2 / (∑' j, arLag p φ j) ^ 2 := by
  have hψ := arma_summable_coeff (q := q) (θ := θ) hst
  have hA : Summable fun k => |arLag p φ k| :=
    arma_summable_of_finite (N := p + 1) fun k hk => arma_arLag_zero hk
  have h1 : ∑' j, maLag q θ j = (∑' j, arLag p φ j) * ∑' j, armaCoeff p q φ θ j := by
    rw [← filt_tsum_conv hA hψ, arma_conv_arLag_coeff]
  have ha1 : ∑' j, arLag p φ j ≠ 0 := by
    rw [trd_tsum_arLag]
    exact arma_phi_one_ne_zero hst
  rw [trd_ma_lrv hwn hψ μ, h1]
  field_simp

/-- Hansen, p. 555: if `ΔY_t` is the stationary ARMA process `a(L)ΔY_t = b(L)e_t` with stable
`a`, `b(1) ≠ 0` and `σ² > 0`, then `Y_t` is I(1). -/
theorem trd_arma_I1 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ)
    (hb : ∑' j, maLag q θ j ≠ 0) (μ : ℝ) {Y : ℤ → Ω → ℝ}
    (hY : ∀ t ω, Y t ω - Y (t - 1) ω = maInf P μ (armaCoeff p q φ θ) ε hwn.1.1 t ω) :
    trdIsI P 1 Y := by
  have hψ := arma_summable_coeff (q := q) (θ := θ) hst
  have h : trdDiff^[1] Y = maInf P μ (armaCoeff p q φ θ) ε hwn.1.1 := by
    funext t ω
    exact hY t ω
  have ha1 : ∑' j, arLag p φ j ≠ 0 := by
    rw [trd_tsum_arLag]
    exact arma_phi_one_ne_zero hst
  unfold trdIsI
  rw [h]
  refine ⟨(linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)).1,
    trd_ma_summable hwn hψ μ, ?_⟩
  rw [trd_arma_lrv hwn hst μ]
  positivity

/-- Hansen, p. 555: the long-run covariance matrix of a stable VAR `A(L)ΔY_t = e_t`,
`Ω = A(1)⁻¹ Σ A(1)⁻¹'` with `A(1) = I − Σ_i Φ_i`, entrywise in the form
`Γ₀ + Σ_{j≥1}(Γ_j + Γ_j')` (F5's `varhac_lrv`, Hayashi (6.3.16)). -/
theorem trd_var_lrv [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {Φ : ℕ → Matrix ι ι ℝ} (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ))
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) (a c : ι) :
    autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((0 : ℕ) : ℤ) a c +
      ∑' j : ℕ, (autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) a c +
        autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) c a) =
      ((1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ * autocovMat P ε 0 *
        (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1)).transpose)⁻¹) a c :=
  varhac_lrv hst h μ a c

/-! ### Polygonal paths of constants and of the grid -/

/-- The polygonal path of a constant sequence is the constant path. -/
theorem trd_polygonal_const (n : ℕ) (c : ℝ) :
    polygonal n (fun _ => c) = ContinuousMap.const unitInterval c := by
  ext t
  rw [polygonal_apply_floor]
  simp

/-- The polygonal path through `(k/n, k/n)` is the identity path `r ↦ r`. -/
theorem trd_polygonal_grid_id {n : ℕ} (hn : 0 < n) :
    polygonal n (fun k => (k : ℝ) / n) = idPath := by
  ext t
  rw [polygonal_apply_floor]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change _ = (t : ℝ)
  push_cast
  field_simp
  ring

/-- The mean absolute increment of a polygonal path is bounded by its modulus of continuity at
the mesh: `n⁻¹ Σ_{k<n} |s_{k+1} − s_k| ≤ w(polygonal n s, 1/n)`. -/
theorem trd_absIncr_le_modulus {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| ≤ modulus (polygonal n s) (1 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h : ∀ k ∈ range n, |s (k + 1) - s k| ≤ modulus (polygonal n s) (1 / n) := by
    intro k hk
    have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
    rw [← polygonal_grid s hk', ← polygonal_grid s (Nat.le_of_succ_le hk')]
    refine abs_sub_le_modulus' _ ?_
    push_cast
    rw [show ((k : ℝ) + 1) / n - k / n = 1 / n by ring, abs_of_pos (by positivity)]
  calc (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k|
      ≤ (1 / (n : ℝ)) * ∑ _k ∈ range n, modulus (polygonal n s) (1 / n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = modulus (polygonal n s) (1 / n) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-! ### The modulus of continuity of a weakly convergent sequence -/

/-- If `X_n ⇒ L` in `C([0,1], ℝ)`, then for `ε, η > 0` some `δ > 0` has
`P(w(X_n, δ) ≥ ε) ≤ η` for all large `n` (portmanteau for the closed set `{w(·, δ) ≥ ε}`
and `w(f, δ) → 0` for each path; Hansen's step (16.27), p. 594). -/
theorem trd_eventually_modulus_le [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → C(unitInterval, ℝ)}
    {L : Ω' → C(unitInterval, ℝ)} (hX : TendstoInDistribution X atTop L (fun _ => P) Q)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, P {ω | ε ≤ modulus (X n ω) δ} ≤ η := by
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨δ, hδ, hle⟩ := exists_delta_measure_modulus_le (Q.map L) hε
    (ENNReal.half_pos hη.ne')
  set A : Set C(unitInterval, ℝ) := {f | ε ≤ modulus f δ} with hA
  have hAc : IsClosed A := isClosed_le continuous_const (continuous_modulus δ)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hAc
  have hlt : limsup (fun n => (P.map (X n)) A) atTop < η :=
    lt_of_le_of_lt (hlim.trans hle) (ENNReal.half_lt_self hη.ne' hηt)
  refine ⟨δ, hδ, (eventually_lt_of_limsup_lt hlt).mono fun n hn => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) hAc.measurableSet] at hn
  exact hn.le

/-- If `X_n ⇒ L` in `C([0,1], ℝ)` and `δ_n → 0`, then `w(X_n, δ_n) →p 0`. -/
theorem trd_modulus_tendstoInMeasure [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → C(unitInterval, ℝ)}
    {L : Ω' → C(unitInterval, ℝ)} (hX : TendstoInDistribution X atTop L (fun _ => P) Q)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => modulus (X n ω) (δ n)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ₀, hδ₀, hev⟩ := trd_eventually_modulus_le hX hε hη
  filter_upwards [hev, hδ.eventually (ge_mem_nhds hδ₀)] with n hn hn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg (modulus_nonneg _ _)] at hω
  exact hω.trans (modulus_mono _ hn')

/-- Domination: `‖W_n‖ ≤ |E_n|` eventually (for every `ω`) and `E_n →p 0` give `W_n →p 0`. -/
theorem trd_tendstoInMeasure_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {W : ℕ → Ω → E} {B : ℕ → Ω → ℝ} (hB : TendstoInMeasure P B atTop 0)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖W n ω‖ ≤ |B n ω|) : TendstoInMeasure P W atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hB ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans (hn ω)

/-! ### Sample moments of polygonal paths -/

/-- `∫₀^{1/2} f(r) dr`. -/
noncomputable def trdHalfInt (f : C(unitInterval, ℝ)) : ℝ := ∫ r in (0 : ℝ)..1 / 2, pathExt f r

/-- `f ↦ ∫₀^{1/2} f` is continuous on the path space. -/
theorem trd_continuous_halfInt : Continuous trdHalfInt :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f r => pathExt f r) continuous_pathExt_uncurry 0 (1 / 2)

/-- The sample moments `(n⁻¹Σ_{k<n} s_k, n⁻¹Σ_{k<n} (k/n)s_k, n⁻¹Σ_{k<n} s_k²,
n⁻¹Σ_{k<⌊n/2⌋} s_k)`. -/
noncomputable def trdMoments (n : ℕ) (s : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((1 / (n : ℝ)) * ∑ k ∈ range n, s k, (1 / (n : ℝ)) * ∑ k ∈ range n, ((k : ℝ) / n) * s k,
    (1 / (n : ℝ)) * ∑ k ∈ range n, s k ^ 2, (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k)

/-- The path moments `(∫₀¹ f, ∫₀¹ r f(r) dr, ∫₀¹ f², ∫₀^{1/2} f)`. -/
noncomputable def trdPathMoments (f : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  (wInt f, wLinInt f, wSqInt f, trdHalfInt f)

/-- The path moments are continuous. -/
theorem trd_continuous_pathMoments : Continuous trdPathMoments :=
  continuous_wInt.prodMk (continuous_wLinInt.prodMk (continuous_wSqInt.prodMk
    trd_continuous_halfInt))

/-- The sample moments are continuous in the sequence. -/
theorem trd_continuous_moments (n : ℕ) : Continuous (trdMoments n) := by
  unfold trdMoments
  fun_prop

/-- A Riemann-sum bound on `[0, m/T]`: if `|φ(r) − c_k| ≤ B_k` on `[k/T, (k+1)/T]` for each
`k < m`, then `|∫₀^{m/T} φ − (1/T) Σ_{k<m} c_k| ≤ (1/T) Σ_{k<m} B_k` (Hayashi's
`psum_riemann_bound` is the case `m = T`). -/
theorem trd_riemann_bound {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℕ} (hT : 0 < T) (m : ℕ)
    (c B : ℕ → ℝ)
    (h : ∀ k < m, ∀ r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T), |φ r - c k| ≤ B k) :
    |(∫ r in (0 : ℝ)..(m : ℝ) / T, φ r) - (1 / (T : ℝ)) * ∑ k ∈ range m, c k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ range m, B k := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set a : ℕ → ℝ := fun k => (k : ℝ) / T with ha
  have hsum : ∑ k ∈ range m, ∫ r in a k..a (k + 1), φ r = ∫ r in a 0..a m, φ r :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hφ.intervalIntegrable _ _
  have ha0 : a 0 = 0 := by simp [ha]
  rw [ha0] at hsum
  change |(∫ r in (0 : ℝ)..a m, φ r) - _| ≤ _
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

/-- `|∫₀^{1/2} f − n⁻¹Σ_{k<⌊n/2⌋} s_k| ≤ n⁻¹Σ_{k<n}|s_{k+1} − s_k| + ‖f‖/n` for
`f = polygonal n s`. -/
theorem trd_halfInt_sub {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    |trdHalfInt (polygonal n s) - (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k| ≤
      (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| + ‖polygonal n s‖ / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F := polygonal n s
  have hR := trd_riemann_bound (continuous_pathExt F) hn (n / 2) s (fun k => |s (k + 1) - s k|)
    fun k hk r hr => psum_polygonal_near (lt_of_lt_of_le hk (Nat.div_le_self n 2)) s hr
  have hsub : (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), |s (k + 1) - s k| ≤
      (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.div_le_self n 2)) fun _ _ _ => abs_nonneg _) (by positivity)
  have hm2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by
    have := Nat.mul_div_le n 2
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hm2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hsplit : trdHalfInt F = (∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) +
      ∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_pathExt F).intervalIntegrable _ _)
      ((continuous_pathExt F).intervalIntegrable _ _)).symm
  have htail : |∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r| ≤ ‖F‖ / n := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((n / 2 : ℕ) : ℝ) / n) (b := 1 / 2) (f := pathExt F) (C := ‖F‖)
      fun r _ => by rw [Real.norm_eq_abs]; exact abs_pathExt_le F r
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hd : |1 / 2 - ((n / 2 : ℕ) : ℝ) / n| ≤ 1 / n := by
      have hup : ((n / 2 : ℕ) : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      have hlo : (1 : ℝ) / 2 - 1 / n ≤ ((n / 2 : ℕ) : ℝ) / n := by
        rw [show (1 : ℝ) / 2 - 1 / n = ((n : ℝ) / 2 - 1) / n by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le
      rw [abs_le]
      constructor <;> linarith [one_div_pos.2 hnpos]
    calc ‖F‖ * |1 / 2 - ((n / 2 : ℕ) : ℝ) / n| ≤ ‖F‖ * (1 / n) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖F‖ / n := by ring
  rw [hsplit]
  calc |(∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) +
        (∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r) -
        (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k|
      ≤ |(∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) -
          (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k| +
        |∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r| := by
        rw [add_sub_right_comm]; exact abs_add_le _ _
    _ ≤ _ := add_le_add (hR.trans hsub) htail

/-- The sample moments of `s` are within `(2‖F‖ + 1) D + ‖F‖/n` of the path moments of
`F = polygonal n s`, `D = n⁻¹Σ_{k<n}|s_{k+1} − s_k|`. -/
theorem trd_moments_sub_le {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    ‖trdMoments n s - trdPathMoments (polygonal n s)‖ ≤
      (2 * ‖polygonal n s‖ + 1) * ((1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k|)
        + ‖polygonal n s‖ / n := by
  set F := polygonal n s
  set D := (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hFn : 0 ≤ ‖F‖ / n := by positivity
  have h0 := psum_wInt_sub hn s
  have h1 := psum_wLinInt_sub hn s
  have h2 := psum_wSqInt_sub hn s
  have h3 := trd_halfInt_sub hn s
  simp only [trdMoments, trdPathMoments, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith

/-- **Joint convergence of a polygonal path and its sample moments.** If
`F_n = polygonal n (s_n) ⇒ L` in `C([0,1], ℝ)`, then
`(F_n, trdMoments n s_n) ⇒ (L, trdPathMoments L)`. -/
theorem trd_joint_of_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)}
    {s : ℕ → Ω → ℕ → ℝ} (hs : ∀ n k, Measurable fun ω => s n ω k)
    (hF : TendstoInDistribution (fun n ω => polygonal n (s n ω)) atTop L (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (polygonal n (s n ω), trdMoments n (s n ω))) atTop
      (fun x => (L x, trdPathMoments (L x))) (fun _ => P) Q := by
  have hΦ := hF.continuous_comp (g := fun f => (f, trdPathMoments f))
    (continuous_id.prodMk trd_continuous_pathMoments)
  have hw := trd_modulus_tendstoInMeasure hF (δ := fun n => 1 / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat
  have hOp : IsOpOne P (fun n ω => 2 * ‖polygonal n (s n ω)‖ + 1) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => 2 * ‖f‖ + 1) (by fun_prop))
  have hOp' : IsOpOne P (fun n ω => ‖polygonal n (s n ω)‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  have hE1 := stochorder_isop_mul_isOpOne hw hOp
  have hE2 := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P)
    (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat) hOp'
  have hE := stochorder_isop_add hE1 hE2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hΦ
    (trd_tendstoInMeasure_of_norm_le hE ?_) fun n => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn ω
    simp only [Pi.sub_apply, Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero]
    refine max_le (abs_nonneg _) ?_
    have hb := trd_moments_sub_le hn (s n ω)
    simp only [Prod.norm_def] at hb
    refine hb.trans (le_trans ?_ (le_abs_self _))
    have hD := trd_absIncr_le_modulus hn (s n ω)
    have hF0 : 0 ≤ 2 * ‖polygonal n (s n ω)‖ + 1 := by positivity
    calc (2 * ‖polygonal n (s n ω)‖ + 1) *
          ((1 / (n : ℝ)) * ∑ k ∈ range n, |s n ω (k + 1) - s n ω k|) +
          ‖polygonal n (s n ω)‖ / n
        ≤ (2 * ‖polygonal n (s n ω)‖ + 1) * modulus (polygonal n (s n ω)) (1 / n) +
          ‖polygonal n (s n ω)‖ / n := by gcongr
      _ = modulus (polygonal n (s n ω)) (1 / n) * (2 * ‖polygonal n (s n ω)‖ + 1) +
          1 / (n : ℝ) * ‖polygonal n (s n ω)‖ := by ring
  · exact ((measurable_polygonal_comp (hs n) n).prodMk
      ((trd_continuous_moments n).measurable.comp (measurable_pi_iff.2 (hs n)))).aemeasurable

/-! ### §16.6: the sample mean and the sub-sample means -/

/-- Hansen, §16.6, p. 555: `n^{−1/2} Ȳ_n = ∫₀¹ Z_n →d ∫₀¹ B` with `B = λW`, for the sample mean
`Ȳ_n = n⁻¹ Σ_{t<n} Y_t`, given the FCLT `Z_n ⇒ λW` (any initial value). -/
theorem trd_sampleMean [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * lagMean n (fun k => Y k ω)) atTop
      (fun f => wInt (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.1)
    (by fun_prop)
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => rfl)
  simp only [Function.comp_apply, trdMoments, lagMean]
  rw [← Finset.sum_div]
  ring

/-- Hansen, §16.6, p. 556: the sub-sample means `Ȳ_{1n} = (n/2)⁻¹ Σ_{t=0}^{n/2−1} Y_t` and
`Ȳ_{2n} = (n/2)⁻¹ Σ_{t=n/2}^{n−1} Y_t` (`n/2` rounded down in the summation limits) satisfy,
jointly, `n^{−1/2}(Ȳ_{1n}, Ȳ_{2n}) →d (2∫₀^{1/2} B, 2∫_{1/2}^1 B)`. -/
theorem trd_subsampleMeans [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((√(n : ℝ))⁻¹ * (((n : ℝ) / 2)⁻¹ * ∑ t ∈ range (n / 2), Y t ω),
        (√(n : ℝ))⁻¹ * (((n : ℝ) / 2)⁻¹ * ∑ t ∈ Ico (n / 2) n, Y t ω))) atTop
      (fun f => (2 * ∫ r in (0 : ℝ)..1 / 2, pathExt (lam • f) r,
        2 * ∫ r in (1 / 2 : ℝ)..1, pathExt (lam • f) r)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ =>
    (2 * p.2.2.2.2, 2 * (p.2.1 - p.2.2.2.2))) (by fun_prop)
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, trdMoments]
    rw [Finset.sum_Ico_eq_sub _ (Nat.div_le_self n 2), ← Finset.sum_div, ← Finset.sum_div]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hn' : (n : ℝ) ≠ 0 := by positivity
    ext <;> simp only <;> field_simp
  · simp only [Function.comp_apply, trdPathMoments, trdHalfInt, wInt]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
      ((continuous_pathExt (lam • f)).intervalIntegrable _ _)
      ((continuous_pathExt (lam • f)).intervalIntegrable _ _)
    rw [← h]
    ring_nf

/-! ### The trend regression -/

/-- The trend-regression coefficients as a function of the sample moments `m` and the
deterministic quantities `K = ((n − 1)/(2n), 12n²/(n² − 1), 1/n)`:
`d = K₂(m₁ − K₁m₀)`, `α = m₀ − d K₁`. -/
noncomputable def trdTrendCoef (m : ℝ × ℝ × ℝ × ℝ) (K : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (m.1 - K.2.1 * (m.2.1 - K.1 * m.1) * K.1, K.2.1 * (m.2.1 - K.1 * m.1))

/-- `trdTrendCoef` is continuous. -/
theorem trd_continuous_trendCoef : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    trdTrendCoef p.1 p.2 := by
  unfold trdTrendCoef
  fun_prop

/-- The trend-regression coefficients of `ξ_t` on `(1, t)`, `t = 0, …, n − 1`, scaled as in
Hansen (p. 557), `(n^{−1/2} α̂, n^{1/2} δ̂)`, are `trdTrendCoef` of the sample moments of
`ξ/√n`. -/
theorem trd_trend_coef_eq {n : ℕ} (hn : 2 ≤ n) (ξ : ℕ → ℝ) :
    (trendIntercept n ξ / √(n : ℝ), √(n : ℝ) * trendSlope n ξ) =
      trdTrendCoef (trdMoments n (fun k => ξ k / √(n : ℝ)))
        (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hrr : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have e1 : ∑ k ∈ range n, ξ k / √(n : ℝ) = (∑ k ∈ range n, ξ k) / √(n : ℝ) :=
    (Finset.sum_div _ _ _).symm
  have e2 : ∑ k ∈ range n, ((k : ℝ) / n) * (ξ k / √(n : ℝ)) =
      (∑ k ∈ range n, (k : ℝ) * ξ k) / ((n : ℝ) * √(n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  simp only [trdTrendCoef, trdMoments, trendIntercept, trendSlope, lagMean, e1, e2]
  generalize ∑ k ∈ range n, ξ k = A
  generalize ∑ k ∈ range n, (k : ℝ) * ξ k = B
  generalize √(n : ℝ) = r at hr hrr
  rw [hrr]
  have h1 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (r ^ 2) ^ 2 - 1 ≠ 0 := by nlinarith
  ext <;> simp only <;> field_simp

/-- Hansen, §16.6, p. 557: the trend-regression design matrix, `X_t = (1, t)`, `t = 0, …, n − 1`,
`D_n = diag(1, n)`: `D_n⁻¹(n⁻¹ Σ X_t X_t')D_n⁻¹ → ∫₀¹ X X' = [[1, 1/2], [1/2, 1/3]]`
entrywise (`n⁻²Σ t → 1/2`, `n⁻³Σ t² → 1/3`; Hansen's Theorem 14.36). -/
theorem trd_design_limit :
    Tendsto (fun n : ℕ => ((1 / (n : ℝ) ^ 2) * ∑ t ∈ range n, (t : ℝ),
      (1 / (n : ℝ) ^ 3) * ∑ t ∈ range n, (t : ℝ) ^ 2)) atTop (𝓝 (1 / 2, 1 / 3)) := by
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 1 / 2 - (1 / 2) * (1 / (n : ℝ))) atTop
      (𝓝 (1 / 2 - 1 / 2 * 0)) := tendsto_const_nhds.sub (hinv.const_mul _)
  have h2 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) * (2 - 1 / (n : ℝ)) / 6) atTop
      (𝓝 ((1 - 0) * (2 - 0) / 6)) :=
    ((tendsto_const_nhds.sub hinv).mul (tendsto_const_nhds.sub hinv)).div_const 6
  rw [mul_zero, sub_zero] at h1
  rw [show ((1 : ℝ) - 0) * (2 - 0) / 6 = 1 / 3 by norm_num] at h2
  refine Tendsto.prodMk_nhds (h1.congr' ?_) (h2.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [smom_sum_id]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [smom_sum_sq]
    field_simp

/-- Hansen, §16.6, p. 557: `(∫₀¹ X X')⁻¹ = [[4, −6], [−6, 12]]` for `X(r) = (1, r)`, so
`(∫XX')⁻¹ ∫XB = (∫(4 − 6r)B, ∫(−6 + 12r)B) = (detrendA B, detrendD B)` (Hayashi's (9.2.17)). -/
theorem trd_design_inv :
    !![(1 : ℝ), 1 / 2; 1 / 2, 1 / 3] * !![(4 : ℝ), -6; -6, 12] = 1 ∧
      ∀ f : C(unitInterval, ℝ), Matrix.mulVec !![(4 : ℝ), -6; -6, 12] ![wInt f, wLinInt f] =
        ![detrendA f, detrendD f] := by
  refine ⟨?_, fun f => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, detrendA, detrendD]
    ring

/-- Hansen, §16.6, p. 557: in the regression of `Y_t` on `X_t = (1, t)`, `t = 0, …, n − 1`,
`n^{−1/2} D_n β̂ = (n^{−1/2} β̂₀, n^{1/2} β̂₁) →d (∫XX')⁻¹∫XB = (∫(4 − 6r)B, ∫(−6 + 12r)B)`
(`trd_design_inv`), given the FCLT `Z_n ⇒ B = λW`. -/
theorem trd_trend_regression [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (trendIntercept n (fun k => Y k ω) / √(n : ℝ),
      √(n : ℝ) * trendSlope n (fun k => Y k ω))) atTop
      (fun f => (detrendA (lam • f), detrendD (lam • f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hm := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2)
    continuous_snd
  have hcst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))) atTop
      (fun _ => ((1 : ℝ) / 2, (12 : ℝ), (0 : ℝ))) :=
    p92_tendstoInMeasure_const p92_tendsto_nuis
  have hK := hm.prodMk_of_tendstoInMeasure_const _ _ _ hcst fun _ => aemeasurable_const
  have hM := hK.continuous_comp trd_continuous_trendCoef
  have hM' := hM.congr (T := fun f => (detrendA (lam • f), detrendD (lam • f)))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
    simp only [Function.comp_apply, trdTrendCoef, trdPathMoments, detrendA, detrendD]
    ext <;> simp only <;> ring)
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · have hc : Continuous fun ξ : ℕ → ℝ => (trendIntercept n ξ / √(n : ℝ),
        √(n : ℝ) * trendSlope n ξ) := by
      unfold trendIntercept trendSlope lagMean
      fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hY)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    funext ω
    exact (trd_trend_coef_eq hn (fun k => Y k ω)).symm

/-! ### Theorem 16.5: demeaning and detrending -/

/-- `idPath` is the identity: `idPath r = r`. -/
theorem trd_idPath_apply (t : unitInterval) : idPath t = (t : ℝ) := rfl

/-- The Brownian bridge path `V(r) = f(r) − r f(1)` (Hansen, p. 558, `V = B − rB(1)`). -/
noncomputable def trdBridge (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) := f - f 1 • idPath

/-- The bridge map is continuous on the path space. -/
theorem trd_continuous_bridge : Continuous trdBridge :=
  continuous_id.sub (Continuous.smul (f := fun f : C(unitInterval, ℝ) => f 1)
    (g := fun _ => idPath) (continuous_eval_const 1) continuous_const)

/-- Hansen, p. 558: `V(0) = B(0)` (so `V(0) = 0` for a Brownian motion, `trd_bridge_zero_ae`). -/
theorem trd_bridge_zero (f : C(unitInterval, ℝ)) : trdBridge f 0 = f 0 := by
  simp [trdBridge, trd_idPath_apply]

/-- Hansen, p. 558: `V(1) = 0`. -/
theorem trd_bridge_one (f : C(unitInterval, ℝ)) : trdBridge f 1 = 0 := by
  simp [trdBridge, trd_idPath_apply]

/-- Hansen, p. 558: `V(0) = 0` almost surely for `B = λW`. -/
theorem trd_bridge_zero_ae [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (lam : ℝ) : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), trdBridge (lam • f) 0 = 0 := by
  filter_upwards [def_9_3_zero] with f hf
  simp [trd_bridge_zero, hf]

/-- The bridge map is homogeneous: `V` of `λW` is `λ` times the standard Brownian bridge. -/
theorem trd_bridge_smul (c : ℝ) (f : C(unitInterval, ℝ)) :
    trdBridge (c • f) = c • trdBridge f := by
  ext t
  simp only [trdBridge, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Hansen, p. 558: the demeaned Brownian motion has `∫₀¹ B* = 0` (Hayashi's
`wInt_demeanPath`). -/
theorem trd_wInt_demeanPath (f : C(unitInterval, ℝ)) : wInt (demeanPath f) = 0 :=
  wInt_demeanPath f

/-- Hansen, **Theorem 16.5.1** (p. 558): the demeaned process
`Z_n*(r) = n^{−1/2}(Y_{⌊nr⌋} − Ȳ_n)` (polygonal version) converges in distribution to the
demeaned Brownian motion `B*(r) = B(r) − ∫₀¹ B`, given the FCLT `Z_n ⇒ B = λW`. -/
theorem theorem_16_5_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - lagMean n (fun j => Y j ω)) / √(n : ℝ)))
      atTop (fun f => demeanPath (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ =>
    p.1 - ContinuousMap.const unitInterval p.2.1)
    (continuous_fst.sub (ContinuousMap.continuous_const'.comp
      (continuous_fst.comp continuous_snd)))
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => rfl)
  simp only [Function.comp_apply, trdMoments]
  rw [← trd_polygonal_const n, ← polygonal_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply, lagMean]
  rw [← Finset.sum_div]
  ring

/-- The detrended residual, scaled: `ξ_k^τ/√n = ξ_k/√n − n^{−1/2}α̂ − (n^{1/2}δ̂)(k/n)`. -/
theorem trd_detrendSeq_div {n : ℕ} (hn : 0 < n) (ξ : ℕ → ℝ) (k : ℕ) :
    detrendSeq n ξ k / √(n : ℝ) = ξ k / √(n : ℝ) - trendIntercept n ξ / √(n : ℝ) -
      √(n : ℝ) * trendSlope n ξ * ((k : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hrr : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn'.le).symm
  simp only [detrendSeq]
  generalize trendIntercept n ξ = I
  generalize trendSlope n ξ = S
  generalize √(n : ℝ) = r at hr hrr
  rw [hrr]
  field_simp

/-- Hansen, **Theorem 16.5.2** (p. 558): the detrended process
`Z_n**(r) = n^{−1/2}(Y_{⌊nr⌋} − X_{⌊nr⌋}'β̂)`, `X_t = (1, t)` (polygonal version, Hayashi's
`detrendSeq`), converges in distribution to the detrended Brownian motion
`B**(r) = B(r) − X(r)'(∫XX')⁻¹∫XB` (Hayashi's `detrendPath`, `trd_design_inv`), given the FCLT
`Z_n ⇒ B = λW`. -/
theorem theorem_16_5_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => detrendSeq n (fun j => Y j ω) k / √(n : ℝ)))
      atTop (fun f => detrendPath (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hcst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))) atTop
      (fun _ => ((1 : ℝ) / 2, (12 : ℝ), (0 : ℝ))) :=
    p92_tendstoInMeasure_const p92_tendsto_nuis
  have hK := hJ.prodMk_of_tendstoInMeasure_const _ _ _ hcst fun _ => aemeasurable_const
  have hTC : Continuous fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      trdTrendCoef q.1.2 q.2 :=
    trd_continuous_trendCoef.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hM := hK.continuous_comp (g := fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) => q.1.1 - ContinuousMap.const unitInterval (trdTrendCoef q.1.2 q.2).1 -
        (trdTrendCoef q.1.2 q.2).2 • idPath)
    (((continuous_fst.comp continuous_fst).sub (ContinuousMap.continuous_const'.comp
      (continuous_fst.comp hTC))).sub ((continuous_snd.comp hTC).smul continuous_const))
  have hlim : ∀ g : C(unitInterval, ℝ), trdTrendCoef (trdPathMoments g) (1 / 2, 12, 0) =
      (detrendA g, detrendD g) := fun g => by
    simp only [trdTrendCoef, trdPathMoments, detrendA, detrendD]
    ext <;> simp only <;> ring
  have hM' := hM.congr (T := fun f => detrendPath (lam • f))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
      simp only [Function.comp_apply, hlim]
      rfl)
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · have hc : ∀ k, Continuous fun ξ : ℕ → ℝ => detrendSeq n ξ k / √(n : ℝ) := fun k => by
      unfold detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact (measurable_polygonal_comp (fun k => (hc k).measurable.comp
      (measurable_pi_iff.2 hY)) n).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    funext ω
    simp only [Function.comp_apply]
    rw [← trd_trend_coef_eq hn, ← trd_polygonal_const n,
      ← trd_polygonal_grid_id (by omega : 0 < n), ← polygonal_smul, ← polygonal_sub,
      ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [trd_detrendSeq_div (by omega : 0 < n)]

/-- The first-difference detrending map `f ↦ f − f(0) − r(f(1) − f(0))` on paths. -/
noncomputable def trdFirstDiffDetrend (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - ContinuousMap.const unitInterval (f 0) - (f 1 - f 0) • idPath

/-- First-difference detrending is continuous on the path space. -/
theorem trd_continuous_firstDiffDetrend : Continuous trdFirstDiffDetrend :=
  (continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))).sub
    (Continuous.smul (f := fun f : C(unitInterval, ℝ) => f 1 - f 0) (g := fun _ => idPath)
      ((continuous_eval_const 1).sub (continuous_eval_const 0)) continuous_const)

/-- Hansen, **Theorem 16.5.3** (p. 558): the first-difference detrended process
`Z̃_n(r) = n^{−1/2}(Y_{⌊nr⌋} − Y_0 − (⌊nr⌋/n)(Y_n − Y_0))` (polygonal version) converges in
distribution to the Brownian bridge `V(r) = B(r) − rB(1)`, given the FCLT `Z_n ⇒ B = λW`. The
polygonal path of `Z̃_n` is exactly `trdFirstDiffDetrend Z_n`, so this is continuous mapping. -/
theorem theorem_16_5_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - Y 0 ω - (k / n) * (Y n ω - Y 0 ω)) / √(n : ℝ)))
      atTop (fun f => trdBridge (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := hF.continuous_comp trd_continuous_firstDiffDetrend
  have hM' := hM.congr (T := fun f => trdBridge (lam • f))
    (fun _ => ae_of_all _ fun _ => rfl) (by
      filter_upwards [def_9_3_zero] with f hf
      ext t
      simp [trdFirstDiffDetrend, trdBridge, hf])
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · exact (measurable_polygonal_comp (fun k => ((((hY k).sub (hY 0)).sub
      (measurable_const.mul ((hY n).sub (hY 0)))).div_const _)) n).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    funext ω
    simp only [Function.comp_apply, trdFirstDiffDetrend, polygonal_zero_point,
      polygonal_one_point]
    rw [← trd_polygonal_const n, ← trd_polygonal_grid_id hn, ← polygonal_smul, ← polygonal_sub,
      ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Hansen, **Theorem 16.5** (p. 558) for a random walk `Y_t = Y_0 + e_1 + ⋯ + e_t` with
strictly stationary ergodic martingale-difference increments (Theorem 16.1, `psp_initial`):
all three conclusions hold with `B = σW`, `σ² = E e_t²`. -/
theorem theorem_16_5_rw [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ Finset.range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - lagMean n (fun j => Y j ω)) / √(n : ℝ))) atTop
      (fun f => demeanPath (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => detrendSeq n (fun j => Y j ω) k / √(n : ℝ))) atTop
      (fun f => detrendPath (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - Y 0 ω - (k / n) * (Y n ω - Y 0 ω)) / √(n : ℝ))) atTop
      (fun f => trdBridge (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure := by
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hYm : ∀ k, Measurable (Y k) := fun k => by
    rw [show Y k = fun ω => Y 0 ω + ∑ i ∈ Finset.range k, e i ω from funext (hY k)]
    exact hY0.add (Finset.measurable_sum _ fun i _ => hgm i)
  have hF := psp_initial hmds hst herg hL hσ hY0 hY
  exact ⟨theorem_16_5_1 hYm _ hF, theorem_16_5_2 hYm _ hF, theorem_16_5_3 hYm _ hF⟩

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample covariances of a non-stationary and a stationary series

Hansen, *Econometrics* (2022), §16.11, Theorem 16.12 (p. 564), proof in §16.22 (p. 594).

Scalar version with polygonal paths: if `X_n = polygonal n (X_t/d_n) ⇒ L` in `C([0,1], ℝ)`
(the limit is then automatically continuous, Hansen's "`X(r)` almost surely continuous") and
`u_t` is strictly stationary, ergodic, integrable and mean zero, then
`C_n = n⁻¹ Σ_{t<n} (X_t/d_n) u_t →p 0` (`theorem_16_12`).

The proof is Hansen's block argument. With `N` blocks `[jn/N, (j+1)n/N)`,
`|Σ X_t u_t/d_n| ≤ ‖X_n‖ Σ_j (|S_{b_{j+1}}| + |S_{b_j}|) + w(X_n, 1/N) Σ|u_t|`
(`cov16_block_bound`, `S_m = Σ_{t<m} u_t`); `n⁻¹|S_{m_n}| → 0` almost surely for every
`m_n ≤ n` by the ergodic theorem (`cov16_tendsto_div_of_le`); `n⁻¹Σ|u_t| → E|u_t|`; `‖X_n‖` is
`O_p(1)` and the modulus `w(X_n, δ)` is small with high probability for small `δ`
(`trd_eventually_modulus_le`, the portmanteau theorem).

Instance: `theorem_16_12_rw`, `X_t` a random walk with strictly stationary ergodic
martingale-difference increments (Theorem 16.1), `d_n = √n`, `u_t` the increments themselves.
Departures: scalar `X_t` (Hansen's `D_n⁻¹X_t` is a vector); polygonal instead of step paths;
the sum runs over `t = 0, …, n − 1`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The block decomposition -/

/-- Splitting a sum over `t < Jn/N` into the blocks `[jn/N, (j+1)n/N)`, `j < J`. -/
theorem cov16_sum_blocks (f : ℕ → ℝ) (n N J : ℕ) :
    ∑ t ∈ range (J * n / N), f t =
      ∑ j ∈ range J, ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), f t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _
      (Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ J)))]

/-- Hansen, p. 594, the deterministic block bound: if `|x_t| ≤ R` for `t ≤ n` and
`|x_t − x_{t'}| ≤ w` whenever `t' ≤ t ≤ n`, `t − t' ≤ n/N`, then
`|Σ_{t<n} x_t u_t| ≤ R Σ_{j<N} (|S_{(j+1)n/N}| + |S_{jn/N}|) + w Σ_{t<n} |u_t|`. -/
theorem cov16_block_bound {n N : ℕ} (hN : 0 < N) (x u : ℕ → ℝ) {R w : ℝ}
    (hR : ∀ t ≤ n, |x t| ≤ R)
    (hw : ∀ t t', t' ≤ t → t ≤ n → (t : ℝ) - t' ≤ n / N → |x t - x t'| ≤ w) :
    |∑ t ∈ range n, x t * u t| ≤
      R * ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t| +
        |∑ t ∈ range (j * n / N), u t|) + w * ∑ t ∈ range n, |u t| := by
  have hNn : N * n / N = n := Nat.mul_div_cancel_left n hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 (Nat.zero_le n))
  have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ range n, f t =
      ∑ j ∈ range N, ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), f t := fun f => by
    rw [← cov16_sum_blocks, hNn]
  rw [hsplit (fun t => x t * u t), hsplit (fun t => |u t|), mul_sum, mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
  have hab : j * n / N ≤ (j + 1) * n / N :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
  have hbn : (j + 1) * n / N ≤ n := Nat.div_le_of_le_mul (by nlinarith)
  have e : ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), x t * u t =
      x (j * n / N) * (∑ t ∈ range ((j + 1) * n / N), u t - ∑ t ∈ range (j * n / N), u t) +
        ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), (x t - x (j * n / N)) * u t := by
    rw [← sum_Ico_eq_sub _ hab, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hR _ (hab.trans hbn)) (abs_sub _ _) (abs_nonneg _) hR0
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨hat, htb⟩ := Finset.mem_Ico.1 ht
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right (hw t _ hat (htb.le.trans hbn) ?_) (abs_nonneg _)
    have h1 : (t : ℝ) + 1 ≤ ((j + 1) * n / N : ℕ) := by exact_mod_cast htb
    have h2 : (((j + 1) * n / N : ℕ) : ℝ) ≤ (((j + 1) * n : ℕ) : ℝ) / N := Nat.cast_div_le
    have h3 : (((j * n : ℕ)) : ℝ) < ((j * n / N : ℕ) : ℝ) * N + N := by
      exact_mod_cast Nat.lt_div_mul_add hN
    rw [le_div_iff₀ hNr]
    have h4 : ((t : ℝ) + 1) * N ≤ (((j + 1) * n : ℕ) : ℝ) := by
      rw [← le_div_iff₀ hNr]; exact h1.trans h2
    push_cast at h3 h4
    nlinarith

/-- If `a_m/m → 0` then `|a_{m_n}|/n → 0` for every `m_n ≤ n`. -/
theorem cov16_tendsto_div_of_le (a : ℕ → ℝ)
    (ha : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * a k) atTop (𝓝 0))
    (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) : Tendsto (fun n => |a (m n)| / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (by positivity)
  set C := ∑ k ∈ range (m0 + 1), |a k| with hC
  have hC0 : 0 ≤ C := sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases le_or_gt (m0 + 1) (m n) with h | h
  · have hmn : (0 : ℝ) < m n := by exact_mod_cast (by omega : 0 < m n)
    have h1 := hm0 (m n) (by omega)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hmn] at h1
    have h2 : |a (m n)| < ε / 2 * m n := by
      rw [inv_mul_lt_iff₀ hmn] at h1; linarith
    have h3 : (m n : ℝ) ≤ n := by exact_mod_cast hm n
    rw [div_lt_iff₀ hnpos]
    nlinarith
  · have h1 : |a (m n)| ≤ C := single_le_sum (f := fun k => |a k|)
      (fun k _ => abs_nonneg _) (Finset.mem_range.2 h)
    rw [div_lt_iff₀ hnpos]
    have h2 : 2 * C < ε * N := by rw [div_lt_iff₀ hε] at hN; linarith
    nlinarith

/-! ### Theorem 16.12 -/

/-- Hansen, **Theorem 16.12** (p. 564; proof p. 594), scalar: if
`X_n = polygonal n (X_t/d_n) ⇒ L` in `C([0,1], ℝ)` and `u_t` is strictly stationary, ergodic,
with `E|u_t| < ∞` and `E u_t = 0`, then `C_n = n⁻¹ Σ_{t<n} (X_t/d_n) u_t →p 0`. -/
theorem theorem_16_12 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)} {X u : ℕ → Ω → ℝ} {d : ℕ → ℝ}
    (hu : ∀ t, Measurable (u t))
    (hF : TendstoInDistribution (fun n ω => polygonal n (fun k => X k ω / d n)) atTop L
      (fun _ => P) Q)
    (hst : IsStrictlyStationary P u) (herg : IsErgodicProc P u) (hint : Integrable (u 0) P)
    (h0 : ∫ ω, u 0 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω)
      atTop 0 := by
  set F : ℕ → Ω → C(unitInterval, ℝ) := fun n ω => polygonal n (fun k => X k ω / d n) with hFd
  set E1 := ∫ ω, |u 0 ω| ∂P with hE1
  have hE10 : 0 ≤ E1 := integral_nonneg fun _ => abs_nonneg _
  set K := E1 + 1 with hK
  have hK0 : 0 < K := by linarith
  -- the ergodic theorem: `S_m/m → 0` and `n⁻¹ Σ |u_t| → E|u_t|`
  have hS := ergthm_ae hu hst herg hint
  rw [h0] at hS
  have hB := (ergthm_comp hu hst herg (f := fun x => |x|) continuous_abs.measurable
    hint.abs).2
  have hOp : IsOpOne P (fun n ω => ‖F n ω‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Eventually.of_forall fun _ => le_top
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  -- the modulus of continuity
  obtain ⟨δ, hδ, hw⟩ := trd_eventually_modulus_le hF (ε := ε / (2 * K)) (by positivity) hη3
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hNδ : 1 / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hNr]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  -- the block sums: `T_n = n⁻¹ Σ_j (|S_{b_{j+1}}| + |S_{b_j}|) → 0`
  set T : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t ω| / n +
    |∑ t ∈ range (j * n / N), u t ω| / n) with hT
  have hSm : ∀ m, Measurable fun ω => ∑ t ∈ range m, u t ω := fun m =>
    Finset.measurable_sum _ fun t _ => hu t
  have hTm : TendstoInMeasure P T atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact (Finset.measurable_sum _ fun j _ =>
        ((continuous_abs.measurable.comp (hSm _)).div_const _).add
        ((continuous_abs.measurable.comp (hSm _)).div_const _)).aestronglyMeasurable
    · filter_upwards [hS] with ω hω
      have ha : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ t ∈ range k, u t ω) atTop (𝓝 0) := by
        refine hω.congr fun k => ?_
        simp [sampleMean]
      have hsum := tendsto_finsetSum (range N) fun j hj =>
        (cov16_tendsto_div_of_le _ ha (fun n => (j + 1) * n / N) fun n =>
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (Finset.mem_range.1 hj))).add
        (cov16_tendsto_div_of_le _ ha (fun n => j * n / N) fun n =>
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (Finset.mem_range.1 hj).le))
      simp only [add_zero, sum_const_zero] at hsum
      exact hsum
  have hTF := stochorder_isop_mul_isOpOne hTm hOp
  rw [tendstoInMeasure_iff_norm] at hTF
  have hev1 := (ENNReal.tendsto_nhds_zero.1 (hTF (ε / 2) (by positivity))) (η / 3) hη3
  rw [tendstoInMeasure_iff_dist] at hB
  have hev3 := (ENNReal.tendsto_nhds_zero.1 (hB 1 one_pos)) (η / 3) hη3
  filter_upwards [hev1, hw, hev3, eventually_ge_atTop N] with n h1 h2 h3 hnN
  have hn : 0 < n := lt_of_lt_of_le hNpos hnN
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc P {ω | ε ≤ ‖(1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω - (0 : Ω → ℝ) ω‖}
      ≤ P ({ω | ε / 2 ≤ ‖T n ω * ‖F n ω‖ - (0 : Ω → ℝ) ω‖} ∪
          {ω | ε / (2 * K) ≤ modulus (F n ω) δ} ∪
          {ω | 1 ≤ dist (sampleMean (fun t ω => |u t ω|) n ω) E1}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.zero_apply, sub_zero,
          Real.norm_eq_abs] at hc hω
        obtain ⟨⟨c1, c2⟩, c3⟩ := hc
        set B := sampleMean (fun t ω => |u t ω|) n ω with hBd
        have hB0 : 0 ≤ B := by
          simp only [hBd, sampleMean, smul_eq_mul]
          exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
        have hBK : B ≤ K := by
          rw [Real.dist_eq] at c3
          have := (abs_lt.1 c3).2
          linarith
        have hBe : B = (1 / (n : ℝ)) * ∑ t ∈ range n, |u t ω| := by
          simp only [hBd, sampleMean, smul_eq_mul, one_div]
        -- the deterministic bound
        have hbound := cov16_block_bound hNpos (fun t => X t ω / d n) (fun t => u t ω)
          (n := n) (R := ‖F n ω‖) (w := modulus (F n ω) (1 / N))
          (fun t ht => psum_abs_le_norm (T := n) ht (fun k => X k ω / d n))
          fun t t' htt ht hd => by
            rw [← polygonal_grid (fun k => X k ω / d n) ht,
              ← polygonal_grid (fun k => X k ω / d n) (htt.trans ht)]
            refine abs_sub_le_modulus' _ ?_
            change |(t : ℝ) / n - t' / n| ≤ 1 / N
            rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith [(Nat.cast_le.2 htt :
              (t' : ℝ) ≤ t)]) hnr.le), div_le_iff₀ hnr, one_div_mul_eq_div]
            exact hd
        have hmod : modulus (F n ω) (1 / N) ≤ modulus (F n ω) δ := modulus_mono _ hNδ
        have hm0 : 0 ≤ modulus (F n ω) (1 / N) := modulus_nonneg _ _
        have hTe : (1 / (n : ℝ)) * ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t ω| +
            |∑ t ∈ range (j * n / N), u t ω|) = T n ω := by
          simp only [hT, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          field_simp
        have hC : |(1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω| ≤
            ‖F n ω‖ * T n ω + modulus (F n ω) (1 / N) * B := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), ← hTe, hBe]
          calc 1 / (n : ℝ) * |∑ t ∈ range n, X t ω / d n * u t ω|
              ≤ 1 / (n : ℝ) * (‖F n ω‖ * ∑ j ∈ range N,
                  (|∑ t ∈ range ((j + 1) * n / N), u t ω| +
                  |∑ t ∈ range (j * n / N), u t ω|) +
                  modulus (F n ω) (1 / N) * ∑ t ∈ range n, |u t ω|) :=
                mul_le_mul_of_nonneg_left hbound (by positivity)
            _ = _ := by ring
        have hT0 : 0 ≤ T n ω := sum_nonneg fun _ _ => add_nonneg (by positivity)
          (by positivity)
        have c1' : ‖F n ω‖ * T n ω < ε / 2 := by
          rw [mul_comm]; exact (le_abs_self _).trans_lt c1
        have c2' : modulus (F n ω) (1 / N) * B < ε / 2 := by
          calc modulus (F n ω) (1 / N) * B ≤ modulus (F n ω) δ * K :=
                mul_le_mul hmod hBK hB0 (modulus_nonneg _ _)
            _ < ε / (2 * K) * K := mul_lt_mul_of_pos_right c2 hK0
            _ = ε / 2 := by field_simp
        linarith
    _ ≤ P {ω | ε / 2 ≤ ‖T n ω * ‖F n ω‖ - (0 : Ω → ℝ) ω‖} +
          P {ω | ε / (2 * K) ≤ modulus (F n ω) δ} +
          P {ω | 1 ≤ dist (sampleMean (fun t ω => |u t ω|) n ω) E1} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add h1 h2) h3
    _ = η := ENNReal.add_thirds η

/-- Hansen, **Theorem 16.12**, instance: `X_t = Σ_{i<t} e_i` a random walk with strictly
stationary ergodic martingale-difference increments, `E e_t² ∈ (0, ∞)`, `d_n = √n` (the FCLT is
Theorem 16.1, `theorem_16_1`) and `u_t = e_t`: `n^{−3/2} Σ_{t<n} X_t e_t →p 0`. -/
theorem theorem_16_12_rw [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (1 / (n : ℝ)) *
      ∑ t ∈ range n, ((∑ i ∈ range t, e i ω) / √(n : ℝ)) * e t ω) atTop 0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  exact theorem_16_12 (X := fun t ω => ∑ i ∈ range t, e i ω) (d := fun n => √(n : ℝ)) hgm
    (theorem_16_1 hmds hst herg hL hσ) hst herg (hmds.2.1 0) (mds_integral_eq_zero hmds 0)

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The KPSS stationarity test

Hansen, *Econometrics* (2022), §16.14, pp. 570–573: the KPSS statistics and Theorem 16.15.

Under the null, `Y_t = µ + u_t`, `t = 0, …, n − 1`. The demeaned residuals `ê_t = Y_t − Ȳ_n` have
partial sums `Ŝ_k = Σ_{t<k} ê_t = S_k − (k/n)S_n` with `S_k = Σ_{t<k} u_t` (`kpss_partial_eq`),
so the polygonal path of `Ŝ/√n` is exactly the Brownian-bridge map `f ↦ f − f(1)·r` of the
partial-sum path of `u` (`kpss_polygonal_eq`). Given the FCLT for `S`, the scaled residual
partial sums converge to the bridge `V = λ(W − rW(1))` (`kpss_bridge`), and
`n⁻²Σ_{i=1}^n Ŝ_i² = n⁻¹Σ_{k<n}(Ŝ_k/√n)²` (`kpss_num_eq`; `Ŝ_0 = Ŝ_n = 0`) is a Riemann sum of the
squared path (`trd_joint_of_tendsto`). With `ω̂² →p λ² > 0`:

* `theorem_16_15_1`: `KPSS1 →d ∫₀¹ V²`, `V(r) = W(r) − rW(1)`.
* `theorem_16_15_1_lm`: the case of a strictly stationary ergodic martingale-difference `u_t`
  (Theorem 16.1) and `ω̂² = n⁻¹Σ ê_t²`, the variance estimator of the LM statistic on p. 570
  (consistent here because the long-run variance of an m.d.s. is its variance).
* KPSS2 (`Y_t = µ + βt + u_t`, residuals `ẽ_t` of the regression on `(1, t)`): the residual
  partial sums are `R_k/√n = S_k/√n − a'(k/n) − b(k/n)²/2` with `(a', b)` continuous in
  `(S_n/√n, n⁻¹Σ_j S_j/√n)` and deterministic quantities (`kpss_partial2_eq`, by summation by
  parts); the polygonal interpolation of `r²/2` is within `1/n` of it
  (`kpss_polygonal_halfSq_sub`), so the residual partial-sum path converges to the
  second-level bridge (`kpss_bridge2`) and `theorem_16_15_2`: `KPSS2 →d ∫₀¹ V₂²`; the case with
  m.d.s. errors and `ω̃² = σ²`: `theorem_16_15_2_mds`.

Corrections. Hansen's hypothesis "`Y_t` follows Assumption 16.1" means that `u_t` (not `ΔY_t`)
is the linear process whose partial sums obey the FCLT; the theorem omits the conditions on the
Newey–West lag `M` (`M → ∞` suitably) under which `ω̂² →p ω²` — here `ω̂² →p λ²` is a
hypothesis, discharged in the cases above. Printed error, p. 571: in
`V₂(r) = W(r) − (∫₀^r X)'(∫XX')'∫X dW` the middle factor must be `(∫XX')⁻¹`
(`kpss_V2_eq` is the corrected formula, `kpss_V2_printed_false` shows the printed one does not
vanish at `r = 1`, while `V₂(1) = 0`, `kpss_V2_one`). The statistics use `t = 0, …, n − 1`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The partial sums `Ŝ_k = Σ_{t<k} ê_t` of the demeaned residuals `ê_t = Y_t − Ȳ_n`. -/
noncomputable def kpssPartial (n : ℕ) (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, (Y t - lagMean n Y)

/-- The KPSS numerator `n⁻² Σ_{i=1}^n Ŝ_i²` (Hansen, p. 570). -/
noncomputable def kpssNum (n : ℕ) (Y : ℕ → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ i ∈ range n, kpssPartial n Y (i + 1) ^ 2

/-- Hansen, p. 570: `KPSS1 = (n²ω̂²)⁻¹ Σ_{i=1}^n (Σ_{t ≤ i} ê_t)²` for a long-run variance
estimate `ω̂²`. -/
noncomputable def kpss1 (n : ℕ) (Y : ℕ → ℝ) (ω2 : ℝ) : ℝ := kpssNum n Y / ω2

/-- Under `Y_t = µ + u_t`: `Ŝ_k = S_k − (k/n) S_n` with `S_k = Σ_{t<k} u_t`. -/
theorem kpss_partial_eq {n : ℕ} (hn : 0 < n) (μ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    kpssPartial n (fun t => μ + u t) k =
      ∑ t ∈ range k, u t - ((k : ℝ) / n) * ∑ t ∈ range n, u t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [kpssPartial, lagMean, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp
  ring

/-- The residuals sum to zero: `Ŝ_n = 0`. -/
theorem kpss_partial_n {n : ℕ} (hn : 0 < n) (Y : ℕ → ℝ) : kpssPartial n Y n = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [kpssPartial, lagMean, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- `n⁻²Σ_{i=1}^n Ŝ_i² = n⁻¹Σ_{k<n} (Ŝ_k/√n)²`, since `Ŝ_0 = Ŝ_n = 0`. -/
theorem kpss_num_eq {n : ℕ} (hn : 0 < n) (Y : ℕ → ℝ) :
    kpssNum n Y = (1 / (n : ℝ)) * ∑ k ∈ range n, (kpssPartial n Y k / √(n : ℝ)) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := sum_range_succ' (fun k => kpssPartial n Y k ^ 2) n
  rw [sum_range_succ, kpss_partial_n hn] at h
  simp only [kpssPartial, range_zero, sum_empty] at h
  have h0 : ∑ i ∈ range n, kpssPartial n Y (i + 1) ^ 2 = ∑ k ∈ range n, kpssPartial n Y k ^ 2 := by
    simp only [kpssPartial]
    linarith
  simp only [kpssNum, h0, div_pow, Real.sq_sqrt hn'.le, ← sum_div]
  field_simp

/-- The polygonal path of the scaled residual partial sums is the Brownian-bridge map of the
partial-sum path of `u`: `polygonal n (Ŝ/√n) = trdBridge (polygonal n (S/√n))`. -/
theorem kpss_polygonal_eq {n : ℕ} (hn : 0 < n) (μ : ℝ) (u : ℕ → ℝ) :
    polygonal n (fun k => kpssPartial n (fun t => μ + u t) k / √(n : ℝ)) =
      trdBridge (polygonal n (fun k => (∑ t ∈ range k, u t) / √(n : ℝ))) := by
  rw [trdBridge, polygonal_one_point, ← trd_polygonal_grid_id hn, ← polygonal_smul,
    ← polygonal_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kpss_partial_eq hn]
  ring

/-- Hansen, pp. 570–571 (proof of Theorem 16.15): under `Y_t = µ + u_t` and the FCLT
`polygonal n (S/√n) ⇒ λW` for the partial sums of `u`, the scaled partial sums of the demeaned
residuals converge to the Brownian bridge `λ(W(r) − rW(1))`. -/
theorem kpss_bridge [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ t, Measurable (u t)) (μ lam : ℝ)
    (hS : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω =>
        polygonal n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => kpssPartial n (fun t => μ + u t ω) k / √(n : ℝ)))
      atTop (fun f => trdBridge (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := hS.continuous_comp trd_continuous_bridge
  refine p92_congr_eventually hM (fun n => ?_) ?_
  · have hc : ∀ k, Continuous fun v : ℕ → ℝ => kpssPartial n (fun t => μ + v t) k / √(n : ℝ) :=
      fun k => by
        unfold kpssPartial lagMean
        fun_prop
    exact (measurable_polygonal_comp (fun k => (hc k).measurable.comp
      (measurable_pi_iff.2 hu)) n).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    funext ω
    exact (kpss_polygonal_eq hn μ (fun t => u t ω)).symm

/-- Hansen, **Theorem 16.15**, KPSS1 (p. 571): under `Y_t = µ + u_t`, the FCLT
`polygonal n (S/√n) ⇒ λW` for the partial sums `S_k = Σ_{t<k} u_t` (Hansen's "Assumption 16.1"
for `u_t`) with `λ ≠ 0`, and a long-run variance estimator `ω̂² →p λ²`,
`KPSS1 →d ∫₀¹ V(r)² dr` with `V(r) = W(r) − rW(1)` the Brownian bridge. -/
theorem theorem_16_15_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ t, Measurable (u t)) (μ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0)
    (hS : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω =>
        polygonal n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    {ω2 : ℕ → Ω → ℝ} (hω2m : ∀ n, Measurable (ω2 n))
    (hω2 : TendstoInMeasure P ω2 atTop (fun _ => lam ^ 2)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => kpss1 n (fun t => μ + u t ω) (ω2 n ω)) atTop
      (fun f => wSqInt (trdBridge f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hs : ∀ n k, Measurable fun ω => kpssPartial n (fun t => μ + u t ω) k / √(n : ℝ) :=
    fun n k => by
      have hc : Continuous fun v : ℕ → ℝ => kpssPartial n (fun t => μ + v t) k / √(n : ℝ) := by
        unfold kpssPartial lagMean
        fun_prop
      exact hc.measurable.comp (measurable_pi_iff.2 hu)
  have hJ := trd_joint_of_tendsto hs (kpss_bridge hu μ lam hS)
  have hm := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1)
    (by fun_prop)
  have hinv : TendstoInMeasure P (fun n ω => (ω2 n ω)⁻¹) atTop (fun _ => (lam ^ 2)⁻¹) :=
    theorem_6_6 hω2 (continuousAt_inv₀ (pow_ne_zero 2 hlam))
  have hP := hm.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop) hinv fun n => (hω2m n).inv.aemeasurable
  have hP' := hP.congr (T := fun f => wSqInt (trdBridge f))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
      simp only [Function.comp_apply, trdPathMoments, trd_bridge_smul, wSqInt_smul]
      field_simp)
  refine p92_congr_eventually hP' (fun n => ?_) ?_
  · have hc : Continuous fun v : ℕ → ℝ => kpssNum n (fun t => μ + v t) := by
      unfold kpssNum kpssPartial lagMean
      fun_prop
    exact ((hc.measurable.comp (measurable_pi_iff.2 hu)).div (hω2m n)).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    funext ω
    simp only [Function.comp_apply, trdMoments, kpss1, kpss_num_eq hn, div_eq_mul_inv]

/-- The sample variance of the demeaned residuals, `n⁻¹ Σ_{t<n} ê_t²`. -/
noncomputable def kpssVar (n : ℕ) (Y : ℕ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ t ∈ range n, (Y t - lagMean n Y) ^ 2

/-- Hansen, **Theorem 16.15**, KPSS1, instance (the LM statistic of p. 570): for a strictly
stationary ergodic martingale difference sequence `u_t` with `σ² = E u_t² > 0` and
`Y_t = µ + u_t`, the statistic with `ω̂² = n⁻¹Σ ê_t²` satisfies `KPSS1 →d ∫₀¹ V²` (the FCLT is
Theorem 16.1, `theorem_16_1`; `ω̂² →p σ²` by the ergodic theorem). -/
theorem theorem_16_15_1_lm [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {u : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ u) (hst : IsStrictlyStationary P u)
    (herg : IsErgodicProc P u) (hL : MemLp (u 0) 2 P) (hσ : 0 < ∫ ω, u 0 ω ^ 2 ∂P) (μ : ℝ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      kpss1 n (fun t => μ + u t ω) (kpssVar n (fun t => μ + u t ω))) atTop
      (fun f => wSqInt (trdBridge f)) (fun _ => P) wienerMeasure := by
  have hum : ∀ k, Measurable (u k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  set σ2 := ∫ ω, u 0 ω ^ 2 ∂P with hσ2
  have hlam : √σ2 ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hsq : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  have h2 := (ergthm_comp hum hst herg (f := fun x => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).2
  have h1 := ergthm_tendstoInMeasure hum hst herg (hmds.2.1 0)
  rw [mds_integral_eq_zero hmds 0] at h1
  have hv := theorem_6_6_pair h2 h1 (g := fun p : ℝ × ℝ => p.1 - p.2 ^ 2)
    (show Continuous fun p : ℝ × ℝ => p.1 - p.2 ^ 2 by fun_prop).continuousAt
  simp only [zero_pow two_ne_zero, sub_zero] at hv
  have hω2 : TendstoInMeasure P (fun n ω => kpssVar n (fun t => μ + u t ω)) atTop
      (fun _ => √σ2 ^ 2) := by
    rw [hsq]
    refine hv.congr' ?_ (ae_of_all _ fun _ => rfl)
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun ω => ?_
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [sampleMean, kpssVar, lagMean, smul_eq_mul, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul]
    have e : ∀ t, μ + u t ω - (1 / (n : ℝ)) * ((n : ℝ) * μ + ∑ i ∈ range n, u i ω) =
        u t ω - (1 / (n : ℝ)) * ∑ i ∈ range n, u i ω := fun t => by field_simp; ring
    simp only [e, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_range, nsmul_eq_mul]
    field_simp
    ring
  have hS := theorem_16_1 hmds hst herg hL hσ
  exact theorem_16_15_1 hum μ hlam hS (fun n => by
    have hc : Continuous fun v : ℕ → ℝ => kpssVar n (fun t => μ + v t) := by
      unfold kpssVar lagMean
      fun_prop
    exact hc.measurable.comp (measurable_pi_iff.2 hum)) hω2

/-! ### KPSS2: the detrended statistic -/

/-- The path `r ↦ r²/2 = ∫₀^r s ds`. -/
noncomputable def kpssHalfSq : C(unitInterval, ℝ) := ⟨fun t => (t : ℝ) ^ 2 / 2, by fun_prop⟩

/-- The polygonal interpolation of `r²/2` on the grid `k/n` is within `1/n` of `r²/2`. -/
theorem kpss_polygonal_halfSq_sub {n : ℕ} (hn : 0 < n) :
    ‖polygonal n (fun k => ((k : ℝ) / n) ^ 2 / 2) - kpssHalfSq‖ ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  rw [ContinuousMap.sub_apply, polygonal_apply_floor, Real.norm_eq_abs]
  change |_ - (t : ℝ) ^ 2 / 2| ≤ _
  have h1 : (⌊(n : ℝ) * t⌋₊ : ℝ) ≤ n * t := Nat.floor_le (by positivity [t.2.1])
  have h2 : (n : ℝ) * t < ⌊(n : ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
  push_cast
  generalize (⌊(n : ℝ) * t⌋₊ : ℝ) = m at h1 h2
  generalize (t : ℝ) = x at h1 h2
  have e : (m / n) ^ 2 / 2 + (n * x - m) * (((m + 1) / n) ^ 2 / 2 - (m / n) ^ 2 / 2) -
      x ^ 2 / 2 = (n * x - m) * (m + 1 - n * x) / (2 * n ^ 2) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n ^ 2), div_le_div_iff₀
    (by positivity) hn']
  have ha : 0 ≤ n * x - m := by linarith
  have hb : 0 ≤ m + 1 - n * x := by linarith
  have hab : (n * x - m) * (m + 1 - n * x) ≤ 1 := by nlinarith
  rw [abs_of_nonneg (mul_nonneg ha hb)]
  nlinarith

/-- The detrended residuals' partial sums `R_k = Σ_{t<k} ẽ_t`, `ẽ_t` the residuals of the
regression of `Y_t` on `(1, t)` (Hayashi's `detrendSeq`). -/
noncomputable def kpssPartial2 (n : ℕ) (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, detrendSeq n Y t

/-- The KPSS2 numerator `n⁻² Σ_{i=1}^n R_i²` (Hansen, p. 571). -/
noncomputable def kpssNum2 (n : ℕ) (Y : ℕ → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ i ∈ range n, kpssPartial2 n Y (i + 1) ^ 2

/-- Hansen, p. 571: `KPSS2 = (n²ω̃²)⁻¹ Σ_{i=1}^n (Σ_{t ≤ i} ẽ_t)²`. -/
noncomputable def kpss2 (n : ℕ) (Y : ℕ → ℝ) (ω2 : ℝ) : ℝ := kpssNum2 n Y / ω2

/-- `n⁻²Σ_{i=1}^n R_i² = n⁻¹Σ_{k<n} (R_k/√n)²`, since `R_0 = 0` and `R_n = 0` (the normal
equation for the intercept, Hayashi's `detrend_normal_one`). -/
theorem kpss_num2_eq {n : ℕ} (hn : 2 ≤ n) (Y : ℕ → ℝ) :
    kpssNum2 n Y = (1 / (n : ℝ)) * ∑ k ∈ range n, (kpssPartial2 n Y k / √(n : ℝ)) ^ 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  have h := sum_range_succ' (fun k => kpssPartial2 n Y k ^ 2) n
  rw [sum_range_succ] at h
  have hR : kpssPartial2 n Y n = 0 := detrend_normal_one hn Y
  rw [hR] at h
  simp only [kpssPartial2, range_zero, sum_empty] at h
  have h0 : ∑ i ∈ range n, kpssPartial2 n Y (i + 1) ^ 2 =
      ∑ k ∈ range n, kpssPartial2 n Y k ^ 2 := by
    simp only [kpssPartial2]
    linarith
  simp only [kpssNum2, h0, div_pow, Real.sq_sqrt hn'.le, ← sum_div]
  field_simp

/-- Summation by parts: `Σ_{t<n} t u_t = (n − 1) S_n − Σ_{j<n} S_j`, `S_j = Σ_{t<j} u_t`. -/
theorem kpss_sum_mul (u : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (t : ℝ) * u t =
      ((n : ℝ) - 1) * ∑ t ∈ range n, u t - ∑ j ∈ range n, ∑ t ∈ range j, u t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ (fun j => ∑ t ∈ range j, u t)]
    push_cast
    ring

/-- The coefficients `(a', b)` of the scaled detrended partial-sum path
`R_k/√n = G(k/n) − a'(k/n) − b(k/n)²/2` as functions of `g₁ = G(1)`, `m = n⁻¹Σ_{j<n} G(j/n)`
and `K = ((n − 1)/(2n), 12n²/(n² − 1), 1/n)`. -/
noncomputable def kpss2Coef (g1 m : ℝ) (K : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (g1 - K.2.1 * (K.1 * g1 - m) * K.1 - K.2.1 * (K.1 * g1 - m) * K.2.2 / 2,
    K.2.1 * (K.1 * g1 - m))

/-- `kpss2Coef` is continuous. -/
theorem kpss_continuous_coef2 : Continuous fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) =>
    kpss2Coef p.1 p.2.1 p.2.2 := by
  unfold kpss2Coef
  fun_prop

/-- The detrended partial sums of `Y_t = u_t + µ + βt` in terms of the partial sums of `u`:
`R_k/√n = S_k/√n − a'(k/n) − b(k/n)²/2`. -/
theorem kpss_partial2_eq {n : ℕ} (hn : 2 ≤ n) (μ β : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    kpssPartial2 n (fun t => u t + μ + β * t) k / √(n : ℝ) =
      (∑ t ∈ range k, u t) / √(n : ℝ) -
        (kpss2Coef ((∑ t ∈ range n, u t) / √(n : ℝ))
          ((1 / (n : ℝ)) * ∑ j ∈ range n, (∑ t ∈ range j, u t) / √(n : ℝ))
          (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))).1 *
          ((k : ℝ) / n) -
        (kpss2Coef ((∑ t ∈ range n, u t) / √(n : ℝ))
          ((1 / (n : ℝ)) * ∑ j ∈ range n, (∑ t ∈ range j, u t) / √(n : ℝ))
          (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))).2 *
          (((k : ℝ) / n) ^ 2 / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hrr : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hsum : kpssPartial2 n (fun t => u t + μ + β * t) k =
      ∑ t ∈ range k, u t - k * trendIntercept n u - trendSlope n u * ((k : ℝ) * (k - 1) / 2) := by
    simp only [kpssPartial2, detrendSeq_add_trend hn u μ β]
    unfold detrendSeq
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      smom_sum_id]
  rw [hsum]
  simp only [trendIntercept, trendSlope, lagMean, kpss2Coef, kpss_sum_mul]
  rw [← Finset.sum_div]
  generalize ∑ t ∈ range k, u t = Sk
  generalize ∑ t ∈ range n, u t = Sn
  generalize ∑ j ∈ range n, ∑ t ∈ range j, u t = A
  generalize √(n : ℝ) = r at hr hrr
  rw [hrr]
  have h1 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (r ^ 2) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- The second-level Brownian bridge of Hansen's Theorem 16.15 (corrected),
`V₂(r) = W(r) − (−2W(1) + 6∫W) r − (6W(1) − 12∫W) r²/2`. -/
noncomputable def kpssV2 (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - (-2 * f 1 + 6 * wInt f) • idPath - (6 * f 1 - 12 * wInt f) • kpssHalfSq

/-- `V₂` is the corrected formula of p. 571:
`V₂(r) = W(r) − (∫₀^r X)'(∫XX')⁻¹ ∫X dW` with `X(s) = (1, s)`, `∫₀^r X = (r, r²/2)`,
`(∫XX')⁻¹ = [[4, −6], [−6, 12]]` (`trd_design_inv`) and `∫X dW = (W(1), W(1) − ∫₀¹W)` (the
second entry `∫ s dW(s) = W(1) − ∫W` by integration by parts). -/
theorem kpss_V2_eq (f : C(unitInterval, ℝ)) (t : unitInterval) :
    kpssV2 f t = f t - dotProduct ![(t : ℝ), (t : ℝ) ^ 2 / 2]
      (Matrix.mulVec !![(4 : ℝ), -6; -6, 12] ![f 1, f 1 - wInt f]) := by
  simp [kpssV2, kpssHalfSq, trd_idPath_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- `V₂(1) = 0`: the residual partial sums vanish at `r = 1` (`R_n = 0`). -/
theorem kpss_V2_one (f : C(unitInterval, ℝ)) : kpssV2 f 1 = 0 := by
  simp [kpssV2, kpssHalfSq, trd_idPath_apply]
  ring

/-- `∫₀¹ r dr = 1/2`: `wInt idPath = 1/2`. -/
theorem kpss_wInt_idPath : wInt idPath = 1 / 2 := by
  unfold wInt
  rw [wiener_integral_congr (h := fun r => r) fun r hr => pathExt_idPath hr, integral_id]
  norm_num

/-- Printed error, p. 571: with `(∫XX')'` in place of `(∫XX')⁻¹`, as printed, the "second-level
bridge" would not vanish at `r = 1` (here at the path `W(r) = r`: `−7/12`), whereas the limit of
the residual partial sums must (`kpss_V2_one`). -/
theorem kpss_V2_printed_false :
    idPath 1 - dotProduct ![(1 : ℝ), 1 / 2]
      (Matrix.mulVec !![(1 : ℝ), 1 / 2; 1 / 2, 1 / 3] ![idPath 1, idPath 1 - wInt idPath]) ≠
      kpssV2 idPath 1 := by
  rw [kpss_V2_one, kpss_wInt_idPath]
  simp [trd_idPath_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- `V₂` is homogeneous: `V₂(λW) = λV₂(W)`. -/
theorem kpss_V2_smul (c : ℝ) (f : C(unitInterval, ℝ)) : kpssV2 (c • f) = c • kpssV2 f := by
  ext t
  simp only [kpssV2, wInt_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- The map `(G, m, K) ↦ G − a' r − b r²/2` behind KPSS2. -/
theorem kpss_continuous_path : Continuous fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) ×
    (ℝ × ℝ × ℝ) => q.1.1 - (kpss2Coef (q.1.1 1) q.1.2.1 q.2).1 • idPath -
      (kpss2Coef (q.1.1 1) q.1.2.1 q.2).2 • kpssHalfSq := by
  have hC : Continuous fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      kpss2Coef (q.1.1 1) q.1.2.1 q.2 :=
    kpss_continuous_coef2.comp (((continuous_eval_const 1).comp (continuous_fst.comp
      continuous_fst)).prodMk ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd))
  exact ((continuous_fst.comp continuous_fst).sub
    ((continuous_fst.comp hC).smul continuous_const)).sub
    ((continuous_snd.comp hC).smul continuous_const)

/-- Hansen, pp. 570–571 (proof of Theorem 16.15, KPSS2): under `Y_t = µ + βt + u_t` and the FCLT
`polygonal n (S/√n) ⇒ λW` for the partial sums of `u`, the scaled partial sums of the detrended
residuals converge to the second-level bridge `λV₂`. -/
theorem kpss_bridge2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ t, Measurable (u t)) (μ β lam : ℝ)
    (hS : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω =>
        polygonal n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => kpssPartial2 n (fun t => u t ω + μ + β * t) k / √(n : ℝ)))
      atTop (fun f => kpssV2 (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hSm : ∀ (n : ℕ) (k : ℕ), Measurable fun ω => (∑ t ∈ range k, u t ω) / √(n : ℝ) :=
    fun n k =>
    (Finset.measurable_sum _ fun t _ => hu t).div_const _
  have hJ := trd_joint_of_tendsto hSm hS
  have hcst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))) atTop
      (fun _ => ((1 : ℝ) / 2, (12 : ℝ), (0 : ℝ))) :=
    p92_tendstoInMeasure_const p92_tendsto_nuis
  have hK := hJ.prodMk_of_tendstoInMeasure_const _ _ _ hcst fun _ => aemeasurable_const
  have hM := hK.continuous_comp kpss_continuous_path
  have hM' := hM.congr (T := fun f => kpssV2 (lam • f))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
      simp only [Function.comp_apply, kpss2Coef, trdPathMoments, kpssV2]
      congr 2 <;> ring_nf)
  -- the coefficient `b_n` is bounded in probability
  have hb := hK.continuous_comp (g := fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) => (kpss2Coef (q.1.1 1) q.1.2.1 q.2).2)
    (continuous_snd.comp (kpss_continuous_coef2.comp (((continuous_eval_const 1).comp
      (continuous_fst.comp continuous_fst)).prodMk ((continuous_fst.comp (continuous_snd.comp
        continuous_fst)).prodMk continuous_snd))))
  have hbO := stochorder_isOpOne_of_tendstoInDistribution hb
  have hE := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P)
    (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat) hbO
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hM'
    (trd_tendstoInMeasure_of_norm_le hE ?_) fun n => ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn ω
    simp only [Pi.sub_apply, Function.comp_apply]
    have hpos : 0 < n := by omega
    set G := polygonal n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ)) with hG
    set c := kpss2Coef (G 1) (trdMoments n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ))).1
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ)) with hc
    have hG1 : G 1 = (∑ t ∈ range n, u t ω) / √(n : ℝ) := polygonal_one_point _ _
    have hpath : polygonal n (fun k => kpssPartial2 n (fun t => u t ω + μ + β * t) k /
        √(n : ℝ)) = G - c.1 • idPath - c.2 • polygonal n (fun k => ((k : ℝ) / n) ^ 2 / 2) := by
      rw [hG, ← trd_polygonal_grid_id hpos, ← polygonal_smul, ← polygonal_smul,
        ← polygonal_sub, ← polygonal_sub]
      congr 1
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc, hG1, trdMoments]
      exact kpss_partial2_eq hn μ β (fun t => u t ω) k
    rw [hpath]
    have e : G - c.1 • idPath - c.2 • polygonal n (fun k => ((k : ℝ) / n) ^ 2 / 2) -
        (G - c.1 • idPath - c.2 • kpssHalfSq) =
        -(c.2 • (polygonal n (fun k => ((k : ℝ) / n) ^ 2 / 2) - kpssHalfSq)) := by
      rw [smul_sub]
      abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
    have hq := kpss_polygonal_halfSq_sub hpos
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), mul_comm]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  · have hc : ∀ k, Continuous fun v : ℕ → ℝ =>
        kpssPartial2 n (fun t => v t + μ + β * t) k / √(n : ℝ) := fun k => by
      unfold kpssPartial2 detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact (measurable_polygonal_comp (fun k => (hc k).measurable.comp
      (measurable_pi_iff.2 hu)) n).aemeasurable

/-- Hansen, **Theorem 16.15**, KPSS2 (p. 571), corrected: under `Y_t = µ + βt + u_t`, the FCLT
`polygonal n (S/√n) ⇒ λW` for the partial sums of `u` with `λ ≠ 0`, and `ω̃² →p λ²`,
`KPSS2 →d ∫₀¹ V₂(r)² dr` with `V₂ = kpssV2 W` the second-level Brownian bridge
(`kpss_V2_eq`: `V₂(r) = W(r) − (∫₀^r X)'(∫XX')⁻¹∫X dW`). -/
theorem theorem_16_15_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ t, Measurable (u t)) (μ β : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0)
    (hS : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω =>
        polygonal n (fun k => (∑ t ∈ range k, u t ω) / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    {ω2 : ℕ → Ω → ℝ} (hω2m : ∀ n, Measurable (ω2 n))
    (hω2 : TendstoInMeasure P ω2 atTop (fun _ => lam ^ 2)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => kpss2 n (fun t => u t ω + μ + β * t) (ω2 n ω))
      atTop (fun f => wSqInt (kpssV2 f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hc : ∀ n k, Continuous fun v : ℕ → ℝ =>
      kpssPartial2 n (fun t => v t + μ + β * t) k / √(n : ℝ) := fun n k => by
    unfold kpssPartial2 detrendSeq trendIntercept trendSlope lagMean
    fun_prop
  have hs : ∀ n k, Measurable fun ω =>
      kpssPartial2 n (fun t => u t ω + μ + β * t) k / √(n : ℝ) := fun n k =>
    (hc n k).measurable.comp (measurable_pi_iff.2 hu)
  have hJ := trd_joint_of_tendsto hs (kpss_bridge2 hu μ β lam hS)
  have hm := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1)
    (by fun_prop)
  have hinv : TendstoInMeasure P (fun n ω => (ω2 n ω)⁻¹) atTop (fun _ => (lam ^ 2)⁻¹) :=
    theorem_6_6 hω2 (continuousAt_inv₀ (pow_ne_zero 2 hlam))
  have hP := hm.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop) hinv fun n => (hω2m n).inv.aemeasurable
  have hP' := hP.congr (T := fun f => wSqInt (kpssV2 f))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
      simp only [Function.comp_apply, trdPathMoments, kpss_V2_smul, wSqInt_smul]
      field_simp)
  refine p92_congr_eventually hP' (fun n => ?_) ?_
  · have hcn : Continuous fun v : ℕ → ℝ => kpssNum2 n (fun t => v t + μ + β * t) := by
      unfold kpssNum2 kpssPartial2 detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact ((hcn.measurable.comp (measurable_pi_iff.2 hu)).div (hω2m n)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    funext ω
    simp only [Function.comp_apply, trdMoments, kpss2, kpss_num2_eq hn, div_eq_mul_inv]

/-- Hansen, **Theorem 16.15**, KPSS2, instance: for a strictly stationary ergodic
martingale-difference `u_t` with `σ² = E u_t² > 0` (the FCLT is Theorem 16.1) and the
infeasible estimator `ω̃² = σ²` (the long-run variance of an m.d.s.),
`KPSS2 →d ∫₀¹ V₂²`. -/
theorem theorem_16_15_2_mds [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {u : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ u) (hst : IsStrictlyStationary P u)
    (herg : IsErgodicProc P u) (hL : MemLp (u 0) 2 P) (hσ : 0 < ∫ ω, u 0 ω ^ 2 ∂P)
    (μ β : ℝ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      kpss2 n (fun t => u t ω + μ + β * t) (∫ ω, u 0 ω ^ 2 ∂P)) atTop
      (fun f => wSqInt (kpssV2 f)) (fun _ => P) wienerMeasure := by
  have hum : ∀ k, Measurable (u k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hlam : √(∫ ω, u 0 ω ^ 2 ∂P) ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hsq : √(∫ ω, u 0 ω ^ 2 ∂P) ^ 2 = ∫ ω, u 0 ω ^ 2 ∂P := Real.sq_sqrt hσ.le
  refine theorem_16_15_2 hum μ β hlam (theorem_16_1 hmds hst herg hL hσ)
    (ω2 := fun _ _ => ∫ ω, u 0 ω ^ 2 ∂P) (fun _ => measurable_const) ?_
  rw [hsq]
  exact p92_tendstoInMeasure_const tendsto_const_nhds

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stochastic integrals

Hansen, *Econometrics*, §16.8, pp. 558–560, Theorem 16.8 (p. 561) and the proof of Theorem 16.8
(p. 593): Definition 16.4 (the stochastic integral as the probability limit of left
Riemann–Stieltjes sums), Itô's integral `∫₀¹ W dW = ½(W(1)² − 1)`, the stochastic integrals of
the demeaned and detrended Brownian motion used on pp. 562–564, and the scalar cases of
Theorems 16.6 and 16.7 that the Dickey–Fuller theory uses.

Setting. Paths are elements of `C([0,1], ℝ)` evaluated off the unit interval through Hayashi's
`pathExt`; the standard Brownian motion `W` is the identity process under Meyn–Tweedie's
`wienerMeasure = gaussSeq.map levyPath` (Lévy–Ciesielski construction).

* Definition 16.4 (scalar): `sti_riemann` (the left Riemann–Stieltjes sum), `def_16_4` (the
  sums converge in probability to a given random variable).
* Theorem 16.8: `theorem_16_8`. Hansen's proof: the pathwise telescoping identity
  `2 Σ W_i ΔW_i = W(1)² − W(0)² − Σ (ΔW_i)²` (`sti_riemann_self`), `W(0) = 0` a.s., and the
  quadratic variation `Σ_{i<N} (ΔW_i)² → 1` in probability (`sti_qv_tendsto`). The increments are
  `N(0, 1/N)` and pairwise independent (Meyn–Tweedie's `indepFun_brownian_increment`), so the
  quadratic variation has mean `1` and variance at most `E Z⁴/N`; Chebyshev's inequality.
* The integrals `∫ W* dW`, `∫ W** dW` (pp. 562–564): `sti_riemann_lin` (any integrand
  `W − a − d r`), `sti_demean_int`, `sti_detrend_int`, and their identification with Hayashi's
  numerators `½(W^μ(1)² − W^μ(0)² − 1)`, `½(W^τ(1)² − W^τ(0)² − 1)` (`sti_demean_eq`,
  `sti_detrend_eq`).
* Theorem 16.6 (scalar, the basic application `X_n = S_n`, p. 559): `theorem_16_6`, jointly
  with the denominator `n⁻² Σ S_t²` in `theorem_16_6_joint`; `sti_incrSq` is the ergodic theorem
  for the squared increments. The general Theorem 16.6 (Kurtz–Protter weak convergence of
  stochastic integrals) is not formalised.
* Theorem 16.7 (scalar, linear process `Z = ψ(L)ε` with i.i.d. `ε`, Hayashi's Proposition 9.2):
  `theorem_16_7`, with `Λ = Σ_{j≥1} γ_j` and `ω² = Σ + 2Λ` in `theorem_16_7_lambda`. Hansen
  assumes the mixing conditions of Theorem 16.4 (not formalised).

Departures: scalar processes; the integrand of Definition 16.4 is a path functional (the
integrals Hansen needs are all of this form); Theorem 16.6 only for `X_n = S_n`; Theorem 16.7
for linear processes in i.i.d. innovations instead of mixing processes.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

/-! ### Definition 16.4 -/

/-- The grid point `i/N`. -/
noncomputable def sti_grid (N i : ℕ) : ℝ := (i : ℝ) / N

/-- Hansen, p. 559: the left Riemann–Stieltjes sum `Σ_{i<N} X(i/N) (Z((i+1)/N) − Z(i/N))` of a
path `X` with respect to a path `Z`. -/
noncomputable def sti_riemann (N : ℕ) (X Z : C(unitInterval, ℝ)) : ℝ :=
  ∑ i ∈ range N, pathExt X (sti_grid N i) *
    (pathExt Z (sti_grid N (i + 1)) - pathExt Z (sti_grid N i))

/-- The realised quadratic variation `Σ_{i<N} (Z((i+1)/N) − Z(i/N))²`. -/
noncomputable def sti_qv (N : ℕ) (Z : C(unitInterval, ℝ)) : ℝ :=
  ∑ i ∈ range N, (pathExt Z (sti_grid N (i + 1)) - pathExt Z (sti_grid N i)) ^ 2

/-- Hansen, **Definition 16.4** (p. 559), scalar case: the stochastic integral `∫₀¹ X dZ` of the
random path `X` with respect to the random path `Z` (both functions of the outcome `ω` under `μ`)
equals the random variable `I` when the left Riemann–Stieltjes sums converge in probability to
`I`, `∫₀¹ X dZ = plim_{N→∞} Σ_{i<N} X(i/N)(Z((i+1)/N) − Z(i/N))`. -/
def def_16_4 {E : Type*} [MeasurableSpace E] (μ : Measure E) (X Z : E → C(unitInterval, ℝ))
    (I : E → ℝ) : Prop :=
  TendstoInMeasure μ (fun (N : ℕ) ω => sti_riemann N (X ω) (Z ω)) atTop I

/-- Itô's integral `½(W(1)² − 1)` as a function of the path. -/
noncomputable def sti_ito (f : C(unitInterval, ℝ)) : ℝ := (f 1 ^ 2 - 1) / 2

/-- The stochastic integral of `W − a − d·r` with respect to `W` (pp. 562–564):
`½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. -/
noncomputable def sti_itoLin (a d : ℝ) (f : C(unitInterval, ℝ)) : ℝ :=
  sti_ito f - a * f 1 - d * (f 1 - wInt f)

/-! ### Pathwise algebra -/

/-- The grid points lie in `[0,1]`. -/
theorem sti_grid_mem {N i : ℕ} (hi : i ≤ N) : sti_grid N i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sti_grid
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)⟩

/-- `pathExt f 1 = f(1)`. -/
theorem sti_pathExt_one (f : C(unitInterval, ℝ)) : pathExt f 1 = f 1 := by
  simpa using pathExt_coe f 1

/-- `pathExt f 0 = f(0)`. -/
theorem sti_pathExt_zero (f : C(unitInterval, ℝ)) : pathExt f 0 = f 0 := by
  simpa using pathExt_coe f 0

/-- The last grid point is `1`. -/
theorem sti_grid_self {N : ℕ} (hN : 0 < N) : sti_grid N N = 1 := by
  unfold sti_grid
  exact div_self (by exact_mod_cast hN.ne')

/-- The first grid point is `0`. -/
theorem sti_grid_zero (N : ℕ) : sti_grid N 0 = 0 := by
  simp [sti_grid]

/-- Hansen, p. 593: the telescoping identity
`2 Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N)) = W(1)² − W(0)² − Σ_{i<N} (W((i+1)/N) − W(i/N))²`. -/
theorem sti_riemann_self {N : ℕ} (hN : 0 < N) (f : C(unitInterval, ℝ)) :
    2 * sti_riemann N f f = f 1 ^ 2 - f 0 ^ 2 - sti_qv N f := by
  have h := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i) ^ 2) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at h
  rw [← h]
  unfold sti_riemann sti_qv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Summation by parts: `Σ_{i<N} i (a_{i+1} − a_i) = N a_N − Σ_{i<N} a_{i+1}`. -/
theorem sti_abel (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, (i : ℝ) * (a (i + 1) - a i) = N * a N - ∑ i ∈ range N, a (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The Riemann sum of the deterministic integrand `r`:
`Σ_{i<N} (i/N)(a_{i+1} − a_i) = a_N − N⁻¹ Σ_{i<N} a_{i+1}`. -/
theorem sti_lin_sum {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ) :
    ∑ i ∈ range N, sti_grid N i * (a (i + 1) - a i) =
      a N - (1 / (N : ℝ)) * ∑ i ∈ range N, a (i + 1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : ∑ i ∈ range N, sti_grid N i * (a (i + 1) - a i) =
      (1 / (N : ℝ)) * ∑ i ∈ range N, (i : ℝ) * (a (i + 1) - a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold sti_grid; ring
  rw [h, sti_abel]
  field_simp

/-- Left Riemann sums of a continuous path converge:
`N⁻¹ Σ_{k<N} f(k/N) → ∫₀¹ f`. -/
theorem sti_left_sum_tendsto (f : C(unitInterval, ℝ)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ k ∈ range N, pathExt f (sti_grid N k)) atTop
      (𝓝 (wInt f)) := by
  have hU : UniformContinuousOn (pathExt f) (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pathExt f).continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 hU (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNδ : 1 / (N : ℝ) < δ := by
    refine lt_of_le_of_lt ?_ hn
    gcongr
    exact_mod_cast hN
  have hb := psum_riemann_bound (continuous_pathExt f) hNpos
    (fun k => pathExt f (sti_grid N k)) (fun _ => ε / 2) fun k hk r hr => by
      have hk1 : k ≤ N := hk.le
      have hgm := sti_grid_mem hk1
      have hr0 : r ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans hgm.1 hr.1, hr.2.trans ?_⟩
        rw [div_le_one hNr]
        exact_mod_cast hk
      have hd : dist r (sti_grid N k) < δ := by
        have h1 : (k : ℝ) / N ≤ r := hr.1
        have h2 : r ≤ ((k : ℝ) + 1) / N := hr.2
        have h3 : ((k : ℝ) + 1) / N = k / N + 1 / N := by ring
        rw [Real.dist_eq, sti_grid, abs_of_nonneg (by linarith)]
        linarith
      have := hδU r hr0 _ hgm hd
      rw [Real.dist_eq] at this
      exact this.le
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt hb ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (1 / (N : ℝ)) * ((N : ℝ) * (ε / 2)) = ε / 2 := by field_simp
  linarith

/-- Right Riemann sums of a continuous path converge:
`N⁻¹ Σ_{k<N} f((k+1)/N) → ∫₀¹ f`. -/
theorem sti_right_sum_tendsto (f : C(unitInterval, ℝ)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ k ∈ range N, pathExt f (sti_grid N (k + 1)))
      atTop (𝓝 (wInt f)) := by
  have h1 : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * (f 1 - f 0)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat).mul_const (f 1 - f 0)
  have h2 := (sti_left_sum_tendsto f).add h1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i)) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at h
  rw [← h, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The quadratic variation of Brownian motion -/

/-- On the Lévy–Ciesielski space, the extended path is Brownian motion at the projected time. -/
theorem sti_pathExt_levyPath (ω : ℕ → ℝ) (r : ℝ) :
    pathExt (levyPath ω) r = brownian (Set.projIcc 0 1 zero_le_one r) ω := rfl

/-- The grid increment `B((i+1)/N) − B(i/N)` of the Lévy–Ciesielski Brownian motion. -/
noncomputable def sti_incr (N i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  pathExt (levyPath ω) (sti_grid N (i + 1)) - pathExt (levyPath ω) (sti_grid N i)

/-- The grid increments are measurable. -/
theorem measurable_sti_incr (N i : ℕ) : Measurable (sti_incr N i) := by
  unfold sti_incr
  simp only [sti_pathExt_levyPath]
  exact (measurable_brownian _).sub (measurable_brownian _)

/-- `E X² = v` for `X ∼ N(0, v)`. -/
theorem sti_gauss_sq (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp [integral_id_gaussianReal])
  rw [variance_id_gaussianReal] at hv
  simpa using hv.symm

/-- `E X⁴ = v² E Z⁴` for `X ∼ N(0, v)` and `Z ∼ N(0, 1)` (scaling). -/
theorem sti_gauss_four (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = (v : ℝ) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h' : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [h, mul_zero]
    congr 1
    apply NNReal.eq
    simp
  rw [h', integral_map (by fun_prop) (by fun_prop)]
  have h4 : ∀ x : ℝ, (√(v : ℝ) * x) ^ 4 = (v : ℝ) ^ 2 * x ^ 4 := fun x => by
    rw [mul_pow, show √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
  simp_rw [h4]
  exact integral_const_mul _ _

/-- `x ↦ x⁴` is integrable under `N(0, v)`. -/
theorem sti_integrable_four (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have hm : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 v) := by
    exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := v) 4
  refine (hm.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← abs_pow, abs_of_nonneg (by positivity)]

/-- The grid increments are `N(0, 1/N)`. -/
theorem sti_map_incr {N i : ℕ} (hi : i < N) :
    gaussSeq.map (sti_incr N i) = gaussianReal 0 (1 / (N : ℝ)).toNNReal := by
  have h := gaussSeq_map_brownian_sub (Set.projIcc 0 1 zero_le_one (sti_grid N i))
    (Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1)))
  have e : sti_incr N i = fun ω => brownian (Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1))) ω
      - brownian (Set.projIcc 0 1 zero_le_one (sti_grid N i)) ω := rfl
  rw [e, h]
  have e1 : ((Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1)) : unitInterval) : ℝ) =
      sti_grid N (i + 1) := by rw [Set.projIcc_of_mem _ (sti_grid_mem hi)]
  have e0 : ((Set.projIcc 0 1 zero_le_one (sti_grid N i) : unitInterval) : ℝ) =
      sti_grid N i := by rw [Set.projIcc_of_mem _ (sti_grid_mem hi.le)]
  rw [e1, e0]
  congr 2
  unfold sti_grid
  push_cast
  rw [show ((i : ℝ) + 1) / N - i / N = 1 / N by ring, abs_of_nonneg (by positivity)]

/-- The moments of the squared grid increments: `E (ΔB_i)² = 1/N`,
`E (ΔB_i)⁴ = N⁻² E Z⁴`, with the integrability needed for Chebyshev's inequality. -/
theorem sti_incr_moments {N i : ℕ} (hi : i < N) :
    Integrable (fun ω => sti_incr N i ω ^ 2) gaussSeq ∧
      ∫ ω, sti_incr N i ω ^ 2 ∂gaussSeq = 1 / (N : ℝ) ∧
      MemLp (fun ω => sti_incr N i ω ^ 2) 2 gaussSeq ∧
      ∫ ω, (sti_incr N i ω ^ 2) ^ 2 ∂gaussSeq =
        (1 / (N : ℝ)) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  have hm := measurable_sti_incr N i
  have hmap := sti_map_incr hi
  have hv : (((1 / (N : ℝ)).toNNReal : ℝ≥0) : ℝ) = 1 / (N : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hint2 : Integrable (fun ω => sti_incr N i ω ^ 2) gaussSeq := by
    have h := (integrable_map_measure (g := fun x : ℝ => x ^ 2) (by fun_prop)
      hm.aemeasurable).1 (by rw [hmap]; exact (memLp_id_gaussianReal 2).integrable_sq)
    exact h
  have e4 : (fun ω => (sti_incr N i ω ^ 2) ^ 2) = (fun x : ℝ => x ^ 4) ∘ sti_incr N i := by
    funext ω
    simp only [Function.comp_apply]
    ring
  have hint4 : Integrable (fun ω => (sti_incr N i ω ^ 2) ^ 2) gaussSeq := by
    rw [e4]
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1
      (by rw [hmap]; exact sti_integrable_four _)
  refine ⟨hint2, ?_, (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2
    hint4, ?_⟩
  · calc ∫ ω, sti_incr N i ω ^ 2 ∂gaussSeq
          = ∫ x, x ^ 2 ∂(gaussSeq.map (sti_incr N i)) :=
            (integral_map hm.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)).symm
      _ = 1 / (N : ℝ) := by rw [hmap, sti_gauss_sq, hv]
  · calc ∫ ω, (sti_incr N i ω ^ 2) ^ 2 ∂gaussSeq
          = ∫ x, x ^ 4 ∂(gaussSeq.map (sti_incr N i)) := by
            rw [integral_map hm.aemeasurable (by fun_prop)]
            exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = (1 / (N : ℝ)) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
            rw [hmap, sti_gauss_four, hv]

/-- Distinct squared grid increments are independent (Meyn–Tweedie's
`indepFun_brownian_increment`: an increment is independent of the earlier values). -/
theorem sti_incr_indep (N : ℕ) {i j : ℕ} (hij : i < j) :
    IndepFun (fun ω => sti_incr N i ω ^ 2) (fun ω => sti_incr N j ω ^ 2) gaussSeq := by
  set p : ℕ → unitInterval := fun k => Set.projIcc 0 1 zero_le_one (sti_grid N k) with hp
  have hmono : ∀ a b : ℕ, a ≤ b → p a ≤ p b := fun a b hab => by
    refine Set.monotone_projIcc zero_le_one ?_
    unfold sti_grid
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)
  have h := indepFun_brownian_increment (r := ![p i, p (i + 1)]) (s := p j) (t := p (j + 1))
    (fun k => by
      fin_cases k
      · exact hmono _ _ hij.le
      · exact hmono _ _ hij)
    (hmono _ _ (Nat.le_succ j))
  have h2 := h.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun v : Fin 2 → ℝ => (v 1 - v 0) ^ 2)
    (measurable_id.pow_const 2) (by fun_prop)
  have ei : (fun ω => sti_incr N i ω ^ 2) = (fun v : Fin 2 → ℝ => (v 1 - v 0) ^ 2) ∘
      (fun ω k => brownian (![p i, p (i + 1)] k) ω) := by
    funext ω
    simp [sti_incr, sti_pathExt_levyPath, hp]
  have ej : (fun ω => sti_incr N j ω ^ 2) = (fun x : ℝ => x ^ 2) ∘
      (fun ω => brownian (p (j + 1)) ω - brownian (p j) ω) := by
    funext ω
    simp [sti_incr, sti_pathExt_levyPath, hp]
  rw [ei, ej]
  exact h2.symm

/-- The quadratic variation of the Lévy–Ciesielski Brownian motion: `Σ_{i<N} (ΔB_i)² → 1` in
probability (mean `1`, variance at most `E Z⁴ / N`, Chebyshev). -/
theorem sti_qv_gaussSeq_tendsto :
    TendstoInMeasure gaussSeq (fun (N : ℕ) ω => sti_qv N (levyPath ω)) atTop (fun _ => 1) := by
  have := isProbabilityMeasure_gaussSeq
  set g4 := ∫ x, x ^ 4 ∂gaussianReal 0 1 with hg4
  have hg4nn : 0 ≤ g4 := integral_nonneg fun x => by positivity
  rw [tendstoInMeasure_iff_norm]
  intro c hc
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (g4 * (1 / (N : ℝ)) / c ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_atTop_nhds_zero_nat.const_mul g4).div_const (c ^ 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => sti_incr N i ω ^ 2 with hX
  have hmem : ∀ i ∈ range N, MemLp (X i) 2 gaussSeq := fun i hi =>
    (sti_incr_moments (mem_range.1 hi)).2.2.1
  have hQe : (fun ω => sti_qv N (levyPath ω)) = ∑ i ∈ range N, X i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  have hQ : MemLp (∑ i ∈ range N, X i) 2 gaussSeq := memLp_finsetSum' _ hmem
  have hEQ : ∫ ω, (∑ i ∈ range N, X i) ω ∂gaussSeq = 1 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i hi => (sti_incr_moments (mem_range.1 hi)).1]
    rw [Finset.sum_congr rfl fun i hi => (sti_incr_moments (mem_range.1 hi)).2.1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hpair : Set.Pairwise (↑(range N)) fun i j => X i ⟂ᵢ[gaussSeq] X j := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact sti_incr_indep N h
    · exact (sti_incr_indep N h).symm
  have hVar : variance (∑ i ∈ range N, X i) gaussSeq ≤ g4 * (1 / (N : ℝ)) := by
    rw [IndepFun.variance_sum hmem hpair]
    calc ∑ i ∈ range N, variance (X i) gaussSeq
        ≤ ∑ _i ∈ range N, (1 / (N : ℝ)) ^ 2 * g4 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h := variance_le_expectation_sq (μ := gaussSeq)
            (hmem i hi).aestronglyMeasurable
          simp only [Pi.pow_apply] at h
          exact h.trans_eq (sti_incr_moments (mem_range.1 hi)).2.2.2
      _ = g4 * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hcheb := meas_ge_le_variance_div_sq hQ hc
  rw [hEQ] at hcheb
  refine (measure_mono fun ω hω => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hVar (sq_nonneg c))))
  have hω' : c ≤ ‖sti_qv N (levyPath ω) - 1‖ := hω
  have hval : (∑ i ∈ range N, X i) ω = sti_qv N (levyPath ω) := by rw [← hQe]
  change c ≤ |(∑ i ∈ range N, X i) ω - 1|
  rw [hval, ← Real.norm_eq_abs]
  exact hω'

/-- **The quadratic variation of Brownian motion** (Hansen, p. 593):
`Σ_{i<N} (W((i+1)/N) − W(i/N))² → 1` in probability under Wiener measure. -/
theorem sti_qv_tendsto [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) (fun (N : ℕ) f => sti_qv N f)
      atTop (fun _ => 1) := by
  have h := sti_qv_gaussSeq_tendsto
  intro ε hε
  have hc : ∀ N : ℕ, Continuous (sti_qv N) := fun N => by
    unfold sti_qv
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const))).pow 2
  refine (h ε hε).congr fun N => ?_
  rw [wienerMeasure, Measure.map_apply measurable_levyPath
    (isClosed_le continuous_const ((hc N).edist continuous_const)).measurableSet]
  rfl

/-! ### Theorem 16.8 -/

/-- Hansen, **Theorem 16.8** (Itô's integral, p. 561; proof p. 593): under Wiener measure the
stochastic integral of Definition 16.4 exists and `∫₀¹ W dW = ½(W(1)² − 1)`: the left
Riemann–Stieltjes sums `Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N))` converge in probability to
`½(W(1)² − 1)`. -/
theorem theorem_16_8 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) id id sti_ito := by
  unfold def_16_4
  have hq : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
      (fun (N : ℕ) f => sti_qv N f) atTop (fun _ => 1) := sti_qv_tendsto
  rw [tendstoInMeasure_iff_norm] at hq ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine measure_mono_ae ?_
  filter_upwards [def_9_3_zero] with f hf0 hf
  have hf' : ε ≤ ‖sti_riemann N f f - sti_ito f‖ := hf
  change ε ≤ ‖sti_qv N f - 1‖
  have h2 := sti_riemann_self hN f
  rw [hf0] at h2
  have e : sti_riemann N f f - sti_ito f = (1 - sti_qv N f) / 2 := by
    unfold sti_ito
    linarith
  rw [e, Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm] at hf'
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (sti_qv N f - 1)]

/-! ### Integrands `W − a − d r`: the demeaned and detrended Brownian motion -/

/-- Pathwise, for an integrand `X(r) = f(r) − a − d r`,
`Σ X(i/N) ΔW_i = Σ W(i/N) ΔW_i − a (W(1) − W(0)) − d (W(1) − N⁻¹ Σ_{i<N} W((i+1)/N))`. -/
theorem sti_riemann_lin_eq {N : ℕ} (hN : 0 < N) {X f : C(unitInterval, ℝ)} {a d : ℝ}
    (hX : ∀ r ∈ Set.Icc (0 : ℝ) 1, pathExt X r = pathExt f r - a - d * r) :
    sti_riemann N X f = sti_riemann N f f - a * (f 1 - f 0) -
      d * (f 1 - (1 / (N : ℝ)) * ∑ i ∈ range N, pathExt f (sti_grid N (i + 1))) := by
  have hs := sti_lin_sum hN (fun i => pathExt f (sti_grid N i))
  have ht := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i)) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at hs ht
  rw [← hs, ← ht]
  unfold sti_riemann
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hX _ (sti_grid_mem (Finset.mem_range.1 hi).le)]
  ring

/-- Hansen, pp. 562–564: for an integrand `X = W − a − d·r` whose coefficients `a, d` are
functionals of the path, `d` measurable (e.g. `∫₀¹ W`, or Hayashi's detrending coefficients), the
stochastic integral exists and
`∫₀¹ (W − a − d r) dW = ½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. The deterministic part is
summation by parts and the convergence of Riemann sums, `Σ (i/N) ΔW_i → W(1) − ∫₀¹ W`
pathwise. -/
theorem sti_riemann_lin [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {X : C(unitInterval, ℝ) → C(unitInterval, ℝ)} {a d : C(unitInterval, ℝ) → ℝ}
    (hd : Measurable d)
    (hX : ∀ f, ∀ r ∈ Set.Icc (0 : ℝ) 1, pathExt (X f) r = pathExt f r - a f - d f * r) :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) X id
      (fun f => sti_itoLin (a f) (d f) f) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  unfold def_16_4
  set c : ℕ → C(unitInterval, ℝ) → ℝ := fun N f =>
    f 1 - (1 / (N : ℝ)) * ∑ i ∈ range N, pathExt f (sti_grid N (i + 1)) with hc
  have hcc : ∀ N, Continuous (c N) := fun N => by
    simp only [hc]
    exact (continuous_eval_const 1).sub (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)))
  have h0 : def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) id id sti_ito := theorem_16_8
  have h1 := modes_tendstoInMeasure_iff_sub.1 h0
  have h2 : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
      (fun (N : ℕ) f => -(d f * (c N f - (f 1 - wInt f)))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N => ?_) (ae_of_all _ fun f => ?_)
    · exact (hd.mul ((hcc N).measurable.sub ((continuous_eval_const 1).measurable.sub
        continuous_wInt.measurable))).neg.aestronglyMeasurable
    · have hlim : Tendsto (fun N => c N f) atTop (𝓝 (f 1 - wInt f)) :=
        (sti_right_sum_tendsto f).const_sub (f 1)
      rw [show (0 : ℝ) = -(d f * ((f 1 - wInt f) - (f 1 - wInt f))) by ring]
      exact ((hlim.sub_const (f 1 - wInt f)).const_mul (d f)).neg
  have h3 := cmt_plim_add h1 h2
  rw [add_zero] at h3
  refine modes_tendstoInMeasure_iff_sub.2 (h3.congr' ?_ (ae_of_all _ fun _ => rfl))
  filter_upwards [eventually_gt_atTop 0] with N hN
  filter_upwards [def_9_3_zero] with f hf0
  simp only [id]
  rw [sti_riemann_lin_eq hN (hX f), hf0]
  simp only [hc, sti_itoLin]
  ring

/-- Hansen, p. 562: the stochastic integral of the demeaned Brownian motion
`W*(r) = W(r) − ∫₀¹ W`: `∫₀¹ W* dW = ½(W(1)² − 1) − W(1) ∫₀¹ W`. -/
theorem sti_demean_int [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) demeanPath id
      (fun f => sti_itoLin (wInt f) 0 f) :=
  sti_riemann_lin (a := wInt) measurable_const fun f r _ => by
    rw [pathExt_demeanPath]
    ring

/-- The detrending intercept `a = 4∫W − 6∫rW` is a continuous functional of the path. -/
theorem sti_continuous_detrendA : Continuous detrendA := by
  unfold detrendA
  exact (continuous_const.mul continuous_wInt).sub (continuous_const.mul continuous_wLinInt)

/-- The detrending slope `d = −6∫W + 12∫rW` is a continuous functional of the path. -/
theorem sti_continuous_detrendD : Continuous detrendD := by
  unfold detrendD
  exact (continuous_const.mul continuous_wInt).add (continuous_const.mul continuous_wLinInt)

/-- Hansen, p. 563: the stochastic integral of the detrended Brownian motion
`W**(r) = W(r) − a − d r` (Hayashi's `detrendPath`, the residual of the projection of `W` on
`(1, r)`): `∫₀¹ W** dW = ½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. -/
theorem sti_detrend_int [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) detrendPath id
      (fun f => sti_itoLin (detrendA f) (detrendD f) f) :=
  sti_riemann_lin sti_continuous_detrendD.measurable fun f _ hr => pathExt_detrendPath f hr

/-- The integral `∫₀¹ W* dW` is Hayashi's numerator `½([W^μ(1)]² − [W^μ(0)]² − 1)` of (9.3.13),
almost surely (`W(0) = 0`). -/
theorem sti_demean_eq [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), sti_itoLin (wInt f) 0 f =
      1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1) := by
  filter_upwards [def_9_3_zero] with f hf0
  simp only [sti_itoLin, sti_ito, demeanPath_apply, hf0]
  ring

/-- The integral `∫₀¹ W** dW` is Hayashi's numerator `½([W^τ(1)]² − [W^τ(0)]² − 1)` of (9.3.19),
almost surely (`W(0) = 0` and `∫₀¹ W = a + d/2`). -/
theorem sti_detrend_eq [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      sti_itoLin (detrendA f) (detrendD f) f =
        1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1) := by
  filter_upwards [def_9_3_zero] with f hf0
  simp only [sti_itoLin, sti_ito, detrendPath_apply, hf0, Set.Icc.coe_one, Set.Icc.coe_zero]
  rw [wInt_eq_detrendA_add]
  ring

/-! ### Theorem 16.6: the random-walk application -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The ergodic theorem for the squared increments: for `Y_k = Y_0 + e_0 + ⋯ + e_{k−1}` with
`e` strictly stationary, ergodic and square integrable, `T⁻¹ Σ_{k<T} (ΔY_k)² → E e_0²` in
probability (F5's `ergthm_comp`). -/
theorem sti_incrSq [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : ∀ k, Measurable (e k))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    {Y : ℕ → Ω → ℝ} (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => Y k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have h := (ergthm_comp he hst herg (f := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).2
  refine h.congr_left fun T => ae_of_all _ fun ω => ?_
  simp only [sampleMean, incrSq, smul_eq_mul, one_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [hY (k + 1), hY k, sum_range_succ]
  ring

/-- Hansen, p. 559, the basic application of **Theorem 16.6** jointly with the denominator of
§16.9 (scalar): for `S_k = e_0 + ⋯ + e_{k−1}` with `(e_t, ℱ_t)` a strictly stationary and ergodic
martingale difference sequence, `σ² = E e_t² ∈ (0, ∞)`,
`(n⁻² Σ_{k<n} S_k², n⁻¹ Σ_{k<n} S_k e_k) →d (σ² ∫₀¹ W², σ² ∫₀¹ W dW)` with
`∫₀¹ W dW = ½(W(1)² − 1)` (Theorem 16.8). The proof is the exact identity
`n⁻¹ Σ S_k e_k = ½(S_n²/n − n⁻¹ Σ e_k²)`, the FCLT (`theorem_16_1`), the ergodic theorem for
`e_k²` and Slutsky (Hayashi's `prop_9_2_of_fclt`). -/
theorem theorem_16_6_joint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((1 / (n : ℝ) ^ 2) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) ^ 2,
        (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) * e k ω)) atTop
      (fun f => ((∫ ω, e 0 ω ^ 2 ∂P) * wSqInt f, (∫ ω, e 0 ω ^ 2 ∂P) * sti_ito f))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hSm : ∀ k, Measurable fun ω => ∑ i ∈ range k, e i ω := fun k =>
    Finset.measurable_sum _ fun i _ => hgm i
  have hF := theorem_16_1 hmds hst herg hL hσ
  have hq := sti_incrSq hgm hst herg hL (Y := fun k ω => ∑ i ∈ range k, e i ω)
    (fun k ω => by simp)
  have h := (prop_9_2_of_fclt hSm _ _ hF hq).continuous_comp
    (g := fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, prop92Stats, urSq]
    refine Prod.ext rfl ?_
    simp only [urCross]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ]
    ring
  · simp only [Function.comp_apply, prop92Limit, Real.sq_sqrt hσ.le, sti_ito]
    refine Prod.ext rfl ?_
    simp only
    ring

/-- Hansen, p. 559, the basic application of **Theorem 16.6** (scalar): for the random walk
`S_k = e_0 + ⋯ + e_{k−1}` of a strictly stationary and ergodic martingale difference sequence
with `σ² = E e_t² ∈ (0, ∞)`, `n⁻¹ Σ_{k<n} S_k e_k →d ∫₀¹ B dB = σ² ∫₀¹ W dW = σ²(W(1)² − 1)/2`.
The general Theorem 16.6 (Kurtz–Protter weak convergence of stochastic integrals) is not
formalised. -/
theorem theorem_16_6 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) * e k ω) atTop
      (fun f => (∫ ω, e 0 ω ^ 2 ∂P) * sti_ito f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  exact (theorem_16_6_joint hmds hst herg hL hσ).continuous_comp continuous_snd

/-! ### Theorem 16.7: serially correlated increments -/

/-- Hansen, **Theorem 16.7** (p. 559; proof p. 592), scalar, for a linear process: let
`Z_t = Σ_j ψ_j ε_{t−j}` with one-summable `ψ` and i.i.d. white noise `ε`, `σ² = E ε_t² > 0`, and
`S_k = Z_1 + ⋯ + Z_k`. Then `n⁻¹ Σ_{k<n} S_k Z_{k+1} →d ω² ∫₀¹ W dW + Λ` with the long-run
variance `ω² = ψ(1)²σ²` and `Λ = (ω² − Σ)/2`, `Σ = E Z_t²`; `theorem_16_7_lambda` identifies
`Λ = Σ_{j ≥ 1} E[Z_{t−j} Z_t]`, so `ω² = Σ + 2Λ`. The proof is the identity
`n⁻¹ Σ S_k Z_{k+1} = ½(S_n²/n − n⁻¹ Σ Z_k²)` and Hayashi's Proposition 9.2(b) (`prop_9_2`).
Hansen assumes the mixing conditions of Theorem 16.4; the linear-process case is formalised. -/
theorem theorem_16_7 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (1 / (n : ℝ)) * ∑ k ∈ range n,
        (∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω) * asFilt ψ ε ((k : ℤ) + 1) ω) atTop
      (fun f => (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 * sti_ito f +
        ((psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 - ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) / 2)
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := (prop_9_2 hε hind hid hwn hσ hψ
    (ξ := fun k ω => ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω)
    (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
    (fun t ω => by simp)).continuous_comp
    (g := fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) (by fun_prop)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, prop92Stats, urCross]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ]
    ring
  · simp only [Function.comp_apply, prop92Limit, sti_ito]
    ring

/-- Hansen, **Theorem 16.7** (p. 559), the one-sided long-run covariance: for the linear process
of `theorem_16_7`, `Λ = (ω² − Σ)/2 = Σ_{j ≥ 1} γ_j`, where `γ_j = Cov(Z_{t+j}, Z_t)` are the
autocovariances of the MA(∞) process (F5's `maInf`, almost surely equal to `Z`), i.e.
`ω² = Σ + Λ + Λ'` (scalar (16.5)). Proof: `γ_j = σ² Σ_k ψ_{j+k}ψ_k` (Hayashi's (6.1.7),
`prop_6_1_b`) and `Σ_k ψ_k² + 2 Σ_{ℓ ≥ 0} Σ_k ψ_{ℓ+1+k}ψ_k = ψ(1)²` (`lclt_lrv_identity`). -/
theorem theorem_16_7_lambda [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) :
    ((psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 - ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) / 2 =
      ∑' l : ℕ, autocov P (maInf P 0 ψ ε hwn.1.1) ((l + 1 : ℕ) : ℤ) := by
  have hs := bn_abs_summable hψ
  have hσ2 : autocov P ε 0 = ∫ ω, ε 0 ω ^ 2 ∂P := by
    unfold autocov
    rw [covariance_self (hε 0).aemeasurable,
      variance_of_integral_eq_zero (hε 0).aemeasurable (hwn.2.1 0)]
  have hma := prop_6_1_a hwn hs 0
  have hmb := prop_6_1_b hwn hs 0
  have hm0 : AEMeasurable (maInf P 0 ψ ε hwn.1.1 0) P :=
    (hma.1.1 0).aestronglyMeasurable.aemeasurable
  have hγ0 : ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P =
      (∫ ω, ε 0 ω ^ 2 ∂P) * ∑' k, ψ (0 + k) * ψ k := by
    have hae := (prop_6_1_d hε hind hid hwn hs 0).2.2 0
    have h1 : ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P = ∫ ω, maInf P 0 ψ ε hwn.1.1 0 ω ^ 2 ∂P :=
      integral_congr_ae (hae.mono fun ω hω => by
        simp only at hω ⊢
        rw [← hω, zero_add])
    have h2 := hmb.2 0
    rw [hσ2] at h2
    unfold autocov at h2
    rw [Nat.cast_zero, covariance_self hm0,
      variance_of_integral_eq_zero hm0 (hmb.1 0)] at h2
    rw [h1, h2]
  have hΛ : ∑' l : ℕ, autocov P (maInf P 0 ψ ε hwn.1.1) ((l + 1 : ℕ) : ℤ) =
      (∫ ω, ε 0 ω ^ 2 ∂P) * ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by rw [hmb.2 (l + 1), hσ2]
  rw [hγ0, hΛ, mul_pow, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have hl := lclt_lrv_identity hs
  unfold psiOne
  linear_combination (-(∫ ω, ε 0 ω ^ 2 ∂P) / 2) * hl

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cointegration and the Granger representation theorem

Hansen, *Econometrics* (2022), §§16.16–16.18, pp. 577–583, with the proofs of Theorems 16.17
and 16.18 in §16.22, pp. 594–597. The algebra is Hayashi's Chapter 10 (`HAYCointegration`):
`vecm_identity`, `eq_10_1_16`, `eq_10_2_25`, `gr_rows_inv` and the Granger representation
theorem for a VAR, `granger_var`.

* §16.16: the VAR in levels (16.14) and the mixed form (16.15) are equivalent (`eq_16_15`), with
  `A = 0` when `A₁ + ⋯ + A_p = I_m` (`coi_levels_identity`, `coi_levels_iff_diff`), and a VAR(p−1)
  in differences is such a levels VAR (`eq_16_14`). Theorem 16.16 (asymptotics) is not here.
* Definition 16.5 is stated through the linear-process characterisation that the proof of
  Theorem 16.17 uses (`coi_IsCoint`): for `ΔY_t = θ + Θ(L)e_t`, `β'Θ(1) = 0`, `β'θ = 0` and
  `β⊥'Θ(1)` of full row rank `m − r` (departure: the book defines cointegration by `β'Y_t` and
  `β⊥'ΔY_t` being I(0)).
* Theorem 16.17: part 1 (`theorem_16_17_part1`, via the projection identity `coi_proj`); part 2,
  (16.17) (`theorem_16_17_part2`, for one-summable `Θ(L)` and strictly stationary innovations as
  in Hayashi's (10.1.16)); part 3, the partitioned-inverse core `A(1) = H_ηD(1)⁻¹[β'; 0] =
  η⊥(β'Θ*(1)η⊥)⁻¹β' = −αβ'` (`theorem_16_17_part3`, `coi_partitioned`); part 4, the lag-polynomial
  identity (`theorem_16_17_part4`) and the error-correction form for a finite-order VAR
  (`theorem_16_17_part4_vecm`); part 5 (`theorem_16_17_part5`). The inversion of `D(L)` as an
  infinite-order lag series (VMA to VAR(∞)) and the root conditions of parts 3–4 are not
  formalised; `η̄` is any matrix with `η'η̄` nonsingular (the book's `η(η'η)^{-1/2}`).
* Printed signs: part 3's `A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'` (p. 580) has the wrong sign
  (`theorem_16_17_part3_printed_false`); part 5's `a = αµ` (p. 596) should be `a = −αµ`
  (`theorem_16_17_part5_printed_false`); the relation `D(z) = diag(1 − z, 1)HΘ(z)H_η` (p. 595)
  should be `diag(1 − z, 1)D(z) = H'Θ(z)H_η` (`coi_part3_Dz`, `coi_part3_Dz_printed_false`).
  Instance: `coi_part3_instance`.
* Theorem 16.18 for the finite-order VECM (16.23) (`theorem_16_18`, departure from the book's
  VAR(∞)), from `granger_var` with `Φ(1) = −αβ'`, `B = −α`, `A = β`, `ζ_s = Γ_s`; the levels
  coefficients of a VECM (`coi_vecmPhi`, `coi_vecm_iff_var`); instance `theorem_16_18_instance`
  (`β = (1, −1)'`).
* §16.18, trend models 2, 4, 5 (`coi_trend_model2`, `coi_trend_model4`, `coi_trend_model5`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory Matrix Finset PowerSeries Hayashi.Cointegration
open Econometrics.ErgodicStationary

/-! ### §16.16: the VAR in levels and the mixed form -/

/-- Hansen, §16.16, (16.14)–(16.15) (p. 577), the algebraic identity behind the equivalence:
for any vectors `x_j` (`x_j = Y_{t−j}`), `Σ_{j=1}^p A_jx_j = x₁ + Σ_{s=1}^{p−1} D_s(x_s − x_{s+1})`
when `A₁ + ⋯ + A_p = I_m`, with `D_s = −(A_{s+1} + ⋯ + A_p)` (Hayashi's `vecmZeta`). -/
theorem coi_levels_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (A : ℕ → Matrix ι ι ℝ) (hA : ∑ j ∈ Ico 1 (p + 1), A j = 1) (x : ℕ → ι → ℝ) :
    ∑ j ∈ Ico 1 (p + 1), A j *ᵥ x j =
      x 1 + ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (x s - x (s + 1)) := by
  rw [vecm_identity, hA, one_mulVec]

/-- Hansen, **(16.14) ⇔ (16.15)** (p. 577): the VAR in levels
`Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + e_t` holds at `t` iff the mixed form
`ΔY_t = AY_{t−1} + D₁ΔY_{t−1} + ⋯ + D_{p−1}ΔY_{t−p+1} + e_t` does, with `A = A₁ + ⋯ + A_p − I_m`
and `D_s = −(A_{s+1} + ⋯ + A_p)` (corollary of Hayashi's `vecm_identity`). -/
theorem eq_16_15 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (A : ℕ → Matrix ι ι ℝ)
    (Y e : ℤ → ι → ℝ) (t : ℤ) :
    Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + e t ↔
      Y t - Y (t - 1) = (∑ j ∈ Ico 1 (p + 1), A j - 1) *ᵥ Y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t := by
  have h := vecm_identity p A (fun j => Y (t - j))
  simp only [Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub] at h
  rw [h, sub_mulVec, one_mulVec]
  constructor
  · intro h'; rw [h']; abel
  · intro h'
    calc Y t = (Y t - Y (t - 1)) + Y (t - 1) := by abel
      _ = _ := by rw [h']; abel

/-- Hansen, §16.16 (p. 577): when `A₁ + ⋯ + A_p = I_m` the mixed form (16.15) has `A = 0`, i.e.
the VAR in levels (16.14) is the VAR(p−1) in differences `ΔY_t = D₁ΔY_{t−1} + ⋯ + e_t`. -/
theorem coi_levels_iff_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (A : ℕ → Matrix ι ι ℝ) (hA : ∑ j ∈ Ico 1 (p + 1), A j = 1) (Y e : ℤ → ι → ℝ) (t : ℤ) :
    Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + e t ↔
      Y t - Y (t - 1) = ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t := by
  rw [eq_16_15, hA, sub_self, zero_mulVec, zero_add]

/-! ### VAR coefficients of a VECM -/

/-- The partial sums `G_0 = −(I + Π)`, `G_s = Γ_s` (`1 ≤ s < p`), `G_s = 0` (`s ≥ p`) whose
differences are the levels coefficients of the VECM `ΔY_t = ΠY_{t−1} + Σ_{s<p} Γ_sΔY_{t−s} + ⋯`. -/
def coi_vecmG {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ)
    (s : ℕ) : Matrix ι ι ℝ :=
  if s = 0 then -(1 + Pm) else if s < p then Γ s else 0

/-- The VAR-in-levels coefficients of the VECM: `A_j = G_j − G_{j−1}`, i.e. `A₁ = I + Π + Γ₁`,
`A_j = Γ_j − Γ_{j−1}`, `A_p = −Γ_{p−1}`. -/
def coi_vecmPhi {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ)
    (j : ℕ) : Matrix ι ι ℝ :=
  coi_vecmG p Pm Γ j - coi_vecmG p Pm Γ (j - 1)

/-- Telescoping: `A_{s+1} + ⋯ + A_{s+n} = G_{s+n} − G_s`. -/
theorem coi_vecmPhi_tail {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) (s n : ℕ) :
    ∑ i ∈ Ico (s + 1) (s + 1 + n), coi_vecmPhi p Pm Γ i =
      coi_vecmG p Pm Γ (s + n) - coi_vecmG p Pm Γ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s + 1 + (n + 1) = s + 1 + n + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih,
      coi_vecmPhi, show s + 1 + n - 1 = s + n by omega, show s + (n + 1) = s + 1 + n by omega]
    abel

/-- `A₁ + ⋯ + A_p = I + Π`. -/
theorem coi_vecmPhi_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) : ∑ i ∈ Ico 1 (p + 1), coi_vecmPhi p Pm Γ i = 1 + Pm := by
  have h := coi_vecmPhi_tail p Pm Γ 0 p
  rw [show 0 + 1 + p = p + 1 by omega, zero_add] at h
  rw [h]
  simp [coi_vecmG, show p ≠ 0 by omega]

/-- `Φ(1) = I − A₁ − ⋯ − A_p = −Π` (Hayashi's `varOne`). -/
theorem coi_vecmPhi_varOne {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ) : varOne p (coi_vecmPhi p Pm Γ) = -Pm := by
  rw [varOne, coi_vecmPhi_sum hp]
  abel

/-- The VECM coefficients of the levels VAR are recovered: `vecmZeta s = Γ_s` for
`1 ≤ s < p`. -/
theorem coi_vecmPhi_zeta {ι : Type*} [DecidableEq ι] {p : ℕ} (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) {s : ℕ} (hs : 1 ≤ s) (hsp : s < p) :
    vecmZeta p (coi_vecmPhi p Pm Γ) s = Γ s := by
  have h := coi_vecmPhi_tail p Pm Γ s (p - s)
  rw [show s + 1 + (p - s) = p + 1 by omega, show s + (p - s) = p by omega] at h
  rw [vecmZeta, h]
  simp [coi_vecmG, show s ≠ 0 by omega, show p ≠ 0 by omega, hsp]

/-- Hansen, §16.16 (p. 577): a VAR(p−1) in differences `ΔY_t = D₁ΔY_{t−1} + ⋯ +
D_{p−1}ΔY_{t−p+1} + e_t` is the VAR in levels (16.14) with `A₁ = I + D₁`, `A_j = D_j − D_{j−1}`,
`A_p = −D_{p−1}`, whose coefficients sum to `I_m`. -/
theorem eq_16_14 {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    (D : ℕ → Matrix ι ι ℝ) (Y e : ℤ → ι → ℝ) (t : ℤ) :
    ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p 0 D j = 1 ∧
      (Y t - Y (t - 1) = ∑ s ∈ Ico 1 p, D s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t ↔
        Y t = ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p 0 D j *ᵥ Y (t - j) + e t) := by
  have hs := coi_vecmPhi_sum hp (0 : Matrix ι ι ℝ) D
  rw [add_zero] at hs
  refine ⟨hs, ?_⟩
  rw [coi_levels_iff_diff p _ hs]
  have hz : ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p 0 D) s *ᵥ (Y (t - s) - Y (t - s - 1)) =
      ∑ s ∈ Ico 1 p, D s *ᵥ (Y (t - s) - Y (t - s - 1)) :=
    Finset.sum_congr rfl fun s hs' => by
      rw [coi_vecmPhi_zeta 0 D (Finset.mem_Ico.1 hs').1 (Finset.mem_Ico.1 hs').2]
  rw [hz]

/-- Hansen, (16.23) (p. 586) and the VECM of Theorem 16.18 (p. 582): the VECM
`ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` holds at `t` iff the VAR in
levels `Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + a + e_t` does, with `A = coi_vecmPhi p (αβ') Γ`. -/
theorem coi_vecm_iff_var {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ℕ}
    (hp : 1 ≤ p) (α β : Matrix ι κ ℝ) (Γ : ℕ → Matrix ι ι ℝ) (a : ι → ℝ) (Y e : ℤ → ι → ℝ)
    (t : ℤ) :
    Y t - Y (t - 1) = α *ᵥ (βᵀ *ᵥ Y (t - 1)) +
        ∑ s ∈ Ico 1 p, Γ s *ᵥ (Y (t - s) - Y (t - s - 1)) + a + e t ↔
      Y t = ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p (α * βᵀ) Γ j *ᵥ Y (t - j) + (a + e t) := by
  have h := eq_16_15 p (coi_vecmPhi p (α * βᵀ) Γ) Y (fun t => a + e t) t
  rw [Iff.comm, h, coi_vecmPhi_sum hp, add_sub_cancel_left, mulVec_mulVec, add_assoc _ a]
  have hz : ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p (α * βᵀ) Γ) s *ᵥ
      (Y (t - s) - Y (t - s - 1)) = ∑ s ∈ Ico 1 p, Γ s *ᵥ (Y (t - s) - Y (t - s - 1)) :=
    Finset.sum_congr rfl fun s hs' => by
      rw [coi_vecmPhi_zeta _ Γ (Finset.mem_Ico.1 hs').1 (Finset.mem_Ico.1 hs').2]
  rw [hz]

/-! ### Definition 16.5 and Theorem 16.17, part 1 -/

/-- Hansen, **Definition 16.5** (p. 579), through the linear-process characterisation used in
the proof of Theorem 16.17, part 1 (p. 594): for `ΔY_t = θ + Θ(L)e_t` with long-run impact
`Θ(1) = Θ1`, the `m × r` matrix `β` (with complement `β⊥`) is a matrix of cointegrating vectors iff
`β'Θ(1) = 0` (`β'Y_t` has no stochastic trend), `β'θ = 0` (no linear trend) and `β⊥'Θ(1)` has
full row rank `m − r` (`β⊥'ΔY_t` has positive definite long-run variance). -/
def coi_IsCoint {ι κ μ : Type*} [Fintype ι] [Fintype μ] (θ : ι → ℝ) (Θ1 : Matrix ι ι ℝ)
    (β : Matrix ι κ ℝ) (βp : Matrix ι μ ℝ) : Prop :=
  βᵀ * Θ1 = 0 ∧ βᵀ *ᵥ θ = 0 ∧ (βpᵀ * Θ1).rank = Fintype.card μ

/-- Hansen, p. 594: `η = Θ(1)'β⊥(β⊥'β⊥)⁻¹`. -/
noncomputable def coi_eta {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (Θ1 : Matrix ι ι ℝ) : Matrix ι μ ℝ :=
  Θ1ᵀ * βp * (βpᵀ * βp)⁻¹

/-- Hansen, p. 594: `γ = (β⊥'β⊥)⁻¹β⊥'θ`. -/
noncomputable def coi_gamma {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (θ : ι → ℝ) : μ → ℝ :=
  (βpᵀ * βp)⁻¹ *ᵥ (βpᵀ *ᵥ θ)

/-- The projection identity `β(β'β)⁻¹β' + β⊥(β⊥'β⊥)⁻¹β⊥' = I_m` for `[β, β⊥]` square with
`β'β⊥ = 0` and both of full column rank (from Hayashi's `gr_rows_inv`). -/
theorem coi_proj {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ}
    (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ) (hββp : βᵀ * βp = 0) :
    β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ = 1 := by
  have h := (gr_rows_inv e hβ hβp hββp).2
  rwa [fromCols_mul_fromRows] at h

/-- `η' = (β⊥'β⊥)⁻¹β⊥'Θ(1)`. -/
theorem coi_eta_transpose {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (Θ1 : Matrix ι ι ℝ) :
    (coi_eta βp Θ1)ᵀ = (βpᵀ * βp)⁻¹ * βpᵀ * Θ1 := by
  simp only [coi_eta, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

/-- Hansen, **Theorem 16.17**, part 1 (p. 580; proof pp. 594–595): if `β` is a matrix of
cointegrating vectors (Definition 16.5, `coi_IsCoint`), then `Θ(1) = β⊥η'` and `θ = β⊥γ` with
`η = Θ(1)'β⊥(β⊥'β⊥)⁻¹` and `γ = (β⊥'β⊥)⁻¹β⊥'θ`, and `η` (`m × (m − r)`) and `Θ(1)` have rank
`m − r`. -/
theorem theorem_16_17_part1 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ}
    {βp : Matrix ι μ ℝ} (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ)
    (hββp : βᵀ * βp = 0) {θ : ι → ℝ} {Θ1 : Matrix ι ι ℝ} (hc : coi_IsCoint θ Θ1 β βp) :
    Θ1 = βp * (coi_eta βp Θ1)ᵀ ∧ θ = βp *ᵥ coi_gamma βp θ ∧
      (coi_eta βp Θ1).rank = Fintype.card μ ∧ Θ1.rank = Fintype.card μ := by
  classical
  obtain ⟨h1, h2, h3⟩ := hc
  have hP := coi_proj e hβ hβp hββp
  have hΘ : Θ1 = βp * (coi_eta βp Θ1)ᵀ := by
    rw [coi_eta_transpose]
    calc Θ1 = 1 * Θ1 := (Matrix.one_mul _).symm
      _ = (β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ) * Θ1 := by rw [hP]
      _ = β * (βᵀ * β)⁻¹ * (βᵀ * Θ1) + βp * ((βpᵀ * βp)⁻¹ * βpᵀ * Θ1) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_zero, zero_add]
  have hθ : θ = βp *ᵥ coi_gamma βp θ := by
    calc θ = (1 : Matrix ι ι ℝ) *ᵥ θ := (one_mulVec θ).symm
      _ = (β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ) *ᵥ θ := by rw [hP]
      _ = (β * (βᵀ * β)⁻¹) *ᵥ (βᵀ *ᵥ θ) + βp *ᵥ coi_gamma βp θ := by
        simp only [add_mulVec, mulVec_mulVec, coi_gamma, Matrix.mul_assoc]
      _ = _ := by rw [h2, mulVec_zero, zero_add]
  have hr : Fintype.card μ ≤ (coi_eta βp Θ1).rank :=
    calc Fintype.card μ = (βpᵀ * Θ1).rank := h3.symm
      _ = (βpᵀ * βp * (coi_eta βp Θ1)ᵀ).rank := by rw [Matrix.mul_assoc, ← hΘ]
      _ ≤ (coi_eta βp Θ1)ᵀ.rank := rank_mul_le_right _ _
      _ = _ := rank_transpose _
  have hr' : (coi_eta βp Θ1).rank ≤ Fintype.card μ := rank_le_card_width _
  refine ⟨hΘ, hθ, le_antisymm hr' hr, le_antisymm ?_ ?_⟩
  · calc Θ1.rank = (βp * (coi_eta βp Θ1)ᵀ).rank := by rw [← hΘ]
      _ ≤ (coi_eta βp Θ1)ᵀ.rank := rank_mul_le_right _ _
      _ = (coi_eta βp Θ1).rank := rank_transpose _
      _ ≤ _ := hr'
  · rw [← h3]; exact rank_mul_le_right _ _

/-! ### Theorem 16.17, part 2: the Beveridge–Nelson decomposition (16.17) -/

/-- Hansen, **Theorem 16.17**, part 2, **(16.17)** (p. 580; proof p. 595): for the cointegrated
I(1) system `Y_t = Y₀ + θt + ΔY₁ + ⋯` with `ΔY_t − θ = Θ(L)e_t`, almost surely, for all `t ≥ 0`,
`Y_t = β⊥(γt + η'S_t) + U_t + V₀` with `S_t = e₁ + ⋯ + e_t`, `U_t = Θ*(L)e_t` and
`V₀ = Y₀ − U₀`. From Hayashi's (10.1.16) (`eq_10_1_16`) and part 1. -/
theorem theorem_16_17_part2 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ}
    (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ) (hββp : βᵀ * βp = 0)
    {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε)
    (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P) {Θ : Matrix ι ι ℝ⟦X⟧}
    (hΘ : LagOneSummable Θ) (θ : ι → ℝ) {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + (t : ℝ) • θ + ∑ s ∈ range t, vmaPath Θ ε ((s : ℤ) + 1) ω)
    (hc : coi_IsCoint θ (lagOne Θ) β βp) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = βp *ᵥ ((t : ℝ) • coi_gamma βp θ +
        (coi_eta βp (lagOne Θ))ᵀ *ᵥ ∑ s ∈ range t, ε ((s : ℤ) + 1) ω) +
      vmaPath (lagBN Θ) ε t ω + (Y 0 ω - vmaPath (lagBN Θ) ε 0 ω) := by
  classical
  obtain ⟨h1, h2, -, -⟩ := theorem_16_17_part1 e hβ hβp hββp hc
  filter_upwards [eq_10_1_16 hε hst hint hΘ θ hY] with ω hω t
  rw [hω t, mulVec_add, mulVec_smul, ← h2, mulVec_mulVec, ← h1]

/-! ### Theorem 16.17, parts 3 and 5: the partitioned inverse -/

/-- Hansen, p. 595: `D(1) = [β'Θ*(1); η']H_η` with `H_η = [η⊥, η̄]`. -/
def coi_D1 {ι κ μ : Type*} [Fintype ι] (β : Matrix ι κ ℝ) (Θs1 : Matrix ι ι ℝ)
    (η : Matrix ι μ ℝ) (ηp : Matrix ι κ ℝ) (ηb : Matrix ι μ ℝ) : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ :=
  fromRows (βᵀ * Θs1) ηᵀ * fromCols ηp ηb

/-- Hansen, Theorem 16.17, part 4 (p. 580): `α = −η⊥(β'Θ*(1)η⊥)⁻¹`. -/
noncomputable def coi_alpha {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (β : Matrix ι κ ℝ) (Θs1 : Matrix ι ι ℝ) (ηp : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  -(ηp * (βᵀ * Θs1 * ηp)⁻¹)

/-- A block upper-triangular matrix `[[P, Q], [0, R]]` with `P`, `R` nonsingular is nonsingular,
and its inverse maps `[V; 0]` to `[P⁻¹V; 0]`. -/
theorem coi_blockTri_solve {κ μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {Pk : Matrix κ κ ℝ} (Q : Matrix κ μ ℝ) {R : Matrix μ μ ℝ} (hP : Pk.det ≠ 0)
    (hR : R.det ≠ 0) (V : Matrix κ ν ℝ) :
    (fromBlocks Pk Q 0 R).det ≠ 0 ∧
      (fromBlocks Pk Q 0 R)⁻¹ * fromRows V (0 : Matrix μ ν ℝ) =
        fromRows (Pk⁻¹ * V) (0 : Matrix μ ν ℝ) := by
  have hdet : (fromBlocks Pk Q 0 R).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hP hR
  refine ⟨hdet, ?_⟩
  have hM : fromBlocks Pk Q 0 R * fromRows (Pk⁻¹ * V) (0 : Matrix μ ν ℝ) =
      fromRows V (0 : Matrix μ ν ℝ) := by
    rw [fromBlocks_mul_fromRows, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit hP)]
    simp
  rw [← hM]
  exact nonsing_inv_mul_cancel_left _ _ (Ne.isUnit hdet)

/-- `D(1) = [[β'Θ*(1)η⊥, β'Θ*(1)η̄], [0, η'η̄]]` when `η'η⊥ = 0` (Hansen, p. 595). -/
theorem coi_D1_eq {ι κ μ : Type*} [Fintype ι] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ}
    {η : Matrix ι μ ℝ} {ηp : Matrix ι κ ℝ} (ηb : Matrix ι μ ℝ) (hηp : ηᵀ * ηp = 0) :
    coi_D1 β Θs1 η ηp ηb = fromBlocks (βᵀ * Θs1 * ηp) (βᵀ * Θs1 * ηb) 0 (ηᵀ * ηb) := by
  rw [coi_D1, fromRows_mul_fromCols, hηp]

/-- The partitioned-inverse step of Hansen's proof of Theorem 16.17, parts 3 and 5 (p. 596):
`H_ηD(1)⁻¹[V; 0] = η⊥(β'Θ*(1)η⊥)⁻¹V` for any `V`. -/
theorem coi_partitioned {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) (V : Matrix κ ν ℝ) :
    (coi_D1 β Θs1 η ηp ηb).det ≠ 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows V (0 : Matrix μ ν ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * V := by
  rw [coi_D1_eq ηb hηp]
  obtain ⟨hd, hs⟩ := coi_blockTri_solve (βᵀ * Θs1 * ηb) hP hR V
  refine ⟨hd, ?_⟩
  rw [Matrix.mul_assoc, hs, fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

/-- Hansen, **Theorem 16.17**, part 3 (p. 580; proof pp. 595–596), the algebraic core: if
`η'η⊥ = 0`, `β'Θ*(1)η⊥` is nonsingular (condition (b)) and `η'η̄` is nonsingular, then `D(1)` is
nonsingular and `A(1) = H_ηD(1)⁻¹[β'; 0] = η⊥(β'Θ*(1)η⊥)⁻¹β' = −αβ'` with
`α = −η⊥(β'Θ*(1)η⊥)⁻¹`. (The book's statement has the opposite sign,
`theorem_16_17_part3_printed_false`.) -/
theorem theorem_16_17_part3 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) :
    (coi_D1 β Θs1 η ηp ηb).det ≠ 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows βᵀ (0 : Matrix μ ι ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * βᵀ ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows βᵀ (0 : Matrix μ ι ℝ) =
        -(coi_alpha β Θs1 ηp * βᵀ) := by
  obtain ⟨hd, h⟩ := coi_partitioned hηp hP hR βᵀ
  refine ⟨hd, h, ?_⟩
  rw [h, coi_alpha, Matrix.neg_mul, neg_neg]

/-- Hansen, **Theorem 16.17**, part 5 (p. 580; proof p. 596): with `θ = 0`, `γ = 0` and the
intercept is `a = H_ηD(1)⁻¹[µ; 0] = η⊥(β'Θ*(1)η⊥)⁻¹µ = −αµ`, so `a` lies in the column space of
`α` (`a = α(−µ)`). The book's last step "`= αµ`" is a sign slip
(`theorem_16_17_part5_printed_false`). -/
theorem theorem_16_17_part5 {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) (βp : Matrix ι μ ℝ)
    (mu : Matrix κ ν ℝ) :
    coi_gamma βp 0 = 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows mu (0 : Matrix μ ν ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * mu ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows mu (0 : Matrix μ ν ℝ) =
        coi_alpha β Θs1 ηp * (-mu) := by
  obtain ⟨-, h⟩ := coi_partitioned hηp hP hR mu
  refine ⟨by simp [coi_gamma], h, ?_⟩
  rw [h, coi_alpha, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-! ### Theorem 16.17: a concrete instance and the printed signs -/

/-- `u = (1, 0)'`. -/
def coi_u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `v = (0, 1)'`. -/
def coi_v : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- `u'u = 1`. -/
theorem coi_uu : coi_uᵀ * coi_u = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, Matrix.mul_apply, Fin.sum_univ_two]

/-- `v'v = 1`. -/
theorem coi_vv : coi_vᵀ * coi_v = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- `v'u = 0`. -/
theorem coi_vu : coi_vᵀ * coi_u = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- `u'v = 0`. -/
theorem coi_uv : coi_uᵀ * coi_v = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- The hypotheses of Theorem 16.17, parts 3 and 5, are jointly satisfiable: `m = 2`, `r = 1`,
`β = η⊥ = (1, 0)'`, `β⊥ = η = η̄ = (0, 1)'`, `Θ*(1) = I₂` (so `Θ(1) = β⊥η'` has rank 1,
`β'Θ*(1)η⊥ = 1`, `η'η̄ = 1`); then `α = −(1, 0)'`. -/
theorem coi_part3_instance :
    coi_vᵀ * coi_u = 0 ∧ (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * coi_u).det ≠ 0 ∧
      (coi_vᵀ * coi_v).det ≠ 0 ∧ coi_alpha coi_u 1 coi_u = -coi_u := by
  refine ⟨coi_vu, by simp [coi_uu], by simp [coi_vv], ?_⟩
  simp [coi_alpha, coi_uu]

/-- Hansen, Theorem 16.17, part 3 (p. 580), **printed sign refuted**: the statement gives
`A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'`, but the proof (p. 596) computes `A(1) = H_ηD(1)⁻¹[β'; 0] =
+η⊥(β'Θ*(1)η⊥)⁻¹β'` (`theorem_16_17_part3`); they differ whenever `A(1) ≠ 0`, e.g. in
`coi_part3_instance`. -/
theorem theorem_16_17_part3_printed_false :
    fromCols coi_u coi_v * (coi_D1 coi_u 1 coi_v coi_u coi_v)⁻¹ *
        fromRows coi_uᵀ (0 : Matrix (Fin 1) (Fin 2) ℝ) ≠
      -(coi_u * (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * coi_u)⁻¹ * coi_uᵀ) := by
  obtain ⟨h0, hP, hR, -⟩ := coi_part3_instance
  rw [(theorem_16_17_part3 h0 hP hR).2.1, Matrix.mul_one, coi_uu, inv_one, Matrix.mul_one]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [coi_u, Matrix.mul_apply, vecMul, dotProduct] at h00

/-- Hansen, Theorem 16.17, part 5 (p. 596), **printed sign refuted**: the proof ends
"`a = η⊥(β'Θ*(1)η⊥)⁻¹µ = αµ`", but with `α = −η⊥(β'Θ*(1)η⊥)⁻¹` (part 4) the intercept is
`−αµ` (`theorem_16_17_part5`); in `coi_part3_instance` with `µ = 1` it is `(1, 0)' ≠ αµ`. -/
theorem theorem_16_17_part5_printed_false :
    fromCols coi_u coi_v * (coi_D1 coi_u 1 coi_v coi_u coi_v)⁻¹ *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠
      coi_alpha coi_u 1 coi_u * (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨h0, hP, hR, hα⟩ := coi_part3_instance
  rw [(theorem_16_17_part5 h0 hP hR coi_v (1 : Matrix (Fin 1) (Fin 1) ℝ)).2.2, hα]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [coi_u] at h00

/-- Hansen, proof of Theorem 16.17, part 3 (p. 595), the relation between `D(z)` and `Θ(z)`,
corrected: with `[β, β⊥]` orthonormal and `Θ(z) = β⊥η' + Θ*(z)(1 − z)`,
`diag((1 − z)I_r, I_{m−r}) D(z) = H'Θ(z)H_η` where
`D(z) = [β'Θ*(z); η' + β⊥'Θ*(z)(1 − z)]H_η`. The book prints `D(z) = diag(1 − z, 1)HΘ(z)H_η`
(`coi_part3_Dz_printed_false`); the conclusion drawn (roots of `det D(z)` with `z ≠ 1` are roots
of `det Θ(z)`) holds for the corrected relation. -/
theorem coi_part3_Dz {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ} (hββp : βᵀ * βp = 0)
    (hβpβp : βpᵀ * βp = 1) (z : ℝ) (Θs : Matrix ι ι ℝ) (η : Matrix ι μ ℝ) (ηp : Matrix ι κ ℝ)
    (ηb : Matrix ι μ ℝ) :
    fromBlocks ((1 - z) • (1 : Matrix κ κ ℝ)) 0 0 1 *
        (fromRows (βᵀ * Θs) (ηᵀ + (1 - z) • (βpᵀ * Θs)) * fromCols ηp ηb) =
      fromRows βᵀ βpᵀ * (βp * ηᵀ + (1 - z) • Θs) * fromCols ηp ηb := by
  have hL : fromBlocks ((1 - z) • (1 : Matrix κ κ ℝ)) 0 0 1 *
      fromRows (βᵀ * Θs) (ηᵀ + (1 - z) • (βpᵀ * Θs)) =
        fromRows ((1 - z) • (βᵀ * Θs)) (ηᵀ + (1 - z) • (βpᵀ * Θs)) := by
    rw [fromBlocks_mul_fromRows]; simp
  have hR : fromRows βᵀ βpᵀ * (βp * ηᵀ + (1 - z) • Θs) =
      fromRows ((1 - z) • (βᵀ * Θs)) (ηᵀ + (1 - z) • (βpᵀ * Θs)) := by
    rw [fromRows_mul]
    congr 1
    · simp [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hββp]
    · simp [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hβpβp]
  rw [← Matrix.mul_assoc, hL, hR]

/-- Hansen, p. 595, the printed relation `D(z) = diag(1 − z, 1)H'Θ(z)H_η` is false: in the
instance `β = η⊥ = (1, 0)'`, `β⊥ = η = η̄ = (0, 1)'`, `Θ*(z) = I₂` at `z = 1/2` the `(1, 1)`
entries are `1` and `1/4`. -/
theorem coi_part3_Dz_printed_false :
    fromRows (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (coi_vᵀ + (1 - 1 / 2 : ℝ) • (coi_vᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        fromCols coi_u coi_v ≠
      fromBlocks ((1 - 1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 *
        (fromRows coi_uᵀ coi_vᵀ *
          (coi_v * coi_vᵀ + (1 - 1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          fromCols coi_u coi_v) := by
  rw [← coi_part3_Dz coi_uv coi_vv (1 / 2) 1 coi_v coi_u coi_v]
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  norm_num [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Theorem 16.17, part 4: the error-correction form -/

/-- Hansen, **Theorem 16.17**, part 4 (p. 580; proof p. 596), the lag-polynomial identity: if
`A(z) = A(1) + A*(z)(1 − z)` (Beveridge–Nelson) and `A(1) = −αβ'`, then
`A(z) = I_m(1 − z) − αβ'z − (I_m + αβ' − A*(z))(1 − z)`, in any matrix ring over a commutative
ring containing `z` (e.g. polynomials or power series, `z = L`). -/
theorem theorem_16_17_part4 {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι]
    [Fintype κ] (z : R) (Az A1 As : Matrix ι ι R) (α β : Matrix ι κ R)
    (hBN : Az = A1 + (1 - z) • As) (h1 : A1 = -(α * βᵀ)) :
    Az = (1 - z) • (1 : Matrix ι ι R) - z • (α * βᵀ) - (1 - z) • (1 + α * βᵀ - As) := by
  rw [hBN, h1]
  module

/-- Hansen, **Theorem 16.17**, part 4, (16.19) (p. 580), for a finite-order VAR
`Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + a + e_t` with `I − A₁ − ⋯ − A_p = −αβ'`: the error-correction
form `ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` with
`Γ_s = −(A_{s+1} + ⋯ + A_p)` (Hayashi's (10.2.25), `eq_10_2_25`). -/
theorem theorem_16_17_part4_vecm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : ℕ → Matrix ι ι ℝ) {α β : Matrix ι κ ℝ} (h1 : varOne p A = -(α * βᵀ))
    {Y e : ℤ → ι → ℝ} (a : ι → ℝ)
    (hvar : ∀ t, Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + a + e t) (t : ℤ) :
    Y t - Y (t - 1) = α *ᵥ (βᵀ *ᵥ Y (t - 1)) +
      ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + a + e t := by
  have h := eq_10_2_25 p A (ξ := Y) (ε := fun t => a + e t)
    (fun t => by rw [hvar t, add_assoc]) t
  rw [h, h1, neg_mulVec, neg_neg, ← mulVec_mulVec, add_assoc _ a]

/-! ### Theorem 16.18 -/

/-- Hansen, **Theorem 16.18** (Granger representation theorem, part II, p. 582; proof
pp. 596–597), for the finite-order VECM
`ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` (equivalently the levels VAR
with `A = coi_vecmPhi p (αβ') Γ`, `coi_vecm_iff_var`), as a corollary of Hayashi's `granger_var`
with `Φ(1) = −αβ'` (`B = −α`, `A = β`, `B⊥ = α⊥`, `A⊥ = β⊥`, `ζ_s = Γ_s`): if `α`, `β`
(`m × r`) and `α⊥`, `β⊥` have full column rank with `α'α⊥ = 0`, `β'β⊥ = 0`, (a) every root of
`det A(z) = 0` is `z = 1` or has `|z| ≥ 1 + δ`, and (c) `α⊥'(I_m − Γ(1))β⊥` is nonsingular
(`Γ(1) = Γ₁ + ⋯ + Γ_{p−1}`; (b) is automatic), then `ΔY_t = Ψ(L)(a + e_t)` with
`A(L)Ψ(L) = (1 − L)I`, the cointegrating space is the column space of `β`, the cointegration
rank is `r`, and `β` is a matrix of cointegrating vectors in the sense of Definition 16.5
(`coi_IsCoint`) for every intercept `a`. -/
theorem theorem_16_18 {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype μ] [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {p : ℕ} (hp : 1 ≤ p) (Γ : ℕ → Matrix ι ι ℝ)
    {α β : Matrix ι κ ℝ} {αp βp : Matrix ι μ ℝ} (hα : α.rank = Fintype.card κ)
    (hβ : β.rank = Fintype.card κ) (hαp : αp.rank = Fintype.card μ)
    (hβp : βp.rank = Fintype.card μ) (hααp : αᵀ * αp = 0) (hββp : βᵀ * βp = 0)
    (hroots : ∃ δ > 0, ∀ z : ℂ, (1 - ∑ j ∈ Ico 1 (p + 1),
      z ^ j • (coi_vecmPhi p (α * βᵀ) Γ j).map Complex.ofRealHom).det = 0 →
        z = 1 ∨ 1 + δ ≤ ‖z‖)
    (hc : (αpᵀ * (1 - ∑ s ∈ Ico 1 p, Γ s) * βp).det ≠ 0) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      (varLag p (coi_vecmPhi p (α * βᵀ) Γ)).map
          (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      LagGeom Ψ ∧ LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧
      (lagOne Ψ).rank = Fintype.card μ ∧ cointRank (lagOne Ψ) = Fintype.card κ ∧
      (∀ a : ι → ℝ, a ᵥ* lagOne Ψ = 0 ↔ ∃ c, β *ᵥ c = a) ∧
      ∀ a0 : ι → ℝ, coi_IsCoint (lagOne Ψ *ᵥ a0) (lagOne Ψ) β βp := by
  classical
  have hnα : (-α).rank = Fintype.card κ := by
    rw [← rank_transpose_mul_self, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      rank_transpose_mul_self, hα]
  have hBBp : (-α)ᵀ * αp = 0 := by rw [transpose_neg, Matrix.neg_mul, hααp, neg_zero]
  have hred : varOne p (coi_vecmPhi p (α * βᵀ) Γ) = -α * βᵀ := by
    rw [coi_vecmPhi_varOne hp, Matrix.neg_mul]
  have hroots' : ∀ z : ℂ, (1 - ∑ j ∈ Ico 1 (p + 1),
      z ^ j • (coi_vecmPhi p (α * βᵀ) Γ j).map Complex.ofRealHom).det = 0 →
        z = 1 ∨ 1 < ‖z‖ := by
    obtain ⟨δ, hδ, h⟩ := hroots
    intro z hz
    rcases h z hz with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  have hG : (αpᵀ * (1 - ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p (α * βᵀ) Γ) s) * βp).det ≠ 0 := by
    rw [Finset.sum_congr rfl fun s hs => coi_vecmPhi_zeta (α * βᵀ) Γ (Finset.mem_Ico.1 hs).1
      (Finset.mem_Ico.1 hs).2]
    exact hc
  obtain ⟨Ψ, h1, -, h3, h4, h5, h6, h7, h8⟩ := granger_var e p (coi_vecmPhi p (α * βᵀ) Γ)
    (A := β) (B := -α) (Ap := βp) (Bp := αp) hβ hnα hβp hαp hββp hBBp hred hroots' hG
  have hβΨ : βᵀ * lagOne Ψ = 0 := by
    ext k l
    have hk := (h8 (fun i => β i k)).2 ⟨Pi.single k 1, by
      ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩
    have := congrFun hk l
    simpa [vecMul, dotProduct, Matrix.mul_apply] using this
  have hrank : (βpᵀ * lagOne Ψ).rank = Fintype.card μ := by
    have hk := coint_rank_add_leftKer (βpᵀ * lagOne Ψ)
    have hbot : leftKer (βpᵀ * lagOne Ψ) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
      rw [mem_leftKer, ← vecMul_vecMul, vecMul_transpose] at ha
      obtain ⟨c, hc'⟩ := (h8 (βp *ᵥ a)).1 ha
      have hc0 : c = 0 := by
        refine eq_zero_of_mulVec_eq_zero (gr_gram_det hβ) ?_
        rw [← mulVec_mulVec, hc', mulVec_mulVec, hββp, zero_mulVec]
      rw [hc0, mulVec_zero] at hc'
      refine eq_zero_of_mulVec_eq_zero (gr_gram_det hβp) ?_
      rw [← mulVec_mulVec, ← hc', mulVec_zero]
    rw [hbot, finrank_bot, add_zero] at hk
    exact hk
  refine ⟨Ψ, h1, h3, h4, h5, h6, h7, h8, fun a0 => ⟨hβΨ, ?_, hrank⟩⟩
  rw [mulVec_mulVec, hβΨ, zero_mulVec]

/-- `A₁ = I + Π` for `p = 1`. -/
theorem coi_vecmPhi_one {ι : Type*} [DecidableEq ι] (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) : coi_vecmPhi 1 Pm Γ 1 = 1 + Pm := by
  simp [coi_vecmPhi, coi_vecmG]

/-- The hypotheses of Theorem 16.18 are jointly satisfiable (Hansen's interest-rate example,
p. 579, `β = (1, −1)'`): `m = 2`, `p = 1`, `α = (−1, 0)'`, `β = (1, −1)'`, `α⊥ = (0, 1)'`,
`β⊥ = (1, 1)'`, so `A₁ = I + αβ' = [[0, 1], [0, 1]]` (Hayashi's Example 10.4 with `γ = 1`),
`det A(z) = 1 − z` and `α⊥'β⊥ = 1`: the system is cointegrated with rank `1` and cointegrating
space spanned by `(1, −1)'`. -/
theorem theorem_16_18_instance :
    ∃ Ψ : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧,
      LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧ cointRank (lagOne Ψ) = 1 ∧
      ∀ a : Fin 2 → ℝ, a ᵥ* lagOne Ψ = 0 ↔
        ∃ c, (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c = a := by
  have hΦ : coi_vecmPhi 1 ((!![-1; 0] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) 0 1 =
      !![0, 1; 0, 1] := by
    rw [coi_vecmPhi_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct]
  obtain ⟨Ψ, -, -, h4, h5, -, h7, h8, -⟩ := theorem_16_18 (finSumFinEquiv (m := 1) (n := 1)).symm
    le_rfl 0 (α := !![-1; 0]) (β := !![1; -1]) (αp := !![0; 1]) (βp := !![1; 1])
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]))
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    ⟨1, one_pos, fun z hz => by
      left
      have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
      rw [hI, Finset.sum_singleton, hΦ, Matrix.det_fin_two] at hz
      have h1 : (1 : ℂ) = z := by simpa [sub_eq_zero] using hz
      exact h1.symm⟩
    (by
      have hI : Ico 1 1 = (∅ : Finset ℕ) := rfl
      rw [hI, Finset.sum_empty, sub_zero, Matrix.mul_one]
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨Ψ, h4, h5, h7, h8⟩

/-! ### §16.18: the role of intercept and trend -/

/-- Hansen, §16.18, Trend Model 2 (p. 582): the restricted intercept
`α(β'Y_{t−1} + µ) = αβ'Y_{t−1} + αµ` is an unrestricted intercept `a = αµ` in the column space
of `α`. -/
theorem coi_trend_model2 {ι κ : Type*} [Fintype ι] [Fintype κ] (α β : Matrix ι κ ℝ)
    (y : ι → ℝ) (mu : κ → ℝ) : α *ᵥ (βᵀ *ᵥ y + mu) = α *ᵥ (βᵀ *ᵥ y) + α *ᵥ mu :=
  mulVec_add _ _ _

/-- Hansen, §16.18, Trend Model 4 (p. 583): the restricted trend
`α(β'Y_{t−1} + µt) = αβ'Y_{t−1} + (αµ)t`. -/
theorem coi_trend_model4 {ι κ : Type*} [Fintype ι] [Fintype κ] (α β : Matrix ι κ ℝ)
    (y : ι → ℝ) (mu : κ → ℝ) (t : ℝ) :
    α *ᵥ (βᵀ *ᵥ y + t • mu) = α *ᵥ (βᵀ *ᵥ y) + t • (α *ᵥ mu) := by
  rw [mulVec_add, mulVec_smul]

/-- Hansen, §16.18, Trend Model 5 (p. 583): an unrestricted trend in the differences induces a
quadratic trend in the levels, `Σ_{s=1}^t (a + bs) = at + b·t(t + 1)/2`. -/
theorem coi_trend_model5 {ι : Type*} (a b : ι → ℝ) (t : ℕ) :
    ∑ s ∈ Icc 1 t, (a + (s : ℝ) • b) = (t : ℝ) • a + ((t : ℝ) * (t + 1) / 2) • b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Johansen's VECM estimator and the likelihood ratio for the cointegration rank

Hansen, *Econometrics* (2022), §16.20, pp. 586–588, and §16.21, pp. 588–589.

Theorem 16.21 is Hansen's Theorem 11.7 (reduced rank regression, `HANMultivariateRegression`)
applied to the VECM (16.23) with `Ỹ = Û₀` (residuals of `ΔY_t`) and `X̃ = Û₁` (residuals of
`Y_{t−1}`) from the regressions on the lagged differences and the intercept (the
Frisch–Waugh–Lovell concentration step is not restated, as in Hansen Ch 11):

* the book's normalisation `β'(Û₁'Û₁/n)β = I_r` corresponds to Ch 11's `G'Û₁'Û₁G = I_r` under
  `β = √n G` (`joh_normalisation`, using the scale invariance `joh_rrS_smul`,
  `joh_rrLogLik_smul`), and the `1/n`-scaled eigenproblem has the same eigenvalues
  (`joh_geneig_scale`);
* the MLE of `β` minimises `det Σ̂(β)` with minimum `det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`
  (`theorem_16_21_min`), attained at `√n` times the first `r` generalised eigenvectors
  (`theorem_16_21_argmin`), and the maximised log likelihood is
  `ℓₙ(r) = −(nm/2)(log(2π) + 1) − (n/2) log det(Û₀'Û₀/n) − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)`
  (`theorem_16_21_loglik`); instance `joh_instance`;
* the printed `ℓₙ(r)` (p. 586) has the constant `(m/2)(n log(2π) − 1)` of Theorem 11.7
  (`theorem_16_21_printed_const_false`) and `det` in place of `log det`
  (`theorem_16_21_printed_det_false`);
* the MLE of `α, Γ₁, …, a` by least squares given `β̂` is not restated (Hansen Ch 11);
* §16.21: `LR(r) = 2(ℓₙ(m) − ℓₙ(r)) = −nΣⱼ₌ᵣ₊₁ᵐ log(1 − λ̂ⱼ)` (`joh_LR`), nonnegative
  (`joh_LR_nonneg`); the approximation `−n log(1 − λ) ≃ nλ` of p. 597,
  `0 ≤ −log(1 − x) − x ≤ x²/(1 − x)` (`joh_log_approx`). Theorem 16.22 (the limit) is not here.
-/

namespace Hansen.NonStationaryTimeSeries

open Matrix Hansen.MultivariateRegression Econometrics.MatrixAlgebra

/-! ### Scale invariance of the concentrated likelihood -/

/-- `nΣ̂(cβ) = nΣ̂(β)` for a scalar `c ≠ 0` (when `β'Û₁'Û₁β` is nonsingular): the reduced-rank
likelihood depends on `β` only through its column space. -/
theorem joh_rrS_smul {n k p : Type*} [Fintype n] [Fintype k] {r : ℕ}
    (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) {c : ℝ} (hc : c ≠ 0)
    (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) : rrS Xt Yt (c • G) = rrS Xt Yt G := by
  have hN : ((c • G)ᵀ * (Xtᵀ * Xt) * (c • G))⁻¹ = (c * c)⁻¹ • (Gᵀ * (Xtᵀ * Xt) * G)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [nonsing_inv_mul _ (Ne.isUnit hG)]
    rw [mul_inv_cancel₀ (mul_ne_zero hc hc), one_smul]
  rw [rrS, rrS, hN]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  convert one_smul ℝ _ using 2
  field_simp

/-- `ℓ̃ₙ(cβ) = ℓ̃ₙ(β)` for a scalar `c ≠ 0`. -/
theorem joh_rrLogLik_smul {n k p : Type*} [Fintype n] [Fintype k] [Fintype p] [DecidableEq p]
    {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) {c : ℝ}
    (hc : c ≠ 0) (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) :
    rrLogLik Xt Yt (c • G) = rrLogLik Xt Yt G := by
  rw [rrLogLik, rrLogLik, joh_rrS_smul Xt Yt G hc hG]

/-- Hansen's normalisation `β'(Û₁'Û₁/n)β = I_r` (Theorem 16.21, p. 586) versus Hansen Ch 11's
`G'Û₁'Û₁G = I_r`: they correspond under `β = √n G`, and any function of `β` invariant under
nonzero scalings (`nΣ̂`, `ℓ̃ₙ`) takes the same set of values over both. -/
theorem joh_normalisation {n k : Type*} [Fintype n] [Nonempty n] [Fintype k] {r : ℕ}
    (Xt : Matrix n k ℝ) (f : Matrix k (Fin r) ℝ → ℝ)
    (hf : ∀ (G : Matrix k (Fin r) ℝ) (c : ℝ), c ≠ 0 → (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0 →
      f (c • G) = f G) :
    {v | ∃ β : Matrix k (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (Xtᵀ * Xt)) * β = 1 ∧ v = f β} =
      {v | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ v = f G} := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set c := Real.sqrt (Fintype.card n)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hcc : c * c = Fintype.card n := Real.mul_self_sqrt hn.le
  ext v
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have hβ' : βᵀ * (Xtᵀ * Xt) * β = (Fintype.card n : ℝ) • 1 := by
      rw [← hβ]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hdet : (βᵀ * (Xtᵀ * Xt) * β).det ≠ 0 := by
      rw [hβ', det_smul, det_one, mul_one]; exact pow_ne_zero _ hn.ne'
    refine ⟨c⁻¹ • β, ?_, ?_⟩
    · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hβ']
      rw [← mul_assoc, ← mul_inv, hcc, inv_mul_cancel₀ hn.ne', one_smul]
    · rw [hf β c⁻¹ (inv_ne_zero hc) hdet]
  · rintro ⟨G, hG, rfl⟩
    refine ⟨c • G, ?_, ?_⟩
    · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG]
      rw [show c * ((Fintype.card n : ℝ)⁻¹ * c) = 1 by
        rw [mul_left_comm, hcc, inv_mul_cancel₀ hn.ne'], one_smul]
    · rw [hf G c hc (by rw [hG, det_one]; exact one_ne_zero)]

/-! ### Theorem 16.21 -/

/-- Hansen, **Theorem 16.21** (p. 586), the MLE of `β`, as a corollary of Hansen's Theorem 11.7
(`theorem_11_7_min`): with `Û₀` (`n × m`) and `Û₁` (`n × m`) the residuals of `ΔY_t` and
`Y_{t−1}` on the lagged differences and the intercept, over `β` (`m × r`) normalised by
`β'(Û₁'Û₁/n)β = I_r` the least value of `det(nΣ̂(β))`,
`nΣ̂(β) = Û₀'Û₀ − Û₀'Û₁β(β'Û₁'Û₁β)⁻¹β'Û₁'Û₀`, is `det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`, with
`λ̂₁ ≥ λ̂₂ ≥ ⋯` the generalised eigenvalues of `Û₁'Û₀(Û₀'Û₀)⁻¹Û₀'Û₁` with respect to `Û₁'Û₁`
(the same as for Hansen's `1/n`-scaled pair, `joh_geneig_scale`). -/
theorem theorem_16_21_min {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι] [DecidableEq ι]
    (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).det ≠ 0) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    IsLeast {q | ∃ β : Matrix ι (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * β = 1 ∧ q = (rrS U1 U0 β).det}
      ((U0ᵀ * U0).det * ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
        (1 - genEig hX (rr_A_isHermitian U1 U0) j)) := by
  classical
  rw [joh_normalisation U1 (fun β => (rrS U1 U0 β).det)
    (fun G c hc hG => by simp only [joh_rrS_smul U1 U0 G hc hG])]
  exact theorem_11_7_min U1 U0 hX hY hr

/-- Hansen, **Theorem 16.21** (p. 586), the maximised log likelihood (corollary of Hansen's
`theorem_11_7_loglik`): if `Û₁'Û₁ > 0`, `Û₀'Û₀ > 0` and `Û₁'M_{Û₀}Û₁ > 0`, the greatest value of the
concentrated Gaussian log likelihood `ℓ̃ₙ(β) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(β)` over
`β'(Û₁'Û₁/n)β = I_r` is
`ℓₙ(r) = −(nm/2)(log(2π) + 1) − (n/2) log det(Û₀'Û₀/n) − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)`.
The book prints the constant `(m/2)(n log(2π) − 1)` (as in Theorem 11.7) and `det` for `log det`
(`theorem_16_21_printed_const_false`, `theorem_16_21_printed_det_false`). -/
theorem theorem_16_21_loglik {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι]
    [DecidableEq ι] (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).PosDef)
    (hBA : (U1ᵀ * U1 - rrA U1 U0).PosDef) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    IsGreatest {v | ∃ β : Matrix ι (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * β = 1 ∧ v = rrLogLik U1 U0 β}
      (-((Fintype.card n : ℝ) * Fintype.card ι / 2) * (Real.log (2 * Real.pi) + 1) -
        (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0)).det) -
        (Fintype.card n : ℝ) / 2 * ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
            Real.log (1 - genEig hX (rr_A_isHermitian U1 U0) j)) := by
  classical
  rw [joh_normalisation U1 (rrLogLik U1 U0) (fun G c hc hG => joh_rrLogLik_smul U1 U0 G hc hG)]
  exact theorem_11_7_loglik U1 U0 hX hY hBA hr

/-- Hansen, **Theorem 16.21** (p. 586), the argmin: `β̂ = √n·Ĝ`, with `Ĝ` the generalised
eigenvectors of the `r` largest `λ̂ⱼ` normalised by `Ĝ'Û₁'Û₁Ĝ = I_r` (Hansen's
`theorem_11_7_argmin`), satisfies the book's normalisation `β̂'(Û₁'Û₁/n)β̂ = I_r` and attains
`det(nΣ̂(β̂)) = det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`. -/
theorem theorem_16_21_argmin {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι]
    [DecidableEq ι] (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).det ≠ 0)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    let βhat := Real.sqrt (Fintype.card n) • (genVecMat hX (rr_A_isHermitian U1 U0)).submatrix id
      (fun j : Fin r => eigenIdx ι (Fin.castLE hr j))
    βhatᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * βhat = 1 ∧
      (rrS U1 U0 βhat).det = (U0ᵀ * U0).det * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
          (1 - genEig hX (rr_A_isHermitian U1 U0) j) := by
  classical
  intro βhat
  obtain ⟨hG, hdet⟩ := theorem_11_7_argmin U1 U0 hX hY hr
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : Real.sqrt (Fintype.card n) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hcc : Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n) = Fintype.card n :=
    Real.mul_self_sqrt hn.le
  refine ⟨?_, ?_⟩
  · simp only [βhat, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG]
    rw [show Real.sqrt (Fintype.card n) * ((Fintype.card n : ℝ)⁻¹ *
        Real.sqrt (Fintype.card n)) = 1 by
      rw [mul_left_comm, hcc, inv_mul_cancel₀ hn.ne'], one_smul]
  · simp only [βhat]
    rw [joh_rrS_smul U1 U0 _ hc (by rw [hG, det_one]; exact one_ne_zero)]
    exact hdet

/-- Hansen, Theorem 16.21 (p. 586): the book's `1/n`-scaled matrices
`(Û₁'Û₀/n)(Û₀'Û₀/n)⁻¹(Û₀'Û₁/n) = (1/n)Û₁'Û₀(Û₀'Û₀)⁻¹Û₀'Û₁` and `Û₁'Û₁/n` have the same generalised
eigenvalues and eigenvectors as the unscaled pair of Theorem 11.7. -/
theorem joh_geneig_scale {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι] [DecidableEq ι]
    (U0 U1 : Matrix n ι ℝ) (hY : (U0ᵀ * U0).det ≠ 0) (v : ι → ℝ) (lam : ℝ) :
    ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U0)) * ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0))⁻¹ *
        ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U1)) = (Fintype.card n : ℝ)⁻¹ • rrA U1 U0 ∧
      ((((Fintype.card n : ℝ)⁻¹ • rrA U1 U0) *ᵥ v =
          lam • (((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) *ᵥ v)) ↔
        rrA U1 U0 *ᵥ v = lam • ((U1ᵀ * U1) *ᵥ v)) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hinv : ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0))⁻¹ = (Fintype.card n : ℝ) • (U0ᵀ * U0)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul,
      nonsing_inv_mul _ (Ne.isUnit hY)]
  refine ⟨?_, ?_⟩
  · rw [hinv, rrA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  · rw [smul_mulVec, smul_mulVec, smul_comm lam]
    constructor
    · intro h
      have h2 := congrArg (fun w => (Fintype.card n : ℝ) • w) h
      simpa only [smul_smul, mul_inv_cancel₀ hn.ne', mul_inv_cancel_left₀ hn.ne', one_smul]
        using h2
    · intro h; rw [h]

/-- `Û₀ = (1, 0)'` (`n = 2`, `m = 1`). -/
def joh_U0 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `Û₁ = (0, 1)'`. -/
def joh_U1 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The hypotheses of Theorem 16.21 are jointly satisfiable: `n = 2`, `m = 1`, `Û₀ = (1, 0)'`,
`Û₁ = (0, 1)'` give `Û₁'Û₁ = Û₀'Û₀ = 1 > 0` and `Û₁'Û₀ = 0`, so `Û₁'M_{Û₀}Û₁ = 1 > 0`. -/
theorem joh_instance :
    (joh_U1ᵀ * joh_U1).PosDef ∧ (joh_U0ᵀ * joh_U0).PosDef ∧
      (joh_U1ᵀ * joh_U1 - rrA joh_U1 joh_U0).PosDef := by
  have h1 : joh_U1ᵀ * joh_U1 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U1, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : joh_U0ᵀ * joh_U0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U0, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : joh_U1ᵀ * joh_U0 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U0, joh_U1, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : rrA joh_U1 joh_U0 = 0 := by
    rw [rrA, h3, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, hA, sub_zero]
  exact ⟨PosDef.one, PosDef.one, PosDef.one⟩

/-- Hansen, Theorem 16.21 (p. 586), **printed constant refuted**: the book's constant
`(m/2)(n log(2π) − 1)` repeats the misprint of Theorem 11.7; the correct constant is
`−(nm/2)(log(2π) + 1)` (Hansen's `theorem_11_7_printed_const_false`). -/
theorem theorem_16_21_printed_const_false :
    ¬ ∀ nn mm : ℝ, mm / 2 * (nn * Real.log (2 * Real.pi) - 1) =
      -(nn * mm / 2) * (Real.log (2 * Real.pi) + 1) :=
  theorem_11_7_printed_const_false

/-- Hansen, Theorem 16.21 (p. 586), **printed `det` refuted**: the book writes
`−(n/2) det(Û₀'Û₀/n)` for `−(n/2) log det(Û₀'Û₀/n)`; the two differ by more than a constant
(at `n = 2`: no `c` has `−d = c − log d` for all `d > 0`). -/
theorem theorem_16_21_printed_det_false :
    ¬ ∃ c : ℝ, ∀ d : ℝ, 0 < d → -(2 / 2 * d) = c - 2 / 2 * Real.log d := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_pos
  have he := hc (Real.exp 1) (Real.exp_pos 1)
  rw [Real.log_one] at h1
  rw [Real.log_exp] at he
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-! ### §16.21: the likelihood ratio for the cointegration rank -/

/-- Hansen, §16.21 (p. 588), the likelihood ratio for `H(r)` against `H(m)`: with
`ℓₙ(r) = C − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)` (`theorem_16_21_loglik`),
`LR(r) = 2(ℓₙ(m) − ℓₙ(r)) = −nΣⱼ₌ᵣ₊₁ᵐ log(1 − λ̂ⱼ)`. -/
theorem joh_LR {m : ℕ} (C nn : ℝ) (lam : Fin m → ℝ) (r : ℕ) :
    2 * ((C - nn / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < m),
        Real.log (1 - lam j)) -
      (C - nn / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r),
        Real.log (1 - lam j))) =
      -nn * ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) := by
  have hall : Finset.univ.filter (fun j : Fin m => (j : ℕ) < m) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < r)]
  ring

/-- Hansen, §16.21 (p. 588): `LR(r) ≥ 0` when every `λ̂ⱼ ∈ [0, 1)`, so the test rejects `H(r)` for
large values. -/
theorem joh_LR_nonneg {m : ℕ} {nn : ℝ} (hn : 0 ≤ nn) (lam : Fin m → ℝ)
    (hlam : ∀ j, 0 ≤ lam j ∧ lam j < 1) (r : ℕ) :
    0 ≤ -nn * ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) := by
  have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) ≤ 0 :=
    Finset.sum_nonpos fun j _ =>
      Real.log_nonpos (by linarith [(hlam j).2]) (by linarith [(hlam j).1])
  nlinarith

/-- Hansen, p. 597 (proof of Theorem 16.22), the approximation `−n log(1 − λ) ≃ nλ`: for
`0 ≤ x < 1` (indeed for every `x < 1`), `0 ≤ −log(1 − x) − x ≤ x²/(1 − x)`. -/
theorem joh_log_approx {x : ℝ} (h1 : x < 1) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at h
    have e : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
      field_simp
      ring
    linarith

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Dickey–Fuller distributions

Hansen, *Econometrics*, §§16.9–16.10, pp. 560–564: the least squares estimator of an AR(1) with
a unit root and its t-ratio (Theorems 16.9 and 16.10, proof p. 593), and the same statistics
with a fitted intercept or intercept and trend (Theorem 16.11).

Setting. `Y_k = Y_0 + e_0 + ⋯ + e_{k−1}` with `(e_t, ℱ_t)` a strictly stationary and ergodic
martingale difference sequence, `σ² = E e_t² ∈ (0, ∞)`, and any measurable initial value. The
statistics are Hayashi's (`HAYUnitRoots`): `dfRho T y` is the OLS coefficient of `y_{k+1}` on
`y_k` from the sample `y_0, …, y_T`, and `dfRhoMu`, `dfRhoTau` add an intercept, or an intercept
and a trend. The limits are proved by Hayashi's generic results `df_rho_of_fclt`, …,
`df_tTau_of_fclt` with the FCLT of Theorem 16.1 (`psp_initial`) and the ergodic theorem for
`e_t²` (`sti_incrSq`), and stated with Hansen's stochastic integrals through the Itô
identification of `StochasticIntegral.lean` (`sti_ito`, `sti_demean_eq`, `sti_detrend_eq`).

* Theorem 16.9: `theorem_16_9` (`n(α̂ − 1) →d ∫W dW / ∫W²`), `dfh_rhoLimit_eq`.
* Theorem 16.10: `theorem_16_10` with Hansen's variance estimator `σ̂² = n⁻¹ Σ ê²`, and
  `theorem_16_10_dof` with Hayashi's `s² = (n − 1)⁻¹ Σ ê²`.
* Theorem 16.11: `theorem_16_11_rho_mu`, `theorem_16_11_t_mu`, `theorem_16_11_rho_tau`,
  `theorem_16_11_t_tau` (Hansen's `σ̂²`), and the degrees-of-freedom versions `…_dof`.
* §16.12: (16.6)–(16.7) for any order (`eq_16_7`, Hayashi's (9.4.5)); the matrices `B` and `G`
  for `p = 3` (`dfh_B3_mulVec`, `dfh_B3_inv`, `eq_16_7_B3`, `dfh_B3_transpose_recover`,
  `eq_16_9_G`).
* Theorem 16.13: `theorem_16_13_rho` (`n(ρ̂ − 1) →d a(1) ∫W dW/∫W²`, from Hayashi's
  Proposition 9.6 and Slutsky). `√n(β̂ − β) →d N(0, V)` and (16.9) are not formalised.
* Theorem 16.14: Case 1 `theorem_16_14_case1` (Hayashi's Proposition 9.6), Case 2
  `theorem_16_14_case2` (Proposition 9.7) with the demeaned `U = W − ∫W`; the printed
  `U(r) = W(r) − r∫W` is refuted by `theorem_16_14_case2_printed_false`. Case 3 (trend) and the
  asymptotic size of the test are not formalised.
* p. 568 and p. 571 interpolated p-values: `dfh_pvalue_adf`, `dfh_pvalue_adf_intercept`,
  `dfh_pvalue_kpss`.
* Theorem 16.22, scalar (`m = 1`, `r = 0`, Trend Model 1): `theorem_16_22_scalar`, via
  `dfh_nlam` and `joh_log_approx`.

Departures: the error process is a martingale difference sequence for Theorems 16.9–16.11 and
16.22 (as in Hansen), but i.i.d. innovations for Theorems 16.13–16.14 (Hayashi's Propositions 9.6
and 9.7); the ADF t-ratios use Hayashi's `s² = e'e/(T − K)`; Hansen's `a(z)` of order `p − 1`
is Hayashi's `1 − ζ_1z − ⋯ − ζ_pz^p` with `p` lagged differences.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open Hayashi.FiniteSampleOLS
open scoped NNReal ENNReal Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The hypotheses of the generic Dickey–Fuller theorems -/

/-- For the random walk `Y_k = Y_0 + e_0 + ⋯ + e_{k−1}` of a strictly stationary and ergodic
martingale difference sequence: `Y` is measurable, `polygonal n (Y/√n) ⇒ σW` (Theorem 16.1 with
the initial condition, `psp_initial`), and `n⁻¹ Σ (ΔY_k)² →p σ²` (`sti_incrSq`). -/
theorem dfh_hyps [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    (∀ k, Measurable (Y k)) ∧
    (haveI := isProbabilityMeasure_wienerMeasure;
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => incrSq n (fun k => Y k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  refine ⟨fun k => ?_, psp_initial hmds hst herg hL hσ hY0 hY, sti_incrSq hgm hst herg hL hY⟩
  have e1 : Y k = fun ω => Y 0 ω + ∑ i ∈ range k, e i ω := funext (hY k)
  rw [e1]
  exact hY0.add (Finset.measurable_sum _ fun i _ => hgm i)

/-! ### Theorem 16.9 -/

/-- Hansen, **Theorem 16.9** (Dickey–Fuller coefficient distribution, p. 561): if
`Y_t = αY_{t−1} + e_t` with `α = 1`, `(e_t, ℱ_t)` a strictly stationary and ergodic martingale
difference sequence with finite variance `σ² > 0`, then
`n(α̂ − 1) →d ∫₀¹ W dW / ∫₀¹ W²` (with `∫₀¹ W dW = ½(W(1)² − 1)`, Theorem 16.8). -/
theorem theorem_16_9 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * (dfRho n (fun k => Y k ω) - 1)) atTop
      (fun f => sti_ito f / wSqInt f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_rho_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' _ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [sti_ito, Real.sq_sqrt hσ.le, div_self hσ.ne']
  ring

/-- The Dickey–Fuller coefficient distribution of Theorem 16.9 is Hayashi's `DF_ρ` of (9.3.6). -/
theorem dfh_rhoLimit_eq : (fun f => sti_ito f / wSqInt f) = dfRhoLimit := by
  funext f
  simp only [sti_ito, dfRhoLimit]
  ring

/-! ### Algebra of the limits -/

/-- `(s/2·A − s/2)/(s w) = ½(A − 1)/w` for `s ≠ 0`. -/
theorem dfh_alg_rho {s : ℝ} (hs : s ≠ 0) (A w : ℝ) :
    (s / 2 * A - s / 2) / (s * w) = 1 / 2 * (A - 1) / w := by
  rw [show s / 2 * A - s / 2 = s * (1 / 2 * (A - 1)) by ring, mul_div_mul_left _ _ hs]

/-- `(s/2·A − s/2)/(√(s w) √s) = ½(A − 1)/√w` for `s > 0`. -/
theorem dfh_alg_t {s : ℝ} (hs : 0 < s) (A w : ℝ) :
    (s / 2 * A - s / 2) / (√(s * w) * √s) = 1 / 2 * (A - 1) / √w := by
  rw [Real.sqrt_mul hs.le, mul_right_comm, Real.mul_self_sqrt hs.le]
  exact dfh_alg_rho hs.ne' A _

/-! ### Hansen's variance estimator `σ̂² = n⁻¹ Σ ê²` -/

/-- Hansen, p. 562: `σ̂² = n⁻¹ Σ ê_t²` for the AR(1) without intercept. -/
noncomputable def dfh_sig2 (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, (y (k + 1) - dfRho T y * y k) ^ 2

/-- Hansen, p. 562: the t-ratio `T = (α̂ − 1)/s(α̂)`, `s(α̂) = σ̂/√(Σ Y_{t−1}²)`. -/
noncomputable def dfh_t (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRho T y - 1) / (√(dfh_sig2 T y) / √(∑ k ∈ range T, y k ^ 2))

/-- `σ̂² = n⁻¹ Σ ê_t²` for the AR(1) with an intercept. -/
noncomputable def dfh_sig2Mu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, dfResidMu T y k ^ 2

/-- The t-ratio for `α = 1` in the AR(1) with an intercept, with Hansen's `σ̂²`. -/
noncomputable def dfh_tMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoMu T y - 1) / (√(dfh_sig2Mu T y) / √(∑ k ∈ range T, demeanSeq T y k ^ 2))

/-- `σ̂² = n⁻¹ Σ ê_t²` for the AR(1) with an intercept and a linear trend. -/
noncomputable def dfh_sig2Tau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, dfResidTau T y k ^ 2

/-- The t-ratio for `α = 1` in the AR(1) with an intercept and trend, with Hansen's `σ̂²`. -/
noncomputable def dfh_tTau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoTau T y - 1) / (√(dfh_sig2Tau T y) / √(∑ k ∈ range T, detrendSeq T y k ^ 2))

/-- The two variance estimators differ by the factor `(n − k)/n`:
`a/(√(n⁻¹R)/D) = (√((n − k)/n))⁻¹ · a/(√((n − k)⁻¹R)/D)` for `0 ≤ k < n`. -/
theorem dfh_t_rescale {T : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < T) (a R D : ℝ) :
    a / (√((1 / (T : ℝ)) * R) / D) =
      (√(((T : ℝ) - k) / T))⁻¹ * (a / (√((1 / ((T : ℝ) - k)) * R) / D)) := by
  have hT : (0 : ℝ) < T := lt_of_le_of_lt hk0 hk
  have hTk : (0 : ℝ) < T - k := by linarith
  have e : (1 / (T : ℝ)) * R = (((T : ℝ) - k) / T) * ((1 / ((T : ℝ) - k)) * R) := by
    field_simp
  rw [e, Real.sqrt_mul (div_nonneg hTk.le hT.le), mul_div_assoc, div_mul_eq_div_div_swap,
    div_eq_inv_mul]

/-- `(√((n − k)/n))⁻¹ → 1`. -/
theorem dfh_tendsto_factor (k : ℝ) :
    Tendsto (fun n : ℕ => (√(((n : ℝ) - k) / n))⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - k) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat k)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sub_div, div_self hn']
  have h2 := h1.sqrt.inv₀ (by norm_num : √(1 : ℝ) ≠ 0)
  simpa using h2

/-- Rescaling by factors tending to one does not change a limit in distribution (Slutsky). -/
theorem dfh_congr_rescale [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {L : C(unitInterval, ℝ) → ℝ} (k : ℝ)
    (hX : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution X atTop L (fun _ => P) wienerMeasure)
    (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᶠ n in atTop, ∀ ω, Y n ω = (√(((n : ℝ) - k) / n))⁻¹ * X n ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution Y atTop L (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop)
    (modes_tendstoInMeasure_of_tendsto_const (P := P) (dfh_tendsto_factor k))
    (fun _ => aemeasurable_const)
  have h' := h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => one_mul (L f))
  exact p92_congr_eventually h' hY (heq.mono fun n hn => funext fun ω => (hn ω).symm)

/-- Hansen's t-ratio is a measurable function of the sample. -/
theorem dfh_measurable_t (T : ℕ) : Measurable fun y : ℕ → ℝ => dfh_t T y := by
  unfold dfh_t dfh_sig2 dfRho
  fun_prop

/-- Hansen's t-ratio with an intercept is a measurable function of the sample. -/
theorem dfh_measurable_tMu (T : ℕ) : Measurable fun y : ℕ → ℝ => dfh_tMu T y := by
  unfold dfh_tMu dfh_sig2Mu dfResidMu dfAlphaMu dfRhoMu demeanSeq lagMean
  fun_prop

/-- Hansen's t-ratio with an intercept and trend is a measurable function of the sample. -/
theorem dfh_measurable_tTau (T : ℕ) : Measurable fun y : ℕ → ℝ => dfh_tTau T y := by
  unfold dfh_tTau dfh_sig2Tau dfResidTau dfRhoTau detrendSeq trendIntercept trendSlope lagMean
  fun_prop

/-! ### Theorem 16.10 -/

/-- Hansen, **Theorem 16.10** with Hayashi's variance estimator `s² = (n − 1)⁻¹ Σ ê²`
(`dfT`, (9.3.7)): under the assumptions of Theorem 16.9, `t →d ∫₀¹ W dW / (∫₀¹ W²)^{1/2}`. -/
theorem theorem_16_10_dof [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfT n (fun k => Y k ω)) atTop
      (fun f => sti_ito f / √(wSqInt f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_t_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [Real.sq_sqrt hσ.le]
  rw [dfh_alg_t hσ, sti_ito]
  ring

/-- Hansen, **Theorem 16.10** (Dickey–Fuller T distribution, p. 562; proof p. 593): under the
assumptions of Theorem 16.9, with Hansen's `σ̂² = n⁻¹ Σ ê_t²`,
`T = (α̂ − 1)/s(α̂) →d ∫₀¹ W dW / (∫₀¹ W²)^{1/2}`. -/
theorem theorem_16_10 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfh_t n (fun k => Y k ω)) atTop
      (fun f => sti_ito f / √(wSqInt f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  refine dfh_congr_rescale 1 (theorem_16_10_dof hmds hst herg hL hσ hY0 hY)
    (fun n => ((dfh_measurable_t n).comp (measurable_pi_iff.2 hYm)).aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn ω
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  exact dfh_t_rescale zero_le_one hn' _ _ _

/-! ### Theorem 16.11 -/

/-- Hansen, **Theorem 16.11**, intercept, coefficient (p. 564): under the assumptions of
Theorem 16.9, for the AR(1) with a fitted intercept,
`n(α̂ − 1) →d ∫₀¹ W* dW / ∫₀¹ W*²`, `W* = W − ∫₀¹ W` the demeaned Brownian motion. -/
theorem theorem_16_11_rho_mu [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * (dfRhoMu n (fun k => Y k ω) - 1)) atTop
      (fun f => sti_itoLin (wInt f) 0 f / wSqInt (demeanPath f)) (fun _ => P)
      wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_rhoMu_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' _ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [sti_demean_eq] with f hf
  simp only [Real.sq_sqrt hσ.le]
  rw [dfh_alg_rho hσ.ne', hf]

/-- Hansen, **Theorem 16.11**, intercept, t-ratio with Hayashi's `s² = (n − 2)⁻¹ Σ ê²`
(`dfTMu`): `t →d ∫₀¹ W* dW / (∫₀¹ W*²)^{1/2}`. -/
theorem theorem_16_11_t_mu_dof [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfTMu n (fun k => Y k ω)) atTop
      (fun f => sti_itoLin (wInt f) 0 f / √(wSqInt (demeanPath f))) (fun _ => P)
      wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_tMu_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [sti_demean_eq] with f hf
  simp only [Real.sq_sqrt hσ.le]
  rw [dfh_alg_t hσ, hf]

/-- Hansen, **Theorem 16.11**, intercept, t-ratio (p. 564), with Hansen's `σ̂² = n⁻¹ Σ ê²`:
`T →d ∫₀¹ W* dW / (∫₀¹ W*²)^{1/2}`. -/
theorem theorem_16_11_t_mu [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfh_tMu n (fun k => Y k ω)) atTop
      (fun f => sti_itoLin (wInt f) 0 f / √(wSqInt (demeanPath f))) (fun _ => P)
      wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  refine dfh_congr_rescale 2 (theorem_16_11_t_mu_dof hmds hst herg hL hσ hY0 hY)
    (fun n => ((dfh_measurable_tMu n).comp (measurable_pi_iff.2 hYm)).aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn ω
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  exact dfh_t_rescale zero_le_two hn' _ _ _

/-- Hansen, **Theorem 16.11**, intercept and trend, coefficient (p. 564): for the AR(1) with a
fitted intercept and linear trend, `n(α̂ − 1) →d ∫₀¹ W** dW / ∫₀¹ W**²`, `W**` the detrended
Brownian motion. -/
theorem theorem_16_11_rho_tau [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * (dfRhoTau n (fun k => Y k ω) - 1)) atTop
      (fun f => sti_itoLin (detrendA f) (detrendD f) f / wSqInt (detrendPath f)) (fun _ => P)
      wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_rhoTau_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' _ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [sti_detrend_eq] with f hf
  simp only [Real.sq_sqrt hσ.le]
  rw [dfh_alg_rho hσ.ne', hf]

/-- Hansen, **Theorem 16.11**, intercept and trend, t-ratio with Hayashi's
`s² = (n − 3)⁻¹ Σ ê²` (`dfTTau`): `t →d ∫₀¹ W** dW / (∫₀¹ W**²)^{1/2}`. -/
theorem theorem_16_11_t_tau_dof [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfTTau n (fun k => Y k ω)) atTop
      (fun f => sti_itoLin (detrendA f) (detrendD f) f / √(wSqInt (detrendPath f)))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  have h := df_tTau_of_fclt hYm (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [sti_detrend_eq] with f hf
  simp only [Real.sq_sqrt hσ.le]
  rw [dfh_alg_t hσ, hf]

/-- Hansen, **Theorem 16.11**, intercept and trend, t-ratio (p. 564), with Hansen's
`σ̂² = n⁻¹ Σ ê²`: `T →d ∫₀¹ W** dW / (∫₀¹ W**²)^{1/2}`. -/
theorem theorem_16_11_t_tau [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfh_tTau n (fun k => Y k ω)) atTop
      (fun f => sti_itoLin (detrendA f) (detrendD f) f / √(wSqInt (detrendPath f)))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  refine dfh_congr_rescale 3 (theorem_16_11_t_tau_dof hmds hst herg hL hσ hY0 hY)
    (fun n => ((dfh_measurable_tTau n).comp (measurable_pi_iff.2 hYm)).aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn ω
  have hn' : (3 : ℝ) < n := by exact_mod_cast hn
  exact dfh_t_rescale (by norm_num) hn' _ _ _

/-! ### §16.12: AR(p) models with a unit root -/

/-- Hansen, (16.6)–(16.7), p. 565 (any order): the AR(p) regression
`a_1 Y_{t−1} + ⋯ + a_p Y_{t−p}` equals `ρ Y_{t−1} + β' X_{t−1}` with `ρ = a_1 + ⋯ + a_p`,
`X_{t−1} = (ΔY_{t−1}, …, ΔY_{t−p+1})` and `β_j = −(a_{j+1} + ⋯ + a_p)` (Hayashi's (9.4.5),
`eq_9_4_5`; here `a k` is the coefficient of `Y_{t−1−k}` and `x k = Y_{t−1−k}`). -/
theorem eq_16_7 (a : ℕ → ℝ) (p : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ range (p + 1), a k) * x 0 + ∑ j ∈ range p, adfZeta a p j * (x j - x (j + 1)) =
      ∑ k ∈ range (p + 1), a k * x k :=
  eq_9_4_5 a p x

/-- Hansen, p. 565: the matrix `B` for `p = 3`, mapping `(Y_{t−1}, Y_{t−2}, Y_{t−3})` to
`(Y_{t−1}, ΔY_{t−1}, ΔY_{t−2})`. -/
def dfh_B3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, -1, 0; 0, 1, -1]

/-- The inverse of `dfh_B3`. -/
def dfh_B3inv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, -1, 0; 1, -1, -1]

/-- Hansen, (16.9), p. 566: the matrix `G` for `p = 3`. -/
def dfh_G3 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; -1, 1; 0, -1]

/-- Hansen, p. 565: `B` transforms the lagged levels into the lagged level and the lagged
differences. -/
theorem dfh_B3_mulVec (y1 y2 y3 : ℝ) : dfh_B3 *ᵥ ![y1, y2, y3] = ![y1, y1 - y2, y2 - y3] := by
  ext i
  fin_cases i <;> simp [dfh_B3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `dfh_B3inv` is the inverse of `B`. -/
theorem dfh_B3_inv : dfh_B3⁻¹ = dfh_B3inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dfh_B3, dfh_B3inv, Matrix.mul_apply, Fin.sum_univ_three]

/-- Hansen, p. 565, `p = 3`: the partition `B⁻¹'a = (ρ, β)` gives `ρ = a_1 + a_2 + a_3` and
`β = (−(a_2 + a_3), −a_3)`, Hayashi's `ζ_j = −(a_{j+1} + ⋯ + a_p)` (`adfZeta`). -/
theorem eq_16_7_B3 (a : Fin 3 → ℝ) :
    (dfh_B3⁻¹)ᵀ *ᵥ a = ![a 0 + a 1 + a 2, -(a 1 + a 2), -a 2] := by
  rw [dfh_B3_inv]
  ext i
  fin_cases i <;> simp [dfh_B3inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Hansen, p. 566: the estimator of the representation (16.6) is `B'(ρ̂, β̂')'`; `B'` recovers
`a` from `(ρ, β)`. -/
theorem dfh_B3_transpose_recover (a : Fin 3 → ℝ) : dfh_B3ᵀ *ᵥ ((dfh_B3⁻¹)ᵀ *ᵥ a) = a := by
  rw [eq_16_7_B3]
  ext i
  fin_cases i <;> simp [dfh_B3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Hansen, (16.9), p. 566, `p = 3`: `B'(r, b) = r B'e_1 + G b`, so that the unit-root component
`r = √n(ρ̂ − 1) = O_p(n^{−1/2})` drops out and `√n(â − a) = G √n(β̂ − β) + o_p(1)`; the printed
`G` is the last two columns of `B'`. -/
theorem eq_16_9_G (r b0 b1 : ℝ) :
    dfh_B3ᵀ *ᵥ ![r, b0, b1] = r • ![1, 0, 0] + dfh_G3 *ᵥ ![b0, b1] := by
  ext i
  fin_cases i <;> simp [dfh_B3, dfh_G3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Theorem 16.13 -/

/-- Finite sums of sequences converging in probability converge in probability. -/
theorem dfh_plim_sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ} {c : ι → ℝ}
    (h : ∀ j ∈ s, TendstoInMeasure P (X j) atTop (fun _ => c j)) :
    TendstoInMeasure P (fun T ω => ∑ j ∈ s, X j T ω) atTop (fun _ => ∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cmt_plim_add (h a (mem_insert_self a s)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The OLS coefficients of the augmented autoregression are measurable functions of the data. -/
theorem dfh_measurable_olsCoef {p : ℕ} {y : ℕ → Ω → ℝ} (hym : ∀ k, Measurable (y k)) (T : ℕ) :
    Measurable fun ω => olsCoef (adfDesign (adfLags p T (fun k => y k ω))
      (adfLevel p T (fun k => y k ω))) (adfDep p T (fun k => y k ω)) := by
  have hZm : Measurable fun ω => adfLags p T (fun k => y k ω) :=
    Measurable.of_eval_matrix _ fun t j => (hym _).sub (hym _)
  have hLm : Measurable fun ω => adfLevel p T (fun k => y k ω) :=
    measurable_pi_iff.2 fun t => hym _
  have hDm : Measurable fun ω => adfDep p T (fun k => y k ω) :=
    measurable_pi_iff.2 fun t => hym _
  have hdes : Continuous fun q : Matrix (Fin T) (Fin p) ℝ × (Fin T → ℝ) × (Fin T → ℝ) =>
      adfDesign q.1 q.2.1 :=
    adfl_continuous_design.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hF : Continuous fun pq : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℝ ×
      (Matrix (Fin T) (Fin p) ℝ × (Fin T → ℝ) × (Fin T → ℝ)) =>
      pq.1 *ᵥ ((adfDesign pq.2.1 pq.2.2.1)ᵀ *ᵥ pq.2.2.2) :=
    continuous_fst.matrix_mulVec ((hdes.comp continuous_snd).matrix_transpose.matrix_mulVec
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  exact adfl_measurable_stat (hdes.matrix_transpose.matrix_mul hdes)
    (F := fun M q => M *ᵥ ((adfDesign q.1 q.2.1)ᵀ *ᵥ q.2.2)) hF hZm hLm hDm

/-- Hansen, **Theorem 16.13** (p. 566), the unit-root coefficient: if `a(L)ΔY_t = e_t` with
`a(z) = 1 − ζ_1 z − ⋯ − ζ_p z^p` invertible (Hayashi's ARIMA(p, 1, 0) setting: `ΔY = ψ(L)ε`,
`ψ = a(L)⁻¹` one-summable, given by its recursion) and i.i.d. innovations `ε` with `σ² > 0`,
then in the augmented autoregression `n(ρ̂ − 1) →d a(1) ∫₀¹ W dW / ∫₀¹ W²`,
`a(1) = 1 − Σ_j ζ_j`. From Hayashi's (9.4.25), `n(ρ̂ − 1)/(1 − Σ ζ̂_j) ⇒ DF_ρ` and `ζ̂ →p ζ`
(`prop_9_6`), by Slutsky. -/
theorem theorem_16_13_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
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
          (adfDep p T (fun k => y k ω)) - 1)) atTop
      (fun f => (1 - ∑ j, ζ j) * (sti_ito f / wSqInt f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hX, -, hζp, -⟩ := prop_9_6 hε hind hid hwn hσ ζ hζ hψ h0 hrec hΓ hy0 hy
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => hum _)
  have hvm := dfh_measurable_olsCoef (p := p) hym
  set c := ∑ j, ζ j with hc
  have ha1 : 0 < 1 - c := by linarith
  set D : ℕ → Ω → ℝ := fun T ω => 1 - ∑ j, adfZetaHat (adfLags p T (fun k => y k ω))
    (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) j with hD
  set R : ℕ → Ω → ℝ := fun T ω => (T : ℝ) * (adfRhoHat (adfLags p T (fun k => y k ω))
    (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω)) - 1) with hR
  have hDm : ∀ T, Measurable (D T) := fun T =>
    measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply (Sum.inl j)).comp (hvm T))
  have hRm : ∀ T, Measurable (R T) := fun T =>
    measurable_const.mul (((measurable_pi_apply (Sum.inr 0)).comp (hvm T)).sub measurable_const)
  have hDp : TendstoInMeasure P D atTop (fun _ => 1 - c) := by
    have hs := dfh_plim_sum (P := P) Finset.univ (fun j _ => hζp j)
    exact theorem_6_6_pair (X := fun (_ : ℕ) (_ : Ω) => (1 : ℝ))
      (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds) hs
      (g := fun q : ℝ × ℝ => q.1 - q.2) (continuous_fst.sub continuous_snd).continuousAt
  have hprod := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : ℝ × ℝ => q.1 * q.2) (by fun_prop) hDp (fun T => (hDm T).aemeasurable)
  have hdiff : TendstoInMeasure P (R - fun T ω => R T ω / D T ω * D T ω) atTop 0 := by
    have hDn := (tendstoInMeasure_iff_norm.1 hDp) (1 - c) ha1
    rw [tendstoInMeasure_iff_norm]
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDn
      (fun _ => zero_le) fun T => measure_mono fun ω hω => ?_
    have hω' : δ ≤ ‖R T ω - R T ω / D T ω * D T ω - 0‖ := hω
    change 1 - c ≤ ‖D T ω - (1 - c)‖
    by_cases hd0 : D T ω = 0
    · rw [hd0, zero_sub, norm_neg, Real.norm_of_nonneg ha1.le]
    · rw [div_mul_cancel₀ _ hd0, sub_self, sub_zero, norm_zero] at hω'
      exact absurd hω' (not_le.2 hδ)
  have h := tendstoInDistribution_of_tendstoInMeasure_sub R _ hprod hdiff
    (fun T => (hRm T).aemeasurable)
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [dfRhoLimit, sti_ito]
  ring

/-! ### Theorem 16.14 -/

/-- Hansen, **Theorem 16.14**, Case 1 (no intercept or trend, p. 567): under the assumptions of
`theorem_16_13_rho`, `ADF →d ∫₀¹ U dW / (∫₀¹ U²)^{1/2}` with `U = W` (Hayashi's (9.4.26),
`prop_9_6`). -/
theorem theorem_16_14_case1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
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
    TendstoInDistribution (fun (T : ℕ) ω => adfTStat (adfLags p T (fun k => y k ω))
        (adfLevel p T (fun k => y k ω)) (adfDep p T (fun k => y k ω))) atTop
      (fun f => sti_ito f / √(wSqInt f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := (prop_9_6 hε hind hid hwn hσ ζ hζ hψ h0 hrec hΓ hy0 hy).2.1
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [dfTLimit, sti_ito]
  ring

/-- Hansen, **Theorem 16.14**, Case 2 (fitted intercept, p. 567), corrected: under the
assumptions of `theorem_16_13_rho`, the ADF t-ratio with a fitted intercept satisfies
`ADF →d ∫₀¹ U dW / (∫₀¹ U²)^{1/2}` with the demeaned `U(r) = W(r) − ∫₀¹ W` (Hayashi's (9.4.35),
`prop_9_7`). Hansen prints `U(r) = W(r) − r∫₀¹ W` (`theorem_16_14_case2_printed_false`). -/
theorem theorem_16_14_case2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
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
    TendstoInDistribution (fun (T : ℕ) ω => adfTD (oneCol (Fin T))
        (adfLags p T (fun k => y k ω)) (adfLevel p T (fun k => y k ω))
        (adfDep p T (fun k => y k ω))) atTop
      (fun f => sti_itoLin (wInt f) 0 f / √(wSqInt (demeanPath f))) (fun _ => P)
      wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := (prop_9_7 hε hind hid hwn hσ ζ hζ hψ h0 hrec hΓ hy0 hy).2
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [sti_demean_eq] with f hf
  rw [dfTMuLimit, hf]

/-- Hansen's printed Case 2 process `U(r) = W(r) − r ∫₀¹ W` (p. 567). -/
noncomputable def dfh_printedU (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - wInt f • idPath

/-- `∫₀¹ r dr = 1/2`. -/
theorem dfh_wInt_idPath : wInt idPath = 1 / 2 := by
  unfold wInt
  rw [wiener_integral_congr (h := fun r => r) fun r hr => pathExt_idPath hr, integral_id]
  norm_num

/-- Counterexample to Hansen's **Theorem 16.14**, Case 2, as printed (p. 567): the printed
`U(r) = W(r) − r∫₀¹ W` is not the demeaned process `W(r) − ∫₀¹ W` (Hansen's own `W*`, p. 562,
Theorem 16.11): for the path `W(r) = r`, the printed `U(0) = 0` while the demeaned path is
`−1/2` at `0`; and the stochastic integrals differ, `∫ U dW = −1/4` against `∫ W* dW = −1/2`
(both by `sti_riemann_lin`). -/
theorem theorem_16_14_case2_printed_false :
    dfh_printedU idPath ≠ demeanPath idPath ∧
      sti_itoLin 0 (wInt idPath) idPath ≠ sti_itoLin (wInt idPath) 0 idPath := by
  have h1 : idPath 1 = 1 := rfl
  have h0 : idPath 0 = 0 := rfl
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun g : C(unitInterval, ℝ) => g 0) h
    simp only [dfh_printedU, demeanPath, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, h0, dfh_wInt_idPath, smul_eq_mul] at this
    norm_num at this
  · simp only [sti_itoLin, sti_ito, h1, dfh_wInt_idPath]
    norm_num

/-- The stochastic integral with Hansen's printed integrand `W − r∫₀¹ W` exists (Definition 16.4)
and equals `½(W(1)² − 1) − (∫₀¹ W)(W(1) − ∫₀¹ W)`. -/
theorem dfh_printedU_int [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) dfh_printedU id
      (fun f => sti_itoLin 0 (wInt f) f) :=
  sti_riemann_lin continuous_wInt.measurable fun f r hr => by
    rw [dfh_printedU, pathExt_sub, pathExt_smul, pathExt_idPath hr]
    ring

/-! ### Interpolated p-values (pp. 568, 571) -/

/-- Hansen, p. 568: the interpolated p-value `[0.10(3.0 − 2.94) + 0.15(3.13 − 3.0)]/(3.13 − 2.94)`
lies in `[0.134, 0.135)`, i.e. "≈ 0.13". (The critical values `−3.13` (10%) and `−2.94` (15%)
are those of the Trend column of Table 16.1, not the Intercept column the text names.) -/
theorem dfh_pvalue_adf :
    (0.134 : ℝ) ≤ (0.10 * (3.0 - 2.94) + 0.15 * (3.13 - 3.0)) / (3.13 - 2.94) ∧
      (0.10 * (3.0 - 2.94) + 0.15 * (3.13 - 3.0)) / (3.13 - 2.94) < (0.135 : ℝ) := by
  norm_num

/-- The same interpolation in the Intercept column of Table 16.1 (3%: `−3.06`, 4%: `−2.95`)
gives `≈ 3.5%` for `ADF = −3.0` with a fitted intercept. -/
theorem dfh_pvalue_adf_intercept :
    (0.035 : ℝ) ≤ (0.03 * (3.0 - 2.95) + 0.04 * (3.06 - 3.0)) / (3.06 - 2.95) ∧
      (0.03 * (3.0 - 2.95) + 0.04 * (3.06 - 3.0)) / (3.06 - 2.95) < (0.036 : ℝ) := by
  norm_num

/-- Hansen, p. 571: interpolating `KPSS2 = 0.163` between the 4% (`0.157`) and 3% (`0.169`)
critical values gives the p-value `3.5%`. -/
theorem dfh_pvalue_kpss :
    (0.04 : ℝ) + (0.163 - 0.157) / (0.169 - 0.157) * (0.03 - 0.04) = 0.035 := by
  norm_num

/-! ### Theorem 16.22, scalar case -/

/-- Hansen, §16.21, `m = 1`, `r = 0`, Trend Model 1: the squared sample canonical correlation
`λ̂ = (Σ ΔY_t Y_{t−1})² / (Σ Y_{t−1}² Σ ΔY_t²)` of `ΔY_t` and `Y_{t−1}`. -/
noncomputable def dfh_lam (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, (y (k + 1) - y k) * y k) ^ 2 /
    ((∑ k ∈ range T, y k ^ 2) * ∑ k ∈ range T, (y (k + 1) - y k) ^ 2)

/-- Hansen, (16.21)–(16.22) for `m = 1`, `r = 0`: `LR(0) = −n log(1 − λ̂)` (`joh_LR`). -/
noncomputable def dfh_LR0 (T : ℕ) (y : ℕ → ℝ) : ℝ := -(T : ℝ) * Real.log (1 - dfh_lam T y)

/-- `λ̂ ≥ 0`. -/
theorem dfh_lam_nonneg (T : ℕ) (y : ℕ → ℝ) : 0 ≤ dfh_lam T y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- `n λ̂ →d (∫₀¹ W dW)² / ∫₀¹ W²`: `nλ̂ = [n⁻¹ΣY_{t−1}ΔY_t]² / ([n⁻²ΣY_{t−1}²][n⁻¹ΣΔY_t²])` and
Hayashi's generic ratio limit `df_rho_generic`. -/
theorem dfh_nlam [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * dfh_lam n (fun k => Y k ω)) atTop
      (fun f => sti_ito f ^ 2 / wSqInt f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hYm, hF, hq⟩ := dfh_hyps hmds hst herg hL hσ hY0 hY
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  have ha : Continuous fun v : DFSpace => (prop92Map v).1 * v.2.1 :=
    (continuous_fst.comp continuous_prop92Map).mul (continuous_fst.comp continuous_snd)
  have hb : Continuous fun v : DFSpace => ((prop92Map v).2.1) ^ 2 :=
    (continuous_fst.comp (continuous_snd.comp continuous_prop92Map)).pow 2
  have hRm : ∀ T : ℕ, Measurable fun ω => (T : ℝ) * dfh_lam T (fun k => Y k ω) := fun T => by
    have hm : Measurable fun y : ℕ → ℝ => (T : ℝ) * dfh_lam T y := by
      unfold dfh_lam
      fun_prop
    exact hm.comp (measurable_pi_iff.2 hYm)
  have h := df_rho_generic hYm (lam := √σ2) σ2 hF hq ha hb ?_ hRm ?_
  · refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit]
    simp only [nuisLimit, hf0, Real.sq_sqrt hσ.le]
    rw [show (σ2 / 2 * (f 1 ^ 2 - 0 ^ 2) - σ2 / 2) ^ 2 = σ2 ^ 2 * sti_ito f ^ 2 by
        unfold sti_ito; ring,
      show σ2 * wSqInt f * σ2 = σ2 ^ 2 * wSqInt f by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hσ.ne')]
  · refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    simp only [nuisLimit, Real.sq_sqrt hσ.le] at hf
    change wSqInt f = 0
    rcases mul_eq_zero.1 hf with h | h
    · exact (mul_eq_zero.1 h).resolve_left hσ.ne'
    · exact absurd h hσ.ne'
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    simp only [prop92Stats, nuisStat] at hω ⊢
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    have h1 : ∑ k ∈ range T, Y k ω ^ 2 ≠ 0 := by
      intro h0
      apply hω
      simp only [urSq, h0, mul_zero, zero_mul]
    have h2 : ∑ k ∈ range T, (Y (k + 1) ω - Y k ω) ^ 2 ≠ 0 := by
      intro h0
      apply hω
      simp only [incrSq, h0, mul_zero]
    simp only [dfh_lam, urSq, urCross, incrSq]
    field_simp

/-- Hansen, **Theorem 16.22**, scalar case (p. 589; sketch p. 597): `m = 1`, `r = 0`, Trend
Model 1. For the random walk `Y_k = Y_0 + e_0 + ⋯ + e_{k−1}` with `(e_t, ℱ_t)` a strictly
stationary and ergodic martingale difference sequence, `σ² = E e_t² > 0`, the LR statistic for
cointegrating rank `0`, `LR(0) = −n log(1 − λ̂)`, satisfies
`LR(0) →d (∫₀¹ W dW)² / ∫₀¹ W² = tr[(∫ dW W)(∫ W W)⁻¹(∫ W dW)]`. Proof (p. 597):
`nλ̂ →d (∫W dW)²/∫W²` (`dfh_nlam`) and `0 ≤ −n log(1 − λ̂) − nλ̂ ≤ nλ̂²/(1 − λ̂) →p 0`
(`joh_log_approx`, `nλ̂ = O_p(1)`). -/
theorem theorem_16_22_scalar [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => dfh_LR0 n (fun k => Y k ω)) atTop
      (fun f => sti_ito f ^ 2 / wSqInt f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hYm := (dfh_hyps hmds hst herg hL hσ hY0 hY).1
  have hN := dfh_nlam hmds hst herg hL hσ hY0 hY
  have hOp := stochorder_isOpOne_of_tendstoInDistribution hN
  have hLRm : ∀ T : ℕ, Measurable fun ω => dfh_LR0 T (fun k => Y k ω) := fun T => by
    have hm : Measurable fun y : ℕ → ℝ => dfh_LR0 T y := by
      unfold dfh_LR0 dfh_lam
      fun_prop
    exact hm.comp (measurable_pi_iff.2 hYm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hN ?_ fun T => (hLRm T).aemeasurable
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM⟩ := hOp η hη
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hT := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_gt_atTop
    (2 * M' ^ 2 / δ + 2 * M' + 1)
  filter_upwards [hM, hT] with T hMT hTT
  refine le_trans (measure_mono fun ω hω => ?_) hMT
  have hω' : δ ≤ ‖dfh_LR0 T (fun k => Y k ω) - (T : ℝ) * dfh_lam T (fun k => Y k ω) - 0‖ := hω
  change M < ‖(T : ℝ) * dfh_lam T (fun k => Y k ω)‖
  by_contra hle
  rw [not_lt] at hle
  set x := dfh_lam T (fun k => Y k ω) with hx
  have hx0 : 0 ≤ x := dfh_lam_nonneg _ _
  have hTpos : (0 : ℝ) < T := by
    have : 0 ≤ 2 * M' ^ 2 / δ := by positivity
    linarith
  have hTx : (T : ℝ) * x ≤ M' := by
    rw [Real.norm_of_nonneg (mul_nonneg hTpos.le hx0)] at hle
    exact hle.trans (le_max_left _ _)
  have hx12 : x < 1 / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (T : ℝ) * x * 2 < T := by
      have : 2 * M' < (T : ℝ) := by
        have : 0 ≤ 2 * M' ^ 2 / δ := by positivity
        linarith
      linarith
    nlinarith
  obtain ⟨hl0, hl1⟩ := joh_log_approx (x := x) (by linarith)
  have hdiff : dfh_LR0 T (fun k => Y k ω) - (T : ℝ) * x =
      (T : ℝ) * (-Real.log (1 - x) - x) := by
    simp only [dfh_LR0, ← hx]
    ring
  rw [sub_zero, hdiff, Real.norm_of_nonneg (mul_nonneg hTpos.le hl0)] at hω'
  have hq : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x]
  have hb1 : (T : ℝ) * (-Real.log (1 - x) - x) ≤ 2 * ((T : ℝ) * x) ^ 2 / T := by
    rw [le_div_iff₀ hTpos]
    have := mul_le_mul_of_nonneg_left (hl1.trans hq) hTpos.le
    nlinarith
  have hb2 : 2 * ((T : ℝ) * x) ^ 2 / T ≤ 2 * M' ^ 2 / T := by
    gcongr
  have hb3 : 2 * M' ^ 2 / T < δ := by
    rw [div_lt_iff₀ hTpos]
    have h1 : 2 * M' ^ 2 / δ < T := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  linarith

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A Gaussian instance of the martingale difference hypotheses

Hansen, *Econometrics*, Chapter 16: the limit theorems of the chapter (Theorem 16.1, its
consequences Theorems 16.5–16.11, 16.15, and Theorem 16.3) assume that `(e_t, ℱ_t)` is a strictly
stationary and ergodic martingale difference sequence with `0 < E e_t² < ∞`. This module shows
that these hypotheses are jointly satisfiable: they hold for i.i.d. standard Gaussian
coordinates `e_t(ω) = ω_t` under the product measure `⊗_t N(0,1)` with the natural filtration
(F5's `mds_of_iid`, `erg_randomSample`, `as_iid_int`), and it applies Theorems 16.1, 16.3 and 16.9
to that sequence.

* `ins16_gauss_moments`: `E ω_i = 0`, `E ω_i² = 1`, `ω_i ∈ L²`.
* `ins16_randomSample`, `ins16_gaussian_mds` (ℕ-indexed); `ins16_shift_randomSample`,
  `ins16_gaussian_mds_int` (ℤ-indexed, `e_i = ε_{i+1}`, as in `theorem_16_3`).
* `ins16_theorem_16_1`, `ins16_theorem_16_3`, `ins16_theorem_16_9`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

/-- The product law `⊗_{t ∈ ℕ} N(0,1)` on `ℝ^ℕ`. -/
noncomputable abbrev ins16_P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The product law `⊗_{t ∈ ℤ} N(0,1)` on `ℝ^ℤ`. -/
noncomputable abbrev ins16_Q : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- Under `⊗_{t ∈ ι} N(0,1)` each coordinate `ω_i` is square integrable with `E ω_i = 0` and
`E ω_i² = 1`. -/
theorem ins16_gauss_moments {ι : Type*} (i : ι) :
    MemLp (fun ω : ι → ℝ => ω i) 2 (Measure.infinitePi fun _ : ι => gaussianReal 0 1) ∧
      ∫ ω, ω i ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) = 0 ∧
      ∫ ω, ω i ^ 2 ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : ι => gaussianReal 0 1) i
  refine ⟨(memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving hmp,
    ?_, ?_⟩
  · have e : ∫ ω, ω i ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) =
        ∫ x, x ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)]
    rw [e]
    exact integral_id_gaussianReal
  · have e : ∫ ω, ω i ^ 2 ∂(Measure.infinitePi fun _ : ι => gaussianReal 0 1) =
        ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)]
    rw [e, sti_gauss_sq]
    simp

/-- The coordinates of `⊗_{t ∈ ℕ} N(0,1)` are a random sample (i.i.d.). -/
theorem ins16_randomSample : RandomSample ins16_P (fun (t : ℕ) (ω : ℕ → ℝ) => ω t) := by
  refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- **Non-vacuity of the hypotheses of Theorem 16.1** (Hansen, p. 551): i.i.d. standard Gaussian
`e_t` form a strictly stationary and ergodic martingale difference sequence for their natural
filtration, with `e_0 ∈ L²` and `E e_0² = 1 > 0`. -/
theorem ins16_gaussian_mds :
    IsMDS ins16_P (pastFiltration (fun (t : ℕ) (ω : ℕ → ℝ) => ω t)
        ins16_randomSample.measurable) (fun t ω => ω t) ∧
      IsStrictlyStationary ins16_P (fun (t : ℕ) (ω : ℕ → ℝ) => ω t) ∧
      IsErgodicProc ins16_P (fun (t : ℕ) (ω : ℕ → ℝ) => ω t) ∧
      MemLp (fun ω : ℕ → ℝ => ω 0) 2 ins16_P ∧ ∫ ω, ω 0 ^ 2 ∂ins16_P = 1 := by
  obtain ⟨hL, h0, h2⟩ := ins16_gauss_moments (ι := ℕ) 0
  obtain ⟨hst, herg⟩ := erg_randomSample ins16_randomSample
  exact ⟨mds_of_iid ins16_randomSample (hL.integrable one_le_two) h0, hst, herg, hL, h2⟩

/-- The shifted coordinates `e_i = ε_{i+1}`, `i ∈ ℕ`, of `⊗_{t ∈ ℤ} N(0,1)` are i.i.d. -/
theorem ins16_shift_randomSample :
    RandomSample ins16_Q (fun (i : ℕ) (ω : ℤ → ℝ) => ω ((i : ℤ) + 1)) := by
  obtain ⟨h1, h2, h3⟩ := as_gaussian_iid
  refine ⟨fun i => h1 _, h2.precomp (g := fun i : ℕ => (i : ℤ) + 1) fun a b h => ?_,
    fun i => (h3 _).trans (h3 (((0 : ℕ) : ℤ) + 1)).symm⟩
  simpa using h

/-- **Non-vacuity of the hypotheses of Theorem 16.3** (Hansen, p. 553): `ε_t`, `t ∈ ℤ`, i.i.d.
standard Gaussian is strictly stationary and ergodic with `E ε_0² = 1`, and `e_i = ε_{i+1}` is a
martingale difference sequence for its natural filtration. -/
theorem ins16_gaussian_mds_int :
    IsStrictlyStationary ins16_Q (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      IsErgodicProc ins16_Q (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      MemLp (fun ω : ℤ → ℝ => ω 0) 2 ins16_Q ∧ ∫ ω, ω 0 ^ 2 ∂ins16_Q = 1 ∧
      IsMDS ins16_Q (pastFiltration (fun (i : ℕ) (ω : ℤ → ℝ) => ω ((i : ℤ) + 1))
        ins16_shift_randomSample.measurable) (fun (i : ℕ) (ω : ℤ → ℝ) => ω ((i : ℤ) + 1)) := by
  obtain ⟨h1, h2, h3⟩ := as_gaussian_iid
  obtain ⟨hst, herg⟩ := as_iid_int h1 h2 h3
  obtain ⟨hL, -, h2'⟩ := ins16_gauss_moments (ι := ℤ) 0
  obtain ⟨-, h0, -⟩ := ins16_gauss_moments (ι := ℤ) (((0 : ℕ) : ℤ) + 1)
  obtain ⟨hL1, -, -⟩ := ins16_gauss_moments (ι := ℤ) (((0 : ℕ) : ℤ) + 1)
  exact ⟨hst, herg, hL, h2', mds_of_iid ins16_shift_randomSample (hL1.integrable one_le_two) h0⟩

/-- Hansen, **Theorem 16.1** (p. 551) for i.i.d. standard Gaussian errors: the partial-sum
process of `e_t = ω_t` under `⊗ N(0,1)` converges in distribution to a standard Brownian
motion. -/
theorem ins16_theorem_16_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      polygonal n (fun k => (∑ i ∈ range k, ω i) / √(n : ℝ)))
      atTop (fun f => f) (fun _ => ins16_P) wienerMeasure := by
  obtain ⟨hmds, hst, herg, hL, h2⟩ := ins16_gaussian_mds
  have h := theorem_16_1 hmds hst herg hL (by rw [h2]; norm_num)
  simp only [h2, Real.sqrt_one, one_smul] at h
  exact h

/-- Hansen, **Theorem 16.3** (p. 553) for i.i.d. standard Gaussian `ε_t` and the AR(1) weights
`θ_j = φ^j`, `|φ| < 1`: `n^{−1/2}Y_{⌊nr⌋} ⇒ θ(1) W = W/(1 − φ)` for
`Y_t = Σ_{s<t} u_{s+1}`, `u_t = Σ_j φ^j ε_{t−j}`. -/
theorem ins16_theorem_16_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {φ : ℝ} (hφ : |φ| < 1) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) (ω : ℤ → ℝ) => polygonal n (fun k =>
      (∑ s ∈ range k, asFilt (fun j => φ ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ((s : ℤ) + 1) ω) /
        √(n : ℝ)))
      atTop (fun f => (1 - φ)⁻¹ • f) (fun _ => ins16_Q) wienerMeasure := by
  obtain ⟨hst, herg, hL, h2, hmds⟩ := ins16_gaussian_mds_int
  obtain ⟨h1, -⟩ := as_gaussian_iid
  obtain ⟨-, -, -, -, -, hone, -⟩ := li1_instance hφ
  have h := theorem_16_3 h1 hst herg hL (by rw [h2]; norm_num) hmds (bns_of_oneSummable hone)
    (Y := fun t ω => ∑ s ∈ range t, asFilt (fun j => φ ^ j) (fun (t : ℤ) (ω : ℤ → ℝ) => ω t)
      ((s : ℤ) + 1) ω) measurable_const (fun t ω => by simp)
  rw [h2, Real.sqrt_one, mul_one, (review_9_2_1_ar1 hφ).1, one_div] at h
  exact h

/-- Hansen, **Theorem 16.9** (p. 561) for i.i.d. standard Gaussian errors: the random walk
`Y_k = e_0 + ⋯ + e_{k−1}` has `n(α̂ − 1) →d ∫W dW / ∫W²`. -/
theorem ins16_theorem_16_9 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) =>
      (n : ℝ) * (dfRho n (fun k => ∑ i ∈ range k, ω i) - 1)) atTop
      (fun f => sti_ito f / wSqInt f) (fun _ => ins16_P) wienerMeasure := by
  obtain ⟨hmds, hst, herg, hL, h2⟩ := ins16_gaussian_mds
  exact theorem_16_9 hmds hst herg hL (by rw [h2]; norm_num)
    (Y := fun k ω => ∑ i ∈ range k, ω i) measurable_const (fun k ω => by simp)

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 16

Hansen, *Econometrics*, §16.23, pp. 599–600: the analytic parts of Exercises 16.1–16.11
(16.12–16.14 are empirical and not formalised).

* 16.1: `exercise_16_1_a_mean`, `exercise_16_1_a_var`, `ex16_cross`, `ex16_walk_cross`;
  (b) `exercise_16_1_b_moments`, `exercise_16_1_b_cov`, `exercise_16_1_b_not_stationary`
  (`Cov(Y₂, Y₁) = 1/√2 ≠ 2/√6 = Cov(Y₃, Y₂)`); (c) `exercise_16_1_c` (`Y_{⌊nr⌋} →d N(0,1)`, by
  Mathlib's central limit theorem along `⌊nr⌋ → ∞`).
* 16.2: `exercise_16_2` (`Θ(z) = Θ(1) + (1 − z)(Θ*₀ + Θ*₁z)` for matrices),
  `exercise_16_2_path`, `exercise_16_2_coeff` (Hayashi's `bnAlpha`, `psiOne`).
* 16.3: `exercise_16_3_a` (`ΔY_t = e_t + Δu_t`), `exercise_16_3_b` (`n^{−1/2}Y_{⌊nr⌋} ⇒ σW`).
* 16.4: `exercise_16_4_a`, `exercise_16_4_b` (`ΔY` is stationary with long-run variance `0`,
  hence not I(0)), `ex16_diff_cov`, `ex16_gaussian_wn` (instance).
* 16.5: `exercise_16_5`, `exercise_16_5_stationary`.
* 16.6: `exercise_16_6_a` (`1 − α² → 0`), `exercise_16_6_b` (at `α = 1`,
  `√n(α̂ − 1) →d 0`, the degenerate `N(0, 1 − 1²)`: `ex16_gaussian_degenerate`).
* 16.7: `exercise_16_7`. 16.8–16.11: `exercise_16_8`, `exercise_16_9`, `exercise_16_10`,
  `exercise_16_11` (exact arithmetic on the printed numbers and Table 16.1).

Departures: sums are indexed from `0` (`S_t = e_0 + ⋯ + e_{t−1}`); in 16.3 the innovation `e_t`
is a strictly stationary ergodic martingale difference sequence and `u_t` any strictly stationary
square-integrable process (Hansen: `(e_t, u_t) ∼ I(0)`), so the limit is `σW` with `σ² = E e_t²`;
in 16.4 "i.i.d." is replaced by "strictly stationary white noise" (implied by i.i.d. with mean
zero and finite variance; Gaussian instance `ex16_gaussian_wn`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Exercise 16.1 -/

/-- Cross moments of an i.i.d. mean-zero sequence: `E[e_i e_j] = σ² 1{i = j}`. -/
theorem ex16_cross [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (i j : ℕ) :
    ∫ ω, e i ω * e j ω ∂P = if i = j then ∫ ω, e 0 ω ^ 2 ∂P else 0 := by
  split_ifs with h
  · subst h
    have := ((he.identDistrib i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · have hind : IndepFun (e i) (e j) P := he.indep.indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (he.measurable i).aestronglyMeasurable
      (he.measurable j).aestronglyMeasurable, (he.identDistrib i).integral_eq, h0, zero_mul]

/-- Hansen, Exercise 16.1(a), p. 599: `E[S_s S_t] = min(s, t) σ²` for the random walk
`S_t = e_0 + ⋯ + e_{t−1}` with i.i.d. `(0, σ²)` increments. -/
theorem ex16_walk_cross [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (s t : ℕ) :
    ∫ ω, (∑ i ∈ range s, e i ω) * (∑ j ∈ range t, e j ω) ∂P =
      (min s t : ℕ) * ∫ ω, e 0 ω ^ 2 ∂P := by
  have hL' : ∀ k, MemLp (e k) 2 P := fun k => (he.identDistrib k).memLp_iff.2 hL
  have hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) P := fun i j =>
    (hL' i).integrable_mul (hL' j)
  simp_rw [sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, ex16_cross he h0]
  simp only [sum_ite_eq, mem_range]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  have : (range s).filter (fun i => i < t) = range (min s t) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

/-- Hansen, Exercise 16.1(a), p. 599: `E S_t = 0`. -/
theorem exercise_16_1_a_mean [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (t : ℕ) :
    ∫ ω, ∑ i ∈ range t, e i ω ∂P = 0 := by
  have hL' : ∀ k, MemLp (e k) 2 P := fun k => (he.identDistrib k).memLp_iff.2 hL
  rw [integral_finsetSum _ fun i _ => (hL' i).integrable one_le_two]
  exact sum_eq_zero fun i _ => by rw [(he.identDistrib i).integral_eq, h0]

/-- Hansen, Exercise 16.1(a), p. 599: `var S_t = tσ²`. -/
theorem exercise_16_1_a_var [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (t : ℕ) :
    Var[fun ω => ∑ i ∈ range t, e i ω; P] = t * ∫ ω, e 0 ω ^ 2 ∂P := by
  rw [variance_of_integral_eq_zero (Finset.measurable_sum _ fun i _ => he.measurable i).aemeasurable
    (exercise_16_1_a_mean he hL h0 t)]
  have h := ex16_walk_cross he hL h0 t t
  rw [min_self] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])

/-- The standardised random walk of Exercise 16.1(b), `Y_t = S_t/√(tσ²)`. -/
noncomputable def ex16_stdWalk (e : ℕ → Ω → ℝ) (σ2 : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range t, e i ω) / √(t * σ2)

/-- Hansen, Exercise 16.1(b), p. 599: `E Y_t = 0` and `E Y_t² = var Y_t = 1` for `t ≥ 1`. -/
theorem exercise_16_1_b_moments [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ}
    (he : RandomSample P e) (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) t ω ∂P = 0 ∧
      ∫ ω, ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) t ω ^ 2 ∂P = 1 := by
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  unfold ex16_stdWalk
  refine ⟨by rw [integral_div, exercise_16_1_a_mean he hL h0, zero_div], ?_⟩
  simp_rw [div_pow]
  rw [integral_div]
  have h := ex16_walk_cross he hL h0 t t
  rw [min_self] at h
  have e1 : ∫ ω, (∑ i ∈ range t, e i ω) ^ 2 ∂P = t * σ2 := by
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
  have htp : (0 : ℝ) < t * σ2 := mul_pos (by exact_mod_cast ht) hσ
  rw [e1, Real.sq_sqrt htp.le, div_self htp.ne']

/-- Hansen, Exercise 16.1(b), p. 599: `Cov(Y_s, Y_t) = E[Y_s Y_t] = min(s, t)/√(st)` for
`s, t ≥ 1`. -/
theorem exercise_16_1_b_cov [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    cov[ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) s, ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) t; P] =
      (min s t : ℕ) / √((s : ℝ) * t) := by
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  rw [covariance, (exercise_16_1_b_moments he hL h0 hσ hs).1,
    (exercise_16_1_b_moments he hL h0 hσ ht).1]
  simp only [sub_zero, ex16_stdWalk]
  have e1 : ∀ ω, (∑ i ∈ range s, e i ω) / √(s * σ2) * ((∑ i ∈ range t, e i ω) / √(t * σ2)) =
      (∑ i ∈ range s, e i ω) * (∑ i ∈ range t, e i ω) / (√(s * σ2) * √(t * σ2)) := fun ω => by
    rw [div_mul_div_comm]
  simp_rw [e1]
  rw [integral_div, ex16_walk_cross he hL h0 s t]
  have hsq : √(s * σ2) * √(t * σ2) = √((s : ℝ) * t) * σ2 := by
    rw [← Real.sqrt_mul (by positivity), show (s : ℝ) * σ2 * (t * σ2) = (s * t) * (σ2 * σ2) by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hσ.le]
  rw [hsq, mul_div_mul_right _ _ hσ.ne']

/-- Hansen, Exercise 16.1(b), p. 599: `Y_t` is not stationary: although `E Y_t = 0` and
`var Y_t = 1`, `Cov(Y₂, Y₁) = 1/√2` differs from `Cov(Y₃, Y₂) = 2/√6`, so `(Y_t)_{t ≥ 1}` is not
covariance stationary. -/
theorem exercise_16_1_b_not_stationary [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ}
    (he : RandomSample P e) (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    cov[ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 2, ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 1; P] =
        1 / √2 ∧
      cov[ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 3, ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 2; P] =
        2 / √6 ∧
      ¬ IsCovStationary P (fun (t : ℕ) => ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) (t + 1)) := by
  have h21 := exercise_16_1_b_cov he hL h0 hσ (s := 2) (t := 1) (by norm_num) le_rfl
  have h32 := exercise_16_1_b_cov he hL h0 hσ (s := 3) (t := 2) (by norm_num) (by norm_num)
  have a21 : cov[ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 2,
      ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 1; P] = 1 / √2 := by
    rw [h21]
    norm_num
  have a32 : cov[ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 3,
      ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) 2; P] = 2 / √6 := by
    rw [h32]
    norm_num
  refine ⟨a21, a32, fun h => ?_⟩
  have h3 := h.2.2 1 1
  norm_num at h3
  rw [a32, a21] at h3
  have hsq := congrArg (fun x : ℝ => x ^ 2) h3
  simp only [div_pow] at hsq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Hansen, Exercise 16.1(c), p. 599: for fixed `r > 0`, `Y_{⌊nr⌋} →d N(0, 1)` (the central
limit theorem along `⌊nr⌋ → ∞`; Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum`). -/
theorem exercise_16_1_c [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {r : ℝ}
    (hr : 0 < r) :
    TendstoInDistribution (fun (n : ℕ) ω => ex16_stdWalk e (∫ ω, e 0 ω ^ 2 ∂P) ⌊n * r⌋₊ ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  set X : ℕ → Ω → ℝ := fun k ω => e k ω / √σ2 with hX
  have hs : 0 < √σ2 := Real.sqrt_pos.2 hσ
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (X := X)
    (HasLaw.id (μ := gaussianReal 0 1)) ?_ ?_ ?_ ?_
  · have hm : Tendsto (fun n : ℕ => ⌊(n : ℝ) * r⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
    have hc : TendstoInDistribution
        (fun (n : ℕ) ω => (√(⌊(n : ℝ) * r⌋₊ : ℝ))⁻¹ * ∑ k ∈ range ⌊(n : ℝ) * r⌋₊, X k ω)
        atTop id (fun _ => P) (gaussianReal 0 1) :=
      ⟨fun n => hclt.forall_aemeasurable _, aemeasurable_id, hclt.tendsto.comp hm⟩
    refine hc.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    simp only [ex16_stdWalk, hX, ← sum_div]
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  · simp only [hX]
    rw [integral_div, h0, zero_div]
  · simp only [hX, Pi.pow_apply, div_pow, Real.sq_sqrt hσ.le]
    rw [integral_div, div_self hσ.ne']
  · exact he.indep.comp (fun _ x => x / √σ2) fun _ => by fun_prop
  · exact fun i => (he.identDistrib i).comp (u := fun x => x / √σ2) (by fun_prop)

/-! ### Exercise 16.2 -/

/-- Hansen, Exercise 16.2, p. 599: the Beveridge–Nelson factorisation of the MA(2) lag
polynomial, `Θ(z) = I + Θ₁z + Θ₂z² = Θ(1) + (1 − z)(Θ*₀ + Θ*₁z)` with `Θ(1) = I + Θ₁ + Θ₂`,
`Θ*₀ = −(Θ₁ + Θ₂)`, `Θ*₁ = −Θ₂` (and `Θ*_j = 0` for `j ≥ 2`). -/
theorem exercise_16_2 {ι : Type*} [DecidableEq ι] (Θ₁ Θ₂ : Matrix ι ι ℝ) (z : ℝ) :
    1 + z • Θ₁ + z ^ 2 • Θ₂ = (1 + Θ₁ + Θ₂) + (1 - z) • (-(Θ₁ + Θ₂) + z • (-Θ₂)) := by
  module

/-- Hansen, Exercise 16.2, p. 599, in the time domain: `ΔY_t = e_t + Θ₁e_{t−1} + Θ₂e_{t−2}`
equals `Θ(1)e_t + U_t − U_{t−1}` with the stationary component
`U_t = Θ*₀e_t + Θ*₁e_{t−1} = −(Θ₁ + Θ₂)e_t − Θ₂e_{t−1}`. -/
theorem exercise_16_2_path {ι : Type*} [Fintype ι] [DecidableEq ι] (Θ₁ Θ₂ : Matrix ι ι ℝ)
    (e : ℤ → ι → ℝ) (t : ℤ) :
    e t + Θ₁ *ᵥ e (t - 1) + Θ₂ *ᵥ e (t - 2) =
      (1 + Θ₁ + Θ₂) *ᵥ e t + ((-(Θ₁ + Θ₂) *ᵥ e t + (-Θ₂) *ᵥ e (t - 1)) -
        (-(Θ₁ + Θ₂) *ᵥ e (t - 1) + (-Θ₂) *ᵥ e (t - 1 - 1))) := by
  have h : t - 1 - 1 = t - 2 := by ring
  rw [h]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  abel

/-- Hansen, Exercise 16.2, p. 599 (scalar coefficients, Hayashi's notation): for
`θ = (1, θ₁, θ₂, 0, 0, …)`, `θ(1) = 1 + θ₁ + θ₂` (`psiOne`) and the Beveridge–Nelson coefficients
are `α₀ = −(θ₁ + θ₂)`, `α₁ = −θ₂`, `α_j = 0` for `j ≥ 2` (`bnAlpha`). -/
theorem exercise_16_2_coeff (a b : ℝ) :
    psiOne (fun j => if j = 0 then 1 else if j = 1 then a else if j = 2 then b else 0) =
        1 + a + b ∧
      bnAlpha (fun j => if j = 0 then 1 else if j = 1 then a else if j = 2 then b else 0) 0 =
        -(a + b) ∧
      bnAlpha (fun j => if j = 0 then 1 else if j = 1 then a else if j = 2 then b else 0) 1 =
        -b ∧
      ∀ j, 2 ≤ j →
        bnAlpha (fun j => if j = 0 then 1 else if j = 1 then a else if j = 2 then b else 0) j =
          0 := by
  set θ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then a else if j = 2 then b else 0
    with hθ
  have hz : ∀ j, 3 ≤ j → θ j = 0 := fun j hj => by
    simp only [hθ, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, ↓reduceIte]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · rw [psiOne, tsum_eq_sum (s := range 3) fun k hk => hz k (by simp at hk; omega)]
    simp [hθ, sum_range_succ]
  · rw [bnAlpha, tsum_eq_sum (s := range 2) fun k hk => hz _ (by simp at hk; omega)]
    simp [hθ, sum_range_succ]
  · rw [bnAlpha, tsum_eq_sum (s := range 1) fun k hk => hz _ (by simp at hk; omega)]
    simp [hθ]
  · rw [bnAlpha, tsum_eq_sum (s := ∅) fun k _ => hz _ (by omega)]
    simp

/-! ### Exercise 16.3 -/

omit mΩ in
/-- Hansen, Exercise 16.3(a), p. 599: for `Y_t = X_t + u_t` with the random walk
`X_{t+1} = X_t + e_t`, `ΔY_{t+1} = e_t + Δu_{t+1}`: the difference is I(0) plus an
over-differenced stationary term, so `Y_t` is I(1) (its level satisfies the FCLT of part (b)). -/
theorem exercise_16_3_a {e X : ℕ → Ω → ℝ} {u : ℤ → Ω → ℝ}
    (hX : ∀ k ω, X k ω = X 0 ω + ∑ i ∈ range k, e i ω) (t : ℕ) (ω : Ω) :
    (X (t + 1) ω + u ((t + 1 : ℕ) : ℤ) ω) - (X t ω + u (t : ℤ) ω) =
      e t ω + (u ((t + 1 : ℕ) : ℤ) ω - u (t : ℤ) ω) := by
  rw [hX (t + 1), hX t, sum_range_succ]
  ring

/-- Hansen, Exercise 16.3(b), p. 599: for `Y_t = X_t + u_t` with the random walk
`X_t = X_0 + e_0 + ⋯ + e_{t−1}` driven by a strictly stationary ergodic m.d.s. with `σ² = E e_t²`,
and `u_t` strictly stationary with `E u_t² < ∞`, `n^{−1/2}Y_{⌊nr⌋} ⇒ σW` (here the polygonal
path): `n^{−1/2} max_{t ≤ n} |u_t + X_0| →p 0` (`fclt_remainder`) and converging together
(`psp_fclt_add`). -/
theorem exercise_16_3_b [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hust : IsStrictlyStationary P u) (huL : MemLp (u 0) 2 P) {X : ℕ → Ω → ℝ}
    (hX0 : Measurable (X 0)) (hX : ∀ k ω, X k ω = X 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (X k ω + u (k : ℤ) ω) / √(n : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hrem := fclt_remainder hu hust huL (Y0 := fun ω => X 0 ω + u 0 ω) (hX0.add (hu 0))
  simp only [add_sub_cancel_right] at hrem
  have h := psp_fclt_add (s := fun k ω => ∑ i ∈ range k, e i ω)
    (R := fun (k : ℕ) ω => u (k : ℤ) ω + X 0 ω)
    (fun k => Finset.measurable_sum _ fun i _ => hgm i) (fun k => (hu k).add hX0)
    (theorem_16_1 hmds hst herg hL hσ) hrem
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  congr 1
  funext k
  rw [hX k ω]
  ring_nf

/-! ### Exercise 16.4 -/

/-- The autocovariance pattern of `ΔY_t = ε_t − ε_{t−1}` for white noise with variance `s`:
`2s` at lag `0`, `−s` at lags `±1`, `0` otherwise. -/
noncomputable def ex16_dg (s : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 2 * s else if j = 1 ∨ j = -1 then -s else 0

/-- `ex16_dg` is even. -/
theorem ex16_dg_neg (s : ℝ) (j : ℤ) : ex16_dg s (-j) = ex16_dg s j := by
  unfold ex16_dg
  split_ifs <;> first | rfl | omega

omit mΩ in
/-- `ΔY_t = ε_t − ε_{t−1}` is the MA(1) `0 + Σ_{k ≤ 1} d_k ε_{t−k}` with `d = (1, −1)`. -/
theorem ex16_diff_eq (ε : ℤ → Ω → ℝ) (t : ℤ) :
    trdDiff ε t = fun ω => 0 + ∑ k ∈ range (1 + 1), trdDiffLag k * ε (t - k) ω := by
  funext ω
  simp [trdDiff, trdDiffLag, sum_range_succ, sub_eq_add_neg]

/-- Hansen, Exercise 16.4(b), p. 599: `Cov(ΔY_{t+j}, ΔY_t) = ex16_dg σ² j` for white noise `Y`
(Hayashi's (6.1.2), F5's `eq_6_1_2`, for the MA(1) `(1 − L)ε_t`). -/
theorem ex16_diff_cov [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (t j : ℤ) :
    cov[trdDiff ε (t + j), trdDiff ε t; P] = ex16_dg (autocov P ε 0) j := by
  have hnat : ∀ (t : ℤ) (n : ℕ), cov[trdDiff ε (t + n), trdDiff ε t; P] =
      ex16_dg (autocov P ε 0) n := by
    intro t n
    rw [ex16_diff_eq ε (t + n), ex16_diff_eq ε t, eq_6_1_2 hwn 0 trdDiffLag 1 t n]
    rcases n with _ | _ | n
    · simp [ex16_dg, trdDiffLag, sum_range_succ]
      ring
    · simp [ex16_dg, trdDiffLag]
    · have h1 : ¬ (n + 1 + 1 ≤ 1) := by omega
      simp only [h1, ↓reduceIte, ex16_dg]
      split_ifs with ha hb <;>
        first | rfl | (simp at ha; omega) | (simp at hb; omega)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact hnat t n
  · rw [covariance_comm]
    have h := hnat (t + -n) n
    rw [show t + -(n : ℤ) + n = t by ring] at h
    rw [h, ex16_dg_neg]

/-- Hansen, Exercise 16.4(a), p. 599: `Y_t = e_t` (strictly stationary white noise with
`σ² > 0`, e.g. i.i.d.) is stationary and I(0) (`trd_whiteNoise_I0`). -/
theorem exercise_16_4_a {ε : ℤ → Ω → ℝ} (hst : IsStrictlyStationary P ε) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) : IsStrictlyStationary P ε ∧ trdIsI0 P ε :=
  ⟨hst, (trd_whiteNoise_I0 hwn hσ).1⟩

/-- Hansen, Exercise 16.4(b), p. 599: `X_t = ΔY_t = e_t − e_{t−1}` is strictly and covariance
stationary, but its long-run variance is `2σ² − σ² − σ² = 0`, so it is not I(0). -/
theorem exercise_16_4_b [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hwn : IsWhiteNoise P ε) :
    IsStrictlyStationary P (trdDiff ε) ∧ IsCovStationary P (trdDiff ε) ∧
      trdLRV P (trdDiff ε) = 0 ∧ ¬ trdIsI0 P (trdDiff ε) := by
  have hstd : IsStrictlyStationary P (trdDiff ε) := by
    have h := theorem_14_2 hε hst (φ := fun z : ℕ → ℝ => z 0 - z 1)
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
    have e : (fun (t : ℤ) ω => (fun z : ℕ → ℝ => z 0 - z 1) (pastPath (procPath ε ω) t)) =
        trdDiff ε := by
      funext t ω
      simp [pastPath, procPath, trdDiff]
    rwa [e] at h
  have hac : ∀ j, autocov P (trdDiff ε) j = ex16_dg (autocov P ε 0) j := fun j => by
    rw [autocov, ← ex16_diff_cov hwn 0 j, zero_add]
  have hcs : IsCovStationary P (trdDiff ε) := by
    refine ⟨fun t => (hwn.1.1 t).sub (hwn.1.1 (t - 1)), fun t => ?_, fun t j => ?_⟩
    · simp only [trdDiff]
      rw [integral_sub ((hwn.1.1 t).integrable one_le_two)
          ((hwn.1.1 (t - 1)).integrable one_le_two),
        integral_sub ((hwn.1.1 0).integrable one_le_two)
          ((hwn.1.1 (0 - 1)).integrable one_le_two), hwn.2.1, hwn.2.1, hwn.2.1, hwn.2.1]
    · rw [ex16_diff_cov hwn t j, ← hac j, autocov]
  have hzero : ∀ j ∉ ({-1, 0, 1} : Finset ℤ), ex16_dg (autocov P ε 0) j = 0 := by
    intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    simp only [ex16_dg]
    split_ifs <;> first | rfl | omega
  have hL : trdLRV P (trdDiff ε) = 0 := by
    rw [trdLRV]
    simp_rw [hac]
    rw [tsum_eq_sum hzero]
    simp [ex16_dg]
    ring
  exact ⟨hstd, hcs, hL, fun h => by linarith [h.2.2]⟩

/-- Non-vacuity of Exercise 16.4: i.i.d. standard Gaussian `ε_t`, `t ∈ ℤ`, are measurable,
strictly stationary white noise with `σ² = 1`. -/
theorem ex16_gaussian_wn :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      IsStrictlyStationary ins16_Q (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      IsWhiteNoise ins16_Q (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      autocov ins16_Q (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 = 1 := by
  obtain ⟨h1, h2, h3⟩ := as_gaussian_iid
  exact ⟨h1, (as_iid_int h1 h2 h3).1, as_gaussian_whiteNoise.1, as_gaussian_whiteNoise.2⟩

/-! ### Exercise 16.5 -/

/-- Hansen, Exercise 16.5, p. 599: with `Y_t = U_t + v_t` and `X_t = 2U_t + w_t`,
`2Y_t − X_t = 2v_t − w_t` and `Y_t − X_t/2 = v_t − w_t/2` do not involve the common random walk
`U_t`: the cointegrating vector is `(2, −1)'`, normalised `(1, −1/2)'`. -/
theorem exercise_16_5 (U Y X v w : ℕ → ℝ) (hY : ∀ t, Y t = U t + v t)
    (hX : ∀ t, X t = 2 * U t + w t) (t : ℕ) :
    2 * Y t - X t = 2 * v t - w t ∧ Y t - 1 / 2 * X t = v t - 1 / 2 * w t := by
  rw [hY t, hX t]
  constructor <;> ring

/-- Hansen, Exercise 16.5, p. 599: if `(e_t, v_t, w_t)` is i.i.d., the cointegrating residual
`2v_t − w_t` is i.i.d., hence strictly stationary (F5's `stat_randomSample`). -/
theorem exercise_16_5_stationary [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ × ℝ}
    (hZ : RandomSample P Z) :
    IsStrictlyStationary P (fun t ω => 2 * (Z t ω).2.1 - (Z t ω).2.2) := by
  refine stat_randomSample ⟨fun t => ?_, ?_, fun t => ?_⟩
  · exact (measurable_const.mul (measurable_fst.comp measurable_snd)).sub
      (measurable_snd.comp measurable_snd) |>.comp (hZ.measurable t)
  · exact hZ.indep.comp (fun _ z => 2 * z.2.1 - z.2.2) fun _ => by fun_prop
  · exact (hZ.identDistrib t).comp (u := fun z : ℝ × ℝ × ℝ => 2 * z.2.1 - z.2.2) (by fun_prop)

/-! ### Exercise 16.6 -/

/-- Hansen, Exercise 16.6, p. 599: the stationary asymptotic variance `1 − α²` of
`√n(α̂ − α)` tends to `0` as `α → 1`. -/
theorem exercise_16_6_a : Tendsto (fun α : ℝ => 1 - α ^ 2) (𝓝 1) (𝓝 0) := by
  have h : Tendsto (fun α : ℝ => 1 - α ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).tendsto 1
  simpa using h

/-- At `α = 1` the "stationary" limit law `N(0, 1 − α²)` is degenerate at `0`. -/
theorem ex16_gaussian_degenerate : gaussianReal 0 (1 - (1 : ℝ) ^ 2).toNNReal = Measure.dirac 0 := by
  simp

/-- Hansen, Exercise 16.6, p. 599: reconciliation with Theorem 16.9. Under a unit root
(`Y_k = Y_0 + e_0 + ⋯ + e_{k−1}`, strictly stationary ergodic m.d.s. errors) the `√n`-normalised
error converges to the degenerate law: `√n(α̂ − 1) = n^{−1/2} · n(α̂ − 1) →d 0`, which is
`N(0, 1 − α²)` at `α = 1` (`ex16_gaussian_degenerate`); the non-degenerate limit needs the faster
rate `n` (`theorem_16_9`). -/
theorem exercise_16_6_b [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (dfRho n (fun k => Y k ω) - 1)) atTop
      (fun _ => (0 : ℝ)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := theorem_16_9 hmds hst herg hL hσ hY0 hY
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√(n : ℝ))⁻¹) atTop
      (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ?_)
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := (h.prodMk_of_tendstoInMeasure_const _ _ _ hc
    fun _ => aemeasurable_const).continuous_comp (g := fun p : ℝ × ℝ => p.2 * p.1)
    (continuous_snd.mul continuous_fst)
  refine h2.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have hs : (√(n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
      rw [← mul_assoc]
      congr 1
      rw [inv_mul_eq_div, div_eq_iff hs]
      exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  · simp

/-! ### Exercise 16.7 -/

/-- Hansen, Exercise 16.7, p. 599: in the VECM(1) `ΔY_t = αβ'Y_{t−1} + e_t`, `Z_t = β'Y_t`
follows the VAR(1) `Z_t = (I_r + β'α)Z_{t−1} + β'e_t`. -/
theorem exercise_16_7 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (α β : Matrix ι κ ℝ)
    (Y e : ℕ → ι → ℝ) (hY : ∀ t, Y (t + 1) - Y t = (α * βᵀ) *ᵥ Y t + e (t + 1)) (t : ℕ) :
    βᵀ *ᵥ Y (t + 1) = (1 + βᵀ * α) *ᵥ (βᵀ *ᵥ Y t) + βᵀ *ᵥ e (t + 1) := by
  have h : Y (t + 1) = Y t + (α * βᵀ) *ᵥ Y t + e (t + 1) := by
    rw [add_assoc, ← hY t]
    abel
  rw [h]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_mulVec, Matrix.mul_assoc]

/-! ### Exercises 16.8–16.11 (arithmetic on the printed numbers) -/

/-- Hansen, Exercise 16.8, p. 599: the t-statistic for `α = 1` is `(0.9 − 1)/0.05 = −2`, not
`2`; against the Dickey–Fuller 5% critical values of Table 16.1 (p. 567) it rejects without an
intercept (`−2 < −1.94`) but not with an intercept (`−2 > −2.86`) or trend (`−2 > −3.41`). -/
theorem exercise_16_8 :
    ((0.9 : ℝ) - 1) / 0.05 = -2 ∧ (-2 : ℝ) < -1.94 ∧ (-2.86 : ℝ) < -2 ∧ (-3.41 : ℝ) < -2 := by
  norm_num

/-- Hansen, Exercise 16.9, p. 599: `0.9 ± 1.96 · 0.04 = [0.8216, 0.9784]`, rounded
`[0.82, 0.98]`, which excludes `1`; the error is conceptual (the normal approximation behind this
interval fails under the unit root, Theorem 16.9). -/
theorem exercise_16_9 :
    (0.9 : ℝ) - 1.96 * 0.04 = 0.8216 ∧ (0.9 : ℝ) + 1.96 * 0.04 = 0.9784 ∧
      |(0.8216 : ℝ) - 0.82| < 0.005 ∧ |(0.9784 : ℝ) - 0.98| < 0.005 ∧ (0.9784 : ℝ) < 1 := by
  norm_num [abs_lt]

/-- Hansen, Exercise 16.10, p. 599: for a detrended series the trend column of Table 16.1 applies:
`ADF = −2.5 > −3.41` (5%) does not reject, and `−2.56 < −2.5 < −2.18` puts the p-value between
30% and 50%. Even in the no-intercept column (5% value `−1.94 ≈ −1.9`) `−2.56 < −2.5 < −2.31`
puts the p-value between 1% and 2%, not below 1%. -/
theorem exercise_16_10 :
    (-3.41 : ℝ) < -2.5 ∧ (-2.56 : ℝ) < -2.5 ∧ (-2.5 : ℝ) < -2.18 ∧ (-2.5 : ℝ) < -2.31 ∧
      |(-1.94 : ℝ) - (-1.9)| < 0.05 := by
  norm_num [abs_lt]

/-- Hansen, Exercise 16.11, p. 600: with an intercept, `ADF = −2.0 > −2.86` (5%), and
`−2.22 < −2.0 < −1.97` puts the p-value between 20% and 30%: the unit root is not rejected, which
does not establish that the series has a unit root. -/
theorem exercise_16_11 :
    (-2.86 : ℝ) < -2.0 ∧ (-2.22 : ℝ) < -2.0 ∧ (-2.0 : ℝ) < -1.97 := by
  norm_num

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Spurious regression

Hansen, *Econometrics*, §16.15, pp. 573–577: two independent random walks `Y_t`, `X_t`
((16.10)–(16.11)); the joint FCLT `(n^{−1/2}Y_{⌊nr⌋}, n^{−1/2}X_{⌊nr⌋}) ⇒ (W₁, W₂)` with
independent standard Brownian motions; the limits of the sample correlation, the least squares
slope and the classical t-ratio (normalised by `n^{−1/2}`) in terms of the demeaned Brownian
motions `W₁* = W₁ − ∫W₁`, `W₂* = W₂ − ∫W₂`; and the remarks on (16.12)–(16.13).

* Weak convergence of independent pairs: `spr_tendstoInDistribution_prod` (if `A_n` and `B_n`
  are independent, `A_n ⇒ μ` and `B_n ⇒ ν` in second countable metrizable spaces, then
  `(A_n, B_n) ⇒ μ ⊗ ν`; the law of the pair is the product of the laws and Mathlib's
  `ProbabilityMeasure.continuous_prod`).
* Joint FCLT: `spr_joint_fclt` (martingale difference innovations, Theorem 16.1 for each).
* Sample moments: `spr_moments_tendsto` (the five sample moments of the scaled walks converge
  jointly to `(∫W₁, ∫W₂, ∫W₁², ∫W₂², ∫W₁W₂)`; the cross moment by polarisation `spr_cross_polar`).
* Statistics: `spr_rho_tendsto` (`ρ̂ →d ∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`),
  `spr_beta_tendsto` (`β̂ →d ∫W₁*W₂*/∫W₂*²`), `spr_t_tendsto`
  (`n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`, `b = ∫W₁*W₂*/∫W₂*²`), by the
  continuous mapping theorem with a null discontinuity set: `∫W*² > 0` a.s. (Hayashi's
  `wienerMeasure_wSqInt_demeanPath_eq_zero`) and strict Cauchy–Schwarz
  `∫W₁*²∫W₂*² > (∫W₁*W₂*)²` a.s. (`spr_cs_null`: on equality `W₂ = bW₁`, so
  `W₂(1/2) = (W₁(1/2)/W₁(1))W₂(1)`, a Gaussian null event given `W₁`).
* Divergence of `T`: `spr_diverge` (if `n^{−1/2}T_n →d L` then
  `Q(L ≠ 0) ≤ liminf P(|T_n| > M)` for every `M`), `spr_t_diverge`. That the limit is non-zero
  almost surely (`∫W₁*W₂* ≠ 0` a.s.) is not formalised, so `|T| →p ∞` is proved only in this
  conditional form.
* (16.12)–(16.13): `eq_16_12`, `eq_16_13` (algebra).
* Non-vacuity: `spr_gaussian_hyps` (two independent i.i.d. `N(0,1)` sequences under `spr_Q`),
  `spr_t_tendsto_gaussian`.

Departures: the walks start at `Y_0 = X_0 = 0` and the sample is `t = 0, …, n − 1`; the
innovations are strictly stationary ergodic martingale difference sequences with unit variance,
and the two innovation sequences are independent (Hansen: `(e_{1t}, e_{2t})` i.i.d. and mutually
uncorrelated, read with the "two statistically independent series" of p. 573); the partial-sum
paths are polygonal (`C[0,1]`); the classical t-ratio uses `σ̂² = n⁻¹Σ ê_t²`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Weak convergence of independent pairs -/

/-- **Independent pairs converge to the product law.** If for each `n` the random elements
`A_n` and `B_n` are independent, `A_n ⇒ μ` and `B_n ⇒ ν` (second countable, pseudo-metrizable
Borel spaces), then `(A_n, B_n) ⇒ μ ⊗ ν`. -/
theorem spr_tendstoInDistribution_prod {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [TopologicalSpace.PseudoMetrizableSpace F] [IsProbabilityMeasure P] {μ : Measure E}
    {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℕ → Ω → E}
    {B : ℕ → Ω → F} (hind : ∀ n, IndepFun (A n) (B n) P)
    (hA : TendstoInDistribution A atTop id (fun _ => P) μ)
    (hB : TendstoInDistribution B atTop id (fun _ => P) ν) :
    TendstoInDistribution (fun n ω => (A n ω, B n ω)) atTop id (fun _ => P) (μ.prod ν) := by
  refine ⟨fun n => (hA.forall_aemeasurable n).prodMk (hB.forall_aemeasurable n),
    aemeasurable_id, ?_⟩
  have hlaw : (fun n => (⟨P.map (fun ω => (A n ω, B n ω)), inferInstance⟩ :
      ProbabilityMeasure (E × F))) = fun n =>
      ProbabilityMeasure.prod (⟨P.map (A n), inferInstance⟩ : ProbabilityMeasure E)
        (⟨P.map (B n), inferInstance⟩ : ProbabilityMeasure F) := by
    funext n
    apply Subtype.ext
    exact (indepFun_iff_map_prod_eq_prod_map_map (hA.forall_aemeasurable n)
      (hB.forall_aemeasurable n)).1 (hind n)
  have hlim : (⟨(μ.prod ν).map id, inferInstance⟩ : ProbabilityMeasure (E × F)) =
      ProbabilityMeasure.prod (⟨μ.map id, inferInstance⟩ : ProbabilityMeasure E)
        (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure F) := by
    apply Subtype.ext
    simp only [Measure.map_id]
    rfl
  rw [hlaw, hlim]
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (hA.tendsto.prodMk_nhds hB.tendsto)

/-! ### The joint FCLT for independent random walks -/

/-- Hansen, p. 574: for independent random walks `Y_k = e₁₀ + ⋯ + e₁,ₖ₋₁` and
`X_k = e₂₀ + ⋯ + e₂,ₖ₋₁` with unit-variance strictly stationary ergodic m.d.s. innovations,
`(n^{−1/2}Y_{⌊nr⌋}, n^{−1/2}X_{⌊nr⌋}) ⇒ (W₁, W₂)`, independent standard Brownian motions (the
law `W ⊗ W` on `C[0,1] × C[0,1]`). -/
theorem spr_joint_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ} {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      (polygonal n (fun k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ)),
        polygonal n (fun k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ))))
      atTop id (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hA := theorem_16_1 h₁ hs₁ hg₁ hL₁ (by rw [hv₁]; norm_num)
  have hB := theorem_16_1 h₂ hs₂ hg₂ hL₂ (by rw [hv₂]; norm_num)
  simp only [hv₁, hv₂, Real.sqrt_one, one_smul] at hA hB
  refine spr_tendstoInDistribution_prod (fun n => ?_) hA hB
  have hφ : Measurable fun z : ℕ → ℝ =>
      polygonal n (fun k => (∑ i ∈ range k, z i) / √(n : ℝ)) :=
    measurable_polygonal_comp (S := fun k (z : ℕ → ℝ) => (∑ i ∈ range k, z i) / √(n : ℝ))
      (fun k => (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _) n
  exact hind.comp hφ hφ

/-! ### Path and sample moments -/

/-- `∫₀¹ f(r)g(r) dr` for paths `f, g ∈ C[0,1]`. -/
noncomputable def spr_cross (f g : C(unitInterval, ℝ)) : ℝ :=
  ∫ r in (0 : ℝ)..1, pathExt f r * pathExt g r

/-- The extension is linear: sums. -/
theorem spr_pathExt_add (f g : C(unitInterval, ℝ)) (r : ℝ) :
    pathExt (f + g) r = pathExt f r + pathExt g r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.add_apply]

/-- Polarisation: `∫fg = (∫(f + g)² − ∫(f − g)²)/4`. -/
theorem spr_cross_polar (f g : C(unitInterval, ℝ)) :
    spr_cross f g = (wSqInt (f + g) - wSqInt (f - g)) / 4 := by
  unfold spr_cross wSqInt
  simp only [spr_pathExt_add, pathExt_sub]
  have hf := continuous_pathExt f
  have hg := continuous_pathExt g
  have h1 : IntervalIntegrable (fun r => (pathExt f r + pathExt g r) ^ 2) volume 0 1 :=
    ((hf.add hg).pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r => (pathExt f r - pathExt g r) ^ 2) volume 0 1 :=
    ((hf.sub hg).pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_div]
  congr 1
  funext r
  ring

/-- `(f, g) ↦ ∫fg` is continuous. -/
theorem spr_continuous_cross :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => spr_cross p.1 p.2 := by
  simp_rw [spr_cross_polar]
  exact ((continuous_wSqInt.comp (continuous_fst.add continuous_snd)).sub
    (continuous_wSqInt.comp (continuous_fst.sub continuous_snd))).div_const 4

/-- The sample moments `(ȳ, x̄, n⁻¹Σy², n⁻¹Σx², n⁻¹Σyx)` over `k < n`. -/
noncomputable def spr_mom (n : ℕ) (y x : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((1 / (n : ℝ)) * ∑ k ∈ range n, y k, (1 / (n : ℝ)) * ∑ k ∈ range n, x k,
    (1 / (n : ℝ)) * ∑ k ∈ range n, y k ^ 2, (1 / (n : ℝ)) * ∑ k ∈ range n, x k ^ 2,
    (1 / (n : ℝ)) * ∑ k ∈ range n, y k * x k)

/-- The path moments `(∫f, ∫g, ∫f², ∫g², ∫fg)`. -/
noncomputable def spr_pathMom (f g : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (wInt f, wInt g, wSqInt f, wSqInt g, spr_cross f g)

/-- The path moments are continuous. -/
theorem spr_continuous_pathMom :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => spr_pathMom p.1 p.2 :=
  (continuous_wInt.comp continuous_fst).prodMk ((continuous_wInt.comp continuous_snd).prodMk
    ((continuous_wSqInt.comp continuous_fst).prodMk ((continuous_wSqInt.comp continuous_snd).prodMk
      spr_continuous_cross)))

/-- The linear map assembling the moment errors of `y`, `x`, `y + x`, `y − x`. -/
noncomputable def spr_assemble (d : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ×
    (ℝ × ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (d.1.1, d.2.1.1, d.1.2.2.1, d.2.1.2.2.1, (d.2.2.1.2.2.1 - d.2.2.2.2.2.1) / 4)

/-- `spr_assemble` is continuous. -/
theorem spr_continuous_assemble : Continuous spr_assemble := by
  unfold spr_assemble
  fun_prop

/-- The moment error of the pair is assembled from the moment errors (Trends' `trdMoments`) of
`y`, `x`, `y + x` and `y − x`. -/
theorem spr_mom_sub_eq (n : ℕ) (y x : ℕ → ℝ) :
    spr_mom n y x - spr_pathMom (polygonal n y) (polygonal n x) =
      spr_assemble (trdMoments n y - trdPathMoments (polygonal n y),
        trdMoments n x - trdPathMoments (polygonal n x),
        trdMoments n (y + x) - trdPathMoments (polygonal n (y + x)),
        trdMoments n (y - x) - trdPathMoments (polygonal n (y - x))) := by
  have key : (1 / (n : ℝ)) * ∑ k ∈ range n, (y + x) k ^ 2 -
      (1 / (n : ℝ)) * ∑ k ∈ range n, (y - x) k ^ 2 =
      4 * ((1 / (n : ℝ)) * ∑ k ∈ range n, y k * x k) := by
    rw [← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [spr_mom, spr_pathMom, spr_assemble, trdMoments, trdPathMoments, Prod.mk_sub_mk,
    polygonal_add, polygonal_sub]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  simp only
  rw [spr_cross_polar]
  linear_combination (-1 / 4 : ℝ) * key

/-- The sample moments of a polygonal-path sequence approach its path moments in probability
(from Trends' joint convergence `trd_joint_of_tendsto` and Hayashi's Lemma 2.2(c)). -/
theorem spr_moments_plim [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)} {s : ℕ → Ω → ℕ → ℝ}
    (hs : ∀ n k, Measurable fun ω => s n ω k)
    (hF : TendstoInDistribution (fun n ω => polygonal n (s n ω)) atTop L (fun _ => P) Q) :
    TendstoInMeasure P (fun n ω => trdMoments n (s n ω) - trdPathMoments (polygonal n (s n ω)))
      atTop (fun _ => 0) := by
  have hJ := trd_joint_of_tendsto hs hF
  have hD := hJ.continuous_comp
    (g := fun p : C(unitInterval, ℝ) × (ℝ × ℝ × ℝ × ℝ) => p.2 - trdPathMoments p.1)
    (continuous_snd.sub (trd_continuous_pathMoments.comp continuous_fst))
  refine modes_tendstoInMeasure_of_tendstoInDistribution_const
    (hD.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_))
  simp

/-- Hansen, p. 574 (the moments behind the CMT): for the independent random walks of
`spr_joint_fclt`, the sample moments of `y_k = n^{−1/2}Y_k`, `x_k = n^{−1/2}X_k` (`k < n`)
converge jointly in distribution to `(∫W₁, ∫W₂, ∫W₁², ∫W₂², ∫W₁W₂)` under `W ⊗ W`. -/
theorem spr_moments_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      spr_mom n (fun k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ))
        (fun k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ)))
      atTop (fun p => spr_pathMom p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := spr_joint_fclt h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have hm₁ : ∀ k, Measurable (e₁ k) := fun k =>
    (h₁.1 k).measurable.mono (ℱ₁.le (k + 1)) le_rfl
  have hm₂ : ∀ k, Measurable (e₂ k) := fun k =>
    (h₂.1 k).measurable.mono (ℱ₂.le (k + 1)) le_rfl
  set y : ℕ → Ω → ℕ → ℝ := fun n ω k => (∑ i ∈ range k, e₁ i ω) / √(n : ℝ) with hy
  set x : ℕ → Ω → ℕ → ℝ := fun n ω k => (∑ i ∈ range k, e₂ i ω) / √(n : ℝ) with hx
  have hym : ∀ n k, Measurable fun ω => y n ω k := fun n k =>
    (Finset.measurable_sum _ fun i _ => hm₁ i).div_const _
  have hxm : ∀ n k, Measurable fun ω => x n ω k := fun n k =>
    (Finset.measurable_sum _ fun i _ => hm₂ i).div_const _
  have hFy : TendstoInDistribution (fun n ω => polygonal n (y n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) := hJ.continuous_comp continuous_fst
  have hFx : TendstoInDistribution (fun n ω => polygonal n (x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) := hJ.continuous_comp continuous_snd
  have hFp : TendstoInDistribution (fun n ω => polygonal n (y n ω + x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 + p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) :=
    (hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 + p.2)
      (continuous_fst.add continuous_snd)).congr
      (fun n => ae_of_all _ fun ω => (polygonal_add n _ _).symm) (ae_of_all _ fun _ => rfl)
  have hFm : TendstoInDistribution (fun n ω => polygonal n (y n ω - x n ω)) atTop
      (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 - p.2) (fun _ => P)
      (wienerMeasure.prod wienerMeasure) :=
    (hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => p.1 - p.2)
      (continuous_fst.sub continuous_snd)).congr
      (fun n => ae_of_all _ fun ω => (polygonal_sub n _ _).symm) (ae_of_all _ fun _ => rfl)
  have hD₁ := spr_moments_plim hym hFy
  have hD₂ := spr_moments_plim hxm hFx
  have hD₃ := spr_moments_plim (s := fun n ω => y n ω + x n ω)
    (fun n k => (hym n k).add (hxm n k)) hFp
  have hD₄ := spr_moments_plim (s := fun n ω => y n ω - x n ω)
    (fun n k => (hym n k).sub (hxm n k)) hFm
  have hR0 := cmt_plim_prod hD₃ hD₄
  have hR1 := cmt_plim_prod hD₂ hR0
  have hR2 := cmt_plim_prod hD₁ hR1
  have hR := theorem_6_6 hR2 (g := spr_assemble) spr_continuous_assemble.continuousAt
  have h0 : spr_assemble (0, 0, 0, 0) = 0 := by simp [spr_assemble]
  rw [h0] at hR
  have hP := hJ.continuous_comp (g := fun p => spr_pathMom p.1 p.2) spr_continuous_pathMom
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hP ?_ fun n => ?_
  · refine hR.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply, Function.comp_apply]
    exact (spr_mom_sub_eq n (y n ω) (x n ω)).symm
  · have hc : Continuous fun q : (ℕ → ℝ) × (ℕ → ℝ) => spr_mom n q.1 q.2 := by
      unfold spr_mom
      fun_prop
    exact (hc.measurable.comp ((measurable_pi_iff.2 (hym n)).prodMk
      (measurable_pi_iff.2 (hxm n)))).aemeasurable

/-! ### The statistics and their moment representations -/

/-- `Σ_{k<n} Y*_k X*_k` with the demeaned series `Y*_k = Y_k − Ȳ` (Hayashi's `demeanSeq`). -/
noncomputable def spr_sxy (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range n, demeanSeq n Y k * demeanSeq n X k

/-- Hansen, p. 574: the sample correlation `ρ̂ = ΣY*X*/((ΣY*²)^{1/2}(ΣX*²)^{1/2})`. -/
noncomputable def spr_rho (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  spr_sxy n Y X / (√(spr_sxy n Y Y) * √(spr_sxy n X X))

/-- Hansen, p. 575: the least squares slope of `Y_t` on `(1, X_t)`, `β̂ = ΣY*X*/ΣX*²`. -/
noncomputable def spr_beta (n : ℕ) (Y X : ℕ → ℝ) : ℝ := spr_sxy n Y X / spr_sxy n X X

/-- Hansen, p. 575: the classical t-ratio `T = β̂/s(β̂)`, `s(β̂)² = σ̂²/ΣX*²`,
`σ̂² = n⁻¹Σ(Y*_t − X*_tβ̂)²`. -/
noncomputable def spr_t (n : ℕ) (Y X : ℕ → ℝ) : ℝ :=
  spr_beta n Y X * √(spr_sxy n X X) /
    √((1 / (n : ℝ)) * ∑ k ∈ range n, (demeanSeq n Y k - spr_beta n Y X * demeanSeq n X k) ^ 2)

/-- `A = m₃ − m₁²` (the sample `n⁻²ΣY*²`). -/
def spr_A (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.1 - m.1 ^ 2

/-- `B = m₄ − m₂²` (the sample `n⁻²ΣX*²`). -/
def spr_B (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.2.1 - m.2.1 ^ 2

/-- `C = m₅ − m₁m₂` (the sample `n⁻²ΣY*X*`). -/
def spr_C (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := m.2.2.2.2 - m.1 * m.2.1

/-- The correlation as a function of the moments. -/
noncomputable def spr_rhoFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  spr_C m / (√(spr_A m) * √(spr_B m))

/-- The slope as a function of the moments. -/
noncomputable def spr_betaFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := spr_C m / spr_B m

/-- `n^{−1/2}T` as a function of the moments. -/
noncomputable def spr_tFn (m : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  spr_betaFn m * √(spr_B m) /
    √(spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m)

/-- The algebra of the moment representation. -/
theorem spr_alg {N s SY SX SYX : ℝ} (hs : 0 < s) (hN : N = s ^ 2) :
    SYX - 1 / N * SY * SX =
      N ^ 2 * (1 / N * (SYX / s ^ 2) - 1 / N * (SY / s) * (1 / N * (SX / s))) := by
  subst hN
  field_simp

/-- `ΣY*X* = n²(n⁻¹Σ y x − ȳ x̄)` with `y = n^{−1/2}Y`, `x = n^{−1/2}X`. -/
theorem spr_sxy_eq {n : ℕ} (hn : 0 < n) (Y X : ℕ → ℝ) :
    spr_sxy n Y X = (n : ℝ) ^ 2 *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) -
        ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ))) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hN : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have e1 : ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) =
      (∑ k ∈ range n, Y k * X k) / √(n : ℝ) ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [div_mul_div_comm, sq]
  have e2 : spr_sxy n Y X = ∑ k ∈ range n, Y k * X k -
      1 / (n : ℝ) * (∑ k ∈ range n, Y k) * (∑ k ∈ range n, X k) := by
    simp only [spr_sxy, demeanSeq, lagMean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  rw [e1, e2, ← sum_div, ← sum_div]
  exact spr_alg hs hN

/-- The scaled walks `y_k = n^{−1/2}Y_k`, as used by `spr_mom`. -/
theorem spr_mom_scaled (n : ℕ) (Y X : ℕ → ℝ) :
    spr_A (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (Y k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) ∧
      spr_B (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ) * (X k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) ∧
      spr_C (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) =
        (1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ) * (X k / √(n : ℝ)) -
          ((1 / (n : ℝ)) * ∑ k ∈ range n, Y k / √(n : ℝ)) *
            ((1 / (n : ℝ)) * ∑ k ∈ range n, X k / √(n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [spr_A, spr_B, spr_C, spr_mom, sq]

/-- `√(n²a) = n√a`. -/
theorem spr_sqrt_nsq (n : ℕ) (a : ℝ) : √((n : ℝ) ^ 2 * a) = n * √a := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Hansen, p. 574: `ρ̂` is the moment function `spr_rhoFn` of the scaled walks. -/
theorem spr_rho_eq (n : ℕ) (Y X : ℕ → ℝ) :
    spr_rho n Y X =
      spr_rhoFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_rho, spr_rhoFn, spr_sxy, spr_mom, spr_C]
  obtain ⟨hA, hB, hC⟩ := spr_mom_scaled n Y X
  rw [spr_rho, spr_rhoFn, hA, hB, hC, spr_sxy_eq hn Y X, spr_sxy_eq hn Y Y, spr_sxy_eq hn X X,
    spr_sqrt_nsq, spr_sqrt_nsq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show ∀ a b : ℝ, (n : ℝ) * a * ((n : ℝ) * b) = (n : ℝ) ^ 2 * (a * b) by intros; ring,
    mul_div_mul_left _ _ (by positivity)]

/-- Hansen, p. 575: `β̂` is the moment function `spr_betaFn` of the scaled walks. -/
theorem spr_beta_eq (n : ℕ) (Y X : ℕ → ℝ) :
    spr_beta n Y X =
      spr_betaFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_beta, spr_betaFn, spr_sxy, spr_mom, spr_C]
  obtain ⟨-, hB, hC⟩ := spr_mom_scaled n Y X
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [spr_beta, spr_betaFn, hB, hC, spr_sxy_eq hn Y X, spr_sxy_eq hn X X,
    mul_div_mul_left _ _ (by positivity)]

/-- `Σ(a_k − βb_k)² = Σa_k a_k − 2βΣa_k b_k + β²Σb_k b_k`. -/
theorem spr_sum_sq_sub (n : ℕ) (a b : ℕ → ℝ) (β : ℝ) :
    ∑ k ∈ range n, (a k - β * b k) ^ 2 =
      ∑ k ∈ range n, a k * a k - 2 * β * ∑ k ∈ range n, a k * b k +
        β ^ 2 * ∑ k ∈ range n, b k * b k := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Hansen, p. 575: `n^{−1/2}T` is the moment function `spr_tFn` of the scaled walks. -/
theorem spr_t_eq (n : ℕ) (Y X : ℕ → ℝ) :
    (√(n : ℝ))⁻¹ * spr_t n Y X =
      spr_tFn (spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spr_t, spr_tFn, spr_betaFn, spr_sxy, spr_mom, spr_C]
  have hb := spr_beta_eq n Y X
  obtain ⟨hA, hB, hC⟩ := spr_mom_scaled n Y X
  set m := spr_mom n (fun k => Y k / √(n : ℝ)) (fun k => X k / √(n : ℝ)) with hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hxx : spr_sxy n X X = (n : ℝ) ^ 2 * spr_B m := by rw [hB, spr_sxy_eq hn X X]
  have hyy : spr_sxy n Y Y = (n : ℝ) ^ 2 * spr_A m := by rw [hA, spr_sxy_eq hn Y Y]
  have hxy : spr_sxy n Y X = (n : ℝ) ^ 2 * spr_C m := by rw [hC, spr_sxy_eq hn Y X]
  have hres : (1 / (n : ℝ)) * ∑ k ∈ range n,
      (demeanSeq n Y k - spr_beta n Y X * demeanSeq n X k) ^ 2 =
      n * (spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) := by
    rw [spr_sum_sq_sub]
    change 1 / (n : ℝ) * (spr_sxy n Y Y - 2 * spr_beta n Y X * spr_sxy n Y X +
      spr_beta n Y X ^ 2 * spr_sxy n X X) = _
    rw [hyy, hxy, hxx, hb]
    field_simp
  rw [spr_t, hres, hb, spr_tFn, hxx, spr_sqrt_nsq, Real.sqrt_mul hn'.le]
  generalize √(spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) = Q
  rcases eq_or_ne Q 0 with hQ | hQ
  · simp [hQ]
  · field_simp
    rw [Real.sq_sqrt hn'.le]
    ring

/-! ### Path functionals of the demeaned Brownian motions -/

/-- `∫fg` is symmetric. -/
theorem spr_cross_comm (f g : C(unitInterval, ℝ)) : spr_cross f g = spr_cross g f := by
  unfold spr_cross
  congr 1
  funext r
  ring

/-- `∫(f + g) = ∫f + ∫g`. -/
theorem spr_wInt_add (f g : C(unitInterval, ℝ)) : wInt (f + g) = wInt f + wInt g := by
  unfold wInt
  simp only [spr_pathExt_add]
  exact intervalIntegral.integral_add ((continuous_pathExt f).intervalIntegrable _ _)
    ((continuous_pathExt g).intervalIntegrable _ _)

/-- `∫(f − g) = ∫f − ∫g`. -/
theorem spr_wInt_sub (f g : C(unitInterval, ℝ)) : wInt (f - g) = wInt f - wInt g := by
  unfold wInt
  simp only [pathExt_sub]
  exact intervalIntegral.integral_sub ((continuous_pathExt f).intervalIntegrable _ _)
    ((continuous_pathExt g).intervalIntegrable _ _)

/-- Demeaning is additive. -/
theorem spr_demean_add (f g : C(unitInterval, ℝ)) :
    demeanPath (f + g) = demeanPath f + demeanPath g := by
  ext t
  simp only [demeanPath, spr_wInt_add, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply]
  ring

/-- Demeaning commutes with differences. -/
theorem spr_demean_sub (f g : C(unitInterval, ℝ)) :
    demeanPath (f - g) = demeanPath f - demeanPath g := by
  ext t
  simp only [demeanPath, spr_wInt_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-- `∫W₁*W₂* = ∫W₁W₂ − ∫W₁∫W₂`. -/
theorem spr_cross_demean (f g : C(unitInterval, ℝ)) :
    spr_cross (demeanPath f) (demeanPath g) = spr_cross f g - wInt f * wInt g := by
  rw [spr_cross_polar, spr_cross_polar, ← spr_demean_add, ← spr_demean_sub, wSqInt_demeanPath,
    wSqInt_demeanPath, spr_wInt_add, spr_wInt_sub]
  ring

/-- `∫f² ≥ 0`. -/
theorem spr_wSqInt_nonneg (f : C(unitInterval, ℝ)) : 0 ≤ wSqInt f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

/-- Hansen, p. 575: `∫(u − bv)² = ∫u² − 2b∫uv + b²∫v²`. -/
theorem spr_wSqInt_sub_smul (u v : C(unitInterval, ℝ)) (b : ℝ) :
    wSqInt (u - b • v) = wSqInt u - 2 * b * spr_cross u v + b ^ 2 * wSqInt v := by
  unfold wSqInt spr_cross
  simp only [pathExt_sub, pathExt_smul]
  have hu := continuous_pathExt u
  have hv := continuous_pathExt v
  have i1 : IntervalIntegrable (fun r => pathExt u r ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => 2 * b * (pathExt u r * pathExt v r)) volume 0 1 :=
    (continuous_const.mul (hu.mul hv)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => b ^ 2 * pathExt v r ^ 2) volume 0 1 :=
    (continuous_const.mul (hv.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3]
  congr 1
  funext r
  ring

/-- `A` at the path moments is `∫W₁*²`. -/
theorem spr_A_pathMom (f g : C(unitInterval, ℝ)) :
    spr_A (spr_pathMom f g) = wSqInt (demeanPath f) := by
  rw [wSqInt_demeanPath]
  rfl

/-- `B` at the path moments is `∫W₂*²`. -/
theorem spr_B_pathMom (f g : C(unitInterval, ℝ)) :
    spr_B (spr_pathMom f g) = wSqInt (demeanPath g) := by
  rw [wSqInt_demeanPath]
  rfl

/-- `C` at the path moments is `∫W₁*W₂*`. -/
theorem spr_C_pathMom (f g : C(unitInterval, ℝ)) :
    spr_C (spr_pathMom f g) = spr_cross (demeanPath f) (demeanPath g) := by
  rw [spr_cross_demean]
  rfl

/-- Hansen, p. 574: the limit of `ρ̂`, `∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`. -/
noncomputable def spr_rhoLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) /
    (√(wSqInt (demeanPath f)) * √(wSqInt (demeanPath g)))

/-- Hansen, p. 575: the limit of `β̂`, `∫W₁*W₂*/∫W₂*²`. -/
noncomputable def spr_betaLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) / wSqInt (demeanPath g)

/-- Hansen, p. 575: the limit of `n^{−1/2}T`,
`∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})` with `b = ∫W₁*W₂*/∫W₂*²`. -/
noncomputable def spr_tLim (f g : C(unitInterval, ℝ)) : ℝ :=
  spr_cross (demeanPath f) (demeanPath g) / (√(wSqInt (demeanPath g)) *
    √(wSqInt (demeanPath f - spr_betaLim f g • demeanPath g)))

/-- The correlation limit is the moment function at the path moments. -/
theorem spr_rhoLim_eq (f g : C(unitInterval, ℝ)) :
    spr_rhoFn (spr_pathMom f g) = spr_rhoLim f g := by
  rw [spr_rhoFn, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom]
  rfl

/-- The slope limit is the moment function at the path moments. -/
theorem spr_betaLim_eq (f g : C(unitInterval, ℝ)) :
    spr_betaFn (spr_pathMom f g) = spr_betaLim f g := by
  rw [spr_betaFn, spr_B_pathMom, spr_C_pathMom]
  rfl

/-- `(C/B)√B/Q = C/(√B Q)` for `B ≥ 0`. -/
theorem spr_alg_t {B : ℝ} (hB : 0 ≤ B) (C Q : ℝ) : C / B * √B / Q = C / (√B * Q) := by
  rcases hB.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hs : 0 < √B := Real.sqrt_pos.2 h
    have hss : √B * √B = B := Real.mul_self_sqrt hB
    have e : C / B * √B = C / √B := by
      rw [div_mul_eq_mul_div, div_eq_div_iff h.ne' hs.ne', mul_assoc, hss]
    rw [e, div_div]

/-- The t-ratio limit is the moment function at the path moments. -/
theorem spr_tLim_eq (f g : C(unitInterval, ℝ)) :
    spr_tFn (spr_pathMom f g) = spr_tLim f g := by
  rw [spr_tFn, spr_betaFn, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom, spr_tLim, spr_betaLim,
    spr_wSqInt_sub_smul, spr_alg_t (spr_wSqInt_nonneg _)]

/-! ### Null discontinuity sets -/

/-- A Wiener-null set of first coordinates is `W ⊗ W`-null. -/
theorem spr_null_fst [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {S : Set C(unitInterval, ℝ)} (hS : (wienerMeasure : Measure C(unitInterval, ℝ)) S = 0) :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.1 ∈ S} =
      0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have e : {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.1 ∈ S} = S ×ˢ Set.univ := by
    ext p
    simp
  rw [e, Measure.prod_prod, hS, zero_mul]

/-- A Wiener-null set of second coordinates is `W ⊗ W`-null. -/
theorem spr_null_snd [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {S : Set C(unitInterval, ℝ)} (hS : (wienerMeasure : Measure C(unitInterval, ℝ)) S = 0) :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.2 ∈ S} =
      0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have e : {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) | p.2 ∈ S} = Set.univ ×ˢ S := by
    ext p
    simp
  rw [e, Measure.prod_prod, hS, mul_zero]

/-- For every `c`, `W(1/2) − cW(1)` is `N(0, c² − c + 1/2)`, so `{W(1/2) = cW(1)}` is
Wiener-null. -/
theorem spr_line_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (c : ℝ) : (wienerMeasure : Measure C(unitInterval, ℝ))
      {g | g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 = 0} = 0 := by
  have h := wienerMeasure_fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -c]
  have hf : fidiLin ![⟨1 / 2, by norm_num, by norm_num⟩, 1] ![1, -c] =
      fun g : C(unitInterval, ℝ) => g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 := by
    funext g
    simp [fidiLin_apply, Fin.sum_univ_two]
    ring
  rw [hf] at h
  have hm : Measurable fun g : C(unitInterval, ℝ) =>
      g ⟨1 / 2, by norm_num, by norm_num⟩ - c * g 1 :=
    ((continuous_eval_const _).sub (continuous_const.mul (continuous_eval_const _))).measurable
  have hh := Measure.map_apply hm (measurableSet_singleton (0 : ℝ)) (μ := wienerMeasure)
  rw [h] at hh
  have hv : (∑ i, ∑ j, ![(1 : ℝ), -c] i * ![(1 : ℝ), -c] j *
      min ((![(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval), 1] i : ℝ))
        (![(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval), 1] j)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    simp [Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (c - 1 / 2)]
  have : NullSingletonClass (gaussianReal 0 _) := nullSingletonClass_gaussianReal hv
  rw [measure_singleton] at hh
  exact hh.symm

/-- **Strict Cauchy–Schwarz for independent Brownian motions** (used for the t-ratio, p. 575):
`∫W₁*² ∫W₂*² = (∫W₁*W₂*)²` has `W ⊗ W`-probability zero. On that event (with `∫W₁*² > 0`,
`W₁(0) = W₂(0) = 0`, `W₁(1) ≠ 0`) `W₂ = bW₁`, so `W₂(1/2) = (W₁(1/2)/W₁(1)) W₂(1)`, a null event
for `W₂` given `W₁` (`spr_line_null`); Fubini (`Measure.measure_prod_null`). -/
theorem spr_cs_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
      spr_A (spr_pathMom p.1 p.2) * spr_B (spr_pathMom p.1 p.2) -
        spr_C (spr_pathMom p.1 p.2) ^ 2 = 0} = 0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hcA : Continuous spr_A := by unfold spr_A; fun_prop
  have hcB : Continuous spr_B := by unfold spr_B; fun_prop
  have hcC : Continuous spr_C := by unfold spr_C; fun_prop
  have hmeas : MeasurableSet {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
      spr_A (spr_pathMom p.1 p.2) * spr_B (spr_pathMom p.1 p.2) -
        spr_C (spr_pathMom p.1 p.2) ^ 2 = 0} :=
    (isClosed_eq (((hcA.comp spr_continuous_pathMom).mul (hcB.comp spr_continuous_pathMom)).sub
      ((hcC.comp spr_continuous_pathMom).pow 2)) continuous_const).measurableSet
  rw [Measure.measure_prod_null hmeas]
  have h0 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 0 = 0 := def_9_3_zero
  have hg0 : (wienerMeasure : Measure C(unitInterval, ℝ)) {g | ¬ g 0 = 0} = 0 := ae_iff.1 h0
  have h1 : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), f 1 ≠ 0 := by
    rw [ae_iff]
    simpa using wienerMeasure_eval_one_eq_zero
  have hA : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), wSqInt (demeanPath f) ≠ 0 := by
    rw [ae_iff]
    simpa using wienerMeasure_wSqInt_demeanPath_eq_zero
  filter_upwards [h0, h1, hA] with f hf0 hf1 hfA
  refine measure_mono_null (fun g hg => ?_) (measure_union_null hg0
    (spr_line_null (f ⟨1 / 2, by norm_num, by norm_num⟩ / f 1)))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, spr_A_pathMom, spr_B_pathMom,
    spr_C_pathMom] at hg
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases hg0' : g 0 = 0
  · right
    have hApos : 0 < wSqInt (demeanPath f) :=
      lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hfA)
    set b := spr_cross (demeanPath f) (demeanPath g) / wSqInt (demeanPath f) with hb
    have hz : wSqInt (demeanPath g - b • demeanPath f) = 0 := by
      rw [spr_wSqInt_sub_smul, spr_cross_comm (demeanPath g)]
      have e : wSqInt (demeanPath g) - 2 * b * spr_cross (demeanPath f) (demeanPath g) +
          b ^ 2 * wSqInt (demeanPath f) = (wSqInt (demeanPath f) * wSqInt (demeanPath g) -
            spr_cross (demeanPath f) (demeanPath g) ^ 2) / wSqInt (demeanPath f) := by
        rw [eq_div_iff hApos.ne', hb]
        field_simp
        ring
      rw [e, hg, zero_div]
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        pathExt g r - wInt g - b * (pathExt f r - wInt f) = 0 := by
      intro r hr
      have := wiener_eq_zero_of_integral_sq (continuous_pathExt _) hz hr
      rwa [pathExt_sub, pathExt_smul, pathExt_demeanPath, pathExt_demeanPath] at this
    have k0 := hpt 0 ⟨le_rfl, zero_le_one⟩
    have k1 := hpt 1 ⟨zero_le_one, le_rfl⟩
    have kh := hpt (1 / 2) ⟨by norm_num, by norm_num⟩
    have e0f := pathExt_coe f 0
    have e0g := pathExt_coe g 0
    have e1f := pathExt_coe f 1
    have e1g := pathExt_coe g 1
    have ehf := pathExt_coe f ⟨1 / 2, by norm_num, by norm_num⟩
    have ehg := pathExt_coe g ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at e0f e0g e1f e1g ehf ehg
    rw [e0f, e0g, hf0, hg0'] at k0
    rw [e1f, e1g] at k1
    rw [ehf, ehg] at kh
    have hg1 : g 1 = b * f 1 := by linarith
    have hgh : g ⟨1 / 2, by norm_num, by norm_num⟩ = b * f ⟨1 / 2, by norm_num, by norm_num⟩ := by
      linarith
    rw [hgh, hg1]
    field_simp
    ring
  · left
    exact hg0'

/-! ### Continuity of the moment functions -/

/-- `A` is continuous. -/
theorem spr_continuous_A : Continuous spr_A := by unfold spr_A; fun_prop

/-- `B` is continuous. -/
theorem spr_continuous_B : Continuous spr_B := by unfold spr_B; fun_prop

/-- `C` is continuous. -/
theorem spr_continuous_C : Continuous spr_C := by unfold spr_C; fun_prop

/-- The correlation function is continuous where `A, B > 0`. -/
theorem spr_rhoFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hA : 0 < spr_A m) (hB : 0 < spr_B m) :
    ContinuousAt spr_rhoFn m :=
  spr_continuous_C.continuousAt.div (spr_continuous_A.sqrt.mul spr_continuous_B.sqrt).continuousAt
    (mul_ne_zero (Real.sqrt_pos.2 hA).ne' (Real.sqrt_pos.2 hB).ne')

/-- The slope function is continuous where `B ≠ 0`. -/
theorem spr_betaFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hB : spr_B m ≠ 0) :
    ContinuousAt spr_betaFn m :=
  spr_continuous_C.continuousAt.div spr_continuous_B.continuousAt hB

/-- The t-ratio function is continuous where `B ≠ 0` and the residual moment is positive. -/
theorem spr_tFn_continuousAt {m : ℝ × ℝ × ℝ × ℝ × ℝ} (hB : spr_B m ≠ 0)
    (hQ : 0 < spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) :
    ContinuousAt spr_tFn m := by
  have hβ := spr_betaFn_continuousAt hB
  exact (hβ.mul spr_continuous_B.sqrt.continuousAt).div
    ((spr_continuous_A.continuousAt.sub ((continuousAt_const.mul hβ).mul
      spr_continuous_C.continuousAt)).add ((hβ.pow 2).mul spr_continuous_B.continuousAt)).sqrt
    (Real.sqrt_pos.2 hQ).ne'

/-- The correlation function is measurable. -/
theorem spr_measurable_rhoFn : Measurable spr_rhoFn :=
  spr_continuous_C.measurable.div (spr_continuous_A.measurable.sqrt.mul
    spr_continuous_B.measurable.sqrt)

/-- The slope function is measurable. -/
theorem spr_measurable_betaFn : Measurable spr_betaFn :=
  spr_continuous_C.measurable.div spr_continuous_B.measurable

/-- The t-ratio function is measurable. -/
theorem spr_measurable_tFn : Measurable spr_tFn := by
  have hβ := spr_measurable_betaFn
  exact (hβ.mul spr_continuous_B.measurable.sqrt).div
    ((spr_continuous_A.measurable.sub ((measurable_const.mul hβ).mul
      spr_continuous_C.measurable)).add ((hβ.pow_const 2).mul spr_continuous_B.measurable)).sqrt

/-! ### The spurious regression limits -/

/-- Hansen, p. 574: for independent random walks `Y_t`, `X_t` ((16.10)–(16.11)), the sample
correlation `ρ̂ →d ∫W₁*W₂*/((∫W₁*²)^{1/2}(∫W₂*²)^{1/2})`, a non-degenerate random variable. -/
theorem spr_rho_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => spr_rho n (fun k => ∑ i ∈ range k, e₁ i ω)
      (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_rhoLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_rhoFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_rho_eq n _ _).symm)
      (ae_of_all _ fun p => spr_rhoLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_) (measure_union_null
      (spr_null_fst wienerMeasure_wSqInt_demeanPath_eq_zero)
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hcon
    simp only [not_or] at hcon
    refine hp (spr_rhoFn_continuousAt ?_ ?_)
    · rw [spr_A_pathMom]
      exact lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hcon.1)
    · rw [spr_B_pathMom]
      exact lt_of_le_of_ne (spr_wSqInt_nonneg _) (Ne.symm hcon.2)

/-- Hansen, p. 575: the least squares slope of `Y_t` on `X_t` (with intercept)
`β̂ →d ∫W₁*W₂*/∫W₂*²`: it does not converge in probability. -/
theorem spr_beta_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => spr_beta n (fun k => ∑ i ∈ range k, e₁ i ω)
      (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_betaLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_betaFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_beta_eq n _ _).symm)
      (ae_of_all _ fun p => spr_betaLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_)
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_ofPred_eq]
    by_contra hcon
    exact hp (spr_betaFn_continuousAt (by rw [spr_B_pathMom]; exact hcon))

/-- Hansen, p. 575: the classical t-ratio for `β = 0` satisfies
`n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`, `b = ∫W₁*W₂*/∫W₂*²`; the
discontinuity set of the moment map is null by `∫W₂*² > 0` a.s. and strict Cauchy–Schwarz
(`spr_cs_null`). -/
theorem spr_t_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * spr_t n
      (fun k => ∑ i ∈ range k, e₁ i ω) (fun k => ∑ i ∈ range k, e₂ i ω))
      atTop (fun p => spr_tLim p.1 p.2) (fun _ => P) (wienerMeasure.prod wienerMeasure) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := spr_moments_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind
  have h := theorem_6_7 hM spr_measurable_tFn ?_
  · exact h.congr (fun n => ae_of_all _ fun ω => (spr_t_eq n _ _).symm)
      (ae_of_all _ fun p => spr_tLim_eq p.1 p.2)
  · refine measure_mono_null (fun p hp => ?_) (measure_union_null
      (spr_null_snd wienerMeasure_wSqInt_demeanPath_eq_zero) spr_cs_null)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hB, hD⟩ := hcon
    set m := spr_pathMom p.1 p.2 with hm
    have hB' : spr_B m ≠ 0 := by rw [hm, spr_B_pathMom]; exact hB
    have hQ : spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m =
        wSqInt (demeanPath p.1 - spr_betaFn m • demeanPath p.2) := by
      rw [spr_wSqInt_sub_smul, hm, spr_A_pathMom, spr_B_pathMom, spr_C_pathMom]
    have hQB : (spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m) *
        spr_B m = spr_A m * spr_B m - spr_C m ^ 2 := by
      unfold spr_betaFn
      field_simp
      ring
    have hQ0 : spr_A m - 2 * spr_betaFn m * spr_C m + spr_betaFn m ^ 2 * spr_B m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hQB
      exact hD hQB.symm
    exact hp (spr_tFn_continuousAt hB' (lt_of_le_of_ne (hQ ▸ spr_wSqInt_nonneg _) (Ne.symm hQ0)))

/-! ### (16.12)–(16.13) -/

omit mΩ in
/-- Hansen, (16.12), p. 575: in the regression `Y_t = α + βX_t + ξ_t` of the independent
walks the true values are `α = β = 0`, so the error `ξ_t = Y_t` is the random walk itself. -/
theorem eq_16_12 (Y X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    Y t ω - (0 + 0 * X t ω) = Y t ω := by
  ring

omit mΩ in
/-- Hansen, (16.13), p. 576: with the lagged dependent variable,
`Y_t = α + βX_t + δY_{t−1} + e_t` holds with `α = β = 0`, `δ = 1` and error `e_t = ΔY_t`, the
innovation of the walk (16.10). -/
theorem eq_16_13 {e₁ : ℕ → Ω → ℝ} (Y X : ℕ → Ω → ℝ) (hY : ∀ t ω, Y (t + 1) ω = Y t ω + e₁ t ω)
    (t : ℕ) (ω : Ω) : Y (t + 1) ω - (0 + 0 * X (t + 1) ω + 1 * Y t ω) = e₁ t ω := by
  rw [hY t ω]
  ring

/-! ### A Gaussian instance -/

/-- Two independent copies of `⊗_{t ∈ ℕ} N(0,1)`. -/
noncomputable abbrev spr_Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := ins16_P.prod ins16_P

/-- The coordinates of the first copy are `N(0,1)`. -/
theorem spr_map_fst (k : ℕ) :
    spr_Q.map (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) = gaussianReal 0 1 := by
  rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) = (fun x : ℕ → ℝ => x k) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod]
  simp [Measure.infinitePi_map_eval]

/-- The coordinates of the second copy are `N(0,1)`. -/
theorem spr_map_snd (k : ℕ) :
    spr_Q.map (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) = gaussianReal 0 1 := by
  rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) = (fun x : ℕ → ℝ => x k) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod]
  simp [Measure.infinitePi_map_eval]

/-- The first copy's coordinates are i.i.d. under `spr_Q`. -/
theorem spr_randomSample_fst :
    RandomSample spr_Q (fun (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) := by
  have hm : ∀ k, Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, ?_, fun k => ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by
    rw [spr_map_fst, spr_map_fst]⟩⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k => (hm k).aemeasurable]
  simp only [spr_map_fst]
  rw [show (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.1 k) = Prod.fst from rfl,
    Measure.map_fst_prod]
  simp

/-- The second copy's coordinates are i.i.d. under `spr_Q`. -/
theorem spr_randomSample_snd :
    RandomSample spr_Q (fun (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) := by
  have hm : ∀ k, Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k := fun k =>
    (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, ?_, fun k => ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by
    rw [spr_map_snd, spr_map_snd]⟩⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k => (hm k).aemeasurable]
  simp only [spr_map_snd]
  rw [show (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.2 k) = Prod.snd from rfl,
    Measure.map_snd_prod]
  simp

/-- Moments of a standard Gaussian coordinate: `ω_k ∈ L²`, mean `0`, second moment `1`. -/
theorem spr_gauss_moments {X : (ℕ → ℝ) × (ℕ → ℝ) → ℝ} (hX : Measurable X)
    (hmap : spr_Q.map X = gaussianReal 0 1) :
    MemLp X 2 spr_Q ∧ ∫ ω, X ω ∂spr_Q = 0 ∧ ∫ ω, X ω ^ 2 ∂spr_Q = 1 := by
  refine ⟨(memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving
    ⟨hX, hmap⟩, ?_, ?_⟩
  · have e : ∫ ω, X ω ∂spr_Q = ∫ x, x ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map hX.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)]
    rw [e]
    exact integral_id_gaussianReal
  · have e : ∫ ω, X ω ^ 2 ∂spr_Q = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map hX.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)]
    rw [e, sti_gauss_sq]
    simp

/-- **Non-vacuity of the spurious-regression hypotheses**: two independent i.i.d. standard
Gaussian sequences (`e₁ₜ = ω₁ₜ`, `e₂ₜ = ω₂ₜ` under `spr_Q`) are unit-variance strictly stationary
ergodic martingale difference sequences (natural filtrations) and independent of each other. -/
theorem spr_gaussian_hyps :
    IsMDS spr_Q (pastFiltration _ spr_randomSample_fst.measurable)
        (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      IsStrictlyStationary spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      IsErgodicProc spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 k) ∧
      MemLp (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 0) 2 spr_Q ∧
      ∫ ω, (ω.1 0) ^ 2 ∂spr_Q = 1 ∧
      IsMDS spr_Q (pastFiltration _ spr_randomSample_snd.measurable)
        (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      IsStrictlyStationary spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      IsErgodicProc spr_Q (fun k (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 k) ∧
      MemLp (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 0) 2 spr_Q ∧
      ∫ ω, (ω.2 0) ^ 2 ∂spr_Q = 1 ∧
      IndepFun (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.1 k)
        (fun (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) => ω.2 k) spr_Q := by
  obtain ⟨hL₁, h0₁, h2₁⟩ := spr_gauss_moments (spr_randomSample_fst.measurable 0) (spr_map_fst 0)
  obtain ⟨hL₂, h0₂, h2₂⟩ := spr_gauss_moments (spr_randomSample_snd.measurable 0) (spr_map_snd 0)
  obtain ⟨hst₁, herg₁⟩ := erg_randomSample spr_randomSample_fst
  obtain ⟨hst₂, herg₂⟩ := erg_randomSample spr_randomSample_snd
  refine ⟨mds_of_iid spr_randomSample_fst (hL₁.integrable one_le_two) h0₁, hst₁, herg₁, hL₁, h2₁,
    mds_of_iid spr_randomSample_snd (hL₂.integrable one_le_two) h0₂, hst₂, herg₂, hL₂, h2₂, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

/-- Hansen, p. 575, for two independent i.i.d. standard Gaussian random walks: the t-ratio
satisfies `n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})`. -/
theorem spr_t_tendsto_gaussian [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => (√(n : ℝ))⁻¹ * spr_t n
      (fun k => ∑ i ∈ range k, ω.1 i) (fun k => ∑ i ∈ range k, ω.2 i))
      atTop (fun p => spr_tLim p.1 p.2) (fun _ => spr_Q) (wienerMeasure.prod wienerMeasure) := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hind⟩ := spr_gaussian_hyps
  exact spr_t_tendsto a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 hind

/-! ### Divergence of the t-ratio -/

/-- Hansen, p. 575: "the unnormalized t-ratio diverges in probability". If `n^{−1/2}T_n →d L`
then for every `M`, `Q(L ≠ 0) ≤ liminf_n P(|T_n| > M)` (open-set portmanteau for
`{|z| > δ}` and `δ ↓ 0`); hence `P(|T_n| > M) → 1` for every `M` whenever `L ≠ 0` almost
surely. -/
theorem spr_diverge [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {T : ℕ → Ω → ℝ} {L : Ω' → ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * T n ω) atTop L (fun _ => P) Q)
    (M : ℝ) :
    Q {x | L x ≠ 0} ≤ atTop.liminf fun n => P {ω | M < |T n ω|} := by
  have hδ : ∀ δ : ℝ, 0 < δ → Q {x | δ < |L x|} ≤ atTop.liminf fun n => P {ω | M < |T n ω|} := by
    intro δ hδ
    have hG : IsOpen {z : ℝ | δ < |z|} := isOpen_lt continuous_const continuous_abs
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
    simp only [ProbabilityMeasure.coe_mk] at hp
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hG.measurableSet] at hp
    refine hp.trans (liminf_le_liminf ?_)
    have hev : ∀ᶠ n : ℕ in atTop, M < √(n : ℝ) * δ :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        hδ).eventually_gt_atTop M
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hG.measurableSet]
    refine measure_mono fun ω hω => ?_
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)] at hω
    have := (lt_inv_mul_iff₀ hs).1 hω
    linarith
  have hU : {x | L x ≠ 0} = ⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) < |L x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      exact exists_nat_one_div_lt (abs_pos.2 hx)
    · rintro ⟨k, hk⟩ h0
      rw [h0, abs_zero] at hk
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun k : ℕ => {x | 1 / ((k : ℝ) + 1) < |L x|} := by
    intro i j hij x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    gcongr
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun k => hδ _ (by positivity)

/-- Hansen, p. 575, the divergence of the spurious t-ratio: for every `M`,
`liminf_n P(|T_n| > M)` is at least the `W ⊗ W`-probability that the limit of `n^{−1/2}T` is
non-zero (`spr_diverge` with `spr_t_tendsto`). -/
theorem spr_t_diverge [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ₁ ℱ₂ : Filtration ℕ mΩ}
    {e₁ e₂ : ℕ → Ω → ℝ}
    (h₁ : IsMDS P ℱ₁ e₁) (hs₁ : IsStrictlyStationary P e₁) (hg₁ : IsErgodicProc P e₁)
    (hL₁ : MemLp (e₁ 0) 2 P) (hv₁ : ∫ ω, e₁ 0 ω ^ 2 ∂P = 1)
    (h₂ : IsMDS P ℱ₂ e₂) (hs₂ : IsStrictlyStationary P e₂) (hg₂ : IsErgodicProc P e₂)
    (hL₂ : MemLp (e₂ 0) 2 P) (hv₂ : ∫ ω, e₂ 0 ω ^ 2 ∂P = 1)
    (hind : IndepFun (fun ω k => e₁ k ω) (fun ω k => e₂ k ω) P) (M : ℝ) :
    haveI := isProbabilityMeasure_wienerMeasure
    (wienerMeasure.prod wienerMeasure) {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
        spr_tLim p.1 p.2 ≠ 0} ≤
      atTop.liminf fun n => P {ω | M < |spr_t n (fun k => ∑ i ∈ range k, e₁ i ω)
        (fun k => ∑ i ∈ range k, e₂ i ω)|} := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  exact spr_diverge (spr_t_tendsto h₁ hs₁ hg₁ hL₁ hv₁ h₂ hs₂ hg₂ hL₂ hv₂ hind) M

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vector paths, vector Brownian motion and weak convergence in `C([0,1], ℝ^m)`

Hansen, *Econometrics*, §16.2, pp. 549–551 (Definition 16.1 in the vector case) and the weak
convergence machinery behind the vector functional CLT of Theorem 16.1.

Setting. A path in `C([0,1], ℝ^m)` is represented by its `m` coordinate paths, an element of
`ι → C([0,1], ℝ)` for a finite index type `ι` (`m = card ι`); the product of the uniform metrics
is the uniform metric of `C([0,1], ℝ^m)` up to equivalence of norms on `ℝ^m`, so the two spaces
carry the same topology and Borel sets. The vector analogue of Meyn–Tweedie's `fidiLin` is
`vfcFidi a t c F = Σ_j c_j F_{a_j}(t_j)`, a linear combination of coordinates of the path at
finitely many times.

* Uniqueness: `vfc_ext_of_evalFinset`, `vfc_ext_of_fidi` (a finite measure on `ι → C([0,1], ℝ)`
  is determined by the laws of the linear fidis; cylinder sets and Cramér–Wold).
* Tightness of a product: `vfc_isTight_pi` (coordinatewise tightness implies tightness).
* Prokhorov assembly: `vfc_tendstoInDistribution_of_tight_of_fidi` (tight laws and convergent
  linear fidis give convergence in distribution).
* Vector Brownian motion: `vfcWiener ι` is the product of `card ι` copies of Wiener measure (a
  standard `m`-dimensional Brownian motion `W` with independent coordinates), `vfcLin A` the
  linear map `W ↦ AW`; for `AAᵀ = Σ`, `B = AW` is Hansen's `B = Σ^{1/2}W`, a Brownian motion with
  covariance matrix `Σ` (`vfc_fidi_law`: every linear fidi is centred Gaussian with variance
  `Σ_{j,j'} c_j c_{j'} min(t_j, t_{j'}) Σ_{a_j a_{j'}}`).
* Definition 16.1 (vector): `def_16_1_vec_zero`, `def_16_1_vec_law`, `def_16_1_vec_increment`,
  `def_16_1_vec_unique` (the law of `B` depends on `A` only through `AAᵀ = Σ`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems
open scoped NNReal ENNReal Matrix

variable {ι : Type*}

/-! ### Linear finite-dimensional functionals of vector paths -/

/-- The linear finite-dimensional functional `F ↦ Σ_j c_j F_{a_j}(t_j)` of a vector path
`F : ι → C([0,1], ℝ)`. -/
def vfcFidi {k : ℕ} (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ)
    (F : ι → C(unitInterval, ℝ)) : ℝ :=
  ∑ j, c j * F (a j) (t j)

/-- `vfcFidi a t c` is continuous. -/
theorem vfc_continuous_fidi {k : ℕ} (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ) :
    Continuous (vfcFidi a t c) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_eval_const (t j)).comp (continuous_apply (a j)))

/-- All coordinate evaluations `F ↦ F_i(s)` of a vector path, as one point of `ι × [0,1] → ℝ`. -/
def vfcEval (F : ι → C(unitInterval, ℝ)) : ι × unitInterval → ℝ := fun p => F p.1 p.2

/-- The evaluations at a finite set `J ⊆ ι × [0,1]`. -/
def vfcEvalFinset (J : Finset (ι × unitInterval)) (F : ι → C(unitInterval, ℝ)) : J → ℝ :=
  fun j => F (j : ι × unitInterval).1 (j : ι × unitInterval).2

/-- `vfcEvalFinset J` is continuous. -/
theorem vfc_continuous_evalFinset (J : Finset (ι × unitInterval)) :
    Continuous (vfcEvalFinset (ι := ι) J) :=
  continuous_pi fun _ => (continuous_eval_const _).comp (continuous_apply _)

/-- `vfcEval` is continuous. -/
theorem vfc_continuous_eval : Continuous (vfcEval (ι := ι)) :=
  continuous_pi fun p => (continuous_eval_const p.2).comp (continuous_apply p.1)

/-- The product σ-algebra of `ι → C([0,1], ℝ)` (with the Borel σ-algebra on each factor) is
generated by the coordinate evaluations: it is the pull-back of the product σ-algebra of
`ι × [0,1] → ℝ` under `vfcEval`. -/
theorem vfc_measurableSpace_eq_comap [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] :
    (MeasurableSpace.pi : MeasurableSpace (ι → C(unitInterval, ℝ))) =
      MeasurableSpace.comap (vfcEval (ι := ι)) MeasurableSpace.pi := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    have hC : ‹MeasurableSpace C(unitInterval, ℝ)› =
        MeasurableSpace.comap (fun f : C(unitInterval, ℝ) => (f : unitInterval → ℝ))
          MeasurableSpace.pi := measurableSpace_eq_comap_coe
    change MeasurableSpace.comap (fun F : ι → C(unitInterval, ℝ) => F i)
      ‹MeasurableSpace C(unitInterval, ℝ)› ≤ _
    rw [hC, MeasurableSpace.comap_comp]
    have hg : Measurable fun x : ι × unitInterval → ℝ => fun s : unitInterval => x (i, s) :=
      measurable_pi_iff.mpr fun s => measurable_pi_apply (i, s)
    have e : ((fun f : C(unitInterval, ℝ) => (f : unitInterval → ℝ)) ∘
        fun F : ι → C(unitInterval, ℝ) => F i) =
        (fun x : ι × unitInterval → ℝ => fun s : unitInterval => x (i, s)) ∘ vfcEval := by
      funext F s
      rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · refine Measurable.comap_le ?_
    exact measurable_pi_iff.mpr fun p =>
      (continuous_eval_const p.2).measurable.comp (measurable_pi_apply p.1)

/-- The pull-backs of measurable cylinders of `ι × [0,1] → ℝ`: a π-system generating the
product σ-algebra of `ι → C([0,1], ℝ)`. -/
def vfcCylinders : Set (Set (ι → C(unitInterval, ℝ))) :=
  {s | ∃ T ∈ measurableCylinders (fun _ : ι × unitInterval => ℝ), vfcEval ⁻¹' T = s}

/-- `vfcCylinders` is a π-system. -/
theorem vfc_isPiSystem_cylinders : IsPiSystem (vfcCylinders (ι := ι)) :=
  isPiSystem_measurableCylinders.comap _

/-- `vfcCylinders` generates the product σ-algebra. -/
theorem vfc_measurableSpace_eq_generateFrom [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] :
    (MeasurableSpace.pi : MeasurableSpace (ι → C(unitInterval, ℝ))) =
      MeasurableSpace.generateFrom vfcCylinders := by
  rw [vfc_measurableSpace_eq_comap, ← generateFrom_measurableCylinders,
    MeasurableSpace.comap_generateFrom]
  rfl

/-- Two finite measures on `ι → C([0,1], ℝ)` with the same finite-dimensional distributions
(the laws of `(F_i(s))_{(i,s) ∈ J}` for every finite `J ⊆ ι × [0,1]`) are equal. -/
theorem vfc_ext_of_evalFinset [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {μ ν : Measure (ι → C(unitInterval, ℝ))} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ J : Finset (ι × unitInterval), μ.map (vfcEvalFinset J) = ν.map (vfcEvalFinset J)) :
    μ = ν := by
  have hmeas : ∀ J : Finset (ι × unitInterval), Measurable (vfcEvalFinset (ι := ι) J) :=
    fun J => measurable_pi_iff.mpr fun j =>
      (continuous_eval_const _).measurable.comp (measurable_pi_apply _)
  refine ext_of_generate_finite vfcCylinders vfc_measurableSpace_eq_generateFrom
    vfc_isPiSystem_cylinders ?_ ?_
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨J, B, hB, rfl⟩ := (mem_measurableCylinders T).mp hT
    have e : vfcEval ⁻¹' MeasureTheory.cylinder J B = vfcEvalFinset (ι := ι) J ⁻¹' B := rfl
    rw [e, ← Measure.map_apply (hmeas J) hB, ← Measure.map_apply (hmeas J) hB, h J]
  · have this : (μ.map (vfcEvalFinset ∅)) Set.univ = (ν.map (vfcEvalFinset ∅)) Set.univ := by
      rw [h ∅]
    rwa [Measure.map_apply (hmeas _) MeasurableSet.univ,
      Measure.map_apply (hmeas _) MeasurableSet.univ, Set.preimage_univ] at this

/-- **Uniqueness from the linear finite-dimensional laws** (vector Cramér–Wold): two finite
measures on `ι → C([0,1], ℝ)` under which every `vfcFidi a t c` has the same law are equal. -/
theorem vfc_ext_of_fidi [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {μ ν : Measure (ι → C(unitInterval, ℝ))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ),
      μ.map (vfcFidi a t c) = ν.map (vfcFidi a t c)) : μ = ν := by
  classical
  refine vfc_ext_of_evalFinset fun J => ?_
  have hmeas : Measurable (vfcEvalFinset (ι := ι) J) := measurable_pi_iff.mpr fun j =>
    (continuous_eval_const _).measurable.comp (measurable_pi_apply _)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hmeas, Measure.map_map L.continuous.measurable hmeas]
  let e := Fintype.equivFin J
  have hL : ⇑L ∘ vfcEvalFinset J = vfcFidi (fun i => ((e.symm i : J) : ι × unitInterval).1)
      (fun i => ((e.symm i : J) : ι × unitInterval).2)
      (fun i => L (fun j => if e.symm i = j then 1 else 0)) := by
    funext F
    have hpi := (L : (J → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ (vfcEvalFinset J F)
    simp only [ContinuousLinearMap.coe_coe] at hpi
    rw [Function.comp_apply, hpi, vfcFidi, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    rfl
  rw [hL, h]

/-! ### Tightness in a finite product -/

/-- **Tightness of a finite product**: a set of measures on `ι → X` is tight if, for each `i`,
the set of its `i`-th marginals is tight. -/
theorem vfc_isTight_pi [Finite ι] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {S : Set (Measure (ι → X))}
    (h : ∀ i, IsTightMeasureSet ((fun μ : Measure (ι → X) => μ.map fun F => F i) '' S)) :
    IsTightMeasureSet S := by
  classical
  have := Fintype.ofFinite ι
  simp_rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  intro ε hε
  have hε' : 0 < ε / (Fintype.card ι : ℝ≥0∞) :=
    ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  choose K hK hKS using fun i => h i _ hε'
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK, fun μ hμ => ?_⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, (fun F : ι → X => F i) ⁻¹' (K i)ᶜ := by
    intro F hF
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hF
    obtain ⟨i, hi⟩ := hF
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  calc μ (Set.univ.pi K)ᶜ ≤ μ (⋃ i, (fun F : ι → X => F i) ⁻¹' (K i)ᶜ) := measure_mono hsub
    _ ≤ ∑ i, μ ((fun F : ι → X => F i) ⁻¹' (K i)ᶜ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ε / (Fintype.card ι : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Measure.le_map_apply (measurable_pi_apply i).aemeasurable _).trans ?_
        exact hKS i _ ⟨μ, hμ, rfl⟩
    _ = (Fintype.card ι : ℝ≥0∞) * (ε / (Fintype.card ι : ℝ≥0∞)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ε := ENNReal.mul_div_le

/-! ### Convergence from tightness and linear fidis -/

/-- **Convergence of random vector paths from tightness and the linear fidis** (Billingsley,
Thm 7.1 with Prokhorov's theorem): random elements `X_n` of `ι → C([0,1], ℝ)` with tight laws,
all of whose linear fidis `vfcFidi a t c ∘ X_n` converge in distribution to `vfcFidi a t c ∘ Z`
for a random element `Z` (under `Q'`), converge in distribution to `Z`. -/
theorem vfc_tendstoInDistribution_of_tight_of_fidi [Finite ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {X : ℕ → Ω₀ → ι → C(unitInterval, ℝ)} (hX : ∀ n, AEMeasurable (X n) Q)
    (htight : IsTightMeasureSet (Set.range fun n => Q.map (X n)))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {Z : Ω' → ι → C(unitInterval, ℝ)} (hZ : AEMeasurable Z Q')
    (hfidi : ∀ (k : ℕ) (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ),
      TendstoInDistribution (fun n => vfcFidi a t c ∘ X n) atTop (vfcFidi a t c ∘ Z)
        (fun _ => Q) Q') :
    TendstoInDistribution X atTop Z (fun _ => Q) Q' where
  forall_aemeasurable := hX
  aemeasurable_limit := hZ
  tendsto := by
    set ρ : ℕ → ProbabilityMeasure (ι → C(unitInterval, ℝ)) :=
      fun n => ⟨Q.map (X n), inferInstance⟩ with hρ
    set w : ProbabilityMeasure (ι → C(unitInterval, ℝ)) := ⟨Q'.map Z, inferInstance⟩ with hw
    change Tendsto ρ atTop (𝓝 w)
    have hS : IsTightMeasureSet
        {((μ : ProbabilityMeasure (ι → C(unitInterval, ℝ))) : Measure (ι → C(unitInterval, ℝ))) |
          μ ∈ Set.range ρ} := by
      refine htight.subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    have hK := isCompact_closure_of_isTightMeasureSet hS
    refine hK.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩) fun ν _ hν => ?_
    have hfd : ∀ (k : ℕ) (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ),
        (ν : Measure (ι → C(unitInterval, ℝ))).map (vfcFidi a t c) =
          (Q'.map Z).map (vfcFidi a t c) := by
      intro k a t c
      have hg := ProbabilityMeasure.continuous_map (Ω := ι → C(unitInterval, ℝ)) (Ω' := ℝ)
        (vfc_continuous_fidi a t c)
      have hcl := hν.tendsto_comp (hg.tendsto ν)
      have hlim := (hfidi k a t c).tendsto
      have e : ((fun μ : ProbabilityMeasure (ι → C(unitInterval, ℝ)) =>
          μ.map (vfcFidi a t c)) ∘ ρ) =
          fun n => (⟨Q.map (vfcFidi a t c ∘ X n), inferInstance⟩ : ProbabilityMeasure ℝ) := by
        funext n
        apply Subtype.ext
        change (Q.map (X n)).map (vfcFidi a t c) = Q.map (vfcFidi a t c ∘ X n)
        exact AEMeasurable.map_map_of_aemeasurable
          (vfc_continuous_fidi a t c).measurable.aemeasurable (hX n)
      rw [e] at hcl
      have heq := eq_of_nhds_neBot (hcl.clusterPt.mono hlim)
      have := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) heq
      calc (ν : Measure (ι → C(unitInterval, ℝ))).map (vfcFidi a t c)
          = Q'.map (vfcFidi a t c ∘ Z) := this
        _ = _ := (AEMeasurable.map_map_of_aemeasurable
          (vfc_continuous_fidi a t c).measurable.aemeasurable hZ).symm
    have hνw := vfc_ext_of_fidi (μ := (ν : Measure (ι → C(unitInterval, ℝ)))) (ν := Q'.map Z) hfd
    apply Subtype.ext
    exact hνw

/-! ### Vector Brownian motion -/

/-- The standard `m`-dimensional Wiener measure on `ι → C([0,1], ℝ)`: the product of `card ι`
copies of Meyn–Tweedie's `wienerMeasure` (independent standard Brownian coordinates). -/
noncomputable def vfcWiener (ι : Type*) [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] : Measure (ι → C(unitInterval, ℝ)) :=
  haveI : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  Measure.pi fun _ : ι => wienerMeasure

/-- `vfcWiener ι` is a probability measure. -/
theorem vfc_isProbabilityMeasure_wiener (ι : Type*) [Fintype ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    IsProbabilityMeasure (vfcWiener ι) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  unfold vfcWiener
  infer_instance

/-- The `l`-th coordinate of the vector Wiener measure is Wiener measure. -/
theorem vfc_wiener_map_eval [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (l : ι) :
    (vfcWiener ι).map (fun W => W l) = wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  exact (measurePreserving_eval (fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ)))
    l).map_eq

/-- The linear map `W ↦ AW` on vector paths, `(AW)_i = Σ_l A_{il} W_l`. -/
noncomputable def vfcLin [Fintype ι] (A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) :
    ι → C(unitInterval, ℝ) :=
  fun i => ∑ l, A i l • W l

/-- `vfcLin A` is continuous. -/
theorem vfc_continuous_lin [Fintype ι] (A : Matrix ι ι ℝ) : Continuous (vfcLin A) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => by fun_prop

/-- Pointwise values of `AW`. -/
theorem vfc_lin_apply [Fintype ι] (A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) (i : ι)
    (s : unitInterval) : vfcLin A W i s = ∑ l, A i l * W l s := by
  simp [vfcLin, ContinuousMap.coe_sum, Finset.sum_apply]

/-- The variance `Σ_{j,j'} c_j c_{j'} min(t_j, t_{j'}) Σ_{a_j a_{j'}}` of the linear fidi
`Σ_j c_j B_{a_j}(t_j)` of a Brownian motion with covariance matrix `Σ`. -/
noncomputable def vfcVar {k : ℕ} (a : Fin k → ι) (t : Fin k → unitInterval) (c : Fin k → ℝ)
    (Sig : Matrix ι ι ℝ) : ℝ :=
  ∑ j, ∑ j', c j * c j' * min (t j : ℝ) (t j') * Sig (a j) (a j')

/-- The variance of a linear fidi of Brownian motion is nonnegative (it is the limit of the
partial variances of the Lévy–Ciesielski series). -/
theorem vfc_bmVar_nonneg {k : ℕ} (t : Fin k → unitInterval) (c : Fin k → ℝ) : 0 ≤ bmVar t c :=
  ge_of_tendsto' (tendsto_sum_bmCoeff_sq t c) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A linear fidi of `AW` is a sum over the coordinates `l` of linear fidis of `W_l`. -/
theorem vfc_fidi_lin [Fintype ι] (A : Matrix ι ι ℝ) {k : ℕ} (a : Fin k → ι)
    (t : Fin k → unitInterval) (c : Fin k → ℝ) (W : ι → C(unitInterval, ℝ)) :
    vfcFidi a t c (vfcLin A W) = ∑ l, fidiLin t (fun j => c j * A (a j) l) (W l) := by
  simp only [vfcFidi, vfc_lin_apply, fidiLin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The variances add up: `Σ_l bmVar t (c ⊙ A_{a,l}) = vfcVar a t c (AAᵀ)`. -/
theorem vfc_sum_bmVar [Fintype ι] (A : Matrix ι ι ℝ) {k : ℕ} (a : Fin k → ι)
    (t : Fin k → unitInterval) (c : Fin k → ℝ) :
    ∑ l, bmVar t (fun j => c j * A (a j) l) = vfcVar a t c (A * Aᵀ) := by
  simp only [bmVar, vfcVar, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The variance `vfcVar a t c (AAᵀ)` is nonnegative. -/
theorem vfc_var_nonneg [Fintype ι] (A : Matrix ι ι ℝ) {k : ℕ} (a : Fin k → ι)
    (t : Fin k → unitInterval) (c : Fin k → ℝ) : 0 ≤ vfcVar a t c (A * Aᵀ) := by
  rw [← vfc_sum_bmVar]
  exact Finset.sum_nonneg fun l _ => vfc_bmVar_nonneg t _

/-- **Linear fidis of `B = AW`.** Under the vector Wiener measure, `Σ_j c_j (AW)_{a_j}(t_j)` is
centred Gaussian with variance `Σ_{j,j'} c_j c_{j'} min(t_j, t_{j'}) (AAᵀ)_{a_j a_{j'}}`: it is a
sum of independent centred Gaussians, one for each coordinate of `W`. -/
theorem vfc_fidi_law [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (A : Matrix ι ι ℝ) {k : ℕ} (a : Fin k → ι)
    (t : Fin k → unitInterval) (c : Fin k → ℝ) :
    (vfcWiener ι).map (fun W => vfcFidi a t c (vfcLin A W)) =
      gaussianReal 0 (vfcVar a t c (A * Aᵀ)).toNNReal := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have := vfc_isProbabilityMeasure_wiener ι
  set cl : ι → Fin k → ℝ := fun l j => c j * A (a j) l with hcl
  have hfun : (fun W => vfcFidi a t c (vfcLin A W)) =
      fun W : ι → C(unitInterval, ℝ) => ∑ l, fidiLin t (cl l) (W l) := by
    funext W
    exact vfc_fidi_lin A a t c W
  have hind : iIndepFun (fun l (W : ι → C(unitInterval, ℝ)) => fidiLin t (cl l) (W l))
      (vfcWiener ι) :=
    iIndepFun_pi (X := fun l => fidiLin t (cl l)) fun l =>
      (measurable_fidiLin t (cl l)).aemeasurable
  have hmX : ∀ l, AEMeasurable (fun W : ι → C(unitInterval, ℝ) => fidiLin t (cl l) (W l))
      (vfcWiener ι) := fun l =>
    ((measurable_fidiLin t (cl l)).comp (measurable_pi_apply l)).aemeasurable
  have hlaw : ∀ l, (vfcWiener ι).map (fun W : ι → C(unitInterval, ℝ) => fidiLin t (cl l) (W l))
      = gaussianReal 0 (bmVar t (cl l)).toNNReal := by
    intro l
    have e : (fun W : ι → C(unitInterval, ℝ) => fidiLin t (cl l) (W l)) =
        fidiLin t (cl l) ∘ fun W => W l := rfl
    rw [e, ← Measure.map_map (measurable_fidiLin t (cl l)) (measurable_pi_apply l),
      vfc_wiener_map_eval, wienerMeasure_fidiLin]
    rfl
  rw [hfun]
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [iIndepFun.charFun_map_fun_sum_eq_prod hmX hind]
  simp only [Finset.prod_apply, hlaw, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  have hv : ∀ l, ((bmVar t (cl l)).toNNReal : ℝ) = bmVar t (cl l) := fun l =>
    Real.coe_toNNReal _ (vfc_bmVar_nonneg t _)
  have hV : ((vfcVar a t c (A * Aᵀ)).toNNReal : ℝ) = ∑ l, bmVar t (cl l) := by
    rw [Real.coe_toNNReal _ (vfc_var_nonneg A a t c), ← vfc_sum_bmVar]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv, hV]
  push_cast
  rw [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]

/-! ### Definition 16.1, vector case -/

/-- Hansen, **Definition 16.1 (1)** (p. 551), vector case: a Brownian motion `B = AW` starts at
zero, `B(0) = 0` almost surely. -/
theorem def_16_1_vec_zero [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (A : Matrix ι ι ℝ) :
    ∀ᵐ W ∂(vfcWiener ι), ∀ i, vfcLin A W i 0 = 0 := by
  have h : ∀ l, ∀ᵐ W ∂(vfcWiener ι), W l 0 = 0 := by
    intro l
    have hm : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0} :=
      measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const
    have h0 : ∀ᵐ f ∂((vfcWiener ι).map fun W => W l), f 0 = 0 := by
      rw [vfc_wiener_map_eval]
      exact Hayashi.UnitRoots.def_9_3_zero
    exact (ae_map_iff (measurable_pi_apply l).aemeasurable hm).mp h0
  filter_upwards [ae_all_iff.mpr h] with W hW i
  rw [vfc_lin_apply]
  simp [hW]

/-- Hansen, **Definition 16.1 (2)** (p. 551), vector case, in Cramér–Wold form: for every
`λ ∈ ℝ^m` and `r ∈ [0,1]`, `λ'B(r) ∼ N(0, r λ'Σλ)` for `B = AW`, `Σ = AAᵀ`; that is,
`B(r) ∼ N(0, rΣ)`. -/
theorem def_16_1_vec_law [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (A : Matrix ι ι ℝ) (lam : ι → ℝ) (r : unitInterval) :
    (vfcWiener ι).map (fun W => ∑ i, lam i * vfcLin A W i r) =
      gaussianReal 0 ((r : ℝ) * ∑ i, ∑ i', lam i * lam i' * (A * Aᵀ) i i').toNNReal := by
  classical
  let e := Fintype.equivFin ι
  have h := vfc_fidi_law A (fun j => e.symm j) (fun _ => r) (fun j => lam (e.symm j))
  have hf : (fun W => vfcFidi (fun j => e.symm j) (fun _ => r) (fun j => lam (e.symm j))
      (vfcLin A W)) = fun W => ∑ i, lam i * vfcLin A W i r := by
    funext W
    simp only [vfcFidi]
    exact e.symm.sum_comp (fun i => lam i * vfcLin A W i r)
  rw [hf] at h
  rw [h]
  congr 2
  simp only [vfcVar, min_self]
  rw [Finset.mul_sum, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- Hansen, **Definition 16.1 (3)** (p. 551), vector case, the increment law: for `r₁ ≤ r₂`,
`λ'(B(r₂) − B(r₁)) ∼ N(0, (r₂ − r₁) λ'Σλ)`. -/
theorem def_16_1_vec_increment [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (A : Matrix ι ι ℝ) (lam : ι → ℝ) {r₁ r₂ : unitInterval}
    (h12 : (r₁ : ℝ) ≤ r₂) :
    (vfcWiener ι).map (fun W => ∑ i, lam i * (vfcLin A W i r₂ - vfcLin A W i r₁)) =
      gaussianReal 0 (((r₂ : ℝ) - r₁) * ∑ i, ∑ i', lam i * lam i' * (A * Aᵀ) i i').toNNReal := by
  classical
  let e := Fintype.equivFin ι
  have h := vfc_fidi_law A (fun j : Fin (Fintype.card ι + Fintype.card ι) =>
      e.symm (Fin.addCases id id j))
    (Fin.addCases (fun _ => r₂) (fun _ => r₁))
    (Fin.addCases (fun j => lam (e.symm j)) (fun j => -lam (e.symm j)))
  have hf : (fun W => vfcFidi (fun j : Fin (Fintype.card ι + Fintype.card ι) =>
      e.symm (Fin.addCases id id j)) (Fin.addCases (fun _ => r₂) (fun _ => r₁))
      (Fin.addCases (fun j => lam (e.symm j)) (fun j => -lam (e.symm j))) (vfcLin A W)) =
      fun W => ∑ i, lam i * (vfcLin A W i r₂ - vfcLin A W i r₁) := by
    funext W
    simp only [vfcFidi, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, id]
    rw [← e.symm.sum_comp (fun i => lam i * (vfcLin A W i r₂ - vfcLin A W i r₁)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hf] at h
  rw [h]
  congr 2
  simp only [vfcVar, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, id,
    min_self, min_eq_right h12, min_eq_left h12]
  rw [Finset.mul_sum, ← e.symm.sum_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← e.symm.sum_comp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- Hansen, Definition 16.1 (p. 551): the law of `B = AW` depends on `A` only through the
covariance matrix `Σ = AAᵀ`; in particular every `A` with `AAᵀ = Σ` (such as `Σ^{1/2}`) gives the
same Brownian motion with covariance matrix `Σ`. -/
theorem def_16_1_vec_unique [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {A A' : Matrix ι ι ℝ} (h : A * Aᵀ = A' * A'ᵀ) :
    (vfcWiener ι).map (vfcLin A) = (vfcWiener ι).map (vfcLin A') := by
  have := vfc_isProbabilityMeasure_wiener ι
  refine vfc_ext_of_fidi fun k a t c => ?_
  rw [Measure.map_map (vfc_continuous_fidi a t c).measurable (vfc_continuous_lin A).measurable,
    Measure.map_map (vfc_continuous_fidi a t c).measurable (vfc_continuous_lin A').measurable]
  exact (vfc_fidi_law A a t c).trans (h ▸ (vfc_fidi_law A' a t c).symm)

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The vector functional CLT

Hansen, *Econometrics*, §16.2, Theorem 16.1 (p. 551), and §16.4, Theorem 16.3 (p. 554), for a
vector process `e_t ∈ ℝ^m`: the partial-sum process `S_n(r) = n^{−1/2} S_{⌊nr⌋}` converges in
distribution in `C([0,1], ℝ^m)` to a Brownian motion `B = Σ^{1/2}W` with covariance matrix
`Σ = E e_t e_t'`.

Setting. The vector partial-sum process is the vector of polygonal coordinate paths
`(polygonal n (S^{(a)}/√n))_a` in `ι → C([0,1], ℝ)` (`VectorPaths`). The limit is `vfcLin A`
under the vector Wiener measure `vfcWiener ι`, for any matrix `A` with `AAᵀ = Σ` (Hansen's
`Σ^{1/2}`; the law does not depend on the choice, `def_16_1_vec_unique`).

Proof (Billingsley's method): the laws are tight because each coordinate is tight (Meyn–Tweedie's
`isTightMeasureSet_martingale_polygonal` for the scalar martingale `S^{(a)}`) and tightness in a
finite product is coordinatewise (`vfc_isTight_pi`); the linear fidis
`Σ_j c_j S_n^{(a_j)}(t_j)` converge to `N(0, Σ_{j,j'} c_j c_{j'} min(t_j, t_{j'}) Σ_{a_j a_{j'}})`
by Meyn–Tweedie's martingale-array CLT (`martingale_array_clt`) applied to
`X_{n,k} = n^{−1/2} Σ_j c_j 1{k < ⌊n t_j⌋} e_k^{(a_j)}` (the conditional variance condition is
the ergodic theorem for the products `e_k^{(a)} e_k^{(b)}`, F5's `ergthm_comp`); this is the law of
the same fidi of `AW` (`vfc_fidi_law`); and Prokhorov's theorem identifies the limit
(`vfc_tendstoInDistribution_of_tight_of_fidi`). Hansen proves Theorem 16.1 via asymptotic
equicontinuity (p. 592); the route here is the standard tightness argument.

* `vfc_fidi_clt` (fidis of the step process), `vfc_max_small` (the largest normalised increment
  is negligible), `theorem_16_1_vec` (Theorem 16.1, vector), `theorem_16_1_vec_initial` (any
  initial value `Y_0`, p. 551).
* `theorem_16_3_vec`: Theorem 16.3 for `ΔY_t = Θ(L)e_t` with one-summable matrix coefficients:
  `n^{−1/2}Y_{⌊nr⌋} ⇒ Θ(1)B`, a Brownian motion with covariance `Ω = Θ(1)ΣΘ(1)'`, from the vector
  Beveridge–Nelson decomposition (`theorem_16_2_vec`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The covariance matrix `Σ = E e_0 e_0'` of a vector process. -/
noncomputable def vfcCov (P : Measure Ω) (e : ℕ → Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun a b => ∫ ω, e 0 ω a * e 0 ω b ∂P

/-- The vector partial-sum process `S_n(r)`, coordinatewise the polygonal path through
`(k/n, n^{−1/2} Σ_{i<k} e_i)`. -/
noncomputable def vfcPsp (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → C(unitInterval, ℝ) :=
  fun a => polygonal n (fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ))

/-- The coordinates of a vector martingale difference sequence are measurable. -/
theorem vfc_measurable_of_mds {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (k : ℕ) : Measurable (e k) :=
  measurable_pi_iff.mpr fun a => ((hmds a).1 k).measurable.mono (ℱ.le (k + 1)) le_rfl

/-- The vector partial-sum process is measurable. -/
theorem vfc_measurable_psp [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (n : ℕ) : Measurable (vfcPsp e n) :=
  measurable_pi_iff.mpr fun a => measurable_polygonal_comp (fun _ =>
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).div_const _) n

/-- The ergodic theorem along a stationary ergodic vector process, in the form
`(1/n) Σ_{k<n} f(e_k) → E f(e_0)` almost surely (F5's `ergthm_comp`). -/
theorem vfc_avg [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hint : Integrable (fun ω => f (e 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ k ∈ range n, f (e k ω)) / n) atTop
      (𝓝 (∫ ω, f (e 0 ω) ∂P)) := by
  filter_upwards [(ergthm_comp he hst herg hf hint).1] with ω hω
  refine hω.congr fun n => ?_
  simp [sampleMean, div_eq_inv_mul]

/-- The coordinates of a stationary vector process are identically distributed. -/
theorem vfc_identDistrib_coord [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (k : ℕ) (a : ι) :
    IdentDistrib (fun ω => e k ω a) (fun ω => e 0 ω a) P P :=
  (stat_identDistrib he hst k).comp (measurable_pi_apply a)

/-- **The largest normalised increment is negligible**: almost surely, for every `ε > 0`,
eventually `|e_k^{(b)}| ≤ ε √n` for all coordinates `b` and all `k ≤ n`. -/
theorem vfc_max_small [Finite ι] [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ b, ∀ k ≤ n, |e k ω b| ≤ ε * √(n : ℝ) := by
  have h : ∀ b, ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, e k ω b ^ 2 ≤ ε * n := by
    intro b
    refine ae_eventually_sq_le_of_tendsto (σ2 := ∫ ω, e 0 ω b ^ 2 ∂P) ?_
    exact vfc_avg he hst herg (f := fun x => x b ^ 2) ((measurable_pi_apply b).pow_const 2)
      (hL b).integrable_sq
  filter_upwards [ae_all_iff.mpr h] with ω hω ε hε
  filter_upwards [eventually_all.mpr fun b => hω b (ε ^ 2) (by positivity)] with n hn b k hk
  have h1 := Real.abs_le_sqrt (hn b k hk)
  rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le] at h1

/-- `1{k < ⌊n x⌋} · 1{k < ⌊n y⌋} = 1{k < ⌊n min(x, y)⌋}`. -/
theorem vfc_ite_mul_ite (n k : ℕ) (x y : ℝ) :
    ((if k < ⌊(n : ℝ) * x⌋₊ then (1 : ℝ) else 0) * if k < ⌊(n : ℝ) * y⌋₊ then 1 else 0) =
      if k < ⌊(n : ℝ) * min x y⌋₊ then 1 else 0 := by
  have hmin : ⌊(n : ℝ) * min x y⌋₊ = min ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    exact Monotone.map_min Nat.floor_mono
  rw [hmin]
  by_cases h1 : k < ⌊(n : ℝ) * x⌋₊ <;> by_cases h2 : k < ⌊(n : ℝ) * y⌋₊ <;>
    simp [h1, h2, lt_min_iff]

/-! ### The finite-dimensional CLT -/

/-- **Fidi CLT for the vector partial sums** (the finite-dimensional part of Theorem 16.1): for a
strictly stationary ergodic vector martingale difference sequence with finite second moments,
`n^{−1/2} Σ_j c_j S^{(a_j)}_{⌊n t_j⌋}` converges in distribution to `Σ_j c_j B_{a_j}(t_j)` with
`B = AW`, `AAᵀ = Σ = E e_0 e_0'`. -/
theorem vfc_fidi_clt [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e)
    {K : ℕ} (a : Fin K → ι) (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)) atTop
      (fun W => vfcFidi a t c (vfcLin A W)) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  set β : ℕ → ℕ → Fin K → ℝ := fun i k j =>
    (√(i : ℝ))⁻¹ * (c j * if k < ⌊(i : ℝ) * t j⌋₊ then 1 else 0) with hβ
  set X : ℕ → ℕ → Ω → ℝ := fun i k ω => ∑ j, β i k j * e k ω (a j) with hX
  have hXm : ∀ i k, StronglyMeasurable[ℱ (k + 1)] (X i k) := fun i k =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => ((hmds (a j)).1 k).const_mul _
  have hXL : ∀ i k, MemLp (X i k) 2 P := by
    intro i k
    have h := memLp_finsetSum' (s := Finset.univ) (f := fun j ω => β i k j * e k ω (a j))
      fun j _ => (hLk k (a j)).const_mul (β i k j)
    convert h using 1
    funext ω
    simp [hX, Finset.sum_apply]
  have hX0 : ∀ i k, P[X i k | ℱ k] =ᵐ[P] 0 := by
    intro i k
    have e1 : X i k = ∑ j, β i k j • (fun ω => e k ω (a j)) := by
      funext ω
      simp [hX, Finset.sum_apply, smul_eq_mul]
    rw [e1]
    refine (condExp_finsetSum (fun j _ => ((hLk k (a j)).integrable one_le_two).smul _)
      _).trans ?_
    have h0 : ∀ j, P[β i k j • (fun ω => e k ω (a j)) | ℱ k] =ᵐ[P] 0 := fun j =>
      (condExp_smul _ _ _).trans (((hmds (a j)).2.2 k).mono fun ω h => by simp [h])
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    simp [Finset.sum_apply, hω]
  -- the limit law
  set σ2 := vfcVar a t c (A * Aᵀ) with hσ2
  have hZ : HasLaw (fun W => vfcFidi a t c (vfcLin A W)) (gaussianReal 0 σ2.toNNReal)
      (vfcWiener ι) :=
    ⟨((vfc_continuous_fidi a t c).comp (vfc_continuous_lin A)).measurable.aemeasurable,
      vfc_fidi_law A a t c⟩
  -- the conditional variance condition
  have hprod : ∀ b b' : ι, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, e k ω b * e k ω b') / n) atTop (𝓝 (vfcCov P e b b')) := fun b b' =>
    vfc_avg he hst herg (f := fun x => x b * x b')
      ((measurable_pi_apply b).mul (measurable_pi_apply b'))
      ((hL b).integrable_mul (hL b'))
  have hsq : ∀ i ω, ∑ k ∈ range i, X i k ω ^ 2 = ∑ j, ∑ j', c j * c j' *
      ((∑ k ∈ range ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊, e k ω (a j) * e k ω (a j')) / i) := by
    intro i ω
    have hsi : (√(i : ℝ))⁻¹ ^ 2 = (i : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle : ∀ j j', ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ ≤ i := fun j j' =>
      floor_natCast_mul_le i (min (t j) (t j'))
    simp only [hX, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← sum_range_ite_lt (fun k => e k ω (a j) * e k ω (a j')) (hle j j'), Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsi2 : (√(i : ℝ))⁻¹ * (√(i : ℝ))⁻¹ = (i : ℝ)⁻¹ := by
      rw [← sq, hsi]
    simp only [hβ]
    rw [show (if k < ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ then e k ω (a j) * e k ω (a j') else 0) =
        (if k < ⌊(i : ℝ) * min (t j : ℝ) (t j')⌋₊ then (1 : ℝ) else 0) *
          (e k ω (a j) * e k ω (a j')) by split_ifs <;> simp,
      ← vfc_ite_mul_ite, div_eq_mul_inv, ← hsi2]
    ring
  have hvar : ∀ᵐ ω ∂P, Tendsto (fun i => ∑ k ∈ range i, X i k ω ^ 2) atTop (𝓝 σ2) := by
    filter_upwards [ae_all_iff.mpr fun b => ae_all_iff.mpr (hprod b)] with ω hω
    simp only [hsq]
    rw [hσ2, hA]
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun j' _ => ?_
    have h := tendsto_sum_floor_div (hω (a j) (a j'))
      (le_min (t j).2.1 (t j').2.1 : (0 : ℝ) ≤ min (t j : ℝ) (t j'))
    have h2 := h.const_mul (c j * c j')
    convert h2 using 2
    simp only [vfcCov]
    ring
  -- the Lindeberg-type condition
  have hmax : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ i in atTop, ∀ k < i, |X i k ω| ≤ ε := by
    filter_upwards [vfc_max_small he hst herg hL] with ω hω ε hε
    set C := ∑ j, |c j| + 1 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [hω (ε / C) (by positivity), eventually_gt_atTop 0] with i hi hi0 k hk
    have hs : 0 < √(i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi0)
    calc |X i k ω| ≤ ∑ j, |β i k j * e k ω (a j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (√(i : ℝ))⁻¹ * |c j| * (ε / C * √(i : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (hi (a j) k hk.le) (abs_nonneg _) (by positivity)
          simp only [hβ, abs_mul, abs_inv, abs_of_pos hs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs <;> simp
      _ = ε / C * ∑ j, |c j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
          exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  -- bounded variances
  set Cb := (K : ℝ) * ∑ j, c j ^ 2 * ∫ ω, e 0 ω (a j) ^ 2 ∂P with hCb
  have hbdd : ∀ i, ∑ k ∈ range i, ∫ ω, X i k ω ^ 2 ∂P ≤ Cb := by
    intro i
    have hpt : ∀ k ω, X i k ω ^ 2 ≤ (K : ℝ) * ∑ j, (i : ℝ)⁻¹ * (c j ^ 2 * e k ω (a j) ^ 2) := by
      intro k ω
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      have hsi : (√(i : ℝ))⁻¹ ^ 2 = (i : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hb : β i k j ^ 2 ≤ (i : ℝ)⁻¹ * c j ^ 2 := by
        simp only [hβ, mul_pow, hsi]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg i))
        split_ifs <;> simp [sq_nonneg]
      rw [mul_pow]
      calc β i k j ^ 2 * e k ω (a j) ^ 2 ≤ (i : ℝ)⁻¹ * c j ^ 2 * e k ω (a j) ^ 2 :=
            mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = _ := by ring
    have hint : ∀ k j, Integrable (fun ω => e k ω (a j) ^ 2) P := fun k j =>
      (hLk k (a j)).integrable_sq
    have hik : ∀ k, ∫ ω, X i k ω ^ 2 ∂P ≤
        (K : ℝ) * ∑ j, (i : ℝ)⁻¹ * (c j ^ 2 * ∫ ω, e 0 ω (a j) ^ 2 ∂P) := by
      intro k
      refine (integral_mono (hXL i k).integrable_sq ((integrable_finsetSum _ fun j _ =>
        ((hint k j).const_mul _).const_mul _).const_mul _) (hpt k)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_finsetSum _ fun j _ => ((hint k j).const_mul _).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ∫ ω, e k ω (a j) ^ 2 ∂P = ∫ ω, e 0 ω (a j) ^ 2 ∂P :=
        ((vfc_identDistrib_coord he hst k (a j)).comp (measurable_id.pow_const 2)).integral_eq
      rw [integral_const_mul, integral_const_mul, h2]
    rcases Nat.eq_zero_or_pos i with h0 | hi0
    · subst h0
      simp only [range_zero, sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))
    refine (Finset.sum_le_sum fun k _ => hik k).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul, hCb, ← Finset.mul_sum]
    have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi0.ne'
    rw [← mul_assoc, mul_comm (i : ℝ) K, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h := martingale_array_clt (L := fun i => i) hXm hXL hX0 (vfc_var_nonneg A a t c) hvar
    hmax hbdd hZ
  refine h.congr (fun i => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [hX, hβ]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_range_ite_lt (fun k => e k ω (a j)) (floor_natCast_mul_le i (t j)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-! ### Theorem 16.1, vector case -/

omit mΩ in
/-- The polygonal path at `t` differs from the step value `s ⌊nt⌋` by at most the size of the
next increment, `|s(⌊nt⌋ + 1) − s ⌊nt⌋|`. -/
theorem vfc_abs_polygonal_sub_floor_le (n : ℕ) (s : ℕ → ℝ) (t : unitInterval) :
    |polygonal n s t - s ⌊(n : ℝ) * t⌋₊| ≤ |s (⌊(n : ℝ) * t⌋₊ + 1) - s ⌊(n : ℝ) * t⌋₊| := by
  rw [polygonal_apply_floor, add_sub_cancel_left, abs_mul]
  have hx := natCast_mul_mem_Icc n t
  have h0 : 0 ≤ (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊ := sub_nonneg.2 (Nat.floor_le hx.1)
  have h1 : (n : ℝ) * t - ⌊(n : ℝ) * t⌋₊ ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

omit mΩ in
/-- The linear fidis of the polygonal vector partial-sum process differ from those of the step
process by at most `Σ_j |c_j| |e_{⌊n t_j⌋}^{(a_j)}| / √n`. -/
theorem vfc_fidi_psp_sub_le (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) {K : ℕ} (a : Fin K → ι)
    (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    |vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)| ≤
      ∑ j, |c j| * (|e ⌊(n : ℝ) * t j⌋₊ ω (a j)| / √(n : ℝ)) := by
  have h : vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j) =
      ∑ j, c j * (polygonal n (fun k => (∑ i ∈ range k, e i ω (a j)) / √(n : ℝ)) (t j) -
        (∑ i ∈ range ⌊(n : ℝ) * t j⌋₊, e i ω (a j)) / √(n : ℝ)) := by
    simp only [vfcFidi, vfcPsp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (vfc_abs_polygonal_sub_floor_le n _ (t j)).trans (le_of_eq ?_)
  rw [Finset.sum_range_succ, add_div, add_sub_cancel_left, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The interpolation error of the linear fidis tends to zero almost surely. -/
theorem vfc_fidi_psp_sub_tendsto [Finite ι] [IsProbabilityMeasure P] {e : ℕ → Ω → ι → ℝ}
    (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {K : ℕ} (a : Fin K → ι)
    (t : Fin K → unitInterval) (c : Fin K → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => vfcFidi a t c (vfcPsp e n ω) -
      (√(n : ℝ))⁻¹ * ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j)) atTop (𝓝 0) := by
  filter_upwards [vfc_max_small he hst herg hL] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := ∑ j, |c j| + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / (2 * C)) (by positivity)).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hb, hn0⟩ := hN n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  rw [Real.dist_eq, sub_zero]
  refine (vfc_fidi_psp_sub_le e n ω a t c).trans_lt ?_
  calc ∑ j, |c j| * (|e ⌊(n : ℝ) * t j⌋₊ ω (a j)| / √(n : ℝ))
      ≤ ∑ j, |c j| * (ε / (2 * C)) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ hs]
        exact hb (a j) _ (floor_natCast_mul_le n (t j))
    _ = ε / (2 * C) * ∑ j, |c j| := by rw [← Finset.sum_mul, mul_comm]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (c j)]

/-- Hansen, **Theorem 16.1** (p. 551), vector case: if `(e_t, ℱ_t)` is a strictly stationary and
ergodic vector martingale difference sequence (each coordinate an m.d.s.) with
`Σ = E e_t e_t' < ∞`, then, as a function over `r ∈ [0,1]`, the vector partial-sum process
`S_n(r) = n^{−1/2} S_{⌊nr⌋}` (its polygonal version, `vfcPsp`) converges in distribution in
`C([0,1], ℝ^m)` to `B = AW`, a Brownian motion with covariance matrix `Σ = AAᵀ` (`A = Σ^{1/2}`).
No positive definiteness of `Σ` is needed. -/
theorem theorem_16_1_vec [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (vfcPsp e) atTop (vfcLin A) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  refine vfc_tendstoInDistribution_of_tight_of_fidi
    (fun n => (vfc_measurable_psp he n).aemeasurable) ?_
    (vfc_continuous_lin A).measurable.aemeasurable ?_
  · refine vfc_isTight_pi fun b => ?_
    have hT := isTightMeasureSet_martingale_polygonal (Q := P) (ℱ := ℱ)
      (D := fun k ω => e k ω b) (hmds b).1 (fun k => hLk k b) (hmds b).2.2
      (isUnifSqIntegrable_of_identDistrib ((measurable_pi_apply b).comp (he 0)) (hL b)
        fun k => vfc_identDistrib_coord he hst k b)
    refine hT.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    dsimp only
    rw [Measure.map_map (measurable_pi_apply b) (vfc_measurable_psp he n)]
    congr 1
    funext ω
    simp [vfcPsp, div_eq_inv_mul]
  · intro K a t c
    have h := vfc_fidi_clt hmds hst herg hL hA a t c
    have hm : ∀ n, Measurable fun ω => (√(n : ℝ))⁻¹ *
        ∑ j, c j * ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊, e k ω (a j) := fun n =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
        (Finset.measurable_sum _ fun k _ => (measurable_pi_apply (a j)).comp (he k)))
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ fun n =>
      ((vfc_continuous_fidi a t c).measurable.comp (vfc_measurable_psp he n)).aemeasurable
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (((vfc_continuous_fidi a t c).measurable.comp (vfc_measurable_psp he n)).sub
        (hm n)).aestronglyMeasurable) ?_
    filter_upwards [vfc_fidi_psp_sub_tendsto he hst herg hL a t c] with ω hω
    exact hω

/-- Hansen, p. 551, vector case: for `Y_t = Y_0 + S_t` with any measurable initial value `Y_0`,
`n^{−1/2} Y_{⌊nr⌋} = S_n(r) + o_p(1) ⇒ B`. -/
theorem theorem_16_1_vec_initial [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ι → ℝ} (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e)
    {Y : ℕ → Ω → ι → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) atTop
      (vfcLin A) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hF := theorem_16_1_vec hmds hst herg hL hA
  have hdiff : ∀ n ω, (fun a => polygonal n (fun k => Y k ω a / √(n : ℝ))) - vfcPsp e n ω =
      fun a => polygonal n (fun _ => Y 0 ω a / √(n : ℝ)) := by
    intro n ω
    funext a
    simp only [Pi.sub_apply, vfcPsp]
    rw [← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, hY k ω, Pi.add_apply, Finset.sum_apply]
    ring
  have hYm : ∀ n, Measurable fun ω (a : ι) => polygonal n (fun k => Y k ω a / √(n : ℝ)) := by
    intro n
    refine measurable_pi_iff.mpr fun a => measurable_polygonal_comp (fun k => ?_) n
    have : (fun ω => Y k ω a) = fun ω => Y 0 ω a + ∑ i ∈ range k, e i ω a := by
      funext ω; rw [hY k ω]; simp [Finset.sum_apply]
    refine Measurable.div_const ?_ _
    rw [this]
    exact ((measurable_pi_apply a).comp hY0).add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply a).comp (he i))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun n => (hYm n).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae (fun n => ((hYm n).sub
    (vfc_measurable_psp he n)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply, hdiff]
  rw [tendsto_pi_nhds]
  intro a
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun n => norm_polygonal_le (s := fun _ => Y 0 ω a / √(n : ℝ))
    (M := (√(n : ℝ))⁻¹ * |Y 0 ω a|) fun k _ => le_of_eq ?_) ?_
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
  · simpa using h1.mul_const |Y 0 ω a|

/-! ### Theorem 16.3, vector case -/

omit mΩ in
/-- `polygonal n` commutes with finite sums of sequences. -/
theorem vfc_polygonal_sum {κ : Type*} (s : Finset κ) (n : ℕ) (f : κ → ℕ → ℝ) :
    polygonal n (fun k => ∑ l ∈ s, f l k) = ∑ l ∈ s, polygonal n (f l) := by
  simp only [polygonal, Finset.sum_smul]
  exact Finset.sum_comm

omit mΩ in
/-- `M(AW) = (MA)W`. -/
theorem vfc_lin_mul [Fintype ι] (M A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) :
    vfcLin (M * A) W = vfcLin M (vfcLin A W) := by
  funext i
  ext s
  simp only [vfc_lin_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- A sequence of random vector paths tends to zero in probability (uniform norm) if each
coordinate path does. -/
theorem vfc_tendstoInMeasure_pi [Fintype ι] {f : ℕ → Ω → ι → C(unitInterval, ℝ)}
    (h : ∀ a, TendstoInMeasure P (fun n ω => f n ω a) atTop 0) :
    TendstoInMeasure P f atTop 0 := by
  have h' := fun a => tendstoInMeasure_iff_norm.1 (h a)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hle : ∀ n, P {ω | ε ≤ ‖f n ω - (0 : Ω → ι → C(unitInterval, ℝ)) ω‖} ≤
      ∑ a, P {ω | ε ≤ ‖f n ω a - (0 : Ω → C(unitInterval, ℝ)) ω‖} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    exact absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 hne))
  have hs : Tendsto (fun n => ∑ a, P {ω | ε ≤ ‖f n ω a - (0 : Ω → C(unitInterval, ℝ)) ω‖})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) fun a _ => h' a ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle

/-- Domination for real sequences: if `|f_n| ≤ g_n` and `g_n →p 0` then `f_n →p 0`. -/
theorem vfc_tendstoInMeasure_of_abs_le {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop 0)
    (hfg : ∀ n ω, |f n ω| ≤ g n ω) : TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((hfg n ω).trans (le_abs_self _))

/-- The innovations `e_i = ε_{i+1}`, `i ∈ ℕ`, of a strictly stationary ergodic `ℤ`-indexed vector
process are strictly stationary and ergodic. -/
theorem vfc_shift_stat_erg [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) :
    IsStrictlyStationary P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) ∧
      IsErgodicProc P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) := by
  have hst' := stat_restrict hε hst
  have herg' := erg_restrict herg
  have hφ : Measurable fun x : ℕ → ι → ℝ => x 1 := measurable_pi_apply 1
  have e : (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) =
      fun t ω => (fun x : ℕ → ι → ℝ => x 1) (tshift t (procPath (fun (n : ℕ) => ε n) ω)) := by
    funext i ω
    simp
  rw [e]
  exact ⟨stat_comp_future (fun n => hε n) hst' hφ, erg_comp_future herg' hφ⟩

/-- Hansen, **Theorem 16.3** (p. 554), vector case: let `ΔY_t = Θ(L)e_t` with one-summable
matrix coefficients (Hayashi's condition, `LagOneSummable`; Hansen's (16.1) is implied
coordinatewise, `bns_of_oneSummable`), where `e_t` is a strictly stationary ergodic vector process
with `E e_t e_t' = Σ < ∞` and `(e_t, ℱ_t)` is a vector martingale difference sequence. Then
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` (its polygonal version) converges in distribution in `C([0,1], ℝ^m)`
to `Θ(1)B = Θ(1)AW` with `AAᵀ = Σ`: a Brownian motion with covariance matrix
`Ω = Θ(1)ΣΘ(1)'`. The initial value `Y_0` is arbitrary. The proof is Hansen's: the vector
Beveridge–Nelson decomposition `Y_t = Θ(1)S_t + U_t + V_0` (`theorem_16_2_vec`), Theorem 16.1
(`theorem_16_1_vec`) with the continuous mapping `B ↦ Θ(1)B`, and
`n^{−1/2} max_{t ≤ n} |U_t + V_0| →p 0` coordinatewise (`fclt_remainder`). -/
theorem theorem_16_3_vec [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε)
    (hL : ∀ a, MemLp (fun ω => ε 0 ω a) 2 P) {ℱ : Filtration ℕ mΩ}
    (hmds : ∀ a, IsMDS P ℱ fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω a)
    {Θ : Matrix ι ι (PowerSeries ℝ)} (hΘ : Hayashi.Cointegration.LagOneSummable Θ)
    {A : Matrix ι ι ℝ} (hA : A * Aᵀ = fun a b => ∫ ω, ε 0 ω a * ε 0 ω b ∂P)
    {Y : ℕ → Ω → ι → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω +
      ∑ s ∈ range t, Hayashi.Cointegration.vmaPath Θ ε ((s : ℤ) + 1) ω) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) atTop
      (vfcLin (Hayashi.Cointegration.lagOne Θ * A)) (fun _ => P) (vfcWiener ι) := by
  classical
  have := vfc_isProbabilityMeasure_wiener ι
  set e : ℕ → Ω → ι → ℝ := fun i ω => ε ((i : ℤ) + 1) ω with he_def
  obtain ⟨hste, herge⟩ := vfc_shift_stat_erg hε hst herg
  have hεm : ∀ l t, Measurable fun ω => ε t ω l := fun l t => (measurable_pi_apply l).comp (hε t)
  have hid : ∀ t, IdentDistrib (ε t) (ε 0) P P := stat_identDistrib hε hst
  have hLe : ∀ a, MemLp (fun ω => e 0 ω a) 2 P := fun a =>
    ((hid _).comp (measurable_pi_apply a)).memLp_iff.2 (hL a)
  have hAe : A * Aᵀ = vfcCov P e := by
    rw [hA]
    funext a b
    exact ((hid _).comp ((measurable_pi_apply a).mul (measurable_pi_apply b))).integral_eq.symm
  set M := Hayashi.Cointegration.lagOne Θ with hM
  have hF := (theorem_16_1_vec hmds hste herge hLe hAe).continuous_comp (vfc_continuous_lin M)
  have hG : TendstoInDistribution (fun n ω => vfcLin M (vfcPsp e n ω)) atTop
      (vfcLin (M * A)) (fun _ => P) (vfcWiener ι) :=
    hF.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun W => (vfc_lin_mul M A W).symm)
  -- the Beveridge–Nelson decomposition
  have hBN := NonStationaryTimeSeries.theorem_16_2_vec hε hst
    (fun l => (hL l).integrable one_le_two) hΘ hY
  set U := Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) ε with hU
  set α : ι → ι → ℕ → ℝ := fun a l j =>
    PowerSeries.coeff j (Hayashi.Cointegration.lagBN Θ a l) with hα
  have hUa : ∀ t ω a, U t ω a = ∑ l, asFilt (α a l) (fun s ω => ε s ω l) t ω :=
    fun t ω a => rfl
  have hdiff : ∀ n, (fun ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) -
      (fun ω => vfcLin M (vfcPsp e n ω)) =ᵐ[P]
      fun ω a => polygonal n (fun k => (U k ω a + (Y 0 ω a - U 0 ω a)) / √(n : ℝ)) := by
    intro n
    filter_upwards [hBN] with ω hω
    funext a
    have h1 : vfcLin M (vfcPsp e n ω) a =
        polygonal n (fun k => ∑ l, M a l * ((∑ i ∈ range k, e i ω l) / √(n : ℝ))) := by
      rw [vfc_polygonal_sum]
      simp only [vfcLin, vfcPsp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [polygonal_const_mul]
    rw [Pi.sub_apply, Pi.sub_apply, h1, ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply]
    rw [hω k]
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, he_def]
    rw [show ∑ l, M a l * ((∑ i ∈ range k, ε ((i : ℤ) + 1) ω l) / √(n : ℝ)) =
        (∑ l, M a l * ∑ i ∈ range k, ε ((i : ℤ) + 1) ω l) / √(n : ℝ) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring]
    ring
  have hR : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      maxNorm (fun (k : ℕ) ω => U k ω a + (Y 0 ω a - U 0 ω a)) (n + 1) ω) atTop 0 := by
    intro a
    have hcomp : ∀ l, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
        maxNorm (fun (k : ℕ) ω => asFilt (α a l) (fun s ω => ε s ω l) k ω +
          (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω)) (n + 1) ω) atTop 0 := by
      intro l
      have hstl := Hayashi.Cointegration.bnv_coord_stationary hε hst l
      have habs : Summable fun j => |α a l j| := Hayashi.Cointegration.lagBN_abs hΘ a l
      exact fclt_remainder (li1_measurable_asFilt (hεm l) _)
        (theorem_14_3 (hεm l) hstl ((hL l).integrable one_le_two) habs).2
        (fclt_memLp_asFilt (hεm l) hstl (hL l) habs 0) measurable_const
    have hY0' : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * |Y 0 ω a|) atTop 0 := by
      refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
        (continuous_abs.measurable.comp ((measurable_pi_apply a).comp hY0))).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const |Y 0 ω a|
    have hsum := stochorder_isop_add (slutsky_isop_finset_sum Finset.univ fun l _ => hcomp l) hY0'
    refine vfc_tendstoInMeasure_of_abs_le hsum fun n ω => ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity)),
      ← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine li1_maxNorm_le _ (n + 1) ω (add_nonneg (Finset.sum_nonneg fun l _ => by
      unfold maxNorm; positivity) (abs_nonneg _)) fun i hi => ?_
    have he1 : U i ω a + (Y 0 ω a - U 0 ω a) = (∑ l, (asFilt (α a l) (fun s ω => ε s ω l) i ω +
        (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω))) + Y 0 ω a := by
      rw [hUa, hUa]
      simp only [zero_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [Real.norm_eq_abs, he1]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)) le_rfl)
    rw [← Real.norm_eq_abs]
    exact maxbound_norm_le_maxNorm (fun (k : ℕ) ω => asFilt (α a l) (fun s ω => ε s ω l) k ω +
      (0 - asFilt (α a l) (fun s ω => ε s ω l) 0 ω)) hi ω
  have hpath : ∀ a, TendstoInMeasure P (fun n ω =>
      polygonal n (fun k => (U k ω a + (Y 0 ω a - U 0 ω a)) / √(n : ℝ))) atTop 0 := by
    intro a
    have h := hR a
    rw [tendstoInMeasure_iff_norm] at h ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    refine hω.trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
    refine norm_polygonal_le fun k hk => ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    exact maxbound_norm_le_maxNorm (fun (k : ℕ) ω => U k ω a + (Y 0 ω a - U 0 ω a))
      (by omega) ω
  have hXY : TendstoInMeasure P ((fun n ω a => polygonal n (fun k => Y k ω a / √(n : ℝ))) -
      fun n ω => vfcLin M (vfcPsp e n ω)) atTop 0 :=
    (vfc_tendstoInMeasure_pi hpath).congr_left fun n => (hdiff n).symm
  have hYm : ∀ k a, Measurable fun ω => Y k ω a := by
    intro k a
    have e1 : (fun ω => Y k ω a) = fun ω => Y 0 ω a +
        ∑ s ∈ range k, Hayashi.Cointegration.vmaPath Θ ε ((s : ℤ) + 1) ω a := by
      funext ω
      rw [hY k ω]
      simp [Finset.sum_apply]
    rw [e1]
    exact ((measurable_pi_apply a).comp hY0).add (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun l _ => li1_measurable_asFilt (hεm l) _ _)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hG hXY fun n =>
    (measurable_pi_iff.mpr fun a =>
      measurable_polygonal_comp (fun k => (hYm k a).div_const _) n).aemeasurable

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The vector stochastic integral `∫₀¹ W dW'`

Hansen, *Econometrics*, §16.8, Definition 16.4 (p. 559) in the vector case: the stochastic
integral `∫₀¹ W dW'` of an `m`-dimensional standard Brownian motion with respect to itself, as a
probability limit of the left Riemann–Stieltjes sums `Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N))'`.

Setting: `W` is the identity under the vector Wiener measure `vfcWiener ι` (independent standard
Brownian coordinates, `VectorPaths`); the Riemann sums of coordinates are Hansen's scalar
`sti_riemann`.

* Diagonal entries: Itô's formula `∫W_a dW_a = ½(W_a(1)² − 1)` (Theorem 16.8, `theorem_16_8`).
* Off-diagonal entries (`a ≠ b`): along the dyadic grids `N = 2^j` the Riemann sums are an
  `L¹`-Cauchy sequence: their successive differences are sums of products of increments of the
  independent coordinates `W_a`, `W_b` over disjoint intervals, with second moment
  `E(R_{2^{j+1}} − R_{2^j})² = 2^{−j−2}` (`vsi_integral_incr_sq`); hence they converge almost
  surely and in probability (`vsi_cross_ae_tendsto`). The limit defines `vsiIto`.
* `vsi_ito_dyadic`: every entry of the Riemann matrix `R_{2^j}(W)` converges in probability to
  the corresponding entry of `∫₀¹ W dW'` (`vsiIto`), Definition 16.4 along dyadic partitions.

Departure: Hansen's Definition 16.4 takes the limit along all `N`; for the off-diagonal entries
the limit is formalised along the dyadic partitions `N = 2^j` (the diagonal entries converge along
all `N`, `theorem_16_8`). This is all the limit theory below uses.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*}

/-! ### Second moments of Brownian motion under Wiener measure -/

/-- `f(t)` is square integrable under Wiener measure. -/
theorem vsi_memLp_eval [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (t : unitInterval) :
    MemLp (fun f : C(unitInterval, ℝ) => f t) 2 (wienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hm : Measurable fun f : C(unitInterval, ℝ) => f t := (continuous_eval_const t).measurable
  have h : MemLp id 2 ((wienerMeasure : Measure C(unitInterval, ℝ)).map
      fun f : C(unitInterval, ℝ) => f t) := by
    rw [wienerMeasure_map_eval]
    exact memLp_id_gaussianReal 2
  exact h.comp_of_map hm.aemeasurable

/-- `E W(s)W(t) = min(s, t)` under Wiener measure. -/
theorem vsi_integral_eval_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (s t : unitInterval) :
    ∫ f, f s * f t ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = min (s : ℝ) t := by
  have := isProbabilityMeasure_gaussSeq
  have h1 : ∫ f, f s * f t ∂(wienerMeasure : Measure C(unitInterval, ℝ)) =
      ∫ ω, brownian s ω * brownian t ω ∂gaussSeq := by
    unfold wienerMeasure
    exact integral_map (φ := levyPath) (f := fun f : C(unitInterval, ℝ) => f s * f t)
      measurable_levyPath.aemeasurable
      ((continuous_eval_const s).mul (continuous_eval_const t)).aestronglyMeasurable
  have h0 : ∀ u, ∫ ω, brownian u ω ∂gaussSeq = 0 := fun u => by
    have h := integral_map (μ := gaussSeq) (measurable_brownian u).aemeasurable
      (aestronglyMeasurable_id (μ := gaussSeq.map (brownian u)))
    simp only [id] at h
    rw [← h, gaussSeq_map_brownian, integral_id_gaussianReal]
  have hcov := covariance_brownian s t
  rw [covariance_eq_sub (memLp_brownian s) (memLp_brownian t), h0, h0, mul_zero,
    sub_zero] at hcov
  rw [h1]
  simpa [Pi.mul_apply] using hcov

/-- The extended path at a point of `[0,1]` is the path at that point. -/
theorem vsi_pathExt_eq (f : C(unitInterval, ℝ)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    pathExt f r = f ⟨r, hr⟩ :=
  pathExt_coe f ⟨r, hr⟩

/-- `W(r)` (via `pathExt`) is square integrable under Wiener measure for `r ∈ [0,1]`. -/
theorem vsi_memLp_pathExt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun f : C(unitInterval, ℝ) => pathExt f r) 2
      (wienerMeasure : Measure C(unitInterval, ℝ)) := by
  have e : (fun f : C(unitInterval, ℝ) => pathExt f r) = fun f => f ⟨r, hr⟩ := by
    funext f
    exact vsi_pathExt_eq f hr
  rw [e]
  exact vsi_memLp_eval _

/-- `E W(r)W(s) = min(r, s)` for `r, s ∈ [0,1]`. -/
theorem vsi_integral_pathExt_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ f, pathExt f r * pathExt f s ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = min r s := by
  have e : (fun f : C(unitInterval, ℝ) => pathExt f r * pathExt f s) =
      fun f => f ⟨r, hr⟩ * f ⟨s, hs⟩ := by
    funext f
    rw [vsi_pathExt_eq f hr, vsi_pathExt_eq f hs]
  rw [e]
  exact vsi_integral_eval_mul ⟨r, hr⟩ ⟨s, hs⟩

/-- The covariance of two increments of Brownian motion:
`E(W(t) − W(s))(W(v) − W(u)) = min(t,v) − min(t,u) − min(s,v) + min(s,u)`. -/
theorem vsi_integral_incr_mul [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f v - pathExt f u)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) =
      min t v - min t u - min s v + min s u := by
  have hi : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fun f : C(unitInterval, ℝ) => pathExt f x * pathExt f y)
        (wienerMeasure : Measure C(unitInterval, ℝ)) := fun hx hy =>
    (vsi_memLp_pathExt hx).integrable_mul (vsi_memLp_pathExt hy)
  have e : (fun f : C(unitInterval, ℝ) => (pathExt f t - pathExt f s) *
      (pathExt f v - pathExt f u)) = fun f => (pathExt f t * pathExt f v -
        pathExt f t * pathExt f u) - (pathExt f s * pathExt f v - pathExt f s * pathExt f u) := by
    funext f
    ring
  have h1 := integral_sub ((hi ht hv).sub (hi ht hu)) ((hi hs hv).sub (hi hs hu))
  have h2 := integral_sub (hi ht hv) (hi ht hu)
  have h3 := integral_sub (hi hs hv) (hi hs hu)
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [e, h1, h2, h3, vsi_integral_pathExt_mul ht hv, vsi_integral_pathExt_mul ht hu,
    vsi_integral_pathExt_mul hs hv, vsi_integral_pathExt_mul hs hu]
  ring

/-! ### Coordinates of the vector Wiener measure -/

/-- Integrals of functions of one coordinate under the vector Wiener measure. -/
theorem vsi_integral_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {φ : C(unitInterval, ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ F, φ (F a) ∂(vfcWiener ι) = ∫ f, φ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [← vfc_wiener_map_eval a, integral_map (measurable_pi_apply a).aemeasurable
    hφ.aestronglyMeasurable]

/-- Coordinates `W_a(r)` are square integrable under the vector Wiener measure. -/
theorem vsi_memLp_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun F : ι → C(unitInterval, ℝ) => pathExt (F a) r) 2 (vfcWiener ι) := by
  have h := vsi_memLp_pathExt (r := r) hr
  rw [← vfc_wiener_map_eval (ι := ι) a] at h
  exact h.comp_of_map (measurable_pi_apply a).aemeasurable

/-- Functions of two different coordinates are independent under the vector Wiener measure. -/
theorem vsi_indep [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) {φ ψ : C(unitInterval, ℝ) → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun F : ι → C(unitInterval, ℝ) => φ (F a)) (fun F => ψ (F b)) (vfcWiener ι) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := iIndepFun_pi (μ := fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (X := fun _ => (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))) fun _ => aemeasurable_id
  unfold vfcWiener
  exact (h.indepFun hab).comp hφ hψ

/-! ### Dyadic refinements of the Riemann sums -/

/-- The difference between consecutive dyadic Riemann sums,
`Σ_{k<2^j} (f((2k+1)h) − f(2kh))(g((2k+2)h) − g((2k+1)h))`, `h = 2^{−j−1}`. -/
noncomputable def vsiIncr (j : ℕ) (f g : C(unitInterval, ℝ)) : ℝ :=
  ∑ k ∈ range (2 ^ j), (pathExt f (sti_grid (2 ^ (j + 1)) (2 * k + 1)) -
      pathExt f (sti_grid (2 ^ (j + 1)) (2 * k))) *
    (pathExt g (sti_grid (2 ^ (j + 1)) (2 * k + 2)) -
      pathExt g (sti_grid (2 ^ (j + 1)) (2 * k + 1)))

/-- The grid point `k/2^j` is `2k/2^{j+1}`. -/
theorem vsi_grid_double (j k : ℕ) : sti_grid (2 ^ j) k = sti_grid (2 ^ (j + 1)) (2 * k) := by
  unfold sti_grid
  push_cast
  rw [pow_succ]
  field_simp

/-- The grid is monotone. -/
theorem vsi_grid_mono (N : ℕ) {i i' : ℕ} (h : i ≤ i') : sti_grid N i ≤ sti_grid N i' := by
  unfold sti_grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

/-- Refining a dyadic grid: `R_{2^{j+1}} = R_{2^j} + D_j`. -/
theorem vsi_riemann_succ (j : ℕ) (f g : C(unitInterval, ℝ)) :
    sti_riemann (2 ^ (j + 1)) f g = sti_riemann (2 ^ j) f g + vsiIncr j f g := by
  unfold sti_riemann vsiIncr
  rw [show range (2 ^ (j + 1)) = range (2 * 2 ^ j) by rw [pow_succ, mul_comm],
    lc_sum_range_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vsi_grid_double j k, vsi_grid_double j (k + 1), show 2 * (k + 1) = 2 * k + 2 by ring,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  ring

/-- `R_{2^j} = R_1 + D_0 + ⋯ + D_{j−1}`. -/
theorem vsi_riemann_dyadic_eq (j : ℕ) (f g : C(unitInterval, ℝ)) :
    sti_riemann (2 ^ j) f g = sti_riemann 1 f g + ∑ i ∈ range j, vsiIncr i f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [vsi_riemann_succ, ih, sum_range_succ, add_assoc]

/-- The covariance of increments over disjoint ordered intervals is zero. -/
theorem vsi_integral_incr_disjoint [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f v - pathExt f u)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  rw [vsi_integral_incr_mul hs ht hu hv, min_eq_left (htu.trans huv), min_eq_left htu,
    min_eq_left (hst.trans (htu.trans huv)), min_eq_left (hst.trans htu)]
  ring

/-- The variance of an increment: `E(W(t) − W(s))² = t − s` for `s ≤ t`. -/
theorem vsi_integral_incr_sq' [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hst : s ≤ t) :
    ∫ f, (pathExt f t - pathExt f s) * (pathExt f t - pathExt f s)
      ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = t - s := by
  rw [vsi_integral_incr_mul hs ht hs ht, min_self, min_self, min_eq_right hst, min_eq_left hst]
  ring

/-- `(f, g) ↦ R_N(f, g)` is continuous. -/
theorem vsi_continuous_riemann (N : ℕ) :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => sti_riemann N p.1 p.2 := by
  unfold sti_riemann
  exact continuous_finsetSum _ fun i _ =>
    (continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const)).mul
      ((continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)))

/-- `(f, g) ↦ D_j(f, g)` is continuous. -/
theorem vsi_continuous_incr (j : ℕ) :
    Continuous fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) => vsiIncr j p.1 p.2 := by
  unfold vsiIncr
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const)).sub
      (continuous_pathExt_uncurry.comp (continuous_fst.prodMk continuous_const))).mul
      ((continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_snd.prodMk continuous_const)))

/-- Each `f ↦ f(r)` (via `pathExt`) is measurable. -/
theorem vsi_measurable_pathExt [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (r : ℝ) :
    Measurable fun f : C(unitInterval, ℝ) => pathExt f r :=
  (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).measurable

/-- `ω ↦ R_N(X ω, Y ω)` is measurable for measurable random paths `X`, `Y`. -/
theorem vsi_measurable_riemann [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (N : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {X Y : Ω' → C(unitInterval, ℝ)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => sti_riemann N (X ω) (Y ω) := by
  unfold sti_riemann
  exact Finset.measurable_sum _ fun i _ => ((vsi_measurable_pathExt _).comp hX).mul
    (((vsi_measurable_pathExt _).comp hY).sub ((vsi_measurable_pathExt _).comp hY))

/-- `ω ↦ D_j(X ω, Y ω)` is measurable for measurable random paths `X`, `Y`. -/
theorem vsi_measurable_incr [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (j : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {X Y : Ω' → C(unitInterval, ℝ)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => vsiIncr j (X ω) (Y ω) := by
  unfold vsiIncr
  exact Finset.measurable_sum _ fun i _ =>
    (((vsi_measurable_pathExt _).comp hX).sub ((vsi_measurable_pathExt _).comp hX)).mul
    (((vsi_measurable_pathExt _).comp hY).sub ((vsi_measurable_pathExt _).comp hY))

/-- **Second moment of a dyadic refinement** for two different coordinates `a ≠ b`: `D_j²` is
integrable and `E D_j² = 2^{−j−2}` under the vector Wiener measure (the summands are products of
increments of the independent coordinates over disjoint intervals). -/
theorem vsi_integral_incr_sq [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) (j : ℕ) :
    Integrable (fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) ^ 2) (vfcWiener ι) ∧
      ∫ F, vsiIncr j (F a) (F b) ^ 2 ∂(vfcWiener ι) = 1 / 2 ^ (j + 2) := by
  have := vfc_isProbabilityMeasure_wiener ι
  set N := 2 ^ (j + 1) with hN
  have hgm : ∀ i ≤ N, sti_grid N i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => sti_grid_mem hi
  have hle : ∀ k ∈ range (2 ^ j), 2 * k + 2 ≤ N := fun k hk => by
    have := mem_range.1 hk
    rw [hN, pow_succ]
    omega
  set α : ℕ → C(unitInterval, ℝ) → ℝ := fun k f =>
    pathExt f (sti_grid N (2 * k + 1)) - pathExt f (sti_grid N (2 * k)) with hα
  set β : ℕ → C(unitInterval, ℝ) → ℝ := fun k f =>
    pathExt f (sti_grid N (2 * k + 2)) - pathExt f (sti_grid N (2 * k + 1)) with hβ
  have hpe : ∀ r : ℝ, Measurable fun f : C(unitInterval, ℝ) => pathExt f r := fun r =>
    (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).measurable
  have hαm : ∀ k, Measurable (α k) := fun k => (hpe _).sub (hpe _)
  have hβm : ∀ k, Measurable (β k) := fun k => (hpe _).sub (hpe _)
  have hαL : ∀ k ∈ range (2 ^ j), MemLp (fun F : ι → C(unitInterval, ℝ) => α k (F a)) 2
      (vfcWiener ι) := fun k hk =>
    (vsi_memLp_coord a (hgm _ (by have := hle k hk; omega))).sub
      (vsi_memLp_coord a (hgm _ (by have := hle k hk; omega)))
  have hβL : ∀ k ∈ range (2 ^ j), MemLp (fun F : ι → C(unitInterval, ℝ) => β k (F b)) 2
      (vfcWiener ι) := fun k hk =>
    (vsi_memLp_coord b (hgm _ (hle k hk))).sub
      (vsi_memLp_coord b (hgm _ (by have := hle k hk; omega)))
  have hD : (fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) ^ 2) = fun F =>
      ∑ k ∈ range (2 ^ j), ∑ k' ∈ range (2 ^ j),
        (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) := by
    funext F
    simp only [vsiIncr, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by
      simp only [hα, hβ, hN]
      ring
  have hint : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j),
      Integrable (fun F : ι → C(unitInterval, ℝ) =>
        (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b))) (vfcWiener ι) := by
    intro k hk k' hk'
    have hind := vsi_indep hab ((hαm k).mul (hαm k')) ((hβm k).mul (hβm k'))
    exact hind.integrable_mul ((hαL k hk).integrable_mul (hαL k' hk'))
      ((hβL k hk).integrable_mul (hβL k' hk'))
  have hterm : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j),
      ∫ F, (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) ∂(vfcWiener ι) =
        (∫ f, α k f * α k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ))) *
          ∫ f, β k f * β k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) := by
    intro k _ k' _
    have hind := vsi_indep hab ((hαm k).mul (hαm k')) ((hβm k).mul (hβm k'))
    have h := hind.integral_mul_eq_mul_integral
      ((((hαm k).mul (hαm k')).comp (measurable_pi_apply a)).aestronglyMeasurable)
      ((((hβm k).mul (hβm k')).comp (measurable_pi_apply b)).aestronglyMeasurable)
    simp only [Pi.mul_apply] at h
    have h1 := vsi_integral_coord (ι := ι) a (φ := fun f => α k f * α k' f)
      ((hαm k).mul (hαm k'))
    have h2 := vsi_integral_coord (ι := ι) b (φ := fun f => β k f * β k' f)
      ((hβm k).mul (hβm k'))
    rw [h, h1, h2]
  have hstep : ∀ i, sti_grid N (i + 1) - sti_grid N i = 1 / N := fun i => by
    unfold sti_grid; push_cast; ring
  have hβ0 : ∀ k ∈ range (2 ^ j), ∀ k' ∈ range (2 ^ j), k' ≠ k →
      ∫ f, β k f * β k' f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 0 := by
    intro k hk k' hk' hne
    rcases lt_or_gt_of_ne hne with h | h
    · have e : (fun f : C(unitInterval, ℝ) => β k f * β k' f) = fun f => β k' f * β k f := by
        funext f; ring
      rw [e]
      exact vsi_integral_incr_disjoint (hgm _ (by have := hle k' hk'; omega))
        (hgm _ (hle k' hk')) (hgm _ (by have := hle k hk; omega)) (hgm _ (hle k hk))
        (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega))
    · exact vsi_integral_incr_disjoint (hgm _ (by have := hle k hk; omega))
        (hgm _ (hle k hk)) (hgm _ (by have := hle k' hk'; omega)) (hgm _ (hle k' hk'))
        (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega)) (vsi_grid_mono N (by omega))
  have hdiag : ∀ k ∈ range (2 ^ j),
      (∫ f, α k f * α k f ∂(wienerMeasure : Measure C(unitInterval, ℝ))) *
        ∫ f, β k f * β k f ∂(wienerMeasure : Measure C(unitInterval, ℝ)) = 1 / N * (1 / N) := by
    intro k hk
    rw [vsi_integral_incr_sq' (hgm _ (by have := hle k hk; omega))
        (hgm _ (by have := hle k hk; omega)) (vsi_grid_mono N (by omega)),
      vsi_integral_incr_sq' (hgm _ (by have := hle k hk; omega)) (hgm _ (hle k hk))
        (vsi_grid_mono N (by omega)), hstep, show 2 * k + 2 = 2 * k + 1 + 1 by ring, hstep]
  refine ⟨?_, ?_⟩
  · rw [hD]
    exact integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun k' hk' => hint k hk k' hk'
  rw [hD, integral_finsetSum _ fun k hk => integrable_finsetSum _ fun k' hk' => hint k hk k' hk']
  have hin : ∀ k ∈ range (2 ^ j), ∫ F, ∑ k' ∈ range (2 ^ j),
      (α k (F a) * α k' (F a)) * (β k (F b) * β k' (F b)) ∂(vfcWiener ι) = 1 / N * (1 / N) := by
    intro k hk
    rw [integral_finsetSum _ fun k' hk' => hint k hk k' hk',
      Finset.sum_eq_single_of_mem k hk fun k' hk' hne => by
        rw [hterm k hk k' hk', hβ0 k hk k' hk' hne, mul_zero],
      hterm k hk k hk, hdiag k hk]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, card_range, nsmul_eq_mul, hN]
  push_cast
  rw [pow_succ, pow_add]
  field_simp

/-- **`E|D_j|` is summable**: `E|R_{2^{j+1}} − R_{2^j}| ≤ ((1/4)(3/4)^j + (2/3)^j)/2` (from
`|x| ≤ (x²/λ + λ)/2` with `λ = (2/3)^j`). -/
theorem vsi_integral_abs_incr_le [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) (j : ℕ) :
    Integrable (fun F : ι → C(unitInterval, ℝ) => |vsiIncr j (F a) (F b)|) (vfcWiener ι) ∧
      ∫ F, |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≤ (1 / 4 * (3 / 4) ^ j + (2 / 3) ^ j) / 2 := by
  have := vfc_isProbabilityMeasure_wiener ι
  obtain ⟨hi2, hv⟩ := vsi_integral_incr_sq hab j
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (2 / 3) ^ j := ⟨_, rfl⟩
  have hl : 0 < lam := by rw [hlam]; positivity
  have hpt : ∀ x : ℝ, |x| ≤ (x ^ 2 / lam + lam) / 2 := fun x => by
    have h : 2 * lam * |x| ≤ x ^ 2 + lam ^ 2 := by
      have h1 := sq_nonneg (|x| - lam)
      rw [sub_sq, sq_abs] at h1
      linarith
    rw [show (x ^ 2 / lam + lam) / 2 = (x ^ 2 + lam ^ 2) / (2 * lam) by field_simp,
      le_div_iff₀ (by positivity)]
    linarith
  have hm : Measurable fun F : ι → C(unitInterval, ℝ) => vsiIncr j (F a) (F b) :=
    vsi_measurable_incr j (measurable_pi_apply a) (measurable_pi_apply b)
  have hbi : Integrable (fun F : ι → C(unitInterval, ℝ) =>
      (vsiIncr j (F a) (F b) ^ 2 / lam + lam) / 2) (vfcWiener ι) :=
    ((hi2.div_const lam).add (integrable_const lam)).div_const 2
  have hai : Integrable (fun F : ι → C(unitInterval, ℝ) => |vsiIncr j (F a) (F b)|)
      (vfcWiener ι) :=
    hbi.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun F => by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt _)
  refine ⟨hai, (integral_mono hai hbi fun F => hpt _).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_add (hi2.div_const lam) (integrable_const lam), integral_div, hv,
    integral_const, probReal_univ, one_smul, hlam]
  have key : (1 : ℝ) / 2 ^ (j + 2) / (2 / 3) ^ j = 1 / 4 * (3 / 4) ^ j := by
    rw [pow_add, div_div, mul_comm ((2 : ℝ) ^ j), mul_assoc, ← mul_pow, one_div, mul_inv,
      ← inv_pow]
    norm_num
    rw [← inv_pow]
    norm_num
  rw [key]

/-- **Almost sure absolute summability of the dyadic refinements** (`a ≠ b`): since
`Σ_j E|D_j| < ∞`, `Σ_j |D_j| < ∞` almost surely. -/
theorem vsi_ae_summable [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) :
    ∀ᵐ F ∂(vfcWiener ι), Summable fun j => |vsiIncr j (F a) (F b)| := by
  have := vfc_isProbabilityMeasure_wiener ι
  set c : ℕ → ℝ := fun j => (1 / 4 * (3 / 4) ^ j + (2 / 3) ^ j) / 2 with hc
  have hcs : Summable c :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).div_const 2
  have hm : ∀ j, Measurable fun F : ι → C(unitInterval, ℝ) =>
      ENNReal.ofReal |vsiIncr j (F a) (F b)| := fun j =>
    (continuous_abs.measurable.comp
      (vsi_measurable_incr j (measurable_pi_apply a) (measurable_pi_apply b))).ennreal_ofReal
  have hlin : ∫⁻ F, ∑' j, ENNReal.ofReal |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≠ ∞ := by
    rw [lintegral_tsum fun j => (hm j).aemeasurable]
    have hle : ∀ j, ∫⁻ F, ENNReal.ofReal |vsiIncr j (F a) (F b)| ∂(vfcWiener ι) ≤
        ENNReal.ofReal (c j) := fun j => by
      obtain ⟨hi, hle⟩ := vsi_integral_abs_incr_le hab j
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun F => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hcs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hlin] with F hF
  exact (ENNReal.summable_toReal hF.ne).congr fun j => ENNReal.toReal_ofReal (abs_nonneg _)

/-- Hansen, **Definition 16.4** (p. 559), the vector case for a standard Brownian motion: the
matrix `∫₀¹ W dW'` as a function of the vector path. Diagonal entries are Itô's
`½(W_a(1)² − 1)` (`sti_ito`, Theorem 16.8); an off-diagonal entry is the (almost sure, dyadic)
limit `R_1 + Σ_j D_j` of the Riemann sums. -/
noncomputable def vsiIto [DecidableEq ι] (F : ι → C(unitInterval, ℝ)) (a b : ι) : ℝ :=
  if a = b then sti_ito (F a) else sti_riemann 1 (F a) (F b) + ∑' j, vsiIncr j (F a) (F b)

/-- The off-diagonal dyadic Riemann sums converge almost surely to `∫₀¹ W_a dW_b`. -/
theorem vsi_cross_ae_tendsto [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {a b : ι} (hab : a ≠ b) :
    ∀ᵐ F ∂(vfcWiener ι), Tendsto (fun j => sti_riemann (2 ^ j) (F a) (F b)) atTop
      (𝓝 (vsiIto F a b)) := by
  filter_upwards [vsi_ae_summable hab] with F hF
  simp only [vsiIto, hab, ↓reduceIte, vsi_riemann_dyadic_eq]
  exact tendsto_const_nhds.add hF.of_abs.hasSum.tendsto_sum_nat

/-- Convergence in probability under Wiener measure transfers to a coordinate of the vector
Wiener measure. -/
theorem vsi_tendstoInMeasure_coord [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a : ι) {u : ℕ → C(unitInterval, ℝ) → ℝ}
    {v : C(unitInterval, ℝ) → ℝ} (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (h : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) u atTop v) :
    TendstoInMeasure (vfcWiener ι) (fun n F => u n (F a)) atTop (fun F => v (F a)) := by
  intro ε hε
  have hS : ∀ n, MeasurableSet {f : C(unitInterval, ℝ) | ε ≤ edist (u n f) (v f)} := fun n =>
    measurableSet_le measurable_const ((hu n).edist hv)
  refine (h ε hε).congr fun n => ?_
  rw [← vfc_wiener_map_eval (ι := ι) a, Measure.map_apply (measurable_pi_apply a) (hS n)]
  rfl

/-- Hansen, **Definition 16.4** (p. 559), vector case, along dyadic partitions: every entry of
the Riemann matrix `Σ_{i<2^j} W(i/2^j)(W((i+1)/2^j) − W(i/2^j))'` converges in probability to
the corresponding entry of `∫₀¹ W dW'` (`vsiIto`). -/
theorem vsi_ito_dyadic [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (a b : ι) :
    TendstoInMeasure (vfcWiener ι) (fun (j : ℕ) F => sti_riemann (2 ^ j) (F a) (F b)) atTop
      (fun F => vsiIto F a b) := by
  have := vfc_isProbabilityMeasure_wiener ι
  by_cases hab : a = b
  · subst hab
    have h8 : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
        (fun (j : ℕ) f => sti_riemann (2 ^ j) f f) atTop sti_ito :=
      (theorem_16_8 : TendstoInMeasure _ _ atTop sti_ito).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h := vsi_tendstoInMeasure_coord (ι := ι) a (u := fun j f => sti_riemann (2 ^ j) f f)
      (fun j => vsi_measurable_riemann _ measurable_id measurable_id)
      ((((continuous_eval_const 1).measurable.pow_const 2).sub_const 1).div_const 2) h8
    have e : (fun F : ι → C(unitInterval, ℝ) => vsiIto F a a) = fun F => sti_ito (F a) := by
      funext F
      simp only [vsiIto, ↓reduceIte]
    rw [e]
    exact h
  · exact tendstoInMeasure_of_tendsto_ae (fun j => (vsi_measurable_riemann _
      (measurable_pi_apply a) (measurable_pi_apply b)).aestronglyMeasurable)
      (vsi_cross_ae_tendsto hab)

/-- Bilinearity of the Riemann sums: for `B = AW`,
`R_N(B_a, B_b) = Σ_{l,m} A_{al} A_{bm} R_N(W_l, W_m)`, i.e. `R_N(AW) = A R_N(W) Aᵀ`. -/
theorem vsi_riemann_lin [Fintype ι] (A : Matrix ι ι ℝ) (N : ℕ) (F : ι → C(unitInterval, ℝ))
    (a b : ι) :
    sti_riemann N (vfcLin A F a) (vfcLin A F b) =
      ∑ l, ∑ m, A a l * A b m * sti_riemann N (F l) (F m) := by
  have hp : ∀ (c : ι) (r : ℝ), pathExt (vfcLin A F c) r = ∑ l, A c l * pathExt (F l) r := by
    intro c r
    simp [pathExt, vfcLin, Set.IccExtend_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  have e1 : ∀ i, (∑ l, A a l * pathExt (F l) (sti_grid N i)) *
      (∑ m, A b m * pathExt (F m) (sti_grid N (i + 1)) -
        ∑ m, A b m * pathExt (F m) (sti_grid N i)) =
      ∑ l, ∑ m, A a l * A b m * (pathExt (F l) (sti_grid N i) *
        (pathExt (F m) (sti_grid N (i + 1)) - pathExt (F m) (sti_grid N i))) := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [sti_riemann, hp]
  rw [Finset.sum_congr rfl fun i _ => e1 i]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Weak convergence to the vector stochastic integral (Theorem 16.6, vector case)

Hansen, *Econometrics*, §16.8, Theorem 16.6 (p. 559) in its basic application, vector case: for
a strictly stationary ergodic vector martingale difference sequence `e_t` with `Σ = E e_t e_t'`,
`S_k = e_0 + ⋯ + e_{k−1}`, jointly with the partial-sum process,
`n⁻¹ Σ_{k<n} S_k e_k' ⇒ ∫₀¹ B dB'`, `B = AW`, `AAᵀ = Σ`, `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ`.

The proof follows Billingsley's approximation theorem (Billingsley 1999, Thm 3.2,
`vsl_tendstoInDistribution_of_approx`): the Riemann sums `R_K(S_n) = Σ_{m<K} S_n(m/K)ΔS_n(m/K)'`
on a fixed grid are continuous functionals of the path, so `R_K(S_n) ⇒ R_K(B)` by Theorem 16.1
(`theorem_16_1_vec`); `R_K(B) → ∫B dB'` in probability as `K = 2^j → ∞` (`vsi_ito_dyadic`); and
`n⁻¹Σ S_k e_k' − R_K(S_n)` is uniformly small in probability for large `K`:
* the within-block error `n⁻¹ Σ_m Σ_{k ∈ block m} (S_k − S_{p_m}) e_k'` is a martingale transform;
  truncating the predictable factor at `θ√n` gives second moment at most `θ² E e_0²`
  (Kolmogorov's inequality, Meyn–Tweedie `measureReal_sup_abs_ge_le_sq`), and the truncation is
  inactive outside the event `{w(S_n, 2/K) ≥ θ}` whose probability is small by the modulus
  condition of the martingale FCLT (`modulus_condition_polygonal_of_blocks`);
* the interpolation error between the polygonal path at `m/K` and the partial sum at
  `⌊nm/K⌋` is at most `2K μ_n (‖S_n‖ + ‖S_n‖)`, with `μ_n = n^{−1/2} max_{k≤n} ‖e_k‖ → 0` and
  `‖S_n‖ = O_p(1)`.

Only second moments are used (no fourth moments, no conditional homoskedasticity).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Billingsley's approximation theorem -/

/-- For a bounded (`dist (F x) (F y) ≤ M`) `L`-Lipschitz `F` and random elements `U`, `V`,
`|E F(U) − E F(V)| ≤ L ε + M P(‖U − V‖ ≥ ε)`. -/
theorem vsl_abs_integral_lip_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : E → ℝ} {M : ℝ}
    (hM : ∀ x y, dist (F x) (F y) ≤ M) {L : ℝ≥0} (hL : LipschitzWith L F) {U V : Ω → E}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, F (U ω) ∂P - ∫ ω, F (V ω) ∂P| ≤ L * ε + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
  have hF_cont : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := (dist_nonneg).trans (hM 0 0)
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  set x₀ : E := U hΩ.some
  have h_int_U : Integrable (fun x => F (U x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a => ?_)
    have := hM (U a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (U a)) (F x₀)).trans this
  have h_int_V : Integrable (fun x => F (V x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a => ?_)
    have := hM (V a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (V a)) (F x₀)).trans this
  have h_int_sub : Integrable (fun a => ‖F (U a) - F (V a)‖) P := by
    rw [integrable_norm_iff (by fun_prop)]
    exact h_int_U.sub h_int_V
  rw [← integral_sub h_int_U h_int_V, ← Real.norm_eq_abs]
  calc ‖∫ a, F (U a) - F (V a) ∂P‖
      ≤ ∫ a, ‖F (U a) - F (V a)‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖U x - V x‖ < ε}, ‖F (U a) - F (V a)‖ ∂P
        + ∫ a in {x | ε ≤ ‖U x - V x‖}, ‖F (U a) - F (V a)‖ ∂P := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ a in {x | ‖U x - V x‖ < ε}, L * ε ∂P
        + ∫ a in {x | ε ≤ ‖U x - V x‖}, M ∂P := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx => hL.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a => ?_
        rw [← dist_eq_norm]
        exact hM _ _
    _ = L * ε * P.real {x | ‖U x - V x‖ < ε} + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * ε + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
      rw [mul_assoc]
      gcongr
      exact mul_le_of_le_one_right hε measureReal_le_one

set_option backward.isDefEq.respectTransparency.types false in
/-- **Billingsley's approximation theorem** (Billingsley, *Convergence of Probability Measures*,
1999, Thm 3.2): if `Y_{j,n} ⇒ Z_j` as `n → ∞` for each `j`, `Z_j → Z` in probability, and
`lim_j limsup_n P(‖Y_n − Y_{j,n}‖ ≥ ε) = 0` for every `ε > 0`, then `Y_n ⇒ Z`. -/
theorem vsl_tendstoInDistribution_of_approx {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℕ → Ω → E}
    {Yj : ℕ → ℕ → Ω → E} {Z : Ω' → E} {Zj : ℕ → Ω' → E} (hY : ∀ n, AEMeasurable (Y n) P)
    (hZ : AEMeasurable Z Q)
    (hYj : ∀ j, TendstoInDistribution (Yj j) atTop (Zj j) (fun _ => P) Q)
    (hZj : TendstoInMeasure Q Zj atTop Z)
    (happrox : ∀ ε > 0, ∀ η > 0, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ n in atTop,
      P.real {ω | ε ≤ ‖Y n ω - Yj j n ω‖} ≤ η) :
    TendstoInDistribution Y atTop Z (fun _ => P) Q := by
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (_ : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (_ : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂(P.map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(Q.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := (dist_nonneg).trans (hM 0 0)
  have hYjm : ∀ j n, AEMeasurable (Yj j n) P := fun j => (hYj j).forall_aemeasurable
  have hZjm : ∀ j, AEMeasurable (Zj j) Q := fun j => (hYj j).aemeasurable_limit
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := δ / (8 * (L + 1)) with hε
  set η : ℝ := δ / (8 * (M + 1)) with hη
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := by positivity
  have hLε : (L : ℝ) * ε ≤ δ / 8 := by
    rw [hε, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [NNReal.coe_nonneg L]
  have hMη : M * η ≤ δ / 8 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨j₀, hj₀⟩ := happrox ε hε0 η hη0
  have hZ' := (tendstoInMeasure_iff_measureReal_norm.1 hZj) ε hε0
  obtain ⟨j, hjj, hjZ⟩ := ((eventually_ge_atTop j₀).and
    (hZ'.eventually (ge_mem_nhds hη0))).exists
  have hcl := (hYj j).tendsto
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hcl
  have hcl' := Metric.tendsto_atTop.1 (hcl F ⟨M, hM⟩ ⟨L, hL⟩) (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hcl'
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hj₀ j hjj)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  change dist (∫ ω, F ω ∂(P.map (Yj j n))) (∫ ω, F ω ∂(Q.map (Zj j))) < δ / 4 at h1
  rw [integral_map (hYjm j n) hFc.aestronglyMeasurable,
    integral_map (hZjm j) hFc.aestronglyMeasurable, Real.dist_eq] at h1
  rw [integral_map (hY n) hFc.aestronglyMeasurable, integral_map hZ hFc.aestronglyMeasurable,
    Real.dist_eq]
  have hA := vsl_abs_integral_lip_sub_le hM hL (hY n) (hYjm j n) hε0.le
  have hB := vsl_abs_integral_lip_sub_le hM hL (hZjm j) hZ hε0.le
  have hB' : Q.real {ω | ε ≤ ‖Zj j ω - Z ω‖} ≤ η := by
    have := hjZ
    simpa [Pi.sub_apply] using this
  calc |∫ ω, F (Y n ω) ∂P - ∫ ω, F (Z ω) ∂Q|
      ≤ |∫ ω, F (Y n ω) ∂P - ∫ ω, F (Yj j n ω) ∂P| +
        |∫ ω, F (Yj j n ω) ∂P - ∫ ω, F (Zj j ω) ∂Q| +
        |∫ ω, F (Zj j ω) ∂Q - ∫ ω, F (Z ω) ∂Q| := by
        refine (abs_sub_le _ (∫ ω, F (Zj j ω) ∂Q) _).trans ?_
        exact add_le_add (abs_sub_le _ _ _) le_rfl
    _ ≤ (L * ε + M * η) + δ / 4 + (L * ε + M * η) := by
        exact add_le_add (add_le_add
          (hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hM0))) h1.le)
          (hB.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB' hM0)))
    _ < δ := by linarith

/-! ### Blocks of the discrete partial sums -/

/-- The index `p_m = ⌊n m/K⌋` of the grid point `m/K` among `0, 1/n, …, 1`. -/
noncomputable def vslBlk (n K m : ℕ) : ℕ := ⌊(n : ℝ) * ((m : ℝ) / K)⌋₊

theorem vsl_blk_zero (n K : ℕ) : vslBlk n K 0 = 0 := by simp [vslBlk]

theorem vsl_blk_self (n : ℕ) {K : ℕ} (hK : 0 < K) : vslBlk n K K = n := by
  have : ((K : ℝ) / K) = 1 := div_self (by exact_mod_cast hK.ne')
  simp [vslBlk, this]

theorem vsl_blk_mono (n K : ℕ) : Monotone (vslBlk n K) := fun m m' h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg K)) (Nat.cast_nonneg n))

theorem vsl_blk_le (n : ℕ) {K m : ℕ} (hK : 0 < K) (hm : m ≤ K) : vslBlk n K m ≤ n :=
  (vsl_blk_mono n K hm).trans (vsl_blk_self n hK).le

/-- The blocks have length at most `n/K + 1`. -/
theorem vsl_blk_gap (n K m : ℕ) :
    ((vslBlk n K (m + 1) : ℕ) : ℝ) - vslBlk n K m ≤ n / K + 1 := by
  have h1 : (vslBlk n K (m + 1) : ℝ) ≤ n * (((m + 1 : ℕ) : ℝ) / K) :=
    Nat.floor_le (by positivity)
  have h2 : (n : ℝ) * ((m : ℝ) / K) < vslBlk n K m + 1 := Nat.lt_floor_add_one _
  have h3 : (n : ℝ) * (((m + 1 : ℕ) : ℝ) / K) = n * ((m : ℝ) / K) + n / K := by
    push_cast
    ring
  linarith

omit [MeasurableSpace Ω] in
/-- Summing over consecutive blocks: for monotone `p` with `p 0 = 0`,
`Σ_{k < p K} f k = Σ_{m<K} Σ_{p m ≤ k < p (m+1)} f k`. -/
theorem vsl_sum_blocks {p : ℕ → ℕ} (hp : Monotone p) (hp0 : p 0 = 0) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range (p K), f k = ∑ m ∈ range K, ∑ k ∈ Ico (p m) (p (m + 1)), f k := by
  induction K with
  | zero => simp [hp0]
  | succ K ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _ (hp (Nat.le_succ K))]

omit [MeasurableSpace Ω] in
/-- For monotone `p` the blocks `[p m, p (m+1))` are disjoint, so a sum over blocks of terms
supported on the block containing `k` has at most one nonzero term. -/
theorem vsl_sum_ite_block_abs_le {p : ℕ → ℕ} (hp : Monotone p) (k K : ℕ) (g : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ m, |g m| ≤ c) :
    |∑ m ∈ range K, (if k ∈ Ico (p m) (p (m + 1)) then g m else 0)| ≤ c := by
  classical
  by_cases h : ∃ m ∈ range K, k ∈ Ico (p m) (p (m + 1))
  · obtain ⟨m, hm, hkm⟩ := h
    rw [Finset.sum_eq_single_of_mem m hm fun m' _ hne => ?_]
    · simpa [hkm] using hg m
    · have hk' : k ∉ Ico (p m') (p (m' + 1)) := by
        intro hk'
        rw [mem_Ico] at hkm hk'
        rcases lt_or_gt_of_ne hne with h | h
        · have := hp (show m' + 1 ≤ m by omega); omega
        · have := hp (show m + 1 ≤ m' by omega); omega
      simp [hk']
  · simp only [not_exists, not_and] at h
    rw [Finset.sum_eq_zero fun m hm => by simp [h m hm]]
    simpa using hc

/-- Clipping `a` to `[−c, c]`. -/
def vslClip (c a : ℝ) : ℝ := max (-c) (min c a)

theorem vsl_abs_clip_le {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : |vslClip c a| ≤ c := by
  unfold vslClip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem vsl_clip_eq {c a : ℝ} (h : |a| ≤ c) : vslClip c a = a := by
  unfold vslClip
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem vsl_continuous_clip (c : ℝ) : Continuous (vslClip c) := by
  unfold vslClip
  fun_prop

/-! ### The within-block error -/

/-- The within-block error
`n⁻¹ Σ_{m<K} Σ_{p_m ≤ k < p_{m+1}} (S^x_k − S^x_{p_m}) y_k`, `S^x_k = x_0 + ⋯ + x_{k−1}`. -/
noncomputable def vslE1 (x y : ℕ → Ω → ℝ) (K n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ m ∈ range K, ∑ k ∈ Ico (vslBlk n K m) (vslBlk n K (m + 1)),
    (∑ i ∈ range k, x i ω - ∑ i ∈ range (vslBlk n K m), x i ω) * y k ω

/-- One truncated summand of the within-block martingale transform:
`f = a · clip_c(S^x_k − S^x_j) · y_k` with `j ≤ k` is a square-integrable martingale difference
bounded by `|a| c |y_k|`. -/
theorem vsl_term_props {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹_›}
    {x y : ℕ → Ω → ℝ} (hx : ∀ k, StronglyMeasurable[ℱ (k + 1)] (x k))
    (hy : ∀ k, StronglyMeasurable[ℱ (k + 1)] (y k)) (hyL : ∀ k, MemLp (y k) 2 P)
    (hy0 : ∀ k, P[y k | ℱ k] =ᵐ[P] 0) {k j : ℕ} (hjk : j ≤ k) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω => a * vslClip c
        (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω) ∧
      MemLp (fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω)
        2 P ∧
      P[fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω | ℱ k]
        =ᵐ[P] 0 ∧
      ∀ ω, |a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω| ≤
        |a| * c * |y k ω| := by
  have hS : ∀ l, l ≤ k → StronglyMeasurable[ℱ k] (fun ω => ∑ i ∈ range l, x i ω) := by
    intro l hl
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    exact (hx i).mono (ℱ.mono (by have := mem_range.1 hi; omega))
  set g : Ω → ℝ := fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω)
    with hg
  have hgm : StronglyMeasurable[ℱ k] g :=
    stronglyMeasurable_const.mul ((vsl_continuous_clip c).comp_stronglyMeasurable
      ((hS k le_rfl).sub (hS j hjk)))
  have hgb : ∀ ω, |g ω| ≤ |a| * c := fun ω => by
    rw [hg]
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (vsl_abs_clip_le hc _) (abs_nonneg a)
  have e : (fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω) =
      g * y k := by
    funext ω
    rfl
  rw [e]
  refine ⟨(hgm.mono (ℱ.mono (Nat.le_succ k))).mul (hy k), ?_, ?_, fun ω => ?_⟩
  · refine (hyL k).of_le_mul (c := |a| * c) ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hgm.mono (ℱ.le k)).mul ((hy k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
    · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hgb ω) (abs_nonneg _)
  · refine (condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) hgm
      ((hyL k).integrable one_le_two) (|a| * c) (ae_of_all _ fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hgb ω
    · filter_upwards [hy0 k] with ω hω
      simp [hω]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hgb ω) (abs_nonneg _)

/-- **The within-block error is uniformly small in probability** (the key estimate of the proof
of Theorem 16.6): for square-integrable martingale differences `x` (with uniformly integrable
squares) and `y` (with `E y_k² ≤ σ²`) relative to the same filtration, for all `ε, η > 0` there
is `K₀` such that for every `K ≥ K₀`, eventually `P(|n⁻¹ Σ_m Σ_{k ∈ block m}
(S^x_k − S^x_{p_m}) y_k| ≥ ε) ≤ η`. -/
theorem vsl_E1_small {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹_›}
    {x y : ℕ → Ω → ℝ} (hx : ∀ k, StronglyMeasurable[ℱ (k + 1)] (x k))
    (hxL : ∀ k, MemLp (x k) 2 P) (hx0 : ∀ k, P[x k | ℱ k] =ᵐ[P] 0)
    (hxUI : IsUnifSqIntegrable P x) (hy : ∀ k, StronglyMeasurable[ℱ (k + 1)] (y k))
    (hyL : ∀ k, MemLp (y k) 2 P) (hy0 : ∀ k, P[y k | ℱ k] =ᵐ[P] 0) {σ2 : ℝ}
    (hσ : ∀ k, ∫ ω, y k ω ^ 2 ∂P ≤ σ2) :
    ∀ ε > 0, ∀ η > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop,
      P.real {ω | ε ≤ |vslE1 x y K n ω|} ≤ η := by
  intro ε hε η hη
  have hσ0 : 0 ≤ σ2 := (integral_nonneg fun ω => sq_nonneg _).trans (hσ 0)
  set θ : ℝ := min 1 (η * ε ^ 2 / (2 * (σ2 + 1))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ2 : θ ^ 2 * σ2 / ε ^ 2 ≤ η / 2 := by
    have h1 : θ ^ 2 ≤ η * ε ^ 2 / (2 * (σ2 + 1)) := by
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have : θ ^ 2 ≤ θ := by nlinarith
      exact this.trans (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]
    calc θ ^ 2 * σ2 ≤ η * ε ^ 2 / (2 * (σ2 + 1)) * σ2 := mul_le_mul_of_nonneg_right h1 hσ0
      _ ≤ η * ε ^ 2 / (2 * (σ2 + 1)) * (σ2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 * ε ^ 2 := by field_simp
  obtain ⟨δ, hδ, N, hN⟩ := modulus_condition_polygonal_of_blocks P
    (fun k ω => ∑ i ∈ range k, x i ω) (martingale_block_condition hx hxL hx0 hxUI) θ hθ0
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / δ)
  refine ⟨K₀ + 1, fun K hK => ?_⟩
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKδ : 2 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hKr]
    have : (K₀ : ℝ) + 1 ≤ K := by exact_mod_cast hK
    rw [div_lt_iff₀ hδ] at hK₀
    nlinarith
  filter_upwards [eventually_ge_atTop (max N K)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := hKpos.trans_le hnK
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set p := vslBlk n K with hp
  have hpm : Monotone p := vsl_blk_mono n K
  set c : ℝ := θ * √(n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set d : ℕ → Ω → ℝ := fun k ω => ∑ m ∈ range K, if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0 with hd
  have hdm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := by
    intro k
    refine Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
    by_cases h : k ∈ Ico (p m) (p (m + 1))
    · simp only [h, ↓reduceIte]
      exact (vsl_term_props hx hy hyL hy0 (mem_Ico.1 h).1 hc0 (1 / (n : ℝ))).1
    · simp only [h, ↓reduceIte]
      exact stronglyMeasurable_const
  have hterm : ∀ k m, MemLp (fun ω => if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0) 2 P ∧ P[fun ω => if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0 | ℱ k] =ᵐ[P] 0 := by
    intro k m
    by_cases h : k ∈ Ico (p m) (p (m + 1))
    · simp only [h, ↓reduceIte]
      have := vsl_term_props hx hy hyL hy0 (mem_Ico.1 h).1 hc0 (1 / (n : ℝ))
      exact ⟨this.2.1, this.2.2.1⟩
    · simp only [h, ↓reduceIte]
      exact ⟨MemLp.zero, by rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]⟩
  have hdL : ∀ k, MemLp (d k) 2 P := fun k => memLp_finsetSum _ fun m _ => (hterm k m).1
  have hd0 : ∀ k, P[d k | ℱ k] =ᵐ[P] 0 := by
    intro k
    have e1 : d k = ∑ m ∈ range K, fun ω => if k ∈ Ico (p m) (p (m + 1)) then
        (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
        else 0 := by
      funext ω
      simp [hd, Finset.sum_apply]
    rw [e1]
    refine (condExp_finsetSum (fun m _ => (hterm k m).1.integrable one_le_two) _).trans ?_
    filter_upwards [ae_all_iff.2 fun m => (hterm k m).2] with ω hω
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun m _ => hω m
  have hdb : ∀ k ω, |d k ω| ≤ 1 / (n : ℝ) * c * |y k ω| := by
    intro k ω
    refine vsl_sum_ite_block_abs_le hpm k K _ (by positivity) fun m => ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vsl_abs_clip_le hc0 _) (by positivity)) (abs_nonneg _)
  have hd2 : ∀ k, ∫ ω, d k ω ^ 2 ∂P ≤ θ ^ 2 * σ2 / n := by
    intro k
    have hpt : ∀ ω, d k ω ^ 2 ≤ θ ^ 2 / n * y k ω ^ 2 := by
      intro ω
      have h1 := hdb k ω
      have h2 : (1 / (n : ℝ) * c) ^ 2 = θ ^ 2 / n := by
        rw [hc, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
      calc d k ω ^ 2 = |d k ω| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (n : ℝ) * c * |y k ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = θ ^ 2 / n * y k ω ^ 2 := by rw [mul_pow, h2, sq_abs]
    calc ∫ ω, d k ω ^ 2 ∂P ≤ ∫ ω, θ ^ 2 / n * y k ω ^ 2 ∂P :=
          integral_mono (hdL k).integrable_sq ((hyL k).integrable_sq.const_mul _) hpt
      _ = θ ^ 2 / n * ∫ ω, y k ω ^ 2 ∂P := integral_const_mul _ _
      _ ≤ θ ^ 2 / n * σ2 := mul_le_mul_of_nonneg_left (hσ k) (by positivity)
      _ = θ ^ 2 * σ2 / n := by ring
  have hKol := measureReal_sup_abs_ge_le_sq hdm hdL hd0 hε n
  have hA : P.real {ω | ε ≤ (range (n + 1)).sup' nonempty_range_add_one
      fun j => |∑ i ∈ range j, d i ω|} ≤ η / 2 := by
    refine hKol.trans ?_
    refine le_trans ?_ hθ2
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc ∑ k ∈ range n, ∫ ω, d k ω ^ 2 ∂P ≤ ∑ _k ∈ range n, θ ^ 2 * σ2 / n :=
          Finset.sum_le_sum fun k _ => hd2 k
      _ = θ ^ 2 * σ2 := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hB : P.real {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ *
      ∑ i ∈ range k, x i ω)) δ} ≤ η / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hnN)
  have hsub : {ω | ε ≤ |vslE1 x y K n ω|} ⊆ {ω | ε ≤ (range (n + 1)).sup'
      nonempty_range_add_one fun j => |∑ i ∈ range j, d i ω|} ∪
      {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω)) δ} := by
    intro ω hω
    by_cases hmod : θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ *
        ∑ i ∈ range k, x i ω)) δ
    · exact Or.inr hmod
    left
    have hmod' := not_le.1 hmod
    have hbd : ∀ m ∈ range K, ∀ k ∈ Ico (p m) (p (m + 1)),
        |∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω| ≤ c := by
      intro m hm k hk
      have hm' := mem_range.1 hm
      have hk' := mem_Ico.1 hk
      have hkn : k ≤ n := (hk'.2.le.trans (vsl_blk_le n hKpos (by omega)))
      have hpn : p m ≤ n := hk'.1.trans hkn
      set X := polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω) with hX
      have hgap := vsl_blk_gap n K m
      have hdist : |((⟨(k : ℝ) / n, natCast_div_mem_unitInterval hkn⟩ : unitInterval) : ℝ) -
          ((⟨(p m : ℝ) / n, natCast_div_mem_unitInterval hpn⟩ : unitInterval) : ℝ)| ≤ δ := by
        simp only
        rw [← sub_div, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
        have hk1 : (k : ℝ) + 1 ≤ p (m + 1) := by exact_mod_cast hk'.2
        have hk2 : (p m : ℝ) ≤ k := by exact_mod_cast hk'.1
        rw [abs_of_nonneg (by linarith)]
        have h3 : (n : ℝ) / K + 1 ≤ 2 / K * n := by
          have : (K : ℝ) ≤ n := by exact_mod_cast hnK
          rw [div_add_one hKr.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hKr]
          linarith
        nlinarith
      have h := abs_sub_le_modulus' X hdist
      rw [hX, polygonal_grid _ hkn, polygonal_grid _ hpn, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hnr))] at h
      have h' : (√(n : ℝ))⁻¹ * |∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω| ≤ θ :=
        h.trans hmod'.le
      rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hnr)] at h'
      rw [hc]
      linarith
    have heq : ∑ i ∈ range n, d i ω = vslE1 x y K n ω := by
      simp only [hd]
      rw [Finset.sum_comm]
      unfold vslE1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hsubset : Ico (p m) (p (m + 1)) ⊆ range n := fun k hk => mem_range.2
        ((mem_Ico.1 hk).2.trans_le (vsl_blk_le n hKpos (by have := mem_range.1 hm; omega)))
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsubset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [vsl_clip_eq (hbd m hm k hk)]
      ring
    have hω' : ε ≤ |vslE1 x y K n ω| := hω
    change ε ≤ _
    refine hω'.trans ?_
    rw [← heq]
    exact le_sup' (fun j => |∑ i ∈ range j, d i ω|) (mem_range.2 (Nat.lt_succ_self n))
  calc P.real {ω | ε ≤ |vslE1 x y K n ω|} ≤ P.real ({ω | ε ≤ (range (n + 1)).sup'
        nonempty_range_add_one fun j => |∑ i ∈ range j, d i ω|} ∪
        {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω)) δ}) :=
        measureReal_mono hsub
    _ ≤ η / 2 + η / 2 := (measureReal_union_le _ _).trans (add_le_add hA hB)
    _ = η := add_halves η

/-! ### The decomposition of the sample covariance and the interpolation error -/

omit [MeasurableSpace Ω] in
/-- **Block decomposition** of the discrete stochastic integral: for `K > 0`,
`n⁻¹ Σ_{k<n} S^x_k y_k = n⁻¹ Σ_{m<K} S^x_{p_m}(S^y_{p_{m+1}} − S^y_{p_m}) + E1`. -/
theorem vsl_sxe_decomp (x y : ℕ → Ω → ℝ) {K : ℕ} (hK : 0 < K) (n : ℕ) (ω : Ω) :
    (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, x i ω) * y k ω =
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), x i ω) *
        (∑ i ∈ range (vslBlk n K (m + 1)), y i ω - ∑ i ∈ range (vslBlk n K m), y i ω) +
      vslE1 x y K n ω := by
  unfold vslE1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [← vsl_blk_self n hK, vsl_sum_blocks (vsl_blk_mono n K) (vsl_blk_zero n K)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ (vsl_blk_mono n K (Nat.le_succ m)), add_sub_cancel_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The interpolation error** (deterministic): if the increments of `s_a`, `s_b` up to `n` are
at most `μ`, the Riemann sum of the polygonal paths on the grid `m/K` differs from the sum over
the grid indices `p_m = ⌊nm/K⌋` by at most `2Kμ(‖X_a‖ + ‖X_b‖)`. -/
theorem vsl_E2_le (n : ℕ) {K : ℕ} (hK : 0 < K) (sa sb : ℕ → ℝ) {μ : ℝ}
    (hμa : ∀ k ≤ n, |sa (k + 1) - sa k| ≤ μ) (hμb : ∀ k ≤ n, |sb (k + 1) - sb k| ≤ μ) :
    |sti_riemann K (polygonal n sa) (polygonal n sb) - ∑ m ∈ range K, sa (vslBlk n K m) *
      (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m))| ≤
      K * (2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖)) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hμa 0 (Nat.zero_le n))
  have hval : ∀ (s : ℕ → ℝ), (∀ k ≤ n, |s (k + 1) - s k| ≤ μ) → ∀ m ≤ K,
      |pathExt (polygonal n s) (sti_grid K m) - s (vslBlk n K m)| ≤ μ := by
    intro s hs m hm
    have hg := sti_grid_mem hm
    rw [vsi_pathExt_eq _ hg]
    have h := vfc_abs_polygonal_sub_floor_le n s ⟨sti_grid K m, hg⟩
    have he : ⌊(n : ℝ) * ((⟨sti_grid K m, hg⟩ : unitInterval) : ℝ)⌋₊ = vslBlk n K m := rfl
    rw [he] at h
    exact h.trans (hs _ (vsl_blk_le n hK hm))
  have hgrid : ∀ (s : ℕ → ℝ) (m : ℕ), m ≤ K → |s (vslBlk n K m)| ≤ ‖polygonal n s‖ := by
    intro s m hm
    have hp := vsl_blk_le n hK hm
    rw [← polygonal_grid s hp, ← Real.norm_eq_abs]
    exact (polygonal n s).norm_coe_le_norm _
  unfold sti_riemann
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (K : ℝ) * (2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖)) =
    ∑ _m ∈ range K, 2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖) by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmK : m + 1 ≤ K := mem_range.1 hm
  set A := pathExt (polygonal n sa) (sti_grid K m)
  set B1 := pathExt (polygonal n sb) (sti_grid K (m + 1))
  set B0 := pathExt (polygonal n sb) (sti_grid K m)
  have hA := hval sa hμa m (by omega)
  have hB1 := hval sb hμb (m + 1) hmK
  have hB0 := hval sb hμb m (by omega)
  have hsa := hgrid sa m (by omega)
  have hB1n : |B1| ≤ ‖polygonal n sb‖ := abs_pathExt_le _ _
  have hB0n : |B0| ≤ ‖polygonal n sb‖ := abs_pathExt_le _ _
  have e : A * (B1 - B0) - sa (vslBlk n K m) * (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m)) =
      (A - sa (vslBlk n K m)) * (B1 - B0) + sa (vslBlk n K m) *
        ((B1 - sb (vslBlk n K (m + 1))) - (B0 - sb (vslBlk n K m))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |B1 - B0| ≤ 2 * ‖polygonal n sb‖ := (abs_sub _ _).trans (by linarith)
  have h2 : |(B1 - sb (vslBlk n K (m + 1))) - (B0 - sb (vslBlk n K m))| ≤ 2 * μ :=
    (abs_sub _ _).trans (by linarith)
  have hn1 : 0 ≤ ‖polygonal n sb‖ := norm_nonneg _
  calc |A - sa (vslBlk n K m)| * |B1 - B0| +
        |sa (vslBlk n K m)| * |B1 - sb (vslBlk n K (m + 1)) - (B0 - sb (vslBlk n K m))|
      ≤ μ * (2 * ‖polygonal n sb‖) + ‖polygonal n sa‖ * (2 * μ) :=
        add_le_add (mul_le_mul hA h1 (abs_nonneg _) hμ0)
          (mul_le_mul hsa h2 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖) := by ring

omit [MeasurableSpace Ω] in
/-- Convergence in probability in a finite product of seminormed groups is coordinatewise. -/
theorem vsl_tendstoInMeasure_pi [MeasurableSpace Ω] {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {Q : Measure Ω} {f : ℕ → Ω → (i : κ) → E i}
    {g : Ω → (i : κ) → E i}
    (h : ∀ i, TendstoInMeasure Q (fun n ω => f n ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure Q f atTop g := by
  have h' := fun i => tendstoInMeasure_iff_norm.1 (h i)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hle : ∀ n, Q {ω | ε ≤ ‖f n ω - g ω‖} ≤ ∑ i, Q {ω | ε ≤ ‖f n ω i - g ω i‖} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le Q _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    exact absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 fun i => by simpa using hne i))
  have hs : Tendsto (fun n => ∑ i, Q {ω | ε ≤ ‖f n ω i - g ω i‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) fun i _ => h' i ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle

/-! ### Theorem 16.6, vector case -/

variable {ι : Type*}

/-- `n⁻¹ Σ_{k<n} S_k e_k'` (rows indexed by `S`, columns by `e`), `S_k = e_0 + ⋯ + e_{k−1}`. -/
noncomputable def vslSxe (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * e k ω b

/-- The Riemann matrix `Σ_{i<N} F(i/N)(F((i+1)/N) − F(i/N))'` of a vector path. -/
noncomputable def vslRiem (N : ℕ) (F : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => sti_riemann N (F a) (F b)

/-- `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ` for `B = AW`. -/
noncomputable def vslIto [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (W : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => ∑ l, ∑ m, A a l * A b m * vsiIto W l m

/-- The Riemann matrix is a continuous functional of the path. -/
theorem vsl_continuous_riem (N : ℕ) : Continuous (vslRiem (ι := ι) N) := by
  unfold vslRiem
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h := (vsi_continuous_riemann N).comp
    ((continuous_apply (A := fun _ : ι => C(unitInterval, ℝ)) a).prodMk (continuous_apply b))
  exact h

/-- The vector sample covariance `n⁻¹ Σ S_k e_k'` is measurable. -/
theorem vsl_measurable_sxe {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (n : ℕ) :
    Measurable (vslSxe e n) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).mul
        ((measurable_pi_apply b).comp (he k)))

omit [MeasurableSpace Ω] in
/-- Convergence in probability to a random limit is convergence of the difference to zero. -/
theorem vsl_tendstoInMeasure_sub_iff [MeasurableSpace Ω] {E : Type*} [SeminormedAddCommGroup E]
    {Q : Measure Ω} {f : ℕ → Ω → E} {g : Ω → E} :
    TendstoInMeasure Q f atTop g ↔ TendstoInMeasure Q (fun n ω => f n ω - g ω) atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero]

/-- **The interpolation error tends to zero in probability**: for fixed `K > 0`,
`R_K(S_n^{(a)}, S_n^{(b)}) − n⁻¹ Σ_{m<K} S^a_{p_m}(S^b_{p_{m+1}} − S^b_{p_m}) →p 0`. -/
theorem vsl_E2_tendsto [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P)
    (hOp : IsOpOne P (vfcPsp e)) {K : ℕ} (hK : 0 < K) (a b : ι) :
    TendstoInMeasure P (fun n ω => sti_riemann K (vfcPsp e n ω a) (vfcPsp e n ω b) -
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), e i ω a) *
        (∑ i ∈ range (vslBlk n K (m + 1)), e i ω b - ∑ i ∈ range (vslBlk n K m), e i ω b))
      atTop 0 := by
  set μ : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ *
    (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) with hμ
  have hμm : ∀ n, Measurable (μ n) := fun n => measurable_const.mul (by
    have := Finset.measurable_sup' (s := range (n + 1)) nonempty_range_add_one
      (f := fun k ω => ‖e k ω‖) fun k _ => (he k).norm
    convert this using 1
    funext ω
    rw [Finset.sup'_apply])
  have hμ0 : TendstoInMeasure P μ atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hμm n).aestronglyMeasurable) ?_
    filter_upwards [vfc_max_small he hst herg hL] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / 2) (by positivity)).and
      (eventually_gt_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hb, hn0⟩ := hN n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, hμ]
    simp only
    rw [abs_of_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans
      (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n)))))]
    have hsup : (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) ≤
        ε / 2 * √(n : ℝ) := by
      refine sup'_le _ _ fun k hk => ?_
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
        rw [Real.norm_eq_abs]; exact hb c k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    calc (√(n : ℝ))⁻¹ * (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖)
        ≤ (√(n : ℝ))⁻¹ * (ε / 2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hv : IsOpOne P (fun n ω => ‖vfcPsp e n ω‖) := fun ε hε =>
    (hOp ε hε).imp fun M h => by simpa using h
  have hprod := stochorder_isop_mul_isOpOne hμ0 hv
  have hprod4 : TendstoInMeasure P (fun n ω => 4 * K * (μ n ω * ‖vfcPsp e n ω‖)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hprod (g := fun x => 4 * K * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  refine vfc_tendstoInMeasure_of_abs_le hprod4 fun n ω => ?_
  set sa : ℕ → ℝ := fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ) with hsa
  set sb : ℕ → ℝ := fun k => (∑ i ∈ range k, e i ω b) / √(n : ℝ) with hsb
  have hinc : ∀ (c : ι), ∀ k ≤ n, |(∑ i ∈ range (k + 1), e i ω c) / √(n : ℝ) -
      (∑ i ∈ range k, e i ω c) / √(n : ℝ)| ≤ μ n ω := by
    intro c k hk
    rw [← sub_div, sum_range_succ, add_sub_cancel_left, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul, hμ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_le_pi_norm (e k ω) c).trans ?_
    exact le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.lt_succ_of_le hk))
  have h := vsl_E2_le n hK sa sb (hinc a) (hinc b)
  have hD : ∑ m ∈ range K, sa (vslBlk n K m) * (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m)) =
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), e i ω a) *
        (∑ i ∈ range (vslBlk n K (m + 1)), e i ω b - ∑ i ∈ range (vslBlk n K m), e i ω b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hsa, hsb]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hs : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast h0)).ne'
      field_simp
      rw [hs]
      ring
  rw [← hD]
  have hna : ‖polygonal n sa‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) a
  have hnb : ‖polygonal n sb‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) b
  have hμn : 0 ≤ μ n ω := mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n))))
  refine h.trans ?_
  calc (K : ℝ) * (2 * μ n ω * (‖polygonal n sa‖ + ‖polygonal n sb‖))
      ≤ K * (2 * μ n ω * (‖vfcPsp e n ω‖ + ‖vfcPsp e n ω‖)) := by gcongr
    _ = 4 * K * (μ n ω * ‖vfcPsp e n ω‖) := by ring

/-- Hansen, **Theorem 16.6** (p. 559), the basic application in the vector case: let
`(e_t, ℱ_t)` be a strictly stationary and ergodic vector martingale difference sequence with
`Σ = E e_t e_t' < ∞`, `S_k = e_0 + ⋯ + e_{k−1}`, and `AAᵀ = Σ`. Then, jointly with the
partial-sum process `S_n(r)` (Theorem 16.1), `n⁻¹ Σ_{k<n} S_k e_k' ⇒ ∫₀¹ B dB'` with `B = AW`, a
Brownian motion with covariance `Σ`, and `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ` (Definition 16.4,
`vsiIto`). Only second moments are assumed. -/
theorem theorem_16_6_vec [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp e n ω, vslSxe e n ω)) atTop
      (fun W => (vfcLin A W, vslIto A W)) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  have hF := theorem_16_1_vec hmds hst herg hL hA
  have hOp : IsOpOne P (vfcPsp e) := stochorder_isOpOne_of_tendstoInDistribution hF
  have hIm : ∀ l m, AEMeasurable (fun W : ι → C(unitInterval, ℝ) => vsiIto W l m)
      (vfcWiener ι) := fun l m =>
    (vsi_ito_dyadic l m).aemeasurable fun j =>
      (vsi_measurable_riemann _ (measurable_pi_apply l) (measurable_pi_apply m)).aemeasurable
  have hZm : AEMeasurable (fun W => (vfcLin A W, vslIto A W)) (vfcWiener ι) :=
    (vfc_continuous_lin A).measurable.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun a =>
      aemeasurable_pi_iff.2 fun b => Finset.aemeasurable_fun_sum _ fun l _ =>
        Finset.aemeasurable_fun_sum _ fun m _ => (hIm l m).const_mul _)
  refine vsl_tendstoInDistribution_of_approx
    (Yj := fun j n ω => (vfcPsp e n ω, vslRiem (2 ^ j) (vfcPsp e n ω)))
    (Zj := fun j W => (vfcLin A W, vslRiem (2 ^ j) (vfcLin A W)))
    (fun n => ((vfc_measurable_psp he n).prodMk (vsl_measurable_sxe he n)).aemeasurable) hZm
    (fun j => hF.continuous_comp (g := fun F => (F, vslRiem (2 ^ j) F))
      (continuous_id.prodMk (vsl_continuous_riem _))) ?_ ?_
  · -- the Riemann sums of `B` converge to `∫ B dB'`
    have h2 : TendstoInMeasure (vfcWiener ι) (fun j W => vslRiem (2 ^ j) (vfcLin A W)) atTop
        (vslIto A) := by
      refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
      rw [vsl_tendstoInMeasure_sub_iff]
      have e1 : ∀ (j : ℕ) (W : ι → C(unitInterval, ℝ)), vslRiem (2 ^ j) (vfcLin A W) a b -
          vslIto A W a b = ∑ l, ∑ m, A a l * A b m *
            (sti_riemann (2 ^ j) (W l) (W m) - vsiIto W l m) := by
        intro j W
        simp only [vslRiem, vslIto, vsi_riemann_lin, ← Finset.sum_sub_distrib, mul_sub]
      simp only [e1]
      refine slutsky_isop_finset_sum _ fun l _ => slutsky_isop_finset_sum _ fun m _ => ?_
      have h := theorem_6_6 (c := (0 : ℝ)) (vsl_tendstoInMeasure_sub_iff.1 (vsi_ito_dyadic l m))
        (g := fun x => A a l * A b m * x) (by fun_prop)
      simp only [mul_zero] at h
      exact h
    rw [tendstoInMeasure_iff_norm] at h2 ⊢
    intro ε hε
    refine (h2 ε hε).congr fun j => ?_
    congr 1
    ext W
    simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
  · -- the approximation condition
    intro ε hε η hη
    set q : ℕ := Fintype.card ι * Fintype.card ι with hq
    set η' : ℝ := η / (2 * (q + 1)) with hη'
    have hη'0 : 0 < η' := by positivity
    have hE1 : ∀ a b : ι, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop, P.real {ω | ε / 2 ≤
        |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) K n ω|} ≤ η' := fun a b =>
      vsl_E1_small (hmds a).1 (fun k => hLk k a) (hmds a).2.2
        (isUnifSqIntegrable_of_identDistrib ((measurable_pi_apply a).comp (he 0)) (hL a)
          fun k => vfc_identDistrib_coord he hst k a)
        (hmds b).1 (fun k => hLk k b) (hmds b).2.2 (σ2 := ∫ ω, e 0 ω b ^ 2 ∂P)
        (fun k => le_of_eq
          ((vfc_identDistrib_coord he hst k b).comp (measurable_id.pow_const 2)).integral_eq)
        (ε / 2) (by positivity) η' hη'0
    choose K₀ hK₀ using hE1
    refine ⟨Finset.univ.sup fun p : ι × ι => K₀ p.1 p.2, fun j hj => ?_⟩
    have hKj : ∀ a b, K₀ a b ≤ 2 ^ j := fun a b =>
      (Finset.le_sup (f := fun p : ι × ι => K₀ p.1 p.2) (Finset.mem_univ (a, b))).trans
        (hj.trans j.lt_two_pow_self.le)
    have hKpos : 0 < 2 ^ j := by positivity
    set E2 : ι → ι → ℕ → Ω → ℝ := fun a b n ω =>
      sti_riemann (2 ^ j) (vfcPsp e n ω a) (vfcPsp e n ω b) - (1 / (n : ℝ)) *
        ∑ m ∈ range (2 ^ j), (∑ i ∈ range (vslBlk n (2 ^ j) m), e i ω a) *
          (∑ i ∈ range (vslBlk n (2 ^ j) (m + 1)), e i ω b -
            ∑ i ∈ range (vslBlk n (2 ^ j) m), e i ω b) with hE2
    have hE2s : ∀ a b, ∀ᶠ n in atTop, P.real {ω | ε / 2 ≤ |E2 a b n ω|} ≤ η' := by
      intro a b
      have h := vsl_E2_tendsto he hst herg hL hOp hKpos a b
      rw [tendstoInMeasure_iff_measureReal_norm] at h
      filter_upwards [(h (ε / 2) (by positivity)).eventually (ge_mem_nhds hη'0)] with n hn
      simpa [hE2, Real.norm_eq_abs] using hn
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
      hK₀ a b (2 ^ j) (hKj a b), eventually_all.2 fun a => eventually_all.2 fun b =>
      hE2s a b] with n h1 h2
    have hsub : {ω | ε ≤ ‖(vfcPsp e n ω, vslSxe e n ω) -
        (vfcPsp e n ω, vslRiem (2 ^ j) (vfcPsp e n ω))‖} ⊆ ⋃ a, ⋃ b,
        ({ω | ε / 2 ≤ |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω|} ∪
          {ω | ε / 2 ≤ |E2 a b n ω|}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _)] at hω
      by_contra hne
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
        not_le] at hne
      refine absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 fun a =>
        (pi_norm_lt_iff hε).2 fun b => ?_))
      have hdec := vsl_sxe_decomp (fun k ω => e k ω a) (fun k ω => e k ω b) hKpos n ω
      have heq : (vslSxe e n ω - vslRiem (2 ^ j) (vfcPsp e n ω)) a b =
          vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω - E2 a b n ω := by
        simp only [Pi.sub_apply, vslSxe, vslRiem, hE2]
        rw [hdec]
        ring
      rw [heq, Real.norm_eq_abs]
      obtain ⟨hn1, hn2⟩ := hne a b
      calc |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω - E2 a b n ω|
          ≤ |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω| + |E2 a b n ω| :=
            abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add hn1 hn2
        _ = ε := add_halves ε
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ a, ∑ b, P.real ({ω | ε / 2 ≤
          |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω|} ∪
          {ω | ε / 2 ≤ |E2 a b n ω|})
        ≤ ∑ _a : ι, ∑ _b : ι, (η' + η') := Finset.sum_le_sum fun a _ => Finset.sum_le_sum
          fun b _ => (measureReal_union_le _ _).trans (add_le_add (h1 a b) (h2 a b))
      _ = q * (2 * η') := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq]
          push_cast
          ring
      _ ≤ η := by
          rw [hη']
          have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          rw [show (q : ℝ) * (2 * (η / (2 * (q + 1)))) = η * (q / (q + 1)) by field_simp]
          exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Almost sure invertibility of `∫₀¹ W W'`

Hansen, *Econometrics*, §16.16–16.21: the limits of the least-squares estimators in cointegrating
regressions (Theorems 16.16 and 16.22) are of the form `(∫BB')⁻¹ ∫B dB'` and use, implicitly,
that the Gram matrix `∫₀¹ B B'` of a (nondegenerate) vector Brownian motion is almost surely
invertible. This file proves it.

* `vgr_ae_det_ne_zero`: for a standard `m`-dimensional Brownian motion `W` (`vfcWiener ι`),
  `det (∫₀¹ W W') ≠ 0` almost surely.
* `vgr_ae_det_lin_ne_zero`: the same for `B = AW` with `det A ≠ 0` (Hansen's `B = Σ^{1/2} W`),
  since `∫BB' = A (∫WW') Aᵀ` (`vgr_gram_lin`).

Proof. (1) For the grid `t_i = (i + 1)/K` and `u ≠ 0`, `Σ_{i,j} u_i u_j min(t_i, t_j) =
K⁻¹ Σ_l (Σ_{i ≥ l} u_i)² > 0` (`vgr_grid_var_pos`). (2) A finite-dimensional subspace of
`C[0,1]` is Wiener-null (`vgr_span_null`): its image under `f ↦ (f(t_i))_{i < K}`, `K` larger
than its dimension, is killed by a nonzero functional `u`, so it lies in `{Σ_i u_i f(t_i) = 0}`,
an event of probability `N(0, v){0} = 0` with `v > 0` by (1). (3) If `det ∫WW' = 0` then
`∫(Σ_a v_a W_a)² = v'(∫WW')v = 0` for some `v ≠ 0`, so `Σ_a v_a W_a = 0`; normalising by the
largest `|v_b|`, `W` lies in the closed set `vgrDepSet ι b` (`vgr_det_eq_zero_mem_depSet`).
(4) Splitting `W` into `W_b` and the other coordinates (a product measure), each slice of
`vgrDepSet ι b` lies in the span of the other coordinates, Wiener-null by (2); Fubini
(`vgr_depSet_null`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

/-! ### Bilinearity of `∫fg` -/

/-- The extension of a finite linear combination of paths is the linear combination of the
extensions. -/
theorem vgr_pathExt_sum {κ : Type*} [Fintype κ] (c : κ → ℝ) (f : κ → C(unitInterval, ℝ))
    (r : ℝ) : pathExt (∑ a, c a • f a) r = ∑ a, c a * pathExt (f a) r := by
  simp only [pathExt, Set.IccExtend_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Bilinearity of `∫fg`: `∫(Σ_a c_a f_a)(Σ_b d_b g_b) = Σ_{a,b} c_a d_b ∫f_a g_b`. -/
theorem vgr_cross_sum {κ κ' : Type*} [Fintype κ] [Fintype κ'] (c : κ → ℝ)
    (f : κ → C(unitInterval, ℝ)) (d : κ' → ℝ) (g : κ' → C(unitInterval, ℝ)) :
    spr_cross (∑ a, c a • f a) (∑ b, d b • g b) =
      ∑ a, ∑ b, c a * d b * spr_cross (f a) (g b) := by
  unfold spr_cross
  simp only [vgr_pathExt_sum, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun a _ => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext r
      ring
    · exact ((continuous_const.mul (continuous_pathExt _)).mul
        (continuous_const.mul (continuous_pathExt _))).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun b _ => (continuous_const.mul (continuous_pathExt _)).mul
      (continuous_const.mul (continuous_pathExt _))).intervalIntegrable _ _

/-- The Gram matrix of `AW` is `A (∫WW') Aᵀ`. -/
theorem vgr_gram_lin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (W : ι → C(unitInterval, ℝ)) :
    (Matrix.of fun a b => spr_cross (vfcLin A W a) (vfcLin A W b)) =
      A * (Matrix.of fun a b => spr_cross (W a) (W b)) * Aᵀ := by
  ext a b
  simp only [Matrix.of_apply, vfcLin, vgr_cross_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

/-! ### Positivity of the variance on a grid -/

/-- The grid `t_i = (i + 1)/K`, `i < K`, of `K` equally spaced times in `(0, 1]`. -/
noncomputable def vgrGrid (K : ℕ) (i : Fin K) : unitInterval :=
  ⟨(((i : ℕ) : ℝ) + 1) / K, by positivity, by
    have hK : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hi : (i : ℕ) + 1 ≤ K := i.isLt
    rw [div_le_one hK]
    exact_mod_cast hi⟩

/-- On the grid `t_i = (i + 1)/K`, the Brownian variance `Σ_{i,j} u_i u_j min(t_i, t_j)` of
`Σ_i u_i W(t_i)` is strictly positive for `u ≠ 0`: it equals `K⁻¹ Σ_l (Σ_{i ≥ l} u_i)²`. -/
theorem vgr_grid_var_pos {K : ℕ} {u : Fin K → ℝ} (hu : u ≠ 0) :
    0 < ∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hu
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt i0.isLt
  have hg : ∀ i, (vgrGrid K i : ℝ) = (((i : ℕ) : ℝ) + 1) / K := fun _ => rfl
  have hc : ∀ m : Fin K, ∑ l : Fin K, (if l ≤ m then (1 : ℝ) else 0) = ((m : ℕ) : ℝ) + 1 := by
    intro m
    rw [Finset.sum_boole, Finset.filter_ge_eq_Iic, Fin.card_Iic]
    push_cast
    ring
  have hmin : ∀ i j : Fin K, min (vgrGrid K i : ℝ) (vgrGrid K j) =
      ∑ l : Fin K, (1 / (K : ℝ)) *
        ((if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0)) := by
    intro i j
    rw [← Finset.mul_sum]
    rcases le_total i j with h | h
    · have e : ∀ l : Fin K, (if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0) =
          if l ≤ i then (1 : ℝ) else 0 := by
        intro l
        by_cases h1 : l ≤ i
        · simp [h1, h1.trans h]
        · simp [h1]
      have hij : ((i : ℕ) : ℝ) ≤ (j : ℕ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 h)
      rw [hg, hg, min_eq_left (div_le_div_of_nonneg_right (by linarith) hK.le),
        Finset.sum_congr rfl fun l _ => e l, hc]
      ring
    · have e : ∀ l : Fin K, (if l ≤ i then (1 : ℝ) else 0) * (if l ≤ j then (1 : ℝ) else 0) =
          if l ≤ j then (1 : ℝ) else 0 := by
        intro l
        by_cases h1 : l ≤ j
        · simp [h1, h1.trans h]
        · simp [h1]
      have hij : ((j : ℕ) : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 h)
      rw [hg, hg, min_eq_right (div_le_div_of_nonneg_right (by linarith) hK.le),
        Finset.sum_congr rfl fun l _ => e l, hc]
      ring
  have hsum : ∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j) =
      (1 / (K : ℝ)) * ∑ l : Fin K, (∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i) ^ 2 := by
    simp only [hmin, Finset.mul_sum, sq, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (univ.filter fun i => u i ≠ 0) id
    ⟨i0, by simpa using hi0⟩
  have hl' : u l ≠ 0 := (Finset.mem_filter.1 hl).2
  have hT : ∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i = u l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil
      by_cases hli : l ≤ i
      · have hlt : l < i := lt_of_le_of_ne hli (Ne.symm hil)
        have h0 : u i = 0 := by
          by_contra hne
          exact absurd (hmax i (Finset.mem_filter.2 ⟨mem_univ _, hne⟩)) (not_le.2 hlt)
        simp [h0]
      · simp [hli]
    · intro h
      exact absurd (mem_univ l) h
  rw [hsum]
  refine mul_pos (one_div_pos.2 hK) ?_
  calc (0 : ℝ) < (∑ i, (if l ≤ i then (1 : ℝ) else 0) * u i) ^ 2 := by
        rw [hT]
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hl'))
    _ ≤ ∑ l' : Fin K, (∑ i, (if l' ≤ i then (1 : ℝ) else 0) * u i) ^ 2 :=
        Finset.single_le_sum (f := fun l' : Fin K => (∑ i, (if l' ≤ i then (1 : ℝ) else 0) *
          u i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)

/-! ### Finite-dimensional subspaces are Wiener-null -/

/-- **Finite-dimensional subspaces of `C[0,1]` are Wiener-null**: for finitely many paths
`w_a`, `P(W ∈ span{w_a}) = 0`. -/
theorem vgr_span_null [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {κ : Type*} [Finite κ] (w : κ → C(unitInterval, ℝ)) :
    (wienerMeasure : Measure C(unitInterval, ℝ))
      (Submodule.span ℝ (Set.range w) : Set C(unitInterval, ℝ)) = 0 := by
  have := Fintype.ofFinite κ
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨K, hK⟩ : ∃ K, K = Fintype.card κ + 1 := ⟨_, rfl⟩
  let E : C(unitInterval, ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun f i => f (vgrGrid K i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hVlt : (Submodule.span ℝ (Set.range w)).map E < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 : Module.finrank ℝ ((Submodule.span ℝ (Set.range w)).map E) ≤ Fintype.card κ := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact finrank_range_le_card (E ∘ w)
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨φ, hφ0, hle⟩ := ((Submodule.span ℝ (Set.range w)).map E).exists_le_ker_of_lt_top hVlt
  obtain ⟨u, hu⟩ : ∃ u : Fin K → ℝ, ∀ i, u i = φ (fun j => if i = j then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hφ : ∀ x : Fin K → ℝ, φ x = ∑ i, x i * u i := fun x =>
    (φ.pi_apply_eq_sum_univ x).trans (Finset.sum_congr rfl fun i _ => by rw [hu, smul_eq_mul])
  have hu0 : u ≠ 0 := by
    intro h
    apply hφ0
    refine LinearMap.ext fun x => ?_
    rw [hφ, LinearMap.zero_apply]
    simp [h]
  have hsub : (Submodule.span ℝ (Set.range w) : Set C(unitInterval, ℝ)) ⊆
      fidiLin (vgrGrid K) u ⁻¹' {0} := by
    intro f hf
    have h1 : E f ∈ LinearMap.ker φ := hle (Submodule.mem_map_of_mem hf)
    rw [LinearMap.mem_ker, hφ] at h1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, fidiLin_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change u i * f (vgrGrid K i) = f (vgrGrid K i) * u i
    ring
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_fidiLin _ _) (measurableSet_singleton 0),
    wienerMeasure_fidiLin]
  have hv : (∑ i, ∑ j, u i * u j * min (vgrGrid K i : ℝ) (vgrGrid K j)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact vgr_grid_var_pos hu0
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  exact measure_singleton 0

/-! ### Linear dependence of the coordinates -/

/-- The vector paths whose coordinates satisfy `Σ_a c_a W_a = 0` for some `c` with `c_b = 1` and
`|c_a| ≤ 1` for all `a`. -/
def vgrDepSet (ι : Type*) [Fintype ι] (b : ι) : Set (ι → C(unitInterval, ℝ)) :=
  {W | ∃ c : ι → ℝ, c b = 1 ∧ (∀ a, c a ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ a, c a • W a = 0}

/-- `vgrDepSet ι b` is closed: the projection of a closed set along the compact set of
admissible coefficient vectors `c`. -/
theorem vgr_isClosed_depSet {ι : Type*} [Fintype ι] (b : ι) : IsClosed (vgrDepSet ι b) := by
  have hKc : IsCompact (Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩ {c | c b = 1}) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_apply b) continuous_const)
  have : CompactSpace ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩ {c | c b = 1}) :=
    isCompact_iff_compactSpace.1 hKc
  have hc : Continuous fun p : ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩
      {c | c b = 1}) × (ι → C(unitInterval, ℝ)) => ∑ a, (p.1 : ι → ℝ) a • p.2 a :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_apply a).comp continuous_snd)
  have hcl := isClosed_eq hc (continuous_const (y := (0 : C(unitInterval, ℝ))))
  have e : vgrDepSet ι b = Prod.snd '' {p : ↥(Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1) ∩
      {c | c b = 1}) × (ι → C(unitInterval, ℝ)) | ∑ a, (p.1 : ι → ℝ) a • p.2 a = 0} := by
    ext W
    constructor
    · rintro ⟨c, hcb, hc1, hcW⟩
      exact ⟨(⟨c, fun a _ => hc1 a, hcb⟩, W), hcW, rfl⟩
    · rintro ⟨⟨⟨c, hcK, hcb⟩, W'⟩, hW', rfl⟩
      exact ⟨c, hcb, fun a => hcK a (Set.mem_univ a), hW'⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hcl

/-- If `det ∫WW' = 0` then the coordinates of `W` are linearly dependent: `W ∈ vgrDepSet ι b`
for some `b`. -/
theorem vgr_det_eq_zero_mem_depSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → C(unitInterval, ℝ))
    (h : (Matrix.of fun a b => spr_cross (W a) (W b)).det = 0) : ∃ b, W ∈ vgrDepSet ι b := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hrow : ∀ a, ∑ b, spr_cross (W a) (W b) * v b = 0 := fun a => by
    have := congrFun hv a
    simpa [Matrix.mulVec, dotProduct] using this
  have hz : spr_cross (∑ a, v a • W a) (∑ b, v b • W b) = 0 := by
    rw [vgr_cross_sum]
    calc ∑ a, ∑ b, v a * v b * spr_cross (W a) (W b) =
        ∑ a, v a * ∑ b, spr_cross (W a) (W b) * v b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = 0 := by simp [hrow]
  have hsq : ∫ r in (0 : ℝ)..1, pathExt (∑ a, v a • W a) r ^ 2 = 0 := by
    rw [← hz]
    unfold spr_cross
    congr 1
    funext r
    ring
  have hzero : ∑ a, v a • W a = 0 := by
    ext t
    have h1 := wiener_eq_zero_of_integral_sq (continuous_pathExt _) hsq t.2
    rw [pathExt_coe] at h1
    simpa using h1
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv0
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ (fun a => |v a|) ⟨i0, mem_univ _⟩
  have hvb : v b ≠ 0 := by
    intro h0
    apply hi0
    have := hb i0 (mem_univ _)
    rw [h0, abs_zero] at this
    simpa using abs_nonpos_iff.1 this
  refine ⟨b, fun a => v a / v b, div_self hvb, fun a => ?_, ?_⟩
  · change v a / v b ∈ Set.Icc (-1) 1
    rw [Set.mem_Icc, ← abs_le, abs_div, div_le_one (abs_pos.2 hvb)]
    exact hb a (mem_univ _)
  · have e : ∑ a, (v a / v b) • W a = (v b)⁻¹ • ∑ a, v a • W a := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    rw [e, hzero, smul_zero]

/-- `vgrDepSet ι b` is null for the vector Wiener measure: given the coordinates other than
`b`, the event forces `W_b` into their (finite-dimensional) span, which is Wiener-null. -/
theorem vgr_depSet_null {ι : Type*} [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] (b : ι) : vfcWiener ι (vgrDepSet ι b) = 0 := by
  classical
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => C(unitInterval, ℝ))
    (fun a => a ≠ b) with he
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ))) (fun a => a ≠ b)
  have hpre : e ⁻¹' (e.symm ⁻¹' vgrDepSet ι b) = vgrDepSet ι b := by
    ext W
    simp
  have hmeas : MeasurableSet (e.symm ⁻¹' vgrDepSet ι b) :=
    e.symm.measurable (vgr_isClosed_depSet b).measurableSet
  change Measure.pi (fun _ : ι => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (vgrDepSet ι b) = 0
  rw [← hpre, hmp.measure_preimage_equiv, Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun y => ?_
  refine measure_mono_null (fun z hz => ?_) (Measure.pi_eval_preimage_null
    (fun _ : {a // ¬ a ≠ b} => (wienerMeasure : Measure C(unitInterval, ℝ)))
    (i := ⟨b, not_not.2 rfl⟩) (vgr_span_null y))
  obtain ⟨c, hcb, -, hsum⟩ := hz
  have hWb : e.symm (y, z) b = z ⟨b, not_not.2 rfl⟩ := dite_eq_right (not_not.2 rfl)
  have hWa : ∀ a (ha : a ≠ b), e.symm (y, z) a = y ⟨a, ha⟩ := fun a ha => dite_eq_left ha
  rw [← Finset.add_sum_erase _ _ (mem_univ b), hcb, one_smul, hWb] at hsum
  change z ⟨b, not_not.2 rfl⟩ ∈ Submodule.span ℝ (Set.range y)
  rw [eq_neg_of_add_eq_zero_left hsum]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha => ?_)
  have hab : a ≠ b := Finset.ne_of_mem_erase ha
  rw [hWa a hab]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, hab⟩, rfl⟩)

/-! ### Almost sure invertibility -/

/-- **`∫₀¹ WW'` is almost surely invertible** for a standard `m`-dimensional Brownian motion `W`
(used implicitly in Hansen, Theorems 16.16 and 16.22). -/
theorem vgr_ae_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ W ∂(vfcWiener ι), (Matrix.of fun a b => spr_cross (W a) (W b)).det ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null (fun W hW => ?_) (measure_iUnion_null fun b => vgr_depSet_null b)
  obtain ⟨b, hb⟩ := vgr_det_eq_zero_mem_depSet W (not_not.1 hW)
  exact Set.mem_iUnion.2 ⟨b, hb⟩

/-- **`∫₀¹ BB'` is almost surely invertible** for `B = AW` with `det A ≠ 0` (a Brownian motion
with nonsingular covariance matrix `Σ = AAᵀ`): `det ∫BB' = (det A)² det ∫WW'`. -/
theorem vgr_ae_det_lin_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] {A : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) :
    ∀ᵐ W ∂(vfcWiener ι),
      (Matrix.of fun a b => spr_cross (vfcLin A W a) (vfcLin A W b)).det ≠ 0 := by
  filter_upwards [vgr_ae_det_ne_zero (ι := ι)] with W hW
  rw [vgr_gram_lin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hW) hA

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-stationary VARs and the Johansen trace statistic: vector limits

Hansen, *Econometrics*, §16.16, Theorem 16.16 (p. 577), and §16.21, Theorem 16.22 (p. 588), for
an `m`-dimensional random walk `Y_k = S_k = e_0 + ⋯ + e_{k−1}` driven by a strictly stationary
ergodic vector martingale difference sequence with `Σ = E e_t e_t' = AAᵀ`, `det A ≠ 0`.

* Joint sample moments (`vur_moments_tendsto`): `(S_n(·), n⁻¹ Σ S_k e_k', n⁻² Σ S_k S_k')
  ⇒ (B, ∫B dB', ∫BB')` with `B = AW` (Theorem 16.6, vector case `theorem_16_6_vec`, and the
  polygonal approximation of the sample second moments).
* Theorem 16.16 for `p = 1` (`theorem_16_16_p1`): the least squares coefficient `Â` of the levels
  VAR `ΔY_t = AY_{t−1} + e_t` with `A = 0` satisfies `nÂ ⇒ (∫dB B')(∫BB')⁻¹
  = A(∫dW W')(∫WW')⁻¹A⁻¹`; Hansen's `Σ^{1/2}(∫dW W')(∫WW')⁻¹Σ^{−1/2}` for `A = Σ^{1/2}`.
* Theorem 16.22 for `r = 0`, Trend Model 1, no lagged differences (`theorem_16_22_trace`): the
  trace statistic `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) = n Σ_j λ̂_j`, the first-order form of
  `LR(0) = −n Σ_j log(1 − λ̂_j)` (Hansen's proof sketch, p. 597, `joh_log_approx`), converges in
  distribution to `tr[∫dW W'(∫WW')⁻¹∫W dW']`, free of `Σ`.

The continuous mapping theorem is applied with a null discontinuity set (F4's `theorem_6_7`):
`∫WW'` is almost surely invertible (`vgr_ae_det_lin_ne_zero`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- `∫₀¹ F F'`, the Gram matrix of a vector path. -/
noncomputable def vurGram (F : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => spr_cross (F a) (F b)

/-- `n⁻² Σ_{k<n} S_k S_k'`. -/
noncomputable def vurSS (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ) ^ 2) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b

/-- `n⁻¹ Σ_{k<n} e_k e_k'`. -/
noncomputable def vurS00 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, e k ω a * e k ω b

/-- The Gram matrix is a continuous functional of the path. -/
theorem vur_continuous_gram : Continuous (vurGram (ι := ι)) := by
  unfold vurGram
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h := spr_continuous_cross.comp
    ((continuous_apply (A := fun _ : ι => C(unitInterval, ℝ)) a).prodMk (continuous_apply b))
  exact h

omit [MeasurableSpace Ω] in
/-- Polygonal approximation of a sample cross moment: for `n > 0` and increments of `s`, `t`
bounded by `μ`, `|∫₀¹ X_s X_t − n⁻¹ Σ_{k<n} s_k t_k| ≤ 2μ(‖X_s‖ + ‖X_t‖)`, `X = polygonal n ·`. -/
theorem vur_cross_sub_le {n : ℕ} (hn : 0 < n) (s t : ℕ → ℝ) {μ : ℝ}
    (hs : ∀ k < n, |s (k + 1) - s k| ≤ μ) (ht : ∀ k < n, |t (k + 1) - t k| ≤ μ) :
    |spr_cross (polygonal n s) (polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, s k * t k| ≤
      2 * μ * (‖polygonal n s‖ + ‖polygonal n t‖) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hs 0 hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := psum_wSqInt_sub hn (s + t)
  have hm := psum_wSqInt_sub hn (s - t)
  rw [polygonal_add] at hp
  rw [polygonal_sub] at hm
  have hD : ∀ u : ℕ → ℝ, (∀ k < n, |u (k + 1) - u k| ≤ 2 * μ) →
      (1 / (n : ℝ)) * ∑ k ∈ range n, |u (k + 1) - u k| ≤ 2 * μ := by
    intro u hu
    rw [one_div, inv_mul_le_iff₀ hnr]
    calc ∑ k ∈ range n, |u (k + 1) - u k| ≤ ∑ _k ∈ range n, 2 * μ :=
          Finset.sum_le_sum fun k hk => hu k (mem_range.1 hk)
      _ = n * (2 * μ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hDp := hD (s + t) fun k hk => by
    simp only [Pi.add_apply]
    calc |s (k + 1) + t (k + 1) - (s k + t k)| = |(s (k + 1) - s k) + (t (k + 1) - t k)| := by
          ring_nf
      _ ≤ 2 * μ := (abs_add_le _ _).trans (by linarith [hs k hk, ht k hk])
  have hDm := hD (s - t) fun k hk => by
    simp only [Pi.sub_apply]
    calc |s (k + 1) - t (k + 1) - (s k - t k)| = |(s (k + 1) - s k) - (t (k + 1) - t k)| := by
          ring_nf
      _ ≤ 2 * μ := (abs_sub _ _).trans (by linarith [hs k hk, ht k hk])
  have hNp : ‖polygonal n s + polygonal n t‖ ≤ ‖polygonal n s‖ + ‖polygonal n t‖ := norm_add_le _ _
  have hNm : ‖polygonal n s - polygonal n t‖ ≤ ‖polygonal n s‖ + ‖polygonal n t‖ := norm_sub_le _ _
  have e1 : spr_cross (polygonal n s) (polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, s k * t k
      = ((wSqInt (polygonal n s + polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, (s + t) k ^ 2)
        - (wSqInt (polygonal n s - polygonal n t) -
          (1 / (n : ℝ)) * ∑ k ∈ range n, (s - t) k ^ 2)) / 4 := by
    rw [spr_cross_polar]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show ∑ k ∈ range n, s k * t k = (∑ k ∈ range n, (s k + t k) ^ 2 -
      ∑ k ∈ range n, (s k - t k) ^ 2) / 4 by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ?_
  have h1 : 2 * ‖polygonal n s + polygonal n t‖ *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, |(s + t) (k + 1) - (s + t) k|) ≤
      2 * (‖polygonal n s‖ + ‖polygonal n t‖) * (2 * μ) :=
    mul_le_mul (by linarith) hDp (by positivity) (by positivity)
  have h2 : 2 * ‖polygonal n s - polygonal n t‖ *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, |(s - t) (k + 1) - (s - t) k|) ≤
      2 * (‖polygonal n s‖ + ‖polygonal n t‖) * (2 * μ) :=
    mul_le_mul (by linarith) hDm (by positivity) (by positivity)
  linarith

/-- The largest normalised innovation `μ_n = n^{−1/2} max_{k≤n} ‖e_k‖` tends to zero in
probability. -/
theorem vur_mu_tendsto [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖)) atTop 0 := by
  have hμm : ∀ n : ℕ, Measurable fun ω => (√(n : ℝ))⁻¹ *
      (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) := fun n =>
    measurable_const.mul (by
      have := Finset.measurable_sup' (s := range (n + 1)) nonempty_range_add_one
        (f := fun k ω => ‖e k ω‖) fun k _ => (he k).norm
      convert this using 1
      funext ω
      rw [Finset.sup'_apply])
  refine tendstoInMeasure_of_tendsto_ae (fun n => (hμm n).aestronglyMeasurable) ?_
  filter_upwards [vfc_max_small he hst herg hL] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / 2) (by positivity)).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hb, hn0⟩ := hN n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n)))))]
  have hsup : (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) ≤
      ε / 2 * √(n : ℝ) := by
    refine sup'_le _ _ fun k hk => ?_
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      rw [Real.norm_eq_abs]; exact hb c k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  calc (√(n : ℝ))⁻¹ * (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖)
      ≤ (√(n : ℝ))⁻¹ * (ε / 2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

omit [MeasurableSpace Ω] in
/-- Domination for real sequences, from some index on. -/
theorem vur_tendstoInMeasure_of_abs_le [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop 0)
    (hfg : ∀ n, 0 < n → ∀ ω, |f n ω| ≤ g n ω) : TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((hfg n hn ω).trans (le_abs_self _))

/-- **The sample second moments are close to the path functional**:
`n⁻² Σ S_k S_k' − ∫₀¹ S_n S_n' →p 0`. -/
theorem vur_SS_sub_tendsto [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P)
    (hOp : IsOpOne P (vfcPsp e)) :
    TendstoInMeasure P (fun n ω => vurSS e n ω - vurGram (vfcPsp e n ω)) atTop 0 := by
  set μ : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ *
    (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) with hμ
  have hμ0 := vur_mu_tendsto he hst herg hL
  have hv : IsOpOne P (fun n ω => ‖vfcPsp e n ω‖) := fun ε hε =>
    (hOp ε hε).imp fun M h => by simpa using h
  have hprod := stochorder_isop_mul_isOpOne hμ0 hv
  have hprod4 : TendstoInMeasure P (fun n ω => 4 * (μ n ω * ‖vfcPsp e n ω‖)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hprod (g := fun x => 4 * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
  refine vur_tendstoInMeasure_of_abs_le hprod4 fun n hn ω => ?_
  have hinc : ∀ (c : ι), ∀ k < n, |(∑ i ∈ range (k + 1), e i ω c) / √(n : ℝ) -
      (∑ i ∈ range k, e i ω c) / √(n : ℝ)| ≤ μ n ω := by
    intro c k hk
    rw [← sub_div, sum_range_succ, add_sub_cancel_left, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul, hμ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_le_pi_norm (e k ω) c).trans ?_
    exact le_sup' (fun k => ‖e k ω‖) (mem_range.2 (by omega))
  have h := vur_cross_sub_le hn (fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ))
    (fun k => (∑ i ∈ range k, e i ω b) / √(n : ℝ)) (hinc a) (hinc b)
  have hSS : vurSS e n ω a b = (1 / (n : ℝ)) * ∑ k ∈ range n,
      (∑ i ∈ range k, e i ω a) / √(n : ℝ) * ((∑ i ∈ range k, e i ω b) / √(n : ℝ)) := by
    unfold vurSS
    rw [show (1 : ℝ) / (n : ℝ) ^ 2 = 1 / n * (1 / n) by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  have hna : ‖vfcPsp e n ω a‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) a
  have hnb : ‖vfcPsp e n ω b‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) b
  have hμn : 0 ≤ μ n ω := mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n))))
  simp only [Pi.sub_apply, vurGram]
  rw [hSS, abs_sub_comm]
  refine h.trans ?_
  change 2 * μ n ω * (‖vfcPsp e n ω a‖ + ‖vfcPsp e n ω b‖) ≤ 4 * (μ n ω * ‖vfcPsp e n ω‖)
  nlinarith

/-- Hansen, §16.16 (p. 577) and §16.21: **joint convergence of the sample moments** of a vector
random walk: `(S_n(·), n⁻¹ Σ S_k e_k', n⁻² Σ S_k S_k') ⇒ (B, ∫B dB', ∫BB')`, `B = AW`,
`AAᵀ = Σ`. -/
theorem vur_moments_tendsto [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp e n ω, vslSxe e n ω, vurSS e n ω)) atTop
      (fun W => (vfcLin A W, vslIto A W, vurGram (vfcLin A W))) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have h6 := theorem_16_6_vec hmds hst herg hL hA
  have hOp : IsOpOne P (vfcPsp e) :=
    stochorder_isOpOne_of_tendstoInDistribution (theorem_16_1_vec hmds hst herg hL hA)
  have hT := h6.continuous_comp (g := fun x => (x.1, x.2, vurGram x.1))
    (continuous_fst.prodMk (continuous_snd.prodMk (vur_continuous_gram.comp continuous_fst)))
  have hSSm : ∀ n, Measurable (vurSS e n) := fun n =>
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).mul
          (Finset.measurable_sum _ fun i _ => (measurable_pi_apply b).comp (he i)))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hT ?_ fun n =>
    ((vfc_measurable_psp he n).prodMk ((vsl_measurable_sxe he n).prodMk (hSSm n))).aemeasurable
  have h := vur_SS_sub_tendsto he hst herg hL hOp
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Function.comp_apply, Prod.mk_sub_mk, sub_self,
    Pi.zero_apply]
  rw [sub_zero, sub_zero, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero,
    max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]

/-! ### Matrix inversion -/

omit [MeasurableSpace Ω] in
/-- `(cM)⁻¹ = c⁻¹M⁻¹` for `c ≠ 0` (both sides vanish when `M` is singular). -/
theorem vur_inv_smul [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) (M : Matrix ι ι ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · have : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul M c h, invOf_eq_inv]
  · have h' : ¬IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

omit [MeasurableSpace Ω] in
/-- Matrix inversion is continuous at every invertible matrix. -/
theorem vur_continuousAt_inv [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℝ}
    (h : G₀.det ≠ 0) : ContinuousAt (fun G : Matrix ι ι ℝ => G⁻¹) G₀ := by
  have e : (fun G : Matrix ι ι ℝ => G⁻¹) = fun G => G.det⁻¹ • G.adjugate := by
    funext G
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact ((continuous_id.matrix_det).continuousAt.inv₀ h).smul
    (continuous_id.matrix_adjugate).continuousAt

omit [MeasurableSpace Ω] in
/-- Matrix inversion is measurable. -/
theorem vur_measurable_inv [Fintype ι] [DecidableEq ι] :
    Measurable (fun G : Matrix ι ι ℝ => G⁻¹) := by
  have e : (fun G : Matrix ι ι ℝ => G⁻¹) = fun G => G.det⁻¹ • G.adjugate := by
    funext G
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (continuous_id.matrix_det).measurable.inv.smul (continuous_id.matrix_adjugate).measurable

/-! ### Theorem 16.16 -/

/-- `∫₀¹ W dW'` as a matrix. -/
noncomputable def vurIto [DecidableEq ι] (W : ι → C(unitInterval, ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun a b => vsiIto W a b

/-- Hansen, (16.15) with `p = 1`: the least squares coefficient of `ΔY_t` on `Y_{t−1}`,
`Â = (Σ_t ΔY_t Y_{t−1}')(Σ_t Y_{t−1}Y_{t−1}')⁻¹`, for `Y_k = S_k`, `ΔY_{k+1} = e_k`. -/
noncomputable def vurAhat [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  (Matrix.of fun a b => ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b) *
    (Matrix.of fun a b => ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b)⁻¹

omit [MeasurableSpace Ω] in
/-- `nÂ = (n⁻¹ Σ S_k e_k')ᵀ (n⁻² Σ S_k S_k')⁻¹`. -/
theorem vur_nAhat_eq [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    (n : ℝ) • vurAhat e n ω =
      (Matrix.of (vslSxe e n ω))ᵀ * (Matrix.of (vurSS e n ω))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : (Matrix.of (vslSxe e 0 ω))ᵀ = 0 := by
      ext a b; simp [vslSxe]
    rw [this, Matrix.zero_mul]
    simp
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (Matrix.of fun a b => ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b) =
      (n : ℝ) • (Matrix.of (vslSxe e n ω))ᵀ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, vslSxe, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hnr, one_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : (Matrix.of fun a b => ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b)
      = ((n : ℝ) ^ 2) • Matrix.of (vurSS e n ω) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, vurSS, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hnr), one_mul]
  rw [vurAhat, h1, h2, vur_inv_smul (pow_ne_zero 2 hnr), Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  rw [show (n : ℝ) * n * ((n : ℝ) ^ 2)⁻¹ = 1 by field_simp, one_smul]

omit [MeasurableSpace Ω] in
/-- The algebra of the limit: for `B = AW` with `A` invertible,
`(∫dB B')(∫BB')⁻¹ = A(∫dW W')(∫WW')⁻¹A⁻¹`. -/
theorem vur_limit_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (W : ι → C(unitInterval, ℝ)) :
    (Matrix.of (vslIto A W))ᵀ * (Matrix.of (vurGram (vfcLin A W)))⁻¹ =
      A * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * A⁻¹ := by
  have hI : Matrix.of (vslIto A W) = A * vurIto W * Aᵀ := by
    ext a b
    simp only [Matrix.of_apply, vslIto, vurIto, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hG : Matrix.of (vurGram (vfcLin A W)) = A * Matrix.of (vurGram W) * Aᵀ :=
    vgr_gram_lin A W
  have hAu : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hA
  rw [hI, hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᵀ Aᵀ⁻¹, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul]

/-- The map `(J, G) ↦ Jᵀ G⁻¹` is measurable. -/
theorem vur_measurable_g16 [Fintype ι] [DecidableEq ι] :
    Measurable fun x : (ι → ι → ℝ) × (ι → ι → ℝ) =>
      (Matrix.of x.1)ᵀ * (Matrix.of x.2)⁻¹ := by
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hT : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.1)ᵀ :=
    (continuous_matrixOf.2 continuous_fst).matrix_transpose
  have hS : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2 :=
    continuous_matrixOf.2 continuous_snd
  exact hmul.measurable.comp (hT.measurable.prodMk (vur_measurable_inv.comp hS.measurable))

/-- Hansen, **Theorem 16.16** (p. 577) for `p = 1` (the VAR in levels `ΔY_t = AY_{t−1} + e_t`
with `A = 0` and no lagged differences): if `(e_t, ℱ_t)` is a strictly stationary ergodic vector
martingale difference sequence with `Σ = E e_t e_t' = AAᵀ`, `det A ≠ 0` (`Σ > 0`), then
`nÂ →d (∫dB B')(∫BB')⁻¹ = A(∫₀¹ dW W')(∫₀¹ WW')⁻¹A⁻¹`, Hansen's
`Σ^{1/2}(∫dW W')(∫WW')⁻¹Σ^{−1/2}` for `A = Σ^{1/2}`. Hansen's fourth-moment condition is not
needed; the lagged differences (`p > 1`) and the normal bottom block are not formalised. -/
theorem theorem_16_16_p1 [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) (hAd : A.det ≠ 0) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) • vurAhat e n ω) atTop
      (fun W => A * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * A⁻¹) (fun _ => P)
      (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have hM := (vur_moments_tendsto hmds hst herg hL hA).continuous_comp
    (g := fun x => x.2) continuous_snd
  have hcont : ∀ x : (ι → ι → ℝ) × (ι → ι → ℝ), (Matrix.of x.2).det ≠ 0 →
      ContinuousAt (fun x : (ι → ι → ℝ) × (ι → ι → ℝ) =>
        (Matrix.of x.1)ᵀ * (Matrix.of x.2)⁻¹) x := by
    intro x hx
    have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
      continuous_fst.matrix_mul continuous_snd
    have hT : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.1)ᵀ :=
      (continuous_matrixOf.2 continuous_fst).matrix_transpose
    have hS : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2 :=
      continuous_matrixOf.2 continuous_snd
    have hi : ContinuousAt (fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2)
        (vur_continuousAt_inv hx) hS.continuousAt
      exact h
    exact hmul.continuousAt.comp (hT.continuousAt.prodMk hi)
  have h := theorem_6_7 hM vur_measurable_g16 ?_
  · refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun W => ?_)
    · exact (vur_nAhat_eq e n ω).symm
    · exact vur_limit_eq hAd W
  · refine measure_mono_null (fun W hW => ?_) (ae_iff.1 (vgr_ae_det_lin_ne_zero hAd))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hW ⊢
    intro hne
    exact hW (hcont _ hne)

/-! ### Theorem 16.22: the trace statistic for `r = 0` -/

/-- `S₀₁ = n⁻¹ Σ_t ΔY_t Y_{t−1}'`. -/
noncomputable def vurS01 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b

/-- `S₁₁ = n⁻¹ Σ_t Y_{t−1}Y_{t−1}'`. -/
noncomputable def vurS11 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n,
    (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b

/-- Hansen, §16.21 (p. 588) with `r = 0`, Trend Model 1 and no lagged differences: the trace
statistic `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) = n Σ_j λ̂_j`, the first-order form of
`LR(0) = −n Σ_j log(1 − λ̂_j)` (`−log(1 − λ) = λ + O(λ²)`, `joh_log_approx`). -/
noncomputable def vurTrace [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ) * ((Matrix.of (vurS00 e n ω))⁻¹ * vurS01 e n ω * (vurS11 e n ω)⁻¹ *
    (vurS01 e n ω)ᵀ).trace

omit [MeasurableSpace Ω] in
/-- The trace statistic in terms of the normalised moments. -/
theorem vur_trace_eq [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    vurTrace e n ω = ((Matrix.of (vurS00 e n ω))⁻¹ * (Matrix.of (vslSxe e n ω))ᵀ *
      (Matrix.of (vurSS e n ω))⁻¹ * Matrix.of (vslSxe e n ω)).trace := by
  have h01 : vurS01 e n ω = (Matrix.of (vslSxe e n ω))ᵀ := by
    ext a b
    simp only [vurS01, vslSxe, Matrix.of_apply, Matrix.transpose_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : Matrix.of (vslSxe e 0 ω) = 0 := by
      ext a b; simp [vslSxe]
    simp [vurTrace, this]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h11 : vurS11 e n ω = (n : ℝ) • Matrix.of (vurSS e n ω) := by
    ext a b
    simp only [vurS11, vurSS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    field_simp
  rw [vurTrace, h01, h11, vur_inv_smul hnr, Matrix.transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

omit [MeasurableSpace Ω] in
/-- The algebra of the limit: `tr[Σ⁻¹(∫dB B')(∫BB')⁻¹(∫B dB')] = tr[(∫dW W')(∫WW')⁻¹(∫W dW')]`
for `B = AW`, `Σ = AAᵀ`, `A` invertible. -/
theorem vur_trace_limit_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (W : ι → C(unitInterval, ℝ)) :
    ((A * Aᵀ)⁻¹ * (Matrix.of (vslIto A W))ᵀ * (Matrix.of (vurGram (vfcLin A W)))⁻¹ *
      Matrix.of (vslIto A W)).trace =
      ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace := by
  have hI : Matrix.of (vslIto A W) = A * vurIto W * Aᵀ := by
    ext a b
    simp only [Matrix.of_apply, vslIto, vurIto, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hG : Matrix.of (vurGram (vfcLin A W)) = A * Matrix.of (vurGram W) * Aᵀ :=
    vgr_gram_lin A W
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hATu : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hAu
  rw [hI, hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
    ← Matrix.mul_assoc Aᵀ Aᵀ⁻¹, Matrix.mul_nonsing_inv _ hATu, Matrix.one_mul,
    ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hATu, Matrix.mul_one]

/-- `n⁻¹ Σ e_k e_k' → Σ` in probability (the ergodic theorem). -/
theorem vur_S00_tendsto [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    TendstoInMeasure P (vurS00 e) atTop (fun _ => (vfcCov P e : ι → ι → ℝ)) := by
  refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
    (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply a).comp (he k)).mul
      ((measurable_pi_apply b).comp (he k)))).aestronglyMeasurable) ?_
  filter_upwards [vfc_avg he hst herg (f := fun x => x a * x b)
    ((measurable_pi_apply a).mul (measurable_pi_apply b)) ((hL a).integrable_mul (hL b))]
    with ω hω
  refine hω.congr fun n => ?_
  simp only [vurS00, one_div_mul_eq_div]

/-- Hansen, **Theorem 16.22** (p. 588) for cointegrating rank `r = 0`, Trend Model 1 and no
lagged differences, any dimension `m`, in trace form: for `ΔY_t = e_t` with `(e_t, ℱ_t)` a
strictly stationary ergodic vector martingale difference sequence, `Σ = E e_t e_t' = AAᵀ`,
`det A ≠ 0`, `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) →d tr[∫₀¹ dW W'(∫₀¹ WW')⁻¹∫₀¹ W dW']` with `W` a standard
`m`-dimensional Brownian motion (the limit does not depend on `Σ`). This is the limit of
`LR(0) = −n Σ_j log(1 − λ̂_j)` to first order, `−log(1 − λ) ≃ λ` (Hansen's proof sketch,
p. 597). -/
theorem theorem_16_22_trace [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) (hAd : A.det ≠ 0) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => vurTrace e n ω) atTop
      (fun W => ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace) (fun _ => P)
      (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hM := (vur_moments_tendsto hmds hst herg hL hA).continuous_comp
    (g := fun x => x.2) continuous_snd
  have hS00m : ∀ n, Measurable (vurS00 e n) := fun n =>
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply a).comp (he k)).mul ((measurable_pi_apply b).comp (he k)))
  have hJ := TendstoInDistribution.prodMk_of_tendstoInMeasure_const _ (fun n ω => vurS00 e n ω)
    _ hM (vur_S00_tendsto he hst herg hL) fun n => (hS00m n).aemeasurable
  set g : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) → ℝ := fun x =>
    ((Matrix.of x.2)⁻¹ * (Matrix.of x.1.1)ᵀ * (Matrix.of x.1.2)⁻¹ * Matrix.of x.1.1).trace
    with hg
  have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
    continuous_fst.matrix_mul continuous_snd
  have h1 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) => Matrix.of x.2 :=
    continuous_matrixOf.2 continuous_snd
  have h2 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
      Matrix.of x.1.1 := continuous_matrixOf.2 (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
      Matrix.of x.1.2 := continuous_matrixOf.2 (continuous_snd.comp continuous_fst)
  have htr : Continuous fun M : Matrix ι ι ℝ => M.trace := continuous_id.matrix_trace
  have hgm : Measurable g := by
    have m1 := vur_measurable_inv.comp h1.measurable
    have m3 := vur_measurable_inv.comp h3.measurable
    have m12 := hmul.measurable.comp (m1.prodMk h2.matrix_transpose.measurable)
    exact htr.measurable.comp (hmul.measurable.comp ((hmul.measurable.comp
      (m12.prodMk m3)).prodMk h2.measurable))
  have hcont : ∀ x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ),
      (Matrix.of x.2).det ≠ 0 → (Matrix.of x.1.2).det ≠ 0 → ContinuousAt g x := by
    intro x hx2 hx12
    have i1 : ContinuousAt (fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        (Matrix.of x.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        Matrix.of x.2) (vur_continuousAt_inv hx2) h1.continuousAt
      exact h
    have i3 : ContinuousAt (fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        (Matrix.of x.1.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        Matrix.of x.1.2) (vur_continuousAt_inv hx12) h3.continuousAt
      exact h
    have c12 := hmul.continuousAt.comp (i1.prodMk h2.matrix_transpose.continuousAt)
    have c123 := hmul.continuousAt.comp (c12.prodMk i3)
    exact htr.continuousAt.comp (hmul.continuousAt.comp (c123.prodMk h2.continuousAt))
  have h := theorem_6_7 hJ hgm ?_
  · refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun W => ?_)
    · exact (vur_trace_eq e n ω).symm
    · simp only [hg]
      rw [← vur_trace_limit_eq hAd W, hA]
      rfl
  · have hdet : (Matrix.of (vfcCov P e : ι → ι → ℝ)).det ≠ 0 := by
      change (vfcCov P e).det ≠ 0
      rw [← hA, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hAd hAd
    refine measure_mono_null (fun W hW => ?_) (ae_iff.1 (vgr_ae_det_lin_ne_zero hAd))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hW ⊢
    intro hne
    exact hW (hcont _ hdet hne)

end Hansen.NonStationaryTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity of the vector limit theorems

Hansen, *Econometrics*, Chapter 16: the hypotheses of the vector Theorems 16.1, 16.6, 16.16
(`p = 1`) and 16.22 (`r = 0`, trace form) are satisfied by i.i.d. standard Gaussian vectors
`e_t ∼ N(0, I_m)`: under `⊗_{t ∈ ℕ} N(0, I_m)` the coordinate process is strictly stationary and
ergodic (an i.i.d. sequence, F5's `erg_randomSample`), each coordinate is a martingale
difference sequence for the natural filtration of the vector process (independence of `e_k` from
the past, `condExp_indep_eq`), and `E e_0 e_0' = I = A Aᵀ` with `A = I`.

* `vins_hyps`: the hypotheses; `vins_theorem_16_1_vec`, `vins_theorem_16_6_vec`,
  `vins_theorem_16_16_p1`, `vins_theorem_16_22_trace`: the theorems applied.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

/-- The law `N(0, I_m)` on `ι → ℝ`. -/
noncomputable abbrev vinsMu (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The law `⊗_{t ∈ ℕ} N(0, I_m)` of an i.i.d. Gaussian vector sequence. -/
noncomputable abbrev vinsP (ι : Type*) [Fintype ι] : Measure (ℕ → ι → ℝ) :=
  Measure.infinitePi fun _ : ℕ => vinsMu ι

/-- The coordinate process is a random sample. -/
theorem vins_randomSample (ι : Type*) [Fintype ι] :
    RandomSample (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) :=
  (randomSample_coord (vinsMu ι)).1

/-- The law of one coordinate `e_k^{(a)}` is `N(0, 1)`. -/
theorem vins_map_coord {ι : Type*} [Fintype ι] (k : ℕ) (a : ι) :
    (vinsP ι).map (fun ω : ℕ → ι → ℝ => ω k a) = gaussianReal 0 1 := by
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => vinsMu ι) k).map_eq
  have h2 := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).map_eq
  have e : (fun ω : ℕ → ι → ℝ => ω k a) = (fun x : ι → ℝ => x a) ∘ fun ω => ω k := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply a) (measurable_pi_apply k), h1]
  exact h2

/-- Moments of a coordinate: `e_k^{(a)} ∈ L²`, mean zero. -/
theorem vins_coord_moments {ι : Type*} [Fintype ι] (k : ℕ) (a : ι) :
    MemLp (fun ω : ℕ → ι → ℝ => ω k a) 2 (vinsP ι) ∧
      ∫ ω, ω k a ∂(vinsP ι) = 0 := by
  have hm : Measurable fun ω : ℕ → ι → ℝ => ω k a :=
    (measurable_pi_apply a).comp (measurable_pi_apply k)
  have hL : MemLp id 2 ((vinsP ι).map fun ω : ℕ → ι → ℝ => ω k a) := by
    rw [vins_map_coord]
    exact memLp_id_gaussianReal 2
  refine ⟨hL.comp_of_map hm.aemeasurable, ?_⟩
  have h := integral_map (μ := vinsP ι) hm.aemeasurable
    (aestronglyMeasurable_id (μ := (vinsP ι).map fun ω : ℕ → ι → ℝ => ω k a))
  simp only [id] at h
  rw [← h, vins_map_coord, integral_id_gaussianReal]

/-- `E e_0 e_0' = I`. -/
theorem vins_cov {ι : Type*} [Fintype ι] [DecidableEq ι] :
    vfcCov (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) = 1 := by
  have h0 := (measurePreserving_eval_infinitePi (fun _ : ℕ => vinsMu ι) 0).map_eq
  have htr : ∀ a b : ι, ∫ ω, ω 0 a * ω 0 b ∂(vinsP ι) = ∫ x, x a * x b ∂(vinsMu ι) := by
    intro a b
    rw [← h0, integral_map (measurable_pi_apply 0).aemeasurable
      ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable]
  have h2 : ∀ a : ι, (vinsMu ι).map (fun x : ι → ℝ => x a) = gaussianReal 0 1 := fun a =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).map_eq
  ext a b
  simp only [vfcCov, Matrix.one_apply]
  rw [htr]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have h := integral_map (μ := vinsMu ι) (measurable_pi_apply a).aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    rw [h2] at h
    have hs := sti_gauss_sq 1
    simp only [NNReal.coe_one] at hs
    rw [← hs, h]
    exact integral_congr_ae (ae_of_all _ fun x => (sq _).symm)
  · simp only [hab, ↓reduceIte]
    have hind := (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) fun _ => aemeasurable_id).indepFun hab
    have h := hind.integral_mul_eq_mul_integral (measurable_pi_apply a).aestronglyMeasurable
      (measurable_pi_apply b).aestronglyMeasurable
    simp only [id, Pi.mul_apply] at h
    rw [h]
    have ha : ∫ x, x a ∂(vinsMu ι) = 0 := by
      have h := integral_map (μ := vinsMu ι) (measurable_pi_apply a).aemeasurable
        (f := fun y : ℝ => y) (by fun_prop)
      simp only at h
      rw [h2] at h
      rw [← h, integral_id_gaussianReal]
    rw [ha, zero_mul]

/-- **Non-vacuity of the vector hypotheses**: under `⊗ N(0, I_m)` the coordinate process is a
strictly stationary ergodic sequence, each coordinate is a martingale difference sequence for
the natural filtration of the vector process, square integrable, and `E e_0 e_0' = I·Iᵀ`. -/
theorem vins_hyps {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ a, IsMDS (vinsP ι) (pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k)
        (vins_randomSample ι).measurable) fun k ω => ω k a) ∧
      IsStrictlyStationary (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) ∧
      IsErgodicProc (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) ∧
      (∀ a, MemLp (fun ω : ℕ → ι → ℝ => ω 0 a) 2 (vinsP ι)) ∧
      (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ =
        vfcCov (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) := by
  have hX := vins_randomSample ι
  obtain ⟨hst, herg⟩ := erg_randomSample hX
  refine ⟨fun a => ?_, hst, herg, fun a => (vins_coord_moments 0 a).1, ?_⟩
  · refine ⟨fun k => ((measurable_pi_apply a).comp
      (mds_measurable_pastFiltration hX.measurable k)).stronglyMeasurable,
      fun k => (vins_coord_moments k a).1.integrable one_le_two, fun k => ?_⟩
    have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k) inferInstance)
        (pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) hX.measurable k) (vinsP ι) := by
      have h := indep_iSup_of_disjoint
        (m := fun i => MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω i) inferInstance)
        (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hX.indep)
        (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
      rwa [_root_.iSup_singleton] at h
    have hle : MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k a) inferInstance ≤
        MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k) inferInstance := by
      rw [show (fun ω : ℕ → ι → ℝ => ω k a) = (fun x : ι → ℝ => x a) ∘ fun ω => ω k from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply a).comap_le
    have hind' := indep_of_indep_of_le_left hind hle
    have h2 := condExp_indep_eq
      (((measurable_pi_apply a).comp (hX.measurable k)).comap_le)
      ((pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) hX.measurable).le k)
      (comap_measurable (fun ω : ℕ → ι → ℝ => ω k a)).stronglyMeasurable hind'
    rw [(vins_coord_moments k a).2] at h2
    exact h2
  · rw [vins_cov, Matrix.transpose_one, Matrix.one_mul]

/-- Hansen, **Theorem 16.1** (vector) for i.i.d. `N(0, I_m)` errors: the partial-sum process
converges to a standard `m`-dimensional Brownian motion. -/
theorem vins_theorem_16_1_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (vfcPsp (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k)) atTop
      (vfcLin 1) (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_1_vec h1 h2 h3 h4 h5

/-- Hansen, **Theorem 16.6** (vector, basic application) for i.i.d. `N(0, I_m)` errors. -/
theorem vins_theorem_16_6_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω,
      vslSxe (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω)) atTop
      (fun W => (vfcLin 1 W, vslIto 1 W)) (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_6_vec h1 h2 h3 h4 h5

/-- Hansen, **Theorem 16.16** (`p = 1`) for i.i.d. `N(0, I_m)` errors:
`nÂ →d (∫dW W')(∫WW')⁻¹`. -/
theorem vins_theorem_16_16_p1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω =>
      (n : ℝ) • vurAhat (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω) atTop
      (fun W => 1 * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * (1 : Matrix ι ι ℝ)⁻¹)
      (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_16_p1 h1 h2 h3 h4 h5 (by simp)

/-- Hansen, **Theorem 16.22** (`r = 0`, trace form) for i.i.d. `N(0, I_m)` errors. -/
theorem vins_theorem_16_22_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => vurTrace (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω)
      atTop (fun W => ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace)
      (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_22_trace h1 h2 h3 h4 h5 (by simp)

end Hansen.NonStationaryTimeSeries

set_option linter.style.longLine false
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_zero
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_law
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_increment
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_continuous
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_1_std
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_1
#print axioms Hansen.NonStationaryTimeSeries.psp_at_zero
#print axioms Hansen.NonStationaryTimeSeries.psp_marginal
#print axioms Hansen.NonStationaryTimeSeries.psp_fclt_add
#print axioms Hansen.NonStationaryTimeSeries.psp_initial
#print axioms Hansen.NonStationaryTimeSeries.psp_max_jump
#print axioms Hansen.NonStationaryTimeSeries.IsBNSummable
#print axioms Hansen.NonStationaryTimeSeries.bns_iff
#print axioms Hansen.NonStationaryTimeSeries.bns_of_oneSummable
#print axioms Hansen.NonStationaryTimeSeries.bns_abs_summable
#print axioms Hansen.NonStationaryTimeSeries.eq_16_2_coeff
#print axioms Hansen.NonStationaryTimeSeries.eq_16_2
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_2
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_2_white
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_2_vec
#print axioms Hansen.NonStationaryTimeSeries.bn_ma1
#print axioms Hansen.NonStationaryTimeSeries.fclt_eLpNorm_asFilt_le
#print axioms Hansen.NonStationaryTimeSeries.fclt_memLp_asFilt
#print axioms Hansen.NonStationaryTimeSeries.fclt_inv_sqrt_le
#print axioms Hansen.NonStationaryTimeSeries.fclt_remainder
#print axioms Hansen.NonStationaryTimeSeries.fclt_shift_stat_erg
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_3
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_3_iid
#print axioms Hansen.NonStationaryTimeSeries.eq_16_5
#print axioms Hansen.NonStationaryTimeSeries.trdLRV
#print axioms Hansen.NonStationaryTimeSeries.trdIsI0
#print axioms Hansen.NonStationaryTimeSeries.trdDiff
#print axioms Hansen.NonStationaryTimeSeries.trdIsI
#print axioms Hansen.NonStationaryTimeSeries.trdIsFullRankI0
#print axioms Hansen.NonStationaryTimeSeries.trd_whiteNoise_I0
#print axioms Hansen.NonStationaryTimeSeries.trd_randomWalk_I1
#print axioms Hansen.NonStationaryTimeSeries.trd_ma_summable
#print axioms Hansen.NonStationaryTimeSeries.trd_ma_lrv
#print axioms Hansen.NonStationaryTimeSeries.trdDiffLag
#print axioms Hansen.NonStationaryTimeSeries.trd_overdiff
#print axioms Hansen.NonStationaryTimeSeries.trd_tsum_arLag
#print axioms Hansen.NonStationaryTimeSeries.trd_arma_lrv
#print axioms Hansen.NonStationaryTimeSeries.trd_arma_I1
#print axioms Hansen.NonStationaryTimeSeries.trd_var_lrv
#print axioms Hansen.NonStationaryTimeSeries.trd_polygonal_const
#print axioms Hansen.NonStationaryTimeSeries.trd_polygonal_grid_id
#print axioms Hansen.NonStationaryTimeSeries.trd_absIncr_le_modulus
#print axioms Hansen.NonStationaryTimeSeries.trd_eventually_modulus_le
#print axioms Hansen.NonStationaryTimeSeries.trd_modulus_tendstoInMeasure
#print axioms Hansen.NonStationaryTimeSeries.trd_tendstoInMeasure_of_norm_le
#print axioms Hansen.NonStationaryTimeSeries.trdHalfInt
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_halfInt
#print axioms Hansen.NonStationaryTimeSeries.trdMoments
#print axioms Hansen.NonStationaryTimeSeries.trdPathMoments
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_pathMoments
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_moments
#print axioms Hansen.NonStationaryTimeSeries.trd_riemann_bound
#print axioms Hansen.NonStationaryTimeSeries.trd_halfInt_sub
#print axioms Hansen.NonStationaryTimeSeries.trd_moments_sub_le
#print axioms Hansen.NonStationaryTimeSeries.trd_joint_of_tendsto
#print axioms Hansen.NonStationaryTimeSeries.trd_sampleMean
#print axioms Hansen.NonStationaryTimeSeries.trd_subsampleMeans
#print axioms Hansen.NonStationaryTimeSeries.trdTrendCoef
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_trendCoef
#print axioms Hansen.NonStationaryTimeSeries.trd_trend_coef_eq
#print axioms Hansen.NonStationaryTimeSeries.trd_design_limit
#print axioms Hansen.NonStationaryTimeSeries.trd_design_inv
#print axioms Hansen.NonStationaryTimeSeries.trd_trend_regression
#print axioms Hansen.NonStationaryTimeSeries.trd_idPath_apply
#print axioms Hansen.NonStationaryTimeSeries.trdBridge
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_bridge
#print axioms Hansen.NonStationaryTimeSeries.trd_bridge_zero
#print axioms Hansen.NonStationaryTimeSeries.trd_bridge_one
#print axioms Hansen.NonStationaryTimeSeries.trd_bridge_zero_ae
#print axioms Hansen.NonStationaryTimeSeries.trd_bridge_smul
#print axioms Hansen.NonStationaryTimeSeries.trd_wInt_demeanPath
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_5_1
#print axioms Hansen.NonStationaryTimeSeries.trd_detrendSeq_div
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_5_2
#print axioms Hansen.NonStationaryTimeSeries.trdFirstDiffDetrend
#print axioms Hansen.NonStationaryTimeSeries.trd_continuous_firstDiffDetrend
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_5_3
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_5_rw
#print axioms Hansen.NonStationaryTimeSeries.cov16_sum_blocks
#print axioms Hansen.NonStationaryTimeSeries.cov16_block_bound
#print axioms Hansen.NonStationaryTimeSeries.cov16_tendsto_div_of_le
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_12
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_12_rw
#print axioms Hansen.NonStationaryTimeSeries.kpssPartial
#print axioms Hansen.NonStationaryTimeSeries.kpssNum
#print axioms Hansen.NonStationaryTimeSeries.kpss1
#print axioms Hansen.NonStationaryTimeSeries.kpss_partial_eq
#print axioms Hansen.NonStationaryTimeSeries.kpss_partial_n
#print axioms Hansen.NonStationaryTimeSeries.kpss_num_eq
#print axioms Hansen.NonStationaryTimeSeries.kpss_polygonal_eq
#print axioms Hansen.NonStationaryTimeSeries.kpss_bridge
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_15_1
#print axioms Hansen.NonStationaryTimeSeries.kpssVar
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_15_1_lm
#print axioms Hansen.NonStationaryTimeSeries.kpssHalfSq
#print axioms Hansen.NonStationaryTimeSeries.kpss_polygonal_halfSq_sub
#print axioms Hansen.NonStationaryTimeSeries.kpssPartial2
#print axioms Hansen.NonStationaryTimeSeries.kpssNum2
#print axioms Hansen.NonStationaryTimeSeries.kpss2
#print axioms Hansen.NonStationaryTimeSeries.kpss_num2_eq
#print axioms Hansen.NonStationaryTimeSeries.kpss_sum_mul
#print axioms Hansen.NonStationaryTimeSeries.kpss2Coef
#print axioms Hansen.NonStationaryTimeSeries.kpss_continuous_coef2
#print axioms Hansen.NonStationaryTimeSeries.kpss_partial2_eq
#print axioms Hansen.NonStationaryTimeSeries.kpssV2
#print axioms Hansen.NonStationaryTimeSeries.kpss_V2_eq
#print axioms Hansen.NonStationaryTimeSeries.kpss_V2_one
#print axioms Hansen.NonStationaryTimeSeries.kpss_wInt_idPath
#print axioms Hansen.NonStationaryTimeSeries.kpss_V2_printed_false
#print axioms Hansen.NonStationaryTimeSeries.kpss_V2_smul
#print axioms Hansen.NonStationaryTimeSeries.kpss_continuous_path
#print axioms Hansen.NonStationaryTimeSeries.kpss_bridge2
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_15_2
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_15_2_mds
#print axioms Hansen.NonStationaryTimeSeries.sti_grid
#print axioms Hansen.NonStationaryTimeSeries.sti_riemann
#print axioms Hansen.NonStationaryTimeSeries.sti_qv
#print axioms Hansen.NonStationaryTimeSeries.def_16_4
#print axioms Hansen.NonStationaryTimeSeries.sti_ito
#print axioms Hansen.NonStationaryTimeSeries.sti_itoLin
#print axioms Hansen.NonStationaryTimeSeries.sti_grid_mem
#print axioms Hansen.NonStationaryTimeSeries.sti_pathExt_one
#print axioms Hansen.NonStationaryTimeSeries.sti_pathExt_zero
#print axioms Hansen.NonStationaryTimeSeries.sti_grid_self
#print axioms Hansen.NonStationaryTimeSeries.sti_grid_zero
#print axioms Hansen.NonStationaryTimeSeries.sti_riemann_self
#print axioms Hansen.NonStationaryTimeSeries.sti_abel
#print axioms Hansen.NonStationaryTimeSeries.sti_lin_sum
#print axioms Hansen.NonStationaryTimeSeries.sti_left_sum_tendsto
#print axioms Hansen.NonStationaryTimeSeries.sti_right_sum_tendsto
#print axioms Hansen.NonStationaryTimeSeries.sti_pathExt_levyPath
#print axioms Hansen.NonStationaryTimeSeries.sti_incr
#print axioms Hansen.NonStationaryTimeSeries.measurable_sti_incr
#print axioms Hansen.NonStationaryTimeSeries.sti_gauss_sq
#print axioms Hansen.NonStationaryTimeSeries.sti_gauss_four
#print axioms Hansen.NonStationaryTimeSeries.sti_integrable_four
#print axioms Hansen.NonStationaryTimeSeries.sti_map_incr
#print axioms Hansen.NonStationaryTimeSeries.sti_incr_moments
#print axioms Hansen.NonStationaryTimeSeries.sti_incr_indep
#print axioms Hansen.NonStationaryTimeSeries.sti_qv_gaussSeq_tendsto
#print axioms Hansen.NonStationaryTimeSeries.sti_qv_tendsto
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_8
#print axioms Hansen.NonStationaryTimeSeries.sti_riemann_lin_eq
#print axioms Hansen.NonStationaryTimeSeries.sti_riemann_lin
#print axioms Hansen.NonStationaryTimeSeries.sti_demean_int
#print axioms Hansen.NonStationaryTimeSeries.sti_continuous_detrendA
#print axioms Hansen.NonStationaryTimeSeries.sti_continuous_detrendD
#print axioms Hansen.NonStationaryTimeSeries.sti_detrend_int
#print axioms Hansen.NonStationaryTimeSeries.sti_demean_eq
#print axioms Hansen.NonStationaryTimeSeries.sti_detrend_eq
#print axioms Hansen.NonStationaryTimeSeries.sti_incrSq
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_6_joint
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_6
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_7
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_7_lambda
#print axioms Hansen.NonStationaryTimeSeries.coi_levels_identity
#print axioms Hansen.NonStationaryTimeSeries.eq_16_15
#print axioms Hansen.NonStationaryTimeSeries.coi_levels_iff_diff
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmG
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi_tail
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi_sum
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi_varOne
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi_zeta
#print axioms Hansen.NonStationaryTimeSeries.eq_16_14
#print axioms Hansen.NonStationaryTimeSeries.coi_vecm_iff_var
#print axioms Hansen.NonStationaryTimeSeries.coi_IsCoint
#print axioms Hansen.NonStationaryTimeSeries.coi_eta
#print axioms Hansen.NonStationaryTimeSeries.coi_gamma
#print axioms Hansen.NonStationaryTimeSeries.coi_proj
#print axioms Hansen.NonStationaryTimeSeries.coi_eta_transpose
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part1
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part2
#print axioms Hansen.NonStationaryTimeSeries.coi_D1
#print axioms Hansen.NonStationaryTimeSeries.coi_alpha
#print axioms Hansen.NonStationaryTimeSeries.coi_blockTri_solve
#print axioms Hansen.NonStationaryTimeSeries.coi_D1_eq
#print axioms Hansen.NonStationaryTimeSeries.coi_partitioned
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part3
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part5
#print axioms Hansen.NonStationaryTimeSeries.coi_u
#print axioms Hansen.NonStationaryTimeSeries.coi_v
#print axioms Hansen.NonStationaryTimeSeries.coi_uu
#print axioms Hansen.NonStationaryTimeSeries.coi_vv
#print axioms Hansen.NonStationaryTimeSeries.coi_vu
#print axioms Hansen.NonStationaryTimeSeries.coi_uv
#print axioms Hansen.NonStationaryTimeSeries.coi_part3_instance
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part3_printed_false
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part5_printed_false
#print axioms Hansen.NonStationaryTimeSeries.coi_part3_Dz
#print axioms Hansen.NonStationaryTimeSeries.coi_part3_Dz_printed_false
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part4
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_17_part4_vecm
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_18
#print axioms Hansen.NonStationaryTimeSeries.coi_vecmPhi_one
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_18_instance
#print axioms Hansen.NonStationaryTimeSeries.coi_trend_model2
#print axioms Hansen.NonStationaryTimeSeries.coi_trend_model4
#print axioms Hansen.NonStationaryTimeSeries.coi_trend_model5
#print axioms Hansen.NonStationaryTimeSeries.joh_rrS_smul
#print axioms Hansen.NonStationaryTimeSeries.joh_rrLogLik_smul
#print axioms Hansen.NonStationaryTimeSeries.joh_normalisation
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_21_min
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_21_loglik
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_21_argmin
#print axioms Hansen.NonStationaryTimeSeries.joh_geneig_scale
#print axioms Hansen.NonStationaryTimeSeries.joh_U0
#print axioms Hansen.NonStationaryTimeSeries.joh_U1
#print axioms Hansen.NonStationaryTimeSeries.joh_instance
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_21_printed_const_false
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_21_printed_det_false
#print axioms Hansen.NonStationaryTimeSeries.joh_LR
#print axioms Hansen.NonStationaryTimeSeries.joh_LR_nonneg
#print axioms Hansen.NonStationaryTimeSeries.joh_log_approx
#print axioms Hansen.NonStationaryTimeSeries.dfh_hyps
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_9
#print axioms Hansen.NonStationaryTimeSeries.dfh_rhoLimit_eq
#print axioms Hansen.NonStationaryTimeSeries.dfh_alg_rho
#print axioms Hansen.NonStationaryTimeSeries.dfh_alg_t
#print axioms Hansen.NonStationaryTimeSeries.dfh_sig2
#print axioms Hansen.NonStationaryTimeSeries.dfh_t
#print axioms Hansen.NonStationaryTimeSeries.dfh_sig2Mu
#print axioms Hansen.NonStationaryTimeSeries.dfh_tMu
#print axioms Hansen.NonStationaryTimeSeries.dfh_sig2Tau
#print axioms Hansen.NonStationaryTimeSeries.dfh_tTau
#print axioms Hansen.NonStationaryTimeSeries.dfh_t_rescale
#print axioms Hansen.NonStationaryTimeSeries.dfh_tendsto_factor
#print axioms Hansen.NonStationaryTimeSeries.dfh_congr_rescale
#print axioms Hansen.NonStationaryTimeSeries.dfh_measurable_t
#print axioms Hansen.NonStationaryTimeSeries.dfh_measurable_tMu
#print axioms Hansen.NonStationaryTimeSeries.dfh_measurable_tTau
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_10_dof
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_10
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_rho_mu
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_t_mu_dof
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_t_mu
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_rho_tau
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_t_tau_dof
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_11_t_tau
#print axioms Hansen.NonStationaryTimeSeries.eq_16_7
#print axioms Hansen.NonStationaryTimeSeries.dfh_B3
#print axioms Hansen.NonStationaryTimeSeries.dfh_B3inv
#print axioms Hansen.NonStationaryTimeSeries.dfh_G3
#print axioms Hansen.NonStationaryTimeSeries.dfh_B3_mulVec
#print axioms Hansen.NonStationaryTimeSeries.dfh_B3_inv
#print axioms Hansen.NonStationaryTimeSeries.eq_16_7_B3
#print axioms Hansen.NonStationaryTimeSeries.dfh_B3_transpose_recover
#print axioms Hansen.NonStationaryTimeSeries.eq_16_9_G
#print axioms Hansen.NonStationaryTimeSeries.dfh_plim_sum
#print axioms Hansen.NonStationaryTimeSeries.dfh_measurable_olsCoef
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_13_rho
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_14_case1
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_14_case2
#print axioms Hansen.NonStationaryTimeSeries.dfh_printedU
#print axioms Hansen.NonStationaryTimeSeries.dfh_wInt_idPath
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_14_case2_printed_false
#print axioms Hansen.NonStationaryTimeSeries.dfh_printedU_int
#print axioms Hansen.NonStationaryTimeSeries.dfh_pvalue_adf
#print axioms Hansen.NonStationaryTimeSeries.dfh_pvalue_adf_intercept
#print axioms Hansen.NonStationaryTimeSeries.dfh_pvalue_kpss
#print axioms Hansen.NonStationaryTimeSeries.dfh_lam
#print axioms Hansen.NonStationaryTimeSeries.dfh_LR0
#print axioms Hansen.NonStationaryTimeSeries.dfh_lam_nonneg
#print axioms Hansen.NonStationaryTimeSeries.dfh_nlam
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_22_scalar
#print axioms Hansen.NonStationaryTimeSeries.ins16_P
#print axioms Hansen.NonStationaryTimeSeries.ins16_Q
#print axioms Hansen.NonStationaryTimeSeries.ins16_gauss_moments
#print axioms Hansen.NonStationaryTimeSeries.ins16_randomSample
#print axioms Hansen.NonStationaryTimeSeries.ins16_gaussian_mds
#print axioms Hansen.NonStationaryTimeSeries.ins16_shift_randomSample
#print axioms Hansen.NonStationaryTimeSeries.ins16_gaussian_mds_int
#print axioms Hansen.NonStationaryTimeSeries.ins16_theorem_16_1
#print axioms Hansen.NonStationaryTimeSeries.ins16_theorem_16_3
#print axioms Hansen.NonStationaryTimeSeries.ins16_theorem_16_9
#print axioms Hansen.NonStationaryTimeSeries.ex16_cross
#print axioms Hansen.NonStationaryTimeSeries.ex16_walk_cross
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_a_mean
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_a_var
#print axioms Hansen.NonStationaryTimeSeries.ex16_stdWalk
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_b_moments
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_b_cov
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_b_not_stationary
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_1_c
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_2
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_2_path
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_2_coeff
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_3_a
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_3_b
#print axioms Hansen.NonStationaryTimeSeries.ex16_dg
#print axioms Hansen.NonStationaryTimeSeries.ex16_dg_neg
#print axioms Hansen.NonStationaryTimeSeries.ex16_diff_eq
#print axioms Hansen.NonStationaryTimeSeries.ex16_diff_cov
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_4_a
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_4_b
#print axioms Hansen.NonStationaryTimeSeries.ex16_gaussian_wn
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_5
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_5_stationary
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_6_a
#print axioms Hansen.NonStationaryTimeSeries.ex16_gaussian_degenerate
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_6_b
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_7
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_8
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_9
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_10
#print axioms Hansen.NonStationaryTimeSeries.exercise_16_11
#print axioms Hansen.NonStationaryTimeSeries.spr_tendstoInDistribution_prod
#print axioms Hansen.NonStationaryTimeSeries.spr_joint_fclt
#print axioms Hansen.NonStationaryTimeSeries.spr_cross
#print axioms Hansen.NonStationaryTimeSeries.spr_pathExt_add
#print axioms Hansen.NonStationaryTimeSeries.spr_cross_polar
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_cross
#print axioms Hansen.NonStationaryTimeSeries.spr_mom
#print axioms Hansen.NonStationaryTimeSeries.spr_pathMom
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_pathMom
#print axioms Hansen.NonStationaryTimeSeries.spr_assemble
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_assemble
#print axioms Hansen.NonStationaryTimeSeries.spr_mom_sub_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_moments_plim
#print axioms Hansen.NonStationaryTimeSeries.spr_moments_tendsto
#print axioms Hansen.NonStationaryTimeSeries.spr_sxy
#print axioms Hansen.NonStationaryTimeSeries.spr_rho
#print axioms Hansen.NonStationaryTimeSeries.spr_beta
#print axioms Hansen.NonStationaryTimeSeries.spr_t
#print axioms Hansen.NonStationaryTimeSeries.spr_A
#print axioms Hansen.NonStationaryTimeSeries.spr_B
#print axioms Hansen.NonStationaryTimeSeries.spr_C
#print axioms Hansen.NonStationaryTimeSeries.spr_rhoFn
#print axioms Hansen.NonStationaryTimeSeries.spr_betaFn
#print axioms Hansen.NonStationaryTimeSeries.spr_tFn
#print axioms Hansen.NonStationaryTimeSeries.spr_alg
#print axioms Hansen.NonStationaryTimeSeries.spr_sxy_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_mom_scaled
#print axioms Hansen.NonStationaryTimeSeries.spr_sqrt_nsq
#print axioms Hansen.NonStationaryTimeSeries.spr_rho_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_beta_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_sum_sq_sub
#print axioms Hansen.NonStationaryTimeSeries.spr_t_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_cross_comm
#print axioms Hansen.NonStationaryTimeSeries.spr_wInt_add
#print axioms Hansen.NonStationaryTimeSeries.spr_wInt_sub
#print axioms Hansen.NonStationaryTimeSeries.spr_demean_add
#print axioms Hansen.NonStationaryTimeSeries.spr_demean_sub
#print axioms Hansen.NonStationaryTimeSeries.spr_cross_demean
#print axioms Hansen.NonStationaryTimeSeries.spr_wSqInt_nonneg
#print axioms Hansen.NonStationaryTimeSeries.spr_wSqInt_sub_smul
#print axioms Hansen.NonStationaryTimeSeries.spr_A_pathMom
#print axioms Hansen.NonStationaryTimeSeries.spr_B_pathMom
#print axioms Hansen.NonStationaryTimeSeries.spr_C_pathMom
#print axioms Hansen.NonStationaryTimeSeries.spr_rhoLim
#print axioms Hansen.NonStationaryTimeSeries.spr_betaLim
#print axioms Hansen.NonStationaryTimeSeries.spr_tLim
#print axioms Hansen.NonStationaryTimeSeries.spr_rhoLim_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_betaLim_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_alg_t
#print axioms Hansen.NonStationaryTimeSeries.spr_tLim_eq
#print axioms Hansen.NonStationaryTimeSeries.spr_null_fst
#print axioms Hansen.NonStationaryTimeSeries.spr_null_snd
#print axioms Hansen.NonStationaryTimeSeries.spr_line_null
#print axioms Hansen.NonStationaryTimeSeries.spr_cs_null
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_A
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_B
#print axioms Hansen.NonStationaryTimeSeries.spr_continuous_C
#print axioms Hansen.NonStationaryTimeSeries.spr_rhoFn_continuousAt
#print axioms Hansen.NonStationaryTimeSeries.spr_betaFn_continuousAt
#print axioms Hansen.NonStationaryTimeSeries.spr_tFn_continuousAt
#print axioms Hansen.NonStationaryTimeSeries.spr_measurable_rhoFn
#print axioms Hansen.NonStationaryTimeSeries.spr_measurable_betaFn
#print axioms Hansen.NonStationaryTimeSeries.spr_measurable_tFn
#print axioms Hansen.NonStationaryTimeSeries.spr_rho_tendsto
#print axioms Hansen.NonStationaryTimeSeries.spr_beta_tendsto
#print axioms Hansen.NonStationaryTimeSeries.spr_t_tendsto
#print axioms Hansen.NonStationaryTimeSeries.eq_16_12
#print axioms Hansen.NonStationaryTimeSeries.eq_16_13
#print axioms Hansen.NonStationaryTimeSeries.spr_Q
#print axioms Hansen.NonStationaryTimeSeries.spr_map_fst
#print axioms Hansen.NonStationaryTimeSeries.spr_map_snd
#print axioms Hansen.NonStationaryTimeSeries.spr_randomSample_fst
#print axioms Hansen.NonStationaryTimeSeries.spr_randomSample_snd
#print axioms Hansen.NonStationaryTimeSeries.spr_gauss_moments
#print axioms Hansen.NonStationaryTimeSeries.spr_gaussian_hyps
#print axioms Hansen.NonStationaryTimeSeries.spr_t_tendsto_gaussian
#print axioms Hansen.NonStationaryTimeSeries.spr_diverge
#print axioms Hansen.NonStationaryTimeSeries.spr_t_diverge
#print axioms Hansen.NonStationaryTimeSeries.vfcFidi
#print axioms Hansen.NonStationaryTimeSeries.vfc_continuous_fidi
#print axioms Hansen.NonStationaryTimeSeries.vfcEval
#print axioms Hansen.NonStationaryTimeSeries.vfcEvalFinset
#print axioms Hansen.NonStationaryTimeSeries.vfc_continuous_evalFinset
#print axioms Hansen.NonStationaryTimeSeries.vfc_continuous_eval
#print axioms Hansen.NonStationaryTimeSeries.vfc_measurableSpace_eq_comap
#print axioms Hansen.NonStationaryTimeSeries.vfcCylinders
#print axioms Hansen.NonStationaryTimeSeries.vfc_isPiSystem_cylinders
#print axioms Hansen.NonStationaryTimeSeries.vfc_measurableSpace_eq_generateFrom
#print axioms Hansen.NonStationaryTimeSeries.vfc_ext_of_evalFinset
#print axioms Hansen.NonStationaryTimeSeries.vfc_ext_of_fidi
#print axioms Hansen.NonStationaryTimeSeries.vfc_isTight_pi
#print axioms Hansen.NonStationaryTimeSeries.vfc_tendstoInDistribution_of_tight_of_fidi
#print axioms Hansen.NonStationaryTimeSeries.vfcWiener
#print axioms Hansen.NonStationaryTimeSeries.vfc_isProbabilityMeasure_wiener
#print axioms Hansen.NonStationaryTimeSeries.vfc_wiener_map_eval
#print axioms Hansen.NonStationaryTimeSeries.vfcLin
#print axioms Hansen.NonStationaryTimeSeries.vfc_continuous_lin
#print axioms Hansen.NonStationaryTimeSeries.vfc_lin_apply
#print axioms Hansen.NonStationaryTimeSeries.vfcVar
#print axioms Hansen.NonStationaryTimeSeries.vfc_bmVar_nonneg
#print axioms Hansen.NonStationaryTimeSeries.vfc_fidi_lin
#print axioms Hansen.NonStationaryTimeSeries.vfc_sum_bmVar
#print axioms Hansen.NonStationaryTimeSeries.vfc_var_nonneg
#print axioms Hansen.NonStationaryTimeSeries.vfc_fidi_law
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_vec_zero
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_vec_law
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_vec_increment
#print axioms Hansen.NonStationaryTimeSeries.def_16_1_vec_unique
#print axioms Hansen.NonStationaryTimeSeries.vfcCov
#print axioms Hansen.NonStationaryTimeSeries.vfcPsp
#print axioms Hansen.NonStationaryTimeSeries.vfc_measurable_of_mds
#print axioms Hansen.NonStationaryTimeSeries.vfc_measurable_psp
#print axioms Hansen.NonStationaryTimeSeries.vfc_avg
#print axioms Hansen.NonStationaryTimeSeries.vfc_identDistrib_coord
#print axioms Hansen.NonStationaryTimeSeries.vfc_max_small
#print axioms Hansen.NonStationaryTimeSeries.vfc_ite_mul_ite
#print axioms Hansen.NonStationaryTimeSeries.vfc_fidi_clt
#print axioms Hansen.NonStationaryTimeSeries.vfc_abs_polygonal_sub_floor_le
#print axioms Hansen.NonStationaryTimeSeries.vfc_fidi_psp_sub_le
#print axioms Hansen.NonStationaryTimeSeries.vfc_fidi_psp_sub_tendsto
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_1_vec
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_1_vec_initial
#print axioms Hansen.NonStationaryTimeSeries.vfc_polygonal_sum
#print axioms Hansen.NonStationaryTimeSeries.vfc_lin_mul
#print axioms Hansen.NonStationaryTimeSeries.vfc_tendstoInMeasure_pi
#print axioms Hansen.NonStationaryTimeSeries.vfc_tendstoInMeasure_of_abs_le
#print axioms Hansen.NonStationaryTimeSeries.vfc_shift_stat_erg
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_3_vec
#print axioms Hansen.NonStationaryTimeSeries.vsi_memLp_eval
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_eval_mul
#print axioms Hansen.NonStationaryTimeSeries.vsi_pathExt_eq
#print axioms Hansen.NonStationaryTimeSeries.vsi_memLp_pathExt
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_pathExt_mul
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_incr_mul
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_coord
#print axioms Hansen.NonStationaryTimeSeries.vsi_memLp_coord
#print axioms Hansen.NonStationaryTimeSeries.vsi_indep
#print axioms Hansen.NonStationaryTimeSeries.vsiIncr
#print axioms Hansen.NonStationaryTimeSeries.vsi_grid_double
#print axioms Hansen.NonStationaryTimeSeries.vsi_grid_mono
#print axioms Hansen.NonStationaryTimeSeries.vsi_riemann_succ
#print axioms Hansen.NonStationaryTimeSeries.vsi_riemann_dyadic_eq
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_incr_disjoint
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_incr_sq'
#print axioms Hansen.NonStationaryTimeSeries.vsi_continuous_riemann
#print axioms Hansen.NonStationaryTimeSeries.vsi_continuous_incr
#print axioms Hansen.NonStationaryTimeSeries.vsi_measurable_pathExt
#print axioms Hansen.NonStationaryTimeSeries.vsi_measurable_riemann
#print axioms Hansen.NonStationaryTimeSeries.vsi_measurable_incr
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_incr_sq
#print axioms Hansen.NonStationaryTimeSeries.vsi_integral_abs_incr_le
#print axioms Hansen.NonStationaryTimeSeries.vsi_ae_summable
#print axioms Hansen.NonStationaryTimeSeries.vsiIto
#print axioms Hansen.NonStationaryTimeSeries.vsi_cross_ae_tendsto
#print axioms Hansen.NonStationaryTimeSeries.vsi_tendstoInMeasure_coord
#print axioms Hansen.NonStationaryTimeSeries.vsi_ito_dyadic
#print axioms Hansen.NonStationaryTimeSeries.vsi_riemann_lin
#print axioms Hansen.NonStationaryTimeSeries.vsl_abs_integral_lip_sub_le
#print axioms Hansen.NonStationaryTimeSeries.vsl_tendstoInDistribution_of_approx
#print axioms Hansen.NonStationaryTimeSeries.vslBlk
#print axioms Hansen.NonStationaryTimeSeries.vsl_blk_zero
#print axioms Hansen.NonStationaryTimeSeries.vsl_blk_self
#print axioms Hansen.NonStationaryTimeSeries.vsl_blk_mono
#print axioms Hansen.NonStationaryTimeSeries.vsl_blk_le
#print axioms Hansen.NonStationaryTimeSeries.vsl_blk_gap
#print axioms Hansen.NonStationaryTimeSeries.vsl_sum_blocks
#print axioms Hansen.NonStationaryTimeSeries.vsl_sum_ite_block_abs_le
#print axioms Hansen.NonStationaryTimeSeries.vslClip
#print axioms Hansen.NonStationaryTimeSeries.vsl_abs_clip_le
#print axioms Hansen.NonStationaryTimeSeries.vsl_clip_eq
#print axioms Hansen.NonStationaryTimeSeries.vsl_continuous_clip
#print axioms Hansen.NonStationaryTimeSeries.vslE1
#print axioms Hansen.NonStationaryTimeSeries.vsl_term_props
#print axioms Hansen.NonStationaryTimeSeries.vsl_E1_small
#print axioms Hansen.NonStationaryTimeSeries.vsl_sxe_decomp
#print axioms Hansen.NonStationaryTimeSeries.vsl_E2_le
#print axioms Hansen.NonStationaryTimeSeries.vsl_tendstoInMeasure_pi
#print axioms Hansen.NonStationaryTimeSeries.vslSxe
#print axioms Hansen.NonStationaryTimeSeries.vslRiem
#print axioms Hansen.NonStationaryTimeSeries.vslIto
#print axioms Hansen.NonStationaryTimeSeries.vsl_continuous_riem
#print axioms Hansen.NonStationaryTimeSeries.vsl_measurable_sxe
#print axioms Hansen.NonStationaryTimeSeries.vsl_tendstoInMeasure_sub_iff
#print axioms Hansen.NonStationaryTimeSeries.vsl_E2_tendsto
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_6_vec
#print axioms Hansen.NonStationaryTimeSeries.vgr_pathExt_sum
#print axioms Hansen.NonStationaryTimeSeries.vgr_cross_sum
#print axioms Hansen.NonStationaryTimeSeries.vgr_gram_lin
#print axioms Hansen.NonStationaryTimeSeries.vgrGrid
#print axioms Hansen.NonStationaryTimeSeries.vgr_grid_var_pos
#print axioms Hansen.NonStationaryTimeSeries.vgr_span_null
#print axioms Hansen.NonStationaryTimeSeries.vgrDepSet
#print axioms Hansen.NonStationaryTimeSeries.vgr_isClosed_depSet
#print axioms Hansen.NonStationaryTimeSeries.vgr_det_eq_zero_mem_depSet
#print axioms Hansen.NonStationaryTimeSeries.vgr_depSet_null
#print axioms Hansen.NonStationaryTimeSeries.vgr_ae_det_ne_zero
#print axioms Hansen.NonStationaryTimeSeries.vgr_ae_det_lin_ne_zero
#print axioms Hansen.NonStationaryTimeSeries.vurGram
#print axioms Hansen.NonStationaryTimeSeries.vurSS
#print axioms Hansen.NonStationaryTimeSeries.vurS00
#print axioms Hansen.NonStationaryTimeSeries.vur_continuous_gram
#print axioms Hansen.NonStationaryTimeSeries.vur_cross_sub_le
#print axioms Hansen.NonStationaryTimeSeries.vur_mu_tendsto
#print axioms Hansen.NonStationaryTimeSeries.vur_tendstoInMeasure_of_abs_le
#print axioms Hansen.NonStationaryTimeSeries.vur_SS_sub_tendsto
#print axioms Hansen.NonStationaryTimeSeries.vur_moments_tendsto
#print axioms Hansen.NonStationaryTimeSeries.vur_inv_smul
#print axioms Hansen.NonStationaryTimeSeries.vur_continuousAt_inv
#print axioms Hansen.NonStationaryTimeSeries.vur_measurable_inv
#print axioms Hansen.NonStationaryTimeSeries.vurIto
#print axioms Hansen.NonStationaryTimeSeries.vurAhat
#print axioms Hansen.NonStationaryTimeSeries.vur_nAhat_eq
#print axioms Hansen.NonStationaryTimeSeries.vur_limit_eq
#print axioms Hansen.NonStationaryTimeSeries.vur_measurable_g16
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_16_p1
#print axioms Hansen.NonStationaryTimeSeries.vurS01
#print axioms Hansen.NonStationaryTimeSeries.vurS11
#print axioms Hansen.NonStationaryTimeSeries.vurTrace
#print axioms Hansen.NonStationaryTimeSeries.vur_trace_eq
#print axioms Hansen.NonStationaryTimeSeries.vur_trace_limit_eq
#print axioms Hansen.NonStationaryTimeSeries.vur_S00_tendsto
#print axioms Hansen.NonStationaryTimeSeries.theorem_16_22_trace
#print axioms Hansen.NonStationaryTimeSeries.vinsMu
#print axioms Hansen.NonStationaryTimeSeries.vinsP
#print axioms Hansen.NonStationaryTimeSeries.vins_randomSample
#print axioms Hansen.NonStationaryTimeSeries.vins_map_coord
#print axioms Hansen.NonStationaryTimeSeries.vins_coord_moments
#print axioms Hansen.NonStationaryTimeSeries.vins_cov
#print axioms Hansen.NonStationaryTimeSeries.vins_hyps
#print axioms Hansen.NonStationaryTimeSeries.vins_theorem_16_1_vec
#print axioms Hansen.NonStationaryTimeSeries.vins_theorem_16_6_vec
#print axioms Hansen.NonStationaryTimeSeries.vins_theorem_16_16_p1
#print axioms Hansen.NonStationaryTimeSeries.vins_theorem_16_22_trace
