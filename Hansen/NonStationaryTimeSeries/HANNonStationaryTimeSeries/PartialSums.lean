/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.PartialSumProcess
import LimitTheorems.MartingaleFCLT
import LimitTheorems.MartingaleUI
import EMFErgodicStationary.MDSCLT
import EMFErgodicStationary.ErgodicTheorem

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
