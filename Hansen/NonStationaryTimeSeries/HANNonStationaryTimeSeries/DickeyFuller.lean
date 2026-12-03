/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.StochasticIntegral
import HAYUnitRoots.DickeyFuller
import HAYUnitRoots.DickeyFullerTrend
import HAYUnitRoots.ADFLinear
import HAYUnitRoots.ADFIntercept
import HAYUnitRoots.AugmentedDF
import HANNonStationaryTimeSeries.Johansen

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
