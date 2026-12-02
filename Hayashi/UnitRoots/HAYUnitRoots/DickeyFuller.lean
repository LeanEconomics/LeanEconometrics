/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.Proposition92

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
