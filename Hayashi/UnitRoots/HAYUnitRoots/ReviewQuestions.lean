/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.DickeyFullerTrend
import HAYUnitRoots.LinearI1
import EMFErgodicStationary.LinearCLT
import EMFErgodicStationary.ErgodicTheorem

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
