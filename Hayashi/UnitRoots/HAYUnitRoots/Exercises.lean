/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ReviewQuestions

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
