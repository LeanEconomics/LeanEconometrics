/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.Trends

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
