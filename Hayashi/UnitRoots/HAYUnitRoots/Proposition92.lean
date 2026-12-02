/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.PartialSumProcess
import HAYUnitRoots.SampleMoments
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.LLN

/-!
# Proposition 9.2: limits of sample moments of I(1) series

Hayashi, *Econometrics*, §9.2, Proposition 9.2, pp. 570–572 (the proof is cited to Stock 1994;
"a rather mechanical application of the FCLT and … the continuous mapping theorem").

For a sample `ξ_0, …, ξ_T` the six statistics of Proposition 9.2 are
`(a) T⁻²Σ ξ_{t−1}²`, `(b) T⁻¹Σ Δξ_t ξ_{t−1}`, `(c) T⁻²Σ (ξ^μ_{t−1})²`,
`(d) T⁻¹Σ Δξ_t ξ^μ_{t−1}`, `(e) T⁻²Σ (ξ^τ_{t−1})²`, `(f) T⁻¹Σ Δξ_t ξ^τ_{t−1}` (`prop92Stats`),
and their limits are `λ²∫W²`, `(λ²/2) W(1)² − γ₀/2`, `λ²∫(W^μ)²`,
`(λ²/2)[W^μ(1)² − W^μ(0)²] − γ₀/2`, `λ²∫(W^τ)²`, `(λ²/2)[W^τ(1)² − W^τ(0)²] − γ₀/2`
(`prop92Limit`), with `W` the identity process under `wienerMeasure`.

**The proof.** All six statistics are polynomials in five sample moments of the scaled sample
`s_k = ξ_k/√T` (`baseStats`: `s_0`, `s_T`, `T⁻¹Σ s_k`, `T⁻¹Σ (k/T) s_k`, `T⁻¹Σ s_k²`) and in
four nuisance quantities, `T⁻¹ Σ (Δξ_t)²` and three deterministic sequences
(`nuisStat`; `prop92Stats_eq_map`, the FWL/OLS algebra of (9.2.14) and (9.2.16)). The five
moments are within `(2‖F‖ + 1) D + ‖F‖/T` of the continuous functionals
`(f(0), f(1), ∫f, ∫rf, ∫f²)` (`pathStats`) of the partial-sum process `F = polygonal T s`,
where `D = T⁻¹Σ|Δs_k| ≤ (T⁻¹ · T⁻¹Σ(Δξ_t)²)^{1/2}` (`p92_baseStats_sub_le`). So, given

* the **FCLT** `polygonal T (ξ/√T) ⇒ λW` and
* the **law of large numbers** `T⁻¹ Σ (Δξ_t)² →p γ₀`,

the continuous mapping theorem, Slutsky's theorem (joint convergence with the constants) and the
converging-together lemma give the joint convergence (`prop_9_2_of_fclt`). The FCLT holds for
linear I(1) processes by the Beveridge–Nelson decomposition (`fclt_I1`, module
`BeveridgeNelson`); the random-walk case is `prop_9_2_randomWalk`.

The limit of (b) is `(λ²/2)(W(1)² − W(0)²) − γ₀/2` for every path and equals the book's
`(λ²/2) W(1)² − γ₀/2` almost surely (`W(0) = 0`, `def_9_3_zero`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-! ### The statistics and their limits -/

/-- The six statistics (a)–(f) of Proposition 9.2 for a sample `ξ_0, …, ξ_T`. -/
noncomputable def prop92Stats (T : ℕ) (ξ : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (urSq T ξ, urCross T ξ ξ, urSq T (demeanSeq T ξ), urCross T ξ (demeanSeq T ξ),
    urSq T (detrendSeq T ξ), urCross T ξ (detrendSeq T ξ))

/-- The six limits (a)–(f) of Proposition 9.2, functions of the Wiener path `f`. -/
noncomputable def prop92Limit (lam γ0 : ℝ) (f : C(unitInterval, ℝ)) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (lam ^ 2 * wSqInt f, lam ^ 2 / 2 * f 1 ^ 2 - γ0 / 2, lam ^ 2 * wSqInt (demeanPath f),
    lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2,
    lam ^ 2 * wSqInt (detrendPath f),
    lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2)

/-- The five sample moments of a scaled sample `s`: `s_0`, `s_T`, `T⁻¹Σ s_k`,
`T⁻¹Σ (k/T) s_k`, `T⁻¹Σ s_k²` (sums over `k < T`). -/
noncomputable def baseStats (T : ℕ) (s : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (s 0, s T, (1 / (T : ℝ)) * ∑ k ∈ range T, s k,
    (1 / (T : ℝ)) * ∑ k ∈ range T, ((k : ℝ) / T) * s k,
    (1 / (T : ℝ)) * ∑ k ∈ range T, s k ^ 2)

/-- The continuous functionals `(f(0), f(1), ∫₀¹ f, ∫₀¹ r f, ∫₀¹ f²)` of a path. -/
noncomputable def pathStats (f : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (f 0, f 1, wInt f, wLinInt f, wSqInt f)

/-- The nuisance quantities: `q = T⁻¹Σ(Δξ)²`, `t̄/T = (T − 1)/(2T)`,
`T²/Σ(t − t̄)² · T = 12T²/(T² − 1)` and `1/T`. -/
noncomputable def nuisStat (T : ℕ) (q : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q, ((T : ℝ) - 1) / (2 * T), 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1), 1 / (T : ℝ))

/-- The limits of the nuisance quantities. -/
noncomputable def nuisLimit (γ0 : ℝ) : ℝ × ℝ × ℝ × ℝ := (γ0, 1 / 2, 12, 0)

/-- `(b)` as a function of the moments: `(z_T² − z_0²)/2 − q/2`. -/
noncomputable def p92b (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (x.2.1 ^ 2 - x.1 ^ 2) / 2 - n.1 / 2

/-- The scaled OLS time coefficient `√T δ̂ = κ (m₁ − r̄ m₀)`. -/
noncomputable def p92dh (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  n.2.2.1 * (x.2.2.2.1 - n.2.1 * x.2.2.1)

/-- The scaled OLS intercept `α̂/√T = m₀ − (√T δ̂) r̄`. -/
noncomputable def p92ah (x : ℝ × ℝ × ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.2.2.1 - p92dh x n * n.2.1

/-- The six statistics as polynomials in the moments and the nuisance quantities. -/
noncomputable def prop92Map (v : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (v.1.2.2.2.2, p92b v.1 v.2, v.1.2.2.2.2 - v.1.2.2.1 ^ 2,
    p92b v.1 v.2 - v.1.2.2.1 * (v.1.2.1 - v.1.1),
    v.1.2.2.2.2 - p92ah v.1 v.2 * v.1.2.2.1 - p92dh v.1 v.2 * v.1.2.2.2.1,
    p92b v.1 v.2 - p92ah v.1 v.2 * (v.1.2.1 - v.1.1) - p92dh v.1 v.2 * (v.1.2.1 - v.1.2.2.1)
      - p92dh v.1 v.2 * (v.1.1 - v.1.2.1) * v.2.2.2.2)

/-- `prop92Map` is continuous (a polynomial). -/
theorem continuous_prop92Map : Continuous prop92Map := by
  unfold prop92Map p92ah
  unfold p92b p92dh
  fun_prop

/-- `pathStats` is continuous on the path space. -/
theorem continuous_pathStats : Continuous pathStats := by
  unfold pathStats
  exact (continuous_eval_const 0).prodMk ((continuous_eval_const 1).prodMk
    (continuous_wInt.prodMk (continuous_wLinInt.prodMk continuous_wSqInt)))

/-! ### The algebra -/

/-- Expansion of the detrended sum of squares. -/
theorem p92_sum_sq_trend (T : ℕ) (ξ : ℕ → ℝ) (a d : ℝ) :
    ∑ k ∈ range T, (ξ k - a - d * k) ^ 2 =
      ∑ k ∈ range T, ξ k ^ 2 - 2 * a * ∑ k ∈ range T, ξ k
        - 2 * d * ∑ k ∈ range T, (k : ℝ) * ξ k + T * a ^ 2
        + 2 * a * d * ((T : ℝ) * ((T : ℝ) - 1) / 2)
        + d ^ 2 * (((T : ℝ) - 1) * T * (2 * T - 1) / 6) := by
  rw [← smom_sum_id, ← smom_sum_sq]
  have e : ∀ k : ℕ, (ξ k - a - d * k) ^ 2 =
      ξ k ^ 2 - 2 * a * ξ k - 2 * d * ((k : ℝ) * ξ k) + a ^ 2 + 2 * a * d * k
        + d ^ 2 * (k : ℝ) ^ 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => e k]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]

/-- Expansion of the detrended cross product. -/
theorem p92_sum_cross_trend (T : ℕ) (ξ : ℕ → ℝ) (a d : ℝ) :
    ∑ k ∈ range T, (ξ (k + 1) - ξ k) * (ξ k - a - d * k) =
      (ξ T ^ 2 - ξ 0 ^ 2) / 2 - (∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2) / 2
        - a * (ξ T - ξ 0) - d * (T * ξ T - ∑ k ∈ range T, ξ k - ξ T + ξ 0) := by
  rw [← smom_sum_diff_mul, ← smom_sum_diff, ← smom_sum_mul_diff]
  have e : ∀ k : ℕ, (ξ (k + 1) - ξ k) * (ξ k - a - d * k) =
      (ξ (k + 1) - ξ k) * ξ k - a * (ξ (k + 1) - ξ k) - d * ((k : ℝ) * (ξ (k + 1) - ξ k)) :=
    fun k => by ring
  rw [sum_congr rfl fun k _ => e k]
  simp only [sum_sub_distrib, ← mul_sum]

/-- **The algebra of Proposition 9.2**: for `T ≥ 2` the six statistics are `prop92Map` of the
moments of `s = ξ/√T` and of the nuisance quantities. -/
theorem prop92Stats_eq_map {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    prop92Stats T ξ = prop92Map (baseStats T (fun k => ξ k / √(T : ℝ)),
      nuisStat T (incrSq T ξ)) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hT1' : (T : ℝ) - 1 ≠ 0 := by linarith
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  set u := √(T : ℝ) with hu_def
  set S0 := ∑ k ∈ range T, ξ k with hS0
  set S1 := ∑ k ∈ range T, (k : ℝ) * ξ k with hS1
  set S2 := ∑ k ∈ range T, ξ k ^ 2 with hS2
  set Q := ∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2 with hQ
  have b0 : ∑ k ∈ range T, ξ k / u = S0 / u := (sum_div _ _ _).symm
  have b1 : ∑ k ∈ range T, (k : ℝ) / T * (ξ k / u) = S1 / (T * u) := by
    rw [hS1, sum_div]
    exact sum_congr rfl fun k _ => by field_simp
  have b2 : ∑ k ∈ range T, (ξ k / u) ^ 2 = S2 / u ^ 2 := by
    rw [hS2, sum_div]
    exact sum_congr rfl fun k _ => by rw [div_pow]
  have hX : ∑ k ∈ range T, (ξ (k + 1) - ξ k) * ξ k = (ξ T ^ 2 - ξ 0 ^ 2) / 2 - Q / 2 :=
    smom_sum_diff_mul T ξ
  have hdm : ∀ k, demeanSeq T ξ k = ξ k - lagMean T ξ - 0 * (k : ℝ) := fun k => by
    unfold demeanSeq; ring
  have hdt : ∀ k, detrendSeq T ξ k = ξ k - trendIntercept T ξ - trendSlope T ξ * (k : ℝ) :=
    fun k => rfl
  simp only [prop92Stats, prop92Map, baseStats, nuisStat, p92b, p92dh, p92ah, urSq, urCross,
    incrSq, b0, b1, b2, hX]
  simp only [hdm, hdt, p92_sum_sq_trend, p92_sum_cross_trend, trendIntercept, trendSlope,
    lagMean, ← hS0, ← hS1, ← hS2, ← hQ]
  rw [← hu]
  have hu2 : u ^ 2 - 1 ≠ 0 := by rw [hu]; linarith
  have hu4 : (u ^ 2) ^ 2 - 1 ≠ 0 := by rw [hu]; exact hT1
  have hu1 : u ^ 4 - 1 ≠ 0 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact hu4
  have hu1' : -1 + u ^ 4 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact hu1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    simp only <;> field_simp <;> ring

/-! ### The limits -/

/-- `∫₀¹ c f = c ∫₀¹ f`. -/
theorem wInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wInt (c • f) = c * wInt f := by
  unfold wInt
  simp only [pathExt_smul, intervalIntegral.integral_const_mul]

/-- `∫₀¹ r (c f)(r) dr = c ∫₀¹ r f(r) dr`. -/
theorem wLinInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wLinInt (c • f) = c * wLinInt f := by
  unfold wLinInt
  simp only [pathExt_smul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- `∫₀¹ (c f)² = c² ∫₀¹ f²`. -/
theorem wSqInt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : wSqInt (c • f) = c ^ 2 * wSqInt f := by
  unfold wSqInt
  simp only [pathExt_smul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- The limit of the moment map at `(λ f, n₀)`: the book's limits, with `(b)` read as
`(λ²/2)(W(1)² − W(0)²) − γ₀/2`. -/
theorem prop92Map_limit (lam γ0 : ℝ) (f : C(unitInterval, ℝ)) :
    prop92Map (pathStats (lam • f), nuisLimit γ0) =
      (lam ^ 2 * wSqInt f, lam ^ 2 / 2 * (f 1 ^ 2 - f 0 ^ 2) - γ0 / 2,
        lam ^ 2 * wSqInt (demeanPath f),
        lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2,
        lam ^ 2 * wSqInt (detrendPath f),
        lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) := by
  simp only [prop92Map, pathStats, nuisLimit, p92b, p92dh, p92ah, wInt_smul, wLinInt_smul,
    wSqInt_smul, ContinuousMap.smul_apply, smul_eq_mul, wSqInt_demeanPath, wSqInt_detrendPath,
    demeanPath_apply, detrendPath_apply, Set.Icc.coe_one, Set.Icc.coe_zero, detrendA, detrendD]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    simp only <;> ring

/-! ### Converging together -/

/-- The moments of `s` are within `(2‖F‖ + 1) D + ‖F‖/T` of the path functionals of
`F = polygonal T s`, `D = T⁻¹ Σ_{k<T} |s_{k+1} − s_k|`. -/
theorem p92_baseStats_sub_le {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    ‖baseStats T s - pathStats (polygonal T s)‖ ≤
      (2 * ‖polygonal T s‖ + 1) * ((1 / (T : ℝ)) * ∑ k ∈ range T, |s (k + 1) - s k|)
        + ‖polygonal T s‖ / T := by
  set F := polygonal T s
  set D := (1 / (T : ℝ)) * ∑ k ∈ range T, |s (k + 1) - s k| with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hFT : 0 ≤ ‖F‖ / T := by positivity
  have h0 := psum_wInt_sub hT s
  have h1 := psum_wLinInt_sub hT s
  have h2 := psum_wSqInt_sub hT s
  simp only [baseStats, pathStats, Prod.mk_sub_mk, F, polygonal_zero_point, polygonal_one_point,
    sub_self]
  simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
  refine max_le (by positivity) (max_le (by positivity) (max_le ?_ (max_le ?_ ?_)))
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith

/-- Convergence in probability of a deterministic sequence. -/
theorem p92_tendstoInMeasure_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {a : ℕ → E} {c : E} (h : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun n (_ : Ω) => a n) atTop (fun _ => c) :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => h)

/-- The deterministic nuisance quantities converge: `(T − 1)/(2T) → 1/2`,
`12T²/(T² − 1) → 12`, `1/T → 0`. -/
theorem p92_tendsto_nuis :
    Tendsto (fun T : ℕ => (((T : ℝ) - 1) / (2 * T), 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1),
      1 / (T : ℝ))) atTop (𝓝 (1 / 2, 12, 0)) := by
  have hinv : Tendsto (fun T : ℕ => 1 / (T : ℝ)) atTop (𝓝 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun T : ℕ => ((T : ℝ) - 1) / (2 * T)) atTop (𝓝 (1 / 2)) := by
    have : Tendsto (fun T : ℕ => 1 / 2 - (1 / 2) * (1 / (T : ℝ))) atTop (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with T hT
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    field_simp
  have h2 : Tendsto (fun T : ℕ => 12 * (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 - 1)) atTop (𝓝 12) := by
    have : Tendsto (fun T : ℕ => 12 / (1 - (1 / (T : ℝ)) ^ 2)) atTop (𝓝 (12 / (1 - 0 ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (hinv.pow 2)) (by norm_num)
    rw [show (12 : ℝ) / (1 - 0 ^ 2) = 12 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  exact h1.prodMk_nhds (h2.prodMk_nhds hinv)

/-- Convergence in distribution is unaffected by changing finitely many terms. -/
theorem p92_congr_eventually {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E}
    {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hY : ∀ n, AEMeasurable (Y n) P) (heq : ∀ᶠ n in atTop, X n = Y n) :
    TendstoInDistribution Y atTop Z (fun _ => P) P' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr' (heq.mono fun n hn => Subtype.ext (by simp only [hn]))

/-! ### Proposition 9.2 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The joint convergence behind Proposition 9.2: if the partial-sum process of the sample
converges to `λ W` and `T⁻¹ Σ (Δξ_t)² →p γ₀`, then the five sample moments of `ξ/√T` and the
nuisance quantities converge jointly to `(pathStats (λ W), (γ₀, 1/2, 12, 0))`. -/
theorem prop92_base_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (baseStats T (fun k => ξ k ω / √(T : ℝ)),
      nuisStat T (incrSq T (fun k => ξ k ω)))) atTop
      (fun f => (pathStats (lam • f), nuisLimit γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set F : ℕ → Ω → C(unitInterval, ℝ) := fun T ω => polygonal T (fun k => ξ k ω / √(T : ℝ))
    with hFdef
  set q : ℕ → Ω → ℝ := fun T ω => incrSq T (fun k => ξ k ω) with hqdef
  have hFm : ∀ T, Measurable (F T) := fun T =>
    measurable_polygonal_comp (fun k => (hξm k).div_const _) T
  have hqm : ∀ T, Measurable (q T) := fun T => by
    simp only [hqdef, incrSq]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      ((hξm (k + 1)).sub (hξm k)).pow_const 2)
  -- the nuisance quantities converge in probability to constants
  have hN : TendstoInMeasure P (fun T ω => nuisStat T (q T ω)) atTop
      (fun _ => nuisLimit γ0) := by
    have h := theorem_6_6_pair (g := id) hq (p92_tendstoInMeasure_const p92_tendsto_nuis)
      continuousAt_id
    exact h
  have hNm : ∀ T, AEMeasurable (fun ω => nuisStat T (q T ω)) P := fun T =>
    ((hqm T).prodMk measurable_const).aemeasurable
  -- the path functionals and the joint convergence with the constants
  have hΦ := hF.continuous_comp continuous_pathStats
  have hJ := hΦ.prodMk_of_tendstoInMeasure_const _ (fun T ω => nuisStat T (q T ω)) _ hN hNm
  -- the sample moments
  set B : ℕ → Ω → ℝ × ℝ × ℝ × ℝ × ℝ := fun T ω => baseStats T (fun k => ξ k ω / √(T : ℝ))
    with hBdef
  have hBm : ∀ T, Measurable (B T) := fun T => by
    simp only [hBdef, baseStats]
    refine ((hξm 0).div_const _).prodMk (((hξm T).div_const _).prodMk
      ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (hξm k).div_const _)).prodMk
      ((measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((hξm k).div_const _))).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((hξm k).div_const _).pow_const 2)))))
  -- the discrepancy tends to zero in probability
  have hD : TendstoInMeasure P (fun (T : ℕ) ω => (1 / (T : ℝ)) *
      ∑ k ∈ range T, |ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)|) atTop 0 := by
    have hqT : TendstoInMeasure P (fun (T : ℕ) ω => q T ω * (1 / (T : ℝ))) atTop (fun _ => 0) := by
      have h := cmt_plim_mul hq (p92_tendstoInMeasure_const (P := P)
        (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat)
      rw [mul_zero] at h
      exact h
    have hsq := theorem_6_6 hqT (g := fun x => √|x|) (by fun_prop)
    simp only [abs_zero, Real.sqrt_zero] at hsq
    rw [tendstoInMeasure_iff_norm] at hsq ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsq ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    refine hω.trans ?_
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hu : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
    have hCS := psum_sum_abs_sq_le hT (fun k => ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ))
    have he : (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)) ^ 2
        = q T ω * (1 / (T : ℝ)) := by
      simp only [hqdef, incrSq, ← sub_div, div_pow, Real.sq_sqrt hTpos.le, ← sum_div]
      ring
    rw [he] at hCS
    have hnn : 0 ≤ (1 / (T : ℝ)) *
        ∑ k ∈ range T, |ξ (k + 1) ω / √(T : ℝ) - ξ k ω / √(T : ℝ)| :=
      mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
    rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (hCS.trans (le_abs_self _))
  -- `‖F‖` is bounded in probability
  have hOp : IsOpOne P (fun T ω => 2 * ‖F T ω‖ + 1) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => 2 * ‖f‖ + 1) (by fun_prop))
  have hOp' : IsOpOne P (fun T ω => ‖F T ω‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  have hE1 := stochorder_isop_mul_isOpOne hD hOp
  have hE2 := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P)
    (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat) hOp'
  have hE := stochorder_isop_add hE1 hE2
  have hdiff : TendstoInMeasure P
      ((fun T ω => (B T ω, nuisStat T (q T ω))) -
        fun T ω => (pathStats (F T ω), nuisStat T (q T ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hE ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hE ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Pi.sub_apply, Prod.mk_sub_mk,
      sub_self] at hω ⊢
    refine hω.trans ?_
    have hb := p92_baseStats_sub_le hT (fun k => ξ k ω / √(T : ℝ))
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    refine hb.trans (le_trans ?_ (le_abs_self _))
    have e : ‖polygonal T (fun k => ξ k ω / √(T : ℝ))‖ / T =
        1 / (T : ℝ) * ‖F T ω‖ := by simp only [hFdef]; ring
    rw [e, mul_comm]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hJ hdiff
    fun T => ((hBm T).prodMk ((hqm T).prodMk measurable_const)).aemeasurable

/-- **Proposition 9.2 from the FCLT** (Hayashi, p. 570): if the partial-sum process of the
sample converges to `λ W` and `T⁻¹ Σ (Δξ_t)² →p γ₀`, then the six statistics (a)–(f)
converge jointly in distribution to the limits of Proposition 9.2. -/
theorem prop_9_2_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit lam γ0) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hM := hY.continuous_comp continuous_prop92Map
  -- identify the statistics and the limit
  have hlim : (prop92Map ∘ fun f => (pathStats (lam • f), nuisLimit γ0)) =ᵐ[wienerMeasure]
      prop92Limit lam γ0 := by
    filter_upwards [def_9_3_zero] with f hf0
    simp only [Function.comp_apply, prop92Map_limit, prop92Limit, hf0]
    ring_nf
  have hM' := hM.congr (fun _ => ae_of_all _ fun _ => rfl) hlim
  refine p92_congr_eventually hM' (fun T => ?_) ?_
  · have hc : Continuous (prop92Stats T) := by
      unfold prop92Stats urSq urCross demeanSeq detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hξm)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    simp only [Function.comp_apply]
    exact (prop92Stats_eq_map hT _).symm

/-! ### The random-walk case -/

/-- For a random walk `ξ_k = Y + e_0 + ⋯ + e_{k−1}` with i.i.d. square-integrable increments,
`T⁻¹ Σ (Δξ_t)² → E e² ` in probability (the strong law, F4's `theorem_6_2`). -/
theorem prop92_rw_incrSq [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e)
    (hL : MemLp (e 0) 2 P) {Y : Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ k ω, ξ k ω = Y ω + ∑ i ∈ range k, e i ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have h := (theorem_6_2 he (h := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).1
  refine h.congr_left fun T => ae_of_all _ fun ω => ?_
  simp only [sampleMean, incrSq, hξ, smul_eq_mul, one_div, sum_range_succ]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- The remainder `0` is negligible. -/
theorem prop92_maxNorm_zero [IsProbabilityMeasure P] : TendstoInMeasure P
    (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (T + 1) ω)
    atTop 0 := by
  have h0 : ∀ (T : ℕ) (ω : Ω), maxNorm (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (T + 1) ω = 0 := by
    intro T ω
    simp [maxNorm]
  simp only [h0, mul_zero]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_const_nhds)

/-- **Proposition 9.2 for a driftless random walk** (Hayashi, pp. 570–571, the case discussed
around (9.2.18)): `ξ_k = ξ_0 + e_1 + ⋯ + e_k` with i.i.d. increments, `E e = 0`,
`σ² = E e² > 0` and any initial value; then `λ² = γ₀ = σ²` and (a)–(f) hold jointly. -/
theorem prop_9_2_randomWalk [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ}
    (he : RandomSample P e) (hL : MemLp (e 0) 2 P) (h0 : ∫ ω, e 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : Ω → ℝ} (hY : Measurable Y) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ k ω, ξ k ω = Y ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit (√(∫ ω, e 0 ω ^ 2 ∂P)) (∫ ω, e 0 ω ^ 2 ∂P)) (fun _ => P)
      wienerMeasure := by
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have : ξ k = fun ω => Y ω + ∑ i ∈ range k, e i ω := funext (hξ k)
    rw [this]
    exact hY.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := ξ) (R := fun _ _ => 0) 1 hY (fun _ => measurable_const)
    (fun k ω => by rw [hξ, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  exact prop_9_2_of_fclt hξm _ _ hF (prop92_rw_incrSq he hL hξ)

end Hayashi.UnitRoots
