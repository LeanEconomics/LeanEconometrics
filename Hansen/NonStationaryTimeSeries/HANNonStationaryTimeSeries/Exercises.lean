/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.Instances
import HANNonStationaryTimeSeries.Trends
import Mathlib.Probability.CentralLimitTheorem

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
