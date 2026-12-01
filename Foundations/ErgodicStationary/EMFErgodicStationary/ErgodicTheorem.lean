/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.Ergodic
import EMFErgodicStationary.CovarianceStationary
import EMFAsymptotics.CLT
import LimitTheorems.BirkhoffErgodic
import ErgodicTheory.ErgodicTheorem

/-!
# The ergodic theorem (Hayashi §2.2, pp. 101–102; Hansen §§14.7–14.8, pp. 451–453)

For a strictly stationary and ergodic `ℕ`-indexed process with `E‖X‖ < ∞` the sample mean
converges to the population mean almost surely, in `L¹` and in probability. Everything is
derived from Birkhoff's theorem for the measure-preserving shift on path space
(Meyn–Tweedie's `ae_tendsto_birkhoffAverage_of_ergodic`, DynamicProgramming
`StochasticStability/LimitTheorems`, and Miao's `theorem_4_1_1_ergodic_L1`).

* `ergthm_path`: the ergodic theorem for any integrable function `φ` of the whole path,
  `(1/n) Σ_{t<n} φ(X_t, X_{t+1}, …) → E φ(X_0, X_1, …)` a.s.; `ergthm_path_L1` in `L¹`.
* Hayashi's **Ergodic Theorem** (p. 101) and Hansen's **Theorem 14.9** (p. 453): `ergthm_ae`
  (scalar, a.s.), `ergthm_tendstoInMeasure` and `ergthm_L1` (scalar, (14.7) and (14.6)),
  `ergthm_vec_ae` (vectors, a.s.) and `theorem_14_9` (vectors: `E‖Ȳ − μ‖ → 0` and `Ȳ →p μ`).
* Hayashi, p. 102: "any moment of a stationary and ergodic process (if it exists and is finite)
  is consistently estimated by the sample moment": `ergthm_comp` (`(1/n) Σ f(z_i) → E f(z_i)`),
  `ergthm_second_moment` (`(1/n) Σ z_i z_i' → E(z_i z_i')`, matrices) and the lagged cross
  moments `ergthm_lag_moment` (`(1/n) Σ z_{i+j} z_i' → E(z_j z_0')`).
* Sample autocovariances (Hayashi (2.10.1), p. 146; Hansen (14.48) region): `ergthm_autocov`
  (`γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄) → γ_j` a.s.) and the vector version
  `ergthm_autocovMat` (entry by entry `Γ̂_j → Γ_j`).
* **Theorem 14.8** (`theorem_14_8`, Hansen p. 452): a stationary process is ergodic iff
  `(1/n) Σ_{ℓ=1}^n P(A_ℓ ∩ B) → P(A) P(B)` for all events `A, B` of the path. Hansen cites it
  (Walters, Corollary 1.14.2); here it is proved from the ergodic theorem.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### The ergodic theorem on path space -/

omit [MeasurableSpace E] in
/-- On `ℕ`, the iterates of the one-step shift are the shifts. -/
theorem ergthm_iterate_tshift (k : ℕ) : (tshift (E := E) 1)^[k] = tshift k :=
  funext (Miao.ErgodicTheory.iterate_shift_one k)

/-- The invariant events of the path law of an ergodic process are trivial. -/
theorem ergthm_herg {P : Measure Ω} {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (herg : IsErgodicProc P X) :
    ∀ A, MeasurableSet A → tshift 1 ⁻¹' A = A →
      procLaw P X A = 0 ∨ procLaw P X A = 1 := by
  intro A hA hinv
  rw [procLaw, Measure.map_apply (measurable_procPath hX) hA]
  exact erg_iff_shift_one.1 herg A hA hinv

/-- **The ergodic theorem for functions of the path** (Hayashi p. 102, Hansen Theorems 14.5 and
14.9 combined): if `X` is strictly stationary and ergodic and `φ` is a measurable function of
the path with `E|φ(X_0, X_1, …)| < ∞`, then `(1/n) Σ_{t<n} φ(X_t, X_{t+1}, …) → E φ(X_0, …)`
almost surely. Glued onto Meyn–Tweedie's `ae_tendsto_birkhoffAverage_of_ergodic`. -/
theorem ergthm_path {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {φ : (ℕ → E) → ℝ} (hφ : Measurable φ) (hint : Integrable (fun ω => φ (procPath X ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      φ (tshift t (procPath X ω))) atTop (𝓝 (∫ ω, φ (procPath X ω) ∂P)) := by
  have hΦ := measurable_procPath hX
  have := isProbabilityMeasure_procLaw (P := P) X
  have hint' : Integrable φ (procLaw P X) :=
    (integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).2 hint
  have h := MeynTweedie.LimitTheorems.ae_tendsto_birkhoffAverage_of_ergodic
    (measurePreserving_tshift hX hst 1) hφ hint' (ergthm_herg hX herg)
  have hE : ∫ x, φ x ∂procLaw P X = ∫ ω, φ (procPath X ω) ∂P :=
    integral_map hΦ.aemeasurable hφ.aestronglyMeasurable
  rw [hE] at h
  filter_upwards [ae_of_ae_map hΦ.aemeasurable h] with ω hω
  refine hω.congr fun n => ?_
  rw [MeynTweedie.LimitTheorems.birkhoffAverage_eq_div, birkhoffSum, div_eq_inv_mul]
  simp only [ergthm_iterate_tshift]

/-- The ergodic theorem for functions of the path in `L¹` (Hansen (14.6) for `φ(X_0, X_1, …)`):
`E|(1/n) Σ_{t<n} φ(X_t, …) − E φ| → 0`. Glued onto Miao's `theorem_4_1_1_ergodic_L1`. -/
theorem ergthm_path_L1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {φ : (ℕ → E) → ℝ} (hφ : Measurable φ) (hint : Integrable (fun ω => φ (procPath X ω)) P) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      φ (tshift t (procPath X ω)) - ∫ ω, φ (procPath X ω) ∂P| ∂P) atTop (𝓝 0) := by
  have hΦ := measurable_procPath hX
  have := isProbabilityMeasure_procLaw (P := P) X
  have hint' : Integrable φ (procLaw P X) :=
    (integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).2 hint
  have hmp := measurePreserving_tshift hX hst 1
  have hergM : Miao.ErgodicTheory.IsErgodic (procLaw P X) (tshift 1) :=
    (Miao.ErgodicTheory.isErgodic_iff_ergodic hmp).2 ((erg_iff_ergodic hX hst).1 herg)
  have h := Miao.ErgodicTheory.theorem_4_1_1_ergodic_L1 hmp hergM hφ hint'
  have hE : ∫ x, φ x ∂procLaw P X = ∫ ω, φ (procPath X ω) ∂P :=
    integral_map hΦ.aemeasurable hφ.aestronglyMeasurable
  rw [hE] at h
  refine h.congr fun n => ?_
  have hg : Measurable fun x : ℕ → E => |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      φ ((tshift 1)^[k] x) - ∫ ω, φ (procPath X ω) ∂P| := by
    refine continuous_abs.measurable.comp ((measurable_const.mul
      (Finset.measurable_sum _ fun k _ => ?_)).sub measurable_const)
    exact hφ.comp ((measurable_tshift 1).iterate k)
  rw [procLaw, integral_map hΦ.aemeasurable hg.aestronglyMeasurable]
  simp only [ergthm_iterate_tshift]

/-! ### Scalar processes -/

/-- Hayashi, **Ergodic Theorem** (p. 101), and Hansen, Theorem 14.9 (p. 453), almost sure
form: if `{z_i}` is stationary and ergodic with `E|z_i| < ∞`, then `z̄_n → E z_i` a.s. -/
theorem ergthm_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  filter_upwards [ergthm_path hX hst herg (measurable_pi_apply 0) hint] with ω hω
  refine hω.congr fun n => ?_
  simp [sampleMean]

/-- Hansen, **Theorem 14.9**, (14.7) (p. 453), scalar case: `Ȳ →p μ`. -/
theorem ergthm_tendstoInMeasure {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    TendstoInMeasure P (sampleMean X) atTop (fun _ => ∫ ω, X 0 ω ∂P) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (randomSample_measurable_sampleMean hX n).aestronglyMeasurable)
    (ergthm_ae hX hst herg hint)

/-- Hansen, **Theorem 14.9**, (14.6) (p. 453), scalar case: `E|Ȳ − μ| → 0`. -/
theorem ergthm_L1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    Tendsto (fun n => ∫ ω, |sampleMean X n ω - ∫ ω, X 0 ω ∂P| ∂P) atTop (𝓝 0) := by
  refine (ergthm_path_L1 hX hst herg (measurable_pi_apply 0) hint).congr fun n => ?_
  simp [sampleMean]

/-- Hayashi, p. 102: for any measurable `f` with `E|f(z_i)| < ∞`, the sample moment
`(1/n) Σ f(z_i)` of an ergodic stationary process converges to `E f(z_i)` almost surely and in
probability. -/
theorem ergthm_comp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {f : E → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (X 0 ω)) P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun t ω => f (X t ω)) n ω) atTop
      (𝓝 (∫ ω, f (X 0 ω) ∂P))) ∧
    TendstoInMeasure P (sampleMean (fun t ω => f (X t ω))) atTop
      (fun _ => ∫ ω, f (X 0 ω) ∂P) := by
  have hY : ∀ t, Measurable fun ω => f (X t ω) := fun t => hf.comp (hX t)
  exact ⟨ergthm_ae hY (stat_comp hX hst hf) (erg_comp herg hf) hint,
    ergthm_tendstoInMeasure hY (stat_comp hX hst hf) (erg_comp herg hf) hint⟩

/-! ### Vectors and matrices -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [MeasurableSpace Ω] in
/-- The `j`-th coordinate of a vector sample mean is the sample mean of the `j`-th
coordinates. -/
theorem ergthm_sampleMean_apply (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) (j : ι) :
    sampleMean X n ω j = sampleMean (fun t ω => X t ω j) n ω := by
  simp [sampleMean, WithLp.ofLp_sum, Finset.sum_apply]

/-- Hayashi, Ergodic Theorem (p. 101) for vector processes, almost sure form: `z̄_n → E z_i`. -/
theorem ergthm_vec_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  rw [modes_ae_tendsto_euclidean_iff]
  intro j
  have hc := covstat_measurable_coord (ι := ι) j
  have h := (ergthm_comp hX hst herg hc
    (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint)).1
  filter_upwards [h] with ω hω
  rw [clt_integral_euclidean_apply hint j]
  simpa only [ergthm_sampleMean_apply] using hω

/-- `‖v‖ ≤ Σ_j |v_j|` in `ℝ^ι`. -/
theorem ergthm_norm_le_sum (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ j, |v j| := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤ Real.sqrt ((∑ j, ‖v j‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _)
    _ = ∑ j, |v j| := by
        rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _)]
        rfl

/-- Hansen, **Theorem 14.9** (p. 453), the Ergodic Theorem: if `Y_t ∈ ℝ^m` is strictly
stationary, ergodic and `E‖Y‖ < ∞`, then (14.6) `E‖Ȳ − μ‖ → 0` and (14.7) `Ȳ →p μ`, with
`μ = E Y`. -/
theorem theorem_14_9 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hint : Integrable (X 0) P) :
    Tendsto (fun n => ∫ ω, ‖sampleMean X n ω - ∫ ω, X 0 ω ∂P‖ ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (sampleMean X) atTop (fun _ => ∫ ω, X 0 ω ∂P) := by
  have hint_t : ∀ t, Integrable (X t) P := fun t =>
    (stat_identDistrib hX hst t).integrable_iff.2 hint
  have hm : ∀ n, Measurable (sampleMean X n) := randomSample_measurable_sampleMean hX
  refine ⟨?_, tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    (ergthm_vec_ae hX hst herg hint)⟩
  have hcoord : ∀ j, Tendsto (fun n => ∫ ω, |sampleMean X n ω j - ∫ ω, X 0 ω j ∂P| ∂P) atTop
      (𝓝 0) := by
    intro j
    have hc := covstat_measurable_coord (ι := ι) j
    have hY : ∀ t, Measurable fun ω => X t ω j := fun t => hc.comp (hX t)
    have h := ergthm_L1 hY (stat_comp hX hst hc) (erg_comp herg hc)
      (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint)
    simpa only [ergthm_sampleMean_apply] using h
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hcoord j
  simp only [Finset.sum_const_zero] at hsum
  have hsmi : ∀ n, Integrable (sampleMean X n) P := by
    intro n
    have e : sampleMean X n = fun ω => (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, X t ω := rfl
    rw [e]
    exact (integrable_finsetSum _ fun t _ => hint_t t).smul ((n : ℝ)⁻¹)
  refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) hsum
  rw [← integral_finsetSum _ fun j _ => ?_]
  · refine integral_mono ((hsmi n).sub (integrable_const _)).norm
      (integrable_finsetSum _ fun j _ => ?_) fun ω => ?_
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hsmi n)).sub
        (integrable_const _)).abs
    · refine (ergthm_norm_le_sum _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.sub_apply, clt_integral_euclidean_apply hint j]
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hsmi n)).sub
      (integrable_const _)).abs

/-- Hayashi, p. 102: "suppose `{z_i}` is stationary and ergodic and `E(z_i z_i')` exists and is
finite. Then `(1/n) Σ z_i z_i'` is consistent for `E(z_i z_i')`": almost surely and in
probability, element by element (F4's `sampleMeanMat`). -/
theorem ergthm_second_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (a b : ι) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun t ω => Matrix.vecMulVec (X t ω : ι → ℝ) (X t ω : ι → ℝ)) n ω a b) atTop
        (𝓝 (∫ ω, X 0 ω a * X 0 ω b ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun t ω => Matrix.vecMulVec (X t ω : ι → ℝ) (X t ω : ι → ℝ)) n ω a b) atTop
        (fun _ => ∫ ω, X 0 ω a * X 0 ω b ∂P) := by
  have hf : Measurable fun x : EuclideanSpace ℝ ι => x a * x b :=
    (covstat_measurable_coord a).mul (covstat_measurable_coord b)
  have h := ergthm_comp hX hst herg hf
    ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL b))
  simp_rw [lln_sampleMeanMat_apply, Matrix.vecMulVec_apply]
  exact h

/-- Hayashi, p. 102, lagged cross moments: for an ergodic stationary vector process with
`E‖z‖² < ∞`, `(1/n) Σ_{t<n} z_{t+j} z_t' → E(z_j z_0')` almost surely, element by element. -/
theorem ergthm_lag_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (j : ℕ) (a b : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun t ω => X (t + j) ω a * X t ω b) n ω) atTop
      (𝓝 (∫ ω, X j ω a * X 0 ω b ∂P)) := by
  have hφ : Measurable fun x : ℕ → EuclideanSpace ℝ ι => x j a * x 0 b :=
    ((covstat_measurable_coord a).comp (measurable_pi_apply j)).mul
      ((covstat_measurable_coord b).comp (measurable_pi_apply 0))
  have hLj : MemLp (X j) 2 P := (stat_identDistrib hX hst j).memLp_iff.2 hL
  have h := ergthm_path hX hst herg hφ
    ((lln_memLp_two_coord hLj a).integrable_mul (lln_memLp_two_coord hL b))
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  simp only [sampleMean, smul_eq_mul, tshift_apply, procPath_apply, add_zero]

/-! ### Sample autocovariances -/

/-- If `(1/n) Σ_{s<n} y_s → L`, then also `(1/n) Σ_{s<n−j} y_s → L`. -/
theorem ergthm_tendsto_trunc {y : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, y s) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), y s) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (j : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.1 (le_trans (by omega) hn))
      exact this.ne'
    rw [Nat.cast_sub (by omega), sub_div, div_self hn0]
  have hcomp := h.comp (tendsto_sub_atTop_nat j)
  have := hratio.mul hcomp
  rw [one_mul] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
  · rw [h0]
    simp
  · have hm : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc ((n : ℝ)⁻¹), mul_comm ((n : ℝ)⁻¹),
      mul_assoc, ← mul_assoc ((n - j : ℕ) : ℝ), mul_inv_cancel₀ hm, one_mul]

/-- Sample cross-autocovariances of functions of an ergodic stationary process converge:
for measurable `u, v` with `E u(z)² < ∞` and `E v(z)² < ∞`,
`(1/n) Σ_{t=j}^{n−1} (u(z_t) − ū)(v(z_{t−j}) − v̄) → Cov(u(z_j), v(z_0))` almost surely. -/
theorem ergthm_autocov_comp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hLu : MemLp (fun ω => u (X 0 ω)) 2 P) (hLv : MemLp (fun ω => v (X 0 ω)) 2 P) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (u (X (s + j) ω) - sampleMean (fun t ω => u (X t ω)) n ω) *
        (v (X s ω) - sampleMean (fun t ω => v (X t ω)) n ω)) atTop
      (𝓝 (cov[fun ω => u (X j ω), fun ω => v (X 0 ω); P])) := by
  have hidj : IdentDistrib (X j) (X 0) P P := stat_identDistrib hX hst j
  have hLuj : MemLp (fun ω => u (X j ω)) 2 P := (hidj.comp hu).memLp_iff.2 hLu
  set μU := ∫ ω, u (X 0 ω) ∂P with hμU
  set μV := ∫ ω, v (X 0 ω) ∂P with hμV
  set M := ∫ ω, u (X j ω) * v (X 0 ω) ∂P with hM
  have hμUj : ∫ ω, u (X j ω) ∂P = μU := (hidj.comp hu).integral_eq
  -- the four averages
  have hφ1 : Measurable fun x : ℕ → E => u (x j) * v (x 0) :=
    (hu.comp (measurable_pi_apply j)).mul (hv.comp (measurable_pi_apply 0))
  have h1 := ergthm_path hX hst herg hφ1 (hLuj.integrable_mul hLv)
  have h2 := ergthm_path hX hst herg (hu.comp (measurable_pi_apply j))
    (hLuj.integrable one_le_two)
  have h3 := (ergthm_comp hX hst herg hv (hLv.integrable one_le_two)).1
  have h4 := (ergthm_comp hX hst herg hu (hLu.integrable one_le_two)).1
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  simp only [tshift_apply, procPath_apply, add_zero, Function.comp_apply] at h1 h2
  rw [hμUj] at h2
  set A := fun n => sampleMean (fun t ω => u (X t ω)) n ω
  set B := fun n => sampleMean (fun t ω => v (X t ω)) n ω
  have h3' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v (X s ω)) atTop
      (𝓝 μV) := h3.congr fun n => rfl
  have t1 := ergthm_tendsto_trunc h1 j
  have t2 := ergthm_tendsto_trunc h2 j
  have t3 := ergthm_tendsto_trunc h3' j
  have hratio : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have := ergthm_tendsto_trunc (y := fun _ => (1 : ℝ)) (L := 1) ?_ j
    · refine this.congr fun n => ?_
      simp [div_eq_inv_mul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [inv_mul_cancel₀ this]
  have hlim := ((t1.sub (h3.mul t2)).sub (h4.mul t3)).add ((hratio.mul h4).mul h3)
  have hcov : cov[fun ω => u (X j ω), fun ω => v (X 0 ω); P] =
      M - μV * μU - μU * μV + 1 * μU * μV := by
    rw [covariance_eq_sub hLuj hLv, hμUj]
    simp only [Pi.mul_apply]
    ring
  rw [hcov]
  convert hlim using 2 with n
  simp only [A, B]
  rw [div_eq_mul_inv]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Hayashi, (2.10.1) and Review Question 2.10.1 (pp. 146–147), Hansen, Exercise 14.1: for a
scalar ergodic stationary process with `E z² < ∞` the sample autocovariance
`γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄)` converges almost surely to `γ_j`. -/
theorem ergthm_autocov {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hL : MemLp (X 0) 2 P) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P X j)) :=
  ergthm_autocov_comp hX hst herg measurable_id measurable_id hL hL j

/-- Hansen, Exercise 14.1 (p. 508), corrected (the book prints `ρ̂(k) →p γ(k)`): for a scalar
ergodic stationary process with `E Y² < ∞` and `γ(0) ≠ 0`, the sample autocorrelation
`ρ̂(k) = γ̂(k)/γ̂(0)` converges to `ρ(k)` almost surely and in probability, and `γ̂(k) →p γ(k)`. -/
theorem ergthm_autocorr {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hL : MemLp (X 0) 2 P) (h0 : autocov P X 0 ≠ 0) (k : ℕ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - k),
      (X (s + k) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) /
      ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - 0),
      (X (s + 0) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω))) atTop
      (𝓝 (autocorr P X k))) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - k),
      (X (s + k) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (fun _ => autocov P X k) := by
  have hm : ∀ (j n : ℕ), Measurable fun ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) := by
    intro j n
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun s _ => ?_)
    exact ((hX (s + j)).sub (randomSample_measurable_sampleMean hX n)).mul
      ((hX s).sub (randomSample_measurable_sampleMean hX n))
  refine ⟨?_, tendstoInMeasure_of_tendsto_ae (fun n => (hm k n).aestronglyMeasurable)
    (ergthm_autocov hX hst herg hL k)⟩
  filter_upwards [ergthm_autocov hX hst herg hL k, ergthm_autocov hX hst herg hL 0]
    with ω hk h0'
  exact hk.div h0' h0

/-- The vector form of `ergthm_autocov`: the sample autocovariance matrix
`Γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄)'` converges to `Γ_j` almost surely, entry by
entry. -/
theorem ergthm_autocovMat {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (j : ℕ) (a b : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω a - sampleMean X n ω a) * (X s ω b - sampleMean X n ω b)) atTop
      (𝓝 (autocovMat P X j a b)) := by
  have h := ergthm_autocov_comp hX hst herg (covstat_measurable_coord a)
    (covstat_measurable_coord b) (lln_memLp_two_coord hL a) (lln_memLp_two_coord hL b) j
  simpa only [ergthm_sampleMean_apply, autocovMat, crossCov, Matrix.of_apply] using h

/-! ### Theorem 14.8 -/

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- `1_S(f(x)) = 1_{f⁻¹S}(x)`. -/
theorem ergthm_indicator_comp {α β : Type*} (f : α → β) (S : Set β) (x : α) :
    S.indicator (1 : β → ℝ) (f x) = (f ⁻¹' S).indicator 1 x := by
  by_cases h : f x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ f ⁻¹' S from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ f ⁻¹' S from h)]

/-- Hansen, **Theorem 14.8** (p. 452): a stationary process is ergodic iff for all events
`A = {(Y_t, Y_{t+1}, …) ∈ G}` and `B = {(Y_t, …) ∈ H}` of the path,
`(1/n) Σ_{ℓ=1}^n P(A_ℓ ∩ B) → P(A) P(B)`, where `A_ℓ = {(Y_{t+ℓ}, …) ∈ G}` is the time-shifted
event. Hansen cites it (Walters, Corollary 1.14.2); here `⇒` is the ergodic theorem for `1_G`
integrated against `1_H`, and `⇐` takes `A = B` invariant. -/
theorem theorem_14_8 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) :
    IsErgodicProc P X ↔ ∀ G H : Set (ℕ → E), MeasurableSet G → MeasurableSet H →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' G) ∩ procPath X ⁻¹' H)) atTop
        (𝓝 (P.real (procPath X ⁻¹' G) * P.real (procPath X ⁻¹' H))) := by
  have hΦ := measurable_procPath hX
  constructor
  · intro herg G H hG hH
    have hφ : Measurable fun x : ℕ → E => G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 x) :=
      (measurable_one.indicator hG).comp (measurable_tshift 1)
    have hint : Integrable (fun ω => G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (procPath X ω))) P := by
      refine Integrable.of_bound (C := 1) (hφ.comp hΦ).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
    have hE : ∫ ω, G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (procPath X ω)) ∂P =
        P.real (procPath X ⁻¹' G) := by
      have e : (fun ω => G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (procPath X ω))) =
          (procPath X ⁻¹' (tshift 1 ⁻¹' G)).indicator 1 := by
        funext ω
        rw [ergthm_indicator_comp (fun ω => tshift 1 (procPath X ω))]
        rfl
      rw [e, integral_indicator_one (hΦ ((measurable_tshift 1) hG)), measureReal_def,
        measureReal_def, ← Measure.map_apply hΦ ((measurable_tshift 1) hG),
        ← Measure.map_apply hΦ hG]
      change ENNReal.toReal ((procLaw P X) _) = ENNReal.toReal ((procLaw P X) _)
      rw [(measurePreserving_tshift hX hst 1).measure_preimage hG.nullMeasurableSet]
    have h := ergthm_path hX hst herg hφ hint
    rw [hE] at h
    set Hs := procPath X ⁻¹' H with hHs
    have hHm : MeasurableSet Hs := hΦ hH
    -- dominated convergence for the averages times `1_H`
    set g : ℕ → Ω → ℝ := fun n ω => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (tshift t (procPath X ω)))) *
        Hs.indicator 1 ω with hg
    have hgm : ∀ n, Measurable (g n) := by
      intro n
      refine (measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)).mul
        (measurable_one.indicator hHm)
      exact hφ.comp ((measurable_tshift t).comp hΦ)
    have hind_le : ∀ x : ℕ → E, |G.indicator (1 : (ℕ → E) → ℝ) x| ≤ 1 := by
      intro x
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
    have hgb : ∀ n ω, ‖g n ω‖ ≤ 1 := by
      intro n ω
      rw [Real.norm_eq_abs, hg, abs_mul]
      have hH1 : |Hs.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
        simp only [Set.indicator, Pi.one_apply]
        split_ifs <;> norm_num
      have havg : |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (tshift t (procPath X ω)))| ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp
        rw [abs_mul, abs_inv, Nat.abs_cast]
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [inv_mul_le_iff₀ hnpos, mul_one]
        calc |∑ t ∈ Finset.range n, G.indicator (1 : (ℕ → E) → ℝ)
              (tshift 1 (tshift t (procPath X ω)))|
            ≤ ∑ t ∈ Finset.range n, |G.indicator (1 : (ℕ → E) → ℝ)
              (tshift 1 (tshift t (procPath X ω)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun t _ => hind_le _
          _ = n := by simp
      calc _ ≤ 1 * 1 := mul_le_mul havg hH1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hlimg : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop
        (𝓝 (P.real (procPath X ⁻¹' G) * Hs.indicator 1 ω)) := by
      filter_upwards [h] with ω hω
      exact hω.mul tendsto_const_nhds
    have hdom := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hgm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hgb n)) hlimg
    rw [integral_const_mul, integral_indicator_one hHm] at hdom
    have hshift : ∀ t, (fun ω => G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (tshift t (procPath X ω))) * Hs.indicator 1 ω) =
        (procPath X ⁻¹' (tshift (t + 1) ⁻¹' G) ∩ Hs).indicator 1 := by
      intro t
      funext ω
      have e : tshift 1 (tshift t (procPath X ω)) = tshift (t + 1) (procPath X ω) := by
        funext s
        simp only [tshift_apply, procPath_apply]
        congr 1
        ring
      rw [e, ergthm_indicator_comp (fun ω => tshift (t + 1) (procPath X ω)),
        Set.inter_indicator_one]
      rfl
    refine hdom.congr fun n => ?_
    have hpt : g n = fun ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (tshift t (procPath X ω))) * Hs.indicator 1 ω := by
      funext ω
      rw [hg]
      simp only [Finset.sum_mul, mul_assoc]
    rw [hpt, integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hshift t, integral_indicator_one ((hΦ ((measurable_tshift (t + 1)) hG)).inter hHm)]
    · intro t _
      rw [hshift t]
      exact (integrable_const 1).indicator ((hΦ ((measurable_tshift (t + 1)) hG)).inter hHm)
  · intro h A hA hinv
    have hlim := h A A hA hA
    have hconst : ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' A) ∩ procPath X ⁻¹' A) =
        P.real (procPath X ⁻¹' A) := by
      intro n hn
      simp only [hinv, Set.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    have hlim2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' A) ∩ procPath X ⁻¹' A)) atTop
        (𝓝 (P.real (procPath X ⁻¹' A))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hconst n hn).symm
    have haa := tendsto_nhds_unique hlim2 hlim
    rcases mul_eq_zero.1 (show P.real (procPath X ⁻¹' A) * (P.real (procPath X ⁻¹' A) - 1) = 0
      by linarith) with h0 | h1
    · left
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
    · right
      have : P.real (procPath X ⁻¹' A) = 1 := by linarith
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at this

end Econometrics.ErgodicStationary
