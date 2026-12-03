/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.DickeyFuller
import HANNonStationaryTimeSeries.FunctionalCLT
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.MDS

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
