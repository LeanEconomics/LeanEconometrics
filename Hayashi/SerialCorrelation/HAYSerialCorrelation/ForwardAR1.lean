/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.Exercises
import EMFErgodicStationary.ARMA

/-!
# AR(1) with `|φ| > 1`: the forward solution

Hayashi, *Econometrics* (2000), §6.2, p. 377 (Case 2), (6.2.3)–(6.2.4), and the second half of
Review Question 6.2.1 (p. 385). Reversing time turns `y_t = c + φy_{t−1} + ε_t` into
(6.2.3), `y_{−s} = −c/φ + φ⁻¹y_{−(s−1)} + η_s` with `η_s = −φ⁻¹ε_{1−s}`: an AR(1) in reversed time
with coefficient `φ⁻¹`, `|φ⁻¹| < 1`, driven by the white noise `η` (`fwd_eta_whiteNoise`).
F5's Proposition 6.4 for that equation then gives:

* the unique covariance-stationary solution (`eq_6_2_4`): `y_t = μ + Σ_k φ^{−k}η_{−t−k}
  = μ − Σ_{j≥1}φ^{−j}ε_{t+j}` with `μ = c/(1 − φ)`, which solves the AR(1) equation, and every
  covariance-stationary solution equals it almost surely;
* Review Question 6.2.1: `E(y_{t−1}ε_t) = −σ²/φ ≠ 0` (`review_6_2_1_explosive`), so
  `c + φy_{t−1}` is not the least-squares projection `E*(y_t | 1, y_{t−1})`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The reversed process `X_{−s}` of a covariance-stationary `X` is covariance stationary with
the same autocovariances. -/
theorem fwd_rev_covstat {X : ℤ → Ω → ℝ} (h : IsCovStationary P X) :
    IsCovStationary P (fun s => X (-s)) ∧ ∀ j, autocov P (fun s => X (-s)) j = autocov P X j := by
  have hc : ∀ s r, cov[X s, X r; P] = autocov P X (s - r) := linproc_cov_eq_autocov h
  have hrev : ∀ j, autocov P (fun s => X (-s)) j = autocov P X j := fun j => by
    simp only [autocov, neg_zero]
    rw [hc, sub_zero, eq_2_2_2 h]
    rfl
  refine ⟨⟨fun t => h.1 _, fun t => by simp only [neg_zero]; exact h.2.1 _, fun t j => ?_⟩, hrev⟩
  simp only [neg_zero]
  rw [hc, hc]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- The reversed, scaled noise `η_s = a·ε_{1−s}` of white noise is white noise with variance
`a²σ²`. -/
theorem fwd_eta_whiteNoise {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (a : ℝ) :
    IsWhiteNoise P (fun s ω => a * ε (1 - s) ω) ∧
      autocov P (fun s ω => a * ε (1 - s) ω) 0 = a ^ 2 * autocov P ε 0 := by
  have hc : ∀ s r, cov[ε s, ε r; P] = autocov P ε (s - r) := linproc_cov_eq_autocov hwn.1
  have hcov : ∀ s r, cov[fun ω => a * ε (1 - s) ω, fun ω => a * ε (1 - r) ω; P] =
      a ^ 2 * autocov P ε (r - s) := fun s r => by
    rw [covariance_const_mul_left, covariance_const_mul_right, hc,
      show (1 - s) - (1 - r) = r - s by ring]
    ring
  refine ⟨⟨⟨fun t => (hwn.1.1 _).const_mul a, fun t => by
    simp only [integral_const_mul, hwn.2.1], fun t j => by
      rw [hcov, hcov, show t - (t + j) = 0 - j by ring]⟩,
    fun t => by simp only [integral_const_mul, hwn.2.1, mul_zero], fun j hj => ?_⟩, ?_⟩
  · rw [autocov, hcov, hwn.2.2 _ (by omega), mul_zero]
  · rw [autocov, hcov, sub_self]

omit [IsProbabilityMeasure P] in
/-- The reversed noise is square integrable. -/
theorem fwd_eta_memLp {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (φ : ℝ) (s : ℤ) :
    MemLp (fun ω => -φ⁻¹ * ε (1 - s) ω) 2 P :=
  (hwn.1.1 _).const_mul _

omit [IsProbabilityMeasure P] in
/-- The AR(1) equation in the a.e. form used here, as F5's `IsARMASolution`. -/
theorem fwd_arma_iff {ε y : ℤ → Ω → ℝ} {c φ : ℝ} :
    IsARMASolution P 1 0 (fun _ => φ) 0 c ε y ↔
      ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω := by
  simp [IsARMASolution, maLag, EventuallyEq]

omit [IsProbabilityMeasure P] in
/-- Time reversal of the AR(1) equation, (6.2.3): `y` solves `y_t = c + φy_{t−1} + ε_t` iff
`z_s = y_{−s}` solves `z_s = −c/φ + φ⁻¹z_{s−1} + η_s` with `η_s = −φ⁻¹ε_{1−s}`. -/
theorem eq_6_2_3 {ε y : ℤ → Ω → ℝ} {c φ : ℝ} (hφ : φ ≠ 0) :
    (∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) ↔
      ∀ s, (fun ω => y (-s) ω) =ᵐ[P] fun ω => -c / φ + φ⁻¹ * y (-(s - 1)) ω +
        -φ⁻¹ * ε (1 - s) ω := by
  constructor
  · intro h s
    filter_upwards [h (1 - s)] with ω hω
    rw [show (1 - s - 1 : ℤ) = -s by ring] at hω
    rw [show -(s - 1) = 1 - s by ring, hω]
    field_simp
    ring
  · intro h t
    filter_upwards [h (1 - t)] with ω hω
    rw [show -(1 - t) = t - 1 by ring, show -(1 - t - 1) = t by ring,
      show (1 - (1 - t) : ℤ) = t by ring] at hω
    rw [hω]
    field_simp
    ring

/-- Hayashi, **(6.2.4)**, p. 377: for `|φ| > 1`, the AR(1) equation `y_t = c + φy_{t−1} + ε_t`
has the covariance-stationary solution
`y_t = μ + Σ_k φ^{−k}η_{−t−k} = μ − Σ_{j≥1}φ^{−j}ε_{t+j}` (`η_s = −φ⁻¹ε_{1−s}`,
`μ = c/(1 − φ)`, mean-square sum), and every covariance-stationary solution equals it almost
surely at each date. -/
theorem eq_6_2_4 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : 1 < |φ|) (c : ℝ) :
    let η : ℤ → Ω → ℝ := fun s ω => -φ⁻¹ * ε (1 - s) ω
    let Y : ℤ → Ω → ℝ := fun t => maInf P (c / (1 - φ)) (fun k => φ⁻¹ ^ k) η
      (fwd_eta_memLp hwn φ) (-t)
    IsCovStationary P Y ∧ (∀ t, Y t =ᵐ[P] fun ω => c + φ * Y (t - 1) ω + ε t ω) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y →
        (∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) → ∀ t, y t =ᵐ[P] Y t := by
  intro η Y
  have hφ0 : φ ≠ 0 := fun h => by rw [h, abs_zero] at hφ; linarith
  have hinv : |φ⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hφ
  have hηw := (fwd_eta_whiteNoise hwn (-φ⁻¹)).1
  have hμ : -c / φ / (1 - ∑ i ∈ Finset.range 1, (fun _ => φ⁻¹) (i + 1)) = c / (1 - φ) := by
    have h1 : 1 - φ ≠ 0 := fun h => by
      have : φ = 1 := by linarith
      rw [this, abs_one] at hφ
      exact lt_irrefl _ hφ
    have h2 : φ - 1 ≠ 0 := fun h => h1 (by linarith)
    simp only [Finset.range_one, Finset.sum_singleton]
    field_simp
    ring
  obtain ⟨-, hcs, hsol, huniq⟩ := prop_6_4_a hηw (arma_stable_ar1 hinv) (-c / φ)
  rw [eq_6_1_20, hμ] at hcs hsol huniq
  rw [fwd_arma_iff] at hsol
  set z := maInf P (c / (1 - φ)) (fun k => φ⁻¹ ^ k) η hηw.1.1 with hz
  have hY : ∀ t, Y t = z (-t) := fun t => rfl
  refine ⟨(fwd_rev_covstat hcs).1, fun t => ?_, fun y hy hysol t => ?_⟩
  · filter_upwards [hsol (1 - t)] with ω hω
    rw [hY, hY, show -(t - 1) = 1 - t by ring]
    rw [show (1 - t - 1 : ℤ) = -t by ring] at hω
    simp only [show (1 - (1 - t) : ℤ) = t by ring] at hω
    rw [hω]
    field_simp
    ring
  · have hzy := (fwd_rev_covstat hy).1
    have hzsol : ∀ s, (fun s ω => y (-s) ω) s =ᵐ[P]
        fun ω => -c / φ + φ⁻¹ * (fun s ω => y (-s) ω) (s - 1) ω + η s ω := fun s => by
      filter_upwards [(eq_6_2_3 hφ0).1 hysol s] with ω hω
      exact hω
    have := huniq (fun s ω => y (-s) ω) hzy ((fwd_arma_iff).2 hzsol) (-t)
    simp only [neg_neg] at this
    rw [hY]
    exact this

/-- Hayashi, **Review Question 6.2.1** (p. 385), the case `|φ| > 1`: for a covariance-stationary
solution of the AR(1) equation, `E[ε_t(y_{t−1} − μ)] = −σ²/φ ≠ 0` (`σ² > 0`), so `ε_t` is not
orthogonal to `y_{t−1}` and `c + φy_{t−1}` is not `E*(y_t | 1, y_{t−1})`. -/
theorem review_6_2_1_explosive {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (hφ : 1 < |φ|) {c : ℝ} (hy : IsCovStationary P y)
    (hysol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) :
    ∫ ω, ε t ω * (y (t - 1) ω - ∫ ω, y 0 ω ∂P) ∂P = -autocov P ε 0 / φ := by
  have hφ0 : φ ≠ 0 := fun h => by rw [h, abs_zero] at hφ; linarith
  have hinv : |φ⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hφ
  obtain ⟨hηw, hη0⟩ := fwd_eta_whiteNoise hwn (-φ⁻¹)
  have hzy := (fwd_rev_covstat hy).1
  have hzsol : ∀ s, (fun s ω => y (-s) ω) s =ᵐ[P] fun ω => -c / φ +
      φ⁻¹ * (fun s ω => y (-s) ω) (s - 1) ω + (fun s ω => -φ⁻¹ * ε (1 - s) ω) s ω :=
    fun s => by
      filter_upwards [(eq_6_2_3 hφ0).1 hysol s] with ω hω
      exact hω
  have hb := exercise_6_5_b hηw hzy hinv hzsol (1 - t) 0
  set L := hηw.1.1
  set M := hzy.1
  simp only [↓reduceIte] at hb
  rw [hη0, linproc_inner_eq_integral] at hb
  have hb' : ∫ ω, (-φ⁻¹) * (ε t ω * (y (t - 1) ω - ∫ ω, y 0 ω ∂P)) ∂P =
      (-φ⁻¹) ^ 2 * autocov P ε 0 := by
    rw [← hb]
    refine integral_congr_ae ?_
    filter_upwards [linproc_centLift_ae L (1 - t), linproc_centLift_ae M (1 - t - (0 : ℕ))]
      with ω h1 h2
    rw [h1, h2]
    have e1 : (1 - (1 - t) : ℤ) = t := by ring
    have e2 : (-(1 - t - ((0 : ℕ) : ℤ)) : ℤ) = t - 1 := by push_cast; ring
    have e3 : ∫ ω, -φ⁻¹ * ε (1 - 0) ω ∂P = 0 := by rw [integral_const_mul, hwn.2.1, mul_zero]
    rw [e1, e2, e3, neg_zero, sub_zero]
    ring
  rw [integral_const_mul] at hb'
  field_simp at hb' ⊢
  linear_combination -hb'

end Hayashi.SerialCorrelation
