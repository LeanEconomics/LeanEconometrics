/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMEstimators.Normality

/-!
# Covariance matrix estimation for m-estimators (Hansen §22.8)

Hansen, *Econometrics* (2022), §22.8, p. 768.

* (22.5): the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`, `Ω̂ = (1/n) Σ ψ̂ᵢψ̂ᵢ'`,
  `Q̂ = (1/n) Σ ∂²ρᵢ(θ̂)/∂θ∂θ'`, is consistent for `V = Q⁻¹ΩQ⁻¹` (`eq_22_5`, F6; Hansen states no
  conditions, F6 corrections 28).
* "For maximum likelihood estimators the standard covariance matrix estimator is `V̂ = Q̂⁻¹`.
  This choice is not robust to misspecification": the limit `Q⁻¹` equals `V = Q⁻¹ΩQ⁻¹` iff
  `Ω = Q` (`eq_22_5_ml_iff`), i.e. iff the information matrix equality holds.
* In data form for a sample of `n` scores `ψ̂ᵢ`: `omegaHat` is positive semidefinite
  (`omegaHat_posSemidef`); the cluster-robust `omegaCluster` (clusters `c : Fin n → Fin G`) is
  positive semidefinite (`omegaCluster_posSemidef`) and with one observation per cluster equals
  `Ω̂` (`omegaCluster_id`); the Newey–West `omegaNW` with `M = 0` lags equals `Ω̂`
  (`omegaNW_zero`).
* Standard errors `√(V̂ⱼⱼ/n)` (`stdErr`): `stdErr² = V̂ⱼⱼ/n` for positive semidefinite `V̂`
  (`stdErr_sq`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric Matrix
open Econometrics.ExtremumEstimators (mObjective UnifTendstoInProb)
open Econometrics.Asymptotics (PlimMat)
open Miao.StructuralEstimation (gm_sampleJac)

/-- Hansen, (22.5), p. 768: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` with
`Q̂ = (1/n) Σ ∂²ρᵢ(θ̂)/∂θ∂θ'` and `Ω̂ = (1/n) Σ ψᵢ(θ̂)ψᵢ(θ̂)'` is consistent for `V = Q⁻¹ΩQ⁻¹`
when `θ̂ →p θ₀` and both sample averages converge uniformly in probability on a ball around `θ₀`
to limits continuous at `θ₀`
(F6 `eq_22_5`). -/
theorem eq_22_5 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ}
    {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Qf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hQu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2ρ n ω θ i j)
      (fun θ => Qf θ i j) (ball θ₀ r))
    (hQc : ∀ i j, ContinuousAt (fun θ => Qf θ i j) θ₀) (hQ : (Qf θ₀).det ≠ 0)
    {ψ : E → (Fin p → ℝ) → Fin p → ℝ} {Of : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hOu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => ψ x θ i * ψ x θ j) X)
      (fun θ => Of θ i j) (ball θ₀ r))
    (hOc : ∀ i j, ContinuousAt (fun θ => Of θ i j) θ₀) :
    PlimMat P (fun n ω => (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹ *
      (Matrix.of fun i j => mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω (θh n ω)) *
      (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹) ((Qf θ₀)⁻¹ * Of θ₀ * (Qf θ₀)⁻¹) :=
  Econometrics.ExtremumEstimators.eq_22_5 hcons hr hQu hQc hQ hOu hOc

/-- Hansen, §22.8, p. 768: the ML estimator `V̂ = Q̂⁻¹` "is not robust to misspecification": its
limit `Q⁻¹` is the asymptotic variance `V = Q⁻¹ΩQ⁻¹` iff `Ω = Q` (the information matrix
equality of correctly specified ML). -/
theorem eq_22_5_ml_iff {p : ℕ} {Q Om : Matrix (Fin p) (Fin p) ℝ} (hQ : IsUnit Q.det) :
    Q⁻¹ * Om * Q⁻¹ = Q⁻¹ ↔ Om = Q := by
  constructor
  · intro h
    have h1 := congrArg (fun M => Q * M * Q) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ, Matrix.mul_one] at h1
    rwa [Matrix.one_mul] at h1
  · rintro rfl
    rw [Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]

/-- Hansen, §22.8, p. 768: `Ω̂ = (1/n) Σᵢ ψ̂ᵢψ̂ᵢ'` for scores `ψ̂ᵢ`, `i < n`. -/
noncomputable def omegaHat {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (ψh i) (ψh i)

/-- Hansen, §22.8: `Ω̂` is positive semidefinite. -/
theorem omegaHat_posSemidef {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : (omegaHat ψh).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun i _ => ?_) (inv_nonneg.2 n.cast_nonneg)
  simpa using posSemidef_vecMulVec_self_star (ψh i)

/-- Hansen, §22.8, p. 768: the cluster-robust estimator
`Ω̂ = (1/n) Σ_g (Σ_{ℓ∈g} ψ̂_{ℓg})(Σ_{ℓ∈g} ψ̂_{ℓg})'`, observation `i` in cluster `c i`. -/
noncomputable def omegaCluster {n p G : ℕ} (c : Fin n → Fin G) (ψh : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ g, vecMulVec (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)
    (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)

/-- Hansen, §22.8: the cluster-robust `Ω̂` is positive semidefinite. -/
theorem omegaCluster_posSemidef {n p G : ℕ} (c : Fin n → Fin G) (ψh : Fin n → Fin p → ℝ) :
    (omegaCluster c ψh).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun g _ => ?_) (inv_nonneg.2 n.cast_nonneg)
  simpa using posSemidef_vecMulVec_self_star
    (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)

/-- Hansen, §22.8: with every observation its own cluster the cluster-robust `Ω̂` is the
i.i.d. `Ω̂`. -/
theorem omegaCluster_id {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : omegaCluster id ψh = omegaHat ψh := by
  unfold omegaCluster omegaHat
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : Finset.univ.filter (fun i : Fin n => id i = g) = {g} := by
    ext i
    simp
  rw [h, Finset.sum_singleton]

/-- Hansen, §22.8, p. 768: the Newey–West estimator
`Ω̂ = Σ_{ℓ=−M}^{M} (1 − |ℓ|/(M + 1)) (1/n) Σ_{1≤t−ℓ≤n} ψ̂_{t−ℓ}ψ̂_t'` (`t ≤ n` implicitly), with
the pairs `(s, t) = (t − ℓ, t)` of observations. -/
noncomputable def omegaNW {n p : ℕ} (M : ℕ) (ψh : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) M, (1 - (|ℓ| : ℝ) / ((M : ℝ) + 1)) •
    ((n : ℝ)⁻¹ • ∑ t : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => (s : ℤ) = t - ℓ),
      vecMulVec (ψh s) (ψh t))

/-- Hansen, §22.8: with no lags (`M = 0`) the Newey–West estimator is the i.i.d. `Ω̂` ("for
time-series data the estimator `Ω̂` is unaltered if the scores are serially uncorrelated"). -/
theorem omegaNW_zero {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : omegaNW 0 ψh = omegaHat ψh := by
  unfold omegaNW omegaHat
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, abs_zero,
    Int.cast_zero, zero_div, sub_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : Finset.univ.filter (fun s : Fin n => (s : ℤ) = t) = {t} := by
    ext s
    simp [Fin.ext_iff]
  rw [h, Finset.sum_singleton]

/-- Hansen, §22.8, p. 768: the standard error of the `j`-th estimate, `√(V̂ⱼⱼ/n)`. -/
noncomputable def stdErr {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (j : Fin p) : ℝ :=
  Real.sqrt (V j j / n)

/-- Hansen, §22.8: for positive semidefinite `V̂` (e.g. the sandwich with symmetric `Q̂`), the
squared standard error is `V̂ⱼⱼ/n`. -/
theorem stdErr_sq {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) (n : ℕ)
    (j : Fin p) : stdErr V n j ^ 2 = V j j / n :=
  Real.sq_sqrt (div_nonneg (hV.diag_nonneg) n.cast_nonneg)

end Hansen.MEstimators
