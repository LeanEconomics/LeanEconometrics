/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonlinearLeastSquares.Normality
import HANMEstimators.Covariance

/-!
# Covariance matrix estimation for NLLS (Hansen §23.5)

Hansen, *Econometrics* (2022), §23.5, pp. 778–779.

* The Box–Cox regression `m(x, β₀, β₁, λ) = β₀ + β₁x^(λ)` (`boxCoxReg`) and its linearised
  regressor `m_θ = (1, x^(λ), β₁(x^λ log x − x^(λ))/λ)` for `λ ≠ 0`, with third entry
  `β₁ log²(x)/2` at `λ = 0` (`boxCox_mtheta_b0`, `boxCox_mtheta_b1`, `boxCox_mtheta_lam`,
  `boxCox_mtheta_lam_zero`). **Printed error** (p. 778): the third entry is printed without the
  factor `β₁` (both for `λ ≠ 0` and, as `log²(x)/2`, for `λ = 0`, and in the estimate
  `(1 − x^λ̂ + λ̂x^λ̂ log x)/λ̂²`); the printed entries are not the derivatives
  (`boxCox_mtheta_printed_false`, at `β₁ = 2`, `x = e`).
* (23.6): `Q̂ = (1/n) Σ m̂_θi m̂_θi'` (`nllsQhat`), `Ω̂ = (1/n) Σ m̂_θi m̂_θi' êᵢ²` (`nllsOmegaHat`,
  `nllsOmegaHat_eq`), `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` (`nllsVhat`), all positive semidefinite
  (`nllsQhat_posSemidef`, `nllsOmegaHat_posSemidef`, `nllsVhat_posSemidef`), built on
  Chapter 22's `omegaHat`; the homoskedastic estimator `V̂⁰ = Q̂⁻¹σ̂²`, `σ̂² = (1/n) Σ êᵢ²`
  (`nllsVhat0`, `nllsVhat0_posSemidef`). Standard errors are Chapter 22's `stdErr`
  (`Hansen.MEstimators.stdErr_sq`), cluster-robust `Ω̂` is `Hansen.MEstimators.omegaCluster` with
  `m̂_θi êᵢ` as scores.
-/

namespace Hansen.NonlinearLeastSquares

open Matrix

/-! ### The Box–Cox linearised regressor -/

/-- Hansen, §23.5, p. 778: the Box–Cox regression function `m(x, β₀, β₁, λ) = β₀ + β₁ x^(λ)`. -/
noncomputable def boxCoxReg (β₀ β₁ lam x : ℝ) : ℝ := β₀ + β₁ * boxCox lam x

/-- Hansen, p. 778: the first entry of `m_θ`, `∂m/∂β₀ = 1`. -/
theorem boxCox_mtheta_b0 (β₀ β₁ lam x : ℝ) :
    HasDerivAt (fun b => boxCoxReg b β₁ lam x) 1 β₀ := by
  simpa [boxCoxReg] using (hasDerivAt_id β₀).add_const (β₁ * boxCox lam x)

/-- Hansen, p. 778: the second entry of `m_θ`, `∂m/∂β₁ = x^(λ)`. -/
theorem boxCox_mtheta_b1 (β₀ β₁ lam x : ℝ) :
    HasDerivAt (fun b => boxCoxReg β₀ b lam x) (boxCox lam x) β₁ := by
  simpa [boxCoxReg] using ((hasDerivAt_id β₁).mul_const (boxCox lam x)).const_add β₀

/-- Hansen, p. 778, **corrected**: the third entry of `m_θ` for `λ ≠ 0` is
`∂m/∂λ = β₁(x^λ log x − x^(λ))/λ` (printed without `β₁`). -/
theorem boxCox_mtheta_lam {β₀ β₁ lam x : ℝ} (hx : 0 < x) (hl : lam ≠ 0) :
    HasDerivAt (fun l => boxCoxReg β₀ β₁ l x)
      (β₁ * ((x ^ lam * Real.log x - boxCox lam x) / lam)) lam := by
  simpa [boxCoxReg] using ((boxCox_hasDerivAt hx hl).const_mul β₁).const_add β₀

/-- Hansen, p. 778, **corrected**: for `λ = 0` the third entry is `β₁ log²(x)/2` (printed
`log²(x)/2`). -/
theorem boxCox_mtheta_lam_zero {β₀ β₁ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun l => boxCoxReg β₀ β₁ l x) (β₁ * (Real.log x ^ 2 / 2)) 0 := by
  simpa [boxCoxReg] using ((boxCox_hasDerivAt_zero hx).const_mul β₁).const_add β₀

/-- Hansen, p. 778, **printed error**: the printed third entries of `m_θ`,
`(x^λ log x − x^(λ))/λ` and (at `λ = 0`) `log²(x)/2`, are not `∂m/∂λ`. At `β₁ = 2`, `x = e`:
`∂m/∂λ = 2` at `λ = 1` (printed `1`) and `∂m/∂λ = 1` at `λ = 0` (printed `1/2`). -/
theorem boxCox_mtheta_printed_false :
    ¬ HasDerivAt (fun l => boxCoxReg 0 2 l (Real.exp 1))
        ((Real.exp 1 ^ (1 : ℝ) * Real.log (Real.exp 1) - boxCox 1 (Real.exp 1)) / 1) 1 ∧
      ¬ HasDerivAt (fun l => boxCoxReg 0 2 l (Real.exp 1)) (Real.log (Real.exp 1) ^ 2 / 2) 0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := boxCox_mtheta_lam (β₀ := 0) (β₁ := 2) he one_ne_zero
    have := h.unique h2
    rw [boxCox_one, Real.rpow_one, Real.log_exp] at this
    norm_num at this
  · have h2 := boxCox_mtheta_lam_zero (β₀ := 0) (β₁ := 2) he
    have := h.unique h2
    rw [Real.log_exp] at this
    norm_num at this

/-! ### The covariance matrix estimators (23.6) -/

/-- Hansen, (23.6), p. 778: `Q̂ = (1/n) Σ m̂_θi m̂_θi'` (Chapter 22's `omegaHat` of `m̂_θi`). -/
noncomputable def nllsQhat {n p : ℕ} (mh : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Hansen.MEstimators.omegaHat mh

/-- Hansen, (23.6), p. 778: `Ω̂ = (1/n) Σ m̂_θi m̂_θi' êᵢ²`, the `omegaHat` of the scores
`m̂_θi êᵢ`. -/
noncomputable def nllsOmegaHat {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Hansen.MEstimators.omegaHat fun i => eh i • mh i

/-- Hansen, (23.6): `Ω̂ = (1/n) Σ êᵢ² m̂_θi m̂_θi'`. -/
theorem nllsOmegaHat_eq {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    nllsOmegaHat mh eh = (n : ℝ)⁻¹ • ∑ i, eh i ^ 2 • vecMulVec (mh i) (mh i) := by
  simp only [nllsOmegaHat, Hansen.MEstimators.omegaHat]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j k
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- Hansen, (23.6): `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`. -/
noncomputable def nllsVhat {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (nllsQhat mh)⁻¹ * nllsOmegaHat mh eh * (nllsQhat mh)⁻¹

/-- Hansen, p. 779: the homoskedastic estimator `V̂⁰ = Q̂⁻¹σ̂²`, `σ̂² = (1/n) Σ êᵢ²`. -/
noncomputable def nllsVhat0 {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹ * ∑ i, eh i ^ 2) • (nllsQhat mh)⁻¹

/-- `Q̂` is positive semidefinite. -/
theorem nllsQhat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) : (nllsQhat mh).PosSemidef :=
  Hansen.MEstimators.omegaHat_posSemidef mh

/-- `Ω̂` is positive semidefinite. -/
theorem nllsOmegaHat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsOmegaHat mh eh).PosSemidef :=
  Hansen.MEstimators.omegaHat_posSemidef _

/-- `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` is positive semidefinite (so the standard errors `√(V̂ⱼⱼ/n)` of
`Hansen.MEstimators.stdErr` are well defined). -/
theorem nllsVhat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsVhat mh eh).PosSemidef := by
  have hH := (nllsQhat_posSemidef mh).1
  have h := (nllsOmegaHat_posSemidef mh eh).mul_mul_conjTranspose_same (nllsQhat mh)⁻¹
  rwa [conjTranspose_nonsing_inv, hH.eq] at h

/-- `V̂⁰ = Q̂⁻¹σ̂²` is positive semidefinite. -/
theorem nllsVhat0_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsVhat0 mh eh).PosSemidef := by
  refine (nllsQhat_posSemidef mh).inv.smul ?_
  positivity

end Hansen.NonlinearLeastSquares
