/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonlinearLeastSquares.Consistency
import HANMEstimators.Normality
import HANMEstimators.Examples
import HAYExtremumEstimators.NLSGMM

/-!
# Asymptotic normality of NLLS (Hansen §§23.4, 23.10)

Hansen, *Econometrics* (2022), §23.4, pp. 777–778, and the proof of Theorem 23.2 in §23.10,
p. 787. The derivatives of the regression function are `m_θ(x, θ)` (`Dm x θ`, a linear
functional on `ℝᵖ`) and the rows of `m_θθ(x, θ)` (`D2m x θ i`, the derivative of the `i`-th
partial derivative).

* `nllsQ`, `nllsOmega`: `Q = E[m_θi m_θi']`, `Ω = E[m_θi m_θi' eᵢ²]`.
* `nllsDrho`, `nllsD2rho`: the score `−2(Y − m)m_θ` and the Hessian rows
  `2 m_θ,i m_θ − 2(Y − m) m_θθ,i` of `ρ = (Y − m(X, θ))²` (`nlls_hasFDerivAt_rho`,
  `nlls_hasFDerivAt_score`, `nlls_jac`).
* **Theorem 23.2** (`theorem_23_2`): `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹)`, a corollary of Theorem 22.4
  (`Hansen.MEstimators.theorem_22_4`). The population Hessian of `ρ` is `2Q` because
  `E[e m_θθ(X, θ₀)] = 0` under `E[e | X] = 0` (Hayashi `ngmm_orth_of_condMean`), the score
  variance is `4Ω`, and `(2Q)⁻¹(4Ω)(2Q)⁻¹ = Q⁻¹ΩQ⁻¹` (`Hansen.MEstimators.example_ols_V`).
  **Departure** (as in Chapter 22, F6 corrections 27): Hansen's pointwise moment bounds
  (Assumption 23.2.4) are taken as envelopes on the neighbourhood `N = B(θ₀, r)`:
  `|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `|m_θθ,ij| ≤ M₂` with `E m̄⁴, E M₁⁴, E M₂⁴ < ∞`, and `m_θθ` continuous
  on `N` (Hansen's "this exists and is continuous", p. 787). Non-vacuity: `theorem_23_2_instance`.
* p. 778, the homoskedastic case: `E[e² | X] = σ²` gives `Ω = σ²Q` (`theorem_23_2_omega_homo`)
  and `V = σ²Q⁻¹` (`theorem_23_2_homoskedastic`).
-/

namespace Hansen.NonlinearLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin)
open Hansen.MEstimators (IsIdentifiedBy)
open Miao.StructuralEstimation (gm_popJac gm_covMat gm_jacobian)
open scoped ENNReal

/-! ### Population matrices, score and Hessian -/

/-- Hansen, p. 777: `Q = E[m_θi m_θi']`, `m_θi = m_θ(Xᵢ, θ₀)`. -/
noncomputable def nllsQ {Ω E Xs : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → E) (xF : E → Xs) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (θ₀ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
    Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) ∂P

/-- Hansen, p. 777: `Ω = E[m_θi m_θi' eᵢ²]`, `eᵢ = Yᵢ − m(Xᵢ, θ₀)`. -/
noncomputable def nllsOmega {Ω E Xs : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → E) (yF : E → ℝ) (xF : E → Xs) (m : Xs → (Fin p → ℝ) → ℝ)
    (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (θ₀ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
    Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 ∂P

/-- The score of the NLLS loss: `∂ρ/∂θ = −2(Y − m(X, θ)) m_θ(X, θ)`. -/
noncomputable def nllsDrho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (w : E)
    (θ : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (-(2 * (yF w - m (xF w) θ))) • Dm (xF w) θ

/-- The Hessian rows of the NLLS loss:
`∂²ρ/∂θᵢ∂θ' = 2 m_θ,i m_θ' − 2(Y − m(X, θ)) m_θθ,i`. -/
noncomputable def nllsD2rho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ) (w : E) (θ : Fin p → ℝ)
    (i : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (2 * Dm (xF w) θ (Pi.single i 1)) • Dm (xF w) θ +
    (-(2 * (yF w - m (xF w) θ))) • D2m (xF w) θ i

/-- The score of the NLLS loss in coordinates: `−2(Y − m) m_θ,i`. -/
theorem nlls_score_apply {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (w : E)
    (θ : Fin p → ℝ) (i : Fin p) :
    nllsDrho yF xF m Dm w θ (Pi.single i 1) =
      -2 * (yF w - m (xF w) θ) * Dm (xF w) θ (Pi.single i 1) := by
  simp only [nllsDrho, smul_apply, smul_eq_mul]
  ring

/-- The Hessian of the NLLS loss in coordinates: `2 m_θ,i m_θ,j − 2(Y − m) m_θθ,ij`. -/
theorem nlls_jac {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ) (w : E) (θ : Fin p → ℝ)
    (i j : Fin p) :
    gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j =
      2 * Dm (xF w) θ (Pi.single i 1) * Dm (xF w) θ (Pi.single j 1) -
        2 * (yF w - m (xF w) θ) * D2m (xF w) θ i (Pi.single j 1) := by
  simp only [gm_jacobian, nllsD2rho, Matrix.of_apply, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Hansen, §22.2 example 2 for the NLLS loss: `ρ = (Y − m(X, θ))²` has derivative
`nllsDrho` (`Hansen.MEstimators.example_nlls`). -/
theorem nlls_hasFDerivAt_rho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} (w : E)
    {θ : Fin p → ℝ} (hm : HasFDerivAt (m (xF w)) (Dm (xF w) θ) θ) :
    HasFDerivAt (nllsRho yF xF m w) (nllsDrho yF xF m Dm w θ) θ :=
  Hansen.MEstimators.example_nlls (yF w) (xF w) θ hm

/-- The derivative of the NLLS score `θ ↦ −2(Y − m(X, θ)) m_θ,i(X, θ)` is the Hessian row
`nllsD2rho`. -/
theorem nlls_hasFDerivAt_score {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} (w : E) {θ : Fin p → ℝ}
    (i : Fin p) (hm : HasFDerivAt (m (xF w)) (Dm (xF w) θ) θ)
    (hD : HasFDerivAt (fun θ' => Dm (xF w) θ' (Pi.single i 1)) (D2m (xF w) θ i) θ) :
    HasFDerivAt (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1))
      (nllsD2rho yF xF m Dm D2m w θ i) θ := by
  have hc : HasFDerivAt (fun θ' => -(2 * (yF w - m (xF w) θ'))) ((2 : ℝ) • Dm (xF w) θ) θ := by
    have := (((hasFDerivAt_const (yF w) θ).sub hm).const_mul 2).neg
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have h := hc.mul hD
  have e : (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1)) =
      fun θ' => -(2 * (yF w - m (xF w) θ')) * Dm (xF w) θ' (Pi.single i 1) := by
    funext θ'
    simp only [nllsDrho, smul_apply, smul_eq_mul]
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [nllsD2rho, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- `1/4 + 1/4 = 1/2`: Hölder's inequality with exponents `(4, 4, 2)`, used for
`E[(m_θ e)²] < ∞` from `E‖m_θ‖⁴ < ∞` and `E e⁴ < ∞`. -/
theorem nlls_holder : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A random linear functional on `ℝᵖ` is a.e.-strongly measurable when its coordinates are. -/
theorem nlls_clm_aesm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {L : Ω → (Fin p → ℝ) →L[ℝ] ℝ}
    (hL : ∀ j, AEStronglyMeasurable (fun ω => L ω (Pi.single j 1)) P) :
    AEStronglyMeasurable L P := by
  have e : L = fun ω => ∑ j, L ω (Pi.single j 1) •
      (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ) := by
    funext ω
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Miao.StructuralEstimation.gm_clm_apply_eq_sum (L ω) v, sum_apply]
    rfl
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hL j).smul_const _

/-- A coordinate of a linear functional on `ℝᵖ` is bounded by its norm:
`|L(eᵢ)| ≤ ‖L‖`. -/
theorem nlls_coord_le {p : ℕ} (L : (Fin p → ℝ) →L[ℝ] ℝ) (i : Fin p) :
    |L (Pi.single i 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single i 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-! ### Theorem 23.2 -/

/-- **Theorem 23.2** (Hansen, p. 778), asymptotic normality of NLLS. Under Assumption 23.1
(as in `theorem_23_1`, with `E Y² < ∞` and `E m̄(X)² < ∞` implied by the fourth moments below)
and Assumption 23.2 with `N = B(θ₀, r) ⊆ Θ`: (1) `E[e | X] = 0`, i.e. `E[Y | X] = m(X, θ₀)`;
(2) `E Y⁴ < ∞`; (3) `m` and `m_θ` differentiable on `N` (`Dm`, `D2m`), `m_θθ` continuous on `N`;
(4) envelopes `|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `|m_θθ,ij| ≤ M₂` on `N` with `E m̄⁴, E M₁⁴, E M₂⁴ < ∞`;
(5) `Q = E[m_θi m_θi'] > 0`; (6) `θ₀` interior: for every measurable NLLS estimator,
`√n(θ̂ − θ₀) →d N(0, V)`, `V = Q⁻¹ΩQ⁻¹`. Proof: Theorem 22.4 with `ρ = (Y − m)²`, whose Hessian
has mean `2Q` and score variance `4Ω`. -/
theorem theorem_23_2 {Ω E Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [mX : MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {yF : E → ℝ} {xF : E → Xs} (hyF : Measurable yF)
    (hxF : Measurable xF) {p : ℕ} {Θ : Set (Fin p → ℝ)} {m : Xs → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (m (xF w)) Θ) {mb : Xs → ℝ}
    (hmb : ∀ x, ∀ θ ∈ Θ, |m x θ| ≤ mb x) (hΘ : IsCompact Θ)
    (hmθ : ∀ θ ∈ Θ, Measurable fun x => m x θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective (nllsRho yF xF m) W) Θ θh)
    (hθm : ∀ n, Measurable (θh n))
    (hcm : P[fun ω => yF (W 0 ω) | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P]
      fun ω => m (xF (W 0 ω)) θ₀)
    (hY4 : MemLp (fun ω => yF (W 0 ω)) 4 P) (hmb4 : MemLp (fun ω => mb (xF (W 0 ω))) 4 P)
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2m x θ i) θ)
    (hD2c : ∀ x i j, ContinuousOn (fun θ => D2m x θ i (Pi.single j 1)) (ball θ₀ r))
    (hDmm : ∀ θ ∈ ball θ₀ r, ∀ i, Measurable fun x => Dm x θ (Pi.single i 1))
    (hD2mm : ∀ θ ∈ ball θ₀ r, ∀ i j, Measurable fun x => D2m x θ i (Pi.single j 1))
    {M₁ M₂ : Xs → ℝ} (hM₁ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖Dm x θ‖ ≤ M₁ x)
    (hM₂ : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i j, |D2m x θ i (Pi.single j 1)| ≤ M₂ x)
    (hM₁4 : MemLp (fun ω => M₁ (xF (W 0 ω))) 4 P) (hM₂4 : MemLp (fun ω => M₂ (xF (W 0 ω))) 4 P)
    (hQ : (nllsQ P W xF Dm θ₀).PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 ((nllsQ P W xF Dm θ₀)⁻¹ *
        nllsOmega P W yF xF m Dm θ₀ * (nllsQ P W xF Dm θ₀)⁻¹)) := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => yF (W 0 ω) := hyF.comp hW0
  have hXm : Measurable fun ω => xF (W 0 ω) := hxF.comp hW0
  have hθ₀Θ : θ₀ ∈ Θ := hid.1
  have hθ₀b : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have h42 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  -- moments
  have hYL2 : MemLp (fun ω => yF (W 0 ω)) 2 P := hY4.mono_exponent h42
  have hmbL2 : MemLp (fun ω => mb (xF (W 0 ω))) 2 P := hmb4.mono_exponent h42
  have hM₁L2 : MemLp (fun ω => M₁ (xF (W 0 ω))) 2 P := hM₁4.mono_exponent h42
  have hM₂L2 : MemLp (fun ω => M₂ (xF (W 0 ω))) 2 P := hM₂4.mono_exponent h42
  have hmL4 : ∀ θ ∈ Θ, MemLp (fun ω => m (xF (W 0 ω)) θ) 4 P := fun θ hθ =>
    hmb4.of_le ((hmθ θ hθ).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hmb _ θ hθ).trans (le_abs_self _))
  have heL4 : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 4 P := hY4.sub (hmL4 θ₀ hθ₀Θ)
  have heL2 : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 2 P := heL4.mono_exponent h42
  have hDiL4 : ∀ i, MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1)) 4 P := fun i =>
    hM₁4.of_le ((hDmm θ₀ hθ₀b i).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (nlls_coord_le _ i).trans ((hM₁ _ θ₀ hθ₀b).trans (le_abs_self _)))
  have hD2L2 : ∀ i j, MemLp (fun ω => D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1)) 2 P := fun i j =>
    hM₂L2.of_le ((hD2mm θ₀ hθ₀b i j).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hM₂ _ θ₀ hθ₀b i j).trans (le_abs_self _))
  -- consistency (Theorem 23.1)
  have hcons := theorem_23_1 hW hyF hxF hc hYL2.integrable_sq hmb hmbL2.integrable_sq hΘ hmθ hid
    hθh
  -- the minimum
  have hmin : ∀ θ ∈ Θ, ∫ ω, nllsRho yF xF m (W 0 ω) θ₀ ∂P ≤ ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P := by
    intro θ hθ
    by_cases he : θ = θ₀
    · rw [he]
    · exact (hid.2 θ hθ he).le
  -- derivatives on the ball
  have hd1' : ∀ w, ∀ θ ∈ ball θ₀ r,
      HasFDerivAt (nllsRho yF xF m w) (nllsDrho yF xF m Dm w θ) θ := fun w θ hθ =>
    nlls_hasFDerivAt_rho yF xF w (hd1 (xF w) θ hθ)
  have hd2' : ∀ w, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt
      (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1)) (nllsD2rho yF xF m Dm D2m w θ i) θ :=
    fun w θ hθ i => nlls_hasFDerivAt_score yF xF w i (hd1 (xF w) θ hθ) (hd2 (xF w) θ hθ i)
  -- integrability of the criterion on the ball
  have hG : Integrable (fun ω => 2 * yF (W 0 ω) ^ 2 + 2 * mb (xF (W 0 ω)) ^ 2) P :=
    (hYL2.integrable_sq.const_mul 2).add (hmbL2.integrable_sq.const_mul 2)
  have hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => nllsRho yF xF m (W 0 ω) θ) P := by
    intro θ hθ
    refine hG.mono' ((hYm.sub ((hmθ θ (hball hθ)).comp hXm)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, nllsRho, abs_of_nonneg (sq_nonneg _)]
    exact theorem_23_1_cr (hmb _ θ (hball hθ))
  -- measurability of the score at `θ₀`
  have hscore : ∀ i, Measurable fun w => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1) := by
    intro i
    simp only [nlls_score_apply]
    exact (measurable_const.mul (hyF.sub ((hmθ θ₀ hθ₀Θ).comp hxF))).mul
      ((hDmm θ₀ hθ₀b i).comp hxF)
  have hDm' : AEStronglyMeasurable (fun ω => nllsDrho yF xF m Dm (W 0 ω) θ₀) P :=
    nlls_clm_aesm fun j => ((hscore j).comp hW0).aestronglyMeasurable
  have hsm : Measurable fun w => fun i => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1) :=
    Measurable.of_eval hscore
  -- the score bound
  have hbi : Integrable (fun ω => 2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₁ (xF (W 0 ω)))) P :=
    ((hYL2.abs.add hmbL2).integrable_mul hM₁L2).const_mul 2
  have hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖nllsDrho yF xF m Dm (W 0 ω) θ‖ ≤
      2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₁ (xF (W 0 ω))) := by
    intro ω θ hθ
    have h1 := hmb (xF (W 0 ω)) θ (hball hθ)
    have h2 := hM₁ (xF (W 0 ω)) θ hθ
    have h3 : |yF (W 0 ω) - m (xF (W 0 ω)) θ| ≤ |yF (W 0 ω)| + mb (xF (W 0 ω)) :=
      (abs_sub _ _).trans (add_le_add le_rfl h1)
    rw [nllsDrho, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (norm_nonneg _) ?_) zero_le_two
    exact (abs_nonneg _).trans h3
  -- the Hessian bound on the closed ball of radius `r/2`
  have hr2 : 0 < r / 2 := half_pos hr
  have hrr : r / 2 < r := half_lt_self hr
  have hcb : closedBall θ₀ (r / 2) ⊆ ball θ₀ r := closedBall_subset_ball hrr
  have hdi : Integrable (fun ω => 2 * M₁ (xF (W 0 ω)) ^ 2 +
      2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₂ (xF (W 0 ω)))) P :=
    (hM₁L2.integrable_sq.const_mul 2).add
      (((hYL2.abs.add hmbL2).integrable_mul hM₂L2).const_mul 2)
  have hdom : ∀ w, ∀ θ ∈ closedBall θ₀ (r / 2), ∀ i j,
      |gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j| ≤
        2 * M₁ (xF w) ^ 2 + 2 * ((|yF w| + mb (xF w)) * M₂ (xF w)) := by
    intro w θ hθ i j
    have hθ' := hcb hθ
    rw [nlls_jac]
    have hi := (nlls_coord_le (Dm (xF w) θ) i).trans (hM₁ (xF w) θ hθ')
    have hj := (nlls_coord_le (Dm (xF w) θ) j).trans (hM₁ (xF w) θ hθ')
    have h1 := hmb (xF w) θ (hball hθ')
    have h3 : |yF w - m (xF w) θ| ≤ |yF w| + mb (xF w) :=
      (abs_sub _ _).trans (add_le_add le_rfl h1)
    have h4 := hM₂ (xF w) θ hθ' i j
    have hM1n : 0 ≤ M₁ (xF w) := (abs_nonneg _).trans hi
    calc |2 * Dm (xF w) θ (Pi.single i 1) * Dm (xF w) θ (Pi.single j 1) -
          2 * (yF w - m (xF w) θ) * D2m (xF w) θ i (Pi.single j 1)|
        ≤ 2 * (|Dm (xF w) θ (Pi.single i 1)| * |Dm (xF w) θ (Pi.single j 1)|) +
          2 * (|yF w - m (xF w) θ| * |D2m (xF w) θ i (Pi.single j 1)|) := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 2 * M₁ (xF w) ^ 2 + 2 * ((|yF w| + mb (xF w)) * M₂ (xF w)) := by
          have e1 : |Dm (xF w) θ (Pi.single i 1)| * |Dm (xF w) θ (Pi.single j 1)| ≤
              M₁ (xF w) ^ 2 := by
            rw [sq]
            exact mul_le_mul hi hj (abs_nonneg _) hM1n
          have e2 : |yF w - m (xF w) θ| * |D2m (xF w) θ i (Pi.single j 1)| ≤
              (|yF w| + mb (xF w)) * M₂ (xF w) :=
            mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
          linarith
  -- continuity and measurability of the Hessian entries
  have hHc : ∀ w i j, ContinuousOn (fun θ => gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j)
      (closedBall θ₀ (r / 2)) := by
    intro w i j
    simp only [nlls_jac]
    have hmc : ContinuousOn (fun θ => m (xF w) θ) (ball θ₀ r) := fun θ hθ =>
      (hd1 (xF w) θ hθ).continuousAt.continuousWithinAt
    have hDc : ∀ k, ContinuousOn (fun θ => Dm (xF w) θ (Pi.single k 1)) (ball θ₀ r) :=
      fun k θ hθ => (hd2 (xF w) θ hθ k).continuousAt.continuousWithinAt
    refine ContinuousOn.mono ?_ hcb
    exact ((continuousOn_const.mul (hDc i)).mul (hDc j)).sub
      ((continuousOn_const.mul (continuousOn_const.sub hmc)).mul (hD2c (xF w) i j))
  have hHm : ∀ θ ∈ closedBall θ₀ (r / 2), ∀ i j,
      Measurable fun w => gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j := by
    intro θ hθ i j
    have hθ' := hcb hθ
    simp only [nlls_jac]
    exact ((measurable_const.mul ((hDmm θ hθ' i).comp hxF)).mul ((hDmm θ hθ' j).comp hxF)).sub
      ((measurable_const.mul (hyF.sub ((hmθ θ (hball hθ')).comp hxF))).mul
        ((hD2mm θ hθ' i j).comp hxF))
  -- the score is square integrable
  have hL2 : ∀ i, MemLp (fun ω => nllsDrho yF xF m Dm (W 0 ω) θ₀ (Pi.single i 1)) 2 P := by
    intro i
    simp only [nlls_score_apply]
    exact (heL4.const_mul (-2)).fun_mul (hDiL4 i)
  -- `E[e | X] = 0`
  have hYi : Integrable (fun ω => yF (W 0 ω)) P := hYL2.integrable one_le_two
  have hmi : Integrable (fun ω => m (xF (W 0 ω)) θ₀) P :=
    ((hmL4 θ₀ hθ₀Θ).mono_exponent h42).integrable one_le_two
  have hce : P[fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀ |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => 0 := by
    have hself : P[fun ω => m (xF (W 0 ω)) θ₀ | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =
        fun ω => m (xF (W 0 ω)) θ₀ :=
      condExp_of_stronglyMeasurable hXm.comap_le
        (((hmθ θ₀ hθ₀Θ).comp (comap_measurable _)).stronglyMeasurable) hmi
    have hsub := condExp_sub hYi hmi (MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX)
    filter_upwards [hsub, hcm] with ω h1 h2
    have e : (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) =
        (fun ω => yF (W 0 ω)) - fun ω => m (xF (W 0 ω)) θ₀ := rfl
    rw [e, h1, Pi.sub_apply, h2, hself, sub_self]
  -- the population Hessian is `2Q`
  have hpop : gm_popJac P W (nllsD2rho yF xF m Dm D2m) θ₀ = (2 : ℝ) • nllsQ P W xF Dm θ₀ := by
    ext i j
    simp only [gm_popJac, nlls_jac, Matrix.of_apply, nllsQ, Matrix.smul_apply, smul_eq_mul]
    have hab : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
        Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) P :=
      ((hDiL4 i).mono_exponent h42).integrable_mul ((hDiL4 j).mono_exponent h42)
    have hec : Integrable (fun ω => D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1) *
        (yF (W 0 ω) - m (xF (W 0 ω)) θ₀)) P := (hD2L2 i j).integrable_mul heL2
    have horth := Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hXm (heL2.integrable one_le_two)
      hce ((hD2mm θ₀ hθ₀b i j)) hec
    have e : (fun ω => 2 * Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) -
        2 * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) * D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1)) =
        fun ω => 2 * (Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) -
          2 * (D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1) * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀)) := by
      funext ω
      ring
    rw [e, integral_sub (hab.const_mul 2) (hec.const_mul 2), integral_const_mul,
      integral_const_mul, horth, mul_zero, sub_zero]
  -- the score variance is `4Ω`
  have hcov : gm_covMat P W (fun w i => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1)) =
      (4 : ℝ) • nllsOmega P W yF xF m Dm θ₀ := by
    ext i j
    simp only [gm_covMat, nlls_score_apply, Matrix.of_apply, nllsOmega, Matrix.smul_apply,
      smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hQ' : (gm_popJac P W (nllsD2rho yF xF m Dm D2m) θ₀).PosDef := by
    rw [hpop]
    exact hQ.smul two_pos
  have h := Hansen.MEstimators.theorem_22_4 hW hθh hθm hcons hmin hr hball hd1' hd2' hρi hDm'
    hbi hb hr2 hrr hHc hHm hdi hdom hsm hL2 hQ'
  have hQu : IsUnit (nllsQ P W xF Dm θ₀).det := isUnit_iff_ne_zero.2 hQ.det_pos.ne'
  rwa [hpop, hcov, Hansen.MEstimators.example_ols_V _ _ hQu] at h


/-! ### The homoskedastic case (p. 778) -/

/-- Hansen, p. 778: "If `E[e² | X] = σ²` then the asymptotic variance is `V = σ²Q⁻¹`": with
`Ω = σ²Q` and `Q` invertible, `Q⁻¹ΩQ⁻¹ = σ²Q⁻¹`. -/
theorem theorem_23_2_homoskedastic {p : ℕ} {Q Om : Matrix (Fin p) (Fin p) ℝ} {σ2 : ℝ}
    (hQ : IsUnit Q.det) (h : Om = σ2 • Q) : Q⁻¹ * Om * Q⁻¹ = σ2 • Q⁻¹ := by
  rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]

/-- Hansen, p. 778: under conditional homoskedasticity `E[e² | X] = σ²` (with `E e⁴ < ∞` and
`E‖m_θ‖⁴ < ∞`), `Ω = E[m_θi m_θi' eᵢ²] = σ² E[m_θi m_θi'] = σ²Q`. -/
theorem theorem_23_2_omega_homo {Ω E Xs : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} {yF : E → ℝ} {xF : E → Xs}
    (hXm : Measurable fun ω => xF (W 0 ω)) {p : ℕ} {m : Xs → (Fin p → ℝ) → ℝ}
    {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ}
    (hDmm : ∀ i, Measurable fun x => Dm x θ₀ (Pi.single i 1))
    (hDi : ∀ i, MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1)) 4 P)
    (he : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 4 P) {σ2 : ℝ}
    (hhomo : P[fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => σ2) :
    nllsOmega P W yF xF m Dm θ₀ = σ2 • nllsQ P W xF Dm θ₀ := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have he2 : MemLp (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) 2 P := by
    simpa [sq] using he.fun_mul he
  have he2i : Integrable (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) P :=
    he2.integrable one_le_two
  have hc : P[fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2 |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => 0 := by
    have hsub := condExp_sub he2i (integrable_const σ2)
      (MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX)
    have hcst : P[fun _ => σ2 | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =
        fun _ => σ2 := condExp_const hXm.comap_le σ2
    filter_upwards [hsub, hhomo] with ω h1 h2
    have e : (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) =
        (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) - fun _ => σ2 := rfl
    rw [e, h1, Pi.sub_apply, h2, hcst, sub_self]
  ext i j
  simp only [nllsOmega, nllsQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hab : MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) 2 P := (hDi i).fun_mul (hDi j)
  have habi : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) P := hab.integrable one_le_two
  have hi : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
        ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2)) P :=
    hab.integrable_mul (he2.sub (memLp_const σ2))
  have horth := Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hXm
    (he2i.sub (integrable_const σ2)) hc ((hDmm i).mul (hDmm j)) hi
  have e : (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
      (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) = fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
        Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) * ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) +
          σ2 * (Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) := by
    funext ω
    ring
  have horth' : ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
      ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) ∂P = 0 := horth
  rw [e, integral_add hi (habi.const_mul σ2), integral_const_mul, horth', zero_add]

/-! ### The proof of Theorem 23.2 (§23.10) -/

/-- Hansen, proof of Theorem 23.2, p. 787: with the rescaled criterion `ρ = ½(Y − m(X, θ))²` the
score is `ψ = −m_θ e`: `∂ρ/∂θ = −(Y − m(X, θ)) m_θ(X, θ)`. -/
theorem theorem_23_2_psi {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) →L[ℝ] ℝ} (y : ℝ)
    {θ : Fin p → ℝ} (hf : HasFDerivAt f Df θ) :
    HasFDerivAt (fun θ => 1 / 2 * (y - f θ) ^ 2) ((-(y - f θ)) • Df) θ := by
  have h := (((hasFDerivAt_const y θ).sub hf).pow 2).const_mul (1 / 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [smul_apply, smul_eq_mul, sub_apply,
    zero_apply]
  simp
  ring

/-- Hansen, proof of Theorem 23.2, condition 1 (p. 787), by the Cauchy–Schwarz inequality (B.32):
`E[(a e)²] ≤ (E a⁴ · E e⁴)^{1/2}` (with `a = ‖m_θi‖`, `e = eᵢ`), finite under
Assumption 23.2.2 and 23.2.4. -/
theorem theorem_23_2_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a e : Ω → ℝ}
    (ha : MemLp a 4 P) (he : MemLp e 4 P) :
    ∫ ω, (a ω * e ω) ^ 2 ∂P ≤ Real.sqrt ((∫ ω, a ω ^ 4 ∂P) * ∫ ω, e ω ^ 4 ∂P) := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have ha2 : MemLp (fun ω => a ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using ha.fun_mul ha
  have he2 : MemLp (fun ω => e ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using he.fun_mul he
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun ω => sq_nonneg (a ω)) (ae_of_all _ fun ω => sq_nonneg (e ω)) ha2 he2
  have hp : ∀ f : Ω → ℝ, (∫ ω, (f ω ^ 2) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, f ω ^ 4 ∂P) := by
    intro f
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [Real.rpow_two]
    ring
  rw [hp, hp, ← Real.sqrt_mul (integral_nonneg fun ω => by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  ring

/-- Hansen, proof of Theorem 23.2, p. 787: under `E[e | X] = 0`,
`S(θ) = E ρᵢ(θ) = ½E e² + ½E(m(X, θ₀) − m(X, θ))²` for `ρ = ½(Y − m(X, θ))²`
(from `eq_23_5_decomp`). -/
theorem theorem_23_2_S {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {θ₀ θ : T} (hm₀ : Measurable fun x => m x θ₀) (hm : Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL₀ : MemLp (fun ω => m (X ω) θ₀) 2 P) (hL : MemLp (fun ω => m (X ω) θ) 2 P) :
    ∫ ω, (Y ω - m (X ω) θ) ^ 2 / 2 ∂P =
      (∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P) / 2 + (∫ ω, (m (X ω) θ₀ - m (X ω) θ) ^ 2 ∂P) / 2 := by
  rw [integral_div, eq_23_5_decomp hX hm₀ hm hcm hY hL₀ hL, add_div]

/-- Hansen, (23.10), p. 787, **corrected**, in the integrand: the derivative of
`−m_θ,i(X, θ)(m(X, θ₀) − m(X, θ))` is `m_θ,i(X, θ) m_θ(X, θ)' − m_θθ,i(X, θ)(m(X, θ₀) − m(X, θ))`,
with `m_θθ` evaluated at `θ` (Hansen prints `m_θθ(X, θ₀)`). -/
theorem eq_23_10_pointwise {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) →L[ℝ] ℝ}
    {g : (Fin p → ℝ) → ℝ} {Dg : (Fin p → ℝ) →L[ℝ] ℝ} {θ : Fin p → ℝ} (c : ℝ)
    (hf : HasFDerivAt f Df θ) (hg : HasFDerivAt g Dg θ) :
    HasFDerivAt (fun θ => -(g θ * (c - f θ))) (g θ • Df - (c - f θ) • Dg) θ := by
  have h := (hg.mul ((hasFDerivAt_const c θ).sub hf)).neg
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, sub_apply, zero_apply,
    Pi.sub_apply]
  ring

/-- Hansen, (23.10), p. 787, **corrected**: under the envelopes of Theorem 23.2 on `N = B(θ₀, r)`
(`|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `‖m_θθ,i‖ ≤ M₂` with `E m̄², E M₁², E M₂² < ∞`), the `i`-th score
`ψᵢ(θ) = −E[m_θ,i(X, θ)(m(X, θ₀) − m(X, θ))]` is differentiable on `N` with derivative
`E[m_θ,i(X, θ) m_θ(X, θ)'] − E[m_θθ,i(X, θ)(m(X, θ₀) − m(X, θ))]` (differentiation under the
integral sign). The printed formula evaluates `m_θθ` at `θ₀` (`eq_23_10_printed_false`). -/
theorem eq_23_10 {Ω Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Xs} (hX : Measurable X) {p : ℕ}
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ} {r : ℝ}
    (i : Fin p) (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2m x θ i) θ)
    (hmm : ∀ θ ∈ ball θ₀ r, Measurable fun x => m x θ) (hm₀ : Measurable fun x => m x θ₀)
    (hDmm : ∀ θ ∈ ball θ₀ r, ∀ j, Measurable fun x => Dm x θ (Pi.single j 1))
    (hD2mm : ∀ θ ∈ ball θ₀ r, ∀ j, Measurable fun x => D2m x θ i (Pi.single j 1))
    {mb M₁ M₂ : Xs → ℝ} (hmb : ∀ x, ∀ θ ∈ ball θ₀ r, |m x θ| ≤ mb x) (hmb₀ : ∀ x, |m x θ₀| ≤ mb x)
    (hM₁ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖Dm x θ‖ ≤ M₁ x) (hM₂ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖D2m x θ i‖ ≤ M₂ x)
    (hmb2 : MemLp (fun ω => mb (X ω)) 2 P) (hM₁2 : MemLp (fun ω => M₁ (X ω)) 2 P)
    (hM₂2 : MemLp (fun ω => M₂ (X ω)) 2 P) {θ : Fin p → ℝ} (hθ : θ ∈ ball θ₀ r) :
    HasFDerivAt (fun θ => -∫ ω, Dm (X ω) θ (Pi.single i 1) * (m (X ω) θ₀ - m (X ω) θ) ∂P)
      (∫ ω, (Dm (X ω) θ (Pi.single i 1) • Dm (X ω) θ -
        (m (X ω) θ₀ - m (X ω) θ) • D2m (X ω) θ i) ∂P) θ := by
  set F : (Fin p → ℝ) → Ω → ℝ := fun θ ω => -(Dm (X ω) θ (Pi.single i 1) *
    (m (X ω) θ₀ - m (X ω) θ)) with hF
  set F' : (Fin p → ℝ) → Ω → (Fin p → ℝ) →L[ℝ] ℝ := fun θ ω =>
    Dm (X ω) θ (Pi.single i 1) • Dm (X ω) θ - (m (X ω) θ₀ - m (X ω) θ) • D2m (X ω) θ i with hF'
  have hs : ball θ₀ r ∈ 𝓝 θ := isOpen_ball.mem_nhds hθ
  have hmeasF : ∀ θ' ∈ ball θ₀ r, AEStronglyMeasurable (F θ') P := fun θ' h' =>
    ((((hDmm θ' h' i).comp hX).mul ((hm₀.comp hX).sub ((hmm θ' h').comp hX))).neg)
      |>.aestronglyMeasurable
  have hbound : ∀ ω, ∀ θ' ∈ ball θ₀ r,
      ‖F' θ' ω‖ ≤ M₁ (X ω) * M₁ (X ω) + 2 * mb (X ω) * M₂ (X ω) := by
    intro ω θ' h'
    have h1 := (nlls_coord_le (Dm (X ω) θ') i).trans (hM₁ (X ω) θ' h')
    have h2 := hM₁ (X ω) θ' h'
    have h3 : |m (X ω) θ₀ - m (X ω) θ'| ≤ 2 * mb (X ω) := by
      have := (abs_sub _ _).trans (add_le_add (hmb₀ (X ω)) (hmb (X ω) θ' h'))
      linarith
    have h4 := hM₂ (X ω) θ' h'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h3 h4 (norm_nonneg _) ((abs_nonneg _).trans h3)
  have hbi : Integrable (fun ω => M₁ (X ω) * M₁ (X ω) + 2 * mb (X ω) * M₂ (X ω)) P :=
    (hM₁2.integrable_mul hM₁2).add (((hmb2.const_mul 2).integrable_mul hM₂2))
  have hF'meas : AEStronglyMeasurable (F' θ) P := by
    refine nlls_clm_aesm fun j => ?_
    simp only [hF', sub_apply, smul_apply, smul_eq_mul]
    exact ((((hDmm θ hθ i).comp hX).mul ((hDmm θ hθ j).comp hX)).sub
      (((hm₀.comp hX).sub ((hmm θ hθ).comp hX)).mul ((hD2mm θ hθ j).comp hX))).aestronglyMeasurable
  have hFi : Integrable (F θ) P := by
    refine Integrable.mono' ((hM₁2.integrable_mul (hmb2.const_mul 2))) (hmeasF θ hθ)
      (ae_of_all _ fun ω => ?_)
    have h1 := (nlls_coord_le (Dm (X ω) θ) i).trans (hM₁ (X ω) θ hθ)
    have h3 : |m (X ω) θ₀ - m (X ω) θ| ≤ 2 * mb (X ω) := by
      have := (abs_sub _ _).trans (add_le_add (hmb₀ (X ω)) (hmb (X ω) θ hθ))
      linarith
    simp only [hF, Real.norm_eq_abs, abs_neg, abs_mul, Pi.mul_apply]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') hs
    (Filter.eventually_of_mem hs hmeasF) hFi hF'meas
    (ae_of_all _ fun ω θ' h' => hbound ω θ' h') hbi
    (ae_of_all _ fun ω θ' h' => eq_23_10_pointwise (m (X ω) θ₀) (hd1 (X ω) θ' h') (hd2 (X ω) θ' h'))
  have e : (fun θ => -∫ ω, Dm (X ω) θ (Pi.single i 1) * (m (X ω) θ₀ - m (X ω) θ) ∂P) =
      fun θ => ∫ ω, F θ ω ∂P := by
    funext θ
    simp only [hF, integral_neg]
  rw [e]
  exact h

/-- Hansen, (23.10), p. 787: the printed Hessian, with `m_θθ` evaluated at `θ₀`, is false as a
function of `θ`. For the scalar model `m(θ) = θ³` with `θ₀ = 0` (no regressor),
`ψ(θ) = −m_θ(θ)(m(θ₀) − m(θ)) = 3θ⁵` has derivative `15` at `θ = 1`, which the corrected formula
`m_θ(θ)² − m_θθ(θ)(m(θ₀) − m(θ)) = 9 + 6 = 15` gives, while the printed
`m_θ(θ)² − m_θθ(θ₀)(m(θ₀) − m(θ)) = 9`. -/
theorem eq_23_10_printed_false :
    HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) 15 1 ∧
      (3 * (1 : ℝ) ^ 2) ^ 2 - 6 * 1 * ((0 : ℝ) ^ 3 - 1 ^ 3) = 15 ∧
      ¬ HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3)))
        ((3 * (1 : ℝ) ^ 2) ^ 2 - 6 * 0 * ((0 : ℝ) ^ 3 - 1 ^ 3)) 1 := by
  have hd : HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) 15 1 := by
    have e : (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) = fun θ => 3 * θ ^ 5 := by
      funext θ
      ring
    rw [e]
    have := (hasDerivAt_pow 5 (1 : ℝ)).const_mul 3
    convert this using 1
    norm_num
  refine ⟨hd, by norm_num, fun h => ?_⟩
  have := h.unique hd
  norm_num at this

/-! ### Non-vacuity of Theorem 23.2 -/

/-- The regression-function derivative of the coin model `m(x, θ) = θ`: `m_θ = e₁'`. -/
noncomputable def nllsInstDm (_x : Unit) (_θ : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 23.2** (`theorem_23_2`): the coin model of `theorem_23_1_instance`
(`m(x, θ) = θ`, `m_θ = 1`, `m_θθ = 0`, `X` the unit so `E[Y | X] = E Y = 1/2`, `Q = 1`) satisfies
Assumptions 23.1 and 23.2, and Theorem 23.2 applies to a measurable NLLS estimator. -/
theorem theorem_23_2_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
        atTop id (fun _ => instP) (multivariateGaussian 0
          ((nllsQ instP instW Prod.snd nllsInstDm mlbθ₀)⁻¹ *
            nllsOmega instP instW instY Prod.snd (fun _ θ => θ 0) nllsInstDm mlbθ₀ *
              (nllsQ instP instW Prod.snd nllsInstDm mlbθ₀)⁻¹)) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨θh, hm, hmin⟩ := nlls_inst_estimator
  have hy : Measurable instY := measurable_of_countable _
  have hW := Econometrics.ExtremumEstimators.inst_randomSample
  have hc : ∀ᵐ w ∂(instP.map (instW 0)),
      ContinuousOn ((fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd w)) instΘ :=
    ae_of_all _ fun _ => (continuous_apply 0).continuousOn
  have hY4 : MemLp (fun ω => instY (instW 0 ω)) 4 instP := by
    refine MemLp.of_bound (hy.comp (hW.measurable 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_y (instW 0 ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hcm : instP[fun ω => instY (instW 0 ω) |
      MeasurableSpace.comap (fun ω => Prod.snd (instW 0 ω)) inferInstance] =ᵐ[instP]
        fun ω => (fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd (instW 0 ω)) mlbθ₀ := by
    have hf : (fun ω : ℕ → Bool × Unit => Prod.snd (instW 0 ω)) = fun _ => () := rfl
    rw [hf, MeasurableSpace.comap_const, condExp_bot']
    refine ae_of_all _ fun ω => ?_
    rw [Econometrics.ExtremumEstimators.inst_integral (fun w => instY w)]
    simp [instY, mlbθ₀]
  have hball : ball mlbθ₀ (1 / 2) ⊆ instΘ := Econometrics.ExtremumEstimators.inst_ball_sub
  have hproj : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x 0
  have hQ : (nllsQ instP instW Prod.snd nllsInstDm mlbθ₀).PosDef := by
    have e : nllsQ instP instW Prod.snd nllsInstDm mlbθ₀ = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [nllsQ, nllsInstDm]
    rw [e]
    exact Matrix.PosDef.one
  have h := theorem_23_2 (yF := instY) (xF := Prod.snd) (m := fun _ θ => θ 0)
    (mb := fun _ => 1) (Dm := nllsInstDm) (D2m := fun _ _ _ => 0) (M₁ := fun _ => 1)
    (M₂ := fun _ => 0) hW hy measurable_snd hc nlls_inst_bound
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun _ _ => measurable_const)
    nlls_inst_identified hmin hm hcm hY4 (memLp_const 1) (by norm_num : (0 : ℝ) < 1 / 2) hball
    (fun _ θ _ => hasFDerivAt_apply 0 θ) (fun _ θ _ _ => hasFDerivAt_const _ θ)
    (fun _ _ _ => continuousOn_const) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => measurable_const) (fun _ _ _ => hproj) (fun _ _ _ _ _ => by simp)
    (memLp_const 1) (memLp_const 0) hQ
  exact ⟨hP, θh, hm, hmin, h⟩

end Hansen.NonlinearLeastSquares
