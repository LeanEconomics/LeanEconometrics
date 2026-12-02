/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Consistency
import HAYLargeSampleTheory.Homoskedasticity
import HANLeastSquaresRegression.CovarianceEstimation

/-!
# Asymptotic normality of the least squares estimator

Hansen, *Econometrics* (2022), §7.3, pp. 165–167.

Proved: `Ω = E[XX'e²]` (`normal_smat_apply`); **Theorem 7.2**, (7.6) `Ω < ∞` and (7.7)
`n^{−1/2} Σ Xᵢeᵢ →d N(0, Ω)` (`theorem_7_2`); (7.5) `√n(β̂ − β) = Q̂_XX⁻¹ n^{−1/2} Σ Xᵢeᵢ` on
`det Q̂_XX ≠ 0` (`eq_7_5`); **Theorem 7.3** with (7.8) `V_β = Q_XX⁻¹ΩQ_XX⁻¹`
(`theorem_7_3`) and its consequence `β̂ = β + O_p(n^{−1/2})` (`normal_isOp`); under (7.10)
`cov(XX', e²) = 0`, (7.11) `Ω = Q_XXσ²` and `V_β = Q_XX⁻¹σ² = V⁰_β` (`eq_7_11`); and, for
the conditional variance `σ²(x)` of the CEF model, `nV_β̂ →p V_β` with
`V_β̂ = (X'X)⁻¹(X'DX)(X'X)⁻¹` of (7.9) (`eq_7_9`), via the sandwich identity
`n(X'X)⁻¹(Σ wᵢXᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹(n⁻¹ Σ wᵢXᵢXᵢ')Q̂_XX⁻¹` (`normal_sandwich_eq`).

Reduction (proposal decision 1): Theorem 7.2 is F4's multivariate CLT (Theorem 6.3) for the
i.i.d. mean-zero `Xᵢeᵢ`; Theorem 7.3 is Hayashi's `ols_asymp_normal` (Proposition 2.1(b)
without the nonsingularity of `S = Ω`), whose m.d.s. hypothesis holds because `Xᵢeᵢ` is an
i.i.d. mean-zero sequence (`setup_mds`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- Hansen, p. 165: `Ω = E[(Xe)(Xe)'] = E[XX'e²]`. -/
theorem normal_smat_apply (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (a b : k) :
    smat P y x β a b = ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P := by
  simp only [smat, Matrix.of_apply, olsG, PiLp.smul_apply, smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- Hansen, **Theorem 7.2** (p. 166): under Assumption 7.2, (7.6) `Ω < ∞` (every
`E[XₐX_b e²]` is finite, as `E‖Xe‖² < ∞`) and (7.7) `n^{−1/2} Σ Xᵢeᵢ →d N(0, Ω)`. -/
theorem theorem_7_2 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    MemLp (olsG y x (projCoef P y x) 0) 2 P ∧
      (∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b * olsErr y x (projCoef P y x) 0 ω ^ 2) P) ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
          ∑ t ∈ Finset.range n, olsG y x (projCoef P y x) t ω) atTop id (fun _ => P)
        (multivariateGaussian 0 (smat P y x (projCoef P y x))) := by
  have h1 := h.toAssumption71
  set β := projCoef P y x
  have hA := setup_olsAssumptions h1
  have hg2 := setup_g_memLp_two h β
  refine ⟨hg2, fun a b => ?_, ?_⟩
  · have h2 := ((setup_coord_memLp hg2 a).mul (setup_coord_memLp hg2 b) (r := 1))
    refine (memLp_one_iff_integrable.1 h2).congr (Eventually.of_forall fun ω => ?_)
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  · obtain ⟨ℱ, hmds⟩ := setup_mds h1
    have hclt := theorem_6_3 (setup_g_randomSample h.sample β) hg2
    rw [setup_integral_g hA, mdsclt_covMat_eq hmds 0] at hclt
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [sub_zero]
    exact ols_sqrt_smul_gbar y x β n ω

omit mΩ in
/-- Hansen, (7.5), p. 165: `√n(β̂ − β) = Q̂_XX⁻¹ (n^{−1/2} Σ Xᵢeᵢ)` when `Q̂_XX` is invertible. -/
theorem eq_7_5 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (h : (sxx x n ω).det ≠ 0) :
    √(n : ℝ) • (olsB y x n ω - β) =
      mulVecE (sxx x n ω)⁻¹ ((√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω) := by
  rw [eq_7_3 y x β n ω h, ← ols_mulVecE_smul, ols_sqrt_smul_gbar]

/-- Hansen, **Theorem 7.3** (Asymptotic Normality of Least Squares Estimator, p. 166): under
Assumption 7.2, `√n(β̂ − β) →d N(0, V_β)` with (7.8) `V_β = Q_XX⁻¹ΩQ_XX⁻¹`,
`Q_XX = E[XX']`, `Ω = E[XX'e²]` (`Ω` may be singular). -/
theorem theorem_7_3 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) atTop
      id (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) :=
  ols_asymp_normal (setup_olsAssumptions h.toAssumption71) (setup_mds h.toAssumption71)
    (setup_g_memLp_two h _)

/-- Hansen, p. 166: `V_β = Q_XX⁻¹ΩQ_XX⁻¹` is positive semidefinite (a covariance matrix). -/
theorem normal_avar_posSemidef [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    (avar P y x (projCoef P y x)).PosSemidef := by
  obtain ⟨ℱ, hmds⟩ := setup_mds h.toAssumption71
  have hS := clt_covMat_posSemidef (setup_g_memLp_two h (projCoef P y x))
  rw [mdsclt_covMat_eq hmds 0] at hS
  have h2 := hS.mul_mul_conjTranspose_same (sigmaXX P x)⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
    ols_sigmaXX_transpose] at h2
  exact h2

/-- Hansen, p. 166: Theorem 7.3 implies `β̂ = β + O_p(n^{−1/2})`. -/
theorem normal_isOp [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    IsOp P (fun n ω => olsB y x n ω - projCoef P y x) (fun n => (√(n : ℝ))⁻¹) := by
  have h1 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
  unfold IsOp
  simpa only [inv_inv] using h1

omit [DecidableEq k] in
/-- Hansen, (7.11), p. 167: under (7.10) `cov(XX', e²) = 0`, i.e.
`E[XₐX_b e²] = E[XₐX_b]E[e²]`, `Ω = Q_XXσ²` with `σ² = E e²`. -/
theorem normal_omega_eq (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k)
    (h : ∀ a b, ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P =
      (∫ ω, x 0 ω a * x 0 ω b ∂P) * ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) :
    smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x := by
  ext a b
  rw [normal_smat_apply, h, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Hansen, (7.11), p. 167: under (7.10), `Ω = Q_XXσ²` and
`V_β = Q_XX⁻¹ΩQ_XX⁻¹ = Q_XX⁻¹σ² = V⁰_β`. -/
theorem eq_7_11 (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k)
    (h : ∀ a b, ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P =
      (∫ ω, x 0 ω a * x 0 ω b ∂P) * ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) :
    smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x ∧
      avar P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹ := by
  have h1 := normal_omega_eq P y x β h
  exact ⟨h1, by rw [avar, h1, homo_inv_smul_inv]⟩

omit mΩ in
/-- Hansen, p. 167 and p. 172: the sandwich identity
`n(X'X)⁻¹(Σ wᵢXᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹(n⁻¹ Σ wᵢXᵢXᵢ')Q̂_XX⁻¹` linking the finite-sample covariance
matrices of Chapter 4 (`covSandwich`) with their asymptotic scaling. -/
theorem normal_sandwich_eq (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (w : Fin n → ℝ) :
    (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω) w =
      (sxx x n ω)⁻¹ * (Matrix.of fun a b => (n : ℝ)⁻¹ *
        ∑ i : Fin n, w i * (x i ω a * x i ω b)) * (sxx x n ω)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM : (∑ i, w i • vecMulVec (dataX x n ω i) (dataX x n ω i)) =
      (n : ℝ) • Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (x i ω a * x i ω b) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, dataX, Matrix.of_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  rw [Hansen.LeastSquaresRegression.covSandwich, homo_XtX, homo_inv_smul hn', hM]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹)) = 1 by field_simp, one_smul]

/-- Hansen, (7.9) and p. 167: in the CEF model with conditional variance
`σ²(x) = E[e² | X = x]` (here: any measurable `σ²` with `E[XX'σ²(X)] = Ω`), the exact
conditional variance `V_β̂ = (X'X)⁻¹(X'DX)(X'X)⁻¹`, `D = diag(σ²(Xᵢ))`, satisfies
`nV_β̂ →p V_β` under Assumption 7.1. -/
theorem eq_7_9 [IsProbabilityMeasure P] (h : Assumption71 P y x)
    {s2 : EuclideanSpace ℝ k → ℝ} (hs2 : Measurable s2)
    (hint : ∀ a b, Integrable (fun ω => s2 (x 0 ω) * (x 0 ω a * x 0 ω b)) P)
    (hΩ : ∀ a b, ∫ ω, s2 (x 0 ω) * (x 0 ω a * x 0 ω b) ∂P = smat P y x (projCoef P y x) a b) :
    PlimMat P (fun n ω => (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω)
      (fun i => s2 (x i ω))) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h
  have hM : PlimMat P (fun n ω => Matrix.of fun a b => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, s2 (x t ω) * (x t ω a * x t ω b)) (smat P y x (projCoef P y x)) := by
    intro a b
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => s2 w.2 * (w.2 a * w.2 b) :=
      (hs2.comp measurable_snd).mul (((covstat_measurable_coord a).comp measurable_snd).mul
        ((covstat_measurable_coord b).comp measurable_snd))
    have h1 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf (hint a b)
    rw [hΩ a b] at h1
    exact h1
  have hQ := cmt_plimMat_inv (setup_plim_sxx hA) hA.rank
  have h2 := cmt_plimMat_mul (cmt_plimMat_mul hQ hM) hQ
  intro a b
  refine (h2 a b).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [normal_sandwich_eq x hn ω]
  have hfin : (Matrix.of fun c d => (n : ℝ)⁻¹ *
      ∑ i : Fin n, s2 (x i ω) * (x i ω c * x i ω d)) = Matrix.of fun c d => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, s2 (x t ω) * (x t ω c * x t ω d) := by
    ext c d
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t => s2 (x t ω) * (x t ω c * x t ω d)) n]
  rw [hfin]

end Hansen.AsymptoticLeastSquares
