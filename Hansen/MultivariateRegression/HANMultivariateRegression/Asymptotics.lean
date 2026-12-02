/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.SUR
import HAYMultipleEquationGMM.Instance
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.Slutsky

/-!
# Asymptotic theory of systems least squares and SUR

Hansen, *Econometrics* (2022), §§11.5–11.7, pp. 311–315: Theorems 11.1–11.4 and 11.6, with
Exercises 11.4, 11.7, 11.8, 11.11 and 11.13.

By proposal decision 4 these are corollaries of Hayashi's multiple-equation GMM
(`Hayashi.MultipleEquationGMM`), whose ergodic stationary martingale-difference setting covers
Hansen's i.i.d. sampling (Assumption 7.2): a random sample of the joint observation is ergodic
stationary (F5 `erg_randomSample`, `msys_stationary`), and i.i.d. mean-zero moments are a
martingale difference sequence. Systems least squares is multiple-equation GMM in which each
equation's regressors are its own instruments (`xᵢⱼ = zᵢⱼ`) with the identity weight; SUR is
Hayashi's SUR estimator (common instruments `xᵢ`, the union of the regressors,
`zᵢⱼ = Dⱼ'xᵢ`).

* **Theorem 11.1** (`theorem_11_1`): `√n(β̂ − β) →d N(0, V_β)`, `V_β = Q⁻¹ΩQ⁻¹`
  (`msys_sandwich_one`), with β̂ equation-by-equation least squares (`msys_est_ols`);
* **Theorem 11.2** (`theorem_11_2`): the delta method for `θ = r(β)`, `V_θ = R'V_βR`;
* **Theorem 11.3** (`theorem_11_3`): `nV̂_β̂ →p V_β`;
* **Theorem 11.4** (`theorem_11_4`): `√n(β̂_sur − β) →d N(0, V*_β)`, `V*_β = E[X̄'Σ⁻¹X̄]⁻¹`;
* **Theorem 11.6** (`theorem_11_6`): `nV̂_β̂ →p V*_β` for SUR (the book prints `V_β`);
* non-vacuity of the SUR hypotheses: Hayashi's `minst_sur` (`msys_sur_instance`).
-/

namespace Hansen.MultivariateRegression

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]

omit [Fintype ι] [DecidableEq ι] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] in
/-- Hansen, Assumption 7.2.1 for the system: a random sample of the joint observation
`wᵢ = (Yᵢⱼ, Xᵢⱼ)ⱼ` is jointly ergodic stationary (Hayashi's Assumption 4.2), by F5's
`erg_randomSample`. -/
theorem msys_stationary {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hS : RandomSample P (meW y z z)) :
    IsStrictlyStationary P (meW y z z) ∧ IsErgodicProc P (meW y z z) :=
  erg_randomSample hS

omit [Fintype ι] [DecidableEq ι] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] in
/-- `V_β = (Q'Q)⁻¹Q'ΩQ(Q'Q)⁻¹ = Q⁻¹ΩQ⁻¹` for symmetric nonsingular `Q` (the identity weight). -/
theorem msys_sandwich_one {q : Type*} [Fintype q] [DecidableEq q] {Q : Matrix q q ℝ}
    (hQt : Qᵀ = Q) (hQ : Q.det ≠ 0) (S : Matrix q q ℝ) :
    sandwich Q 1 S = Q⁻¹ * S * Q⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hQ
  simp only [sandwich, Matrix.mul_one, hQt]
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q⁻¹ Q, nonsing_inv_mul _ hu, Matrix.one_mul, ← Matrix.mul_assoc Q Q⁻¹,
    mul_nonsing_inv _ hu, Matrix.one_mul]

omit [Fintype ι] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] in
/-- `Q = diag(E[X₁X₁'], …, E[X_mX_m'])` is symmetric. -/
theorem msys_Q_transpose {P : Measure Ω}
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    (meSigmaXZ P z z)ᵀ = meSigmaXZ P z z := by
  rw [meSigmaXZ, blockDiagonal'_transpose]
  congr 1
  funext m
  ext a b
  simp only [transpose_apply, sigmaXZ, of_apply]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- **Hansen, Theorem 11.1** (p. 312, Exercise 11.4): systems least squares (multiple-equation
GMM with `xᵢⱼ = zᵢⱼ` and the identity weight) satisfies `√n(β̂ − β) →d N(0, V_β)`,
`V_β = Q⁻¹ΩQ⁻¹`, `Q = E[X̄'X̄] = diag(E[XⱼXⱼ'])`, `Ω = E[X̄'ee'X̄]`, under Hayashi's Assumptions
4.1–4.5 (implied by Hansen's Assumption 7.2 for each equation with joint i.i.d. sampling, see
`msys_stationary`) and `Q` nonsingular. -/
theorem theorem_11_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z z δ) (h4 : Assumption44 P z z) (h5 : Assumption45 P y z z δ)
    (hQ : (meSigmaXZ P z z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (meEst y z z (fun _ _ => 1) n ω - meStack δ)) atTop id (fun _ => P)
      (multivariateGaussian 0
        ((meSigmaXZ P z z)⁻¹ * meSmat P y z z δ * (meSigmaXZ P z z)⁻¹)) := by
  have hd : ((meSigmaXZ P z z).transpose * 1 * meSigmaXZ P z z).det ≠ 0 := by
    rw [Matrix.mul_one, det_mul, det_transpose]; exact mul_ne_zero hQ hQ
  have h1 := mgmm_normal h h4 h5 (W := fun _ _ => 1) (fun _ => measurable_const)
    (gasy_plimMat_const 1) transpose_one hd
  rwa [msys_sandwich_one (msys_Q_transpose z) hQ] at h1

omit mΩ in
/-- Hansen, (11.4), in the setting of Theorem 11.1: on every sample where each `∑ᵢXⱼᵢXⱼᵢ'` is
nonsingular, the systems estimator is equation-by-equation least squares (Hayashi's
`prop_4_3_a`). -/
theorem msys_est_ols (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (hA : ∀ m, (sxz (z m) (z m) n ω).det ≠ 0) (p : Σ m, ll m) :
    meEst y z z (fun _ _ => 1) n ω p =
      mulVecE (sxz (z p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (z p.1) n ω) p.2 :=
  (prop_4_3_a y z z (fun _ _ => 1) (fun _ _ _ => 1) n ω hA (by simp) (fun _ => by simp)).2.1 p

/-- **Hansen, Theorem 11.2** (p. 312, Exercise 11.7), the delta method: if
`√n(β̂ − β) →d N(0, V_β)` and `r` is differentiable at `β` with derivative `R'` (the matrix
`Rt`), then `√n(r(β̂) − r(β)) →d N(0, R'V_βR)`. -/
theorem theorem_11_2 {P : Measure Ω} [IsProbabilityMeasure P] {q κ : Type*} [Fintype q]
    [DecidableEq q] [Fintype κ] [DecidableEq κ] {bhat : ℕ → Ω → EuclideanSpace ℝ q}
    {β : EuclideanSpace ℝ q} {V : Matrix q q ℝ} (hV : V.PosSemidef)
    (h : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bhat n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ q → EuclideanSpace ℝ κ} {G : EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ κ}
    (hg : HasFDerivAt g G β) (hm : ∀ n, AEMeasurable (fun ω => g (bhat n ω)) P)
    {Rt : Matrix κ q ℝ} (hG : ∀ x, G x = mulVecE Rt x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (g (bhat n ω) - g β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (Rt * V * Rtᵀ)) := by
  have h1 := theorem_6_8 h hg hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨by fun_prop, ?_⟩
  have h2 := gq_affine (0 : EuclideanSpace ℝ q) hV 0 Rt
  simp only [zero_add, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero] at h2
  rw [← h2]
  congr 1
  funext x
  rw [id, hG]
  rfl

/-- **Hansen, Theorem 11.3** (p. 313, Exercise 11.8): with residuals from any consistent
first-step estimator (e.g. systems least squares, Hayashi's `mgmm_consistent`) and finite fourth
moments (Hayashi's Assumption 4.6), `nV̂_β̂ = Q̂⁻¹(n⁻¹∑ᵢX̄ᵢ'êᵢêᵢ'X̄ᵢ)Q̂⁻¹ →p V_β = Q⁻¹ΩQ⁻¹`. -/
theorem theorem_11_3 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z z δ) (h46 : Assumption46 P z z) (h5 : Assumption45 P y z z δ)
    (hQ : (meSigmaXZ P z z).det ≠ 0) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fun n ω => sandwich (meSxz z z n ω) 1 (meShat y z z δhat n ω))
      ((meSigmaXZ P z z)⁻¹ * meSmat P y z z δ * (meSigmaXZ P z z)⁻¹) := by
  have hd : ((meSigmaXZ P z z).transpose * 1 * meSigmaXZ P z z).det ≠ 0 := by
    rw [Matrix.mul_one, det_mul, det_transpose]; exact mul_ne_zero hQ hQ
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  have h1 := mgmm_avar h (W := fun _ _ => 1) (gasy_plimMat_const 1) hd hS
  rwa [msys_sandwich_one (msys_Q_transpose z) hQ] at h1

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- **Hansen, Theorem 11.4** (p. 314, Exercise 11.11): under conditional homoskedasticity
(11.8) (Hayashi's Assumption 4.7) the SUR estimator satisfies `√n(β̂_sur − β) →d N(0, V*_β)`,
`V*_β = (Σ_xz'S⁻¹Σ_xz)⁻¹`, whose inverse has `(m, h)` block `σᵐʰE[XₘXₕ']`, i.e.
`V*_β = E[X̄'Σ⁻¹X̄]⁻¹` (Hayashi's Proposition 4.6). -/
theorem theorem_11_4 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (surEst y D xc n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹) ∧
      ∀ m h', partBlock ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
        (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
          meSigmaXZ P (fun _ => xc) (surZ D xc)) m h' =
        σ⁻¹ m h' • sigmaXZ P (surZ D xc m) (surZ D xc h') :=
  ⟨(prop_4_6_a h h4 h5 h47).2.1, prop_4_6_avar h h5 h47⟩

/-- **Hansen, Theorem 11.6** (p. 315, Exercise 11.13): the SUR variance estimator satisfies
`nV̂_β̂ = (n⁻¹∑ᵢX̄ᵢ'Σ̂⁻¹X̄ᵢ)⁻¹ →p V*_β`. Hansen prints the limit as `V_β`; it is the SUR variance
`V*_β` of Theorem 11.4 (corrections). -/
theorem theorem_11_6 {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    PlimMat P (fun n ω => ((meSxz (fun _ => xc) (surZ D xc) n ω).transpose *
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
        meSxz (fun _ => xc) (surZ D xc) n ω)⁻¹)
      ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
        (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
          meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹ :=
  (prop_4_6_b h h4 h5 h47).1

/-- Non-vacuity of the hypotheses of Theorems 11.4 and 11.6 (Hayashi's `minst_sur`: a
two-equation SUR model with i.i.d. normal data). -/
theorem msys_sur_instance :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption44 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
      (surZ minstD minstX) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption47 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := minst_sur
  exact ⟨h1, h2, h3, h4⟩

/-- Non-vacuity of the hypotheses of Theorems 11.1 and 11.3: in Hayashi's i.i.d. normal model
(`ginstP`) the two-equation multivariate regression `yᵢ₁ = εᵢ`, `yᵢ₂ = ζᵢ` on the common regressors
`Xᵢ = (ξᵢ, 1)` with `β = 0` satisfies Assumptions 4.1–4.5 with `xᵢⱼ = zᵢⱼ` and `Q` nonsingular. -/
theorem msys_ols_instance :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) ginstP minstY
      (fun _ => minstX) (fun _ => minstX) 0 ∧
    Assumption44 (ι := Fin 2) (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) ginstP
      (fun _ => minstX) (fun _ => minstX) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) ginstP minstY
      (fun _ => minstX) (fun _ => minstX) 0 ∧
    (meSigmaXZ (ι := Fin 2) (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) ginstP (fun _ => minstX)
      (fun _ => minstX)).det ≠ 0 := by
  have := ginst_isProb
  obtain ⟨h, -, h5, -, h47, -⟩ := minst_all 0
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hpd := homo_sigmaXX_posDef h.meas_x h5 h47
  have hG : meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) minstY (fun _ => minstX)
      (fun _ => minstX) 0 = meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ 0)
      (fun _ => minstX) 0 := by
    funext t ω
    ext p
    simp [meG, meGmap, meW]
  have hW : Measurable (fun p : ℝ × ℝ × ℝ => fun m : Fin 2 =>
      (![p.1, p.2.2] m, (WithLp.toLp 2 ![p.2.1, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![p.2.1, 1] : EuclideanSpace ℝ (Fin 2)))) := by
    refine measurable_pi_iff.2 fun m => ?_
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · fin_cases m
      · exact measurable_fst
      · exact measurable_snd.snd
    · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
    · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  obtain ⟨hst, herg⟩ := erg_randomSample (ginst_sample.1.comp hW)
  have hS : meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 2) ginstP minstY
      (fun _ => minstX) (fun _ => minstX) 0 = meSmat (kk := fun _ => Fin 2)
      (ll := fun _ => Fin 1) ginstP minstY (minstZ 0) (fun _ => minstX) 0 := by
    simp only [meSmat, hG]
  refine ⟨⟨h.meas_y, fun m t => h.meas_x m t, h.meas_x, hst, herg, fun m a b => ?_,
    fun m => ?_, fun m t a => ?_⟩, fun m => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (lln_memLp_two_coord (hx2 m) a).integrable_mul (lln_memLp_two_coord (hx2 m) b)
  · have e : gmmG (minstY m) minstX minstX ((0 : (m : Fin 2) → EuclideanSpace ℝ (Fin 2)) m) 0 =
        gmmG (minstY m) (minstZ 0 m) minstX ((0 : (m : Fin 2) → EuclideanSpace ℝ (Fin 1)) m)
          0 := by
      funext ω; ext a; simp [gmmG, olsErr]
    rw [e]; exact h.g_int m
  · have := h.orthogonality m t a
    simpa [olsErr] using this
  · have hu : IsUnit (sigmaXZ ginstP minstX minstX) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hpd m).det_pos.ne')
    exact rank_of_isUnit _ hu
  · rw [hG]; exact h5.mds
  · rw [hG]; exact h5.g_sq
  · rw [hS]; exact h5.S_nonsing
  · exact me_blockDiag_det_ne_zero _ fun m => (hpd m).det_pos.ne'

end Hansen.MultivariateRegression
