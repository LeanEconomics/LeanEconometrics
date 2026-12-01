/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Setup

/-!
# Large-sample distribution of the OLS estimator

Hayashi, *Econometrics* (2000), §2.3, pp. 113–117.

Proved:
* **Proposition 2.1**: (a) consistency `b →p β` under Assumptions 2.1–2.4 (`prop_2_1_a`);
  (b) asymptotic normality `√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)` under Assumptions 2.1–2.5
  (`prop_2_1_b`); (c) `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` for any consistent `Ŝ` (`prop_2_1_c`);
* the residual algebra (2.3.9)–(2.3.11) for an arbitrary coefficient estimate (`eq_2_3_9`,
  `eq_2_3_10`, `ols_resid_sq_mean`);
* **Review Question 2.3.5**: the sample mean of squared residuals from any consistent estimate
  converges to `E(εᵢ²)` without orthogonality (`ols_review_2_3_5`), and **Proposition 2.2**:
  `s² →p E(εᵢ²)` (`prop_2_2`).

The book proves (a)–(b) from `b − β = S_xx⁻¹ḡ`; here that identity holds only when `S_xx` is
nonsingular, and the extra term `(S_xx⁻¹S_xx − I)β` (zero off an event whose probability tends
to `0`) is shown to be negligible even after multiplication by `√n`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- `A(cv) = c(Av)`. -/
theorem ols_mulVecE_smul {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ κ) : mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit mΩ [DecidableEq k] in
/-- `√n ḡ = n^{−1/2} Σ gᵢ`. -/
theorem ols_sqrt_smul_gbar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    √(n : ℝ) • gbar y x β n ω = (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω := by
  simp only [gbar, sampleMean, smul_smul, clt_sqrt_mul_inv]

omit [Fintype k] [DecidableEq k] in
/-- `Σ_xx` is symmetric. -/
theorem ols_sigmaXX_transpose (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    (sigmaXX P x).transpose = sigmaXX P x := by
  ext a b
  simp only [sigmaXX, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, **Proposition 2.1 (a)** (p. 113): under Assumptions 2.1–2.4, `plim b = β`. -/
theorem prop_2_1_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv (setup_plim_sxx h) h.rank) (setup_plim_gbar h)
  have h2 := setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, setup_b_sub_beta]
  · ext a
    simp [mulVecE]

/-- Asymptotic normality of `b` under Assumptions 2.1–2.4 when `gᵢ` is an m.d.s. with finite
second moments (`S` need not be nonsingular): `√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)`. -/
theorem ols_asymp_normal [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hmds' : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (olsG y x β))
    (hg2 : MemLp (olsG y x β 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (avar P y x β)) := by
  obtain ⟨ℱ, hmds⟩ := hmds'
  obtain ⟨hst, herg⟩ := setup_erg_g' h.meas_y h.meas_x h.stationary h.ergodic β
  have hgm := setup_measurable_g h.meas_y h.meas_x β
  have hclt := theorem_14_11 hmds hgm hst herg hg2
  have hS := clt_covMat_posSemidef hg2
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (sxx x n ω)⁻¹
      ((√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω)) P := fun n => by
    have h1 : Measurable (fun ω => (sxx x n ω)⁻¹) :=
      setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
    have h2 : Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω) :=
      (Finset.measurable_sum (Finset.range n) fun t _ => hgm t).const_smul ((√(n : ℝ))⁻¹)
    exact (setup_measurable_mulVecE.comp (h1.prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hA hmeas
  have hcov : (sigmaXX P x)⁻¹ * covMat P (olsG y x β 0) * ((sigmaXX P x)⁻¹).transpose =
      avar P y x β := by
    rw [mdsclt_covMat_eq hmds 0, Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose]
    rfl
  rw [hcov] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - β)) P := fun n =>
    (((setup_measurable_olsB h.meas_y h.meas_x n).sub measurable_const).const_smul
      (√(n : ℝ))).aemeasurable
  have h2 := setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun n => √(n : ℝ)) β
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, setup_b_sub_beta, smul_add, ← ols_mulVecE_smul, ols_sqrt_smul_gbar]
  abel

/-- Hayashi, **Proposition 2.1 (b)** (p. 113): under Assumptions 2.1–2.5,
`√n(b − β) →d N(0, Avar(b))`, `Avar(b) = Σ_xx⁻¹ S Σ_xx⁻¹` (2.3.4). -/
theorem prop_2_1_b [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (avar P y x β)) :=
  ols_asymp_normal h h5.mds h5.g_sq

/-- Hayashi, **Proposition 2.1 (c)** (p. 113): if `Ŝ →p S`, then under Assumptions 2.2 and 2.4
(the latter needed for `Σ_xx⁻¹` to be the limit of `S_xx⁻¹`),
`Avar(b)^ = S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` (2.3.5). -/
theorem prop_2_1_c [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smat P y x β)) :
    PlimMat P (avarHat x Shat) (avar P y x β) := by
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  exact cmt_plimMat_mul (cmt_plimMat_mul hA hS) hA

/-! ### Residuals and `s²` -/

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.9), p. 115: `eᵢ = yᵢ − xᵢ'β̂ = εᵢ − xᵢ'(β̂ − β)` for any `β̂`. -/
theorem eq_2_3_9 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β βhat : EuclideanSpace ℝ k)
    (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (x t ω) βhat = olsErr y x β t ω - inner ℝ (x t ω) (βhat - β) := by
  simp only [olsErr, inner_sub_right]
  ring

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.10), p. 115: `eᵢ² = εᵢ² − 2(β̂ − β)'xᵢεᵢ + (β̂ − β)'xᵢxᵢ'(β̂ − β)`. -/
theorem eq_2_3_10 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (x t ω) βhat) ^ 2 = olsErr y x β t ω ^ 2 -
      2 * inner ℝ (βhat - β) (olsG y x β t ω) + inner ℝ (x t ω) (βhat - β) ^ 2 := by
  rw [eq_2_3_9 y x β βhat, olsG, real_inner_smul_right, real_inner_comm (x t ω)]
  ring

omit mΩ [DecidableEq k] in
/-- `S_xx d = (1/n) Σ (xᵢ'd) xᵢ`. -/
theorem ols_sxx_mulVecE (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) :
    mulVecE (sxx x n ω) d =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, inner ℝ (x t ω) d • x t ω := by
  ext a
  simp only [slutsky_mulVecE_apply, setup_sxx_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

omit mΩ [DecidableEq k] in
/-- `d'S_xx d = (1/n) Σ (xᵢ'd)²`. -/
theorem ols_quad_sxx (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) :
    inner ℝ d (mulVecE (sxx x n ω) d) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, inner ℝ (x t ω) d ^ 2 := by
  rw [ols_sxx_mulVecE, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [real_inner_smul_right, real_inner_comm, sq]

omit mΩ [DecidableEq k] in
/-- `(β̂ − β)'ḡ = (1/n) Σ (β̂ − β)'xᵢεᵢ`. -/
theorem ols_inner_gbar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (d : EuclideanSpace ℝ k) :
    inner ℝ d (gbar y x β n ω) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, inner ℝ d (olsG y x β t ω) := by
  rw [gbar, sampleMean, real_inner_smul_right, inner_sum]

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.11), p. 116, for any `β̂`:
`(1/n) Σ eᵢ² = (1/n) Σ εᵢ² − 2(β̂ − β)'ḡ + (β̂ − β)'S_xx(β̂ − β)`. -/
theorem ols_resid_sq_mean (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) βhat) ^ 2 =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω ^ 2 -
        2 * inner ℝ (βhat - β) (gbar y x β n ω) +
        inner ℝ (βhat - β) (mulVecE (sxx x n ω) (βhat - β)) := by
  rw [ols_quad_sxx, ols_inner_gbar]
  simp_rw [eq_2_3_10 y x β βhat]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.5** (pp. 116–117): let `ε̂ᵢ = yᵢ − xᵢ'β̂` with `β̂` any
consistent estimator of `β`. Under Assumptions 2.1, 2.2 and finite `E(xᵢεᵢ)`, `E(xᵢxᵢ')` (and
`E(εᵢ²)`), `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)`: the regressors need not be orthogonal to the error. -/
theorem ols_review_2_3_5 [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (hx2 : MemLp (x 0) 2 P)
    (hg : Integrable (olsG y x β 0) P) (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P)
    {βhat : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βhat atTop (fun _ => β)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2)
      atTop (fun _ => ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) := by
  -- the three terms of (2.3.11)
  have hfm : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) ^ 2 :=
    ((continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2).measurable
  obtain ⟨hst', herg'⟩ := setup_erg_comp' hy hx hst herg hfm
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => olsErr y x β t ω ^ 2)
    (fun t => (setup_measurable_err hy hx β t).pow_const 2) hst' herg' he
  have hd : TendstoInMeasure P (fun n ω => βhat n ω - β) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hβ
    exact this
  have hip : Continuous fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k => inner ℝ p.1 p.2 :=
    continuous_fst.inner continuous_snd
  have h2 := theorem_6_6_pair hd (setup_plim_gbar' hy hx hst herg hg) hip.continuousAt
  have h3a := setup_plim_mulVecE (setup_plim_sxx' hy hx hst herg hx2) hd
  have h3 := theorem_6_6_pair hd h3a hip.continuousAt
  have hm2 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-2 : ℝ)) atTop (fun _ => -2) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h2' : TendstoInMeasure P (fun n ω => inner ℝ (βhat n ω - β) (gbar y x β n ω)) atTop
      (fun _ => 0) := by simpa using h2
  have h3' : TendstoInMeasure P (fun n ω => inner ℝ (βhat n ω - β)
      (mulVecE (sxx x n ω) (βhat n ω - β))) atTop (fun _ => 0) := by simpa using h3
  have h4 := cmt_plim_add (cmt_plim_add h1 (cmt_plim_mul hm2 h2')) h3'
  simp only [mul_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [sampleMean, smul_eq_mul]
  rw [ols_resid_sq_mean y x β (βhat n ω) n ω]
  ring

/-- Hayashi, (1.2.13) in large samples: `s² = (1/(n − K)) Σ eᵢ²` with OLS residuals. -/
noncomputable def olsS2L (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - Fintype.card k)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2

omit [DecidableEq k] in
/-- `n/(n − K) → 1`. -/
theorem ols_tendsto_n_div : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - Fintype.card k)) atTop
    (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (1 - (Fintype.card k : ℝ) * (n : ℝ)⁻¹)) atTop
      (𝓝 (1 / (1 - (Fintype.card k : ℝ) * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
      (by simp)
  simp only [mul_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Hayashi, **Proposition 2.2** (p. 115): under Assumptions 2.1–2.4, if `E(εᵢ²)` is finite,
`s² = (1/(n − K)) Σ eᵢ² →p E(εᵢ²)`. -/
theorem prop_2_2 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    TendstoInMeasure P (olsS2L y x) atTop (fun _ => ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) := by
  have h1 := ols_review_2_3_5 h.meas_y h.meas_x h.stationary h.ergodic h.x_sq h.g_int he
    (prop_2_1_a h)
  have h2 := cmt_plim_mul h1
    (modes_tendstoInMeasure_of_tendsto_const (P := P) (ols_tendsto_n_div (k := k)))
  rw [mul_one] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [olsS2L]
  field_simp

end Hayashi.LargeSampleTheory
