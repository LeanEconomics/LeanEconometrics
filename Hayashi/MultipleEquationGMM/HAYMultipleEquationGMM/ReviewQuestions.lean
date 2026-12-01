/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.Exercises

/-!
# Review Questions for §§4.5–4.6

Hayashi, *Econometrics* (2000), Questions for Review 4.5.1–4.5.4, 4.5.6, 4.5.8(a), 4.5.9, 4.6.2
and 4.6.3 (pp. 283–286, 294). (Questions 4.5.5, 4.5.7, 4.5.8(b), 4.5.10 are in `SUR`, 4.6.1 and
4.6.4–4.6.7 in `Beautify` and `PooledOLS`.)

* **4.5.1**: without conditional homoskedasticity the FIVE `Ŝ` (4.5.3) converges to the matrix
  with blocks `σₘₕE(xᵢₘxᵢₕ')` (`review_4_5_1_a`), which need not be `S`
  (`review_4_5_1_a'`: `E(xε) = 0` but `E(ε²x²) ≠ E(ε²)E(x²)`); under it, (4.3.2) is consistent
  for (4.5.2) (`review_4_5_1_b`).
* **4.5.2**: without conditional homoskedasticity FIVE is still consistent and asymptotically
  normal, with the sandwich variance at `plim Ŵ = [σₘₕE(xᵢₘxᵢₕ')]⁻¹` (`review_4_5_2`).
* **4.5.3**: if every equation is just identified, FIVE and equation-by-equation 2SLS are
  numerically the same (both are IV) (`review_4_5_3`).
* **4.5.4**: if `σₘₕ = 0` for `m ≠ h`, FIVE and equation-by-equation 2SLS are asymptotically
  equivalent (`review_4_5_4`).
* **4.5.6**: SUR depends on the instruments only through the regressors, so adding variables to
  `xᵢ` leaves it unchanged (`review_4_5_6`); Sargan's degrees of freedom grow (`prop_4_5_df`).
* **4.5.8(a)**: without conditional homoskedasticity SUR is consistent and asymptotically normal
  (`review_4_5_8_a`).
* **4.5.9**: with only `E(zᵢₘεᵢₘ) = 0`, the efficient GMM estimator is equation-by-equation OLS
  (`review_4_5_9_b`), and SUR need not be consistent: its probability limit is shifted by
  `(A'WA)⁻¹A'W·E(gᵢ)` (`review_4_5_9_a`), nonzero in an example (`review_4_5_9_c`).
* **4.6.2**: the sampling error of random effects (`review_4_6_2_a`) and an example in which the
  limit of the sampling error is not zero (`review_4_6_2_b`).
* **4.6.3**: efficient GMM from `E(zᵢₘεᵢₘ) = 0`, pooled OLS and random effects differ
  (`review_4_6_3`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Questions 4.5.1–4.5.2: FIVE without conditional homoskedasticity -/

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
omit [Fintype ι] in
/-- Hayashi, Review Question 4.5.1, p. 283: without conditional homoskedasticity, the FIVE
estimate (4.5.3) converges to the matrix with `(m, h)` block `σₘₕE(xᵢₘxᵢₕ')` (Assumptions 4.1–4.3,
finite second moments of `zᵢₘ`, `εᵢₘ` and `xᵢₘ`, consistent `δ̂ₘ`); it is consistent for `S` only
if this matrix is `S`, which is what conditional homoskedasticity (4.5.1) delivers. -/
theorem review_4_5_1_a [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ m, kk m, Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fiveShat y z x δhat) (homoS (meSigma P y z δ) (meSigmaXX P x)) := by
  intro p q
  have hσ := prop_4_1 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he2 hδ p.1 q.1
  have hxm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.2 p.2 * (w q.1).2.2 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.snd)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.snd))
  have hx := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hxm (hxx p q)
  exact cmt_plim_mul hσ hx

/-- Hayashi, Review Question 4.5.1, p. 283 ("No"): the limit in `review_4_5_1_a` need not be `S`.
For the law putting mass `1/4` on each of `(x, ε) = (1, ±1), (2, ±2)`, `E(xε) = 0` (even
`E(ε | x) = 0`) but `E(ε²x²) = 17/2 ≠ 25/4 = E(ε²)E(x²)`: with one equation and one instrument,
`S = E(ε²x²)` differs from `σE(x²)`. -/
theorem review_4_5_1_a' :
    ∃ (μ : Measure (Fin 4)) (X E : Fin 4 → ℝ), IsProbabilityMeasure μ ∧
      ∫ i, X i * E i ∂μ = 0 ∧ ∫ i, E i ^ 2 * X i ^ 2 ∂μ ≠ (∫ i, E i ^ 2 ∂μ) * ∫ i, X i ^ 2 ∂μ := by
  have hint : ∀ f : Fin 4 → ℝ, ∫ i, f i ∂((4 : ENNReal)⁻¹ • Measure.count) =
      (1 / 4) * (f 0 + f 1 + f 2 + f 3) := by
    intro f
    rw [integral_smul_measure, integral_count, Fin.sum_univ_four, smul_eq_mul]
    norm_num
  refine ⟨(4 : ENNReal)⁻¹ • Measure.count, ![1, 1, 2, 2], ![1, -1, 2, -2], ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [Fintype.card_fin, ENat.card_eq_coe_fintype_card]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [hint]
    norm_num
  · rw [hint, hint, hint]
    norm_num

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Review Question 4.5.1, p. 283 ("Yes"): under conditional homoskedasticity (and
Assumption 4.6, consistent `δ̂ₘ`), the `Ŝ` of (4.3.2) is consistent for (4.5.2), the matrix with
blocks `σₘₕE(xᵢₘxᵢₕ')`. -/
theorem review_4_5_1_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) (h47 : Assumption47 P y z x δ σ)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (homoS σ (meSigmaXX P x)) := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  have e : meSmat P y z x δ = homoS σ (meSigmaXX P x) := by
    ext p q
    rw [eq_4_5_1 h.meas_x h5.g_sq h47]
    rfl
  rwa [e] at hS

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `homoS Σ E(xx')` is symmetric. -/
theorem review_homoS_transpose (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) :
    (homoS (meSigma P y z δ) (meSigmaXX P x))ᵀ = homoS (meSigma P y z δ) (meSigmaXX P x) := by
  ext p q
  simp only [Matrix.transpose_apply, homoS, meSigma, meSigmaXX, Matrix.of_apply]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  · exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, Review Question 4.5.2, p. 283: without conditional homoskedasticity FIVE is still a
multiple-equation GMM estimator, with `Ŵ = Ŝ⁻¹ →p [σₘₕE(xᵢₘxᵢₕ')]⁻¹` (`review_4_5_1_a`), so it is
consistent and asymptotically normal with the sandwich asymptotic variance; it is efficient only
if this limit is `S⁻¹`, which can fail (`review_4_5_1_a'`). -/
theorem review_4_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ m, kk m, Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m))
    (hH : (homoS (meSigma P y z δ) (meSigmaXX P x)).det ≠ 0)
    (hQ : ((meSigmaXZ P x z)ᵀ * (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ *
      meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (fiveEst y z x δhat) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fiveEst y z x δhat n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich (meSigmaXZ P x z)
        (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ (meSmat P y z x δ))) := by
  have hW := cmt_plimMat_inv (review_4_5_1_a h hz2 he2 hxx hδ) hH
  have hWt : ((homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹)ᵀ =
      (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, review_homoS_transpose]
  exact ⟨mgmm_consistent h h4 h5 hW hQ, mgmm_normal h h4 h5
    (fun n => setup_measurable_inv.comp (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm n))
    hW hWt hQ⟩

/-! ### Questions 4.5.3–4.5.4: FIVE and equation-by-equation 2SLS -/

omit [∀ m, DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, Review Question 4.5.3, p. 285: if every equation is just identified (`Kₘ = Lₘ`,
`S_xz,m` nonsingular), FIVE and equation-by-equation 2SLS are numerically the same: both are the
equation-by-equation IV estimator `S_xz,m⁻¹s_xy,m`. -/
theorem review_4_5_3 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (hA : ∀ m, (sxz (x m) (z m) n ω).det ≠ 0) (hS : (fiveShat y z x δhat n ω).det ≠ 0)
    (hxx : ∀ m, (sxx (x m) n ω).det ≠ 0) :
    fiveEst y z x δhat n ω = WithLp.toLp 2 (fun p => tsls (y p.1) (z p.1) (x p.1) n ω p.2) ∧
    ∀ p : Σ m, kk m, fiveEst y z x δhat n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2 := by
  have h := prop_4_3_a y z x (fun n ω => (fiveShat y z x δhat n ω)⁻¹)
    (fun m n ω => (sxx (x m) n ω)⁻¹) n ω hA
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
    (fun m => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hxx m))).ne_zero)
  exact ⟨h.2.2, h.2.1⟩

/-- Hayashi, Review Question 4.5.4, p. 285: if the errors are orthogonal to each other
(`σₘₕ = 0` for `m ≠ h`), FIVE and equation-by-equation 2SLS are asymptotically equivalent:
`√n(δ̂_2SLS − δ̂_FIVE) →p 0` (Proposition 4.3(b) with conditional homoskedasticity: the equations
are unrelated, (4.4.3), and 2SLS is efficient single-equation GMM). -/
theorem review_4_5_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hσ : ∀ m h, m ≠ h → σ m h = 0) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) •
      (WithLp.toLp 2 (fun p : Σ m, ll m => tsls (y p.1) (z p.1) (x p.1) n ω p.2) -
        fiveEst y z x δhat n ω))
      atTop 0 := by
  have hblock : ∀ m, partBlock (meSmat P y z x δ) m m = σ m m • sigmaXX P (x m) := by
    intro m
    ext a b
    simp only [partBlock, Matrix.smul_apply, smul_eq_mul]
    rw [eq_4_5_1 h.meas_x h5.g_sq h47]
    rfl
  have hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0 := by
    intro m h' hmh
    ext a b
    simp only [partBlock, Matrix.zero_apply]
    rw [eq_4_5_1 h.meas_x h5.g_sq h47, hσ m h' hmh, zero_mul]
  have hpos := fun m => (homo_sigmaXX_posDef h.meas_x h5 h47 m)
  have hσne : ∀ m, IsEmpty (kk m) ∨ σ m m ≠ 0 := fun m => by
    by_cases hk : IsEmpty (kk m)
    · exact Or.inl hk
    · obtain ⟨a⟩ := not_isEmpty_iff.1 hk
      exact Or.inr (homo_sigma_pos h.meas_x h5 h47 m a).ne'
  have hc : ∀ c : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) :=
    fun c ε hε => by simp [not_le.2 hε]
  have hWm : ∀ m, PlimMat P (fun n ω => (σ m m • sxx (x m) n ω)⁻¹)
      (partBlock (meSmat P y z x δ) m m)⁻¹ := by
    intro m
    have hsxx := homo3_plim_sxx (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
    have hsm : PlimMat P (fun n ω => σ m m • sxx (x m) n ω) (σ m m • sigmaXX P (x m)) :=
      fun a b => cmt_plim_mul (hc (σ m m)) (hsxx a b)
    rw [hblock]
    refine cmt_plimMat_inv hsm ?_
    rcases hσne m with hk | hne
    · rw [Matrix.det_isEmpty]
      exact one_ne_zero
    · rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hne) (hpos m).det_pos.ne'
  have hb := prop_4_3_b h h4 h5 hunrel hWm (prop_4_4_a h h5 h47 hz2 hδ)
  have e : ∀ n ω, meEbe y z x (fun m n ω => (σ m m • sxx (x m) n ω)⁻¹) n ω =
      WithLp.toLp 2 (fun p : Σ m, ll m => tsls (y p.1) (z p.1) (x p.1) n ω p.2) := by
    intro n ω
    simp only [meEbe]
    congr 1
    funext p
    rcases hσne p.1 with hk | hne
    · have e1 : (σ p.1 p.1 • sxx (x p.1) n ω)⁻¹ = (sxx (x p.1) n ω)⁻¹ := by
        ext a
        exact (hk.false a).elim
      simp only [gmmEst, tsls, e1]
    · simp only [tsls, gmmEst, homo_inv_smul hne, homo3_gmmCoef_smul _ _ (inv_ne_zero hne)]
  simp only [e] at hb
  exact hb

/-! ### Question 4.5.6: SUR does not depend on the extra instruments -/


variable {k : Type*} [Fintype k] [DecidableEq k]

omit mΩ in
/-- The SUR estimator through the regressors only: by (4.5.12)–(4.5.14′), its normal equations
are `[σ̂ᵐʰS_{zₘzₕ}]δ̂ = (∑ₕ σ̂ᵐʰs_{zₘyₕ})ₘ`, which do not involve `xᵢ`. -/
theorem review_sur_formula (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (surEst y D xc n ω).ofLp =
      (Matrix.of fun (p q : Σ m, ll m) =>
        (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ p.1 q.1 *
          sxz (surZ D xc p.1) (surZ D xc q.1) n ω p.2 q.2)⁻¹ *ᵥ
      (fun p : Σ m, ll m => ∑ h, (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ p.1 h *
        sxy (y h) (surZ D xc p.1) n ω p.2) := by
  have h12 := eq_4_5_12 y (surZ D xc) xc (surFirst y (surZ D xc)) n ω hS hxx
  rw [surEst, tslsEst, meEst, lgmmEst]
  simp only [gmmCoef, mulVecE]
  rw [← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 2
  · ext ⟨m, a⟩ ⟨h, b⟩
    have e := congrFun (congrFun (h12 m h).1 a) b
    simp only [partBlock, Matrix.smul_apply, smul_eq_mul] at e
    rw [Matrix.of_apply, ← Matrix.mul_assoc, e,
      show tslsAhat (surZ D xc) xc n ω m h = _ from eq_4_5_13' xc D n ω hxx m h]
    rfl
  · funext ⟨m, a⟩
    have e := congrFun (h12 m m).2 a
    simp only [partVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [Matrix.mulVec_mulVec, e]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show tslsChat y (surZ D xc) xc n ω m h = _ from eq_4_5_14' y xc D n ω hxx m h]
    rfl

omit mΩ in
/-- Hayashi, Review Question 4.5.6, p. 285: adding variables (such as `MEDᵢ`) to the common
instruments `xᵢ` while keeping the regressors `zᵢₘ` does not change the SUR estimator: `xᵢ`
"disappears" from (4.5.13′), (4.5.14′). (Sargan's statistic changes: its degrees of freedom
`Σₘ(K − Lₘ)` grow, `prop_4_5_df`.) -/
theorem review_4_5_6 {k' : Type*} [Fintype k'] [DecidableEq k'] (y : ι → ℕ → Ω → ℝ)
    (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (D' : (m : ι) → Matrix k' (ll m) ℝ) (xc' : ℕ → Ω → EuclideanSpace ℝ k')
    (hz : surZ D xc = surZ D' xc') (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) (hxx' : (sxx xc' n ω).det ≠ 0) :
    surEst y D xc n ω = surEst y D' xc' n ω := by
  have h1 := review_sur_formula y D xc n ω hS hxx
  have hS' := hS
  rw [hz] at hS' h1
  have h2 := review_sur_formula y D' xc' n ω hS' hxx'
  ext p
  exact congrFun (h1.trans h2.symm) p

/-! ### Question 4.5.8(a): SUR without conditional homoskedasticity -/

/-- Hayashi, Review Question 4.5.8(a), p. 285: without conditional homoskedasticity SUR (FIVE
with common instruments, `sur_eq_five`) is still consistent and asymptotically normal, with the
sandwich variance at `plim Ŵ = (Σ ⊗ E(xᵢxᵢ'))⁻¹` (given a consistent first step); it is efficient
only if `S = Σ ⊗ E(xᵢxᵢ')`. -/
theorem review_4_5_8_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (surZ D xc m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ _ : ι, k, Integrable (fun ω => xc 0 ω p.2 * xc 0 ω q.2) P)
    (hδ : ∀ m, TendstoInMeasure P (surFirst y (surZ D xc) m) atTop (fun _ => δ m))
    (hH : (homoS (meSigma P y (surZ D xc) δ) (meSigmaXX (kk := fun _ => k) P
      (fun _ => xc))).det ≠ 0)
    (hQ : ((meSigmaXZ P (fun _ => xc) (surZ D xc))ᵀ * (homoS (meSigma P y (surZ D xc) δ)
      (meSigmaXX (kk := fun _ => k) P (fun _ => xc)))⁻¹ *
        meSigmaXZ P (fun _ => xc) (surZ D xc)).det ≠ 0) :
    TendstoInMeasure P (surEst y D xc) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (surEst y D xc n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich
        (meSigmaXZ P (fun _ => xc) (surZ D xc)) (homoS (meSigma P y (surZ D xc) δ)
          (meSigmaXX (kk := fun _ => k) P (fun _ => xc)))⁻¹
        (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ))) := by
  rw [sur_eq_five]
  exact review_4_5_2 h h4 h5 hz2 he2 hxx (sur_measurable_first h.meas_y h.meas_z) hδ hH hQ


/-! ### Question 4.5.9: the role of the cross orthogonalities -/

omit [∀ m, DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, Review Question 4.5.9, p. 285 ("It is OLS"): if the only orthogonality conditions are
`E(zᵢₘεᵢₘ) = 0`, each equation is just identified with `xᵢₘ = zᵢₘ`, so every multiple-equation
GMM estimator, in particular the efficient one under conditional homoskedasticity, is
equation-by-equation OLS `S_zz,m⁻¹s_zy,m`. -/
theorem review_4_5_9_b (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω)
    (hzz : ∀ m, (sxz (z m) (z m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (p : Σ m, kk m) :
    meEst y z z W n ω p = mulVecE (sxz (z p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (z p.1) n ω) p.2 :=
  (prop_4_3_a y z z W (fun _ _ _ => 1) n ω hzz hW fun _ => by simp).2.1 p

/-- The population moments of the example of `review_4_5_9_c`: `E(xᵢzᵢₘ')` with `xᵢ = (zᵢ₁, zᵢ₂)`,
`E(zᵢₘzᵢₕ) = δₘₕ`. -/
def rqA9 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = p.1 then 1 else 0

/-- Hayashi, Review Question 4.5.9, p. 285 ("Not necessarily"): with `E(zᵢₘεᵢₘ) = 0` but the
cross moment `E(zᵢ₁εᵢ₂) = 1`, the SUR moments `E(xᵢεᵢₘ)` are `g₀ ≠ 0`, and with
`Σ⁻¹ = [2 1; 1 2]` the probability limit of SUR is `δ + (A'WA)⁻¹A'Wg₀` (`lgmm_bias`) whose first
entry is `δ₁ + 1/2`: SUR is inconsistent. -/
theorem review_4_5_9_c :
    let g₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2) :=
      WithLp.toLp 2 fun p => if p = ⟨1, 0⟩ then 1 else 0
    let W₀ := exKron !![(2 : ℝ), 1; 1, 2] (1 : Matrix (Fin 2) (Fin 2) ℝ)
    g₀ ⟨0, 0⟩ = 0 ∧ g₀ ⟨1, 1⟩ = 0 ∧
      mulVecE ((rqA9ᵀ * W₀ * rqA9)⁻¹ * rqA9ᵀ * W₀) g₀ ⟨0, 0⟩ = 1 / 2 := by
  intro g₀ W₀
  have hQ : rqA9ᵀ * W₀ * rqA9 = (2 : ℝ) • 1 := by
    ext ⟨m, a⟩ ⟨h, b⟩
    fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
      simp [W₀, rqA9, exKron, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  refine ⟨by simp [g₀], by simp [g₀], ?_⟩
  rw [hQ, homo_inv_smul two_ne_zero, inv_one]
  simp [mulVecE, g₀, W₀, rqA9, exKron, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_sigma, Fin.sum_univ_two]

/-! ### Questions 4.6.2–4.6.3 -/

omit mΩ in
/-- Hayashi, Review Question 4.6.2, p. 294 (the hint): the sampling error of the random-effects
estimator, `δ̂_RE − δ = [∑ₘ∑ₕ σ̂ᵐʰS_{zₘzₕ}]⁻¹∑ₘ∑ₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘεᵢₕ`. It vanishes in the limit
only if the cross moments `E(zᵢₘεᵢₕ)` (`m ≠ h`) are zero or offset (`review_4_6_2_b`). -/
theorem review_4_6_2_a {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (hS : (Sh n ω).det ≠ 0) (hxx : (sxx xc n ω).det ≠ 0)
    (hQ : (∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (surZ (ll := fun _ => l) D xc m)
      (surZ (ll := fun _ => l) D xc h) n ω).det ≠ 0) :
    reEst y D xc Sh n ω - δ = mulVecE (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
      sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h • gbarG (y h) (surZ (ll := fun _ => l) D xc h)
        (surZ (ll := fun _ => l) D xc m) δ n ω) := by
  set z := surZ (ll := fun _ => l) D xc
  set A := (Sh n ω)⁻¹
  set Q := ∑ m, ∑ h, A m h • sxz (z m) (z h) n ω
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have e1 : WithLp.toLp 2 (∑ m, ∑ h, A m h • (sxy (y h) (z m) n ω).ofLp) =
      mulVecE Q δ + ∑ m, ∑ h, A m h • gbarG (y h) (z h) (z m) δ n ω := by
    have e : ∀ m h, sxy (y h) (z m) n ω =
        mulVecE (sxz (z m) (z h) n ω) δ + gbarG (y h) (z h) (z m) δ n ω :=
      fun m h => eq_3_4_9 _ _ _ _ _ _
    ext p
    simp only [e, smul_add, Finset.sum_add_distrib, PiLp.add_apply, WithLp.ofLp_add,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVecE, Q, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    symm
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => Finset.sum_comm)
  rw [reEst_eq y D xc Sh n ω hS hxx]
  change mulVecE Q⁻¹ (WithLp.toLp 2 (∑ m, ∑ h, A m h • (sxy (y h) (z m) n ω).ofLp)) - δ = _
  rw [e1]
  ext p
  simp only [mulVecE, PiLp.sub_apply, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hQu, Matrix.one_mulVec, Pi.add_apply]
  ring

/-- Hayashi, Review Question 4.6.2, p. 294 ("Not necessarily"): with `L = 1`, `M = 2`,
`Σ⁻¹ = [2 1; 1 2]`, `E(zᵢₘzᵢₕ) = δₘₕ` and `E(zᵢₘεᵢₕ)` zero except the cross moment
`E(zᵢ₁εᵢ₂) = 1`, the limit `[∑σᵐʰE(zᵢₘzᵢₕ)]⁻¹∑σᵐʰE(zᵢₘεᵢₕ)` of the sampling error is `1/4 ≠ 0`
although every `E(zᵢₘεᵢₘ) = 0`. -/
theorem review_4_6_2_b :
    let Si : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Ezε : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    (∀ m, Ezε m m = 0) ∧
      (∑ m, ∑ h, Si m h * (1 : Matrix (Fin 2) (Fin 2) ℝ) m h)⁻¹ *
        (∑ m, ∑ h, Si m h * Ezε m h) = 1 / 4 := by
  intro Si Ezε
  refine ⟨fun m => by fin_cases m <;> simp [Ezε], ?_⟩
  simp [Si, Ezε, Fin.sum_univ_two, Matrix.one_apply]
  norm_num

/-- `diag(1, 2)⁻¹ = diag(1, 1/2)`. -/
theorem rq_inv_diag : (Matrix.diagonal ![(1 : ℝ), 2])⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

/-- `[1 1/2; 1/2 2]⁻¹ = [8/7 −2/7; −2/7 4/7]`. -/
theorem rq_inv_sigma : (!![(1 : ℝ), 1 / 2; 1 / 2, 2])⁻¹ = !![8 / 7, -2 / 7; -2 / 7, 4 / 7] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hayashi, Review Question 4.6.3, p. 294 ("No", "No"): the efficient GMM estimator exploiting
only `E(zᵢₘεᵢₘ) = 0` (`xᵢₘ = zᵢₘ`, `Ŝ` with blocks `σ̂ₘₕS_{zₘzₕ}`) is neither pooled OLS nor
random effects. With `L = 1`, `M = 2`, `S_{zₘzₕ} = δₘₕ`, `Σ̂ = [1 1/2; 1/2 2]`
(so `Ŝ = diag(1, 2)`), `s_{z₁y₁} = 1`,
`s_{z₂y₂} = 0`, `s_{z₁y₂} = 2`, `s_{z₂y₁} = 0`: efficient GMM `= 2/3`, pooled
OLS `= 1/2` and random effects (4.6.8) `= 1/3`. -/
theorem review_4_6_3 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Szy : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 0]
    let Si := (!![(1 : ℝ), 1 / 2; 1 / 2, 2])⁻¹
    gmmCoef A (Matrix.diagonal ![(1 : ℝ), 2])⁻¹ b 0 = 2 / 3 ∧ gmmCoef A 1 b 0 = 1 / 2 ∧
      (∑ m, ∑ h, Si m h * (1 : Matrix (Fin 2) (Fin 2) ℝ) m h)⁻¹ *
        (∑ m, ∑ h, Si m h * Szy m h) = 1 / 3 := by
  intro A b Szy Si
  have h1 : Aᵀ * Matrix.diagonal ![(1 : ℝ), 1 / 2] * A = (3 / 2 : ℝ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have h2 : Aᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [rq_inv_diag, gmmCoef, h1, homo_inv_smul (by norm_num), inv_one]
    simp [mulVecE, A, b, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal]
  · rw [gmmCoef, h2, homo_inv_smul two_ne_zero, inv_one]
    simp [mulVecE, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Si, rq_inv_sigma]
    simp [Szy, Fin.sum_univ_two, Matrix.one_apply]
    norm_num

end Hayashi.MultipleEquationGMM
