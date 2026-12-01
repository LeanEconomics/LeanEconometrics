/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.ThreeSLS

/-!
# SUR and the multivariate regression

Hayashi, *Econometrics* (2000), §4.5, pp. 279–283, with Review Questions 4.5.5, 4.5.7, 4.5.8(b)
and 4.5.10.

The SUR assumption (4.5.18), `xᵢ = union of (zᵢ₁, …, z_{iM})`, is encoded by regressors that are
linear combinations of the common instruments, `zᵢₘ = Dₘ'xᵢ` (`surZ`); for Review Questions 4.5.5
and 4.5.7 also by `xᵢ` being a measurable function of `(zᵢ₁, …, z_{iM})` and the `Dₘ` having full
column rank (distinct selections).

* The first step is OLS, which is consistent (`sur_ols_consistent`).
* **Proposition 4.6** (a)–(c) (`prop_4_6_a`, `prop_4_6_avar`, `prop_4_6_b`, `prop_4_6_c`), with
  `E(zᵢₘzᵢₕ')` finite implied rather than assumed (p. 281).
* **Multivariate regression** (`zᵢₘ = xᵢ`): SUR, and multiple-equation GMM with any nonsingular
  weighting matrix, is equation-by-equation OLS (`mvr_ols`, Review Question 4.5.8(b)); its
  Sargan statistic is zero (`review_4_5_10`); (4.5.22)–(4.5.23) (`eq_4_5_22`, `eq_4_5_23`).
* SUR versus OLS (p. 282): the equations are "unrelated" iff `σₘₕ = 0` (`sur_unrelated_iff`).
* Review Question 4.5.5 (`review_4_5_5`) and 4.5.7 (`review_4_5_7`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, (4.5.18), p. 279: regressors drawn from the common instruments, `zᵢₘ = Dₘ'xᵢ`. -/
noncomputable def surZ (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) :
    (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m t ω => mulVecE (D m).transpose (xc t ω)

/-- Hayashi, p. 281: the OLS first step of SUR, `δ̂ₘ = S_zz,m⁻¹s_zy,m`. -/
noncomputable def surFirst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m n ω => mulVecE (sxx (z m) n ω)⁻¹ (sxy (y m) (z m) n ω)

/-- Hayashi, Proposition 4.6, p. 281: the SUR estimator, 3SLS (4.5.12) with `Σ̂` from the OLS
residuals. -/
noncomputable def surEst (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) : ℕ → Ω → EuclideanSpace ℝ (Σ m, ll m) :=
  tslsEst y (surZ D xc) xc (surFirst y (surZ D xc))

omit [Fintype ι] [DecidableEq ι] in
/-- The OLS first step is measurable. -/
theorem sur_measurable_first {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (m : ι) (n : ℕ) : Measurable (surFirst y z m n) :=
  setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
    (setup_measurable_sxx (hz m) n)).prodMk (setup_measurable_sxy (hy m) (hz m) n))

/-- Hayashi, p. 281: under Assumptions 4.1–4.5 and 4.7 with `zᵢₘ = Dₘ'xᵢ`, the
equation-by-equation OLS estimator is consistent (it equals 2SLS whenever `S_xx` is nonsingular,
`sur_tsls_ols`, which happens with probability approaching one). -/
theorem sur_ols_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) (m : ι) :
    TendstoInMeasure P (surFirst y (surZ D xc) m) atTop (fun _ => δ m) := by
  have hts := (five_tsls_consistent h h4 h5 h47 m).2
  have hpd := homo_sigmaXX_posDef h.meas_x h5 h47 m
  have hxx := homo3_plim_sxx (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
  have hbad := setup_prob_det_eq_zero hxx hpd.det_pos.ne'
  have hd : TendstoInMeasure P (fun n ω => surFirst y (surZ D xc) m n ω -
      tsls (y m) (surZ D xc m) xc n ω) atTop 0 := by
    refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
    change (sxx xc n ω).det = 0
    by_contra hne
    apply hω
    change surFirst y (surZ D xc) m n ω - tsls (y m) (surZ D xc m) xc n ω = 0
    have e : tsls (y m) (surZ D xc m) xc n ω = surFirst y (surZ D xc) m n ω :=
      sur_tsls_ols (y m) xc (D m) n ω hne
    rw [e, sub_self]
  have hd' : TendstoInMeasure P (fun n ω => surFirst y (surZ D xc) m n ω -
      tsls (y m) (surZ D xc m) xc n ω) atTop (fun _ => 0) := hd
  have := cmt_plim_add hts hd'
  simp only [add_zero, add_sub_cancel] at this
  exact this

omit mΩ in
/-- SUR is the FIVE estimator with common instruments and the OLS first step. -/
theorem sur_eq_five (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) :
    surEst y D xc = fiveEst (kk := fun _ => k) y (surZ D xc) (fun _ => xc)
      (surFirst y (surZ D xc)) :=
  tsls_eq_five y (surZ D xc) xc (surFirst y (surZ D xc))

/-- Hayashi, **Proposition 4.6 (a)** (p. 281): under Assumptions 4.1–4.5 and 4.7 with
`xᵢ` containing the regressors (`zᵢₘ = Dₘ'xᵢ`), the SUR estimator (4.5.12) with `Âₘₕ`, `ĉₘₕ` of
(4.5.13′)–(4.5.14′) and `Σ̂` from the OLS residuals is consistent, asymptotically normal and
efficient. The finiteness of `E(zᵢₘzᵢₕ')` is not assumed (it follows from that of `E(xᵢxᵢ')`). -/
theorem prop_4_6_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    TendstoInMeasure P (surEst y D xc) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (surEst y D xc n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose * W *
        meSigmaXZ P (fun _ => xc) (surZ D xc)).det ≠ 0 →
      (sandwich (meSigmaXZ P (fun _ => xc) (surZ D xc)) W
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ) -
        ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹).PosSemidef) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  rw [sur_eq_five]
  exact prop_4_4_b h h4 h5 h47 hz2 (fun m n => sur_measurable_first h.meas_y h.meas_z m n)
    (sur_ols_consistent h h4 h5 h47)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.6 (a)**, the asymptotic variance (p. 281): `Avar(δ̂_SUR)` is given by
(4.5.15) with `Aₘₕ = E(zᵢₘzᵢₕ')` (4.5.16′): the `(m, h)` block of `Avar(δ̂_SUR)⁻¹` is
`σᵐʰE(zᵢₘzᵢₕ')` (with at least one equation and one instrument). -/
theorem prop_4_6_avar [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) (m h' : ι) :
    partBlock ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
      (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
        meSigmaXZ P (fun _ => xc) (surZ D xc)) m h' =
      σ⁻¹ m h' • sigmaXZ P (surZ D xc m) (surZ D xc h') := by
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x m) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m, a⟩ ⟨m, b⟩
  have e : tslsA P (surZ D xc) xc m h' = sigmaXZ P (surZ D xc m) (surZ D xc h') :=
    (eq_4_5_16' hint hxx D m h').2
  rw [eq_4_5_9 (h.meas_x m) h5.g_sq h47, eq_4_5_15 P _ xc hσ hxx, e]

/-- Hayashi, **Proposition 4.6 (b)** (p. 281): the estimated asymptotic variance (4.5.17) with
`Âₘₕ = (1/n)Σᵢ zᵢₘzᵢₕ'` (4.5.13′) is consistent for `Avar(δ̂_SUR)`; on samples where `Σ̂` and `S_xx`
are nonsingular its inverse has blocks `σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ'`. -/
theorem prop_4_6_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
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
          meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹ ∧
    (∀ n ω, (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0 →
      (sxx xc n ω).det ≠ 0 → ∀ m h',
      partBlock ((meSxz (fun _ => xc) (surZ D xc) n ω).transpose *
        (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
          meSxz (fun _ => xc) (surZ D xc) n ω) m h' =
        (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ m h' •
          sxz (surZ D xc m) (surZ D xc h') n ω) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  have hc := prop_4_4_c h h4 h5 h47 hz2 (sur_ols_consistent h h4 h5 h47)
  rw [five_eq_tslsShat] at hc
  refine ⟨hc, fun n ω h1 h2 m h' => ?_⟩
  have e : tslsAhat (surZ D xc) xc n ω m h' = sxz (surZ D xc m) (surZ D xc h') n ω :=
    eq_4_5_13' xc D n ω h2 m h'
  rw [(eq_4_5_12 y (surZ D xc) xc _ n ω h1 h2 m h').1, e]

/-- Hayashi, **Proposition 4.6 (c)** (Sargan's statistic, p. 281): with `MK > Σₘ Lₘ`,
`J(δ̂_SUR, Ŝ⁻¹) →d χ²(MK − Σₘ Lₘ)`, `Ŝ = Σ̂ ⊗ S_xx` from the OLS residuals. -/
theorem prop_4_6_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    TendstoInDistribution (lgmmJ (meSxz (fun _ => xc) (surZ D xc))
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)))
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc))) (meSxy y (fun _ => xc))) atTop id
      (fun _ => P) (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m))) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  have hd := prop_4_4_d hKL h h4 h5 h47 hz2
    (fun m n => sur_measurable_first h.meas_y h.meas_z m n) (sur_ols_consistent h h4 h5 h47)
  rw [five_eq_tslsShat] at hd
  exact hd

/-! ### Review Questions 4.5.5 and 4.5.7 -/

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Review Question 4.5.7** (identification in SUR, p. 285): under the SUR assumption
with `zᵢₘ = Dₘ'xᵢ`, `Dₘ` of full column rank (`zᵢₘ` a subset of `xᵢ`), Assumptions 4.5 and 4.7
imply Assumption 4.4: `E(xᵢxᵢ')` is nonsingular by the Kronecker decomposition (4.5.9), and
`E(xᵢzᵢₘ') = E(xᵢxᵢ')Dₘ`. -/
theorem review_4_5_7 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ)
    (hD : ∀ m, (D m).rank = Fintype.card (ll m)) :
    Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc) := by
  intro m
  obtain ⟨-, hxx⟩ := tsls_nonsingular hx h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable (fun _ => hx) h5 h47 ⟨m, a⟩ ⟨m, b⟩
  change (sigmaXZ P xc (surZ D xc m)).rank = Fintype.card (ll m)
  have e : sigmaXZ P xc (surZ D xc m) = sigmaXX P xc * D m := (eq_4_5_16' hint hxx D m m).1
  rw [e, loewner_rank_eq_card_iff_injective]
  have hE : Function.Injective (sigmaXX P xc).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hxx))
  have hDi := (loewner_rank_eq_card_iff_injective (D m)).1 (hD m)
  intro u v huv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
  exact hDi (hE huv)

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, **Review Question 4.5.5** (p. 285): under the SUR assumption — the common instruments
are a measurable function of the regressors (`xᵢ = F(zᵢ₁, …, z_{iM})`, "`xᵢ` is the union") and
the regressors are among the instruments (`zᵢₘ = Dₘ'xᵢ`) — Assumption 4.7 becomes
`E(εᵢₘεᵢₕ | zᵢ₁, …, z_{iM}) = σₘₕ`: the two conditioning `σ`-fields coincide. -/
theorem review_4_5_5 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} {F : ((m : ι) → EuclideanSpace ℝ (ll m)) → EuclideanSpace ℝ k}
    (hF : Measurable F) (hunion : ∀ t ω, xc t ω = F (fun m => surZ D xc m t ω)) :
    Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ ↔
      ∀ m h t, Integrable (fun ω => olsErr (y m) (surZ D xc m) (δ m) t ω *
        olsErr (y h) (surZ D xc h) (δ h) t ω) P ∧
      P[fun ω => olsErr (y m) (surZ D xc m) (δ m) t ω * olsErr (y h) (surZ D xc h) (δ h) t ω |
        MeasurableSpace.comap (fun ω => fun m => surZ D xc m t ω) inferInstance] =ᵐ[P]
          fun _ => σ m h := by
  have hσ : ∀ t, MeasurableSpace.comap (fun ω => (xc t ω, xc t ω)) inferInstance =
      MeasurableSpace.comap (fun ω => fun m => surZ D xc m t ω) inferInstance := fun t => by
    have hz : ∀ m, Measurable fun v : EuclideanSpace ℝ k => mulVecE (D m).transpose v :=
      fun m => (slutsky_continuous_mulVecE _).measurable
    apply le_antisymm
    · have e : (fun ω => (xc t ω, xc t ω)) =
          (fun v => (F v, F v)) ∘ fun ω => fun m => surZ D xc m t ω := by
        funext ω
        simp only [Function.comp_apply, ← hunion]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hF.prodMk hF).comap_le
    · have e : (fun ω => fun m => surZ D xc m t ω) =
          (fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k =>
            fun m => mulVecE (D m).transpose p.1) ∘ fun ω => (xc t ω, xc t ω) := by
        funext ω
        rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun m =>
        (hz m).comp measurable_fst).comap_le
  unfold Assumption47
  simp only [hσ]

/-! ### Multivariate regression -/

omit mΩ in
/-- Hayashi, p. 282 and **Review Question 4.5.8(b)**: in the multivariate regression
(`zᵢₘ = xᵢ` for all `m`, so each equation is just identified), the multiple-equation GMM
estimator with any nonsingular weighting matrix — SUR in particular, with or without
conditional homoskedasticity — is equation-by-equation OLS: its `m`-th block is
`S_xx⁻¹s_xy,m` (when `S_xx` is nonsingular). -/
theorem mvr_ols (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (W : ℕ → Ω → Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (m : ι) (a : k) :
    meEst (kk := fun _ => k) (ll := fun _ => k) y (fun _ => xc) (fun _ => xc) W n ω ⟨m, a⟩ =
      mulVecE (sxx xc n ω)⁻¹ (sxy (y m) xc n ω) a := by
  have h := (prop_4_3_a (kk := fun _ => k) y (fun _ => xc) (fun _ => xc) W
    (fun _ n ω => (sxx xc n ω)⁻¹) n ω (fun _ => hxx) hW
    (fun _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hxx)).ne_zero)).2.1 ⟨m, a⟩
  exact h

omit mΩ in
/-- Hayashi, **Review Question 4.5.10** (p. 286): Sargan's statistic for the multivariate
regression model is zero (on every sample where `S_xx` and `Ŝ` are nonsingular), as for any
just-identified system. -/
theorem review_4_5_10 (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) (hS : (Shat n ω).det ≠ 0) :
    lgmmJ (meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc)) Shat Shat
      (meSxy y (fun _ => xc)) n ω = 0 := by
  have hA := me_blockDiag_det_ne_zero (ι := ι) (kk := fun _ => k)
    (fun _ => sxz xc xc n ω) fun _ => hxx
  have hW : ((Shat n ω)⁻¹).det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
  exact galg_just_identified_J _ _ _ hA hW _

/-- The algebra of (4.5.22)–(4.5.23): with `Σ_xz = I ⊗ E` (block diagonal with blocks `E`,
symmetric and nonsingular) and `S = Σ ⊗ E`, `(Σ_xz'S⁻¹Σ_xz)⁻¹ = Σ ⊗ E⁻¹`. -/
theorem mvr_avar_alg {Sg : Matrix ι ι ℝ} {E : Matrix k k ℝ} (hS : Sg.det ≠ 0) (hE : E.det ≠ 0)
    (hEt : E.transpose = E) :
    ((blockDiagonal' fun _ : ι => E).transpose * (kronS Sg E)⁻¹ *
      blockDiagonal' fun _ : ι => E)⁻¹ = kronS Sg E⁻¹ := by
  have hT : (blockDiagonal' fun _ : ι => E).transpose = kronS 1 E := by
    rw [blockDiagonal'_transpose, hEt, kronS_one_left]
  have hEu := isUnit_iff_ne_zero.2 hE
  rw [hT, ← kronS_one_left, kronS_inv hS hE, kronS_mul, kronS_mul, Matrix.one_mul,
    Matrix.mul_one, mul_nonsing_inv _ hEu, Matrix.one_mul,
    kronS_inv (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero hE,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]

/-- Hayashi, **(4.5.22)**, p. 282: for the multivariate regression under Assumptions 4.5 and
4.7, `Avar(δ̂) = Σ ⊗ [E(xᵢxᵢ')]⁻¹`. -/
theorem eq_4_5_22 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : ι → EuclideanSpace ℝ k}
    {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc)
      δ σ) :
    ((meSigmaXZ P (fun _ => xc) (fun _ => xc)).transpose *
      (meSmat (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc) δ)⁻¹ *
        meSigmaXZ P (fun _ => xc) (fun _ => xc))⁻¹ = kronS σ (sigmaXX P xc)⁻¹ := by
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular hx h5 h47
  rw [eq_4_5_9 hx h5.g_sq h47]
  exact mvr_avar_alg hσ hxx (ols_sigmaXX_transpose P xc)

omit mΩ in
/-- Hayashi, **(4.5.23)**, p. 282: for the multivariate regression, the estimated asymptotic
variance is `Σ̂ ⊗ ((1/n)Σᵢ xᵢxᵢ')⁻¹` (when `Σ̂` and `S_xx` are nonsingular). -/
theorem eq_4_5_23 (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : ι → ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (h1 : (meSigmaHat (ll := fun _ => k) y (fun _ => xc) δhat n ω).det ≠ 0)
    (h2 : (sxx xc n ω).det ≠ 0) :
    ((meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc) n ω).transpose *
      (tslsShat (ll := fun _ => k) y (fun _ => xc) xc δhat n ω)⁻¹ *
        meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc) n ω)⁻¹ =
      kronS (meSigmaHat (ll := fun _ => k) y (fun _ => xc) δhat n ω) (sxx xc n ω)⁻¹ :=
  mvr_avar_alg h1 h2 (sur_sxx_transpose xc n ω)

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, p. 282, SUR versus OLS (b): with common instruments and `E(xᵢxᵢ') ≠ 0`, the
equations are "unrelated" in the sense of (4.4.3), `σₘₕE(xᵢxᵢ') = 0` for all `m ≠ h` (the
off-diagonal blocks of `S = Σ ⊗ E(xᵢxᵢ')`), if and only if `σₘₕ = 0` for all `m ≠ h`. -/
theorem sur_unrelated_iff (σ : Matrix ι ι ℝ) {E : Matrix k k ℝ} (hE : E ≠ 0) :
    (∀ m h, m ≠ h → partBlock (kronS σ E) m h = 0) ↔ ∀ m h, m ≠ h → σ m h = 0 := by
  simp only [kronS_partBlock, smul_eq_zero, hE, or_false]

end Hayashi.MultipleEquationGMM
