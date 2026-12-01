/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.SingleVsMultiple

/-!
# Conditional homoskedasticity and the FIVE estimator

Hayashi, *Econometrics* (2000), §4.5, pp. 274–276.

* (4.5.1)–(4.5.2): under Assumption 4.7 the `(m, h)` block of `S` is `σₘₕE(xᵢₘxᵢₕ')`
  (`eq_4_5_1`, `eq_4_5_2`), with `σₘₕ = E(εᵢₘεᵢₕ)` (`homo_sigma_eq`).
* p. 275, "since by Assumption 4.5 `S` is finite, this decomposition implies that `E(xᵢₘxᵢₕ')`
  exists and is finite": proved (`homo_x_memLp`, `homo_xx_integrable`), with `σₘₘ > 0`
  (`homo_sigma_pos`) and `E(xᵢₘxᵢₘ')` positive definite (`homo_sigmaXX_posDef`).
* (4.5.3)–(4.5.4): the FIVE estimate of `S` (`fiveShat`, from `σ̂ₘₕ`, `meSigmaHat`) and the FIVE
  estimator `δ̂_FIVE = δ̂(Ŝ⁻¹)` (`fiveEst`).
* **Proposition 4.4** (a)–(d) (`prop_4_4_a`–`prop_4_4_d`), with the usual first step, the
  equation-by-equation 2SLS estimator, consistent (`five_tsls_consistent`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Definitions -/

/-- Hayashi, (4.5.6), p. 277: `Σ = E(εᵢεᵢ')`, the `M × M` matrix of the `σₘₕ = E(εᵢₘεᵢₕ)`. -/
noncomputable def meSigma (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Matrix ι ι ℝ :=
  Matrix.of fun m h => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω ∂P

/-- Hayashi, (4.5.4) and (4.5.7), pp. 275–277: `Σ̂`, the matrix of
`σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ` with `ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ`. -/
noncomputable def meSigmaHat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun m h => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω))

/-- The sample cross moments `(1/n)Σᵢ xᵢₘxᵢₕ'` of the instruments, as a partitioned matrix. -/
noncomputable def meSxx (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x p.1 t ω p.2 * x q.1 t ω q.2

/-- The population cross moments `E(xᵢₘxᵢₕ')` of the instruments, as a partitioned matrix. -/
noncomputable def meSigmaXX (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => ∫ ω, x p.1 0 ω p.2 * x q.1 0 ω q.2 ∂P

/-- Hayashi, (4.5.2), p. 275: the matrix whose `(m, h)` block is `σₘₕE(xᵢₘxᵢₕ')`. -/
noncomputable def homoS (σ : Matrix ι ι ℝ) (X : Matrix (Σ m, kk m) (Σ m, kk m) ℝ) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => σ p.1 q.1 * X p q

/-- Hayashi, (4.5.3), p. 275: the FIVE estimate of `S`, whose `(m, h)` block is
`σ̂ₘₕ·(1/n)Σᵢ xᵢₘxᵢₕ'`. -/
noncomputable def fiveShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  homoS (meSigmaHat y z δhat n ω) (meSxx x n ω)

/-- Hayashi, p. 276: the FIVE estimator `δ̂_FIVE = δ̂(Ŝ⁻¹)` with `Ŝ` of (4.5.3). -/
noncomputable def fiveEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  meEst y z x (fun n ω => (fiveShat y z x δhat n ω)⁻¹) n ω

/-! ### (4.5.1)–(4.5.2) -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumption 4.7, `E(εᵢₘεᵢₕ) = σₘₕ` by the law of total expectations,
i.e. `Σ = (σₘₕ)`. -/
theorem homo_sigma_eq {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h47 : Assumption47 P y z x δ σ) :
    meSigma P y z δ = σ := by
  ext m h
  have hm : MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω)) inferInstance ≤ mΩ :=
    ((hx m 0).prodMk (hx h 0)).comap_le
  simp only [meSigma, Matrix.of_apply]
  rw [← integral_condExp hm, integral_congr_ae (h47 m h 0).2]
  simp

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.1)**, p. 275: under Assumptions 4.5 (`E(gᵢgᵢ')` finite) and 4.7,
`E(εᵢₘεᵢₕxᵢₘₐxᵢₕᵦ) = σₘₕE(xᵢₘₐxᵢₕᵦ)` — by the law of total expectations, linearity of conditional
expectations and conditional homoskedasticity. -/
theorem eq_4_5_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (hg2 : MemLp (meG y z x δ 0) 2 P)
    (h47 : Assumption47 P y z x δ σ) (p q : Σ m, kk m) :
    meSmat P y z x δ p q = σ p.1 q.1 * ∫ ω, x p.1 0 ω p.2 * x q.1 0 ω q.2 ∂P := by
  obtain ⟨m, a⟩ := p
  obtain ⟨h, b⟩ := q
  have hm : MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω)) inferInstance ≤ mΩ :=
    ((hx m 0).prodMk (hx h 0)).comap_le
  have hc := comap_measurable (m := (inferInstance : MeasurableSpace
    (EuclideanSpace ℝ (kk m) × EuclideanSpace ℝ (kk h)))) (fun ω => (x m 0 ω, x h 0 ω))
  have hab : StronglyMeasurable[MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω))
      inferInstance] fun ω => x m 0 ω a * x h 0 ω b :=
    (((covstat_measurable_coord a).comp hc.fst).mul
      ((covstat_measurable_coord b).comp hc.snd)).stronglyMeasurable
  have he : (fun ω => meG y z x δ 0 ω ⟨m, a⟩ * meG y z x δ 0 ω ⟨h, b⟩) =
      (fun ω => x m 0 ω a * x h 0 ω b) *
        fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω := by
    funext ω
    simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x m 0 ω a * x h 0 ω b) *
      fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 _).integrable_mul (lln_memLp_two_coord hg2 _)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod (h47 m h 0).1
  simp only [meSmat, Matrix.of_apply]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(h47 m h 0).2] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.2)**, p. 275: under Assumptions 4.5 and 4.7, `S` is the matrix whose
`(m, h)` block is `σₘₕE(xᵢₘxᵢₕ')`. -/
theorem eq_4_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (hg2 : MemLp (meG y z x δ 0) 2 P)
    (h47 : Assumption47 P y z x δ σ) : meSmat P y z x δ = homoS σ (meSigmaXX P x) := by
  ext p q
  rw [eq_4_5_1 hx hg2 h47 p q]
  rfl

/-! ### Moments implied by Assumptions 4.5 and 4.7 -/

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7, `σₘₘ E(xᵢₘₐ²) > 0` for every instrument
(the diagonal of the positive definite `S`), so `σₘₘ > 0` whenever equation `m` has an
instrument. -/
theorem homo_diag_pos {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) (a : kk m) :
    0 < σ m m * ∫ ω, x m 0 ω a * x m 0 ω a ∂P := by
  have h := (me_smat_posDef h5).diag_pos (i := ⟨m, a⟩)
  rwa [eq_4_5_1 hx h5.g_sq h47] at h

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: `σₘₘ = E(εᵢₘ²) > 0` for an equation with at least one instrument. -/
theorem homo_sigma_pos {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) (a : kk m) : 0 < σ m m := by
  have h := homo_diag_pos hx h5 h47 m a
  have hσ : 0 ≤ σ m m := by
    rw [← homo_sigma_eq hx h47]
    exact integral_nonneg fun ω => mul_self_nonneg _
  have hx2 : 0 ≤ ∫ ω, x m 0 ω a * x m 0 ω a ∂P := integral_nonneg fun ω => mul_self_nonneg _
  rcases hσ.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h
    exact absurd h (lt_irrefl 0)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: "since by Assumption 4.5 `S` is finite, this decomposition implies that
`E(xᵢₘxᵢₕ')` exists and is finite": under Assumptions 4.5 and 4.7 every `xᵢₘ` is square
integrable. -/
theorem homo_x_memLp {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) : MemLp (x m 0) 2 P := by
  refine (memLp_piLp_iff).2 fun a => ?_
  have h := homo_diag_pos hx h5 h47 m a
  have hne : (∫ ω, x m 0 ω a * x m 0 ω a ∂P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl 0 h
  have hint : Integrable (fun ω => x m 0 ω a * x m 0 ω a) P := by
    by_contra hn
    exact hne (integral_undef hn)
  have hmeas : AEStronglyMeasurable (fun ω => x m 0 ω a) P :=
    ((covstat_measurable_coord a).comp (hx m 0)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact hint.congr (Eventually.of_forall fun ω => by simp only; ring)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7 every cross moment `E(xᵢₘₐxᵢₕᵦ)` exists. -/
theorem homo_xx_integrable {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (p q : Σ m, kk m) :
    Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P :=
  (lln_memLp_two_coord (homo_x_memLp hx h5 h47 p.1) p.2).integrable_mul
    (lln_memLp_two_coord (homo_x_memLp hx h5 h47 q.1) q.2)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7, `E(xᵢₘxᵢₘ')` is positive definite (the
`(m, m)` block `σₘₘE(xᵢₘxᵢₘ')` of `S` is positive definite). -/
theorem homo_sigmaXX_posDef {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) : (sigmaXX P (x m)).PosDef := by
  by_cases hk : IsEmpty (kk m)
  · exact Matrix.PosDef.of_dotProduct_mulVec_pos
      ((loewner_isHermitian_iff _).2 (ols_sigmaXX_transpose P (x m)))
      fun v hv => absurd (Subsingleton.elim v 0) hv
  · obtain ⟨a⟩ := not_isEmpty_iff.1 hk
    have hσ := homo_sigma_pos hx h5 h47 m a
    have hblk := me_partBlock_posDef (me_smat_posDef h5) m
    have e : partBlock (meSmat P y z x δ) m m = σ m m • sigmaXX P (x m) := by
      ext a b
      simp only [partBlock, eq_4_5_1 hx h5.g_sq h47, sigmaXX, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
    rw [e] at hblk
    have := hblk.smul (inv_pos.2 hσ)
    rwa [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at this

/-! ### Proposition 4.4 -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Under Assumption 4.7 (which presupposes `E(εᵢₘ²)`), each `εᵢₘ` is square integrable. -/
theorem homo_err_memLp {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hy : ∀ m t, Measurable (y m t)) (hz : ∀ m t, Measurable (z m t))
    (h47 : Assumption47 P y z x δ σ) (m : ι) : MemLp (olsErr (y m) (z m) (δ m) 0) 2 P := by
  have hmeas := (setup_measurable_err (hy m) (hz m) (δ m) 0).aestronglyMeasurable (μ := P)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact (h47 m m 0).1.congr (Eventually.of_forall fun ω => by simp only; ring)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.4 (a)** (p. 276): under Assumptions 4.1–4.5 and 4.7 with
`E(zᵢₘzᵢₕ')` finite (footnote 3: needed for `σ̂ₘₕ` to be consistent, Proposition 4.1), and
consistent `δ̂ₘ`, the FIVE estimate (4.5.3) is consistent: `Ŝ →p S`. -/
theorem prop_4_4_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fiveShat y z x δhat) (meSmat P y z x δ) := by
  intro p q
  have hσ := prop_4_1 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2
    (homo_err_memLp h.meas_y h.meas_z h47) hδ p.1 q.1
  have hxm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.2 p.2 * (w q.1).2.2 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.snd)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.snd))
  have hxx := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hxm
    (homo_xx_integrable h.meas_x h5 h47 p q)
  have hprod := cmt_plim_mul hσ hxx
  rw [eq_4_5_1 h.meas_x h5.g_sq h47, ← homo_sigma_eq h.meas_x h47]
  exact hprod

omit [∀ m, Fintype (kk m)] [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The FIVE estimate (4.5.3) is measurable when the first-step `δ̂ₘ` are. -/
theorem five_measurable_Shat [∀ m, Finite (kk m)] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδ : ∀ m n, Measurable (δhat m n))
    (n : ℕ) : Measurable (fiveShat y z x δhat n) := by
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine Measurable.of_eval_matrix _ fun p q => ?_
  simp only [fiveShat, homoS, meSigmaHat, meSxx, Matrix.of_apply]
  have hr : ∀ (j : ι) (t : ℕ), Measurable fun ω => y j t ω - inner ℝ (z j t ω) (δhat j n ω) :=
    fun j t => (hy j t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hz j t).prodMk (hδ j n)))
  exact (measurable_const.mul (Finset.measurable_sum _ fun t _ => (hr p.1 t).mul (hr q.1 t))).mul
    (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      ((covstat_measurable_coord p.2).comp (hx p.1 t)).mul
        ((covstat_measurable_coord q.2).comp (hx q.1 t))))

/-- Hayashi, **Proposition 4.4 (b)** (p. 276): under the hypotheses of (a) with measurable
`δ̂ₘ`, `δ̂_FIVE = δ̂(Ŝ⁻¹)` is consistent and asymptotically normal with
`Avar(δ̂_FIVE) = (Σ_xz'S⁻¹Σ_xz)⁻¹` (4.3.3), and efficient: this is the lower bound of
Proposition 3.5 for every multiple-equation GMM estimator. -/
theorem prop_4_4_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInMeasure P (fiveEst y z x δhat) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fiveEst y z x δhat n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) ∧
    (∀ W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ, W.transpose = W →
      ((meSigmaXZ P x z).transpose * W * meSigmaXZ P x z).det ≠ 0 →
      (sandwich (meSigmaXZ P x z) W (meSmat P y z x δ) -
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹).PosSemidef) :=
  ⟨(eq_4_3_3 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
      (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)).1,
    (eq_4_3_3 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
      (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)).2,
    (mgmm_prop_3_5 x z h4 (me_smat_posDef h5)).1⟩

/-- Hayashi, **Proposition 4.4 (c)** (p. 276): the estimated asymptotic variance (4.3.4),
`(S_xz'Ŝ⁻¹S_xz)⁻¹` with the FIVE `Ŝ`, is consistent for `Avar(δ̂_FIVE)`. -/
theorem prop_4_4_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fun n ω => ((meSxz x z n ω).transpose * (fiveShat y z x δhat n ω)⁻¹ *
      meSxz x z n ω)⁻¹) ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  (eq_4_3_4 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)).2

/-- Hayashi, **Proposition 4.4 (d)** (Sargan's statistic, p. 276): with `Σₘ Kₘ > Σₘ Lₘ`,
`J(δ̂_FIVE, Ŝ⁻¹) = n·gₙ(δ̂_FIVE)'Ŝ⁻¹gₙ(δ̂_FIVE) →d χ²(Σₘ(Kₘ − Lₘ))` (`mgmm_df`). -/
theorem prop_4_4_d {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ m, kk m))
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInDistribution (lgmmJ (meSxz x z) (fiveShat y z x δhat) (fiveShat y z x δhat)
      (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m))) :=
  mgmm_jtest hKL h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
    (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)

/-- Hayashi, p. 276: "usually, the initial estimator `δ̂ₘ` needed to calculate `Ŝ` is the 2SLS
estimator": under Assumptions 4.1–4.5 and 4.7, equation-by-equation 2SLS is measurable and
consistent (Proposition 3.9(a) for each equation, with `E(xᵢₘxᵢₘ')` finite and nonsingular by
`homo_x_memLp` and `homo_sigmaXX_posDef`). -/
theorem five_tsls_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ) (m : ι) :
    (∀ n, Measurable (tsls (y m) (z m) (x m) n)) ∧
      TendstoInMeasure P (tsls (y m) (z m) (x m)) atTop (fun _ => δ m) :=
  ⟨fun n => gset_measurable_gmmEst (h.meas_y m) (h.meas_z m) (h.meas_x m)
      (fun n => setup_measurable_inv.comp (setup_measurable_sxx (h.meas_x m) n)) n,
    (prop_3_9_a (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
      (homo_sigmaXX_posDef h.meas_x h5 h47 m).det_pos.ne').1⟩

end Hayashi.MultipleEquationGMM
