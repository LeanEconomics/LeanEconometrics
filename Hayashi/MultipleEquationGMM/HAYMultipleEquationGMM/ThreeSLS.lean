/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.FIVE
import EMFMatrixAlgebra.Kronecker

/-!
# 3SLS, SUR and the multivariate regression

Hayashi, *Econometrics* (2000), §4.5, pp. 276–283.

With a common set of `K` instruments `xᵢₘ = xᵢ`, the stacked moment index `Σ m, Kₘ` is
`Σ (_ : ι), k`; a Kronecker product `Σ ⊗ B` is the partitioned matrix with `(m, h)` block
`σₘₕB` (`kronS`, equal to Mathlib's `Σ ⊗ₖ B` after the reindexing `Σ (_ : ι), k ≃ ι × k`,
`kronS_reindex`, the content of Hayashi's (A.11)–(A.15)).

* **3SLS**: (4.5.8) `gᵢ = εᵢ ⊗ xᵢ` (`eq_4_5_8`); (4.5.9) `S = Σ ⊗ E(xᵢxᵢ')`, with `Σ` and
  `E(xᵢxᵢ')` nonsingular (`eq_4_5_9`, `tsls_nonsingular`); (4.5.10) `Ŝ = Σ̂ ⊗ S_xx` is the FIVE
  `Ŝ` (`eq_4_5_10`) and `Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`; (4.5.11) `Ŵₘₕ = σ̂ᵐʰS_xx⁻¹` (`eq_4_5_11`);
  (4.5.12)–(4.5.14) the 3SLS normal equations with `Âₘₕ` and `ĉₘₕ` (`eq_4_5_12`);
  (4.5.15)–(4.5.17) `Avar(δ̂_3SLS)` with `Aₘₕ` (`eq_4_5_15`); **Proposition 4.5** (a)–(c)
  (`prop_4_5_a`–`prop_4_5_c`), with the first step 2SLS.
* **SUR** (`xᵢ` the union of the `zᵢₘ`, encoded as `zᵢₘ = Dₘ'xᵢ`): the "disappearance of `x`"
  (4.5.13′), (4.5.14′), (4.5.16′) (`eq_4_5_13'`, `eq_4_5_14'`, `eq_4_5_16'`); 2SLS is OLS
  (`sur_tsls_ols`); `E(zᵢₘzᵢₕ')` finite is implied (`sur_z_memLp`); **Proposition 4.6** (a)–(c)
  (`prop_4_6_a`–`prop_4_6_c`) with the first step OLS.
* **Multivariate regression** (`zᵢₘ = xᵢ`): SUR, and multiple-equation GMM with any weighting
  matrix, is equation-by-equation OLS (`mvr_ols`); (4.5.22)–(4.5.23)
  `Avar(δ̂) = Σ ⊗ E(xᵢxᵢ')⁻¹` (`eq_4_5_22`, `eq_4_5_23`); and, for SUR versus OLS, the equations
  are "unrelated" iff `σₘₕ = 0` (`sur_unrelated_iff`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators
open scoped Kronecker

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Kronecker products in partitioned form -/

/-- Hayashi, (A.11), as used in (4.5.9): `Σ ⊗ B` as the partitioned matrix with `(m, h)` block
`σₘₕB`. -/
def kronS (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ :=
  Matrix.of fun p q => Sg p.1 q.1 * B p.2 q.2

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- `kronS Σ B` is Mathlib's Kronecker product `Σ ⊗ₖ B` after reindexing `Σ (_ : ι), k ≃ ι × k`. -/
theorem kronS_reindex (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    reindex (Equiv.sigmaEquivProd ι k) (Equiv.sigmaEquivProd ι k) (kronS Sg B) = Sg ⊗ₖ B := by
  ext ⟨m, a⟩ ⟨h, b⟩
  simp [kronS]

omit [DecidableEq ι] [DecidableEq k] in
/-- Hayashi, (A.13): `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`, in partitioned form. -/
theorem kronS_mul (A C : Matrix ι ι ℝ) (B D : Matrix k k ℝ) :
    kronS A B * kronS C D = kronS (A * C) (B * D) := by
  ext p q
  simp only [kronS, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype ι] [Fintype k] in
/-- `I ⊗ I = I` in partitioned form. -/
theorem kronS_one : kronS (1 : Matrix ι ι ℝ) (1 : Matrix k k ℝ) = 1 := by
  ext ⟨m, a⟩ ⟨h, b⟩
  simp only [kronS, Matrix.of_apply, Matrix.one_apply]
  by_cases hmh : m = h
  · subst hmh
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hmh]

/-- Hayashi, (A.15) (Theorem A.7.7): `(Σ ⊗ B)⁻¹ = Σ⁻¹ ⊗ B⁻¹` for nonsingular `Σ`, `B`. -/
theorem kronS_inv {Sg : Matrix ι ι ℝ} {B : Matrix k k ℝ} (hS : Sg.det ≠ 0) (hB : B.det ≠ 0) :
    (kronS Sg B)⁻¹ = kronS Sg⁻¹ B⁻¹ := by
  apply inv_eq_right_inv
  rw [kronS_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB), kronS_one]

/-- Hayashi, (A.14) (Theorem A.7.6): `det(Σ ⊗ B) = (det Σ)^K (det B)^M`. -/
theorem kronS_det (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (kronS Sg B).det = Sg.det ^ Fintype.card k * B.det ^ Fintype.card ι := by
  rw [← det_reindex_self (Equiv.sigmaEquivProd ι k), kronS_reindex, theorem_A_7_6]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, (4.5.11) in matrix form: the `(m, h)` block of `Σ ⊗ B` is `σₘₕB`. -/
theorem kronS_partBlock (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) (m h : ι) :
    partBlock (kronS Sg B) m h = Sg m h • B := by
  ext a b
  simp [partBlock, kronS]

omit [Fintype ι] [Fintype k] [DecidableEq k] in
/-- `I_M ⊗ B` is block diagonal with all blocks `B`. -/
theorem kronS_one_left (B : Matrix k k ℝ) :
    kronS (1 : Matrix ι ι ℝ) B = blockDiagonal' fun _ => B := by
  ext ⟨m, a⟩ ⟨h, b⟩
  by_cases hmh : m = h
  · subst hmh
    simp [kronS]
  · simp [kronS, Matrix.one_apply, hmh, blockDiagonal'_apply_ne _ _ _ hmh]

/-! ### 3SLS (common instruments) -/

omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [Fintype k] [DecidableEq k] in
/-- Hayashi, **(4.5.8)**, p. 277: with common instruments `xᵢₘ = xᵢ`, `gᵢ = εᵢ ⊗ xᵢ`: the
`(m, a)` entry of `gᵢ` is `εᵢₘxᵢₐ`. -/
theorem eq_4_5_8 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) (t : ℕ) (ω : Ω)
    (m : ι) (a : k) :
    meG (kk := fun _ => k) y z (fun _ => xc) δ t ω ⟨m, a⟩ =
      olsErr (y m) (z m) (δ m) t ω * xc t ω a := by
  rw [me_G_apply]
  simp [gmmG]

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, **(4.5.9)**, p. 277: with common instruments, under Assumptions 4.5 and 4.7,
`S = Σ ⊗ E(xᵢxᵢ')`. -/
theorem eq_4_5_9 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (hg2 : MemLp (meG (kk := fun _ => k) y z (fun _ => xc) δ 0) 2 P)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ) :
    meSmat (kk := fun _ => k) P y z (fun _ => xc) δ = kronS σ (sigmaXX P xc) := by
  ext p q
  rw [eq_4_5_1 (fun _ => hx) hg2 h47]
  rfl

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 277: the Kronecker decomposition (4.5.9) and the nonsingularity of `S`
(Assumption 4.5) imply that both `Σ` and `E(xᵢxᵢ')` are nonsingular (with at least one equation
and one instrument). -/
theorem tsls_nonsingular [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ) :
    σ.det ≠ 0 ∧ (sigmaXX P xc).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_4_5_9 hx h5.g_sq h47, kronS_det] at h
  exact ⟨fun h0 => h (by rw [h0, zero_pow Fintype.card_ne_zero, zero_mul]),
    fun h0 => h (by rw [h0, zero_pow Fintype.card_ne_zero, mul_zero])⟩

/-- Hayashi, (4.5.10), p. 277: the 3SLS estimate `Ŝ = Σ̂ ⊗ (1/n)Σᵢ xᵢxᵢ'`. -/
noncomputable def tslsShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ :=
  kronS (meSigmaHat y z δhat n ω) (sxx xc n ω)

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.10)**, p. 277: with common instruments the FIVE estimate (4.5.3) is
`Ŝ = Σ̂ ⊗ S_xx`, and `Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹` when `Σ̂` and `S_xx` are nonsingular. -/
theorem eq_4_5_10 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) :
    fiveShat (kk := fun _ => k) y z (fun _ => xc) δhat n ω = tslsShat y z xc δhat n ω ∧
    ((meSigmaHat y z δhat n ω).det ≠ 0 → (sxx xc n ω).det ≠ 0 →
      (tslsShat y z xc δhat n ω)⁻¹ = kronS (meSigmaHat y z δhat n ω)⁻¹ (sxx xc n ω)⁻¹) := by
  refine ⟨?_, fun h1 h2 => kronS_inv h1 h2⟩
  ext p q
  simp [fiveShat, homoS, tslsShat, kronS, meSxx, setup_sxx_apply]

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.11)**, p. 278: `Ŵₘₕ` (the `(m, h)` block of `Ŵ = Ŝ⁻¹`) is
`σ̂ᵐʰ·((1/n)Σᵢ xᵢxᵢ')⁻¹`, `σ̂ᵐʰ` the `(m, h)` element of `Σ̂⁻¹`. -/
theorem eq_4_5_11 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (h1 : (meSigmaHat y z δhat n ω).det ≠ 0) (h2 : (sxx xc n ω).det ≠ 0)
    (m h : ι) :
    partBlock (tslsShat y z xc δhat n ω)⁻¹ m h =
      (meSigmaHat y z δhat n ω)⁻¹ m h • (sxx xc n ω)⁻¹ := by
  rw [(eq_4_5_10 y z xc δhat n ω).2 h1 h2, kronS_partBlock]

/-- Hayashi, (4.5.13), p. 278: `Âₘₕ = ((1/n)Σᵢ zᵢₘxᵢ')((1/n)Σᵢ xᵢxᵢ')⁻¹((1/n)Σᵢ xᵢzᵢₕ')`. -/
noncomputable def tslsAhat (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m h : ι) : Matrix (ll m) (ll h) ℝ :=
  (sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹ * sxz xc (z h) n ω

/-- Hayashi, (4.5.14), p. 278: `ĉₘₕ = ((1/n)Σᵢ zᵢₘxᵢ')((1/n)Σᵢ xᵢxᵢ')⁻¹((1/n)Σᵢ xᵢyᵢₕ)`. -/
noncomputable def tslsChat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m h : ι) : ll m → ℝ :=
  ((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ (sxy (y h) xc n ω).ofLp

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.12)–(4.5.14)** and (4.5.17), p. 278: with `Ŵ = Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`, the
`(m, h)` block of `S_xz'ŴS_xz` (the inverse of the estimated `Avar`, (4.5.17)) is `σ̂ᵐʰÂₘₕ` and
the `m`-th block of `S_xz'Ŵs_xy` is `Σₕ σ̂ᵐʰĉₘₕ`; the 3SLS estimator solves the normal equations
`(S_xz'ŴS_xz)δ̂_3SLS = S_xz'Ŵs_xy` (when `S_xz'ŴS_xz` is nonsingular), i.e. (4.5.12). -/
theorem eq_4_5_12 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (h1 : (meSigmaHat y z δhat n ω).det ≠ 0) (h2 : (sxx xc n ω).det ≠ 0)
    (m h : ι) :
    partBlock ((meSxz (fun _ => xc) z n ω).transpose * (tslsShat y z xc δhat n ω)⁻¹ *
      meSxz (fun _ => xc) z n ω) m h = (meSigmaHat y z δhat n ω)⁻¹ m h • tslsAhat z xc n ω m h ∧
    partVec (((meSxz (fun _ => xc) z n ω).transpose * (tslsShat y z xc δhat n ω)⁻¹) *ᵥ
      (meSxy y (fun _ => xc) n ω).ofLp) m =
      ∑ h, (meSigmaHat y z δhat n ω)⁻¹ m h • tslsChat y z xc n ω m h := by
  obtain ⟨e1, e2⟩ := eq_4_2_6 y z (fun _ => xc) (tslsShat y z xc δhat n ω)⁻¹ n ω m h
  refine ⟨?_, ?_⟩
  · rw [e1, eq_4_5_11 y z xc δhat n ω h1 h2, tslsAhat, Matrix.mul_smul, Matrix.smul_mul]
  · rw [e2]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [eq_4_5_11 y z xc δhat n ω h1 h2, tslsChat, Matrix.mul_smul, Matrix.smul_mulVec]

/-- Hayashi, (4.5.16), p. 278: `Aₘₕ = E(zᵢₘxᵢ')[E(xᵢxᵢ')]⁻¹E(xᵢzᵢₕ')`. -/
noncomputable def tslsA (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (m h : ι) : Matrix (ll m) (ll h) ℝ :=
  (sigmaXZ P xc (z m)).transpose * (sigmaXX P xc)⁻¹ * sigmaXZ P xc (z h)

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.15)–(4.5.16)**, p. 278: with `S = Σ ⊗ E(xᵢxᵢ')` (`Σ`, `E(xᵢxᵢ')`
nonsingular), the `(m, h)` block of `Σ_xz'S⁻¹Σ_xz` — the inverse of `Avar(δ̂_3SLS)` — is
`σᵐʰAₘₕ`. -/
theorem eq_4_5_15 (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) {σ : Matrix ι ι ℝ} (hσ : σ.det ≠ 0)
    (hxx : (sigmaXX P xc).det ≠ 0) (m h : ι) :
    partBlock ((meSigmaXZ P (fun _ => xc) z).transpose * (kronS σ (sigmaXX P xc))⁻¹ *
      meSigmaXZ P (fun _ => xc) z) m h = σ⁻¹ m h • tslsA P z xc m h := by
  have hT : (meSigmaXZ P (fun _ => xc) z).transpose =
      blockDiagonal' fun m => (sigmaXZ P xc (z m)).transpose := blockDiagonal'_transpose _
  rw [hT, meSigmaXZ, part_block_diag_mul_diag, kronS_inv hσ hxx, kronS_partBlock, tslsA,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Hayashi, Proposition 4.5, p. 279: the 3SLS estimator, `δ̂(Ŝ⁻¹)` with `Ŝ = Σ̂ ⊗ S_xx`
computed from first-step residuals `δ̂ₘ`. -/
noncomputable def tslsEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, ll m) :=
  meEst (kk := fun _ => k) y z (fun _ => xc) (fun n ω => (tslsShat y z xc δhat n ω)⁻¹) n ω

/-- Equation-by-equation 2SLS with the common instruments, the first step of 3SLS. -/
noncomputable def tslsFirst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m => tsls (y m) (z m) xc

omit mΩ [(m : ι) → DecidableEq (ll m)] [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- The FIVE and 3SLS estimates of `S` coincide with common instruments (as functions). -/
theorem five_eq_tslsShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    fiveShat (kk := fun _ => k) y z (fun _ => xc) δhat = tslsShat y z xc δhat := by
  funext n ω
  ext p q
  simp [fiveShat, homoS, tslsShat, kronS, meSxx, setup_sxx_apply]

omit mΩ in
/-- The 3SLS estimator is the FIVE estimator with common instruments. -/
theorem tsls_eq_five (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    tslsEst y z xc δhat = fiveEst (kk := fun _ => k) y z (fun _ => xc) δhat := by
  funext n ω
  simp only [tslsEst, fiveEst, five_eq_tslsShat]

/-- Hayashi, **Proposition 4.5 (a)** (p. 279): under Assumptions 4.1–4.5 and 4.7 with common
instruments and `E(zᵢₘzᵢₕ')` finite, with `Σ̂` from the 2SLS residuals, `δ̂_3SLS` (4.5.12) is
consistent, asymptotically normal and efficient with `Avar(δ̂_3SLS)` given by (4.5.15). -/
theorem prop_4_5_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    TendstoInMeasure P (tslsEst y z xc (tslsFirst y z xc)) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (tslsEst y z xc (tslsFirst y z xc) n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P (fun _ => xc) z).transpose *
          (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ * meSigmaXZ P (fun _ => xc) z)⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((meSigmaXZ P (fun _ => xc) z).transpose * W * meSigmaXZ P (fun _ => xc) z).det ≠ 0 →
      (sandwich (meSigmaXZ P (fun _ => xc) z) W (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ) -
        ((meSigmaXZ P (fun _ => xc) z).transpose *
          (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) z)⁻¹).PosSemidef) := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  rw [tsls_eq_five]
  exact prop_4_4_b h h4 h5 h47 hz2 (fun m n => (hf m).1 n) fun m => (hf m).2

/-- Hayashi, **Proposition 4.5 (b)** (p. 279): the estimated asymptotic variance (4.5.17) is
consistent for `Avar(δ̂_3SLS)`. -/
theorem prop_4_5_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    PlimMat P (fun n ω => ((meSxz (fun _ => xc) z n ω).transpose *
      (tslsShat y z xc (tslsFirst y z xc) n ω)⁻¹ * meSxz (fun _ => xc) z n ω)⁻¹)
      ((meSigmaXZ P (fun _ => xc) z).transpose *
        (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ * meSigmaXZ P (fun _ => xc) z)⁻¹ := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  have := prop_4_4_c h h4 h5 h47 hz2 (δhat := tslsFirst y z xc) fun m => (hf m).2
  rw [five_eq_tslsShat] at this
  exact this

/-- Hayashi, **Proposition 4.5 (c)** (Sargan's statistic, p. 279): with `MK > Σₘ Lₘ`,
`J(δ̂_3SLS, Ŝ⁻¹) →d χ²(MK − Σₘ Lₘ)`, `Ŝ = Σ̂ ⊗ S_xx`. -/
theorem prop_4_5_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    TendstoInDistribution (lgmmJ (meSxz (fun _ => xc) z) (tslsShat y z xc (tslsFirst y z xc))
      (tslsShat y z xc (tslsFirst y z xc)) (meSxy y (fun _ => xc))) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m))) := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  have := prop_4_4_d hKL h h4 h5 h47 hz2 (fun m n => (hf m).1 n) fun m => (hf m).2
  rw [five_eq_tslsShat] at this
  exact this

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, p. 279: the degrees of freedom of Proposition 4.5(c), `MK − Σₘ Lₘ`. -/
theorem prop_4_5_df : Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m) =
    Fintype.card ι * Fintype.card k - ∑ m, Fintype.card (ll m) := by
  rw [Fintype.card_sigma, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### SUR: the disappearance of `x` -/

omit mΩ [DecidableEq k] in
/-- Sample cross moments of linear combinations of the instruments:
`(1/n)Σᵢ (A'xᵢ)(B'xᵢ)' = A'((1/n)Σᵢ xᵢxᵢ')B`. -/
theorem sur_sxz_lin {p q : Type*} (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (A : Matrix k p ℝ) (B : Matrix k q ℝ) (n : ℕ) (ω : Ω) :
    sxz (fun t ω => mulVecE A.transpose (xc t ω)) (fun t ω => mulVecE B.transpose (xc t ω)) n ω =
      A.transpose * sxx xc n ω * B := by
  ext i j
  simp only [gset_sxz_apply, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, setup_sxx_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun t _ => by ring

omit mΩ [Fintype k] [DecidableEq k] in
/-- `S_xx` is symmetric. -/
theorem sur_sxx_transpose (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (sxx xc n ω).transpose = sxx xc n ω := by
  ext a b
  simp only [Matrix.transpose_apply, setup_sxx_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `x = I'x`: the instruments as the trivial linear combination. -/
theorem sur_mulVecE_one (v : EuclideanSpace ℝ k) : mulVecE (1 : Matrix k k ℝ) v = v := by
  ext a
  simp [mulVecE]

omit mΩ [DecidableEq k] in
/-- `(1/n)Σᵢ xᵢ(B'xᵢ)' = S_xxB`. -/
theorem sur_sxz (xc : ℕ → Ω → EuclideanSpace ℝ k) {q : Type*} (B : Matrix k q ℝ)
    (n : ℕ) (ω : Ω) :
    sxz xc (fun t ω => mulVecE B.transpose (xc t ω)) n ω = sxx xc n ω * B := by
  classical
  have h := sur_sxz_lin xc (1 : Matrix k k ℝ) B n ω
  simp only [sur_mulVecE_one, Matrix.transpose_one, Matrix.one_mul] at h
  exact h

omit mΩ [DecidableEq k] in
/-- `(1/n)Σᵢ (A'xᵢ)yᵢ = A'((1/n)Σᵢ xᵢyᵢ)`. -/
theorem sur_sxy (xc : ℕ → Ω → EuclideanSpace ℝ k) {p : Type*} [Fintype p] (A : Matrix k p ℝ)
    (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sxy y (fun t ω => mulVecE A.transpose (xc t ω)) n ω = mulVecE A.transpose (sxy y xc n ω) := by
  ext i
  simp only [sxy, sampleMean, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, WithLp.ofLp_smul,
    Pi.smul_apply, WithLp.ofLp_toLp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit mΩ [∀ m, Fintype (ll m)] in
/-- Hayashi, **(4.5.13′)**, p. 280: if `zᵢₘ = Dₘ'xᵢ` for every `m` (the regressors are among the
instruments; the SUR assumption (4.5.18)) and `S_xx` is nonsingular, `x` "disappears":
`Âₘₕ = (1/n)Σᵢ zᵢₘzᵢₕ'`. -/
theorem eq_4_5_13' (xc : ℕ → Ω → EuclideanSpace ℝ k) (D : (m : ι) → Matrix k (ll m) ℝ)
    (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) (m h : ι) :
    tslsAhat (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc n ω m h =
      sxz (fun t ω => mulVecE (D m).transpose (xc t ω))
        (fun t ω => mulVecE (D h).transpose (xc t ω)) n ω := by
  rw [tslsAhat, sur_sxz, sur_sxz, sur_sxz_lin, Matrix.transpose_mul, sur_sxx_transpose]
  have hu : IsUnit (sxx xc n ω).det := isUnit_iff_ne_zero.2 hxx
  calc (D m).transpose * sxx xc n ω * (sxx xc n ω)⁻¹ * (sxx xc n ω * D h)
      = (D m).transpose * (sxx xc n ω * (sxx xc n ω)⁻¹) * sxx xc n ω * D h := by
        simp only [Matrix.mul_assoc]
    _ = (D m).transpose * sxx xc n ω * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, **(4.5.14′)**, p. 280: under the SUR assumption `ĉₘₕ = (1/n)Σᵢ zᵢₘyᵢₕ`. -/
theorem eq_4_5_14' (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (D : (m : ι) → Matrix k (ll m) ℝ) (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) (m h : ι) :
    tslsChat y (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc n ω m h =
      (sxy (y h) (fun t ω => mulVecE (D m).transpose (xc t ω)) n ω).ofLp := by
  rw [tslsChat, sur_sxz, sur_sxy, Matrix.transpose_mul, sur_sxx_transpose, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hxx), Matrix.mul_one]
  rfl

omit [DecidableEq k] in
/-- Population cross moments of linear combinations of the instruments, when `E(xᵢxᵢ')`
exists: `E((A'xᵢ)(B'xᵢ)') = A'E(xᵢxᵢ')B`. -/
theorem sur_sigmaXZ_lin {P : Measure Ω} {p q : Type*}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P)
    (A : Matrix k p ℝ) (B : Matrix k q ℝ) :
    sigmaXZ P (fun t ω => mulVecE A.transpose (xc t ω)) (fun t ω => mulVecE B.transpose (xc t ω)) =
      A.transpose * sigmaXX P xc * B := by
  ext i j
  simp only [sigmaXZ, sigmaXX, Matrix.of_apply, mulVecE, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.mul_apply, WithLp.ofLp_toLp]
  have e : (fun ω => (∑ a, A a i * xc 0 ω a) * ∑ b, B b j * xc 0 ω b) =
      fun ω => ∑ b, ∑ a, A a i * B b j * (xc 0 ω a * xc 0 ω b) := by
    funext ω
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e, integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    (hxx a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (hxx a b).const_mul _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [integral_const_mul]; ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [∀ m, Fintype (ll m)] in
/-- Hayashi, **(4.5.16′)** and its proof, pp. 280–281: if `zᵢₘ = Dₘ'xᵢ` and `E(xᵢxᵢ')` exists and
is nonsingular, `E(zᵢₘxᵢ') = Dₘ'E(xᵢxᵢ')`, `E(xᵢzᵢₕ') = E(xᵢxᵢ')Dₕ`, and
`Aₘₕ = E(zᵢₘzᵢₕ')`. -/
theorem eq_4_5_16' {P : Measure Ω} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) (hdet : (sigmaXX P xc).det ≠ 0)
    (D : (m : ι) → Matrix k (ll m) ℝ) (m h : ι) :
    sigmaXZ P xc (fun t ω => mulVecE (D h).transpose (xc t ω)) = sigmaXX P xc * D h ∧
    tslsA P (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc m h =
      sigmaXZ P (fun t ω => mulVecE (D m).transpose (xc t ω))
        (fun t ω => mulVecE (D h).transpose (xc t ω)) := by
  have e1 : ∀ j, sigmaXZ P xc (fun t ω => mulVecE (D j).transpose (xc t ω)) =
      sigmaXX P xc * D j := fun j => by
    have h := sur_sigmaXZ_lin hxx (1 : Matrix k k ℝ) (D j)
    simp only [sur_mulVecE_one, Matrix.transpose_one, Matrix.one_mul] at h
    exact h
  refine ⟨e1 h, ?_⟩
  rw [tslsA, e1, e1, sur_sigmaXZ_lin hxx, Matrix.transpose_mul, ols_sigmaXX_transpose]
  have hu : IsUnit (sigmaXX P xc).det := isUnit_iff_ne_zero.2 hdet
  calc (D m).transpose * sigmaXX P xc * (sigmaXX P xc)⁻¹ * (sigmaXX P xc * D h)
      = (D m).transpose * (sigmaXX P xc * (sigmaXX P xc)⁻¹) * sigmaXX P xc * D h := by
        simp only [Matrix.mul_assoc]
    _ = (D m).transpose * sigmaXX P xc * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit mΩ in
/-- Hayashi, p. 281 and Review Question 3.8.7: when the regressors are among the instruments
(`zᵢ = D'xᵢ`) and `S_xx` is nonsingular, 2SLS is OLS: `δ̂_2SLS = S_zz⁻¹s_zy`. -/
theorem sur_tsls_ols {p : Type*} [Fintype p] [DecidableEq p] (y : ℕ → Ω → ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (D : Matrix k p ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) :
    tsls y (fun t ω => mulVecE D.transpose (xc t ω)) xc n ω =
      mulVecE (sxx (fun t ω => mulVecE D.transpose (xc t ω)) n ω)⁻¹
        (sxy y (fun t ω => mulVecE D.transpose (xc t ω)) n ω) := by
  have hzz : sxx (fun t ω => mulVecE D.transpose (xc t ω)) n ω = D.transpose * sxx xc n ω * D := by
    rw [← sur_sxz_lin]
    ext a b
    simp [setup_sxx_apply, gset_sxz_apply]
  have hu : IsUnit (sxx xc n ω).det := isUnit_iff_ne_zero.2 hxx
  rw [tsls, gmmEst, gmmCoef, sur_sxz, sur_sxy, hzz, an_mulVecE_mulVecE, Matrix.transpose_mul,
    sur_sxx_transpose]
  congr 1
  have e : D.transpose * sxx xc n ω * (sxx xc n ω)⁻¹ = D.transpose := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  simp only [Matrix.mul_assoc] at e ⊢
  rw [e, ← Matrix.mul_assoc (sxx xc n ω) (sxx xc n ω)⁻¹, mul_nonsing_inv _ hu, Matrix.one_mul]

omit [DecidableEq k] in
/-- Hayashi, p. 281: under the SUR assumption the condition that `E(zᵢₘzᵢₕ')` be finite is not
needed, since it is implied by `E(xᵢxᵢ')` being finite (`zᵢₘ = Dₘ'xᵢ`). -/
theorem sur_z_memLp {P : Measure Ω} {xc : ℕ → Ω → EuclideanSpace ℝ k} (hx2 : MemLp (xc 0) 2 P)
    {p : Type*} [Fintype p] (D : Matrix k p ℝ) :
    MemLp (fun ω => mulVecE D.transpose (xc 0 ω)) 2 P := by
  refine (memLp_piLp_iff).2 fun j => ?_
  have e : (fun ω => mulVecE D.transpose (xc 0 ω) j) = fun ω => ∑ a, D a j * xc 0 ω a := by
    funext ω
    simp [mulVecE, Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum _ fun a _ => (lln_memLp_two_coord hx2 a).const_mul _

end Hayashi.MultipleEquationGMM
