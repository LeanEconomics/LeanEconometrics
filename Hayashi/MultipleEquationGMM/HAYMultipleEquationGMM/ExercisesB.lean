/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.ReviewQuestions
import HAYFiniteSampleOLS.CramerRao

/-!
# Analytical Exercises 3, 4, 5, 8 and 9

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, pp. 310–315.

* **Exercise 3** (GLS interpretation of SUR and RE): the stronger assumptions imply the weaker
  (`exercise_4_3_a`); with `Σ` known, SUR and RE are Chapter 1's GLS estimator with error
  variance `Σ ⊗ Iₙ` (`exercise_4_3_c_ii`, `exercise_4_3_d_ii`), unbiased with variance
  `[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` (`exercise_4_3_c_iii`), and `n·Var` is `[σᵐʰS_{zₘzₕ}]⁻¹`
  (`exercise_4_3_c_iv`), whose probability limit is `Avar(δ̂_SUR)` (`exercise_4_3_c_iv'`).
* **Exercise 4** (standard errors): `(S_xz'Ŝ⁻¹S_xz)⁻¹` is consistent (`exercise_4_4_a`),
  equation-by-equation `Avar̂` (∗) is consistent (`exercise_4_4_b`), (∗) is the `(m, m)` block of
  (∗∗) (`exercise_4_4_c`), the multiple-equation standard errors are no larger
  (`exercise_4_4_d`), and for FIVE/2SLS `Ŝₘₘ = σ̂ₘₘS_xx,m` (`exercise_4_4_f`).
* **Exercise 5** (cross-equation restrictions): the LW69 equation alone is not identified
  (`exercise_4_5_a`), the system can be (`exercise_4_5_b`), but not if `IQ` and `MED` are
  uncorrelated (`exercise_4_5_c`).
* **Exercise 9** (omitted regressor in SUR): `y = X̄β + β₃d + ε` (`exercise_4_9_a`), the SUR
  estimator (`exercise_4_9_b`), `β̂_SUR = β + β₃a + b` with the moment forms of `a`, `b`
  (`exercise_4_9_c`), `plim b = 0` (`exercise_4_9_d_b`) and `plim a ≠ 0` in general
  (`exercise_4_9_d_a`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Exercise 4: standard errors -/

/-- Hayashi, Analytical Exercise 4(a), p. 312: under Assumptions 4.1–4.6 with consistent `δ̂ₘ`,
`(S_xz'Ŝ⁻¹S_xz)⁻¹` with `Ŝ` of (4.3.2) is consistent for `Avar(δ̂(Ŝ⁻¹))` (4.3.3). -/
theorem exercise_4_4_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fun n ω => ((meSxz x z n ω)ᵀ * (meShat y z x δhat n ω)⁻¹ * meSxz x z n ω)⁻¹)
      ((meSigmaXZ P x z)ᵀ * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  (eq_4_3_4 h h4 h5 (prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq
    hδ)).2

/-- Hayashi, Analytical Exercise 4(b), p. 312: the estimate (∗)
`(S_xz,m'Ŵₘₘ S_xz,m)⁻¹` with `Ŵₘₘ = Ŝₘₘ⁻¹` (the `(m, m)` block of (4.3.2)) is consistent for
`Avar(δ̃ₘ) = (Σ_xz,m'Sₘₘ⁻¹Σ_xz,m)⁻¹`, the asymptotic variance of efficient single-equation GMM. -/
theorem exercise_4_4_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) (m : ι) :
    PlimMat P (fun n ω => ((sxz (x m) (z m) n ω)ᵀ * (partBlock (meShat y z x δhat n ω) m m)⁻¹ *
        sxz (x m) (z m) n ω)⁻¹)
      ((sigmaXZ P (x m) (z m))ᵀ * (partBlock (meSmat P y z x δ) m m)⁻¹ *
        sigmaXZ P (x m) (z m))⁻¹ := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  have hSm : PlimMat P (fun n ω => partBlock (meShat y z x δhat n ω) m m)
      (partBlock (meSmat P y z x δ) m m) := fun a b => hS ⟨m, a⟩ ⟨m, b⟩
  have hA := gset_plim_sxz (me_eq_gmmAssumptions h h4 m)
  have hpd := me_partBlock_posDef (me_smat_posDef h5) m
  have hAt : PlimMat P (fun n ω => (sxz (x m) (z m) n ω)ᵀ) (sigmaXZ P (x m) (z m))ᵀ :=
    fun i j => hA j i
  have hprod := cmt_plimMat_mul (cmt_plimMat_mul hAt (cmt_plimMat_inv hSm hpd.det_pos.ne')) hA
  exact cmt_plimMat_inv hprod (gasy_QW_posDef hpd.inv (h4 m)).det_pos.ne'

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 4(c), p. 312: with block-diagonal `S_xz` and `Ŵ`, the `(m, m)`
block of (∗∗) `(S_xz'ŴS_xz)⁻¹S_xz'ŴŜŴS_xz(S_xz'ŴS_xz)⁻¹` is
`(S_xz,m'ŴₘₘS_xz,m)⁻¹S_xz,m'ŴₘₘŜₘₘŴₘₘS_xz,m(S_xz,m'ŴₘₘS_xz,m)⁻¹`; with `Ŵₘₘ = Ŝₘₘ⁻¹` it is (∗). -/
theorem exercise_4_4_c (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (Wm : (m : ι) → Matrix (kk m) (kk m) ℝ) (S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (hQ : ∀ m, ((A m)ᵀ * Wm m * A m).det ≠ 0) (m : ι) :
    partBlock (sandwich (blockDiagonal' A) (blockDiagonal' Wm) S) m m =
      sandwich (A m) (Wm m) (partBlock S m m) := by
  have hT : (blockDiagonal' A)ᵀ = blockDiagonal' fun m => (A m)ᵀ := blockDiagonal'_transpose A
  have hQb : (blockDiagonal' A)ᵀ * blockDiagonal' Wm * blockDiagonal' A =
      blockDiagonal' fun m => (A m)ᵀ * Wm m * A m := by
    rw [hT, blockDiagonal'_mul, blockDiagonal'_mul]
  rw [sandwich, hQb, part_blockDiagonal_inv _ hQ, hT]
  have e : blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹) *
      (blockDiagonal' (fun m => (A m)ᵀ) * blockDiagonal' Wm * S * blockDiagonal' Wm *
        blockDiagonal' A) * blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹) =
      blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹ * (A m)ᵀ * Wm m) * S *
        blockDiagonal' (fun m => Wm m * A m * ((A m)ᵀ * Wm m * A m)⁻¹) := by
    simp only [blockDiagonal'_mul, Matrix.mul_assoc]
  rw [e, part_block_diag_mul_diag, sandwich]
  simp only [Matrix.mul_assoc]

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 4(d), p. 312: if the same residuals give `Ŵₘₘ = Ŝₘₘ⁻¹` and `Ŝ`
(positive definite), then for every coefficient the multiple-equation standard error
`√([(S_xz'Ŝ⁻¹S_xz)⁻¹]ⱼⱼ/n)` is no larger than the equation-by-equation one `√((∗)ⱼⱼ/n)`. The
result is algebraic, so it holds whether or not the model is correctly specified (Exercise
4(e)), and for any positive definite `Ŝ` such as FIVE's (Exercise 4(f), `exercise_4_4_f`). -/
theorem exercise_4_4_d [∀ m, DecidableEq (kk m)] (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (hA : ∀ m, (A m).rank = Fintype.card (ll m)) {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hS : S.PosDef) (m : ι) (j : ll m) (n : ℕ) :
    ((blockDiagonal' A)ᵀ * S⁻¹ * blockDiagonal' A)⁻¹ ⟨m, j⟩ ⟨m, j⟩ ≤
      ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j ∧
    √(((blockDiagonal' A)ᵀ * S⁻¹ * blockDiagonal' A)⁻¹ ⟨m, j⟩ ⟨m, j⟩ / n) ≤
      √(((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j / n) := by
  have hpd : ∀ m, (partBlock S m m).PosDef := me_partBlock_posDef hS
  have hQpd : ∀ m, ((A m)ᵀ * (partBlock S m m)⁻¹ * A m).PosDef :=
    fun m => gasy_QW_posDef (hpd m).inv (hA m)
  have hQ : ∀ m, ((A m)ᵀ * (partBlock S m m)⁻¹ * A m).det ≠ 0 := fun m => (hQpd m).det_pos.ne'
  have hrank : (blockDiagonal' A).rank = Fintype.card (Σ m, ll m) := (me_rank_iff A).2 hA
  have hWt : (blockDiagonal' fun m => (partBlock S m m)⁻¹)ᵀ =
      blockDiagonal' fun m => (partBlock S m m)⁻¹ := by
    rw [blockDiagonal'_transpose]
    congr 1
    funext m
    rw [Matrix.transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial,
      (hpd m).isHermitian.eq]
  have hQb : (blockDiagonal' A)ᵀ * (blockDiagonal' fun m => (partBlock S m m)⁻¹) *
      blockDiagonal' A = blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m := by
    rw [blockDiagonal'_transpose, blockDiagonal'_mul, blockDiagonal'_mul]
  have hQd : ((blockDiagonal' A)ᵀ * (blockDiagonal' fun m => (partBlock S m m)⁻¹) *
      blockDiagonal' A).det ≠ 0 := by
    rw [hQb]
    have hinv := part_blockDiagonal_inv _ hQ
    have hone : (blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m) *
        (blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ = 1 := by
      rw [hinv, ← blockDiagonal'_mul]
      have : (fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m *
          ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹) = 1 := by
        funext m
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hQ m))
      rw [this, blockDiagonal'_one]
    exact (Matrix.isUnit_det_of_right_inverse hone).ne_zero
  have hpsd := (prop_3_5 _ hrank hS).1 _ hWt hQd
  have hdiag := hpsd.diag_nonneg (i := ⟨m, j⟩)
  have hblock : sandwich (blockDiagonal' A) (blockDiagonal' fun m => (partBlock S m m)⁻¹) S
      ⟨m, j⟩ ⟨m, j⟩ = ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j := by
    have e := congrFun (congrFun (exercise_4_4_c A _ S hQ m) j) j
    simp only [partBlock] at e
    rw [e, gEff_sandwich_inv _ (hpd m).det_pos.ne' (hQ m)]
  rw [Matrix.sub_apply, hblock, sub_nonneg] at hdiag
  exact ⟨hdiag, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdiag (Nat.cast_nonneg n))⟩

omit [∀ m, DecidableEq (kk m)] [∀ m, DecidableEq (ll m)] in
omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] in
/-- Hayashi, Analytical Exercise 4(f), p. 313: for FIVE the `(m, m)` block of `Ŝ` (4.5.3) is
`σ̂ₘₘS_xx,m`, whose inverse is the 2SLS weight (up to the scalar `σ̂ₘₘ`), so (a)–(d) apply to FIVE
and equation-by-equation 2SLS. -/
theorem exercise_4_4_f (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) (m : ι) :
    partBlock (fiveShat y z x δhat n ω) m m = meSigmaHat y z δhat n ω m m • sxx (x m) n ω := by
  ext a b
  simp only [partBlock, fiveShat, homoS, meSxx, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    setup_sxx_apply]

/-! ### Exercise 5: identification with cross-equation restrictions -/

/-- Hayashi, Analytical Exercise 5(a), p. 313: the `LW69` equation in isolation has `K = 2`
instruments `(1, MED)` and `L = 3` regressors `(1, S69, IQ)`, so the order condition fails:
no `2 × 3` matrix `E(xᵢzᵢ')` has full column rank. -/
theorem exercise_4_5_a (A : Matrix (Fin 2) (Fin 3) ℝ) : A.rank ≠ Fintype.card (Fin 3) := by
  have h := Matrix.rank_le_card_height A
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- The `4 × 3` matrix of cross moments of Exercise 5(b): rows `E(1·(1, S69, IQ))`,
`E(MED·(1, S69, IQ))`, `E(1·(1, S80, IQ))`, `E(MED·(1, S80, IQ))`. -/
def exM5 (iq med s69 s80 ms69 ms80 miq : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, s69, iq; med, ms69, miq; 1, s80, iq; med, ms80, miq]

/-- Hayashi, Analytical Exercise 5(b), p. 313: the four orthogonality conditions are the linear
system `E(gᵢ) = σ_xy − Σ_xzβ` with `Σ_xz = exM5` (4 equations in the 3 unknowns), and the rank
condition is `rank Σ_xz = 3`. It can hold although neither equation is identified alone (here
`E(S69) = 0`, `E(S80) = 1`, `E(IQ) = E(MED) = 0`, `E(MED·S69) = E(MED·S80) = 0`,
`E(MED·IQ) = 1`). -/
theorem exercise_4_5_b : (exM5 0 0 0 1 0 0 1).rank = Fintype.card (Fin 3) := by
  rw [loewner_rank_eq_card_iff_injective]
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  have h2 := congrFun huv 2
  simp [exM5, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- Hayashi, Analytical Exercise 5(c), p. 313: if `IQ` and `MED` are uncorrelated,
`E(MED·IQ) = E(MED)E(IQ)`, the `IQ` column of `Σ_xz` is `E(IQ)` times the constant column, so the
rank condition fails and the system is not identified. -/
theorem exercise_4_5_c (iq med s69 s80 ms69 ms80 miq : ℝ) (hcov : miq = med * iq) :
    (exM5 iq med s69 s80 ms69 ms80 miq).rank ≠ Fintype.card (Fin 3) := by
  rw [Ne, loewner_rank_eq_card_iff_injective]
  intro hinj
  have h : exM5 iq med s69 s80 ms69 ms80 miq *ᵥ ![iq, 0, -1] =
      exM5 iq med s69 s80 ms69 ms80 miq *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    fin_cases i <;> simp [exM5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcov]
  have := congrFun (hinj h) 2
  simp at this

/-! ### Exercise 9: an omitted regressor in SUR -/


variable {n : ℕ}

/-- Hayashi, Analytical Exercise 9, p. 314: `X̄ = [x₁ 0; 0 x₂]` (`2n × 2`). -/
def exXbar (x₁ x₂ : Fin n → ℝ) : Matrix (Σ _ : Fin 2, Fin n) (Fin 2) ℝ :=
  Matrix.of fun p j => if p.1 = j then ![x₁, x₂] p.1 p.2 else 0

/-- Hayashi, Analytical Exercise 9, p. 315: `d = (0', x₃')'`. -/
def exD9 (x₃ : Fin n → ℝ) : (Σ _ : Fin 2, Fin n) → ℝ := fun p => if p.1 = 1 then x₃ p.2 else 0

/-- Hayashi, Analytical Exercise 9(a), p. 315: the system `yᵢ₁ = β₁xᵢ₁ + εᵢ₁`,
`yᵢ₂ = β₂xᵢ₂ + β₃xᵢ₃ + εᵢ₂` is `y = X̄β + β₃d + ε`. -/
theorem exercise_4_9_a (x₁ x₂ x₃ e₁ e₂ : Fin n → ℝ) (β : Fin 2 → ℝ) (β₃ : ℝ) :
    (fun p : Σ _ : Fin 2, Fin n => ![fun i => β 0 * x₁ i + e₁ i,
        fun i => β 1 * x₂ i + β₃ * x₃ i + e₂ i] p.1 p.2) =
      exXbar x₁ x₂ *ᵥ β + β₃ • exD9 x₃ + fun p => ![e₁, e₂] p.1 p.2 := by
  funext ⟨m, i⟩
  fin_cases m <;> simp [exXbar, exD9, Matrix.mulVec, dotProduct] <;> ring

/-- Hayashi, Analytical Exercise 9(b), p. 315: with `Σ` known, SUR omitting `xᵢ₃` is GLS on
`y = X̄β + error` with `Var = Σ ⊗ Iₙ`: `β̂_SUR = [X̄'(Σ⁻¹ ⊗ Iₙ)X̄]⁻¹X̄'(Σ⁻¹ ⊗ Iₙ)y`. -/
theorem exercise_4_9_b (x₁ x₂ : Fin n → ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sg.det ≠ 0)
    (y : (Σ _ : Fin 2, Fin n) → ℝ) :
    glsCoef (exXbar x₁ x₂) (kronS Sg 1) y =
      ((exXbar x₁ x₂)ᵀ * kronS Sg⁻¹ 1 * exXbar x₁ x₂)⁻¹ *ᵥ
        (((exXbar x₁ x₂)ᵀ * kronS Sg⁻¹ 1) *ᵥ y) := by
  rw [glsCoef, kronS_inv hS (by simp), inv_one]

/-- Hayashi, Analytical Exercise 9(c), p. 315: `β̂_SUR = β + β₃a + b` with `a = Gd`, `b = Gε`,
`G = [X̄'(Σ⁻¹ ⊗ Iₙ)X̄]⁻¹X̄'(Σ⁻¹ ⊗ Iₙ)`, and in moment form `X̄'(Σ⁻¹ ⊗ Iₙ)X̄ = [σᵐʰΣᵢxᵢₘxᵢₕ]`,
`X̄'(Σ⁻¹ ⊗ Iₙ)d = (σ¹²Σᵢxᵢ₁xᵢ₃, σ²²Σᵢxᵢ₂xᵢ₃)` (the factors `1/n` of the book cancel). -/
theorem exercise_4_9_c (x₁ x₂ x₃ : Fin n → ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ((exXbar x₁ x₂)ᵀ * (kronS Sg 1)⁻¹ * exXbar x₁ x₂).det ≠ 0) (β : Fin 2 → ℝ) (β₃ : ℝ)
    (e : (Σ _ : Fin 2, Fin n) → ℝ) :
    glsCoef (exXbar x₁ x₂) (kronS Sg 1) (exXbar x₁ x₂ *ᵥ β + β₃ • exD9 x₃ + e) =
      β + β₃ • glsCoef (exXbar x₁ x₂) (kronS Sg 1) (exD9 x₃) +
        glsCoef (exXbar x₁ x₂) (kronS Sg 1) e ∧
    (exXbar x₁ x₂)ᵀ * exKron Sg⁻¹ 1 * exXbar x₁ x₂ =
      Matrix.of (fun j l => Sg⁻¹ j l * ∑ i, ![x₁, x₂] j i * ![x₁, x₂] l i) ∧
    ((exXbar x₁ x₂)ᵀ * exKron Sg⁻¹ 1) *ᵥ exD9 x₃ =
      ![Sg⁻¹ 0 1 * ∑ i, x₁ i * x₃ i, Sg⁻¹ 1 1 * ∑ i, x₂ i * x₃ i] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [glsCoef, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mulVec]
  · ext j l
    fin_cases j <;> fin_cases l <;>
      simp [exXbar, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply,
        Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  · funext j
    fin_cases j <;>
      simp [exXbar, exD9, exKron, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma,
        Matrix.one_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]


/-- Hayashi, Analytical Exercise 9(d), p. 315: `plim b = 0`: if the moment matrix
`Qₙ = [σᵐʰ(1/n)Σᵢxᵢₘxᵢₕ] →p Q` (nonsingular) and `vₙ = X̄'(Σ⁻¹ ⊗ Iₙ)ε/n →p 0` (the SUR
orthogonality conditions), then `b = Qₙ⁻¹vₙ →p 0`. -/
theorem exercise_4_9_d_b {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    {Q : ℕ → Ω → Matrix k k ℝ} {Q₀ : Matrix k k ℝ} (hQ : PlimMat P Q Q₀) (hQ₀ : Q₀.det ≠ 0)
    {v : ℕ → Ω → Matrix k Unit ℝ} (hv : PlimMat P v 0) :
    PlimMat P (fun n ω => (Q n ω)⁻¹ * v n ω) 0 := by
  have h := cmt_plimMat_mulVec (cmt_plimMat_inv hQ hQ₀) hv
  rwa [Matrix.mul_zero] at h

/-- Hayashi, Analytical Exercise 9(d), p. 315 ("Is plim a = 0? No"): with `E(xᵢ₁xᵢ₂) =
E(xᵢ₂xᵢ₃) = 0`, `plim a = Q⁻¹c` has first entry `σ¹²E(xᵢ₁xᵢ₃)/(σ¹¹E(xᵢ₁²))`, nonzero whenever
`σ¹² ≠ 0` and `E(xᵢ₁xᵢ₃) ≠ 0`: omitting `xᵢ₃` from the second equation makes SUR inconsistent for
`β₁`. -/
theorem exercise_4_9_d_a (s11 s12 s22 q11 q22 q13 : ℝ) (h11 : s11 ≠ 0) (h22 : s22 ≠ 0)
    (hq1 : q11 ≠ 0) (hq2 : q22 ≠ 0) :
    ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 =
      s12 * q13 / (s11 * q11) ∧
    (s12 ≠ 0 → q13 ≠ 0 →
      ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 ≠ 0) := by
  have e : ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 =
      s12 * q13 / (s11 * q11) := by
    have hinv : (Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ =
        Matrix.diagonal ![(s11 * q11)⁻¹, (s22 * q22)⁻¹] := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> field_simp
    rw [hinv]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_mul_inv]
    ring
  refine ⟨e, fun h1 h2 => ?_⟩
  rw [e]
  exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h11 hq1)

/-! ### Exercise 3: the GLS interpretation of SUR and random effects -/

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(a), p. 310: the strengthened orthogonality condition
`E(εᵢₘ | zᵢ) = 0` implies `E(zᵢₖεᵢₘ) = 0` for every `zᵢₖ` measurable with respect to the
conditioning σ-field (and `zᵢₖεᵢₘ` integrable); an i.i.d. sequence is ergodic stationary
(`erg_randomSample`). -/
theorem exercise_4_3_a {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {z e : Ω → ℝ} (hz : StronglyMeasurable[m] z) (he : Integrable e P)
    (hze : Integrable (z * e) P) (hce : P[e | m] =ᵐ[P] 0) : ∫ ω, z ω * e ω ∂P = 0 := by
  have h1 : ∫ ω, (z * e) ω ∂P = ∫ ω, (P[z * e | m]) ω ∂P := (integral_condExp hm).symm
  have h2 : P[z * e | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hz hze he, hce] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  rw [show (fun ω => z ω * e ω) = z * e from rfl, h1, integral_congr_ae h2]
  simp

omit [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(c)(i), p. 311: for fixed `Z` the error variance `Σ ⊗ Iₙ` is
positive definite when `Σ` is (the GLS assumption (1.6.1) with `σ² = 1`, `V = Σ ⊗ Iₙ`), and `Z`
has full column rank when each `Zₘ` does (Assumption 1.3). -/
theorem exercise_4_3_c_i [DecidableEq ι] {n : ℕ} {Sg : Matrix ι ι ℝ} (hS : Sg.PosDef)
    (Zm : (m : ι) → Matrix (Fin n) (ll m) ℝ) (hZ : ∀ m, ((Zm m)ᵀ * Zm m).det ≠ 0) :
    (kronS Sg (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      ((blockDiagonal' Zm)ᵀ * blockDiagonal' Zm).det ≠ 0 := by
  refine ⟨kronS_posDef hS Matrix.PosDef.one, ?_⟩
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
  have hone : (blockDiagonal' fun m => (Zm m)ᵀ * Zm m) *
      (blockDiagonal' fun m => ((Zm m)ᵀ * Zm m)⁻¹) = 1 := by
    rw [← blockDiagonal'_mul]
    have : (fun m => (Zm m)ᵀ * Zm m * ((Zm m)ᵀ * Zm m)⁻¹) = 1 := by
      funext m
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hZ m))
    rw [this, blockDiagonal'_one]
  exact (Matrix.isUnit_det_of_right_inverse hone).ne_zero

omit [Fintype ι] in
/-- Hayashi, Analytical Exercise 3(c)(ii), p. 311 (and 3(d)(ii)): with `Σ` known, the SUR (and
random-effects) formula `[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ⁻¹ ⊗ Iₙ)y` of Exercise 2(b) (2(d)) is Chapter 1's
GLS estimator with `V = Σ ⊗ Iₙ`, for any stacked `Z`. -/
theorem exercise_4_3_c_ii [Fintype ι] {nn q : Type*} [Fintype nn] [DecidableEq nn] [Fintype q]
    [DecidableEq q] (Z : Matrix (Σ _ : ι, nn) q ℝ) (Sg : Matrix ι ι ℝ) (hS : Sg.det ≠ 0)
    (yv : (Σ _ : ι, nn) → ℝ) :
    glsCoef Z (kronS Sg 1) yv = (Zᵀ * kronS Sg⁻¹ 1 * Z)⁻¹ *ᵥ ((Zᵀ * kronS Sg⁻¹ 1) *ᵥ yv) := by
  rw [glsCoef, kronS_inv hS (by simp), inv_one]

omit [Fintype ι] in
/-- Hayashi, Analytical Exercise 3(c)(iii)–(iv), p. 311 (and 3(d)(iii)): treating `Z` as fixed
with `E(ε) = 0` and `Var(ε) = Σ ⊗ Iₙ` (Chapter 1's `ErrorMoments`), GLS is unbiased and
`Var(δ̂) = [Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` (Proposition 1.7(a), (b)). -/
theorem exercise_4_3_c_iii [Fintype ι] {nn q : Type*} [Fintype nn] [DecidableEq nn]
    [Fintype q] [DecidableEq q] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Matrix (Σ _ : ι, nn) q ℝ) {Sg : Matrix ι ι ℝ} (hS : Sg.det ≠ 0)
    (hZ : (Zᵀ * kronS Sg⁻¹ 1 * Z).det ≠ 0) (δ : q → ℝ) {ε : Ω → (Σ _ : ι, nn) → ℝ}
    (hε : ErrorMoments (Σ _ : ι, nn) P ε 1 (kronS Sg 1)) :
    meanVec P (fun ω => glsCoef Z (kronS Sg 1) (Z *ᵥ δ + ε ω)) = δ ∧
      varMat P (fun ω => glsCoef Z (kronS Sg 1) (Z *ᵥ δ + ε ω)) =
        (Zᵀ * kronS Sg⁻¹ 1 * Z)⁻¹ := by
  have hinv : (kronS Sg (1 : Matrix nn nn ℝ))⁻¹ = kronS Sg⁻¹ 1 := by
    rw [kronS_inv hS (by simp), inv_one]
  have hXV : (Zᵀ * (kronS Sg 1)⁻¹ * Z).det ≠ 0 := by rwa [hinv]
  refine ⟨prop_1_7_a Z hXV δ (fun i => (hε.memLp i).integrable one_le_two) hε.mean_zero, ?_⟩
  rw [prop_1_7_b Z hXV δ hε, one_smul, hinv]

/-- The error law `N(0, I)` satisfies `ErrorMoments` with `V = Σ ⊗ Iₙ` for `Σ = I₂`, `n = 2`: an
instance of the hypothesis of `exercise_4_3_c_iii`. -/
theorem exercise_4_3_instance :
    ErrorMoments (Σ _ : Fin 2, Fin 2)
      (multivariateGaussian 0
        ((1 : ℝ) ^ 2 • (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)))
      (fun ω => WithLp.ofLp ω) 1 (kronS (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
  have h := cr_errorMoments (n := Σ _ : Fin 2, Fin 2) one_pos HasLaw.id
  rwa [kronS_one, show ((1 : ℝ) ^ 2) = 1 by norm_num] at *

omit mΩ in
/-- Hayashi, Analytical Exercise 3(c)(iv), p. 311: `n·Var(δ̂_SUR | Z) = n[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` is the
inverse of the matrix with `(m, h)` block `σᵐʰS_{zₘzₕ}` (the hint: `Zₘ'Zₕ = Σᵢzᵢₘzᵢₕ'`). -/
theorem exercise_4_3_c_iv {n : ℕ} (hn : n ≠ 0) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (A : Matrix ι ι ℝ) (ω : Ω) :
    (n : ℝ) • ((exZ z n ω)ᵀ * kronS A 1 * exZ z n ω)⁻¹ =
      (Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2)⁻¹ := by
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have key : (exZ z n ω)ᵀ * kronS A 1 * exZ z n ω =
      (n : ℝ) • Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2 := by
    ext ⟨m, a⟩ ⟨h, b⟩
    rw [Matrix.mul_assoc, ex_kronS_eq, exZ, ex_kron_blockDiag, blockDiagonal'_transpose]
    simp only [Matrix.one_mul]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single m (fun j _ hj => Finset.sum_eq_zero fun i _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]) (by simp)]
    simp only [blockDiagonal'_apply_eq, Matrix.transpose_apply]
    have e := congrFun (congrFun (ex_XtZ (z m) (z h) n ω) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [mul_left_comm, ← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, homo_inv_smul hc, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 3(c)(iv), p. 311: under Assumptions 4.1–4.3 with
`E(zᵢₘzᵢₕ')` finite, `plim n·Var(δ̂_SUR | Z) = [σᵐʰE(zᵢₘzᵢₕ')]⁻¹`, which is `Avar(δ̂_SUR)`
((4.5.15) with (4.5.16′), `eq_4_5_16'`). -/
theorem exercise_4_3_c_iv' {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hzz : ∀ p q : Σ m, ll m, Integrable (fun ω => z p.1 0 ω p.2 * z q.1 0 ω q.2) P)
    (A : Matrix ι ι ℝ)
    (hA : (Matrix.of fun p q : Σ m, ll m =>
      A p.1 q.1 * ∫ ω, z p.1 0 ω p.2 * z q.1 0 ω q.2 ∂P).det ≠ 0) :
    PlimMat P (fun n ω => (Matrix.of fun p q : Σ m, ll m =>
        A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2)⁻¹)
      (Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * ∫ ω, z p.1 0 ω p.2 * z q.1 0 ω q.2 ∂P)⁻¹ := by
  refine cmt_plimMat_inv (fun p q => ?_) hA
  have hc : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => A p.1 q.1) atTop (fun _ => A p.1 q.1) :=
    fun ε hε => by simp [not_le.2 hε]
  have hzm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.1 p.2 * (w q.1).2.1 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.fst)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.fst))
  have hz := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hzm (hzz p q)
  have e : (fun (n : ℕ) ω => (Matrix.of fun p q : Σ m, ll m =>
      A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2) p q) = fun (n : ℕ) ω => A p.1 q.1 *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z p.1 t ω p.2 * z q.1 t ω q.2) := by
    funext n ω
    rw [Matrix.of_apply, gset_sxz_apply]
  rw [e]
  exact cmt_plim_mul hc hz

omit mΩ [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(d)(iv), p. 312: for random effects, `n·Var(δ̂_RE | Z) =
n[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹ = (∑ₘ∑ₕ σᵐʰS_{zₘzₕ})⁻¹` (the hint), whose limit is `Avar(δ̂_RE)` (4.6.9). -/
theorem exercise_4_3_d_iv {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (A : Matrix ι ι ℝ) (ω : Ω) :
    (n : ℝ) • ((exZc z n ω)ᵀ * exKron A 1 * exZc z n ω)⁻¹ =
      (∑ m, ∑ h, A m h • sxz (z m) (z h) n ω)⁻¹ := by
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have key : (exZc z n ω)ᵀ * exKron A 1 * exZc z n ω =
      (n : ℝ) • ∑ m, ∑ h, A m h • sxz (z m) (z h) n ω := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_XtZ, smul_comm]
  rw [key, homo_inv_smul hc, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Hayashi.MultipleEquationGMM
