/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.Instance
import HAYSingleEquationGMM.TwoSLS
import HAYLargeSampleTheory.Homoskedasticity

/-!
# Analytical Exercises 1, 2, 7 and 10: data matrices and Kronecker products

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, Analytical Exercises 1, 2, 7 and 10,
pp. 308–316. The system is written with the `Mn` rows of `y`, `ε` and `Z` ordered first by
equation and then by observation (the index type `Σ _ : ι, Fin n`); `X` is the `n × K` data
matrix of the common instruments (Chapter 2's `dataX`), `P = X(X'X)⁻¹X'` (F1's `projMat`), and
`A ⊗ B` on stacked indices is `exKron A B`.

Proved:
* the Kronecker algebra on stacked indices: `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`, `(A ⊗ B)' = A' ⊗ B'`,
  `(A ⊗ B)·diag(Mₘ)` (`ex_kron_mul`, `ex_kron_transpose`, `ex_kron_blockDiag`);
* **Exercise 1**: `y = Zδ + ε` (`exercise_4_1_a`), `Ŝ = Σ̂ ⊗ X'X/n` (`exercise_4_1_b`),
  `δ̂_3SLS = [Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹Z'(Σ̂⁻¹ ⊗ P)y` (`exercise_4_1_c`),
  `Avar̂ = n[Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹` (`exercise_4_1_avar`), `Âₘₕ = Zₘ'PZₕ/n`, `ĉₘₕ = Zₘ'Pyₕ/n`
  (`exercise_4_1_A`, `exercise_4_1_chat`) and `J = (y − Zδ̂)'(Σ̂⁻¹ ⊗ P)(y − Zδ̂)`
  (`exercise_4_1_J`);
* **Exercise 2**: under the SUR assumption `PZₘ = Zₘ`, so `Âₘₕ = Zₘ'Zₕ/n` (`exercise_4_2_a`), and
  SUR is `[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y` with `Avar̂ = n[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹` (`exercise_4_2_b`);
  with `Z = I_M ⊗ X` it is the multivariate regression `[I_M ⊗ (X'X)⁻¹X']y` (`exercise_4_2_c`);
  random effects and pooled OLS in data form (`exercise_4_2_d`, `exercise_4_2_e`); and reordering
  the rows by observation replaces `Σ̂ ⊗ Iₙ` by `Iₙ ⊗ Σ̂` (`exercise_4_2_f`);
* **Exercise 7**: with common regressors and instruments 3SLS is numerically equation-by-equation
  2SLS (`exercise_4_7_a`, sample form `exercise_4_7_a'`), and without a Kronecker weighting
  matrix the equivalence fails (`exercise_4_7_b`);
* **Exercise 10**: adding a just-identified equation does not change the 3SLS asymptotic variance
  of the first equation's coefficients: `A₁₂A₂₂⁻¹A₂₁ = A₁₁`, `σ¹¹ − σ¹²σ²¹/σ²² = 1/σ₁₁`, and the
  upper-left block of the inverse is `σ₁₁A₁₁⁻¹` (`exercise_4_10_a`, `exercise_4_10_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Kronecker products on stacked indices -/

/-- `A ⊗ B` with rows and columns indexed by `Σ`-types: the `((i, a), (j, b))` entry is
`Aᵢⱼ·B_ab`. (`kronS` is the square case.) -/
def exKron {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) :
    Matrix (Σ _ : ι, a) (Σ _ : ι', b) ℝ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

omit [Fintype ι] [DecidableEq ι] in
/-- `kronS` is `exKron`. -/
theorem ex_kronS_eq {k : Type*} (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    kronS Sg B = exKron Sg B := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, (A.11), p. 754: `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`. -/
theorem ex_kron_mul {ι' ι'' a b c : Type*} [Fintype ι'] [Fintype b] (A : Matrix ι ι' ℝ)
    (B : Matrix a b ℝ) (C : Matrix ι' ι'' ℝ) (D : Matrix b c ℝ) :
    exKron A B * exKron C D = exKron (A * C) (B * D) := by
  ext p q
  simp only [exKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, (A.11), p. 754: `(A ⊗ B)' = A' ⊗ B'`. -/
theorem ex_kron_transpose {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) :
    (exKron A B)ᵀ = exKron Aᵀ Bᵀ := by
  ext p q
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `A ⊗ cB = c(A ⊗ B)`. -/
theorem ex_kron_smul {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) (c : ℝ) :
    exKron A (c • B) = c • exKron A B := by
  ext p q
  simp only [exKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
omit [Fintype ι] in
/-- `(A ⊗ B)v` blockwise: the `(i, a)` entry is `∑ⱼ Aᵢⱼ(Bvⱼ)ₐ`. -/
theorem ex_kron_mulVec {ι' a b : Type*} [Fintype ι'] [Fintype b] (A : Matrix ι ι' ℝ)
    (B : Matrix a b ℝ) (v : (Σ _ : ι', b) → ℝ) (p : Σ _ : ι, a) :
    (exKron A B *ᵥ v) p = ∑ j, A p.1 j * (B *ᵥ fun r => v ⟨j, r⟩) p.2 := by
  simp only [exKron, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

/-- `(A ⊗ B)·diag(Mₘ)`: the `((i, a), (h, j))` entry is `Aᵢₕ(BMₕ)ₐⱼ`. -/
theorem ex_kron_blockDiag {a b : Type*} [Fintype b] {ll : ι → Type*} (A : Matrix ι ι ℝ)
    (B : Matrix a b ℝ) (M : (m : ι) → Matrix b (ll m) ℝ) :
    exKron A B * blockDiagonal' M = Matrix.of fun p q => A p.1 q.1 * (B * M q.1) p.2 q.2 := by
  ext p ⟨h, j⟩
  simp only [exKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single h]
  · simp only [blockDiagonal'_apply_eq, Finset.mul_sum, mul_assoc]
  · intro i _ hi
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [blockDiagonal'_apply_ne M r j hi, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- `(I ⊗ B)·diag(Mₘ) = diag(BMₘ)`. -/
theorem ex_one_kron_blockDiag {a b : Type*} [Fintype b] {ll : ι → Type*} (B : Matrix a b ℝ)
    (M : (m : ι) → Matrix b (ll m) ℝ) :
    exKron (1 : Matrix ι ι ℝ) B * blockDiagonal' M = blockDiagonal' fun m => B * M m := by
  rw [ex_kron_blockDiag]
  ext ⟨i, r⟩ ⟨h, j⟩
  by_cases hih : i = h
  · subst hih
    simp only [Matrix.of_apply, Matrix.one_apply_eq, one_mul, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne (fun m => B * M m) r j hih]
    simp only [Matrix.of_apply, Matrix.one_apply_ne hih, zero_mul]

omit [Fintype ι] in
/-- `diag(X, …, X) = I ⊗ X`. -/
theorem ex_blockDiag_const {a b : Type*} (X : Matrix a b ℝ) :
    blockDiagonal' (fun _ : ι => X) = exKron (1 : Matrix ι ι ℝ) X := by
  ext ⟨i, r⟩ ⟨h, j⟩
  by_cases hih : i = h
  · subst hih
    simp [exKron]
  · rw [blockDiagonal'_apply_ne (fun _ : ι => X) r j hih]
    simp [exKron, Matrix.one_apply_ne hih]

/-- `(I ⊗ X)(A ⊗ B)(I ⊗ X)' = A ⊗ XBX'`. -/
theorem ex_kron_sandwich {nn k : Type*} [Fintype k] (X : Matrix nn k ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * exKron A B * exKron (1 : Matrix ι ι ℝ) Xᵀ =
      exKron A (X * B * Xᵀ) := by
  rw [ex_kron_transpose, transpose_one, transpose_transpose, ex_kron_mul, ex_kron_mul,
    Matrix.one_mul, Matrix.mul_one]

/-! ### Exercise 1: the data-matrix representation of 3SLS -/


variable {Ω : Type*} {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, Analytical Exercise 1, p. 308: the `Mn × Σₘ Lₘ` block-diagonal
`Z = diag(Z₁, …, Z_M)` of the first `n` observations. -/
def exZ (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ _ : ι, Fin n) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => dataX (z m) n ω

/-- Hayashi, Analytical Exercise 1, p. 308: the stacked `Mn`-vector `y = (y₁', …, y_M')'`. -/
def exY (y : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : (Σ _ : ι, Fin n) → ℝ := fun p => y p.1 p.2 ω

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- `X'Z = n S_xz`. -/
theorem ex_XtZ {l : Type*} (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) : (dataX x n ω).transpose * dataX z n ω = (n : ℝ) • sxz x z n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply, Matrix.smul_apply,
    gset_sxz_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * z i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- `S_xz = X'Z/n`. -/
theorem ex_sxz_eq {l : Type*} {n : ℕ} (hn : n ≠ 0) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (ω : Ω) :
    sxz x z n ω = (n : ℝ)⁻¹ • ((dataX x n ω).transpose * dataX z n ω) := by
  rw [ex_XtZ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
omit [Fintype k] in
/-- `S_xx = X'X/n`. -/
theorem ex_sxx_eq {n : ℕ} (hn : n ≠ 0) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) :
    sxx x n ω = (n : ℝ)⁻¹ • ((dataX x n ω).transpose * dataX x n ω) := by
  rw [homo_XtX, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `s_xy = X'y/n`. -/
theorem ex_sxy_eq {n : ℕ} (hn : n ≠ 0) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (ω : Ω) : (sxy y x n ω).ofLp = (n : ℝ)⁻¹ • ((dataX x n ω).transpose *ᵥ dataY y n ω) := by
  rw [homo_Xty, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [∀ m, DecidableEq (ll m)] in
omit [(m : ι) → Fintype (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, hint (p. 309): `S_xz = (I_M ⊗ X)'Z/n`. -/
theorem ex_meSxz {n : ℕ} (hn : n ≠ 0) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω) :
    meSxz (fun _ => xc) z n ω =
      (n : ℝ)⁻¹ • (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose * exZ z n ω) := by
  rw [exZ, ex_one_kron_blockDiag, ← blockDiagonal'_smul, meSxz]
  congr 1
  funext m
  rw [Pi.smul_apply, ex_sxz_eq hn]

omit [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, hint (p. 309): `s_xy = (I_M ⊗ X)'y/n`. -/
theorem ex_meSxy {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (ω : Ω) : meSxy (kk := fun _ => k) y (fun _ => xc) n ω = (n : ℝ)⁻¹ •
      WithLp.toLp 2 (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose *ᵥ exY y n ω) := by
  ext ⟨m, a⟩
  change sxy (y m) xc n ω a = (n : ℝ)⁻¹ *
    (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose *ᵥ exY y n ω) ⟨m, a⟩
  rw [ex_kron_mulVec, Finset.sum_eq_single m
    (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
    one_mul]
  have h := congrFun (ex_sxy_eq hn (y m) xc ω) a
  exact h

omit [∀ m, DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: Assumption 4.1 in data form, `y = Zδ + ε`. -/
theorem exercise_4_1_a (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (δ : (m : ι) → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    exY y n ω = exZ z n ω *ᵥ (meStack δ).ofLp +
      exY (fun m => olsErr (y m) (z m) (δ m)) n ω := by
  funext ⟨m, i⟩
  have h := congrFun (part_blockDiagonal_mulVec (fun m => dataX (z m) n ω) (meStack δ).ofLp m) i
  simp only [partVec] at h
  rw [Pi.add_apply, exZ, h]
  simp only [exY, olsErr, dataX, meStack, Matrix.mulVec, dotProduct, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have e : ∑ x, (δ m).ofLp x * (z m (i : ℕ) ω).ofLp x =
      ∑ x, (z m (i : ℕ) ω).ofLp x * partVec (fun p => (δ p.fst).ofLp p.snd) m x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  ring

omit [∀ m, DecidableEq (ll m)] in
omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, p. 308: `Ŝ` of (4.5.10) is `Σ̂ ⊗ X'X/n`. -/
theorem exercise_4_1_b {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω) :
    tslsShat y z xc δhat n ω =
      kronS (meSigmaHat y z δhat n ω) ((n : ℝ)⁻¹ • ((dataX xc n ω).transpose * dataX xc n ω)) := by
  rw [← ex_sxx_eq hn]
  rfl

omit [∀ m, DecidableEq (ll m)] in
omit [DecidableEq k] in
/-- `(I ⊗ X)'` applied to the stacked residual, for the 3SLS algebra. -/
theorem ex_core {nn q : Type*} [Fintype nn] [Fintype q] [DecidableEq q] (X : Matrix nn k ℝ)
    (Z : Matrix (Σ _ : ι, nn) q ℝ) (W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)
    (v : (Σ _ : ι, nn) → ℝ) :
    (gmmCoef (exKron (1 : Matrix ι ι ℝ) Xᵀ * Z) W
      (WithLp.toLp 2 (exKron (1 : Matrix ι ι ℝ) Xᵀ *ᵥ v))).ofLp =
      (Zᵀ * ((exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * W * exKron (1 : Matrix ι ι ℝ) Xᵀ) * Z)⁻¹ *ᵥ
        ((Zᵀ * ((exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * W * exKron (1 : Matrix ι ι ℝ) Xᵀ)) *ᵥ v) := by
  simp only [gmmCoef, mulVecE, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Hayashi, Analytical Exercise 1, p. 308: the 3SLS estimator in data form,
`δ̂_3SLS = [Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹Z'(Σ̂⁻¹ ⊗ P)y` with `P = X(X'X)⁻¹X'`, whenever `Σ̂` and `X'X` are
nonsingular. -/
theorem exercise_4_1_c {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    (tslsEst y z xc δhat n ω).ofLp =
      ((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) * exZ z n ω)⁻¹ *ᵥ
        (((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω))) *ᵥ
          exY y n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsEst, meEst, lgmmEst]
  simp only
  rw [ex_meSxz hn, ex_meSxy hn, exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc,
    tsls_gmmCoef_scale _ _ _ hc (inv_ne_zero hc), ← ex_kronS_eq, kronS_inv hS hX, ex_core,
    ex_kronS_eq, ex_kron_sandwich, ex_kronS_eq, projMat]

/-- Hayashi, Analytical Exercise 1, p. 308: `Avar̂(δ̂_3SLS) = (S_xz'Ŝ⁻¹S_xz)⁻¹ =
n·[Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹`. -/
theorem exercise_4_1_avar {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    ((meSxz (fun _ => xc) z n ω)ᵀ * (tslsShat y z xc δhat n ω)⁻¹ * meSxz (fun _ => xc) z n ω)⁻¹ =
      (n : ℝ) • ((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) *
        exZ z n ω)⁻¹ := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set G := exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose
  set W := (kronS (meSigmaHat y z δhat n ω) ((dataX xc n ω).transpose * dataX xc n ω))⁻¹
  have hW : (tslsShat y z xc δhat n ω)⁻¹ = ((n : ℝ)⁻¹)⁻¹ • W := by
    rw [exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc]
    rfl
  have e : ((n : ℝ)⁻¹ • (G * exZ z n ω))ᵀ * (((n : ℝ)⁻¹)⁻¹ • W) * ((n : ℝ)⁻¹ • (G * exZ z n ω)) =
      (n : ℝ)⁻¹ • ((exZ z n ω)ᵀ * (Gᵀ * W * G) * exZ z n ω) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.transpose_mul, Matrix.mul_assoc]
    congr 1
    field_simp
  rw [ex_meSxz hn, hW, e, homo_inv_smul hc, inv_inv, show W = _ from kronS_inv hS hX,
    ex_kronS_eq, show Gᵀ * exKron _ _ * G = _ from ex_kron_sandwich (dataX xc n ω) _ _,
    ex_kronS_eq, projMat]

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: `Âₘₕ` of (4.5.13) is `Zₘ'PZₕ/n`. -/
theorem exercise_4_1_A {n : ℕ} (hn : n ≠ 0) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) (m h : ι) :
    tslsAhat z xc n ω m h = (n : ℝ)⁻¹ •
      ((dataX (z m) n ω).transpose * projMat (dataX xc n ω) * dataX (z h) n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsAhat, ex_sxz_eq hn, ex_sxz_eq hn, ex_sxx_eq hn, homo_inv_smul hc]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, projMat, Matrix.mul_assoc]
  congr 1
  field_simp

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: `ĉₘₕ` of (4.5.14) is `Zₘ'Pyₕ/n`. -/
theorem exercise_4_1_chat {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    (m h : ι) :
    tslsChat y z xc n ω m h = (n : ℝ)⁻¹ •
      (((dataX (z m) n ω).transpose * projMat (dataX xc n ω)) *ᵥ dataY (y h) n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsChat, ex_sxz_eq hn, ex_sxy_eq hn, ex_sxx_eq hn, homo_inv_smul hc]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, projMat, Matrix.mul_assoc,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  congr 1
  field_simp

/-- Hayashi, Analytical Exercise 1, p. 308: Hansen's `J` for 3SLS in data form,
`J(δ̂_3SLS, Ŝ⁻¹) = (y − Zδ̂_3SLS)'(Σ̂⁻¹ ⊗ P)(y − Zδ̂_3SLS)`. -/
theorem exercise_4_1_J {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    lgmmJ (meSxz (fun _ => xc) z) (tslsShat y z xc δhat) (tslsShat y z xc δhat)
        (meSxy (kk := fun _ => k) y (fun _ => xc)) n ω =
      (exY y n ω - exZ z n ω *ᵥ (tslsEst y z xc δhat n ω).ofLp) ⬝ᵥ
        (kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) *ᵥ
          (exY y n ω - exZ z n ω *ᵥ (tslsEst y z xc δhat n ω).ofLp)) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set d := tslsEst y z xc δhat n ω
  set G := exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose
  set K := kronS (meSigmaHat y z δhat n ω)⁻¹ ((dataX xc n ω).transpose * dataX xc n ω)⁻¹
  set u := exY y n ω - exZ z n ω *ᵥ d.ofLp
  have hd : lgmmEst (meSxz (fun _ => xc) z) (fun n ω => (tslsShat y z xc δhat n ω)⁻¹)
      (meSxy (kk := fun _ => k) y (fun _ => xc)) n ω = d := rfl
  have hW : (tslsShat y z xc δhat n ω)⁻¹ = ((n : ℝ)⁻¹)⁻¹ • K := by
    rw [exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc, ← ex_kronS_eq,
      kronS_inv hS hX]
  have hres : meSxy (kk := fun _ => k) y (fun _ => xc) n ω -
      mulVecE (meSxz (fun _ => xc) z n ω) d = (n : ℝ)⁻¹ • WithLp.toLp 2 (G *ᵥ u) := by
    rw [ex_meSxy hn, ex_meSxz hn]
    ext p
    simp only [mulVecE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
      Pi.smul_apply, u, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, G, mul_sub]
  have hK : Gᵀ * K * G = kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) := by
    rw [ex_kronS_eq]
    exact (ex_kron_sandwich (dataX xc n ω) _ _).trans (by rw [projMat])
  have hq : (K *ᵥ (G *ᵥ u)) ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ ((Gᵀ * K * G) *ᵥ u) := by
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Gᵀ, Matrix.vecMul_transpose]
  rw [lgmmJ, hd, jStat, hres, hW, ← hK, ← hq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mulVecE, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, star_trivial,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

/-! ### Exercise 2: SUR, random effects and pooled OLS in data form -/

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
omit [Fintype ι] [(m : ι) → Fintype (ll m)] in
/-- Under the SUR assumption (4.5.18), `Zₘ = XDₘ`. -/
theorem ex_dataX_surZ (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (m : ι) (n : ℕ) (ω : Ω) : dataX (surZ D xc m) n ω = dataX xc n ω * D m := by
  ext i j
  simp only [dataX, surZ, mulVecE, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- If `BMₘ = Mₘ` for every block, `(A ⊗ B)·diag(Mₘ) = (A ⊗ I)·diag(Mₘ)`. -/
theorem ex_kron_P {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix ι ι ℝ) (B : Matrix a a ℝ)
    (M : (m : ι) → Matrix a (ll m) ℝ) (hM : ∀ m, B * M m = M m) :
    exKron A B * blockDiagonal' M = exKron A 1 * blockDiagonal' M := by
  rw [ex_kron_blockDiag, ex_kron_blockDiag]
  simp only [hM, Matrix.one_mul]

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- If `P' = P` and `PMₘ = Mₘ`, `diag(Mₘ)'(A ⊗ P) = diag(Mₘ)'(A ⊗ I)`. -/
theorem ex_kron_P_left {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix ι ι ℝ)
    (B : Matrix a a ℝ) (hB : Bᵀ = B) (M : (m : ι) → Matrix a (ll m) ℝ)
    (hM : ∀ m, B * M m = M m) :
    (blockDiagonal' M)ᵀ * exKron A B = (blockDiagonal' M)ᵀ * exKron A 1 := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ex_kron_transpose,
    ex_kron_transpose, hB, transpose_one]
  exact ex_kron_P Aᵀ B M hM

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit [Fintype ι] [(m : ι) → Fintype (ll m)] in
/-- Hayashi, Analytical Exercise 2(a), p. 309: under the SUR assumption `PZₘ = Zₘ`, so
`Âₘₕ = Zₘ'PZₕ/n = Zₘ'Zₕ/n` and `ĉₘₕ = Zₘ'Pyₕ/n = Zₘ'yₕ/n` (with Exercise 1 this is (4.5.13′) and
(4.5.14′), `eq_4_5_13'` and `eq_4_5_14'`). -/
theorem exercise_4_2_a (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) (m h : ι)
    (v : Fin n → ℝ) :
    projMat (dataX xc n ω) * dataX (surZ D xc m) n ω = dataX (surZ D xc m) n ω ∧
    (dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω) * dataX (surZ D xc h) n ω =
      (dataX (surZ D xc m) n ω).transpose * dataX (surZ D xc h) n ω ∧
    ((dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω)) *ᵥ v =
      (dataX (surZ D xc m) n ω).transpose *ᵥ v := by
  have hP : ∀ m, projMat (dataX xc n ω) * dataX (surZ D xc m) n ω = dataX (surZ D xc m) n ω :=
    fun m => by rw [ex_dataX_surZ, ← Matrix.mul_assoc, idem_projMat_mul_self _ hX]
  have hPt : (dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω) =
      (dataX (surZ D xc m) n ω).transpose := by
    conv_lhs => rw [← idem_projMat_transpose (dataX xc n ω), ← Matrix.transpose_mul, hP]
  refine ⟨hP m, by rw [hPt], by rw [hPt]⟩

/-- Hayashi, Analytical Exercise 2(b), p. 309: the SUR estimator in data form,
`[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y`, with `Avar̂ = n·[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹`. -/
theorem exercise_4_2_b {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    (surEst y D xc n ω).ofLp =
      ((exZ (surZ D xc) n ω)ᵀ * kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 *
        exZ (surZ D xc) n ω)⁻¹ *ᵥ (((exZ (surZ D xc) n ω)ᵀ *
          kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1) *ᵥ exY y n ω) ∧
    ((meSxz (fun _ => xc) (surZ D xc) n ω)ᵀ *
        (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
          meSxz (fun _ => xc) (surZ D xc) n ω)⁻¹ =
      (n : ℝ) • ((exZ (surZ D xc) n ω)ᵀ *
        kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 *
          exZ (surZ D xc) n ω)⁻¹ := by
  have hP := fun m => (exercise_4_2_a D xc n ω hX m m (fun _ => 0)).1
  have key : (exZ (surZ D xc) n ω)ᵀ *
      kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ (projMat (dataX xc n ω)) =
      (exZ (surZ D xc) n ω)ᵀ *
        kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 :=
    ex_kron_P_left _ _ (idem_projMat_transpose _) _ hP
  refine ⟨?_, ?_⟩
  · rw [surEst, exercise_4_1_c hn _ _ _ _ _ hS hX, key]
  · rw [exercise_4_1_avar hn _ _ _ _ _ hS hX, key]

/-- Hayashi, Analytical Exercise 2(c), p. 309: with `zᵢₘ = xᵢ` for all `m`, `Z = I_M ⊗ X` and SUR
(for any nonsingular `Σ̂`) is the multivariate regression `[I_M ⊗ (X'X)⁻¹X']y`, whose `m`-th block
is `(X'X)⁻¹X'yₘ` (see also `mvr_ols`). -/
theorem exercise_4_2_c {nn : Type*} [Fintype nn] [DecidableEq nn] (A : Matrix ι ι ℝ)
    (X : Matrix nn k ℝ) (hA : A.det ≠ 0) (hX : (Xᵀ * X).det ≠ 0) (v : (Σ _ : ι, nn) → ℝ) :
    ((exKron (1 : Matrix ι ι ℝ) X)ᵀ * exKron A⁻¹ 1 * exKron (1 : Matrix ι ι ℝ) X)⁻¹ *
        ((exKron (1 : Matrix ι ι ℝ) X)ᵀ * exKron A⁻¹ 1) =
      exKron (1 : Matrix ι ι ℝ) ((Xᵀ * X)⁻¹ * Xᵀ) ∧
    ∀ m a, (exKron (1 : Matrix ι ι ℝ) ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ v) ⟨m, a⟩ =
      (((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ fun i => v ⟨m, i⟩) a := by
  have hAi : A⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hA)).ne_zero
  refine ⟨?_, fun m a => ?_⟩
  · rw [ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← ex_kronS_eq, kronS_inv hAi hX,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), ex_kronS_eq, ex_kron_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]
  · rw [ex_kron_mulVec, Finset.sum_eq_single m
      (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
      one_mul]

/-- Hayashi, Analytical Exercise 2, p. 309: the `Mn × L` matrix `Z = [Z₁; …; Z_M]` (∗) of the
common-coefficient model, rows ordered by equation and then by observation. -/
def exZc {l : Type*} (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix (Σ _ : ι, Fin n) l ℝ :=
  Matrix.of fun p j => z p.1 p.2 ω j

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, (A.8): `Z'(A ⊗ Iₙ)Z = ∑ₘ ∑ₕ aₘₕZₘ'Zₕ` for the stacked `Z`. -/
theorem ex_Zc_quad {l : Type*} (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (A : Matrix ι ι ℝ) : (exZc z n ω)ᵀ * exKron A 1 * exZc z n ω =
      ∑ m, ∑ h, A m h • ((dataX (z m) n ω).transpose * dataX (z h) n ω) := by
  rw [part_stacked_transpose_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  have e : partBlock (exKron A (1 : Matrix (Fin n) (Fin n) ℝ)) m h =
      A m h • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [partBlock, exKron, Matrix.one_apply]
  rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rfl

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `Z'(A ⊗ Iₙ)y = ∑ₘ ∑ₕ aₘₕZₘ'yₕ` for the stacked `Z`. -/
theorem ex_Zc_vec {l : Type*} (y : ι → ℕ → Ω → ℝ)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (A : Matrix ι ι ℝ) :
    ((exZc z n ω)ᵀ * exKron A 1) *ᵥ exY y n ω =
      ∑ m, ∑ h, A m h • ((dataX (z m) n ω).transpose *ᵥ dataY (y h) n ω) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, exZc, exKron,
    Matrix.of_apply, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dataX,
    dataY, exY, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun i _ => by ring

omit [∀ m, DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 2(d), p. 309: the random-effects estimator (4.6.8) in data form,
`[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y` with `Z` as in (∗), and the `Avar̂` (4.6.10),
`(∑ₘ ∑ₕ σ̂ᵐʰS_{zₘzₕ})⁻¹ = n·[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹`: the SUR formulas of (b). -/
theorem exercise_4_2_d {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (reEst y D xc Sh n ω).ofLp =
      ((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 *
        exZc (surZ (ll := fun _ => l) D xc) n ω)⁻¹ *ᵥ
        (((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1) *ᵥ exY y n ω) ∧
    (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹ =
      (n : ℝ) • ((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 *
        exZc (surZ (ll := fun _ => l) D xc) n ω)⁻¹ := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set z := surZ (ll := fun _ => l) D xc
  have hq : ∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 * exZc z n ω) := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxz_eq hn, smul_comm]
  have hv : ∑ m, ∑ h, (Sh n ω)⁻¹ m h • (sxy (y h) (z m) n ω).ofLp =
      (n : ℝ)⁻¹ • (((exZc z n ω)ᵀ * exKron (Sh n ω)⁻¹ 1) *ᵥ exY y n ω) := by
    rw [ex_Zc_vec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxy_eq hn, smul_comm]
  refine ⟨?_, ?_⟩
  · rw [reEst_eq y D xc Sh n ω hS hxx]
    change (∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (z m) (z h) n ω)⁻¹ *ᵥ
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h • (sxy (y h) (z m) n ω).ofLp) = _
    rw [hq, hv, homo_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_inv, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  · rw [hq, homo_inv_smul hc, inv_inv]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `Z'Z = ∑ₘ Zₘ'Zₘ` and `Z'y = ∑ₘ Zₘ'yₘ` for the stacked `Z`. -/
theorem ex_Zc_one {l : Type*} (y : ι → ℕ → Ω → ℝ)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (exZc z n ω)ᵀ * exZc z n ω = ∑ m, (dataX (z m) n ω).transpose * dataX (z m) n ω ∧
    (exZc z n ω)ᵀ *ᵥ exY y n ω = ∑ m, (dataX (z m) n ω).transpose *ᵥ dataY (y m) n ω := by
  classical
  have e1 : exKron (1 : Matrix ι ι ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← ex_kronS_eq, kronS_one]
  have h1 := ex_Zc_quad z n ω 1
  have h2 := ex_Zc_vec y z n ω 1
  rw [e1, Matrix.mul_one, pooled_sum_one] at h1 h2
  exact ⟨h1, h2⟩

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 2(e), p. 310: pooled OLS (4.6.11) is `(Z'Z)⁻¹Z'y`, and its
`Avar̂` (4.6.14) is `n·(Z'Z)⁻¹[Z'(Σ̂ ⊗ Iₙ)Z](Z'Z)⁻¹`. -/
theorem exercise_4_2_e {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (Sh : Matrix ι ι ℝ) (ω : Ω) :
    (pooledEst y z n ω).ofLp =
      ((exZc z n ω)ᵀ * exZc z n ω)⁻¹ *ᵥ ((exZc z n ω)ᵀ *ᵥ exY y n ω) ∧
    (∑ m, sxx (z m) n ω)⁻¹ * (∑ m, ∑ h, Sh m h • sxz (z m) (z h) n ω) * (∑ m, sxx (z m) n ω)⁻¹ =
      (n : ℝ) • (((exZc z n ω)ᵀ * exZc z n ω)⁻¹ * ((exZc z n ω)ᵀ * exKron Sh 1 * exZc z n ω) *
        ((exZc z n ω)ᵀ * exZc z n ω)⁻¹) := by
  classical
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  obtain ⟨h1, h2⟩ := ex_Zc_one y z n ω
  have hxx : ∑ m, sxx (z m) n ω = (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exZc z n ω) := by
    rw [h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => ex_sxx_eq hn _ _
  have hxy : (∑ m, sxy (y m) (z m) n ω).ofLp = (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ *ᵥ exY y n ω) := by
    rw [h2, Finset.smul_sum, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun m _ => ex_sxy_eq hn _ _ _
  have hq : ∑ m, ∑ h, Sh m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exKron Sh 1 * exZc z n ω) := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxz_eq hn, smul_comm]
  refine ⟨?_, ?_⟩
  · change (∑ m, sxx (z m) n ω)⁻¹ *ᵥ (∑ m, sxy (y m) (z m) n ω).ofLp = _
    rw [hxx, hxy, homo_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_inv,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  · rw [hxx, hq, homo_inv_smul hc, inv_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp

/-- Reordering the stacked rows from (equation, observation) to (observation, equation). -/
def exReorder (n : ℕ) : (Σ _ : Fin n, ι) ≃ (Σ _ : ι, Fin n) :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 2(f), p. 310: with the rows ordered first by observation, the
random-effects and pooled-OLS formulas hold with `Σ̂ ⊗ Iₙ` replaced by `Iₙ ⊗ Σ̂`:
`Z̃'(Iₙ ⊗ A)Z̃ = Z'(A ⊗ Iₙ)Z` and `Z̃'(Iₙ ⊗ A)ỹ = Z'(A ⊗ Iₙ)y` for the reordered `Z̃`, `ỹ`. -/
theorem exercise_4_2_f {l : Type*} {n : ℕ} (Z : Matrix (Σ _ : ι, Fin n) l ℝ)
    (A : Matrix ι ι ℝ) (v : (Σ _ : ι, Fin n) → ℝ) :
    (Z.submatrix (exReorder n) id)ᵀ * exKron (1 : Matrix (Fin n) (Fin n) ℝ) A *
        Z.submatrix (exReorder n) id = Zᵀ * exKron A 1 * Z ∧
    ((Z.submatrix (exReorder n) id)ᵀ * exKron (1 : Matrix (Fin n) (Fin n) ℝ) A) *ᵥ
        (v ∘ exReorder n) = (Zᵀ * exKron A 1) *ᵥ v := by
  have hK : (exKron A (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (exReorder n) (exReorder n) =
      exKron (1 : Matrix (Fin n) (Fin n) ℝ) A := by
    ext p q
    simp only [Matrix.submatrix_apply, exKron, Matrix.of_apply, exReorder, Equiv.trans_apply,
      Equiv.sigmaEquivProd_apply, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
      Prod.fst_swap, Prod.snd_swap]
    ring
  rw [← hK, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.submatrix_mulVec_equiv]
  refine ⟨rfl, ?_⟩
  funext p
  simp [Function.comp_def]

/-! ### Exercise 7: 2SLS and 3SLS with common regressors and instruments -/

omit [DecidableEq k] in
/-- Hayashi, Analytical Exercise 7(a), p. 314: with `S_xz = I_M ⊗ B` and the weight
`Ŵ = Σ̂⁻¹ ⊗ C`, the GMM estimator is `[I_M ⊗ (B'CB)⁻¹B'C]s_xy`: equation-by-equation GMM with the
weight `C`. -/
theorem exercise_4_7_a {l : Type*} [Fintype l] [DecidableEq l] (Sg : Matrix ι ι ℝ)
    (B : Matrix k l ℝ) (C : Matrix k k ℝ) (b : EuclideanSpace ℝ (Σ _ : ι, k)) (hS : Sg.det ≠ 0)
    (hB : (Bᵀ * C * B).det ≠ 0) :
    gmmCoef (exKron (1 : Matrix ι ι ℝ) B) (exKron Sg⁻¹ C) b =
      mulVecE (exKron (1 : Matrix ι ι ℝ) ((Bᵀ * C * B)⁻¹ * Bᵀ * C)) b := by
  have hSi : Sg⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
  have h1 : (exKron (1 : Matrix ι ι ℝ) B)ᵀ * exKron Sg⁻¹ C * exKron (1 : Matrix ι ι ℝ) B =
      exKron Sg⁻¹ (Bᵀ * C * B) := by
    rw [ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have h2 : (exKron Sg⁻¹ (Bᵀ * C * B))⁻¹ = exKron Sg (Bᵀ * C * B)⁻¹ := by
    rw [← ex_kronS_eq, kronS_inv hSi hB,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
    rfl
  rw [gmmCoef, h1, h2, ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]

/-- Hayashi, Analytical Exercise 7(a), p. 314: when every equation has the same regressors
`zᵢ` and instruments `xᵢ`, 3SLS is numerically equation-by-equation 2SLS (when `Σ̂`, `S_xx` and
`S_xz'S_xx⁻¹S_xz` are nonsingular). -/
theorem exercise_4_7_a' {l : Type*} [Fintype l] [DecidableEq l] (y : ι → ℕ → Ω → ℝ)
    (zc : ℕ → Ω → EuclideanSpace ℝ l) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat (ll := fun _ => l) y (fun _ => zc) δhat n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0)
    (hB : ((sxz xc zc n ω)ᵀ * (sxx xc n ω)⁻¹ * sxz xc zc n ω).det ≠ 0) (m : ι) (a : l) :
    tslsEst (ll := fun _ => l) y (fun _ => zc) xc δhat n ω ⟨m, a⟩ = tsls (y m) zc xc n ω a := by
  have hA : meSxz (kk := fun _ => k) (ll := fun _ => l) (fun _ => xc) (fun _ => zc) n ω =
      exKron (1 : Matrix ι ι ℝ) (sxz xc zc n ω) :=
    ex_blockDiag_const (sxz xc zc n ω)
  have hW : (tslsShat (ll := fun _ => l) y (fun _ => zc) xc δhat n ω)⁻¹ =
      exKron (meSigmaHat (ll := fun _ => l) y (fun _ => zc) δhat n ω)⁻¹ (sxx xc n ω)⁻¹ :=
    kronS_inv hS hxx
  rw [tslsEst, meEst, lgmmEst]
  simp only
  rw [hA, hW, exercise_4_7_a _ _ _ _ hS hB]
  change (exKron (1 : Matrix ι ι ℝ) _ *ᵥ _) ⟨m, a⟩ = _
  rw [ex_kron_mulVec, Finset.sum_eq_single m
    (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
    one_mul]
  rfl


/-- Hayashi, Analytical Exercise 7(b), p. 314: the instrument-selection matrix `B = (1, 0)'`
(`K = 2`, `L = 1`). -/
def exB7 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- A nonsingular, non-Kronecker factor `L = I + E/2`, `E` linking the first instrument of
equation 1 with the second instrument of equation 2. -/
noncomputable def exL7 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
  Matrix.of fun p q => (if p = q then 1 else 0) + (if p = ⟨0, 0⟩ ∧ q = ⟨1, 1⟩ then 1 / 2 else 0)

/-- `exL7` is injective. -/
theorem ex_L7_injective : Function.Injective exL7.mulVec := by
  intro u w h
  have h11 := congrFun h ⟨1, 1⟩
  have h00 := congrFun h ⟨0, 0⟩
  have h01 := congrFun h ⟨0, 1⟩
  have h10 := congrFun h ⟨1, 0⟩
  simp only [exL7, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
    Fin.sum_univ_two, Fin.isValue] at h11 h00 h01 h10
  norm_num at h11 h00 h01 h10
  funext ⟨m, a⟩
  fin_cases m <;> fin_cases a <;> simp <;> linarith

/-- Hayashi, Analytical Exercise 7(b), p. 314: without conditional homoskedasticity `Ŝ⁻¹` need not
be a Kronecker product, and then the efficient multiple-equation GMM estimator need not be
equation-by-equation 2SLS even with common regressors and instruments: with `S_xx = I₂`,
`S_xz = I₂ ⊗ (1, 0)'` and the positive definite `Ŵ = L'L`, the two differ at `s_xy = e₄`. -/
theorem exercise_4_7_b :
    (exL7ᵀ * exL7).PosDef ∧
    gmmCoef (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7) (exL7ᵀ * exL7)
        (WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 2 => if p = ⟨1, 1⟩ then 1 else 0) ≠
      mulVecE (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((exB7ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exB7)⁻¹ * exB7ᵀ *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 2 => if p = ⟨1, 1⟩ then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · have h := Matrix.PosDef.conjTranspose_mul_self exL7 ex_L7_injective
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · have hQ : (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7)ᵀ * (exL7ᵀ * exL7) *
        exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7 = 1 := by
      ext ⟨m, a⟩ ⟨h, b⟩
      fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
        simp [exKron, exB7, exL7, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    have hB : exB7ᵀ * exB7 = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      simp [exB7, Matrix.mul_apply]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) => v ⟨0, 0⟩) h
    simp only [gmmCoef, hQ, hB, inv_one, Matrix.one_mul, Matrix.mul_one, mulVecE] at h0
    simp [exKron, exB7, exL7, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two] at h0

/-! ### Exercise 10: adding a just-identified equation -/

/-- Hayashi, Analytical Exercise 10, p. 316: for a nonsingular `2 × 2` `Σ` with `σ₁₁ ≠ 0`,
`σ²² ≠ 0` and `σ¹¹ − σ¹²σ²¹/σ²² = 1/σ₁₁` (`σᵐʰ` the entries of `Σ⁻¹`). -/
theorem exercise_4_10_sigma (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sg.det ≠ 0)
    (h11 : Sg 0 0 ≠ 0) :
    Sg⁻¹ 1 1 ≠ 0 ∧ Sg⁻¹ 0 0 - Sg⁻¹ 0 1 * Sg⁻¹ 1 0 / Sg⁻¹ 1 1 = 1 / Sg 0 0 := by
  rw [Matrix.det_fin_two] at hS
  have e : Sg⁻¹ = (Sg 0 0 * Sg 1 1 - Sg 0 1 * Sg 1 0)⁻¹ •
      !![Sg 1 1, -Sg 0 1; -Sg 1 0, Sg 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Ring.inverse_eq_inv']
  rw [e]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨mul_ne_zero (inv_ne_zero hS) h11, ?_⟩
  field_simp

/-- Hayashi, Analytical Exercise 10(b), p. 316: if `#zᵢ₂ = #xᵢ` (`E(xᵢzᵢ₂') = R` square and
nonsingular), `A₁₂A₂₂⁻¹A₂₁ = A₁₁`, where `Aₘₕ = E(zᵢₘxᵢ')E(xᵢxᵢ')⁻¹E(xᵢzᵢₕ')` with
`E(xᵢzᵢ₁') = Q` and `C = E(xᵢxᵢ')⁻¹`. -/
theorem exercise_4_10_A {k l₁ : Type*} [Fintype k] [DecidableEq k] (Q : Matrix k l₁ ℝ)
    (R C : Matrix k k ℝ)
    (hR : R.det ≠ 0) (hC : C.det ≠ 0) :
    Qᵀ * C * R * (Rᵀ * C * R)⁻¹ * (Rᵀ * C * Q) = Qᵀ * C * Q := by
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hR
  have hRt : IsUnit Rᵀ.det := by rw [det_transpose]; exact hRu
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hRu, Matrix.mul_nonsing_inv_cancel_left _ _ hCu,
    Matrix.nonsing_inv_mul_cancel_left _ _ hRt]

/-- Hayashi, Analytical Exercise 10(a), p. 315: under conditional homoskedasticity the 2SLS
asymptotic variance of the first equation, `(Σ_xz'(σ₁₁Σ_xx)⁻¹Σ_xz)⁻¹`, is `σ₁₁A₁₁⁻¹` with
`A₁₁ = Σ_xz'Σ_xx⁻¹Σ_xz`. -/
theorem exercise_4_10_a {k l₁ : Type*} [Fintype k] [DecidableEq k] [Fintype l₁] [DecidableEq l₁]
    (Q : Matrix k l₁ ℝ)
    (Sxx : Matrix k k ℝ) {s : ℝ} (hs : s ≠ 0) :
    (Qᵀ * (s • Sxx)⁻¹ * Q)⁻¹ = s • (Qᵀ * Sxx⁻¹ * Q)⁻¹ := by
  rw [homo_inv_smul hs, Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hs), inv_inv]

/-- Hayashi, Analytical Exercise 10(b), p. 316: adding a just-identified second equation does not
change the asymptotic variance of the first equation's 3SLS coefficients: the upper-left block of
the inverse of `[σᵐʰAₘₕ]` is `σ₁₁A₁₁⁻¹`, the 2SLS asymptotic variance of (a). -/
theorem exercise_4_10_b {k l₁ : Type*} [Fintype k] [DecidableEq k] [Fintype l₁] [DecidableEq l₁]
    (Q : Matrix k l₁ ℝ)
    (R C : Matrix k k ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.det ≠ 0) (hC : C.det ≠ 0)
    (hA : (Qᵀ * C * Q).det ≠ 0) (hS : Sg.det ≠ 0) (h11 : Sg 0 0 ≠ 0) :
    ((fromBlocks (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R)) (Sg⁻¹ 1 0 • (Rᵀ * C * Q))
      (Sg⁻¹ 1 1 • (Rᵀ * C * R)))⁻¹).toBlocks₁₁ = Sg 0 0 • (Qᵀ * C * Q)⁻¹ := by
  obtain ⟨h22, hσ⟩ := exercise_4_10_sigma Sg hS h11
  have hD : (Sg⁻¹ 1 1 • (Rᵀ * C * R)).det ≠ 0 := by
    rw [det_smul, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ h22) (mul_ne_zero (mul_ne_zero hR hC) hR)
  have hSchur : Sg⁻¹ 0 0 • (Qᵀ * C * Q) - Sg⁻¹ 0 1 • (Qᵀ * C * R) *
      (Sg⁻¹ 1 1 • (Rᵀ * C * R))⁻¹ * (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) = (1 / Sg 0 0) • (Qᵀ * C * Q) := by
    rw [homo_inv_smul h22]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [exercise_4_10_A Q R C hR hC, ← sub_smul, ← hσ]
    congr 1
    field_simp
  have hSd : ((1 / Sg 0 0) • (Qᵀ * C * Q)).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (one_div_ne_zero h11)) hA
  let i₂₂ : Invertible (Sg⁻¹ 1 1 • (Rᵀ * C * R)) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hD)
  let i₁ : Invertible (Sg⁻¹ 0 0 • (Qᵀ * C * Q) - Sg⁻¹ 0 1 • (Qᵀ * C * R) *
      ⅟(Sg⁻¹ 1 1 • (Rᵀ * C * R)) * (Sg⁻¹ 1 0 • (Rᵀ * C * Q))) :=
    invertibleOfIsUnitDet _ (by rw [invOf_eq_nonsing_inv, hSchur]; exact isUnit_iff_ne_zero.mpr hSd)
  let iF := fromBlocks₂₂Invertible (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R))
    (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) (Sg⁻¹ 1 1 • (Rᵀ * C * R))
  have f₂ := invOf_fromBlocks₂₂_eq (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R))
    (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) (Sg⁻¹ 1 1 • (Rᵀ * C * R))
  simp only [invOf_eq_nonsing_inv] at f₂
  rw [f₂, toBlocks_fromBlocks₁₁, hSchur, homo_inv_smul (one_div_ne_zero h11), one_div, inv_inv]

end Hayashi.MultipleEquationGMM
