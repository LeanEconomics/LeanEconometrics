/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Partitioned
import EMFMatrixAlgebra.Kronecker
import HAYFiniteSampleOLS.Moments

/-!
# Regression systems and systems least squares

Hansen, *Econometrics* (2022), §§11.2–11.4, pp. 307–311. There are `m` equations
`Yⱼ = Xⱼ'βⱼ + eⱼ`, indexed by a finite type `ι`; equation `j` has `kⱼ` regressors (`kk j`). The
sample has observations indexed by a finite type `n`. The data are the `n × kⱼ` regressor matrices
`Xⱼ` (`X j`) and the `n × m` matrix `Y` of dependent variables. The stacked coefficient vector
`β = (β₁', …, β_m')'` is indexed by the `Σ`-type `Σ j, kk j`.

Defined: the `m × k` block-diagonal regressor matrix `X̄ᵢ` of observation `i` (`sysXi`), the
stacked `mn × k` matrix `X̄` (`sysX`) and `mn`-vector `Y` (`sysY`), the systems least-squares
estimator (11.4) (`sysLS`, on a stacked dependent vector `sysLSv`), equation-by-equation OLS
(`eqOLS`), the residual covariance estimator (11.5) (`sysSigmaHat`) and the observation-block
covariance `diag(Σ₁, …, Σₙ)` of the stacked error (`obsBlock`).

Proved:
* `X̄'X̄ = ∑ᵢ X̄ᵢ'X̄ᵢ = diag(Xⱼ'Xⱼ)` and `X̄'Y = ∑ᵢ X̄ᵢ'Yᵢ` with blocks `Xⱼ'Yⱼ` (p. 309);
* (11.4): systems least squares is equation-by-equation least squares (`eq_11_4`);
* common regressors: `X̄ᵢ = Iₘ ⊗ Xᵢ'` (`sys_common_kron`, p. 308) and (11.6) `B̂ = (X'X)⁻¹X'Y`
  (`eq_11_6`);
* §11.4: `β̂ − β = (X̄'X̄)⁻¹X̄'e` (`sys_centred`), unbiasedness (`sys_unbiased`), the conditional
  variance `(X̄'X̄)⁻¹(∑ᵢ X̄ᵢ'ΣᵢX̄ᵢ)(X̄'X̄)⁻¹` (`sys_var`), its homoskedastic form under (11.8)
  (`sys_var_homo`), and with common regressors `(I ⊗ (X'X)⁻¹)(∑ᵢ Σᵢ ⊗ XᵢXᵢ')(I ⊗ (X'X)⁻¹)`
  (`sys_var_common`) and `Σ ⊗ (X'X)⁻¹` (`sys_var_common_homo`).

The finite-sample moments are conditional on the regressors: the regressor matrices are fixed and
the stacked error is a random vector with mean zero and covariance `diag(Σ₁, …, Σₙ)` (the
book's "if the observations are mutually independent"), as in Hayashi's Chapter 1 (whose
`meanVec`, `varMat` and affine moment rules are used).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
open scoped Kronecker

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι] {kk : ι → Type*}
  [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)]

/-- Hansen, p. 307: the `m × k` block-diagonal regressor matrix `X̄ᵢ` of observation `i`, whose
row `j` carries `X_{ji}'` in the columns of `βⱼ`. -/
def sysXi (X : (j : ι) → Matrix n (kk j) ℝ) (i : n) : Matrix ι (Σ j, kk j) ℝ :=
  Matrix.of fun j p => if p.1 = j then X p.1 i p.2 else 0

/-- Hansen, p. 308: the stacked `mn × k` regressor matrix `X̄ = (X̄₁', …, X̄ₙ')'`. -/
def sysX (X : (j : ι) → Matrix n (kk j) ℝ) : Matrix (n × ι) (Σ j, kk j) ℝ :=
  Matrix.of fun q p => sysXi X q.1 q.2 p

/-- Hansen, p. 308: the stacked `mn`-vector `Y = (Y₁', …, Yₙ')'`. -/
def sysY (Y : Matrix n ι ℝ) : n × ι → ℝ := fun q => Y q.1 q.2

/-- Hansen, (11.4), p. 309, on a stacked dependent vector: `(X̄'X̄)⁻¹X̄'y`. -/
noncomputable def sysLSv (X : (j : ι) → Matrix n (kk j) ℝ) (y : n × ι → ℝ) :
    (Σ j, kk j) → ℝ :=
  ((sysX X)ᵀ * sysX X)⁻¹ *ᵥ ((sysX X)ᵀ *ᵥ y)

/-- Hansen, (11.4), p. 309: the systems least-squares estimator `β̂ = (X̄'X̄)⁻¹X̄'Y`. -/
noncomputable def sysLS (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) :
    (Σ j, kk j) → ℝ :=
  sysLSv X (sysY Y)

/-- Hansen, p. 308: equation-by-equation least squares `β̂ⱼ = (Xⱼ'Xⱼ)⁻¹Xⱼ'Yⱼ`. -/
noncomputable def eqOLS (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (j : ι) :
    kk j → ℝ :=
  ((X j)ᵀ * X j)⁻¹ *ᵥ ((X j)ᵀ *ᵥ fun i => Y i j)

/-- Hansen, (11.5), p. 310: `Σ̂ = n⁻¹ ∑ᵢ êᵢêᵢ'` with `êᵢ = Yᵢ − X̄ᵢb` at a coefficient `b`. -/
noncomputable def sysSigmaHat (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) : Matrix ι ι ℝ :=
  (Fintype.card n : ℝ)⁻¹ • ∑ i, vecMulVec (Y i - sysXi X i *ᵥ b) (Y i - sysXi X i *ᵥ b)

/-- Hansen, p. 310: the covariance `diag(Σ₁, …, Σₙ)` of the stacked error of mutually
independent observations. -/
def obsBlock (S : n → Matrix ι ι ℝ) [DecidableEq n] : Matrix (n × ι) (n × ι) ℝ :=
  Matrix.of fun q q' => if q.1 = q'.1 then S q.1 q.2 q'.2 else 0

omit [Fintype n] [Fintype ι] [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)] in
theorem sys_xi_apply (X : (j : ι) → Matrix n (kk j) ℝ) (i : n) (j : ι) (j' : ι) (a : kk j') :
    sysXi X i j ⟨j', a⟩ = if j' = j then X j' i a else 0 := rfl

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- Hansen, p. 309: `X̄'X̄ = ∑ᵢ X̄ᵢ'X̄ᵢ`. -/
theorem sys_gram_eq_sum (X : (j : ι) → Matrix n (kk j) ℝ) :
    (sysX X)ᵀ * sysX X = ∑ i, (sysXi X i)ᵀ * sysXi X i := by
  ext p q
  simp only [mul_apply, transpose_apply, sysX, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- Hansen, p. 309: `X̄'Y = ∑ᵢ X̄ᵢ'Yᵢ`. -/
theorem sys_moment_eq_sum (X : (j : ι) → Matrix n (kk j) ℝ) (y : n × ι → ℝ) :
    (sysX X)ᵀ *ᵥ y = ∑ i, (sysXi X i)ᵀ *ᵥ fun j => y (i, j) := by
  ext p
  simp only [mulVec, dotProduct, transpose_apply, sysX, of_apply, Fintype.sum_prod_type,
    Finset.sum_apply]

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- Hansen, p. 309: `X̄'X̄ = diag(∑ᵢ X_{1i}X_{1i}', …, ∑ᵢ X_{mi}X_{mi}') = diag(Xⱼ'Xⱼ)`. -/
theorem sys_gram_blockDiag (X : (j : ι) → Matrix n (kk j) ℝ) :
    (sysX X)ᵀ * sysX X = blockDiagonal' fun j => (X j)ᵀ * X j := by
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [mul_apply, transpose_apply, sysX, of_apply, Fintype.sum_prod_type, sys_xi_apply,
    blockDiagonal'_apply]
  by_cases h : a = b
  · subst h
    simp only [dite_true, cast_eq]
    rw [Finset.sum_comm]
    simp
  · simp only [h, dite_false]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases ha : a = l
    · subst ha; simp [Ne.symm h]
    · simp [ha]

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- Hansen, p. 309: the `j`-th block of `X̄'Y` is `∑ᵢ X_{ji}Y_{ji} = Xⱼ'Yⱼ`. -/
theorem sys_moment_block (X : (j : ι) → Matrix n (kk j) ℝ) (y : n × ι → ℝ) (j : ι) :
    partVec ((sysX X)ᵀ *ᵥ y) j = (X j)ᵀ *ᵥ fun i => y (i, j) := by
  ext a
  simp only [partVec, mulVec, dotProduct, transpose_apply, sysX, of_apply,
    Fintype.sum_prod_type, sys_xi_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

omit [Fintype n] [∀ j, DecidableEq (kk j)] in
/-- The stacked regression function: `(X̄β)ᵢⱼ = X_{ji}'βⱼ`. -/
theorem sys_mulVec_apply (X : (j : ι) → Matrix n (kk j) ℝ) (b : (Σ j, kk j) → ℝ) (i : n)
    (j : ι) : (sysX X *ᵥ b) (i, j) = X j i ⬝ᵥ partVec b j := by
  simp only [mulVec, dotProduct, sysX, of_apply, sys_xi_apply, Fintype.sum_sigma, partVec]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · simp

/-- **Hansen, (11.4)** (p. 309): systems least squares `(∑ᵢ X̄ᵢ'X̄ᵢ)⁻¹(∑ᵢ X̄ᵢ'Yᵢ)` is the stacked
vector of the equation-by-equation least-squares estimators `β̂ⱼ = (Xⱼ'Xⱼ)⁻¹Xⱼ'Yⱼ`. -/
theorem eq_11_4 (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (hX : ∀ j, ((X j)ᵀ * X j).det ≠ 0) :
    sysLS X Y = (∑ i, (sysXi X i)ᵀ * sysXi X i)⁻¹ *ᵥ ∑ i, (sysXi X i)ᵀ *ᵥ Y i ∧
      ∀ j, partVec (sysLS X Y) j = eqOLS X Y j := by
  refine ⟨?_, fun j => ?_⟩
  · rw [sysLS, sysLSv, sys_gram_eq_sum, sys_moment_eq_sum]
    rfl
  · rw [sysLS, sysLSv, sys_gram_blockDiag, part_blockDiagonal_inv _ hX,
      part_blockDiagonal_mulVec, sys_moment_block]
    rfl

/-! ### Common regressors -/

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype n] [Fintype ι] [Fintype k] [DecidableEq k] in
/-- Hansen, p. 308: with common regressors `Xⱼ = X`, `X̄ᵢ = Iₘ ⊗ Xᵢ'` (with the stacked index
`Σ _ : ι, k` identified with `ι × k`). -/
theorem sys_common_kron (Xc : Matrix n k ℝ) (i : n) :
    sysXi (fun _ : ι => Xc) i =
      ((1 : Matrix ι ι ℝ) ⊗ₖ Matrix.of (fun (_ : Unit) a => Xc i a)).submatrix
        (fun j => (j, ())) (Equiv.sigmaEquivProd ι k) := by
  ext j ⟨j', a⟩
  simp only [sys_xi_apply, submatrix_apply, Equiv.sigmaEquivProd_apply, kroneckerMap_apply,
    one_apply, of_apply]
  by_cases h : j' = j
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype ι] [DecidableEq ι] in
/-- **Hansen, (11.6)** (p. 310): with common regressors the least-squares coefficients are the
columns of `B̂ = (X'X)⁻¹X'Y`. -/
theorem eq_11_6 (Xc : Matrix n k ℝ) (Y : Matrix n ι ℝ) (j : ι) :
    eqOLS (fun _ : ι => Xc) Y j = fun a => ((Xcᵀ * Xc)⁻¹ * Xcᵀ * Y) a j := by
  ext a
  simp only [eqOLS, mulVec, dotProduct, mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Hansen, (11.6)** with (11.4) (p. 310): with common regressors and `X'X` nonsingular, the
`j`-th block of systems least squares is column `j` of `B̂ = (X'X)⁻¹X'Y`. -/
theorem eq_11_6_sys (Xc : Matrix n k ℝ) (Y : Matrix n ι ℝ) (hX : (Xcᵀ * Xc).det ≠ 0) (j : ι) :
    partVec (sysLS (fun _ : ι => Xc) Y) j = fun a => ((Xcᵀ * Xc)⁻¹ * Xcᵀ * Y) a j := by
  rw [(eq_11_4 _ Y fun _ => hX).2 j, eq_11_6]

/-! ### §11.4 Expectation and variance of systems least squares -/

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- `X̄'X̄` is symmetric. -/
theorem sys_gram_transpose (X : (j : ι) → Matrix n (kk j) ℝ) :
    ((sysX X)ᵀ * sysX X)ᵀ = (sysX X)ᵀ * sysX X := by
  rw [transpose_mul, transpose_transpose]

/-- Hansen, p. 310: `β̂ − β = (X̄'X̄)⁻¹X̄'e` when `Y = X̄β + e` and `X̄'X̄` is nonsingular. -/
theorem sys_centred (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ((sysX X)ᵀ * sysX X).det ≠ 0)
    (β : (Σ j, kk j) → ℝ) (e : n × ι → ℝ) :
    sysLSv X (sysX X *ᵥ β + e) = β + (((sysX X)ᵀ * sysX X)⁻¹ * (sysX X)ᵀ) *ᵥ e := by
  simp only [sysLSv, mulVec_add, mulVec_mulVec]
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]

/-- **Hansen, §11.4** (p. 310): under `E[e | X] = 0` (11.7) systems least squares is unbiased,
`E[β̂ | X] = β` (regressors fixed, the stacked error a mean-zero random vector). -/
theorem sys_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ((sysX X)ᵀ * sysX X).det ≠ 0) (β : (Σ j, kk j) → ℝ)
    {e : Ω → n × ι → ℝ} (hint : ∀ q, Integrable (fun ω => e ω q) P)
    (h0 : ∀ q, ∫ ω, e ω q ∂P = 0) :
    meanVec P (fun ω => sysLSv X (sysX X *ᵥ β + e ω)) = β := by
  simp_rw [sys_centred X hX]
  have hm : meanVec P e = 0 := funext h0
  rw [moments_meanVec_affine hint, hm, mulVec_zero, add_zero]

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- Hansen, p. 310: `X̄' diag(Σ₁, …, Σₙ) X̄ = ∑ᵢ X̄ᵢ'ΣᵢX̄ᵢ`. -/
theorem sys_sandwich_sum [DecidableEq n] (X : (j : ι) → Matrix n (kk j) ℝ)
    (S : n → Matrix ι ι ℝ) :
    (sysX X)ᵀ * obsBlock S * sysX X = ∑ i, (sysXi X i)ᵀ * S i * sysXi X i := by
  ext p q
  simp only [mul_apply, transpose_apply, sysX, obsBlock, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Hansen, §11.4** (p. 310): with mutually independent observations,
`E[eᵢeᵢ' | X] = Σᵢ`, the conditional variance is
`var[β̂ | X] = (X̄'X̄)⁻¹(∑ᵢ X̄ᵢ'ΣᵢX̄ᵢ)(X̄'X̄)⁻¹`. -/
theorem sys_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ((sysX X)ᵀ * sysX X).det ≠ 0)
    (β : (Σ j, kk j) → ℝ) {e : Ω → n × ι → ℝ} (hL2 : ∀ q, MemLp (fun ω => e ω q) 2 P)
    (S : n → Matrix ι ι ℝ) (hS : varMat P e = obsBlock S) :
    varMat P (fun ω => sysLSv X (sysX X *ᵥ β + e ω)) =
      ((sysX X)ᵀ * sysX X)⁻¹ * (∑ i, (sysXi X i)ᵀ * S i * sysXi X i) *
        ((sysX X)ᵀ * sysX X)⁻¹ := by
  simp_rw [sys_centred X hX]
  rw [moments_varMat_affine hL2, hS, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    sys_gram_transpose, ← sys_sandwich_sum]
  simp only [Matrix.mul_assoc]

/-- **Hansen, §11.4** (p. 311): under conditional homoskedasticity (11.8) `E[eᵢeᵢ' | X] = Σ`,
`var[β̂ | X] = (X̄'X̄)⁻¹(∑ᵢ X̄ᵢ'ΣX̄ᵢ)(X̄'X̄)⁻¹`. -/
theorem sys_var_homo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ((sysX X)ᵀ * sysX X).det ≠ 0)
    (β : (Σ j, kk j) → ℝ) {e : Ω → n × ι → ℝ} (hL2 : ∀ q, MemLp (fun ω => e ω q) 2 P)
    (Sg : Matrix ι ι ℝ) (hS : varMat P e = obsBlock fun _ => Sg) :
    varMat P (fun ω => sysLSv X (sysX X *ᵥ β + e ω)) =
      ((sysX X)ᵀ * sysX X)⁻¹ * (∑ i, (sysXi X i)ᵀ * Sg * sysXi X i) *
        ((sysX X)ᵀ * sysX X)⁻¹ :=
  sys_var X hX β hL2 _ hS

omit [Fintype n] [Fintype ι] [Fintype k] [DecidableEq k] in
/-- Common regressors: the entries of `X̄ᵢ'ΣX̄ᵢ` are those of `Σ ⊗ XᵢXᵢ'`. -/
theorem sys_common_sandwich_apply (Xc : Matrix n k ℝ) (Sg : Matrix ι ι ℝ) (i : n) (j j' : ι)
    (a b : k) [Fintype ι] :
    ((sysXi (fun _ : ι => Xc) i)ᵀ * Sg * sysXi (fun _ : ι => Xc) i) ⟨j, a⟩ ⟨j', b⟩ =
      Sg j j' * (Xc i a * Xc i b) := by
  simp only [mul_apply, transpose_apply, sys_xi_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Common regressors: `X̄'X̄ = Iₘ ⊗ X'X` blockwise, and its inverse is `Iₘ ⊗ (X'X)⁻¹`. -/
theorem sys_common_gram_inv (Xc : Matrix n k ℝ) (hX : (Xcᵀ * Xc).det ≠ 0) :
    ((sysX (fun _ : ι => Xc))ᵀ * sysX (fun _ : ι => Xc))⁻¹ =
      blockDiagonal' fun _ : ι => (Xcᵀ * Xc)⁻¹ := by
  rw [sys_gram_blockDiag, part_blockDiagonal_inv _ fun _ => hX]

/-- The determinant of `X̄'X̄` with common regressors is nonzero when `X'X` is nonsingular. -/
theorem sys_common_gram_det (Xc : Matrix n k ℝ) (hX : (Xcᵀ * Xc).det ≠ 0) :
    ((sysX (fun _ : ι => Xc))ᵀ * sysX (fun _ : ι => Xc)).det ≠ 0 := by
  rw [sys_gram_blockDiag]
  refine det_ne_zero_of_left_inverse (B := blockDiagonal' fun _ : ι => (Xcᵀ * Xc)⁻¹) ?_
  rw [← blockDiagonal'_mul]
  simp only [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
  exact blockDiagonal'_one

omit [Fintype ι] [DecidableEq k] [Fintype n] in
/-- `((X'X)⁻¹Xᵢ)ₐ = ((X'X)⁻¹X')ₐᵢ`. -/
theorem sys_mulVec_row (G : Matrix k k ℝ) (Xc : Matrix n k ℝ) (i : n) (a : k) :
    (G *ᵥ Xc i) a = (G * Xcᵀ) a i := by
  simp [mulVec, dotProduct, mul_apply, transpose_apply]

/-- **Hansen, §11.4** (p. 310): with common regressors `X̄ᵢ = Iₘ ⊗ Xᵢ'` the conditional variance
is `(Iₘ ⊗ (X'X)⁻¹)(∑ᵢ Σᵢ ⊗ XᵢXᵢ')(Iₘ ⊗ (X'X)⁻¹)`, entrywise:
`var[β̂ | X]_{(j,a),(j',b)} = ∑ᵢ Σᵢ_{jj'} ((X'X)⁻¹Xᵢ)ₐ((X'X)⁻¹Xᵢ)_b`. -/
theorem sys_var_common {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (Xc : Matrix n k ℝ) (hX : (Xcᵀ * Xc).det ≠ 0) (β : (Σ _ : ι, k) → ℝ)
    {e : Ω → n × ι → ℝ} (hL2 : ∀ q, MemLp (fun ω => e ω q) 2 P) (S : n → Matrix ι ι ℝ)
    (hS : varMat P e = obsBlock S) (j j' : ι) (a b : k) :
    varMat P (fun ω => sysLSv (fun _ : ι => Xc) (sysX (fun _ : ι => Xc) *ᵥ β + e ω))
        ⟨j, a⟩ ⟨j', b⟩ =
      ∑ i, S i j j' * (((Xcᵀ * Xc)⁻¹ *ᵥ Xc i) a * ((Xcᵀ * Xc)⁻¹ *ᵥ Xc i) b) := by
  rw [sys_var _ (sys_common_gram_det Xc hX) β hL2 S hS, sys_common_gram_inv Xc hX]
  set G := (Xcᵀ * Xc)⁻¹
  have hGt : Gᵀ = G := by
    simp only [G, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hblk : partBlock (∑ i, (sysXi (fun _ : ι => Xc) i)ᵀ * S i * sysXi (fun _ : ι => Xc) i)
      j j' = ∑ i, S i j j' • vecMulVec (Xc i) (Xc i) := by
    ext c d
    simp only [partBlock, Matrix.sum_apply, sys_common_sandwich_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
  have hpb := congrFun (congrFun (part_block_diag_mul_diag (fun _ : ι => G)
    (∑ i, (sysXi (fun _ : ι => Xc) i)ᵀ * S i * sysXi (fun _ : ι => Xc) i)
    (fun _ : ι => G) j j') a) b
  simp only [partBlock] at hpb
  rw [hpb, hblk, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, sys_mulVec_row,
    sys_mulVec_row]
  congr 1
  have hs : ∀ x y, G x y = G y x := fun x y => by rw [← transpose_apply G y x, hGt]
  simp only [mul_apply, vecMulVec_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hs c b]
  ring

/-- **Hansen, §11.4** (p. 311): with common regressors and conditional homoskedasticity,
`var[β̂ | X] = Σ ⊗ (X'X)⁻¹`. -/
theorem sys_var_common_homo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq n] (Xc : Matrix n k ℝ) (hX : (Xcᵀ * Xc).det ≠ 0)
    (β : (Σ _ : ι, k) → ℝ) {e : Ω → n × ι → ℝ} (hL2 : ∀ q, MemLp (fun ω => e ω q) 2 P)
    (Sg : Matrix ι ι ℝ) (hS : varMat P e = obsBlock fun _ => Sg) (j j' : ι) (a b : k) :
    varMat P (fun ω => sysLSv (fun _ : ι => Xc) (sysX (fun _ : ι => Xc) *ᵥ β + e ω))
        ⟨j, a⟩ ⟨j', b⟩ = (Sg ⊗ₖ (Xcᵀ * Xc)⁻¹) (j, a) (j', b) := by
  rw [sys_var_common Xc hX β hL2 _ hS, kroneckerMap_apply, ← Finset.mul_sum]
  congr 1
  set G := (Xcᵀ * Xc)⁻¹
  have hGt : Gᵀ = G := by
    simp only [G, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have h : (G * Xcᵀ) * (G * Xcᵀ)ᵀ = G := by
    rw [transpose_mul, transpose_transpose, hGt, Matrix.mul_assoc, ← Matrix.mul_assoc Xcᵀ,
      ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]
  rw [show G a b = ((G * Xcᵀ) * (G * Xcᵀ)ᵀ) a b by rw [h], mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sys_mulVec_row, transpose_apply]

end Hansen.MultivariateRegression
