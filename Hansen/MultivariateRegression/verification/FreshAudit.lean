import EMFMatrixAlgebra.Partitioned
import EMFMatrixAlgebra.Kronecker
import HAYFiniteSampleOLS.Moments
import EMFSamplingDistributions.Wishart
import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Decompositions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import HAYMaximumLikelihoodExamples.MultivariateRegression
import EMFMatrixAlgebra.MinMax
import EMFMatrixAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import EMFMatrixAlgebra.Rayleigh
import EMFMatrixAlgebra.Loewner
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import HAYMultipleEquationGMM.SUR
import HAYMultipleEquationGMM.Instance
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.Slutsky
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Wishart distribution: Hansen's Theorems 11.11 and 11.12

Hansen, *Econometrics* (2022), §11.17, pp. 328–330. Foundations F3
(`Econometrics.SamplingDistributions`) defines the Wishart law `W_m(n, Σ)` (`wishart`, the
law of `Y'Y` for an `n × m` matrix `Y ~ N(0, Iₙ ⊗ Σ)`, stored as a vector indexed by
(row, column)), proves Theorem 11.10 (`wish_sampleCov`) and the independence of `Ȳ` and `Σ̂`
(`wish_mean_indep`), and Theorem 11.12 for `m = 1`. This module proves Theorems 11.11 and 11.12
for every `m`.

Infrastructure proved here:
* `Y'Y` and its column transformations: `(Y B)'(Y B) = B'(Y'Y)B`, hence
  `B'W B ~ W_m(n, B'ΣB)` for `W ~ W_m(n, Σ)` (`wsh_congr`);
* the column split: the first column `Y₁` and the remaining columns `Y₂` of a standard normal
  matrix are independent standard normal (`wsh_split`);
* a mixture principle: if `ν(g(x, ·) ∈ ·) = κ` for `μ`-almost every `x`, then `(X, g(X, Y))` has
  law `μ ⊗ κ` (`wsh_map_prod_section`);
* `Y₁'M₂Y₁ ~ χ²_{n−m+1}` given that `Y₂` has full column rank, with
  `M₂ = Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (`wsh_quad_law`), and from it, by induction on the number of
  columns, a standard normal `n × m` matrix with `m ≤ n` has full column rank almost surely
  (`wsh_ae_det`);
* the Schur identity `((Y'Y)⁻¹)₁₁⁻¹ = Y₁'M₂Y₁` (`wsh_inv_entry`);
* a Householder reflection carrying a unit vector to a coordinate vector (`wsh_householder`).
-/

namespace Hansen.MultivariateRegression

open MeasureTheory ProbabilityTheory Matrix WithLp Econometrics.SamplingDistributions
  Econometrics.MatrixAlgebra
open scoped Kronecker

variable {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- The `n × m` data matrix `Y` of a stacked sample `y` indexed by (row, column). -/
def wshMat {r c : Type*} (y : EuclideanSpace ℝ (r × c)) : Matrix r c ℝ :=
  Matrix.of fun i a => y (i, a)

/-- The column `Y₁ = Y e_{a₀}` of a stacked sample. -/
def wshCol {r c : Type*} (a0 : c) (y : EuclideanSpace ℝ (r × c)) : EuclideanSpace ℝ r :=
  toLp 2 fun i => y (i, a0)

/-- The remaining columns `Y₂` (the columns `b ≠ a₀`) of a stacked sample. -/
def wshRest {r c : Type*} (a0 : c) (y : EuclideanSpace ℝ (r × c)) :
    EuclideanSpace ℝ (r × {b // b ≠ a0}) :=
  toLp 2 fun p => y (p.1, p.2.1)

/-- The quadratic form `Y₁'M₂Y₁`, `M₂ = Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (Hansen, proof of Theorem 11.11). -/
noncomputable def wshQuad {r d : Type*} [Fintype r] [DecidableEq r] [Fintype d] [DecidableEq d]
    (y2 : EuclideanSpace ℝ (r × d)) (y1 : EuclideanSpace ℝ r) : ℝ :=
  ofLp y1 ⬝ᵥ (annMat (wshMat y2) *ᵥ ofLp y1)

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `W = Y'Y`. -/
theorem wsh_stat_eq (y : EuclideanSpace ℝ (r × c)) :
    wishartStat y = (wshMat y)ᵀ * wshMat y := by
  ext a b
  simp [wishartStat, wshMat, mul_apply]

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `X'X` is nonsingular exactly when `X` has trivial kernel. -/
theorem wsh_gram_det_iff {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix r k ℝ) :
    (Xᵀ * X).det ≠ 0 ↔ ∀ x, X *ᵥ x = 0 → x = 0 := by
  constructor
  · intro h x hx
    have hu : IsUnit (Xᵀ * X) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have : (Xᵀ * X) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]
    exact (mulVec_injective_iff_isUnit.mpr hu) (this.trans (mulVec_zero _).symm)
  · intro h
    have hinj : Function.Injective (Xᵀ * X).mulVec := by
      intro x z hxz
      have h0 : (Xᵀ * X) *ᵥ (x - z) = 0 := by rw [mulVec_sub, hxz, sub_self]
      have h1 : X *ᵥ (x - z) ⬝ᵥ X *ᵥ (x - z) = 0 := by
        rw [← mulVec_mulVec] at h0
        have key : (x - z) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (x - z))) = X *ᵥ (x - z) ⬝ᵥ X *ᵥ (x - z) := by
          rw [dotProduct_mulVec, vecMul_transpose]
        rw [← key, h0, dotProduct_zero]
      exact sub_eq_zero.mp (h _ (dotProduct_self_eq_zero.mp h1))
    have hu := mulVec_injective_iff_isUnit.mp hinj
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero

omit [Fintype r] [DecidableEq r] in
/-- A sum over the columns splits into the column `a₀` and the others. -/
theorem wsh_sum_split {M : Type*} [AddCommMonoid M] (a0 : c) (f : c → M) :
    ∑ b, f b = f a0 + ∑ b : {b // b ≠ a0}, f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  congr 1
  exact Finset.sum_subtype _ (fun b => by simp) f

omit [Fintype r] [DecidableEq r] in
/-- `Y x = x_{a₀}Y₁ + Y₂x₂`. -/
theorem wsh_mulVec_split (a0 : c) (y : EuclideanSpace ℝ (r × c)) (x : c → ℝ) :
    wshMat y *ᵥ x = x a0 • ofLp (wshCol a0 y) +
      wshMat (wshRest a0 y) *ᵥ fun b => x b.1 := by
  ext i
  simp only [mulVec, dotProduct, wshMat, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    wshCol, wshRest, PiLp.toLp_apply]
  rw [wsh_sum_split a0 (fun b => (ofLp y) (i, b) * x b)]
  ring

omit [DecidableEq r] in
/-- If `Y` has full column rank so do its columns `b ≠ a₀`. -/
theorem wsh_rest_det (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (hY : ((wshMat y)ᵀ * wshMat y).det ≠ 0) :
    ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0 := by
  rw [wsh_gram_det_iff] at hY ⊢
  intro x hx
  set z : c → ℝ := fun b => if h : b = a0 then 0 else x ⟨b, h⟩
  have hz : wshMat y *ᵥ z = 0 := by
    have : (fun b : {b // b ≠ a0} => z b.1) = x := by
      funext b; simp [z, b.2]
    rw [wsh_mulVec_split a0, this, hx]
    simp [z]
  have h0 := hY z hz
  funext b
  have := congrFun h0 b.1
  simpa [z, b.2] using this

/-- If `Y₂` has full column rank and `Y₁'M₂Y₁ ≠ 0`, then `Y = [Y₁, Y₂]` has full column rank. -/
theorem wsh_det_of_quad (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (h2 : ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0)
    (hq : wshQuad (wshRest a0 y) (wshCol a0 y) ≠ 0) :
    ((wshMat y)ᵀ * wshMat y).det ≠ 0 := by
  rw [wsh_gram_det_iff]
  intro x hx
  rw [wsh_mulVec_split a0] at hx
  set Y2 := wshMat (wshRest a0 y)
  have hM : annMat Y2 *ᵥ (x a0 • ofLp (wshCol a0 y)) = 0 := by
    have := congrArg (fun v => annMat Y2 *ᵥ v) hx
    rw [mulVec_add, mulVec_mulVec, idem_annMat_mul_self Y2 h2, zero_mulVec, add_zero,
      mulVec_zero] at this
    exact this
  have ha0 : x a0 = 0 := by
    by_contra hne
    rw [mulVec_smul] at hM
    have hM' : annMat Y2 *ᵥ ofLp (wshCol a0 y) = 0 :=
      (smul_eq_zero.mp hM).resolve_left hne
    exact hq (by rw [wshQuad, hM', dotProduct_zero])
  rw [ha0, zero_smul, zero_add] at hx
  have hx2 := (wsh_gram_det_iff Y2).mp h2 _ hx
  funext b
  by_cases hb : b = a0
  · subst hb; exact ha0
  · exact congrFun hx2 ⟨b, hb⟩

/-- **Hansen, proof of Theorem 11.11** (p. 329): for `Y` of full column rank,
`((Y'Y)⁻¹)_{a₀a₀}⁻¹ = Y₁'Y₁ − Y₁'Y₂(Y₂'Y₂)⁻¹Y₂'Y₁ = Y₁'M₂Y₁`. -/
theorem wsh_inv_entry (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (hY : ((wshMat y)ᵀ * wshMat y).det ≠ 0) :
    ((wishartStat y)⁻¹ a0 a0)⁻¹ = wshQuad (wshRest a0 y) (wshCol a0 y) := by
  have h2 := wsh_rest_det a0 y hY
  set Y := wshMat y
  set Y2 := wshMat (wshRest a0 y)
  set y1 := ofLp (wshCol a0 y)
  set v := (Y2ᵀ * Y2)⁻¹ *ᵥ (Y2ᵀ *ᵥ y1)
  set x : c → ℝ := fun b => if h : b = a0 then 1 else -v ⟨b, h⟩
  set s := wshQuad (wshRest a0 y) (wshCol a0 y)
  have hYx : Y *ᵥ x = annMat Y2 *ᵥ y1 := by
    rw [wsh_mulVec_split a0]
    have : (fun b : {b // b ≠ a0} => x b.1) = -v := by
      funext b; simp [x, b.2]
    rw [this]
    simp only [x, dite_true, one_smul, mulVec_neg, annMat, projMat, sub_mulVec, one_mulVec, v,
      mulVec_mulVec, Matrix.mul_assoc]
    rfl
  have hWx : (Yᵀ * Y) *ᵥ x = Pi.single a0 s := by
    rw [← mulVec_mulVec, hYx]
    funext b
    by_cases hb : b = a0
    · subst hb
      rw [Pi.single_eq_same]
      simp only [s, wshQuad, mulVec, dotProduct, transpose_apply, Y, wshMat, of_apply, y1,
        wshCol, PiLp.toLp_apply]
      rfl
    · rw [Pi.single_eq_of_ne hb]
      have h0 := congrFun (congrArg (fun M => M *ᵥ y1) (idem_transpose_mul_annMat Y2 h2))
        ⟨b, hb⟩
      simp only [zero_mulVec, Pi.zero_apply, ← mulVec_mulVec] at h0
      rw [← h0]
      simp only [mulVec, dotProduct, transpose_apply, Y, Y2, wshMat, of_apply, wshRest,
        PiLp.toLp_apply]
  rw [← wsh_stat_eq] at hWx
  have hW : IsUnit (wishartStat y).det := by
    rw [wsh_stat_eq]; exact isUnit_iff_ne_zero.mpr hY
  have hx : x = s • ((wishartStat y)⁻¹ *ᵥ Pi.single a0 1) := by
    rw [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← hWx, mulVec_mulVec,
      nonsing_inv_mul _ hW, one_mulVec]
  have h1 := congrFun hx a0
  simp only [x, dite_true, Pi.smul_apply, smul_eq_mul] at h1
  have he : ((wishartStat y)⁻¹ *ᵥ Pi.single a0 1) a0 = (wishartStat y)⁻¹ a0 a0 := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [he] at h1
  rw [inv_eq_of_mul_eq_one_left h1.symm]

/-! ### The Householder reflection -/

/-- `‖v − e‖² = 2 − 2v_{a₀}` for a unit vector `v`. -/
theorem wsh_hh_norm (a0 : c) (v : c → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v - Pi.single a0 1) ⬝ᵥ (v - Pi.single a0 1) = 2 - 2 * v a0 ∧
      (v - Pi.single a0 1) ⬝ᵥ v = 1 - v a0 := by
  refine ⟨?_, ?_⟩
  · simp only [sub_dotProduct, dotProduct_sub, hv, dotProduct_single, single_dotProduct,
      mul_one, one_mul, Pi.single_eq_same, Pi.sub_apply]
    ring
  · simp only [sub_dotProduct, hv, single_dotProduct, one_mul]

/-- A Householder reflection: for a unit vector `v` there is a symmetric orthogonal `H`
(`H' = H`, `HH = I`) with `Hv = e_{a₀}`. -/
theorem wsh_householder (a0 : c) (v : c → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ H : Matrix c c ℝ, Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ v = Pi.single a0 1 := by
  by_cases he : v = Pi.single a0 1
  · exact ⟨1, transpose_one, Matrix.one_mul 1, by rw [one_mulVec, he]⟩
  set w := v - Pi.single a0 1
  obtain ⟨hww, hwv⟩ := wsh_hh_norm a0 v hv
  have hw0 : w ≠ 0 := sub_ne_zero.mpr he
  have hpos : 0 < w ⬝ᵥ w := by
    rcases (dotProduct_self_star_nonneg w).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hw0
  set t := 2 / (w ⬝ᵥ w)
  refine ⟨1 - t • vecMulVec w w, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  · have hMM : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
      rw [vecMulVec_mul_vecMulVec]
      ext i j
      simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have : t * (t * (w ⬝ᵥ w)) = 2 * t := by
      simp only [t]; field_simp
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul, this]
    module
  · have hw2 : w ⬝ᵥ w = 2 - 2 * v a0 := hww
    have : t * (1 - v a0) = 1 := by
      have h2 : 2 - 2 * v a0 ≠ 0 := by rw [← hw2]; exact hpos.ne'
      have h3 : 1 - v a0 ≠ 0 := fun h => h2 (by linarith)
      simp only [t, hw2]
      rw [show (2 : ℝ) - 2 * v a0 = 2 * (1 - v a0) by ring]
      field_simp
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, show w ⬝ᵥ v = 1 - v a0 from hwv,
      op_smul_eq_smul, smul_smul, this, one_smul]
    simp only [w, sub_sub_cancel]

/-! ### A mixture principle and the column split -/

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- The mixture (conditioning) principle: if for `μ`-almost every `x` the law of `g(x, Y)` under
`ν` is `κ`, then `(X, g(X, Y))` has law `μ ⊗ κ` under `μ ⊗ ν`. -/
theorem wsh_map_prod_section {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (κ : Measure Z) [IsProbabilityMeasure κ] {g : X → Y → Z}
    (hg : Measurable (Function.uncurry g)) (h : ∀ᵐ x ∂μ, ν.map (g x) = κ) :
    (μ.prod ν).map (fun p => (p.1, g p.1 p.2)) = μ.prod κ := by
  have hm : Measurable (fun p : X × Y => (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht))]
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t)) ∂μ
      = ∫⁻ x, s.indicator (fun _ => κ t) x ∂μ := by
        refine lintegral_congr_ae (h.mono fun x hx => ?_)
        dsimp only
        have hgx : Measurable (g x) := hg.comp measurable_prodMk_left
        by_cases hxs : x ∈ s
        · have hset : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t) =
              g x ⁻¹' t := by
            ext y; simp [hxs]
          rw [hset, Set.indicator_of_mem hxs, ← hx, Measure.map_apply hgx ht]
        · have hset : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t) = ∅ := by
            ext y; simp [hxs]
          rw [hset, Set.indicator_of_notMem hxs, measure_empty]
    _ = μ s * κ t := by rw [lintegral_indicator_const hs, mul_comm]

omit [Fintype r] [DecidableEq r] [Fintype c] in
/-- Selecting coordinates along an injection `f` from a standard normal vector gives a standard
normal vector. -/
theorem wsh_select_law {κ ι : Type*} [Fintype κ] [Fintype ι]
    (f : κ → ι) (hf : Function.Injective f) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun y => toLp 2 fun q => y (f q)) =
      stdGaussian (EuclideanSpace ℝ κ) := by
  classical
  set B : Matrix κ ι ℝ := Matrix.of fun q p => if p = f q then 1 else 0
  have hB : B * (1 : Matrix ι ι ℝ) * Bᵀ = 1 := by
    ext q q'
    simp only [B, Matrix.mul_one, mul_apply, transpose_apply, of_apply, one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hq : q = q'
    · subst hq; simp
    · simp [hq, hf.ne_iff.mpr (Ne.symm hq)]
  have h := gq_affine (0 : EuclideanSpace ℝ ι) PosSemidef.one 0 B
  simp only [zero_add, ofLp_zero, mulVec_zero, toLp_zero, hB,
    multivariateGaussian_zero_one] at h
  rw [← h]
  congr 1
  funext y
  ext q
  simp [B, mulVec, dotProduct]

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `Y₁` is measurable. -/
theorem wsh_measurable_col (a0 : c) : Measurable (wshCol (r := r) a0) := by
  unfold wshCol; fun_prop

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `Y₂` is measurable. -/
theorem wsh_measurable_rest (a0 : c) : Measurable (wshRest (r := r) a0) := by
  unfold wshRest; fun_prop

omit [DecidableEq r] in
/-- The columns `b ≠ a₀` and the column `a₀` of a standard normal matrix are independent and
standard normal: `(Y₂, Y₁) ~ N(0, I) ⊗ N(0, I)`. -/
theorem wsh_split (a0 : c) :
    (stdGaussian (EuclideanSpace ℝ (r × c))).map (fun y => (wshRest a0 y, wshCol a0 y)) =
      (stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0}))).prod
        (stdGaussian (EuclideanSpace ℝ r)) := by
  classical
  set ν := stdGaussian (EuclideanSpace ℝ (r × c))
  have hc : ν.map (wshCol a0) = stdGaussian (EuclideanSpace ℝ r) :=
    wsh_select_law (fun i => (i, a0)) fun i j h => by simpa using h
  have hr : ν.map (wshRest a0) = stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0})) :=
    wsh_select_law (fun q : r × {b // b ≠ a0} => (q.1, q.2.1)) fun q q' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × c) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set ℓ : EuclideanSpace ℝ (r × c) →ₗ[ℝ] (r × {b // b ≠ a0} → ℝ) × (r → ℝ) :=
    { toFun := fun y => (fun q => y (q.1, q.2.1), fun i => y (i, a0))
      map_add' := fun y z => by ext <;> simp
      map_smul' := fun t y => by ext <;> simp }
  have hpair : HasGaussianLaw (fun y : EuclideanSpace ℝ (r × c) =>
      (fun q : r × {b // b ≠ a0} => y (q.1, q.2.1), fun i : r => y (i, a0))) ν :=
    hid.map (LinearMap.toContinuousLinearMap ℓ)
  have hind := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun (q : r × {b // b ≠ a0}) (y : EuclideanSpace ℝ (r × c)) => y (q.1, q.2.1))
    (Y := fun (i : r) (y : EuclideanSpace ℝ (r × c)) => y (i, a0)) hpair (fun q i => by
      rw [show ν = multivariateGaussian 0 1 from (multivariateGaussian_zero_one).symm,
        covariance_eval_multivariateGaussian PosSemidef.one, one_apply]
      simp [q.2.2])
  have hind' : IndepFun (wshRest a0) (wshCol a0) ν :=
    hind.comp (φ := fun v => toLp 2 v) (ψ := fun v => toLp 2 v) (by fun_prop) (by fun_prop)
  rw [← hc, ← hr]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (wsh_measurable_rest a0).aemeasurable (wsh_measurable_col a0).aemeasurable).mp hind'

/-! ### `Y₁'M₂Y₁ ~ χ²` and full column rank -/

omit [Fintype c] [DecidableEq c] in
/-- The matrix inverse is measurable. -/
theorem wsh_measurable_inv {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun M : Matrix d d ℝ => M⁻¹) := by
  have : (fun M : Matrix d d ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact ((continuous_id.matrix_det).measurable.inv).smul
    (continuous_id.matrix_adjugate).measurable

omit [Fintype c] [DecidableEq c] in
/-- `(y₂, y₁) ↦ y₁'M(y₂)y₁` is measurable. -/
theorem wsh_measurable_quad {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r => wshQuad p.1 p.2) := by
  have hX : Continuous (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r => wshMat p.1) :=
    continuous_matrix fun i a => (PiLp.continuous_apply 2 _ (i, a)).comp continuous_fst
  have hG : Measurable (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r =>
      ((wshMat p.1)ᵀ * wshMat p.1)⁻¹) :=
    wsh_measurable_inv.comp (hX.matrix_transpose.matrix_mul hX).measurable
  have hy : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => ofLp q.1.2) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_fst)
  have hXq : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => wshMat q.1.1) := hX.comp continuous_fst
  have hF : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => ofLp q.1.2 ⬝ᵥ
        ((1 - wshMat q.1.1 * q.2 * (wshMat q.1.1)ᵀ) *ᵥ ofLp q.1.2)) :=
    hy.dotProduct ((continuous_const.sub ((hXq.matrix_mul continuous_snd).matrix_mul
      hXq.matrix_transpose)).matrix_mulVec hy)
  exact hF.measurable.comp (measurable_id.prodMk hG)

omit [Fintype c] [DecidableEq c] in
/-- **Hansen, proof of Theorem 11.11** (p. 329), the conditional step (via Theorem 5.7): for a
fixed `n × k` matrix `Y₂` of full column rank, `k < n`, and `Y₁ ~ N(0, Iₙ)`,
`Y₁'M₂Y₁ ~ χ²_{n−k}`. -/
theorem wsh_quad_fixed {d : Type*} [Fintype d] [DecidableEq d] (y2 : EuclideanSpace ℝ (r × d))
    (h2 : ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) (hdr : Fintype.card d < Fintype.card r) :
    (stdGaussian (EuclideanSpace ℝ r)).map (wshQuad y2) =
      chiSq (Fintype.card r - Fintype.card d) := by
  set A := annMat (wshMat y2)
  have hrank : A.rank = Fintype.card r - Fintype.card d := by
    have h := idem_rank_annMat (wshMat y2) h2
    rw [← Nat.cast_sub hdr.le] at h
    exact_mod_cast h
  have h := gq_quadForm_idempotent (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ r)))
    (idem_annMat_isHermitian (wshMat y2)) (idem_annMat_idempotent (wshMat y2) h2)
    (by rw [hrank]; omega)
  rw [hrank] at h
  exact h.map_eq

omit [Fintype c] [DecidableEq c] in
/-- If `Y₂ ~ N(0, I)` (`n × k`, `k < n`) has full column rank almost surely and `Y₁ ~ N(0, Iₙ)`
is independent of it, then `(Y₂, Y₁'M₂Y₁) ~ N(0, I) ⊗ χ²_{n−k}`. -/
theorem wsh_quad_law {d : Type*} [Fintype d] [DecidableEq d]
    (hdr : Fintype.card d < Fintype.card r)
    (h2 : ∀ᵐ y2 ∂(stdGaussian (EuclideanSpace ℝ (r × d))),
      ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) :
    ((stdGaussian (EuclideanSpace ℝ (r × d))).prod (stdGaussian (EuclideanSpace ℝ r))).map
        (fun p => (p.1, wshQuad p.1 p.2)) =
      (stdGaussian (EuclideanSpace ℝ (r × d))).prod
        (chiSq (Fintype.card r - Fintype.card d)) := by
  have := chisq_isProbabilityMeasure (k := Fintype.card r - Fintype.card d) (by omega)
  exact wsh_map_prod_section _ _ _ (wsh_measurable_quad (r := r) (d := d))
    (h2.mono fun y2 hy2 => wsh_quad_fixed y2 hy2 hdr)

/-- The split of a standard normal matrix composed with the quadratic form. -/
theorem wsh_quad_split (a0 : c) (hcr : Fintype.card c ≤ Fintype.card r)
    (h2 : ∀ᵐ y2 ∂(stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0}))),
      ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (r × c))).map
        (fun y => wshQuad (wshRest a0 y) (wshCol a0 y)) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  classical
  have hd : Fintype.card {b // b ≠ a0} = Fintype.card c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hc1 : 1 ≤ Fintype.card c := Fintype.card_pos_iff.mpr ⟨a0⟩
  have hdr : Fintype.card {b // b ≠ a0} < Fintype.card r := by omega
  have hk : Fintype.card r - Fintype.card {b // b ≠ a0} = Fintype.card r - Fintype.card c + 1 := by
    omega
  have hprob := chisq_isProbabilityMeasure (k := Fintype.card r - Fintype.card {b // b ≠ a0})
    (by omega)
  have hpm : Measurable (fun y : EuclideanSpace ℝ (r × c) => (wshRest a0 y, wshCol a0 y)) :=
    (wsh_measurable_rest a0).prodMk (wsh_measurable_col a0)
  have e : (fun y : EuclideanSpace ℝ (r × c) => wshQuad (wshRest a0 y) (wshCol a0 y)) =
      Prod.snd ∘ (fun p => (p.1, wshQuad p.1 p.2)) ∘ fun y => (wshRest a0 y, wshCol a0 y) := rfl
  rw [e, ← Measure.map_map measurable_snd ((measurable_fst.prodMk wsh_measurable_quad).comp hpm),
    ← Measure.map_map (measurable_fst.prodMk wsh_measurable_quad) hpm, wsh_split,
    wsh_quad_law hdr h2, Measure.map_snd_prod, measure_univ, one_smul, hk]

omit [DecidableEq r] in
/-- A standard normal `n × m` matrix with `m ≤ n` has full column rank almost surely
(`det(Y'Y) ≠ 0`), by induction on the number of columns. -/
theorem wsh_ae_det : ∀ (m : ℕ) {c : Type*} [Fintype c] [DecidableEq c],
    Fintype.card c = m → m ≤ Fintype.card r →
      ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))), ((wshMat y)ᵀ * wshMat y).det ≠ 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro c _ _ hc _
    have : IsEmpty c := Fintype.card_eq_zero_iff.mp hc
    exact ae_of_all _ fun y => by rw [det_isEmpty]; exact one_ne_zero
  | succ m ih =>
    intro c _ _ hc hmr
    obtain ⟨a0⟩ : Nonempty c := Fintype.card_pos_iff.mp (by omega)
    have hd : Fintype.card {b // b ≠ a0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]; rfl
    have h2 := ih hd (by omega)
    have hpm : Measurable (wshRest (r := r) a0) := wsh_measurable_rest a0
    have hr : (stdGaussian (EuclideanSpace ℝ (r × c))).map (wshRest a0) =
        stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0})) := by
      have := congrArg (Measure.map Prod.fst) (wsh_split (r := r) a0)
      rwa [Measure.map_map measurable_fst (hpm.prodMk (wsh_measurable_col a0)),
        Measure.map_fst_prod, measure_univ, one_smul] at this
    have hA : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))),
        ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0 := by
      rw [← hr] at h2
      exact ae_of_ae_map hpm.aemeasurable h2
    have hlaw := wsh_quad_split (r := r) a0 (by omega) (by rw [← hr] at h2 ⊢; exact h2)
    have hQ : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))),
        wshQuad (wshRest a0 y) (wshCol a0 y) ≠ 0 := by
      have hqm : Measurable fun y : EuclideanSpace ℝ (r × c) =>
          wshQuad (wshRest a0 y) (wshCol a0 y) :=
        wsh_measurable_quad.comp (hpm.prodMk (wsh_measurable_col a0))
      rw [ae_iff]
      have h0 := chisq_singleton (Fintype.card r - Fintype.card c + 1) 0
      rw [← hlaw, Measure.map_apply hqm (measurableSet_singleton 0)] at h0
      simpa [Set.preimage, not_not] using h0
    filter_upwards [hA, hQ] with y hy1 hy2
    exact wsh_det_of_quad a0 y hy1 hy2

/-- The core of **Hansen, Theorem 11.11** (p. 329) for `Σ = I` and `α = e_{a₀}`: if `n ≥ m` and
`W ~ W_m(n, I)` then `((W⁻¹)_{a₀a₀})⁻¹ ~ χ²_{n−m+1}`. -/
theorem wsh_core (a0 : c) (hcr : Fintype.card c ≤ Fintype.card r) :
    (wishart r (1 : Matrix c c ℝ)).map (fun W => (W⁻¹ a0 a0)⁻¹) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  classical
  have hd : Fintype.card {b // b ≠ a0} = Fintype.card c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hY := wsh_ae_det (r := r) (Fintype.card c) rfl hcr
  have h2 := wsh_ae_det (r := r) (c := {b // b ≠ a0}) (Fintype.card c - 1) hd (by omega)
  have hfm : Measurable (fun W : Matrix c c ℝ => (W⁻¹ a0 a0)⁻¹) :=
    ((measurable_pi_apply a0).comp ((measurable_pi_apply a0).comp wsh_measurable_inv)).inv
  rw [wishart, one_kronecker_one, multivariateGaussian_zero_one,
    Measure.map_map hfm wish_measurable_stat, ← wsh_quad_split a0 hcr h2]
  refine Measure.map_congr (hY.mono fun y hy => ?_)
  exact wsh_inv_entry a0 y hy

/-! ### Theorem 11.11 -/

omit [DecidableEq c] in
/-- Column transformations of the data matrix: `Y ↦ YB`. -/
theorem wsh_mat_kron (B : Matrix c c ℝ) (y : EuclideanSpace ℝ (r × c)) :
    wshMat (toLp 2 (((1 : Matrix r r ℝ) ⊗ₖ Bᵀ) *ᵥ ofLp y)) = wshMat y * B := by
  classical
  ext i a
  simp only [wshMat, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, transpose_apply, mul_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- If `W ~ W_m(n, Σ)` then `B'WB ~ W_m(n, B'ΣB)`. -/
theorem wsh_congr {S : Matrix c c ℝ} (hS : S.PosSemidef) (B : Matrix c c ℝ) :
    (wishart r S).map (fun W => Bᵀ * W * B) = wishart r (Bᵀ * S * B) := by
  set K : Matrix (r × c) (r × c) ℝ := (1 : Matrix r r ℝ) ⊗ₖ Bᵀ
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (0 : EuclideanSpace ℝ (r × c)) hIS 0 K
  have hK : K * ((1 : Matrix r r ℝ) ⊗ₖ S) * Kᵀ = (1 : Matrix r r ℝ) ⊗ₖ (Bᵀ * S * B) := by
    simp only [K, ← kroneckerMap_transpose, transpose_one, transpose_transpose,
      ← mul_kronecker_mul, Matrix.mul_one]
  simp only [zero_add, ofLp_zero, mulVec_zero, toLp_zero, hK] at h
  have hc : Continuous fun W : Matrix c c ℝ => Bᵀ * W * B :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [wishart, wishart, ← h, Measure.map_map hc.measurable wish_measurable_stat,
    Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, wsh_stat_eq, K, wsh_mat_kron, transpose_mul, Matrix.mul_assoc]

/-- **Hansen, Theorem 11.11** (p. 329): if `W ~ W_m(n, Σ)` with `Σ > 0` and `n ≥ m`, then for
every `m × 1` vector `α ≠ 0`, `(α'Σ⁻¹α)(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}`. The hypotheses `Σ > 0`, `α ≠ 0`
and `n ≥ m` (which make `W` invertible almost surely) are implicit in the book. -/
theorem theorem_11_11 (hcr : Fintype.card c ≤ Fintype.card r) {S : Matrix c c ℝ}
    (hS : S.PosDef) {α : c → ℝ} (hα : α ≠ 0) :
    (wishart r S).map (fun W => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  obtain ⟨a0⟩ : Nonempty c := by
    by_contra h
    exact hα (funext fun a => (h ⟨a⟩).elim)
  obtain ⟨hRt, hRpd, hSR⟩ := decomp_sqrt hS
  set R := psdSqrt hS.isHermitian
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hRpd.det_pos.ne'
  set u := R⁻¹ *ᵥ α
  have hu : u ≠ 0 := by
    intro h0
    apply hα
    have : R *ᵥ u = α := by
      simp only [u, mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
    rw [← this, h0, mulVec_zero]
  have huu : 0 < u ⬝ᵥ u := by
    rcases (dotProduct_self_star_nonneg u).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hu
  set t := √(u ⬝ᵥ u)
  have ht : 0 < t := Real.sqrt_pos.mpr huu
  have ht2 : t * t = u ⬝ᵥ u := Real.mul_self_sqrt huu.le
  set v := t⁻¹ • u
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← ht2]
    field_simp
  obtain ⟨H, hHt, hHH, hHv⟩ := wsh_householder a0 v hv
  set C := R * H
  have hCC : Cᵀᵀ * 1 * Cᵀ = S := by
    rw [transpose_transpose, Matrix.mul_one, transpose_mul, hHt, hRt, Matrix.mul_assoc,
      ← Matrix.mul_assoc H, hHH, Matrix.one_mul, hSR, hRt]
  have hlaw := wsh_congr (r := r) PosSemidef.one Cᵀ
  rw [hCC] at hlaw
  have hfm : Measurable fun W : Matrix c c ℝ => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹ :=
    measurable_const.mul (((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).measurable.comp wsh_measurable_inv).inv)
  have hgm : Measurable fun W : Matrix c c ℝ => Cᵀᵀ * W * Cᵀ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [← hlaw, Measure.map_map hfm hgm, ← wsh_core a0 hcr]
  congr 1
  funext V
  -- the pointwise identity
  have hHinv : H⁻¹ = H := inv_eq_left_inv hHH
  have hCinv : C⁻¹ *ᵥ α = t • Pi.single a0 1 := by
    rw [Matrix.mul_inv_rev, hHinv, ← mulVec_mulVec, ← hHv]
    simp only [v, mulVec_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, u]
  have hq1 : α ⬝ᵥ (Cᵀᵀ * V * Cᵀ)⁻¹ *ᵥ α = t * t * V⁻¹ a0 a0 := by
    rw [transpose_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec,
      ← mulVec_mulVec,
      dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, hCinv]
    simp [mulVec_smul, dotProduct_smul, smul_dotProduct, mulVec_single]
    ring
  have hq2 : α ⬝ᵥ S⁻¹ *ᵥ α = t * t := by
    rw [hSR, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← transpose_nonsing_inv,
      vecMul_transpose, ht2]
  simp only [Function.comp_apply, hq1, hq2]
  have : t * t ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

/-- **Hansen, Theorem 11.11** (p. 329) in the book's form: `(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}/(α'Σ⁻¹α)`. -/
theorem theorem_11_11_book (hcr : Fintype.card c ≤ Fintype.card r) {S : Matrix c c ℝ}
    (hS : S.PosDef) {α : c → ℝ} (hα : α ≠ 0) :
    (wishart r S).map (fun W => (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹) =
      (chiSq (Fintype.card r - Fintype.card c + 1)).map (fun x => x / (α ⬝ᵥ S⁻¹ *ᵥ α)) := by
  have hq : 0 < α ⬝ᵥ S⁻¹ *ᵥ α := by simpa using hS.inv.dotProduct_mulVec_pos hα
  have hfm : Measurable fun W : Matrix c c ℝ => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹ :=
    measurable_const.mul (((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).measurable.comp wsh_measurable_inv).inv)
  rw [← theorem_11_11 hcr hS hα, Measure.map_map (by fun_prop) hfm]
  congr 1
  funext W
  simp only [Function.comp_apply]
  field_simp

/-! ### Theorem 11.12: Hotelling's `T²` -/

omit [DecidableEq r] in
/-- `((n − 1)⁻¹Σ)⁻¹ = (n − 1)Σ⁻¹`. -/
theorem wsh_inv_smul {S : Matrix c c ℝ} (hS : S.PosDef) {k : ℝ} (hk : k ≠ 0) :
    (k⁻¹ • S)⁻¹ = k • S⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hk, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]

/-- In the normal sample, `Z = √n(Ȳ − μ) ~ N(0, Σ)`. -/
theorem wsh_mean_law [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    HasLaw (fun y : EuclideanSpace ℝ (r × c) =>
        toLp 2 fun a => √(Fintype.card r : ℝ) * (wishMean y a - μ a))
      (multivariateGaussian 0 S)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  set n : ℝ := (Fintype.card r : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set B : Matrix c (r × c) ℝ := Matrix.of fun a p => if p.2 = a then √n / n else 0
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (wishRowMean μ) hIS (toLp 2 fun a => -(√n * μ a)) B
  have hBv : ∀ y : EuclideanSpace ℝ (r × c), ∀ a, (B *ᵥ ofLp y) a = √n * wishMean y a := by
    intro y a
    simp only [B, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, wishMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : √n / n = √n * n⁻¹ := div_eq_mul_inv _ _
    rw [this]; ring
  have hmean : (toLp 2 fun a => -(√n * μ a)) + toLp 2 (B *ᵥ ofLp (wishRowMean (r := r) μ)) =
      0 := by
    ext a
    simp only [PiLp.add_apply, PiLp.zero_apply]
    rw [hBv]
    simp only [wishMean, wishRowMean, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have hcov : B * ((1 : Matrix r r ℝ) ⊗ₖ S) * Bᵀ = S := by
    ext a a'
    simp only [B, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, one_apply]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hin : ∀ x : r, (∑ x_1 : r, ∑ x_2 : c,
        if x_1 = x then (if x_2 = a then √n / n * S x_2 a' else 0) else 0) =
        √n / n * S a a' := by
      intro x
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : √n * √n = n := Real.mul_self_sqrt hn.le
    rw [show n * (√n / n * S a a' * (√n / n)) = S a a' * (√n * √n) / n by
      field_simp, h2]
    field_simp
  rw [hmean, hcov] at h
  refine ⟨Measurable.aemeasurable (by unfold wishMean; fun_prop), ?_⟩
  rw [← h]
  congr 1
  funext y
  ext a
  simp only [PiLp.add_apply, hBv]
  ring

/-- **Hansen, Theorem 11.12** (p. 330), with the correct scaling, for every `m`: if
`Y₁, …, Yₙ` are independent `N(μ, Σ)` vectors in `ℝᵐ` with `Σ > 0` and `n > m`, Hotelling's
`T² = n(Ȳ − μ)'Σ̂⁻¹(Ȳ − μ) ~ m(n − 1)/(n − m) · F(m, n − m)`. (Hansen prints the factor
`m/((n − m)(n − 1))`; F3 `wish_hotelling_printed_false` refutes it at `m = 1`.) -/
theorem theorem_11_12 [Nonempty c] (hmn : Fintype.card c < Fintype.card r) (μ : c → ℝ)
    {S : Matrix c c ℝ} (hS : S.PosDef) :
    HasLaw (wishHotelling μ)
      ((fDist (Fintype.card c) (Fintype.card r - Fintype.card c)).map fun x =>
        (Fintype.card c : ℝ) * ((Fintype.card r : ℝ) - 1) /
          ((Fintype.card r : ℝ) - Fintype.card c) * x)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  have : Nonempty r := Fintype.card_pos_iff.mp (by omega)
  set ν := multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)
  set n : ℝ := (Fintype.card r : ℝ)
  set m : ℝ := (Fintype.card c : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by simp only [m]; exact_mod_cast Fintype.card_pos
  have hmn' : m < n := by simp only [m, n]; exact_mod_cast hmn
  have hn1pos : 0 < n - 1 := by
    have : (1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast Fintype.card_pos
    linarith
  have hn1 : n - 1 ≠ 0 := hn1pos.ne'
  set k := Fintype.card r - Fintype.card c
  have hk : 0 < k := by omega
  have hcast : ((Fintype.card r - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkm : (k : ℝ) = n - m := by simp only [k, n, m]; rw [Nat.cast_sub hmn.le]
  set S' := ((Fintype.card r : ℝ) - 1)⁻¹ • S
  have hS'inv : S'⁻¹ = (n - 1) • S⁻¹ := wsh_inv_smul hS hn1
  set Zv : EuclideanSpace ℝ (r × c) → EuclideanSpace ℝ c :=
    fun y => toLp 2 fun a => √n * (wishMean y a - μ a)
  have hZm : Measurable Zv := by simp only [Zv, wishMean]; fun_prop
  have hSm : Measurable (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) := by
    unfold wishSampleCov wishMean; fun_prop
  have hZ := wsh_mean_law (r := r) μ hS.posSemidef
  have hW := wish_hasLaw_sampleCov μ hS.posSemidef (HasLaw.id (μ := ν))
  have hind : IndepFun Zv wishSampleCov ν :=
    (wish_mean_indep μ hS.posSemidef).comp (φ := fun v => toLp 2 fun a => √n * (v a - μ a))
      (ψ := id) (by fun_prop) measurable_id
  have hW1 : IsProbabilityMeasure (wishart (Fin (Fintype.card r - 1)) S') := by
    rw [← hW.map_eq]; infer_instance
  have hchi : IsProbabilityMeasure (chiSq k) := chisq_isProbabilityMeasure hk
  have hchim : IsProbabilityMeasure (chiSq (Fintype.card c)) :=
    chisq_isProbabilityMeasure Fintype.card_pos
  have hjoint : ν.map (fun y => (Zv y, wishSampleCov y)) =
      (multivariateGaussian 0 S).prod (wishart (Fin (Fintype.card r - 1)) S') := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hSm.aemeasurable).mp hind,
      hZ.map_eq, (HasLaw.comp ⟨hSm.aemeasurable, rfl⟩ HasLaw.id).map_eq.symm.trans hW.map_eq]
  -- the quadratic form `Q = Z'Σ⁻¹Z ~ χ²_m`
  set q : EuclideanSpace ℝ c → ℝ := fun z => ofLp z ⬝ᵥ S⁻¹ *ᵥ ofLp z
  have hqm : Measurable q := by simp only [q]; fun_prop
  have hQ : HasLaw q (chiSq (Fintype.card c)) (multivariateGaussian 0 S) := by
    have h := gq_mahalanobis hS (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ c) S))
    simp only [sub_zero, id_eq] at h
    exact h
  have hq0 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ c) S), q z ≠ 0 := by
    rw [ae_iff]
    have h0 := chisq_singleton (Fintype.card c) 0
    rw [← hQ.map_eq, Measure.map_apply hqm (measurableSet_singleton 0)] at h0
    simpa [Set.preimage, not_not] using h0
  -- the conditional law of `V = (Z'Σ'⁻¹Z)(Z'Σ̂⁻¹Z)⁻¹` given `Z`
  set g : EuclideanSpace ℝ c → Matrix c c ℝ → ℝ :=
    fun z W => (ofLp z ⬝ᵥ S'⁻¹ *ᵥ ofLp z) * (ofLp z ⬝ᵥ W⁻¹ *ᵥ ofLp z)⁻¹
  have hgm : Measurable (Function.uncurry g) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ c × Matrix c c ℝ =>
        (ofLp p.1 ⬝ᵥ S'⁻¹ *ᵥ ofLp p.1, ofLp p.1 ⬝ᵥ p.2 *ᵥ ofLp p.1) := by fun_prop
    have : Function.uncurry g = (fun x : ℝ × ℝ => x.1 * x.2⁻¹) ∘
        (fun p : EuclideanSpace ℝ c × Matrix c c ℝ =>
          (ofLp p.1 ⬝ᵥ S'⁻¹ *ᵥ ofLp p.1, ofLp p.1 ⬝ᵥ p.2 *ᵥ ofLp p.1)) ∘
        (fun p : EuclideanSpace ℝ c × Matrix c c ℝ => (p.1, p.2⁻¹)) := rfl
    rw [this]
    exact (measurable_fst.mul measurable_snd.inv).comp
      (hcont.measurable.comp (measurable_fst.prodMk (wsh_measurable_inv.comp measurable_snd)))
  have hsec := wsh_map_prod_section (multivariateGaussian (0 : EuclideanSpace ℝ c) S)
    (wishart (Fin (Fintype.card r - 1)) S') (chiSq k) hgm (hq0.mono fun z hz => by
      have hz' : ofLp z ≠ 0 := by
        intro h0; apply hz; simp only [q, h0, zero_dotProduct]
      have hS' : S'.PosDef := hS.smul (inv_pos.mpr hn1pos)
      have h := theorem_11_11 (r := Fin (Fintype.card r - 1)) (by simp; omega) hS' hz'
      rw [Fintype.card_fin, show Fintype.card r - 1 - Fintype.card c + 1 = k by omega] at h
      exact h)
  -- the joint law of `(Q, V)` is `χ²_m ⊗ χ²_{n−m}`
  have hQV : ν.map (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) =
      (chiSq (Fintype.card c)).prod (chiSq k) := by
    have e : (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) =
        Prod.map q id ∘ (fun p => (p.1, g p.1 p.2)) ∘ fun y => (Zv y, wishSampleCov y) := rfl
    have hpair : Measurable (fun p : EuclideanSpace ℝ c × Matrix c c ℝ => (p.1, g p.1 p.2)) :=
      measurable_fst.prodMk hgm
    have hZS : Measurable (fun y => (Zv y, wishSampleCov y)) := hZm.prodMk hSm
    rw [e, ← Measure.map_map (hqm.prodMap measurable_id) (hpair.comp hZS),
      ← Measure.map_map hpair hZS, hjoint, hsec,
      ← Measure.map_prod_map _ _ hqm measurable_id, hQ.map_eq, Measure.map_id]
  -- `T² = m(n − 1)/(n − m) · (Q/m)/(V/(n − m))` whenever `Q ≠ 0`
  have hTm : Measurable (wishHotelling μ : EuclideanSpace ℝ (r × c) → ℝ) := by
    have hD : Measurable fun y : EuclideanSpace ℝ (r × c) => fun a => wishMean y a - μ a := by
      unfold wishMean; fun_prop
    have hcont : Continuous fun p : (c → ℝ) × Matrix c c ℝ => p.1 ⬝ᵥ p.2 *ᵥ p.1 := by
      fun_prop
    unfold wishHotelling
    exact measurable_const.mul (hcont.measurable.comp (hD.prodMk (wsh_measurable_inv.comp hSm)))
  have hae : ∀ᵐ y ∂ν, q (Zv y) ≠ 0 := by
    have := hZ.map_eq
    rw [← this] at hq0
    exact ae_of_ae_map hZm.aemeasurable hq0
  set F : ℝ × ℝ → ℝ := fun p => m * (n - 1) / (n - m) * ((p.1 / m) / (p.2 / k))
  refine ⟨hTm.aemeasurable, ?_⟩
  have hcongr : ν.map (wishHotelling μ) =
      ν.map (F ∘ fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) := by
    refine Measure.map_congr (hae.mono fun y hy => ?_)
    set D : c → ℝ := fun a => wishMean y a - μ a
    set x := D ⬝ᵥ (wishSampleCov y)⁻¹ *ᵥ D
    have hzD : ofLp (Zv y) = √n • D := by
      ext a; simp [Zv, D]
    have hsq : √n * √n = n := Real.mul_self_sqrt hn.le
    have hZW : ofLp (Zv y) ⬝ᵥ (wishSampleCov y)⁻¹ *ᵥ ofLp (Zv y) = n * x := by
      rw [hzD, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hsq]
    have hZS : ofLp (Zv y) ⬝ᵥ S'⁻¹ *ᵥ ofLp (Zv y) = (n - 1) * q (Zv y) := by
      rw [hS'inv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Function.comp_apply, F, g, hZW, hZS, hkm]
    rw [show wishHotelling μ y = n * x from rfl]
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · have hnm : n - m ≠ 0 := by linarith
      field_simp
  have hQVm : Measurable (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) :=
    (hqm.comp hZm).prodMk (hgm.comp (hZm.prodMk hSm))
  have hFm : Measurable F := by simp only [F]; fun_prop
  rw [hcongr, ← Measure.map_map hFm hQVm, hQV, fDist, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-! ### Definition 11.2 and Theorem 11.10 (proved in F3) -/

/-- **Hansen, Definition 11.2** (p. 329): `W_m(n, Σ)` is the law of `Y'Y` for an `n × m` matrix
`Y ~ N(0, Iₙ ⊗ Σ)` (F3's `wishart`; the definition needs mean zero, F3
`wish_def_printed_false`). -/
theorem def_11_2 (S : Matrix c c ℝ) :
    wishart r S = (multivariateGaussian 0 ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishartStat := rfl

/-- **Hansen, Theorem 11.10** (p. 329): `Σ̂ ~ W_m(n − 1, Σ/(n − 1))` for independent `N(μ, Σ)`
rows (proved in F3 as `wish_sampleCov`). -/
theorem theorem_11_10 [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishSampleCov =
      wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S) :=
  wish_sampleCov μ hS

/-- **Hansen, Theorem 11.12, printed scaling refuted** (p. 330): the printed law
`m/((n − m)(n − 1)) F(m, n − m)` fails already at `m = 1`, `n ≥ 3` (F3
`wish_hotelling_printed_false`; the correct law is `theorem_11_12`). -/
theorem theorem_11_12_printed_false (hn : 3 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0)
      ((fDist 1 (Fintype.card r - 1)).map fun x ↦
        1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1)) * x)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) :=
  wish_hotelling_printed_false hn μ0 hσ

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Seemingly unrelated regression

Hansen, *Econometrics* (2022), §§11.7–11.8, pp. 313–316, with Exercises 11.9, 11.10 and 11.12.

Defined: the GLS/SUR estimator `(X̄'(Iₙ ⊗ W)X̄)⁻¹X̄'(Iₙ ⊗ W)Y` at a weight `W` (`sysGLSv`; GLS at
`W = Σ⁻¹`, (11.16)–(11.17); SUR at `W = Σ̂⁻¹`, (11.18)), and the expectation of a random matrix
taken entrywise (`sysE`).

Proved:
* (11.16) = (11.17): `X̄'(Iₙ ⊗ Σ⁻¹)X̄ = ∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ` and `X̄'(Iₙ ⊗ Σ⁻¹)Y = ∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ`
  (`eq_11_17`); least squares on the data premultiplied by `Σ^{-1/2}` is GLS (`eq_11_16`,
  Exercise 11.9; any `R` with `R'R = Σ⁻¹`);
* §11.8: SUR equals least squares with common regressors, for every nonsingular weight
  (`sur_eq_ols_common`), and with a diagonal weight for any regressors (`sur_eq_ols_diag`);
* **Theorem 11.5** (`theorem_11_5`): `V*_β = E[X̄'Σ⁻¹X̄]⁻¹ ≤ Q⁻¹E[X̄'ΣX̄]Q⁻¹ = V_β` in the Loewner
  order, through the inequality of the hint to Exercise 11.12,
  `E[X̄'X̄]E[X̄'Σ⁻¹X̄]⁻¹E[X̄'X̄] ≤ E[X̄'ΣX̄]` (`sur_hint_ineq`), a matrix Cauchy–Schwarz inequality.
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {kk : ι → Type*}
  [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)]

/-- Hansen, (11.16)–(11.18), pp. 313–314: the GLS estimator at weight `W`,
`(X̄'(Iₙ ⊗ W)X̄)⁻¹X̄'(Iₙ ⊗ W)y` (GLS at `W = Σ⁻¹`; SUR at `W = Σ̂⁻¹`). -/
noncomputable def sysGLSv (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ)
    (y : n × ι → ℝ) : (Σ j, kk j) → ℝ :=
  ((sysX X)ᵀ * obsBlock (fun _ => W) * sysX X)⁻¹ *ᵥ (((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ y)

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- `X̄'(Iₙ ⊗ W)y = ∑ᵢ X̄ᵢ'W yᵢ`. -/
theorem sur_moment_sum (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (y : n × ι → ℝ) :
    ((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ y =
      ∑ i, ((sysXi X i)ᵀ * W) *ᵥ fun j => y (i, j) := by
  rw [← mulVec_mulVec, sys_moment_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec]
  congr 1
  ext j
  simp only [obsBlock, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Hansen, (11.17) = (11.16)** (pp. 313–314, Exercise 11.10): the GLS estimator in vector
form equals `(∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ)⁻¹(∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ)`. -/
theorem eq_11_17 (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (Y : Matrix n ι ℝ) :
    sysGLSv X W (sysY Y) =
      (∑ i, (sysXi X i)ᵀ * W * sysXi X i)⁻¹ *ᵥ ∑ i, ((sysXi X i)ᵀ * W) *ᵥ Y i := by
  rw [sysGLSv, sys_sandwich_sum, sur_moment_sum]
  rfl

/-- **Hansen, (11.16)** (p. 313, Exercise 11.9): least squares applied to the transformed
system `RYᵢ = RX̄ᵢβ + Reᵢ`, with `R'R = Σ⁻¹` (e.g. `R = Σ^{-1/2}`), is the GLS estimator
`(∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ)⁻¹(∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ)`. -/
theorem eq_11_16 (X : (j : ι) → Matrix n (kk j) ℝ) (R W : Matrix ι ι ℝ) (hR : Rᵀ * R = W)
    (Y : Matrix n ι ℝ) :
    (∑ i, (R * sysXi X i)ᵀ * (R * sysXi X i))⁻¹ *ᵥ ∑ i, (R * sysXi X i)ᵀ *ᵥ (R *ᵥ Y i) =
      sysGLSv X W (sysY Y) := by
  rw [eq_11_17]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, transpose_mul, Matrix.mul_assoc, hR]

/-- If `A` is nonsingular and `Ab = c` then `A⁻¹c = b`. -/
theorem sur_inv_mulVec_of {q : Type*} [Fintype q] [DecidableEq q] {A : Matrix q q ℝ}
    (hA : A.det ≠ 0) {b c : q → ℝ} (h : A *ᵥ b = c) : A⁻¹ *ᵥ c = b := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

omit [∀ j, DecidableEq (kk j)] in
/-- The GLS normal equations at the stacked equation-by-equation OLS coefficients:
`(X̄'(I ⊗ W)(y − X̄b))_{(j,a)} = ∑_{j'} W_{jj'} ∑ᵢ X_{jia}(y_{ij'} − X_{j'i}'b_{j'})`. -/
theorem sur_resid_apply (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (y : n × ι → ℝ)
    (b : (Σ j, kk j) → ℝ) (j : ι) (a : kk j) :
    (((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ (y - sysX X *ᵥ b)) ⟨j, a⟩ =
      ∑ j', W j j' * ∑ i, X j i a * (y (i, j') - X j' i ⬝ᵥ partVec b j') := by
  rw [sur_moment_sum, Finset.sum_apply]
  have hxi : ∀ i (v : ι → ℝ), ((sysXi X i)ᵀ *ᵥ v) ⟨j, a⟩ = X j i a * v j := by
    intro i v
    simp only [mulVec, dotProduct, transpose_apply, sys_xi_apply, ite_mul, zero_mul]
    simp
  simp only [← mulVec_mulVec, hxi, Pi.sub_apply, sys_mulVec_apply]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (kk j)] in
/-- The OLS normal equations of one equation: `Xⱼ'(Yⱼ − Xⱼβ̂ⱼ) = 0`. -/
theorem sur_ols_normal {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (a : k) :
    ∑ i, X i a * (y i - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 := by
  have h1 : Xᵀ *ᵥ (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = Xᵀ *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  have h : Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 := by
    rw [mulVec_sub, h1, sub_self]
  have e : ∑ i, X i a * (y i - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) =
      (Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)))) a := by
    simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply]
  rw [e, h, Pi.zero_apply]

/-- **Hansen, §11.8** (p. 315): with common regressors `Xⱼ = X` the SUR (GLS) estimator equals
least squares for every nonsingular weight `W` (in particular `W = Σ̂⁻¹`). -/
theorem sur_eq_ols_common {k : Type*} [Fintype k] [DecidableEq k] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (W : Matrix ι ι ℝ)
    (hW : ((sysX (fun _ : ι => Xc))ᵀ * obsBlock (fun _ => W) * sysX (fun _ : ι => Xc)).det ≠ 0)
    (Y : Matrix n ι ℝ) :
    sysGLSv (fun _ : ι => Xc) W (sysY Y) = sysLS (fun _ : ι => Xc) Y := by
  refine sur_inv_mulVec_of hW ?_
  have h0 : ((sysX fun _ : ι => Xc)ᵀ * obsBlock (fun _ => W)) *ᵥ
      (sysY Y - sysX (fun _ : ι => Xc) *ᵥ sysLS (fun _ : ι => Xc) Y) = 0 := by
    ext ⟨j, a⟩
    rw [sur_resid_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [(eq_11_4 _ Y fun _ => hX).2 j']
    simp only [eqOLS, sysY]
    rw [sur_ols_normal Xc hX (fun i => Y i j') a, mul_zero]
  rw [mulVec_sub, sub_eq_zero] at h0
  rw [← mulVec_mulVec]
  exact h0.symm

/-- **Hansen, §11.8** (p. 316): with a diagonal weight `W = diag(w₁, …, w_m)`, `wⱼ ≠ 0` (for
example `Σ = diag(σ₁², …, σ_m²)` and `W = Σ⁻¹`), the GLS estimator equals equation-by-equation
least squares for any regressors. -/
theorem sur_eq_ols_diag (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ∀ j, ((X j)ᵀ * X j).det ≠ 0)
    (w : ι → ℝ)
    (hW : ((sysX X)ᵀ * obsBlock (fun _ => diagonal w) * sysX X).det ≠ 0) (Y : Matrix n ι ℝ) :
    sysGLSv X (diagonal w) (sysY Y) = sysLS X Y := by
  refine sur_inv_mulVec_of hW ?_
  have h0 : ((sysX X)ᵀ * obsBlock (fun _ => diagonal w)) *ᵥ (sysY Y - sysX X *ᵥ sysLS X Y) =
      0 := by
    ext ⟨j, a⟩
    rw [sur_resid_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hj : j = j'
    · subst hj
      rw [(eq_11_4 _ Y hX).2 j]
      simp only [eqOLS, sysY]
      rw [sur_ols_normal (X j) (hX j) (fun i => Y i j) a, mul_zero]
    · rw [diagonal_apply_ne _ hj, zero_mul]
  rw [mulVec_sub, sub_eq_zero] at h0
  rw [← mulVec_mulVec]
  exact h0.symm

omit [Fintype n] [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, §11.8 (p. 316): for a diagonal matrix `diag(w₁, …, w_m)`,
`diag(w)X̄ᵢ = X̄ᵢ diag(w₁I_{k₁}, …, w_mI_{k_m})`; with `Σ = diag(σ₁², …, σ_m²)`,
`Σ^{-1/2} = diag(σⱼ⁻¹)` gives the weights `wⱼ = σⱼ⁻¹` (the book prints `σⱼ^{-1/2}`). -/
theorem sur_diag_scaling (X : (j : ι) → Matrix n (kk j) ℝ) (w : ι → ℝ) (i : n)
    [∀ j, DecidableEq (kk j)] :
    diagonal w * sysXi X i =
      sysXi X i * blockDiagonal' fun j => w j • (1 : Matrix (kk j) (kk j) ℝ) := by
  ext j ⟨l, a⟩
  rw [diagonal_mul, mul_apply, Fintype.sum_sigma, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single a]
    · by_cases h : l = j
      · subst h; simp [sys_xi_apply, mul_comm]
      · simp [sys_xi_apply, h]
    · intro b _ hb; simp [one_apply_ne hb]
    · simp
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ hl', mul_zero]
  · simp

/-- **Hansen, §11.8, printed scaling refuted** (p. 316): for `Σ = diag(σ₁², …, σ_m²)` the
diagonal entries of `Σ^{-1/2}` are `σⱼ⁻¹ = (√(σⱼ²))⁻¹`, not `σⱼ^{-1/2} = (√σⱼ)⁻¹`: at `σⱼ = 4`
these are `1/4` and `1/2`. -/
theorem sur_diag_printed_false : ¬ ∀ σ : ℝ, 0 < σ → (√(σ ^ 2))⁻¹ = (√σ)⁻¹ := by
  intro h
  have h4 := h 4 (by norm_num)
  rw [Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h4
  norm_num at h4

/-! ### Theorem 11.5: efficiency of SUR -/

/-- The expectation `E[A]` of a random matrix, entrywise. -/
noncomputable def sysE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p q : Type*}
    (A : Ω → Matrix p q ℝ) : Matrix p q ℝ :=
  Matrix.of fun a b => ∫ ω, A ω a b ∂P

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- `x'E[A]y = E[x'Ay]` for a random matrix with integrable entries. -/
theorem sur_quad_sysE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    {A : Ω → Matrix q q ℝ} (hA : ∀ a b, Integrable (fun ω => A ω a b) P) (x y : q → ℝ) :
    x ⬝ᵥ (sysE P A *ᵥ y) = ∫ ω, x ⬝ᵥ (A ω *ᵥ y) ∂P := by
  simp only [sysE, dotProduct, mulVec, of_apply]
  rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ =>
    ((hA a b).mul_const _)).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun b _ => (hA a b).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

omit [Fintype n] [DecidableEq n] [DecidableEq ι] in
/-- The entries of `X̄'MX̄` are integrable when the entries of `X̄` are square integrable. -/
theorem sur_integrable_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*}
    {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    (M : Matrix ι ι ℝ) (a b : q) : Integrable (fun ω => ((X ω)ᵀ * M * X ω) a b) P := by
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  refine integrable_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => ?_
  have h := (hX j a).integrable_mul (hX j' b)
  have : (fun ω => X ω j a * M j j' * X ω j' b) = fun ω => M j j' * (X ω j a * X ω j' b) := by
    funext ω; ring
  rw [this]
  exact h.const_mul _

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- `u'Σu − 2u'v + v'Σ⁻¹v = (u − Σ⁻¹v)'Σ(u − Σ⁻¹v) ≥ 0` for `Σ > 0`. -/
theorem sur_pointwise_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (u v : ι → ℝ) [Fintype ι]
    [DecidableEq ι] :
    0 ≤ u ⬝ᵥ (S *ᵥ u) - 2 * (u ⬝ᵥ v) + v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have h := hS.posSemidef.dotProduct_mulVec_nonneg (u - S⁻¹ *ᵥ v)
  simp only [star_trivial] at h
  have e : (u - S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (u - S⁻¹ *ᵥ v)) =
      u ⬝ᵥ (S *ᵥ u) - 2 * (u ⬝ᵥ v) + v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    have h1 : S *ᵥ (S⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
    have h2 : S⁻¹ *ᵥ v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSt, h1, dotProduct_comm]
    rw [mulVec_sub, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2]
    rw [dotProduct_comm (S⁻¹ *ᵥ v) v]
    ring
  linarith

/-- **Hansen, hint to Exercise 11.12** (p. 331), a matrix Cauchy–Schwarz inequality:
`E[X̄'X̄](E[X̄'Σ⁻¹X̄])⁻¹E[X̄'X̄] ≤ E[X̄'ΣX̄]` for `Σ > 0`. -/
theorem sur_hint_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    [DecidableEq q] {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (sysE P (fun ω => (X ω)ᵀ * S * X ω) -
      sysE P (fun ω => (X ω)ᵀ * X ω) * (sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω))⁻¹ *
        sysE P (fun ω => (X ω)ᵀ * X ω)).PosSemidef := by
  set Q := sysE P (fun ω => (X ω)ᵀ * X ω)
  set Qs := sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω)
  set Om := sysE P (fun ω => (X ω)ᵀ * S * X ω)
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have hSit : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hsym : ∀ M : Matrix ι ι ℝ, Mᵀ = M →
      (sysE P (fun ω => (X ω)ᵀ * M * X ω))ᵀ = sysE P (fun ω => (X ω)ᵀ * M * X ω) := by
    intro M hM
    ext a b
    simp only [sysE, transpose_apply, of_apply]
    congr 1
    funext ω
    rw [← transpose_apply ((X ω)ᵀ * M * X ω), transpose_mul, transpose_mul, transpose_transpose,
      hM, Matrix.mul_assoc]
  have hQt : Qᵀ = Q := by
    have := hsym 1 transpose_one
    simp only [Matrix.mul_one] at this
    exact this
  have hQst : Qsᵀ = Qs := hsym _ hSit
  have hOmt : Omᵀ = Om := hsym _ hSt
  have hQsit : Qs⁻¹ᵀ = Qs⁻¹ := by rw [transpose_nonsing_inv, hQst]
  have hint1 : ∀ a b, Integrable (fun ω => ((X ω)ᵀ * X ω) a b) P := by
    intro a b
    have := sur_integrable_sandwich hX 1 a b
    simpa only [Matrix.mul_one] using this
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, transpose_mul, hOmt,
      hQt, hQsit, Matrix.mul_assoc]
  simp only [star_trivial]
  set w := Qs⁻¹ *ᵥ (Q *ᵥ z)
  have hQsu : IsUnit Qs.det ∨ ¬ IsUnit Qs.det := em _
  -- `z'QQs⁻¹Qz = z'Qw = w'Qs w` (when `Qs` is singular both `Qs⁻¹ = 0` sides vanish)
  have hzQw : z ⬝ᵥ ((Q * Qs⁻¹ * Q) *ᵥ z) = z ⬝ᵥ (Q *ᵥ w) := by
    simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  have hwQw : w ⬝ᵥ (Qs *ᵥ w) = z ⬝ᵥ (Q *ᵥ w) := by
    rcases hQsu with hu | hu
    · have : Qs *ᵥ w = Q *ᵥ z := by
        simp only [w, mulVec_mulVec]
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
      rw [this, dotProduct_mulVec, ← mulVec_transpose, hQt, dotProduct_comm]
    · have : Qs⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ hu
      simp [w, this]
  have hA1 := sur_integrable_sandwich hX S
  have hA2 := hint1
  have hA3 := sur_integrable_sandwich hX S⁻¹
  have hI : ∀ (A : Ω → Matrix q q ℝ), (∀ a b, Integrable (fun ω => A ω a b) P) →
      ∀ x y : q → ℝ, Integrable (fun ω => x ⬝ᵥ (A ω *ᵥ y)) P := by
    intro A hA x y
    simp only [dotProduct, mulVec]
    exact integrable_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ =>
      (hA a b).mul_const _).const_mul _
  have key : z ⬝ᵥ ((Om - Q * Qs⁻¹ * Q) *ᵥ z) =
      ∫ ω, (z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) - 2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w)) +
        w ⬝ᵥ (((X ω)ᵀ * S⁻¹ * X ω) *ᵥ w)) ∂P := by
    have hf : Integrable (fun ω => z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) -
        2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w))) P :=
      (hI _ hA1 z z).sub ((hI _ hA2 z w).const_mul 2)
    have h2 : Integrable (fun ω => 2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w))) P :=
      (hI _ hA2 z w).const_mul 2
    have q1 : ∫ ω, z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) ∂P = z ⬝ᵥ (Om *ᵥ z) :=
      (sur_quad_sysE hA1 z z).symm
    have q2 : ∫ ω, z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w) ∂P = z ⬝ᵥ (Q *ᵥ w) :=
      (sur_quad_sysE hA2 z w).symm
    have q3 : ∫ ω, w ⬝ᵥ (((X ω)ᵀ * S⁻¹ * X ω) *ᵥ w) ∂P = w ⬝ᵥ (Qs *ᵥ w) :=
      (sur_quad_sysE hA3 w w).symm
    symm
    rw [integral_add hf (hI _ hA3 w w), integral_sub (hI _ hA1 z z) h2, integral_const_mul,
      q1, q2, q3, sub_mulVec, dotProduct_sub, hzQw, hwQw]
    ring
  rw [key]
  refine integral_nonneg fun ω => ?_
  have h := sur_pointwise_nonneg hS (X ω *ᵥ z) (X ω *ᵥ w)
  have e : ∀ (M : Matrix ι ι ℝ) (x y : q → ℝ),
      x ⬝ᵥ (((X ω)ᵀ * M * X ω) *ᵥ y) = (X ω *ᵥ x) ⬝ᵥ (M *ᵥ (X ω *ᵥ y)) := by
    intro M x y
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e2 := e 1 z w
  simp only [Matrix.mul_one, one_mulVec] at e2
  rw [e S z z, e2, e S⁻¹ w w]
  exact h

/-- **Hansen, Theorem 11.5** (p. 314, Exercise 11.12): if `Σ > 0` and `Q = E[X̄'X̄]`,
`E[X̄'Σ⁻¹X̄]` are nonsingular, then `V*_β = (E[X̄'Σ⁻¹X̄])⁻¹ ≤ Q⁻¹E[X̄'ΣX̄]Q⁻¹ = V_β` (the latter
the homoskedastic `V_β` of (11.10)), so SUR is asymptotically at least as efficient as least
squares. -/
theorem theorem_11_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    [DecidableEq q] {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hQ : (sysE P (fun ω => (X ω)ᵀ * X ω)).det ≠ 0) :
    ((sysE P (fun ω => (X ω)ᵀ * X ω))⁻¹ * sysE P (fun ω => (X ω)ᵀ * S * X ω) *
        (sysE P (fun ω => (X ω)ᵀ * X ω))⁻¹ -
      (sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω))⁻¹).PosSemidef := by
  set Q := sysE P (fun ω => (X ω)ᵀ * X ω)
  set Qs := sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω)
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hQt : Qᵀ = Q := by
    ext a b
    simp only [Q, sysE, transpose_apply, of_apply, mul_apply]
    exact integral_congr_ae (ae_of_all _ fun ω => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h := (sur_hint_ineq hX hS).mul_mul_conjTranspose_same Q⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hQt, Matrix.mul_sub,
    Matrix.sub_mul] at h
  have e : Q⁻¹ * (Q * Qs⁻¹ * Q) * Q⁻¹ = Qs⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv _ hQu, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hQu,
      Matrix.one_mul]
  rw [e] at h
  exact h

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian maximum likelihood for regression systems

Hansen, *Econometrics* (2022), §11.9, pp. 316–317. With `e ~ N(0, Σ)` independent of the
regressors and `S = Σ⁻¹`, the log-likelihood of the sample is
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2) log det S − ½ ∑ᵢ (Yᵢ − X̄ᵢβ)'S(Yᵢ − X̄ᵢβ)` (`sysLogLik`).

Proved:
* `∑ᵢ rᵢ'Srᵢ = n tr(SΣ̂(β))` (`mle_rss_trace`), so `ℓₙ = const + (n/2)(log det S − tr(SΣ̂(β)))`
  (`mle_loglik_trace`);
* the first-order condition in `β`: for fixed `S` the residual sum of squares decomposes as
  `RSS(β) = RSS(β̂(S)) + (β − β̂(S))'G(β − β̂(S))` around the GLS estimator `β̂(S)`
  (`mle_rss_decomp`), so `β̂(S)` is the unique maximiser of `ℓₙ(·, S)` when `G` is positive
  definite (`mle_beta_step`);
* the first-order condition in `S`: `Σ̂(β)⁻¹` is the unique maximiser of `ℓₙ(β, ·)` (Hayashi's
  `mvr_logdet_trace`) (`mle_sigma_step`);
* **§11.9**: a maximum-likelihood estimator `(β̂, Ŝ)` satisfies `β̂ = β̂_GLS(Ŝ)`,
  `Ŝ⁻¹ = Σ̂(β̂)`, the fixed point of iterated SUR (`mle_eq_iterated_sur`); with common regressors
  `β̂_mle = β̂_ols` and `Σ̂_mle = Σ̂_ols` (`mle_common`).

Hansen's "first-order conditions" via the matrix derivatives of Appendix A.20 are replaced by
the corresponding exact maximisation statements (the derivative of `log det` is F1's
`calc_logdet_posDef`; the maximisation argument needs no calculus).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory Econometrics.MatrixAlgebra

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {kk : ι → Type*}
  [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)]

/-- The residual `rᵢ(β) = Yᵢ − X̄ᵢβ`. -/
def sysResid (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (b : (Σ j, kk j) → ℝ) (i : n) :
    ι → ℝ :=
  Y i - sysXi X i *ᵥ b

/-- The weighted residual sum of squares `∑ᵢ rᵢ(β)'S rᵢ(β)`. -/
def sysRSS (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (b : (Σ j, kk j) → ℝ)
    (S : Matrix ι ι ℝ) : ℝ :=
  ∑ i, sysResid X Y b i ⬝ᵥ (S *ᵥ sysResid X Y b i)

/-- Hansen, p. 316: the Gaussian log-likelihood
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2) log det S − ½ ∑ᵢ (Yᵢ − X̄ᵢβ)'S(Yᵢ − X̄ᵢβ)`. -/
noncomputable def sysLogLik (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  -((Fintype.card n : ℝ) * Fintype.card ι / 2) * Real.log (2 * Real.pi) +
    (Fintype.card n : ℝ) / 2 * Real.log S.det - sysRSS X Y b S / 2

/-- The GLS weight matrix `G(S) = ∑ᵢ X̄ᵢ'SX̄ᵢ`. -/
def sysG (X : (j : ι) → Matrix n (kk j) ℝ) (S : Matrix ι ι ℝ) :
    Matrix (Σ j, kk j) (Σ j, kk j) ℝ :=
  ∑ i, (sysXi X i)ᵀ * S * sysXi X i

omit [DecidableEq n] [DecidableEq ι] [∀ j, DecidableEq (kk j)] in
/-- `tr(S rr') = r'Sr`. -/
theorem mle_trace_vecMulVec (S : Matrix ι ι ℝ) (r : ι → ℝ) :
    (S * vecMulVec r r).trace = r ⬝ᵥ (S *ᵥ r) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, p. 316: `∑ᵢ rᵢ'Srᵢ = n tr(SΣ̂(β))` with `Σ̂(β) = n⁻¹∑ᵢ rᵢrᵢ'` (for `n ≥ 1`). -/
theorem mle_rss_trace [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) :
    sysRSS X Y b S = (Fintype.card n : ℝ) * (S * sysSigmaHat X Y b).trace := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sysSigmaHat, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul, Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun i _ => (mle_trace_vecMulVec S _).symm

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, p. 316, the log-likelihood in trace form:
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2)(log det S − tr(SΣ̂(β)))`. -/
theorem mle_loglik_trace [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) :
    sysLogLik X Y b S = -((Fintype.card n : ℝ) * Fintype.card ι / 2) * Real.log (2 * Real.pi) +
      (Fintype.card n : ℝ) / 2 * (Real.log S.det - (S * sysSigmaHat X Y b).trace) := by
  rw [sysLogLik, mle_rss_trace]
  ring

/-- The GLS normal equations: `∑ᵢ X̄ᵢ'S(Yᵢ − X̄ᵢβ̂(S)) = 0`. -/
theorem mle_normal_eq (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (S : Matrix ι ι ℝ)
    (hG : (sysG X S).det ≠ 0) :
    ∑ i, ((sysXi X i)ᵀ * S) *ᵥ sysResid X Y (sysGLSv X S (sysY Y)) i = 0 := by
  have hb := eq_11_17 X S Y
  simp only [sysResid, mulVec_sub, Finset.sum_sub_distrib, mulVec_mulVec, ← sum_mulVec]
  rw [hb]
  change _ - sysG X S *ᵥ ((sysG X S)⁻¹ *ᵥ _) = 0
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG), one_mulVec, sub_self]

/-- Hansen, §11.9, the first-order condition in `β`: for `S` symmetric and `G(S)` nonsingular,
`RSS(β) = RSS(β̂(S)) + (β − β̂(S))'G(S)(β − β̂(S))`, with `β̂(S)` the GLS estimator. -/
theorem mle_rss_decomp (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) {S : Matrix ι ι ℝ}
    (hSt : Sᵀ = S) (hG : (sysG X S).det ≠ 0) (b : (Σ j, kk j) → ℝ) :
    sysRSS X Y b S = sysRSS X Y (sysGLSv X S (sysY Y)) S +
      (b - sysGLSv X S (sysY Y)) ⬝ᵥ (sysG X S *ᵥ (b - sysGLSv X S (sysY Y))) := by
  set bg := sysGLSv X S (sysY Y)
  set d := b - bg
  have hN := mle_normal_eq X Y S hG
  have hr : ∀ i, sysResid X Y b i = sysResid X Y bg i - sysXi X i *ᵥ d := by
    intro i
    simp only [sysResid, d, mulVec_sub]
    abel
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hSt, dotProduct_comm]
  have hcross : ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) = 0 := by
    have : ∀ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) =
        d ⬝ᵥ (((sysXi X i)ᵀ * S) *ᵥ sysResid X Y bg i) := by
      intro i
      symm
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [Finset.sum_congr rfl fun i _ => this i, ← dotProduct_sum, hN, dotProduct_zero]
  have hquad : ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ (sysXi X i *ᵥ d)) = d ⬝ᵥ (sysG X S *ᵥ d) := by
    simp only [sysG, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec d, vecMul_transpose]
  simp only [sysRSS, hr, mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib]
  rw [← hquad]
  have h2 : ∑ i, sysResid X Y bg i ⬝ᵥ (S *ᵥ (sysXi X i *ᵥ d)) =
      ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) :=
    Finset.sum_congr rfl fun i _ => hsym _ _
  rw [h2, hcross]
  ring

/-- Hansen, §11.9, the `β`-step: for `S` symmetric with `G(S) > 0`, the GLS estimator `β̂(S)`
maximises `ℓₙ(·, S)`, uniquely. -/
theorem mle_beta_step (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) {S : Matrix ι ι ℝ}
    (hSt : Sᵀ = S) (hG : (sysG X S).PosDef) (b : (Σ j, kk j) → ℝ) :
    sysLogLik X Y b S ≤ sysLogLik X Y (sysGLSv X S (sysY Y)) S ∧
      (sysLogLik X Y b S = sysLogLik X Y (sysGLSv X S (sysY Y)) S →
        b = sysGLSv X S (sysY Y)) := by
  have hd := mle_rss_decomp X Y hSt hG.det_pos.ne' b
  have hq : 0 ≤ (b - sysGLSv X S (sysY Y)) ⬝ᵥ
      (sysG X S *ᵥ (b - sysGLSv X S (sysY Y))) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (b - sysGLSv X S (sysY Y))
  refine ⟨?_, fun h => ?_⟩
  · simp only [sysLogLik, hd]; linarith
  · simp only [sysLogLik, hd] at h
    by_contra hne
    have hpos := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    linarith

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, §11.9, the `S`-step: if `Σ̂(β) > 0` then `S = Σ̂(β)⁻¹` maximises `ℓₙ(β, ·)` over
positive definite `S`, uniquely (Hayashi's `mvr_logdet_trace`). -/
theorem mle_sigma_step [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (hSg : (sysSigmaHat X Y b).PosDef) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    sysLogLik X Y b A ≤ sysLogLik X Y b (sysSigmaHat X Y b)⁻¹ ∧
      (sysLogLik X Y b A = sysLogLik X Y b (sysSigmaHat X Y b)⁻¹ →
        A = (sysSigmaHat X Y b)⁻¹) := by
  obtain ⟨⟨-, hmax⟩, huniq⟩ := Hayashi.MaximumLikelihoodExamples.mvr_logdet_trace hSg
  have hle := hmax ⟨A, hA, rfl⟩
  have hn : (0 : ℝ) < Fintype.card n / 2 := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    linarith
  simp only [mle_loglik_trace]
  refine ⟨by nlinarith, fun h => huniq A hA ?_⟩
  have h' := add_left_cancel h
  exact mul_left_cancel₀ hn.ne' h'

/-- **Hansen, §11.9** (p. 316): a Gaussian maximum-likelihood estimator `(β̂, Ŝ)` (maximising
`ℓₙ` over `β` and positive definite `S`), with `Ŝ > 0`, `G(Ŝ) > 0` and `Σ̂(β̂) > 0`, satisfies
`β̂ = (∑ᵢ X̄ᵢ'Σ̂⁻¹X̄ᵢ)⁻¹∑ᵢ X̄ᵢ'Σ̂⁻¹Yᵢ` and `Ŝ = Σ̂(β̂)⁻¹`: the MLE is a fixed point of iterated
SUR. -/
theorem mle_eq_iterated_sur [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    {bh : (Σ j, kk j) → ℝ} {Sh : Matrix ι ι ℝ}
    (hmax : ∀ b A, A.PosDef → sysLogLik X Y b A ≤ sysLogLik X Y bh Sh) (hSh : Sh.PosDef)
    (hG : (sysG X Sh).PosDef) (hSg : (sysSigmaHat X Y bh).PosDef) :
    bh = sysGLSv X Sh (sysY Y) ∧ Sh = (sysSigmaHat X Y bh)⁻¹ := by
  have hSt : Shᵀ = Sh := hSh.isHermitian.eq
  obtain ⟨hb1, hb2⟩ := mle_beta_step X Y hSt hG bh
  obtain ⟨hs1, hs2⟩ := mle_sigma_step X Y bh hSg hSh
  have e1 := hmax (sysGLSv X Sh (sysY Y)) Sh hSh
  have e2 := hmax bh (sysSigmaHat X Y bh)⁻¹ hSg.inv
  exact ⟨hb2 (le_antisymm hb1 e1), hs2 (le_antisymm hs1 e2)⟩

omit [DecidableEq n] in
/-- **Hansen, §11.9** (p. 316): with common regressors `X̄ᵢ = Iₘ ⊗ Xᵢ'` the maximum-likelihood
estimator is least squares: `β̂_mle = β̂_ols` and `Σ̂_mle = Ŝ⁻¹ = Σ̂_ols`. -/
theorem mle_common [Nonempty n] {k : Type*} [Fintype k] [DecidableEq k] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (Y : Matrix n ι ℝ) {bh : (Σ _ : ι, k) → ℝ} {Sh : Matrix ι ι ℝ}
    (hmax : ∀ b A, A.PosDef →
      sysLogLik (fun _ : ι => Xc) Y b A ≤ sysLogLik (fun _ : ι => Xc) Y bh Sh)
    (hSh : Sh.PosDef) (hG : (sysG (fun _ : ι => Xc) Sh).PosDef)
    (hSg : (sysSigmaHat (fun _ : ι => Xc) Y bh).PosDef) :
    bh = sysLS (fun _ : ι => Xc) Y ∧
      Sh⁻¹ = sysSigmaHat (fun _ : ι => Xc) Y (sysLS (fun _ : ι => Xc) Y) := by
  classical
  obtain ⟨h1, h2⟩ := mle_eq_iterated_sur _ Y hmax hSh hG hSg
  have hW : ((sysX (fun _ : ι => Xc))ᵀ * obsBlock (fun _ => Sh) *
      sysX (fun _ : ι => Xc)).det ≠ 0 := by
    rw [sys_sandwich_sum]; exact hG.det_pos.ne'
  have hb : bh = sysLS (fun _ : ι => Xc) Y := h1.trans (sur_eq_ols_common Xc hX Sh hW Y)
  refine ⟨hb, ?_⟩
  rw [h2, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSg.det_pos.ne'), hb]

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Reduced rank regression

Hansen, *Econometrics* (2022), §11.11, pp. 317–320, Theorem 11.7. `Ỹ` (`n × m`) and `X̃`
(`n × k`) are the residual matrices from the multivariate regressions of `Y` and `X` on `Z`;
`G` is `k × r`. Given `G` the Gaussian maximum-likelihood estimators of `A`, `C`, `Σ` are least
squares (Hayashi's `mvr_ml_eq_ols` with the Frisch–Waugh–Lovell theorem), with
`nΣ̂(G) = Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ` (`rrS`); the concentrated log-likelihood is
`ℓ̃ₙ(G) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(G)` (`rrLogLik`).

Proved:
* the Theorem A.1.8 step of (11.20):
  `det(nΣ̂(G)) = det(Ỹ'Ỹ) det(G'(X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃)G)/det(G'X̃'X̃G)` (`eq_11_20_det`), with
  `X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃ = X̃'M_Ỹ X̃ ≥ 0` (`rr_sub_eq`);
* **Theorem 11.7**: under the normalisation `G'X̃'X̃G = Iᵣ`, the minimum of `det Σ̂(G)` (the
  maximum of `ℓ̃ₙ`) is `det(Ỹ'Ỹ/n) ∏ⱼ₌₁ʳ (1 − λ̂ⱼ)`, where `λ̂₁ ≥ ⋯` are the generalised eigenvalues
  of `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with respect to `X̃'X̃` (`theorem_11_7_min`); it is attained at the
  generalised eigenvectors of the `r` largest eigenvalues (`theorem_11_7_argmin`); and the
  maximised likelihood is `−(nm/2)(log(2π) + 1) − (n/2) log det(Ỹ'Ỹ/n) − (n/2)∑ⱼ log(1 − λ̂ⱼ)`
  (`theorem_11_7_loglik`), with each `λ̂ⱼ < 1` when `X̃'M_Ỹ X̃ > 0` (`rr_genEig_lt_one`).

The book's constant `(m/2)(n log(2π) − 1)` (and `log det(Ỹ'Ỹ)` for `log det Σ̂`) is misprinted;
the correct constant is in `rrLogLik` (`theorem_11_7_printed_const_false`, corrections).
-/

namespace Hansen.MultivariateRegression

open Matrix Econometrics.MatrixAlgebra

variable {n p k : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype k]
  [DecidableEq k]

/-- `nΣ̂(G) = Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ` (Hansen, p. 318). -/
noncomputable def rrS {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) :
    Matrix p p ℝ :=
  Ytᵀ * Yt - Ytᵀ * Xt * G * (Gᵀ * (Xtᵀ * Xt) * G)⁻¹ * (Gᵀ * (Xtᵀ * Yt))

/-- `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃`. -/
noncomputable def rrA (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) : Matrix k k ℝ :=
  Xtᵀ * Yt * (Ytᵀ * Yt)⁻¹ * (Ytᵀ * Xt)

/-- Hansen, p. 318: the concentrated log-likelihood
`ℓ̃ₙ(G) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(G)`. -/
noncomputable def rrLogLik {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (G : Matrix k (Fin r) ℝ) : ℝ :=
  -((Fintype.card n : ℝ) * Fintype.card p / 2) * (Real.log (2 * Real.pi) + 1) -
    (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • rrS Xt Yt G).det)

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is symmetric. -/
theorem rr_A_isHermitian (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) : (rrA Xt Yt).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [rrA, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- `X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃ = X̃'M_Ỹ X̃`, positive semidefinite, and `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is
symmetric. -/
theorem rr_sub_eq [Finite k] (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hY : (Ytᵀ * Yt).det ≠ 0) :
    Xtᵀ * Xt - rrA Xt Yt = Xtᵀ * annMat Yt * Xt ∧ (Xtᵀ * Xt - rrA Xt Yt).PosSemidef ∧
      (rrA Xt Yt).IsHermitian := by
  have e : Xtᵀ * Xt - rrA Xt Yt = Xtᵀ * annMat Yt * Xt := by
    simp only [rrA, annMat, projMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    have h := (idem_projMat_annMat_posSemidef Yt hY).2.conjTranspose_mul_mul_same Xt
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [rrA, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq k] in
/-- **Hansen, (11.20)** (p. 318), the Theorem A.1.8 step:
`det(Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ) =
det(Ỹ'Ỹ) det(G'(X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃)G)/det(G'X̃'X̃G)`. -/
theorem eq_11_20_det {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ)
    (hY : (Ytᵀ * Yt).det ≠ 0) (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) :
    (rrS Xt Yt G).det =
      (Ytᵀ * Yt).det / (Gᵀ * (Xtᵀ * Xt) * G).det * (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  have h := theorem_A_1_8 (Ytᵀ * Yt) (Ytᵀ * Xt * G) (Gᵀ * (Xtᵀ * Yt)) (Gᵀ * (Xtᵀ * Xt) * G)
    hY hG
  have e : Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G =
      Gᵀ * (Xtᵀ * Xt) * G - Gᵀ * (Xtᵀ * Yt) * (Ytᵀ * Yt)⁻¹ * (Ytᵀ * Xt * G) := by
    simp only [rrA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [rrS, h, e]

omit [DecidableEq n] [DecidableEq k] in
/-- Under the normalisation `G'X̃'X̃G = Iᵣ`, `det(nΣ̂(G)) = det(Ỹ'Ỹ) det(G'(X̃'X̃ − A)G)`. -/
theorem rr_det_normalised {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (G : Matrix k (Fin r) ℝ) (hY : (Ytᵀ * Yt).det ≠ 0) (hG : Gᵀ * (Xtᵀ * Xt) * G = 1) :
    (rrS Xt Yt G).det = (Ytᵀ * Yt).det * (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  rw [eq_11_20_det Xt Yt G hY (by rw [hG, det_one]; exact one_ne_zero), hG, det_one, div_one]

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the minimisation: if `X̃'X̃ > 0` and `Ỹ'Ỹ` is nonsingular,
then over `G` with `G'X̃'X̃G = Iᵣ` (`r ≤ k`) the least value of `det(nΣ̂(G))` is
`det(Ỹ'Ỹ)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`, `λ̂₁ ≥ ⋯ ≥ λ̂ₖ` the generalised eigenvalues of `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with
respect to `X̃'X̃`. -/
theorem theorem_11_7_min (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hY : (Ytᵀ * Yt).det ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card k) :
    IsLeast {q | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ q = (rrS Xt Yt G).det}
      ((Ytᵀ * Yt).det * ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
        (1 - genEig hX (rr_A_isHermitian Xt Yt) j)) := by
  classical
  obtain ⟨-, hpsd, hA⟩ := rr_sub_eq Xt Yt hY
  obtain ⟨⟨G0, hG0, hq0⟩, hmin⟩ := (minmax_gen_det_one_sub hX hA hpsd hr).2
  refine ⟨⟨G0, hG0, by rw [rr_det_normalised Xt Yt G0 hY hG0, ← hq0]⟩, ?_⟩
  rintro q ⟨G, hG, rfl⟩
  rw [rr_det_normalised Xt Yt G hY hG]
  have hYpos : 0 ≤ (Ytᵀ * Yt).det := by
    have h := posSemidef_conjTranspose_mul_self Yt
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_nonneg
  exact mul_le_mul_of_nonneg_left (hmin ⟨G, hG, rfl⟩) hYpos

omit [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [DecidableEq k] in
/-- `(V e)'M(V e) = (V'MV)ₑₑ` for a column selection `e`. -/
theorem rr_submatrix_sandwich {r : ℕ} (V M : Matrix k k ℝ) (e : Fin r → k) :
    (V.submatrix id e)ᵀ * M * V.submatrix id e = (Vᵀ * M * V).submatrix e e := by
  ext i j
  simp only [mul_apply, transpose_apply, submatrix_apply, id]

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the argmin: the generalised eigenvectors `v₁, …, vᵣ` of
`X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with respect to `X̃'X̃` for the `r` largest eigenvalues satisfy the
normalisation `Ĝ'X̃'X̃Ĝ = Iᵣ` and attain the least value `det(Ỹ'Ỹ)∏ⱼ(1 − λ̂ⱼ)` of `det(nΣ̂(G))`. -/
theorem theorem_11_7_argmin (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hY : (Ytᵀ * Yt).det ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card k) :
    let Ghat := (genVecMat hX (rr_A_isHermitian Xt Yt)).submatrix id
      (fun j : Fin r => eigenIdx k (Fin.castLE hr j))
    Ghatᵀ * (Xtᵀ * Xt) * Ghat = 1 ∧
      (rrS Xt Yt Ghat).det = (Ytᵀ * Yt).det * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
          (1 - genEig hX (rr_A_isHermitian Xt Yt) j) := by
  classical
  intro Ghat
  set hA := (rr_A_isHermitian Xt Yt)
  set V := genVecMat hX hA
  set e : Fin r → k := fun j => eigenIdx k (Fin.castLE hr j)
  have he : Function.Injective e :=
    (eigenIdx k).injective.comp (Fin.castLE_injective hr)
  have hinj' : ∀ i j : Fin r, eigenIdx k (Fin.castLE hr i) = eigenIdx k (Fin.castLE hr j) ↔
      i = j := fun i j => he.eq_iff
  have hC := geneig_genC_isHermitian hX hA
  obtain ⟨hAV, hVBV⟩ := geneig_reduction hX hA
  have hB1 : Ghatᵀ * (Xtᵀ * Xt) * Ghat = 1 := by
    rw [rr_submatrix_sandwich, hVBV]
    ext i j
    simp only [submatrix_apply, one_apply, hinj']
  have hVAV : Vᵀ * rrA Xt Yt * V = diagonal hC.eigenvalues := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVBV, Matrix.one_mul]
  have hA1 : Ghatᵀ * rrA Xt Yt * Ghat =
      diagonal fun j : Fin r => genEig hX hA (Fin.castLE hr j) := by
    rw [rr_submatrix_sandwich, hVAV]
    ext i j
    simp only [submatrix_apply, diagonal_apply, hinj']
    by_cases h : i = j
    · subst h; simp only [ite_true]; exact (eigen_eigenvalues_eigenIdx hC _).1
    · simp only [h, ite_false]
  refine ⟨hB1, ?_⟩
  rw [rr_det_normalised Xt Yt Ghat hY hB1, Matrix.mul_sub, Matrix.sub_mul, hB1, hA1,
    extrema_filter_lt_eq_map hr, Finset.prod_map]
  congr 1
  rw [show (1 : Matrix (Fin r) (Fin r) ℝ) - diagonal (fun j => genEig hX hA (Fin.castLE hr j)) =
    diagonal (fun j => 1 - genEig hX hA (Fin.castLE hr j)) by
      rw [← diagonal_one, diagonal_sub], det_diagonal]
  rfl

omit [DecidableEq n] in
/-- When `X̃'M_Ỹ X̃ = X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is positive definite, every generalised eigenvalue
`λ̂ⱼ < 1`. -/
theorem rr_genEig_lt_one (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef)
    (j : Fin (Fintype.card k)) : genEig hX (rr_A_isHermitian Xt Yt) j < 1 := by
  classical
  set hA := (rr_A_isHermitian Xt Yt)
  have hC := geneig_genC_isHermitian hX hA
  obtain ⟨hSt, -, hTBT, hSu⟩ := geneig_sqrt_facts hX
  set T := (psdSqrt hX.isHermitian)⁻¹
  have hTt : Tᵀ = T := by rw [transpose_nonsing_inv, hSt]
  have hTinj : Function.Injective T.mulVec := by
    have hTu : IsUnit T := (isUnit_iff_isUnit_det _).mpr (by
      rw [det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hSu.ne_zero))
    exact mulVec_injective_iff_isUnit.mpr hTu
  have hpd : (1 - genC hX (rrA Xt Yt)).PosDef := by
    have h := hBA.conjTranspose_mul_mul_same hTinj
    rw [conjTranspose_eq_transpose_of_trivial, hTt, Matrix.mul_sub, Matrix.sub_mul, hTBT] at h
    exact h
  have hk : 0 < Fintype.card k := Fin.pos j
  obtain ⟨-, -, hx1, hxq⟩ := extrema_rayleigh_max hC hk
  have hpos := hpd.dotProduct_mulVec_pos (x := eigenVec hC ⟨0, hk⟩) (by
    intro h0; rw [h0, dotProduct_zero] at hx1; exact zero_ne_one hx1)
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hx1, hxq] at hpos
  have hle : hC.eigenvalues₀ j ≤ hC.eigenvalues₀ ⟨0, hk⟩ :=
    hC.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  change hC.eigenvalues₀ j < 1
  linarith

omit [DecidableEq n] [DecidableEq k] in
/-- `det(G'(X̃'X̃ − A)G) > 0` for `G'X̃'X̃G = I` when `X̃'X̃ − A > 0`. -/
theorem rr_det_pos {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef) (G : Matrix k (Fin r) ℝ)
    (hG : Gᵀ * (Xtᵀ * Xt) * G = 1) : 0 < (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    have := congrArg (fun v => (Gᵀ * (Xtᵀ * Xt)) *ᵥ v) hxy
    simp only [mulVec_mulVec, hG, one_mulVec] at this
    exact this
  have h := hBA.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_pos

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the maximised likelihood: if `X̃'X̃ > 0`, `Ỹ'Ỹ > 0` and
`X̃'M_Ỹ X̃ > 0`, the greatest value of `ℓ̃ₙ(G)` over `G'X̃'X̃G = Iᵣ` is
`−(nm/2)(log(2π) + 1) − (n/2) log det(Ỹ'Ỹ/n) − (n/2)∑ⱼ₌₁ʳ log(1 − λ̂ⱼ)`. -/
theorem theorem_11_7_loglik [Nonempty n] (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (hX : (Xtᵀ * Xt).PosDef) (hY : (Ytᵀ * Yt).PosDef) (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef)
    {r : ℕ} (hr : r ≤ Fintype.card k) :
    IsGreatest {v | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ v = rrLogLik Xt Yt G}
      (-((Fintype.card n : ℝ) * Fintype.card p / 2) * (Real.log (2 * Real.pi) + 1) -
        (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • (Ytᵀ * Yt)).det) -
        (Fintype.card n : ℝ) / 2 * ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
            Real.log (1 - genEig hX (rr_A_isHermitian Xt Yt) j)) := by
  classical
  set hYd := hY.det_pos.ne'
  set hA := (rr_A_isHermitian Xt Yt)
  set c : ℝ := (Fintype.card n : ℝ)⁻¹ ^ Fintype.card p
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := pow_pos (inv_pos.mpr hn) _
  set P := ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
    (1 - genEig hX hA j)
  have hfac : ∀ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
      0 < 1 - genEig hX hA j := fun j _ => sub_pos.mpr (rr_genEig_lt_one Xt Yt hX hBA j)
  have hP : 0 < P := Finset.prod_pos hfac
  have hval : ∀ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 →
      rrLogLik Xt Yt G = -((Fintype.card n : ℝ) * Fintype.card p / 2) *
        (Real.log (2 * Real.pi) + 1) - (Fintype.card n : ℝ) / 2 *
          (Real.log (c * (Ytᵀ * Yt).det) + Real.log (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det) := by
    intro G hG
    rw [rrLogLik, det_smul, rr_det_normalised Xt Yt G hYd hG, ← mul_assoc,
      Real.log_mul (mul_pos hc hY.det_pos).ne' (rr_det_pos Xt Yt hBA G hG).ne']
  have htarget : Real.log (((Fintype.card n : ℝ)⁻¹ • (Ytᵀ * Yt)).det) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
        Real.log (1 - genEig hX hA j) = Real.log (c * (Ytᵀ * Yt).det) + Real.log P := by
    rw [det_smul, Real.log_prod (fun j hj => (hfac j hj).ne')]
  obtain ⟨hG1, hdet⟩ := theorem_11_7_argmin Xt Yt hX hYd hr
  set Ghat := (genVecMat hX hA).submatrix id (fun j : Fin r => eigenIdx k (Fin.castLE hr j))
  have hGP : (Ghatᵀ * (Xtᵀ * Xt - rrA Xt Yt) * Ghat).det = P := by
    have h := rr_det_normalised Xt Yt Ghat hYd hG1
    rw [hdet] at h
    exact (mul_left_cancel₀ hY.det_pos.ne' h).symm
  refine ⟨⟨Ghat, hG1, ?_⟩, ?_⟩
  · rw [hval Ghat hG1, hGP, sub_sub, ← mul_add, htarget]
  · rintro v ⟨G, hG, rfl⟩
    rw [hval G hG, sub_sub, ← mul_add, htarget]
    have hmin := (minmax_gen_det_one_sub hX hA (rr_sub_eq Xt Yt hYd).2.1 hr).2.2 ⟨G, hG, rfl⟩
    have hlog := Real.log_le_log hP hmin
    have : (0 : ℝ) ≤ Fintype.card n / 2 := by positivity
    nlinarith

/-- **Hansen, Theorem 11.7, printed constant refuted** (p. 318, p. 320): Hansen writes the
constant of the concentrated log-likelihood as `(m/2)(n log(2π) − 1)`; the Gaussian
log-likelihood maximised over `Σ` has constant `−(nm/2)(log(2π) + 1)` (`rrLogLik`). They differ
already at `n = m = 1`. -/
theorem theorem_11_7_printed_const_false :
    ¬ ∀ nn mm : ℝ, mm / 2 * (nn * Real.log (2 * Real.pi) - 1) =
      -(nn * mm / 2) * (Real.log (2 * Real.pi) + 1) := by
  intro h
  have h1 := h 1 1
  have hpos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by nlinarith [Real.two_le_pi])
  linarith

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Principal component analysis

Hansen, *Econometrics* (2022), §11.12, pp. 320–322: Definition 11.1 and Theorem 11.8. For a
`k × 1` random vector `X` with covariance matrix `Σ`, `var[h'X] = h'Σh` (`pca_var_linear`).

Defined: Definition 11.1, `h` is the `j`-th principal-component weight given earlier weights
`h₁, …, h_{j−1}` (`IsPCWeight`).

Proved:
* **Theorem 11.8** (`theorem_11_8`): the `j`-th ordered eigenvector `hⱼ` of `Σ` (Mathlib's
  ordered eigenvalues, F1's `eigenVec`) is the `j`-th principal-component weight given the
  earlier eigenvectors, and the maximised variance is the `j`-th largest eigenvalue `λⱼ`; the
  key bound is `h'Σh ≤ λⱼ` for unit `h` orthogonal to `h₁, …, h_{j−1}` (`pca_bound`);
* p. 321: with `U = H'X`, `var[U] = H'ΣH = D` (`pca_var_U`), so the components are uncorrelated
  with variances `dⱼ ≥ 0`, and the variance shares `dⱼ/tr Σ` sum to one (`pca_shares`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- **Hansen, Definition 11.1** (p. 321): `h` is the `j`-th principal-component weight of a
random vector with covariance matrix `Σ`, given the earlier weights `h₁, …, h_{j−1}`: `h` solves
`max var[h'X] = h'Σh` subject to `h'h = 1` and `h'hᵢ = 0` for `i < j`. -/
def IsPCWeight (S : Matrix k k ℝ) {j : ℕ} (hs : Fin j → k → ℝ) (h : k → ℝ) : Prop :=
  h ⬝ᵥ h = 1 ∧ (∀ i, h ⬝ᵥ hs i = 0) ∧
    ∀ g : k → ℝ, g ⬝ᵥ g = 1 → (∀ i, g ⬝ᵥ hs i = 0) → g ⬝ᵥ (S *ᵥ g) ≤ h ⬝ᵥ (S *ᵥ h)

omit [DecidableEq k] in
/-- Hansen, p. 321: `var[h'X] = h'Σh` (as the `1 × 1` covariance matrix of `h'X`). -/
theorem pca_var_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → k → ℝ} (hX : ∀ a, MemLp (fun ω => X ω a) 2 P) (h : k → ℝ) :
    varMat P (fun ω => (Matrix.of fun (_ : Fin 1) a => h a) *ᵥ X ω) 0 0 =
      h ⬝ᵥ (varMat P X *ᵥ h) := by
  have e := moments_varMat_affine hX 0 (Matrix.of fun (_ : Fin 1) a => h a)
  simp only [zero_add] at e
  rw [e]
  simp only [mul_apply, transpose_apply, of_apply, mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The bound behind Theorem 11.8: if `h'h = 1` and `h` is orthogonal to the first `j` ordered
eigenvectors `h₁, …, h_{j}` (indices `< j`), then `h'Σh ≤ λⱼ` (the `j`-th ordered eigenvalue,
counting from `0`). -/
theorem pca_bound {S : Matrix k k ℝ} (hS : S.IsHermitian) (j : Fin (Fintype.card k))
    (h : k → ℝ) (hh : h ⬝ᵥ h = 1) (horth : ∀ i < j, h ⬝ᵥ eigenVec hS i = 0) :
    h ⬝ᵥ (S *ᵥ h) ≤ hS.eigenvalues₀ j := by
  rw [eigen_quadForm hS]
  have h1 := eigen_dotProduct_self hS h
  rw [hh] at h1
  have hc : ∀ a, ((eigenH hS)ᵀ *ᵥ h) a = h ⬝ᵥ eigenVec hS ((eigenIdx k).symm a) := by
    intro a
    simp only [mulVec, dotProduct, transpose_apply, eigenVec, Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  calc ∑ a, hS.eigenvalues a * ((eigenH hS)ᵀ *ᵥ h) a ^ 2
      ≤ ∑ a, hS.eigenvalues₀ j * ((eigenH hS)ᵀ *ᵥ h) a ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        set i := (eigenIdx k).symm a
        have ha : a = eigenIdx k i := (Equiv.apply_symm_apply _ a).symm
        rcases lt_or_ge i j with hij | hij
        · rw [hc a, horth i hij]; simp
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [ha, (eigen_eigenvalues_eigenIdx hS i).1]
          exact hS.eigenvalues₀_antitone hij
    _ = hS.eigenvalues₀ j := by rw [← Finset.mul_sum, ← h1, mul_one]

/-- **Hansen, Theorem 11.8** (p. 321): the `j`-th principal component of `X` is `Uⱼ = hⱼ'X`,
with `hⱼ` the eigenvector of `Σ` for the `j`-th ordered eigenvalue `λⱼ`: given the earlier
weights `h₁, …, h_{j−1}`, `hⱼ` solves the problem of Definition 11.1, with maximal variance
`hⱼ'Σhⱼ = λⱼ`. -/
theorem theorem_11_8 {S : Matrix k k ℝ} (hS : S.IsHermitian) (j : Fin (Fintype.card k)) :
    IsPCWeight S (fun i : Fin j => eigenVec hS (Fin.castLE j.isLt.le i)) (eigenVec hS j) ∧
      eigenVec hS j ⬝ᵥ (S *ᵥ eigenVec hS j) = hS.eigenvalues₀ j := by
  have hq := eigen_eigenVec_quad hS j
  have hdot := eigen_eigenVec_dotProduct hS
  refine ⟨⟨by rw [hdot]; simp, fun i => ?_, fun g hg hgo => ?_⟩, hq⟩
  · rw [hdot, ite_eq_right_iff]
    intro h
    exfalso
    have := congrArg Fin.val h
    simp only [Fin.val_castLE] at this
    exact absurd this (Nat.ne_of_gt i.isLt)
  · rw [hq]
    refine pca_bound hS j g hg fun i hi => ?_
    have := hgo ⟨i, hi⟩
    simpa using this

/-- Hansen, p. 321: with `U = H'X` (`H` the eigenvectors of `Σ = var[X]`),
`var[U] = H'ΣH = D = diag(d₁, …, d_k)`: the principal components are uncorrelated with variances
`dⱼ`, which are nonnegative. -/
theorem pca_var_U {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → k → ℝ} (hX : ∀ a, MemLp (fun ω => X ω a) 2 P) (hS : (varMat P X).IsHermitian) :
    varMat P (fun ω => (eigenH hS)ᵀ *ᵥ X ω) = diagonal hS.eigenvalues := by
  have e := moments_varMat_affine hX 0 (eigenH hS)ᵀ
  simp only [zero_add, transpose_transpose] at e
  rw [e, eigen_HtAH]

/-- Hansen, p. 321: the relative variance contributions `dⱼ/tr Σ` of the principal components
sum to one (`tr Σ = ∑ⱼ dⱼ`, for `tr Σ ≠ 0`). -/
theorem pca_shares {S : Matrix k k ℝ} (hS : S.IsHermitian) (htr : S.trace ≠ 0) :
    ∑ j, hS.eigenvalues j / S.trace = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq htr, hS.trace_eq_sum_eigenvalues]
  simp

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Factor models

Hansen, *Econometrics* (2022), §11.13, pp. 322–324. The factor model `X = ΛF + u` (11.23) with
`k × r` loadings `Λ`, `E[FF'] = Iᵣ`, `E[Fu'] = 0`, `E[uu'] = Ψ` is represented through the stacked
mean-zero vector `ε = (F, u)` (index `r ⊕ k`) with covariance `diag(Iᵣ, Ψ)`: `X = [Λ Iₖ]ε`.

Proved:
* (11.24) `Σ = E[XX'] = ΛΛ' + Ψ` (`eq_11_24`); `E[FX'] = Λ'` (`factor_cov_FX`);
* rotations `(Λ, F) ↦ (ΛG, G'F)`, `GG' = I`, leave `ΛF` and `ΛΛ'` unchanged (`factor_rotation`);
* the idealised Bartlett scores `F̂ = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹X = F + (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u`
  (`factor_bartlett_eq`) are unbiased with error variance `(Λ'Ψ⁻¹Λ)⁻¹` (`factor_bartlett_var`);
* regression scoring: the projection coefficient of `F` on `X` is `A = Λ'Σ⁻¹` (`factor_proj_coef`),
  `E[F*|F] = Λ'Σ⁻¹ΛF` (`factor_regscore_bias`), and the error `F* − F` of `F* = Λ'Σ⁻¹X` has
  covariance (mean squared error) `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ` (`factor_regscore_mse`), which equals
  `(Iᵣ + Λ'Ψ⁻¹Λ)⁻¹` (`factor_woodbury`) and is below the Bartlett error variance
  `(Λ'Ψ⁻¹Λ)⁻¹` in the Loewner order (`factor_mse_compare`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {r k : Type*} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]

omit [DecidableEq r] [DecidableEq k] in
/-- `[Λ I] diag(I, Ψ) [Λ I]' = ΛΛ' + Ψ`. -/
theorem factor_block_sandwich (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ) [DecidableEq r]
    [DecidableEq k] :
    fromCols Λ (1 : Matrix k k ℝ) * fromBlocks (1 : Matrix r r ℝ) 0 0 Ψ *
      (fromCols Λ (1 : Matrix k k ℝ))ᵀ = Λ * Λᵀ + Ψ := by
  rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp

/-- **Hansen, (11.24)** (p. 323): if `X = ΛF + u` with `E[FF'] = Iᵣ`, `E[Fu'] = 0`, `E[uu'] = Ψ`
(all mean zero), then `Σ = E[XX'] = ΛΛ' + Ψ`. -/
theorem eq_11_24 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    varMat P (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) = Λ * Λᵀ + Ψ := by
  have e := moments_varMat_affine hε 0 (fromCols Λ (1 : Matrix k k ℝ))
  simp only [zero_add] at e
  rw [e, hV, factor_block_sandwich]

/-- Hansen, p. 324: in the factor model `E[FX'] = E[FF']Λ' + E[Fu'] = Λ'`. -/
theorem factor_cov_FX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    crossCov P (fun ω => fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ) *ᵥ ε ω)
      (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) = Λᵀ := by
  have e := moments_crossCov_affine hε 0 (fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ)) 0
    (fromCols Λ (1 : Matrix k k ℝ))
  simp only [zero_add] at e
  rw [e, hV, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 324: rotations are not identified: for `GG' = Iᵣ`, `(ΛG)(G'F) = ΛF` and
`(ΛG)(ΛG)' = ΛΛ'`. -/
theorem factor_rotation (Λ : Matrix k r ℝ) (G : Matrix r r ℝ) (hG : G * Gᵀ = 1) (f : r → ℝ) :
    (Λ * G) *ᵥ (Gᵀ *ᵥ f) = Λ *ᵥ f ∧ (Λ * G) * (Λ * G)ᵀ = Λ * Λᵀ := by
  constructor
  · rw [mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_one]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul]

/-- Hansen, p. 323: the idealised Bartlett scores satisfy
`F̂ = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹(ΛF + u) = F + (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u`. -/
theorem factor_bartlett_eq (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ)
    (hd : (Λᵀ * Ψ⁻¹ * Λ).det ≠ 0) (f : r → ℝ) (u : k → ℝ) :
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ (Λ *ᵥ f + u) =
      f + ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

/-- Hansen, pp. 323–324: the error `F̂ − F = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u` of the idealised Bartlett scores has
mean zero and variance `(Λ'Ψ⁻¹Λ)⁻¹` when `E u = 0`, `E[uu'] = Ψ > 0`. -/
theorem factor_bartlett_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (h0 : ∀ i, ∫ ω, u ω i ∂P = 0) (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosDef)
    (hV : varMat P u = Ψ) (hd : (Λᵀ * Ψ⁻¹ * Λ).det ≠ 0) :
    meanVec P (fun ω => ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u ω) = 0 ∧
      varMat P (fun ω => ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u ω) = (Λᵀ * Ψ⁻¹ * Λ)⁻¹ := by
  have hm := moments_meanVec_affine (fun i => (hu i).integrable one_le_two) 0
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹))
  have hv := moments_varMat_affine hu 0 ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹))
  simp only [zero_add] at hm hv
  have hmu : meanVec P u = 0 := funext h0
  refine ⟨by rw [hm, hmu, mulVec_zero], ?_⟩
  rw [hv, hV, gls_AVAt Λ hΨ hd]

omit [DecidableEq r] [Fintype k] [DecidableEq k] in
/-- `Σ = ΛΛ' + Ψ` is symmetric when `Ψ` is. -/
theorem factor_sigma_transpose (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨt : Ψᵀ = Ψ) :
    (Λ * Λᵀ + Ψ)ᵀ = Λ * Λᵀ + Ψ := by
  rw [transpose_add, transpose_mul, transpose_transpose, hΨt]

/-- Hansen, p. 324: the projection coefficient of `F` on `X` is
`A = E[FX']E[XX']⁻¹ = Λ'Σ⁻¹`, `Σ = ΛΛ' + Ψ`. -/
theorem factor_proj_coef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    crossCov P (fun ω => fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ) *ᵥ ε ω)
        (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) *
      (varMat P (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω))⁻¹ = Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ := by
  rw [factor_cov_FX hε Λ Ψ hV, eq_11_24 hε Λ Ψ hV]

omit [DecidableEq r] in
/-- Hansen, p. 324: the idealised regression scores `F* = Λ'Σ⁻¹X` satisfy
`E[F* | F] = Λ'Σ⁻¹ΛF` (for `E[u | F] = 0`): the map `F ↦ Λ'Σ⁻¹ΛF`. -/
theorem factor_regscore_bias (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ) (f : r → ℝ) (v : k → ℝ)
    (hv : v = 0) :
    (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹) *ᵥ (Λ *ᵥ f + v) = (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ) *ᵥ f := by
  rw [hv, add_zero, mulVec_mulVec]

/-- Hansen, p. 324: the error `F* − F = (Λ'Σ⁻¹Λ − I)F + Λ'Σ⁻¹u` of the regression scores has
covariance (mean squared error) `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ`. -/
theorem factor_regscore_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P)
    (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨt : Ψᵀ = Ψ)
    (hS : (Λ * Λᵀ + Ψ).det ≠ 0) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    varMat P (fun ω => fromCols (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ - 1) (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹) *ᵥ ε ω) =
      1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ := by
  have e := moments_varMat_affine hε 0
    (fromCols (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ - 1) (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹))
  simp only [zero_add] at e
  rw [e, hV, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  set S := Λ * Λᵀ + Ψ
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hSit : S⁻¹ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, factor_sigma_transpose Λ hΨt]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    transpose_sub, transpose_one, transpose_mul, transpose_transpose, hSit]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hSS : S * (S⁻¹ * Λ) = Λ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul]
  have key : Λᵀ * (S⁻¹ * (Λ * (Λᵀ * (S⁻¹ * Λ)))) + Λᵀ * (S⁻¹ * (Ψ * (S⁻¹ * Λ))) =
      Λᵀ * (S⁻¹ * Λ) := by
    calc _ = Λᵀ * (S⁻¹ * (S * (S⁻¹ * Λ))) := by
          simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hSS]
  rw [eq_sub_of_add_eq key]
  abel

/-- Hansen, p. 324: `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ = (Iᵣ + Λ'Ψ⁻¹Λ)⁻¹` (Woodbury). -/
theorem factor_woodbury (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.det ≠ 0)
    (hS : (Λ * Λᵀ + Ψ).det ≠ 0) :
    1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ = (1 + Λᵀ * Ψ⁻¹ * Λ)⁻¹ := by
  symm
  refine inv_eq_right_inv ?_
  set S := Λ * Λᵀ + Ψ
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hΨu : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr hΨ
  have h : Λᵀ * Ψ⁻¹ * Λ * (Λᵀ * S⁻¹ * Λ) = Λᵀ * Ψ⁻¹ * (S - Ψ) * S⁻¹ * Λ := by
    simp only [S, add_sub_cancel_right, Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (Λᵀ * Ψ⁻¹) S, mul_nonsing_inv _ hSu,
    Matrix.mul_one, Matrix.mul_assoc Λᵀ Ψ⁻¹ Ψ, nonsing_inv_mul _ hΨu, Matrix.mul_one]
  abel

/-- Hansen, p. 324: the mean squared error of the regression scores is no larger (in the
positive semidefinite sense) than that of the Bartlett scores:
`(Λ'Ψ⁻¹Λ)⁻¹ − (Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ) ≥ 0`, for `Ψ > 0` and `Λ` of full column rank. -/
theorem factor_mse_compare (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosDef)
    (hΛ : Function.Injective Λ.mulVec) :
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ - (1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ)).PosSemidef := by
  have hM : (Λᵀ * Ψ⁻¹ * Λ).PosDef := by
    have h := hΨ.inv.conjTranspose_mul_mul_same hΛ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hLL : (Λ * Λᵀ).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose Λ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hS : (Λ * Λᵀ + Ψ).PosDef := PosDef.posSemidef_add hLL hΨ
  have h1M : (1 + Λᵀ * Ψ⁻¹ * Λ).PosDef := PosDef.one.add_posSemidef hM.posSemidef
  rw [factor_woodbury Λ hΨ.det_pos.ne' hS.det_pos.ne']
  refine loewner_inv_antitone h1M hM ?_
  simp only [add_sub_cancel_right]
  exact PosSemidef.one

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Approximate factor models and factor-augmented regression

Hansen, *Econometrics* (2022), §§11.14–11.16, pp. 324–328: Theorem 11.9, Assumption 11.1 and
(11.26).

Least squares for the factor model: with a centred sample `X₁, …, Xₙ` (the rows of `X`),
`Σ̂ = n⁻¹∑ᵢXᵢXᵢ'` and the criterion `n⁻¹∑ᵢ(Xᵢ − ΛFᵢ)'(Xᵢ − ΛFᵢ)` (`afmCrit`).

Proved:
* the concentration step: for fixed `Λ` the least-squares factors are
  `F̂ᵢ(Λ) = (Λ'Λ)⁻¹Λ'Xᵢ` (`afm_proj`), and the concentrated criterion is
  `tr Σ̂ − tr((Λ'Λ)⁻¹Λ'Σ̂Λ)` (`afm_concentrated`);
* **Theorem 11.9**: every `(Λ, F)` with `Λ` of full column rank has criterion at least
  `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ` (Ky Fan, F1 `extrema_kyFan_ratio`) (`theorem_11_9_lower`), and
  `Λ̂ = ĤD̂^{1/2}`, `F̂ᵢ = D̂^{-1/2}Ĥ'Xᵢ` attain it and satisfy `n⁻¹∑ᵢF̂ᵢF̂ᵢ' = Iᵣ`
  (`theorem_11_9`);
* §11.14: the idealised factor estimate `F̂ = D⁻¹Λ'X = F + D⁻¹Λ'u` (`D = Λ'Λ`) is unbiased with
  variance `D⁻¹Λ'ΨΛD⁻¹` (`afm_factor_var`); `x'D⁻¹Λ'ΨΛD⁻¹x ≤ (B/c)x'x` when `Ψ ≤ BI` and
  `Λ'Λ ≥ cI` (`afm_quad_bound`); **Assumption 11.1** (`Assumption111`, with a proved instance
  `afm_assumption111_instance`) implies `var[F̂ⱼ] → 0` as `k → ∞` (`afm_var_tendsto`);
* §11.16, (11.26): `β* = (D⁻¹Λ'(ΛΛ' + Ψ)ΛD⁻¹)⁻¹D⁻¹Λ'Λβ = (Iᵣ + D⁻¹Λ'ΨΛD⁻¹)⁻¹β` (`eq_11_26`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Econometrics.MatrixAlgebra
  Hayashi.FiniteSampleOLS

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 325: the least-squares criterion `n⁻¹∑ᵢ(Xᵢ − ΛFᵢ)'(Xᵢ − ΛFᵢ)` for `r` factors. -/
noncomputable def afmCrit {r : ℕ} (X : Matrix n k ℝ) (Λ : Matrix k (Fin r) ℝ)
    (F : Matrix n (Fin r) ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, (X i - Λ *ᵥ F i) ⬝ᵥ (X i - Λ *ᵥ F i)

/-- The sample covariance `Σ̂ = n⁻¹∑ᵢXᵢXᵢ' = n⁻¹X'X` of a centred sample. -/
noncomputable def afmSigma (X : Matrix n k ℝ) : Matrix k k ℝ :=
  (Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)

omit [Fintype k] [DecidableEq k] in
/-- `Σ̂` is symmetric. -/
theorem afm_sigma_isHermitian (X : Matrix n k ℝ) : (afmSigma X).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, afmSigma, transpose_smul,
    transpose_mul, transpose_transpose]

omit [DecidableEq k] in
/-- Hansen, p. 325: for fixed `Λ` (full column rank) and `f̂ = (Λ'Λ)⁻¹Λ'x`,
`‖x − Λf‖² = ‖x − Λf̂‖² + ‖Λ(f − f̂)‖²` and `‖x − Λf̂‖² = x'x − x'Λ(Λ'Λ)⁻¹Λ'x`. -/
theorem afm_proj {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (hΛ : (Λᵀ * Λ).det ≠ 0) (x : k → ℝ)
    (f : Fin r → ℝ) :
    (x - Λ *ᵥ f) ⬝ᵥ (x - Λ *ᵥ f) =
        (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) +
          (Λ *ᵥ (f - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (Λ *ᵥ (f - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ∧
      (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) =
        x ⬝ᵥ x - x ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) := by
  set fh := (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x)
  set e := x - Λ *ᵥ fh
  have hN : Λᵀ *ᵥ e = 0 := by
    have h3 : Λᵀ * (Λ * ((Λᵀ * Λ)⁻¹ * Λᵀ)) = Λᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΛ),
        Matrix.one_mul]
    simp only [e, fh, mulVec_sub, mulVec_mulVec]
    rw [h3, sub_self]
  have horth : ∀ g : Fin r → ℝ, (Λ *ᵥ g) ⬝ᵥ e = 0 := by
    intro g
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hN, zero_dotProduct]
  constructor
  · have : x - Λ *ᵥ f = e - Λ *ᵥ (f - fh) := by
      simp only [e, mulVec_sub]; abel
    have gen : ∀ a b : k → ℝ, b ⬝ᵥ a = 0 → (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a + b ⬝ᵥ b := by
      intro a b h
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a b, h]
      ring
    rw [this]
    exact gen e _ (horth _)
  · have h1 : e ⬝ᵥ e = x ⬝ᵥ e := by
      rw [show e ⬝ᵥ e = x ⬝ᵥ e - (Λ *ᵥ fh) ⬝ᵥ e by simp only [e, sub_dotProduct], horth,
        sub_zero]
    rw [h1]
    simp only [e, dotProduct_sub]

omit [DecidableEq k] in
/-- `∑ᵢ Xᵢ'MXᵢ = n tr(MΣ̂)`. -/
theorem afm_sum_quad [Nonempty n] (X : Matrix n k ℝ) (M : Matrix k k ℝ) :
    ∑ i, X i ⬝ᵥ (M *ᵥ X i) = (Fintype.card n : ℝ) * (M * afmSigma X).trace := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [afmSigma, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul]
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq k] in
/-- Hansen, p. 325, the concentrated criterion: with `F̂ᵢ(Λ) = (Λ'Λ)⁻¹Λ'Xᵢ`,
`n⁻¹∑ᵢ‖Xᵢ − ΛF̂ᵢ(Λ)‖² = tr Σ̂ − tr((Λ'Λ)⁻¹Λ'Σ̂Λ)`, and it bounds the criterion at every `F`. -/
theorem afm_concentrated [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (Λ : Matrix k (Fin r) ℝ)
    (hΛ : (Λᵀ * Λ).det ≠ 0) (F : Matrix n (Fin r) ℝ) :
    afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) =
        (afmSigma X).trace - ((Λᵀ * Λ)⁻¹ * (Λᵀ * afmSigma X * Λ)).trace ∧
      afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) ≤ afmCrit X Λ F := by
  classical
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  constructor
  · have hs : afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) =
        (Fintype.card n : ℝ)⁻¹ * (∑ i, X i ⬝ᵥ X i -
          ∑ i, X i ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)))) := by
      rw [afmCrit, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (afm_proj Λ hΛ (X i) 0).2
    rw [hs]
    have e1 := afm_sum_quad X 1
    simp only [one_mulVec, Matrix.one_mul] at e1
    have e2 := afm_sum_quad X (Λ * (Λᵀ * Λ)⁻¹ * Λᵀ)
    have e2' : ∑ i, X i ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i))) =
        ∑ i, X i ⬝ᵥ ((Λ * (Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ X i) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e2', e1, e2, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  · simp only [afmCrit]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [(afm_proj Λ hΛ (X i) (F i)).1]
    have h := dotProduct_self_star_nonneg (Λ *ᵥ (F i - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)))
    simp only [star_trivial] at h
    exact le_add_of_nonneg_right h

/-- **Hansen, Theorem 11.9** (p. 325), the lower bound: for every `Λ` of full column rank and
every `F`, the least-squares criterion is at least `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ`, `d̂₁ ≥ ⋯` the eigenvalues
of `Σ̂`. -/
theorem theorem_11_9_lower [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k)
    (Λ : Matrix k (Fin r) ℝ) (hΛ : (Λᵀ * Λ).det ≠ 0) (F : Matrix n (Fin r) ℝ) :
    (afmSigma X).trace - ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
      (afm_sigma_isHermitian X).eigenvalues₀ j ≤ afmCrit X Λ F := by
  obtain ⟨h1, h2⟩ := afm_concentrated X Λ hΛ F
  have hk := (extrema_kyFan_ratio (afm_sigma_isHermitian X) hr Λ hΛ).2
  linarith

/-- The first `r` ordered eigenvectors of `Σ̂`, as the columns of `Ĥ`, satisfy `Ĥ'Ĥ = Iᵣ` and
`Ĥ'Σ̂Ĥ = D̂ = diag(d̂₁, …, d̂ᵣ)`. -/
theorem afm_H_facts {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k) :
    let H : Matrix k (Fin r) ℝ :=
      Matrix.of fun a j => eigenVec (afm_sigma_isHermitian X) (Fin.castLE hr j) a
    Hᵀ * H = 1 ∧ Hᵀ * afmSigma X * H =
      diagonal fun j => (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j) := by
  intro H
  set hS := afm_sigma_isHermitian X
  refine ⟨(extrema_eigvec_matrix hS (Fin.castLE hr) (Fin.castLE_injective hr)).1, ?_⟩
  ext i j
  have hcol : ∀ j, (fun a => H a j) = eigenVec hS (Fin.castLE hr j) := fun j => rfl
  have e : (Hᵀ * afmSigma X * H) i j =
      eigenVec hS (Fin.castLE hr i) ⬝ᵥ (afmSigma X *ᵥ eigenVec hS (Fin.castLE hr j)) := by
    rw [← hcol, ← hcol]
    simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, eigen_eigenVec_mulVec, dotProduct_smul, eigen_eigenVec_dotProduct, diagonal_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have : Fin.castLE hr i ≠ Fin.castLE hr j := fun h' => h (Fin.castLE_injective hr h')
    simp [h, this]

/-- **Hansen, Theorem 11.9** (p. 325): let `D̂ = diag(d̂₁, …, d̂ᵣ)` and `Ĥ = [ĥ₁, …, ĥᵣ]` be the
first `r` eigenvalues (assumed positive) and eigenvectors of `Σ̂`. Then `Λ̂ = ĤD̂^{1/2}` and
`F̂ᵢ = D̂^{-1/2}Ĥ'Xᵢ` minimise the least-squares criterion, with minimum `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ`
(`theorem_11_9_lower` for the bound), and satisfy the normalisation `n⁻¹∑ᵢF̂ᵢF̂ᵢ' = Iᵣ`. -/
theorem theorem_11_9 [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k)
    (hd : ∀ j : Fin r, 0 < (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j)) :
    let d : Fin r → ℝ := fun j => (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j)
    let H : Matrix k (Fin r) ℝ :=
      Matrix.of fun a j => eigenVec (afm_sigma_isHermitian X) (Fin.castLE hr j) a
    let Lhat : Matrix k (Fin r) ℝ := H * diagonal fun j => √(d j)
    let Fhat : Matrix n (Fin r) ℝ :=
      Matrix.of fun i => (diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)
    afmCrit X Lhat Fhat = (afmSigma X).trace -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
          (afm_sigma_isHermitian X).eigenvalues₀ j ∧
      (Fintype.card n : ℝ)⁻¹ • (Fhatᵀ * Fhat) = 1 := by
  intro d H Lhat Fhat
  obtain ⟨hHH, hHSH⟩ := afm_H_facts X hr
  have hsq : ∀ j, √(d j) * √(d j) = d j := fun j => Real.mul_self_sqrt (hd j).le
  have hsqpos : ∀ j, 0 < √(d j) := fun j => Real.sqrt_pos.mpr (hd j)
  have hLL : Lhatᵀ * Lhat = diagonal d := by
    simp only [Lhat, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Hᵀ, hHH, Matrix.one_mul, diagonal_mul_diagonal]
    exact congrArg diagonal (funext hsq)
  have hLLinv : (Lhatᵀ * Lhat)⁻¹ = diagonal fun j => (d j)⁻¹ := by
    rw [hLL]
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun j => inv_mul_cancel₀ (hd j).ne')
  have hdet : (Lhatᵀ * Lhat).det ≠ 0 := by
    rw [hLL, det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => (hd j).ne'
  have hM : (Lhatᵀ * Lhat)⁻¹ * Lhatᵀ = (diagonal fun j => (√(d j))⁻¹) * Hᵀ := by
    rw [hLLinv]
    simp only [Lhat, transpose_mul, diagonal_transpose]
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext j
    have h1 := (hsqpos j).ne'
    nth_rewrite 1 [← hsq j]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ h1, mul_one]
  have hF : Fhat = Matrix.of fun i => (Lhatᵀ * Lhat)⁻¹ *ᵥ (Lhatᵀ *ᵥ X i) := by
    ext i j
    change ((diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)) j =
      ((Lhatᵀ * Lhat)⁻¹ *ᵥ (Lhatᵀ *ᵥ X i)) j
    rw [mulVec_mulVec (X i) (Lhatᵀ * Lhat)⁻¹, hM, ← mulVec_mulVec]
  have hLSL : Lhatᵀ * afmSigma X * Lhat = diagonal fun j => √(d j) * d j * √(d j) := by
    simp only [Lhat, transpose_mul, diagonal_transpose]
    rw [show (diagonal fun j => √(d j)) * Hᵀ * afmSigma X * (H * diagonal fun j => √(d j)) =
      (diagonal fun j => √(d j)) * (Hᵀ * afmSigma X * H) * diagonal fun j => √(d j) by
        simp only [Matrix.mul_assoc], hHSH, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨?_, ?_⟩
  · rw [hF, (afm_concentrated X Lhat hdet 0).1, hLLinv, hLSL, diagonal_mul_diagonal,
      trace_diagonal, extrema_filter_lt_eq_map hr, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hd j).ne'
    simp only [Fin.castLEEmb_apply]
    change _ = d j
    rw [show √(d j) * d j * √(d j) = d j * (√(d j) * √(d j)) by ring, hsq j]
    field_simp
  · have hFm : Fhat = X * H * diagonal fun j => (√(d j))⁻¹ := by
      ext i j
      change ((diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)) j = _
      rw [mulVec_mulVec]
      simp only [mulVec, dotProduct, mul_apply, diagonal_apply, transpose_apply, ite_mul,
        mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hFm, transpose_mul, transpose_mul, diagonal_transpose]
    have : (Fintype.card n : ℝ)⁻¹ • ((diagonal fun j => (√(d j))⁻¹) * (Hᵀ * Xᵀ) *
        (X * H * diagonal fun j => (√(d j))⁻¹)) =
        (diagonal fun j => (√(d j))⁻¹) * (Hᵀ * afmSigma X * H) *
          diagonal fun j => (√(d j))⁻¹ := by
      simp only [afmSigma, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, hHSH, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    have h1 := (hsqpos j).ne'
    have h2 := hsq j
    have h3 : √(d j) ^ 2 = d j := Real.sq_sqrt (hd j).le
    change (√(d j))⁻¹ * d j * (√(d j))⁻¹ = 1
    field_simp
    linarith

/-! ### Assumption 11.1 and large-`k` consistency of the factors -/

omit [DecidableEq k] in
/-- Hansen, p. 326: the idealised factor estimate `F̂ = D⁻¹Λ'X` with `D = Λ'Λ` satisfies
`F̂ = F + D⁻¹Λ'u` for `X = ΛF + u`. -/
theorem afm_factor_eq {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (hD : (Λᵀ * Λ).det ≠ 0)
    (f : Fin r → ℝ) (u : k → ℝ) :
    ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ f + u) = f + ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD),
    one_mulVec]

omit [DecidableEq k] in
/-- Hansen, p. 327: `F̂ − F = D⁻¹Λ'u` has mean zero and variance `D⁻¹Λ'ΨΛD⁻¹` when `E u = 0`,
`E[uu'] = Ψ`. -/
theorem afm_factor_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (h0 : ∀ i, ∫ ω, u ω i ∂P = 0) (Λ : Matrix k (Fin r) ℝ) (Ψ : Matrix k k ℝ)
    (hV : varMat P u = Ψ) :
    meanVec P (fun ω => ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u ω) = 0 ∧
      varMat P (fun ω => ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u ω) = (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹ := by
  have hm := moments_meanVec_affine (fun i => (hu i).integrable one_le_two) 0 ((Λᵀ * Λ)⁻¹ * Λᵀ)
  have hv := moments_varMat_affine hu 0 ((Λᵀ * Λ)⁻¹ * Λᵀ)
  simp only [zero_add] at hm hv
  have hmu : meanVec P u = 0 := funext h0
  refine ⟨by rw [hm, hmu, mulVec_zero], ?_⟩
  rw [hv, hV, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- For symmetric `M`, `v'(Mw) = (Mv)'w`. -/
theorem afm_symm_dot {q : Type*} [Fintype q] {M : Matrix q q ℝ} (hM : Mᵀ = M) (v w : q → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

/-- Hansen, p. 327: if `Ψ ≥ 0`, `Ψ ≤ B·I` (`λ_max(Ψ) ≤ B`, `B ≥ 0`) and `Λ'Λ ≥ c·I`
(`λ_min(Λ'Λ) ≥ c > 0`), then `0 ≤ x'D⁻¹Λ'ΨΛD⁻¹x ≤ (B/c)x'x`: the variance of `F̂` is at most
`B/λ_min(Λ'Λ)`. -/
theorem afm_quad_bound {r : ℕ} (Λ : Matrix k (Fin r) ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosSemidef)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hBΨ : (B • (1 : Matrix k k ℝ) - Ψ).PosSemidef)
    (hD : (Λᵀ * Λ - c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) (x : Fin r → ℝ) :
    0 ≤ x ⬝ᵥ (((Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹) *ᵥ x) ∧
      x ⬝ᵥ (((Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹) *ᵥ x) ≤ B / c * (x ⬝ᵥ x) := by
  set D := Λᵀ * Λ
  have hcI : (c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := PosDef.one.smul hc
  have hDpd : D.PosDef := by
    have h := hcI.add_posSemidef hD
    rwa [add_sub_cancel] at h
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hDpd.det_pos.ne'
  have hDt : Dᵀ = D := by simp only [D, transpose_mul, transpose_transpose]
  have hDit : D⁻¹ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hDt]
  set y := D⁻¹ *ᵥ x
  have e1 : x ⬝ᵥ ((D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹) *ᵥ x) = (Λ *ᵥ y) ⬝ᵥ (Ψ *ᵥ (Λ *ᵥ y)) := by
    simp only [y, ← mulVec_mulVec]
    rw [afm_symm_dot hDit, dotProduct_mulVec, vecMul_transpose]
  have hDy : D *ᵥ y = x := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv _ hDu, one_mulVec]
  have e2 : (Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y) = x ⬝ᵥ (D⁻¹ *ᵥ x) := by
    have : y ⬝ᵥ (D *ᵥ y) = (Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y) := by
      simp only [D]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [← this, hDy, dotProduct_comm]
  have hz := hBΨ.dotProduct_mulVec_nonneg (Λ *ᵥ y)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hz
  have hinv : (c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) - D⁻¹).PosSemidef := by
    have h := loewner_inv_antitone hDpd hcI hD
    have hci : (c • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = c⁻¹ • 1 := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Matrix.one_mul]
    rwa [hci] at h
  have hx := hinv.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx
  have h0 := hΨ.dotProduct_mulVec_nonneg (Λ *ᵥ y)
  simp only [star_trivial] at h0
  rw [e1]
  refine ⟨h0, ?_⟩
  calc (Λ *ᵥ y) ⬝ᵥ (Ψ *ᵥ (Λ *ᵥ y)) ≤ B * ((Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y)) := by linarith
    _ = B * (x ⬝ᵥ (D⁻¹ *ᵥ x)) := by rw [e2]
    _ ≤ B * (c⁻¹ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = B / c * (x ⬝ᵥ x) := by ring

variable (r : ℕ) (Λ : (kk : ℕ) → Matrix (Fin kk) (Fin r) ℝ)
  (Ψ : (kk : ℕ) → Matrix (Fin kk) (Fin kk) ℝ) in
/-- **Hansen, Assumption 11.1** (p. 326), for a sequence of models indexed by the number of
variables `k`: (1) `λ_max(Ψ) ≤ B < ∞`, i.e. `Ψₖ ≤ B·I`; (2) `λ_min(Λₖ'Λₖ) → ∞`, i.e.
`Λₖ'Λₖ ≥ cₖ·I` with `cₖ → ∞`. -/
structure Assumption111 : Prop where
  /-- 11.1.1: the idiosyncratic covariances are uniformly bounded. -/
  bounded : ∃ B : ℝ, ∀ kk, (B • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk).PosSemidef
  /-- 11.1.2: the smallest eigenvalue of `Λ'Λ` diverges. -/
  growing : ∃ c : ℕ → ℝ, Filter.Tendsto c atTop atTop ∧
    ∀ kk, ((Λ kk)ᵀ * Λ kk - c kk • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef

/-- Non-vacuity of Assumption 11.1: one factor with unit loadings, `Λₖ = (1, …, 1)'`, and
`Ψₖ = Iₖ` (`B = 1`, `λ_min(Λₖ'Λₖ) = k`). -/
theorem afm_assumption111_instance :
    Assumption111 1 (fun kk => Matrix.of fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ))
      (fun kk => (1 : Matrix (Fin kk) (Fin kk) ℝ)) := by
  refine ⟨⟨1, fun kk => by rw [one_smul, sub_self]; exact PosSemidef.zero⟩,
    ⟨fun kk => (kk : ℝ), tendsto_natCast_atTop_atTop, fun kk => ?_⟩⟩
  have : (Matrix.of fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ))ᵀ *
      Matrix.of (fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ)) = (kk : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [mul_apply]
  rw [this, sub_self]
  exact PosSemidef.zero

/-- Hansen, p. 327: under Assumption 11.1 (with `Ψₖ ≥ 0` covariance matrices) the variance of each
idealised factor estimate, `var[F̂ⱼ] = (D⁻¹Λ'ΨΛD⁻¹)ⱼⱼ ≤ B/λ_min(Λ'Λ)`, tends to zero as
`k → ∞`: `F̂` is consistent for `F` as `k → ∞`. -/
theorem afm_var_tendsto {r : ℕ} {Λ : (kk : ℕ) → Matrix (Fin kk) (Fin r) ℝ}
    {Ψ : (kk : ℕ) → Matrix (Fin kk) (Fin kk) ℝ} (h : Assumption111 r Λ Ψ)
    (hΨ : ∀ kk, (Ψ kk).PosSemidef) (a : Fin r) :
    Filter.Tendsto (fun kk => (((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk *
      ((Λ kk)ᵀ * Λ kk)⁻¹) a a) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨c, hct, hc⟩ := h.growing
  set B' := max B 0
  have hB' : ∀ kk, (B' • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk).PosSemidef := by
    intro kk
    have : B' • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk =
        (B • 1 - Ψ kk) + (B' - B) • (1 : Matrix (Fin kk) (Fin kk) ℝ) := by
      rw [sub_smul]; abel
    rw [this]
    exact (hB kk).add (PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _)))
  have hpos : ∀ᶠ kk in atTop, 0 < c kk := hct.eventually_gt_atTop 0
  have hlim : Filter.Tendsto (fun kk => B' / c kk) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hct
  have hx : ∀ kk, (((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk * ((Λ kk)ᵀ * Λ kk)⁻¹) a a =
      Pi.single a 1 ⬝ᵥ ((((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk * ((Λ kk)ᵀ * Λ kk)⁻¹) *ᵥ
        Pi.single a (1 : ℝ)) := by
    intro kk
    simp [mulVec_single]
  have hxx : (Pi.single a (1 : ℝ)) ⬝ᵥ Pi.single a 1 = 1 := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hpos] with kk hk
    rw [hx]
    exact (afm_quad_bound (Λ kk) (hΨ kk) (le_max_right _ _) hk (hB' kk) (hc kk)
      (Pi.single a 1)).1
  · filter_upwards [hpos] with kk hk
    rw [hx]
    have := (afm_quad_bound (Λ kk) (hΨ kk) (le_max_right _ _) hk (hB' kk) (hc kk)
      (Pi.single a 1)).2
    rwa [hxx, mul_one] at this

/-! ### Factor-augmented regression -/

omit [DecidableEq k] in
/-- **Hansen, (11.26)** (p. 328): with `E[XX'] = ΛΛ' + Ψ`, `E[XY] = Λβ` and `Λ'Λ = D` nonsingular,
`β* = (D⁻¹Λ'(ΛΛ' + Ψ)ΛD⁻¹)⁻¹D⁻¹Λ'Λβ = (Iᵣ + D⁻¹Λ'ΨΛD⁻¹)⁻¹β`. -/
theorem eq_11_26 {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (Ψ : Matrix k k ℝ)
    (hD : (Λᵀ * Λ).det ≠ 0) (β : Fin r → ℝ) :
    ((Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ + Ψ) * Λ * (Λᵀ * Λ)⁻¹)⁻¹ *ᵥ
        (((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ β)) =
      (1 + (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹)⁻¹ *ᵥ β := by
  have hu := isUnit_iff_ne_zero.mpr hD
  have h1 : (Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ + Ψ) * Λ * (Λᵀ * Λ)⁻¹ =
      1 + (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 1
    calc (Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ) * Λ * (Λᵀ * Λ)⁻¹
        = ((Λᵀ * Λ)⁻¹ * (Λᵀ * Λ)) * ((Λᵀ * Λ) * (Λᵀ * Λ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, Matrix.one_mul]
  have h2 : ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ β) = β := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mulVec]
  rw [h1, h2]

end Hansen.MultivariateRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 11

Hansen, *Econometrics* (2022), §11.18, pp. 330–331. Population moments are expectations of
random matrices taken entrywise (`sysE`). With common regressors the `m × mk` regressor matrix
is `X̄ = Iₘ ⊗ X'` (`exComX`).

* Exercise 11.1, (11.10): `E[X̄'ee'X̄] = E[X̄'ΣX̄]` under `E[ee' | X̄] = Σ` (`exercise_11_1`,
  via the tower property `ex_tower`);
* Exercise 11.2, (11.11): `Ω = E[ee' ⊗ XX']` with common regressors (`exercise_11_2`);
* Exercise 11.3, (11.12): `Ω = Σ ⊗ E[XX']` (`exercise_11_3`);
* Exercise 11.5, (11.13): `Q = Iₘ ⊗ E[XX']` (`exercise_11_5`);
* Exercise 11.6, (11.14): `V_β = Q⁻¹ΩQ⁻¹ = Σ ⊗ E[XX']⁻¹` (`exercise_11_6`, from the Kronecker
  sandwich `ex_kron_sandwich`);
* Exercises 11.4, 11.7, 11.8, 11.11, 11.13 are Theorems 11.1–11.4 and 11.6 (`Asymptotics`);
  Exercises 11.9–11.10 are `eq_11_16`, `eq_11_17`; Exercise 11.12 is `theorem_11_5` with the hint
  `sur_hint_ineq` (`SUR`);
* Exercise 11.14 (generated regressors): least squares on `π̂ = Γ̂'Z` is two-stage least squares
  (`exercise_11_14_tsls`), and the moment condition `E[Z(Y − X'β)] = E[Z(e − (X − π)'β)] = 0`
  holds (`exercise_11_14_moment`); under `β = 0` the error is `e` itself (`exercise_11_14_c`);
* Exercise 11.15 (two equations with common regressors): the estimators are equation-by-equation
  least squares (`exercise_11_15_a`), the joint limit is Theorem 11.1, and `H₀ : β₁ = β₂` is
  `Rβ = 0` with `R = [I, −I]` of full row rank (`exercise_11_15_c`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra
open scoped Kronecker

/-- The tower property used for (11.10): if `E[g | X] = s` (a constant) then
`E[φ(X)g] = s·E[φ(X)]`. -/
theorem ex_tower {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → β} (hX : Measurable X) {φ : β → ℝ} (hφ : Measurable φ)
    {g : Ω → ℝ} {s : ℝ} (hg : Integrable g P) (hfg : Integrable (fun ω => φ (X ω) * g ω) P)
    (hcond : P[g | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => s) :
    ∫ ω, φ (X ω) * g ω ∂P = s * ∫ ω, φ (X ω) ∂P := by
  set m := MeasurableSpace.comap X (inferInstance : MeasurableSpace β)
  have hm : m ≤ mΩ := hX.comap_le
  have hf : StronglyMeasurable[m] fun ω => φ (X ω) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h1 : P[fun ω => φ (X ω) * g ω | m] =ᵐ[P] fun ω => φ (X ω) * P[g | m] ω :=
    condExp_mul_of_stronglyMeasurable_left (μ := P) hf hfg hg
  have h2 : P[fun ω => φ (X ω) * g ω | m] =ᵐ[P] fun ω => φ (X ω) * s :=
    h1.trans (hcond.mono fun ω hω => show φ (X ω) * P[g | m] ω = φ (X ω) * s by rw [hω])
  rw [← integral_condExp hm, integral_congr_ae h2, integral_mul_const, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : Type*} [Fintype q]

omit [DecidableEq ι] [Fintype q] in
/-- **Hansen, Exercise 11.1, (11.10)** (p. 311): under conditional homoskedasticity
`E[ee' | X̄] = Σ` (11.8), `Ω = E[X̄'ee'X̄] = E[X̄'ΣX̄]`. -/
theorem exercise_11_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix ι q ℝ} (hX : Measurable X) {e : Ω → ι → ℝ} (S : Matrix ι ι ℝ)
    (he : ∀ j j', Integrable (fun ω => e ω j * e ω j') P)
    (hXe : ∀ j j' a b, Integrable (fun ω => X ω j a * X ω j' b * (e ω j * e ω j')) P)
    (hXX : ∀ j j' a b, Integrable (fun ω => X ω j a * X ω j' b) P)
    (hcond : ∀ j j', P[fun ω => e ω j * e ω j' | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun _ => S j j') :
    sysE P (fun ω => (X ω)ᵀ * vecMulVec (e ω) (e ω) * X ω) =
      sysE P (fun ω => (X ω)ᵀ * S * X ω) := by
  ext a b
  have hI1 : ∀ j j', Integrable (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) P := by
    intro j j'
    have : (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) =
        fun ω => X ω j a * X ω j' b * (e ω j * e ω j') := by funext ω; ring
    rw [this]; exact hXe j j' a b
  have hI2 : ∀ j j', Integrable (fun ω => X ω j a * S j j' * X ω j' b) P := by
    intro j j'
    have : (fun ω => X ω j a * S j j' * X ω j' b) =
        fun ω => S j j' * (X ω j a * X ω j' b) := by funext ω; ring
    rw [this]; exact (hXX j j' a b).const_mul _
  simp only [sysE, of_apply, mul_apply, transpose_apply, vecMulVec_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => hI1 j j',
    integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => hI2 j j']
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [integral_finsetSum _ fun j _ => hI1 j j', integral_finsetSum _ fun j _ => hI2 j j']
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := ex_tower hX (φ := fun M : Matrix ι q ℝ => M j a * M j' b)
    (by fun_prop) (he j j') (hXe j j' a b) (hcond j j')
  have e1 : (fun ω => X ω j a * (e ω j * e ω j') * X ω j' b) =
      fun ω => X ω j a * X ω j' b * (e ω j * e ω j') := by
    funext ω; ring
  have e2 : (fun ω => X ω j a * S j j' * X ω j' b) =
      fun ω => S j j' * (X ω j a * X ω j' b) := by
    funext ω; ring
  rw [e1, e2, ht, integral_const_mul]

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The common-regressor system matrix `X̄ = Iₘ ⊗ X'` (Hansen, p. 308). -/
def exComX (x : k → ℝ) : Matrix ι (Σ _ : ι, k) ℝ :=
  Matrix.of fun j p => if p.1 = j then x p.2 else 0

omit [Fintype k] [DecidableEq k] in
/-- `(X̄'MX̄)_{(j,a),(j',b)} = M_{jj'}XₐX_b` for `X̄ = Iₘ ⊗ X'`. -/
theorem ex_comX_sandwich (x : k → ℝ) (M : Matrix ι ι ℝ) (j j' : ι) (a b : k) :
    ((exComX (ι := ι) x)ᵀ * M * exComX x : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) ⟨j, a⟩ ⟨j', b⟩ =
      M j j' * (x a * x b) := by
  simp only [exComX, mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.2, (11.11)** (p. 311): with common regressors,
`Ω = E[X̄'ee'X̄] = E[ee' ⊗ XX']`. -/
theorem exercise_11_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (e : Ω → ι → ℝ) (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * vecMulVec (e ω) (e ω) * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      sysE P (fun ω => vecMulVec (e ω) (e ω) ⊗ₖ vecMulVec (x ω) (x ω)) (j, a) (j', b) := by
  simp only [sysE, of_apply, ex_comX_sandwich, kroneckerMap_apply, vecMulVec_apply]

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.3, (11.12)** (p. 311): with common regressors and `E[ee' | X] = Σ`,
`Ω = Σ ⊗ E[XX']` (entrywise `E[X̄'ΣX̄]` is `Σ_{jj'}E[XₐX_b]`). -/
theorem exercise_11_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (S : Matrix ι ι ℝ) (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * S * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      (S ⊗ₖ sysE P (fun ω => vecMulVec (x ω) (x ω))) (j, a) (j', b) := by
  simp only [sysE, of_apply, ex_comX_sandwich, kroneckerMap_apply, vecMulVec_apply,
    integral_const_mul]

omit [Fintype k] [DecidableEq k] in
/-- **Hansen, Exercise 11.5, (11.13)** (p. 312): with common regressors
`Q = E[X̄'X̄] = Iₘ ⊗ E[XX']`. -/
theorem exercise_11_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (x : Ω → k → ℝ)
    (j j' : ι) (a b : k) :
    sysE P (fun ω => ((exComX (ι := ι) (x ω))ᵀ * exComX (x ω) :
      Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)) ⟨j, a⟩ ⟨j', b⟩ =
      ((1 : Matrix ι ι ℝ) ⊗ₖ sysE P (fun ω => vecMulVec (x ω) (x ω))) (j, a) (j', b) := by
  have := exercise_11_3 (P := P) x 1 j j' a b
  simpa only [Matrix.mul_one] using this

/-- The Kronecker sandwich: for `G` nonsingular, `(Iₘ ⊗ G)⁻¹(S ⊗ G)(Iₘ ⊗ G)⁻¹ = S ⊗ G⁻¹`
(on the stacked index, `Iₘ ⊗ G = diag(G, …, G)`). -/
theorem ex_kron_sandwich (G : Matrix k k ℝ) (hG : G.det ≠ 0) (S : Matrix ι ι ℝ) :
    (blockDiagonal' fun _ : ι => G)⁻¹ * (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
        (blockDiagonal' fun _ : ι => G)⁻¹ =
      Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G⁻¹ p.2 q.2 := by
  have hu := isUnit_iff_ne_zero.mpr hG
  rw [part_blockDiagonal_inv _ fun _ => hG]
  ext ⟨j, a⟩ ⟨j', b⟩
  have h := congrFun (congrFun (part_block_diag_mul_diag (fun _ : ι => G⁻¹)
    (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) (fun _ : ι => G⁻¹) j j') a) b
  have hb : partBlock (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) j j' =
      S j j' • G := by
    ext a b; simp [partBlock]
  change partBlock (blockDiagonal' (fun _ : ι => G⁻¹) *
    (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
      blockDiagonal' (fun _ : ι => G⁻¹)) j j' a b = _
  rw [h, hb, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul _ hu, Matrix.one_mul]
  simp [Matrix.smul_apply]

/-- **Hansen, Exercise 11.6, (11.14)** (p. 312): with common regressors and conditional
homoskedasticity, `V_β = Q⁻¹ΩQ⁻¹ = (Iₘ ⊗ E[XX'])⁻¹(Σ ⊗ E[XX'])(Iₘ ⊗ E[XX'])⁻¹ = Σ ⊗ E[XX']⁻¹`. -/
theorem exercise_11_6 (G : Matrix k k ℝ) (hG : G.det ≠ 0) (S : Matrix ι ι ℝ) (j j' : ι)
    (a b : k) :
    ((blockDiagonal' fun _ : ι => G)⁻¹ *
        (Matrix.of fun p q : Σ _ : ι, k => S p.1 q.1 * G p.2 q.2) *
          (blockDiagonal' fun _ : ι => G)⁻¹) ⟨j, a⟩ ⟨j', b⟩ = (S ⊗ₖ G⁻¹) (j, a) (j', b) := by
  rw [ex_kron_sandwich G hG S]
  simp [kroneckerMap_apply]

/-- **Hansen, Exercise 11.14** (p. 331), the estimator: least squares of `Y` on `π̂ = ZΓ̂`,
`Γ̂ = (Z'Z)⁻¹Z'X`, is two-stage least squares `(X'P_ZX)⁻¹X'P_ZY`, `P_Z = Z(Z'Z)⁻¹Z'`. -/
theorem exercise_11_14_tsls {n l : Type*} [Fintype n] [Fintype l] [DecidableEq l]
    (Z : Matrix n l ℝ) (X : Matrix n k ℝ) (y : n → ℝ) :
    let pihat := Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))
    ((pihatᵀ * pihat)⁻¹ * pihatᵀ) *ᵥ y =
      ((Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * X)⁻¹ * (Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ))) *ᵥ y := by
  intro pihat
  by_cases hZ : (Zᵀ * Z).det = 0
  · have : (Zᵀ * Z)⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ (by
      rw [hZ]; exact not_isUnit_zero)
    simp [pihat, this]
  · have hu := isUnit_iff_ne_zero.mpr hZ
    have hZt : (Zᵀ * Z)⁻¹ᵀ = (Zᵀ * Z)⁻¹ := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    have h1 : pihatᵀ * pihat = Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * X := by
      simp only [pihat, transpose_mul, transpose_transpose, hZt, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Zᵀ Z, ← Matrix.mul_assoc (Zᵀ * Z)⁻¹ (Zᵀ * Z),
        nonsing_inv_mul _ hu, Matrix.one_mul]
    have h2 : pihatᵀ = Xᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ) := by
      simp only [pihat, transpose_mul, transpose_transpose, hZt, Matrix.mul_assoc]
    rw [h1, h2]

omit [DecidableEq k] in
/-- **Hansen, Exercise 11.14** (p. 331), the identifying moment: with `Y = π'β + e`,
`π = E[X | Z] = Γ'Z` and `E[e | Z] = 0`, the regression of `Y` on `X` has error
`u = e − (X − π)'β` and `E[Zu] = 0` given `E[Ze] = 0` and `E[Z(X − π)'] = 0`. -/
theorem exercise_11_14_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Type*}
    {Zv : Ω → l → ℝ} {e : Ω → ℝ} {v : Ω → k → ℝ} (β : k → ℝ)
    (hZe : ∀ c, Integrable (fun ω => Zv ω c * e ω) P)
    (hZv : ∀ c a, Integrable (fun ω => Zv ω c * v ω a) P)
    (he : ∀ c, ∫ ω, Zv ω c * e ω ∂P = 0) (hv : ∀ c a, ∫ ω, Zv ω c * v ω a ∂P = 0) (c : l) :
    ∫ ω, Zv ω c * (e ω - v ω ⬝ᵥ β) ∂P = 0 := by
  have e1 : (fun ω => Zv ω c * (e ω - v ω ⬝ᵥ β)) =
      fun ω => Zv ω c * e ω - ∑ a, β a * (Zv ω c * v ω a) := by
    funext ω; simp only [dotProduct, Finset.mul_sum, mul_sub]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, integral_sub (hZe c) (integrable_finsetSum _ fun a _ => (hZv c a).const_mul _),
    integral_finsetSum _ fun a _ => (hZv c a).const_mul _, he c]
  simp [integral_const_mul, hv]

omit [DecidableEq k] in
/-- **Hansen, Exercise 11.14(c)** (p. 331): under `β = 0` the error of the regression on the
generated regressor is `e` itself (`e − (X − π)'β = e`), so the first-stage estimation error
`π̂ − π` does not enter the asymptotic distribution; for `β ≠ 0` it does. -/
theorem exercise_11_14_c (e : ℝ) (v : k → ℝ) : e - v ⬝ᵥ (0 : k → ℝ) = e := by simp

/-- **Hansen, Exercise 11.15(a)** (p. 331): with common regressors the appropriate estimators of
`β₁`, `β₂` are the equation-by-equation least squares estimators, which equal systems least
squares and SUR (`sur_eq_ols_common`). -/
theorem exercise_11_15_a {n : Type*} [Fintype n] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (Y : Matrix n (Fin 2) ℝ) (j : Fin 2) :
    partVec (sysLS (fun _ : Fin 2 => Xc) Y) j = fun a => ((Xcᵀ * Xc)⁻¹ * Xcᵀ * Y) a j :=
  eq_11_6_sys Xc Y hX j

/-- **Hansen, Exercise 11.15(c)** (p. 331): `H₀ : β₁ = β₂` is the linear restriction `Rβ = 0`
with `R = [Iₖ, −Iₖ]` (on the stacked index), which has full row rank `k`; the Wald test
(Hayashi's `mgmm_wald`) applies. -/
theorem exercise_11_15_c (β : (Σ _ : Fin 2, k) → ℝ) :
    let R : Matrix k (Σ _ : Fin 2, k) ℝ := Matrix.of fun a p =>
      if p.2 = a then (if p.1 = 0 then 1 else -1) else 0
    (R *ᵥ β = 0 ↔ partVec β 0 = partVec β 1) ∧ R.rank = Fintype.card k := by
  intro R
  have hR : ∀ b : (Σ _ : Fin 2, k) → ℝ, ∀ a, (R *ᵥ b) a = b ⟨0, a⟩ - b ⟨1, a⟩ := by
    intro b a
    simp only [R, mulVec, dotProduct, of_apply, Fintype.sum_sigma, Fin.sum_univ_two, ite_mul,
      zero_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
    ring
  refine ⟨⟨fun h => funext fun a => ?_, fun h => funext fun a => ?_⟩, ?_⟩
  · have := congrFun h a
    simp only [hR, Pi.zero_apply] at this
    simp only [partVec]; linarith
  · rw [hR]; have := congrFun h a; simp only [partVec] at this; simp [this]
  · -- `R` has the right inverse `b ↦ (b, 0)`.
    set Rinv : Matrix (Σ _ : Fin 2, k) k ℝ := Matrix.of fun p a => if p = ⟨0, a⟩ then 1 else 0
    have hRR : R * Rinv = 1 := by
      ext a a'
      have := hR (fun p => Rinv p a') a
      simp only [mulVec, dotProduct] at this
      rw [mul_apply, this]
      simp [Rinv, one_apply]
    have hle := rank_mul_le_left R Rinv
    rw [hRR, rank_one] at hle
    exact le_antisymm R.rank_le_card_height hle

end Hansen.MultivariateRegression

set_option linter.style.longLine false
#print axioms Hansen.MultivariateRegression.sysXi
#print axioms Hansen.MultivariateRegression.sysX
#print axioms Hansen.MultivariateRegression.sysY
#print axioms Hansen.MultivariateRegression.sysLSv
#print axioms Hansen.MultivariateRegression.sysLS
#print axioms Hansen.MultivariateRegression.eqOLS
#print axioms Hansen.MultivariateRegression.sysSigmaHat
#print axioms Hansen.MultivariateRegression.obsBlock
#print axioms Hansen.MultivariateRegression.sys_xi_apply
#print axioms Hansen.MultivariateRegression.sys_gram_eq_sum
#print axioms Hansen.MultivariateRegression.sys_moment_eq_sum
#print axioms Hansen.MultivariateRegression.sys_gram_blockDiag
#print axioms Hansen.MultivariateRegression.sys_moment_block
#print axioms Hansen.MultivariateRegression.sys_mulVec_apply
#print axioms Hansen.MultivariateRegression.eq_11_4
#print axioms Hansen.MultivariateRegression.sys_common_kron
#print axioms Hansen.MultivariateRegression.eq_11_6
#print axioms Hansen.MultivariateRegression.eq_11_6_sys
#print axioms Hansen.MultivariateRegression.sys_gram_transpose
#print axioms Hansen.MultivariateRegression.sys_centred
#print axioms Hansen.MultivariateRegression.sys_unbiased
#print axioms Hansen.MultivariateRegression.sys_sandwich_sum
#print axioms Hansen.MultivariateRegression.sys_var
#print axioms Hansen.MultivariateRegression.sys_var_homo
#print axioms Hansen.MultivariateRegression.sys_common_sandwich_apply
#print axioms Hansen.MultivariateRegression.sys_common_gram_inv
#print axioms Hansen.MultivariateRegression.sys_common_gram_det
#print axioms Hansen.MultivariateRegression.sys_mulVec_row
#print axioms Hansen.MultivariateRegression.sys_var_common
#print axioms Hansen.MultivariateRegression.sys_var_common_homo
#print axioms Hansen.MultivariateRegression.wshMat
#print axioms Hansen.MultivariateRegression.wshCol
#print axioms Hansen.MultivariateRegression.wshRest
#print axioms Hansen.MultivariateRegression.wshQuad
#print axioms Hansen.MultivariateRegression.wsh_stat_eq
#print axioms Hansen.MultivariateRegression.wsh_gram_det_iff
#print axioms Hansen.MultivariateRegression.wsh_sum_split
#print axioms Hansen.MultivariateRegression.wsh_mulVec_split
#print axioms Hansen.MultivariateRegression.wsh_rest_det
#print axioms Hansen.MultivariateRegression.wsh_det_of_quad
#print axioms Hansen.MultivariateRegression.wsh_inv_entry
#print axioms Hansen.MultivariateRegression.wsh_hh_norm
#print axioms Hansen.MultivariateRegression.wsh_householder
#print axioms Hansen.MultivariateRegression.wsh_map_prod_section
#print axioms Hansen.MultivariateRegression.wsh_select_law
#print axioms Hansen.MultivariateRegression.wsh_measurable_col
#print axioms Hansen.MultivariateRegression.wsh_measurable_rest
#print axioms Hansen.MultivariateRegression.wsh_split
#print axioms Hansen.MultivariateRegression.wsh_measurable_inv
#print axioms Hansen.MultivariateRegression.wsh_measurable_quad
#print axioms Hansen.MultivariateRegression.wsh_quad_fixed
#print axioms Hansen.MultivariateRegression.wsh_quad_law
#print axioms Hansen.MultivariateRegression.wsh_quad_split
#print axioms Hansen.MultivariateRegression.wsh_ae_det
#print axioms Hansen.MultivariateRegression.wsh_core
#print axioms Hansen.MultivariateRegression.wsh_mat_kron
#print axioms Hansen.MultivariateRegression.wsh_congr
#print axioms Hansen.MultivariateRegression.theorem_11_11
#print axioms Hansen.MultivariateRegression.theorem_11_11_book
#print axioms Hansen.MultivariateRegression.wsh_inv_smul
#print axioms Hansen.MultivariateRegression.wsh_mean_law
#print axioms Hansen.MultivariateRegression.theorem_11_12
#print axioms Hansen.MultivariateRegression.def_11_2
#print axioms Hansen.MultivariateRegression.theorem_11_10
#print axioms Hansen.MultivariateRegression.theorem_11_12_printed_false
#print axioms Hansen.MultivariateRegression.sysGLSv
#print axioms Hansen.MultivariateRegression.sur_moment_sum
#print axioms Hansen.MultivariateRegression.eq_11_17
#print axioms Hansen.MultivariateRegression.eq_11_16
#print axioms Hansen.MultivariateRegression.sur_inv_mulVec_of
#print axioms Hansen.MultivariateRegression.sur_resid_apply
#print axioms Hansen.MultivariateRegression.sur_ols_normal
#print axioms Hansen.MultivariateRegression.sur_eq_ols_common
#print axioms Hansen.MultivariateRegression.sur_eq_ols_diag
#print axioms Hansen.MultivariateRegression.sur_diag_scaling
#print axioms Hansen.MultivariateRegression.sur_diag_printed_false
#print axioms Hansen.MultivariateRegression.sysE
#print axioms Hansen.MultivariateRegression.sur_quad_sysE
#print axioms Hansen.MultivariateRegression.sur_integrable_sandwich
#print axioms Hansen.MultivariateRegression.sur_pointwise_nonneg
#print axioms Hansen.MultivariateRegression.sur_hint_ineq
#print axioms Hansen.MultivariateRegression.theorem_11_5
#print axioms Hansen.MultivariateRegression.sysResid
#print axioms Hansen.MultivariateRegression.sysRSS
#print axioms Hansen.MultivariateRegression.sysLogLik
#print axioms Hansen.MultivariateRegression.sysG
#print axioms Hansen.MultivariateRegression.mle_trace_vecMulVec
#print axioms Hansen.MultivariateRegression.mle_rss_trace
#print axioms Hansen.MultivariateRegression.mle_loglik_trace
#print axioms Hansen.MultivariateRegression.mle_normal_eq
#print axioms Hansen.MultivariateRegression.mle_rss_decomp
#print axioms Hansen.MultivariateRegression.mle_beta_step
#print axioms Hansen.MultivariateRegression.mle_sigma_step
#print axioms Hansen.MultivariateRegression.mle_eq_iterated_sur
#print axioms Hansen.MultivariateRegression.mle_common
#print axioms Hansen.MultivariateRegression.rrS
#print axioms Hansen.MultivariateRegression.rrA
#print axioms Hansen.MultivariateRegression.rrLogLik
#print axioms Hansen.MultivariateRegression.rr_A_isHermitian
#print axioms Hansen.MultivariateRegression.rr_sub_eq
#print axioms Hansen.MultivariateRegression.eq_11_20_det
#print axioms Hansen.MultivariateRegression.rr_det_normalised
#print axioms Hansen.MultivariateRegression.theorem_11_7_min
#print axioms Hansen.MultivariateRegression.rr_submatrix_sandwich
#print axioms Hansen.MultivariateRegression.theorem_11_7_argmin
#print axioms Hansen.MultivariateRegression.rr_genEig_lt_one
#print axioms Hansen.MultivariateRegression.rr_det_pos
#print axioms Hansen.MultivariateRegression.theorem_11_7_loglik
#print axioms Hansen.MultivariateRegression.theorem_11_7_printed_const_false
#print axioms Hansen.MultivariateRegression.IsPCWeight
#print axioms Hansen.MultivariateRegression.pca_var_linear
#print axioms Hansen.MultivariateRegression.pca_bound
#print axioms Hansen.MultivariateRegression.theorem_11_8
#print axioms Hansen.MultivariateRegression.pca_var_U
#print axioms Hansen.MultivariateRegression.pca_shares
#print axioms Hansen.MultivariateRegression.factor_block_sandwich
#print axioms Hansen.MultivariateRegression.eq_11_24
#print axioms Hansen.MultivariateRegression.factor_cov_FX
#print axioms Hansen.MultivariateRegression.factor_rotation
#print axioms Hansen.MultivariateRegression.factor_bartlett_eq
#print axioms Hansen.MultivariateRegression.factor_bartlett_var
#print axioms Hansen.MultivariateRegression.factor_sigma_transpose
#print axioms Hansen.MultivariateRegression.factor_proj_coef
#print axioms Hansen.MultivariateRegression.factor_regscore_bias
#print axioms Hansen.MultivariateRegression.factor_regscore_mse
#print axioms Hansen.MultivariateRegression.factor_woodbury
#print axioms Hansen.MultivariateRegression.factor_mse_compare
#print axioms Hansen.MultivariateRegression.afmCrit
#print axioms Hansen.MultivariateRegression.afmSigma
#print axioms Hansen.MultivariateRegression.afm_sigma_isHermitian
#print axioms Hansen.MultivariateRegression.afm_proj
#print axioms Hansen.MultivariateRegression.afm_sum_quad
#print axioms Hansen.MultivariateRegression.afm_concentrated
#print axioms Hansen.MultivariateRegression.theorem_11_9_lower
#print axioms Hansen.MultivariateRegression.afm_H_facts
#print axioms Hansen.MultivariateRegression.theorem_11_9
#print axioms Hansen.MultivariateRegression.afm_factor_eq
#print axioms Hansen.MultivariateRegression.afm_factor_var
#print axioms Hansen.MultivariateRegression.afm_symm_dot
#print axioms Hansen.MultivariateRegression.afm_quad_bound
#print axioms Hansen.MultivariateRegression.Assumption111
#print axioms Hansen.MultivariateRegression.Assumption111.mk
#print axioms Hansen.MultivariateRegression.Assumption111.bounded
#print axioms Hansen.MultivariateRegression.Assumption111.growing
#print axioms Hansen.MultivariateRegression.afm_assumption111_instance
#print axioms Hansen.MultivariateRegression.afm_var_tendsto
#print axioms Hansen.MultivariateRegression.eq_11_26
#print axioms Hansen.MultivariateRegression.msys_stationary
#print axioms Hansen.MultivariateRegression.msys_sandwich_one
#print axioms Hansen.MultivariateRegression.msys_Q_transpose
#print axioms Hansen.MultivariateRegression.theorem_11_1
#print axioms Hansen.MultivariateRegression.msys_est_ols
#print axioms Hansen.MultivariateRegression.theorem_11_2
#print axioms Hansen.MultivariateRegression.theorem_11_3
#print axioms Hansen.MultivariateRegression.theorem_11_4
#print axioms Hansen.MultivariateRegression.theorem_11_6
#print axioms Hansen.MultivariateRegression.msys_sur_instance
#print axioms Hansen.MultivariateRegression.msys_ols_instance
#print axioms Hansen.MultivariateRegression.ex_tower
#print axioms Hansen.MultivariateRegression.exercise_11_1
#print axioms Hansen.MultivariateRegression.exComX
#print axioms Hansen.MultivariateRegression.ex_comX_sandwich
#print axioms Hansen.MultivariateRegression.exercise_11_2
#print axioms Hansen.MultivariateRegression.exercise_11_3
#print axioms Hansen.MultivariateRegression.exercise_11_5
#print axioms Hansen.MultivariateRegression.ex_kron_sandwich
#print axioms Hansen.MultivariateRegression.exercise_11_6
#print axioms Hansen.MultivariateRegression.exercise_11_14_tsls
#print axioms Hansen.MultivariateRegression.exercise_11_14_moment
#print axioms Hansen.MultivariateRegression.exercise_11_14_c
#print axioms Hansen.MultivariateRegression.exercise_11_15_a
#print axioms Hansen.MultivariateRegression.exercise_11_15_c
