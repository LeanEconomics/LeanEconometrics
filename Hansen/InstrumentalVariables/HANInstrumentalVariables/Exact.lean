/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNormalRegression.LikelihoodRatio
import HANNormalRegression.Distributions
import EMFMatrixAlgebra.Idempotent

/-!
# Exact tests with generated regressors and for endogeneity (Theorems 12.10 and 12.15)

Hansen, *Econometrics* (2022), §12.26, p. 366 (Theorem 12.10) and §12.29, p. 373
(Theorem 12.15). Both are conditional on `(X, Z)`: the generated regressors `Ŵ = (W₁, Ŵ₂)` with
`Â = A(X, Z)`, and the control-function regressors `(X, Û₂)` with `Û₂ = M_ZX₂`, are then fixed
matrices, and the normal-regression results of Hansen Chapter 5 apply
(`Hansen.NormalRegression.theorem_5_12`, `theorem_5_13`).

* **Theorem 12.10** (`theorem_12_10`): if `v | X, Z ~ N(0, σ²Iₙ)` and `H₀ : β₂ = 0`, the `F`
  statistic for `β₂ = 0` in the regression of `Y` on `(W₁, Ŵ₂)` has the exact `F_{q,n−k}` law and
  the homoskedastic `t`-statistics for the coefficients on `W₁` have the exact `t_{n−k}` law.
  Hansen prints "exact `N(0, 1)`" for the `t`-statistics; with the estimated `s²` the exact law
  is Student's `t_{n−k}` (corrections).
* **Theorem 12.15** (`theorem_12_15`): if `e | X, Z ~ N(0, σ²Iₙ)` and `H₀ : α = 0`
  (`X₂` exogenous), the `F` statistic for `α = 0` in the control function regression (12.63) of `Y`
  on `(X, Û₂)` is exactly `F(k₂, n − k − k₂)`, i.e. `F(k₂, n − k₁ − 2k₂)` with `k = k₁ + k₂`.
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Matrix WithLp
open Econometrics.MatrixAlgebra Econometrics.SamplingDistributions Hansen.NormalRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k₁ q : Type*} [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype q]
  [DecidableEq q]

/-- Hansen, **Theorem 12.10** (p. 366), corrected: conditionally on `(X, Z)` (so that `W₁` and
`Ŵ₂ = Ŵ₂(X, Z)` are fixed, `[W₁ Ŵ₂]` of full column rank `k < n`), if `v ~ N(0, σ²Iₙ)` and
`H₀ : β₂ = 0` holds, `Y = W₁β₁ + v`, then the `F` statistic (12.53) has the exact `F_{q,n−k}`
law, the test "reject if `F > c`" with `P[F_{q,n−k} ≥ c] = α` has size `α`, and each
homoskedastic `t`-statistic has the exact `t_{n−k}` law. -/
theorem theorem_12_10 [Nonempty q] {σ : ℝ} (hσ : 0 < σ) {v : Ω → EuclideanSpace ℝ n}
    (hv : HasLaw v (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (W1 : Matrix n k₁ ℝ) (What2 : Matrix n q ℝ)
    (hW : ((fromCols W1 What2)ᵀ * fromCols W1 What2).det ≠ 0)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (β₁ : k₁ → ℝ) {c α : ℝ}
    (hc : (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))).real {x | c ≤ x} = α)
    (j : k₁) :
    HasLaw (fun ω => fStat W1 What2 (W1 *ᵥ β₁ + ofLp (v ω)))
        (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))) P ∧
      P.real {ω | c < fStat W1 What2 (W1 *ᵥ β₁ + ofLp (v ω))} = α ∧
      HasLaw (fun ω => tStat (fromCols W1 What2) (W1 *ᵥ β₁ + ofLp (v ω)) (Sum.inl j) (β₁ j))
        (studentT (Fintype.card n - Fintype.card (k₁ ⊕ q))) P := by
  obtain ⟨hF, hsize⟩ := theorem_5_13 hσ hv W1 What2 hW hnk β₁ hc
  refine ⟨hF, hsize, ?_⟩
  have e : W1 *ᵥ β₁ = fromCols W1 What2 *ᵥ Sum.elim β₁ 0 := by
    rw [fromCols_mulVec_sumElim]; simp
  have h := theorem_5_8 hσ hv (fromCols W1 What2) hW hnk (Sum.elim β₁ 0) (Sum.inl j)
  simpa only [e, Sum.elim_inl] using h

/-- Hansen, **Theorem 12.15** (p. 373): conditionally on `(X, Z)`, if `e ~ N(0, σ²Iₙ)` and the
regressors are exogenous (`H₀`, so `Y = Xβ + e` and `α = 0` in (12.63)), the `F` statistic for
`α = 0` in the regression of `Y` on `(X, Û₂)`, `Û₂ = M_ZX₂`, has the exact `F(k₂, n − k − k₂)`
law (`k = k₁ + k₂`: `F(k₂, n − k₁ − 2k₂)`), and the test with `P[F ≥ c] = α` has exact size
`α`. -/
theorem theorem_12_15 [Nonempty q] {l : Type*} [Fintype l] [DecidableEq l] {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ n}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k₁ ℝ)
    (Z : Matrix n l ℝ) (X2 : Matrix n q ℝ)
    (hW : ((fromCols X (annMat Z * X2))ᵀ * fromCols X (annMat Z * X2)).det ≠ 0)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (β : k₁ → ℝ) {c α : ℝ}
    (hc : (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))).real {x | c ≤ x} = α) :
    HasLaw (fun ω => fStat X (annMat Z * X2) (X *ᵥ β + ofLp (e ω)))
        (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))) P ∧
      P.real {ω | c < fStat X (annMat Z * X2) (X *ᵥ β + ofLp (e ω))} = α :=
  theorem_5_13 hσ he X (annMat Z * X2) hW hnk β hc

end Hansen.InstrumentalVariables
