/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Rayleigh
import HAYFiniteSampleOLS.Moments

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
