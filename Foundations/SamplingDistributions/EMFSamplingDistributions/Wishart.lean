/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.CriticalValues
import EMFSamplingDistributions.GaussianQuadratic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# The Wishart distribution and the normal sample covariance

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §11.17, pp. 328–330
(Definition 11.2, Theorems 11.10–11.12). An `n × m` random matrix `Y` with independent rows
`N(μ, Σ)` is stored as a vector `y : EuclideanSpace ℝ (r × c)` indexed by (row, column), with
law `N(vec μ, Iₙ ⊗ Σ)` (Hansen's notation `vec(Y') ~ N(0, Iₙ ⊗ Σ)`).

Defined: `Y'Y = ∑ᵢ YᵢYᵢ'` (`wishartStat`) and the Wishart law `W_m(n, Σ)` as the law of `Y'Y`
for `Y ~ N(0, Iₙ ⊗ Σ)` (`wishart`, Hansen, Definition 11.2, with the mean `0` the definition
needs).

Proved:
* orthonormal row transformations preserve `N(·, Iₙ ⊗ Σ)` (`wish_rows`), hence the Wishart law
  depends on the rows only through their number (`wish_reindex`), and `c·W_m(n, Σ) = W_m(n, cΣ)`
  (`wish_smul`);
* Hansen, p. 329: `W₁(n, σ²) = σ²χ²ₙ` (`wish_one`);
* **Hansen, Theorem 11.10**: the bias-corrected sample covariance of `n` independent `N(μ, Σ)`
  vectors is `W_m(n − 1, Σ/(n − 1))` (`wish_sampleCov`), and it is independent of the sample mean
  (`wish_mean_indep`);
* **Hansen, Theorem 11.12** for `m = 1`, with the correct scaling: `T² = n(Ȳ − μ)²/s² ~ F(1, n − 1)`
  (`wish_hotelling_one`), and the printed scaling `m/((n − m)(n − 1))` refuted
  (`wish_hotelling_printed_false`);
* Hansen's Definition 11.2 as printed (with a mean `μ`) refuted (`wish_def_printed_false`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Kronecker

/-- `Y'Y = ∑ᵢ YᵢYᵢ'` for an `n × m` matrix `Y` stored as a vector indexed by (row, column). -/
noncomputable def wishartStat {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) :
    Matrix c c ℝ :=
  Matrix.of fun a b ↦ ∑ i, y (i, a) * y (i, b)

/-- **Hansen, Definition 11.2** (p. 329): the Wishart law `W_m(n, Σ)`, the law of `W = Y'Y` for an
`n × m` matrix `Y ~ N(0, Iₙ ⊗ Σ)` (rows indexed by `r`, `n = |r|`). -/
noncomputable def wishart (r : Type*) [Fintype r] [DecidableEq r] {c : Type*} [Fintype c]
    [DecidableEq c] (S : Matrix c c ℝ) : Measure (Matrix c c ℝ) :=
  (multivariateGaussian 0 ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishartStat

variable {r r' c : Type*} [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] [Fintype c]
  [DecidableEq c]

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `wishartStat` is measurable. -/
theorem wish_measurable_stat : Measurable (wishartStat : EuclideanSpace ℝ (r × c) → _) := by
  unfold wishartStat
  fun_prop

/-- Orthonormal row transformations: if `y ~ N(m, Iₙ ⊗ Σ)` and `AA' = I` then
`(A ⊗ I)y ~ N((A ⊗ I)m, I ⊗ Σ)`. -/
theorem wish_rows (m : EuclideanSpace ℝ (r × c)) {S : Matrix c c ℝ} (hS : S.PosSemidef)
    (A : Matrix r' r ℝ) (hA : A * Aᵀ = 1) :
    (multivariateGaussian m ((1 : Matrix r r ℝ) ⊗ₖ S)).map
        (fun y ↦ toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) =
      multivariateGaussian (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp m))
        ((1 : Matrix r' r' ℝ) ⊗ₖ S) := by
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine m hIS 0 (A ⊗ₖ (1 : Matrix c c ℝ))
  simp only [zero_add] at h
  rw [h]
  congr 1
  have ht : (A ⊗ₖ (1 : Matrix c c ℝ))ᵀ = Aᵀ ⊗ₖ (1 : Matrix c c ℝ)ᵀ :=
    (kroneckerMap_transpose _ _ _).symm
  rw [ht, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, hA]

omit [DecidableEq r] [Fintype r'] [DecidableEq r'] in
/-- Coordinates of a row transformation: `((A ⊗ I)y)ₖₐ = ∑ᵢ Aₖᵢ yᵢₐ`. -/
theorem wish_kron_mulVec (A : Matrix r' r ℝ) (y : EuclideanSpace ℝ (r × c)) (k : r') (a : c) :
    ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) (k, a) = ∑ i, A k i * y (i, a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq r] [DecidableEq r'] in
/-- `Y'Y` after a row transformation: `(AY)'(AY) = Y'(A'A)Y`. -/
theorem wish_stat_rows (A : Matrix r' r ℝ) (y : EuclideanSpace ℝ (r × c)) :
    wishartStat (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) =
      Matrix.of fun a b ↦ ∑ i, ∑ j, (Aᵀ * A) i j * y (i, a) * y (j, b) := by
  ext a b
  simp only [wishartStat, of_apply, wish_kron_mulVec, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The Wishart law depends on the rows only through their number: `W(r, Σ) = W(r', Σ)` when
`r ≃ r'`. -/
theorem wish_reindex (e : r ≃ r') {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    wishart r S = wishart r' S := by
  set A : Matrix r' r ℝ := Matrix.of fun k i ↦ if i = e.symm k then 1 else 0
  have hA : A * Aᵀ = 1 := by
    ext k k'
    simp only [A, mul_apply, transpose_apply, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases eq_or_ne k k' with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  have hAA : Aᵀ * A = 1 := by
    ext i j
    simp only [A, mul_apply, transpose_apply, of_apply, one_apply]
    rw [Equiv.sum_comp e.symm (fun l ↦ (if i = l then (1 : ℝ) else 0) * if j = l then 1 else 0)]
    simp
  have h := wish_rows 0 hS A hA
  simp only [ofLp_zero, mulVec_zero, toLp_zero] at h
  rw [wishart, wishart, ← h, Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  rw [Function.comp_apply, wish_stat_rows, hAA]
  ext a b
  simp [wishartStat, one_apply]

/-- Scaling: `t · W_m(n, Σ) = W_m(n, tΣ)` for `t ≥ 0`. -/
theorem wish_smul {S : Matrix c c ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (wishart r S).map (fun W ↦ t • W) = wishart r (t • S) := by
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (0 : EuclideanSpace ℝ (r × c)) hIS 0 (√t • (1 : Matrix (r × c) (r × c) ℝ))
  have hB : (√t • (1 : Matrix (r × c) (r × c) ℝ)) * ((1 : Matrix r r ℝ) ⊗ₖ S) *
      (√t • (1 : Matrix (r × c) (r × c) ℝ))ᵀ = (1 : Matrix r r ℝ) ⊗ₖ (t • S) := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt ht, kronecker_smul]
  simp only [ofLp_zero, mulVec_zero, toLp_zero, zero_add, hB] at h
  rw [wishart, wishart, ← h, Measure.map_map (by fun_prop) wish_measurable_stat,
    Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  ext a b
  simp only [Function.comp_apply, wishartStat, Matrix.smul_apply, of_apply,
    smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : √t * √t = t := Real.mul_self_sqrt ht
  linear_combination (-(y (i, a) * y (i, b))) * this

/-- Hansen, p. 329: "If `W ~ W₁(n, σ²)` then `W ~ σ²χ²ₙ`." -/
theorem wish_one [Nonempty r] {σ : ℝ} (hσ : 0 < σ) :
    (wishart r (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map (fun W ↦ W 0 0) =
      (chiSq (Fintype.card r)).map (fun x ↦ σ ^ 2 * x) := by
  have hK : (1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      σ ^ 2 • (1 : Matrix (r × Fin 1) (r × Fin 1) ℝ) := by
    rw [kronecker_smul, one_kronecker_one]
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ (r × Fin 1))
    (σ ^ 2 • (1 : Matrix (r × Fin 1) (r × Fin 1) ℝ))
  have hZ := gq_normSq (gq_standardise hσ (HasLaw.id (μ := ν)))
  rw [Fintype.card_prod, Fintype.card_fin, mul_one] at hZ
  rw [wishart, hK, Measure.map_map (by fun_prop) wish_measurable_stat, ← hZ.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, wishartStat, of_apply, norm_smul, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue]
  have hs : σ ^ 2 * ‖σ⁻¹‖ ^ 2 = 1 := by
    rw [norm_inv, Real.norm_of_nonneg hσ.le]; field_simp
  rw [← mul_assoc, hs, one_mul]
  simp [sq]

/-- The centring matrix `M = Iₙ − 11'/n`. -/
noncomputable def wishCentre (r : Type*) [Fintype r] [DecidableEq r] : Matrix r r ℝ :=
  1 - (Fintype.card r : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- The sample mean `Ȳ = n⁻¹ ∑ᵢ Yᵢ` of the rows. -/
noncomputable def wishMean {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) (a : c) : ℝ :=
  (Fintype.card r : ℝ)⁻¹ * ∑ i, y (i, a)

/-- The bias-corrected sample covariance `Σ̂ = (n − 1)⁻¹ ∑ᵢ (Yᵢ − Ȳ)(Yᵢ − Ȳ)'` (Hansen, p. 329). -/
noncomputable def wishSampleCov {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) :
    Matrix c c ℝ :=
  Matrix.of fun a b ↦ ((Fintype.card r : ℝ) - 1)⁻¹ *
    ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b)

/-- The mean of the stacked sample when every row has mean `μ`. -/
noncomputable def wishRowMean {r c : Type*} (μ : c → ℝ) : EuclideanSpace ℝ (r × c) :=
  toLp 2 fun p ↦ μ p.2

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
theorem wish_centre_apply (i j : r) :
    wishCentre r i j = (if i = j then 1 else 0) - (Fintype.card r : ℝ)⁻¹ := by
  simp [wishCentre, one_apply]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is symmetric. -/
theorem wish_centre_herm : (wishCentre r).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  simp only [wish_centre_apply, star_trivial]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The rows of the centring matrix sum to zero: `M1 = 0`. -/
theorem wish_centre_rowSum [Nonempty r] (i : r) : ∑ j, wishCentre r i j = 0 := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [wish_centre_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is idempotent. -/
theorem wish_centre_idem [Nonempty r] : wishCentre r * wishCentre r = wishCentre r := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i j
  simp only [mul_apply, wish_centre_apply, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- `tr M = n − 1`. -/
theorem wish_centre_trace [Nonempty r] : (wishCentre r).trace = Fintype.card r - 1 := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [trace, diag, wish_centre_apply, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

omit [DecidableEq r'] [Fintype r'] [DecidableEq c] [Fintype c] in
/-- `∑ᵢ (Yᵢₐ − Ȳₐ)(Yᵢ_b − Ȳ_b) = ∑ᵢⱼ Mᵢⱼ Yᵢₐ Yⱼ_b`. -/
theorem wish_centre_sum [Nonempty r] (y : EuclideanSpace ℝ (r × c)) (a b : c) :
    ∑ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
      ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b) := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : ∑ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
      ∑ i, y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * ((∑ i, y (i, a)) * ∑ j, y (j, b)) := by
    have hi : ∀ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
        y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * (y (i, a) * ∑ j, y (j, b)) := fun i ↦ by
      simp only [wish_centre_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have e2 : ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b) =
      ∑ i, y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * ((∑ i, y (i, a)) * ∑ j, y (j, b)) := by
    simp only [wishMean, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [e1, e2]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is symmetric, entrywise. -/
theorem wish_centre_symm (i j : r) : wishCentre r i j = wishCentre r j i := by
  simp only [wish_centre_apply]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The Helmert-type transformation behind Theorem 11.10: there are `n − 1` orthonormal rows
`A` (`AA' = I`), eigenvectors of the centring matrix `M` with eigenvalue `1`, that reproduce `M`
(`A'A = M`) and annihilate constants (`A1 = 0`). -/
theorem wish_centre_rows [Nonempty r] :
    ∃ A : Matrix (Fin (Fintype.card r - 1)) r ℝ,
      A * Aᵀ = 1 ∧ Aᵀ * A = wishCentre r ∧ ∀ k, ∑ i, A k i = 0 := by
  classical
  have hM := wish_centre_herm (r := r)
  have hMM := wish_centre_idem (r := r)
  set H := MatrixAlgebra.eigenH hM
  set lam := hM.eigenvalues
  have hHo := MatrixAlgebra.eigen_H_orthonormal hM
  have hspec : wishCentre r = H * diagonal lam * Hᵀ := (MatrixAlgebra.theorem_A_3 hM).1
  have h01 := MatrixAlgebra.idem_eigenvalues hM hMM
  have hMH : wishCentre r * H = H * diagonal lam := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hHo.1, Matrix.mul_one]
  have hcard : Fintype.card {k // lam k = 1} = Fintype.card r - 1 := by
    have h := MatrixAlgebra.idem_rank_eq_trace hM hMM
    have h1 : (Fintype.card {k // lam k = 1} : ℝ) = Fintype.card r - 1 := by
      rw [← h.2, h.1, wish_centre_trace]
    have hn : 1 ≤ Fintype.card r := Fintype.card_pos
    have : ((Fintype.card {k // lam k = 1} : ℕ) : ℝ) = ((Fintype.card r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, h1, Nat.cast_one]
    exact_mod_cast this
  set e : Fin (Fintype.card r - 1) ≃ {k // lam k = 1} := (Fintype.equivFinOfCardEq hcard).symm
  set A : Matrix (Fin (Fintype.card r - 1)) r ℝ := Matrix.of fun k i ↦ H i (e k).1
  refine ⟨A, ?_, ?_, ?_⟩
  · ext k k'
    have h := congrFun (congrFun hHo.1 (e k).1) (e k').1
    simp only [mul_apply, transpose_apply, one_apply] at h
    simp only [A, mul_apply, transpose_apply, of_apply, one_apply]
    refine h.trans ?_
    by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Subtype.val_injective.eq_iff, e.injective.eq_iff]
  · ext i j
    rw [hspec]
    simp only [A, mul_apply, transpose_apply, of_apply, diagonal, of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Equiv.sum_comp e (fun t ↦ H i t.1 * H j t.1),
      ← Finset.sum_subtype (Finset.univ.filter fun k ↦ lam k = 1) (p := fun k ↦ lam k = 1)
        (by simp) (fun k ↦ H i k * H j k), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases h01 k with h | h <;> simp [lam, h]
  · intro k
    have hcol : ∑ i, (wishCentre r * H) i (e k).1 = 0 := by
      simp only [mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hs : ∑ i, wishCentre r i j = 0 := by
        rw [← wish_centre_rowSum j]
        exact Finset.sum_congr rfl fun i _ ↦ wish_centre_symm i j
      rw [hs, zero_mul]
    rw [hMH] at hcol
    simpa [A, mul_apply, diagonal, (e k).2] using hcol

/-- **Hansen, Theorem 11.10** (p. 329): if `Y₁, …, Yₙ` are independent `N(μ, Σ)` vectors (the
stacked sample `N(1 ⊗ μ, Iₙ ⊗ Σ)`), then the bias-corrected sample covariance satisfies
`Σ̂ ~ W_m(n − 1, Σ/(n − 1))`. -/
theorem wish_sampleCov [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishSampleCov =
      wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S) := by
  obtain ⟨A, hAA, hAtA, hA1⟩ := wish_centre_rows (r := r)
  have hrow := wish_rows (wishRowMean μ) hS A hAA
  have hm : toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp (wishRowMean (r := r) μ)) = 0 := by
    ext ⟨k, a⟩
    rw [PiLp.toLp_apply, wish_kron_mulVec]
    simp only [wishRowMean, PiLp.toLp_apply, ← Finset.sum_mul, hA1, zero_mul, PiLp.zero_apply]
  rw [hm] at hrow
  have hfun : (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) =
      (fun W ↦ ((Fintype.card r : ℝ) - 1)⁻¹ • W) ∘ wishartStat ∘
        (fun y ↦ toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) := by
    funext y
    ext a b
    simp only [Function.comp_apply, wish_stat_rows, hAtA, wishSampleCov, Matrix.smul_apply,
      of_apply, smul_eq_mul, wish_centre_sum]
  have hn : (0 : ℝ) ≤ ((Fintype.card r : ℝ) - 1)⁻¹ := by
    have : (1 : ℝ) ≤ Fintype.card r := by exact_mod_cast Fintype.card_pos
    exact inv_nonneg.2 (by linarith)
  rw [hfun, ← Measure.map_map (by fun_prop) (wish_measurable_stat.comp (by fun_prop)),
    ← Measure.map_map wish_measurable_stat (by fun_prop), hrow]
  exact wish_smul hS hn

/-- **Hansen, Theorem 11.10**, random-variable form: if the stacked sample `Y` has law
`N(1 ⊗ μ, Iₙ ⊗ Σ)` then `Σ̂(Y) ~ W_m(n − 1, Σ/(n − 1))`. -/
theorem wish_hasLaw_sampleCov [Nonempty r] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (r × c)} (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef)
    (hY : HasLaw Y (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) P) :
    HasLaw (fun ω ↦ wishSampleCov (Y ω))
      (wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S)) P := by
  have hm : Measurable (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) := by
    unfold wishSampleCov wishMean
    fun_prop
  have h : HasLaw wishSampleCov
      (wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S))
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) :=
    ⟨hm.aemeasurable, wish_sampleCov μ hS⟩
  exact h.comp hY

omit [Fintype r'] [DecidableEq r'] in
/-- `Σ̂ = (n − 1)⁻¹ (AY)'(AY)` for rows `A` with `A'A = M`. -/
theorem wish_sampleCov_eq [Nonempty r] {T : Type*} [Fintype T] (A : Matrix T r ℝ)
    (hAtA : Aᵀ * A = wishCentre r) (y : EuclideanSpace ℝ (r × c)) :
    wishSampleCov y = ((Fintype.card r : ℝ) - 1)⁻¹ •
      wishartStat (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) := by
  ext a b
  simp only [wish_stat_rows, hAtA, wishSampleCov, Matrix.smul_apply, of_apply, smul_eq_mul,
    wish_centre_sum]

/-- In the normal sample, the row mean `Ȳ` is independent of `(A ⊗ I)Y` for any rows `A`
annihilating constants (`A1 = 0`). -/
theorem wish_mean_indep_rows (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) {T : Type*}
    [Finite T] (A : Matrix T r ℝ) (hA1 : ∀ k, ∑ i, A k i = 0) :
    IndepFun (fun y : EuclideanSpace ℝ (r × c) ↦ fun a ↦ wishMean y a)
      (fun y ↦ fun p : T × c ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  have := Fintype.ofFinite T
  set ν := multivariateGaussian (wishRowMean (r := r) μ) ((1 : Matrix r r ℝ) ⊗ₖ S)
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × c) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set ℓ : EuclideanSpace ℝ (r × c) →ₗ[ℝ] (c → ℝ) × (T × c → ℝ) :=
    { toFun := fun y ↦ (fun a ↦ wishMean y a, fun p ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)
      map_add' := fun y z ↦ by
        ext a <;> simp [wishMean, mulVec_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun t y ↦ by
        ext a <;> simp [wishMean, mulVec_smul, Finset.mul_sum, mul_left_comm] }
  have hpair : HasGaussianLaw (fun y ↦ (fun a ↦ wishMean y a,
      fun p : T × c ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)) ν :=
    hid.map (LinearMap.toContinuousLinearMap ℓ)
  refine HasGaussianLaw.indepFun_of_covariance_eval (X := fun a y ↦ wishMean y a)
    (Y := fun p y ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p) hpair ?_
  rintro a ⟨k, b⟩
  have hco : ∀ p, MemLp (fun y : EuclideanSpace ℝ (r × c) ↦ y p) 2 ν := fun p ↦
    (hid.map (EuclideanSpace.proj p)).memLp_two
  have e1 : (fun y : EuclideanSpace ℝ (r × c) ↦ wishMean y a) =
      fun y ↦ ∑ i, (Fintype.card r : ℝ)⁻¹ * y (i, a) := by
    funext y; simp [wishMean, Finset.mul_sum]
  set Ak : r → ℝ := fun j ↦ A k j with hAk
  have e2 : (fun y : EuclideanSpace ℝ (r × c) ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) (k, b)) =
      fun y ↦ ∑ j, Ak j * y (j, b) := by
    funext y; exact wish_kron_mulVec A y k b
  rw [e1, e2, covariance_fun_sum_fun_sum (fun i ↦ (hco (i, a)).const_mul _)
    (fun j ↦ (hco (j, b)).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hc : ∀ p q, cov[fun x : EuclideanSpace ℝ (r × c) ↦ x p, fun x ↦ x q; ν] =
      ((1 : Matrix r r ℝ) ⊗ₖ S) p q := fun p q ↦ covariance_eval_multivariateGaussian hIS p q
  simp only [hc, kronecker_apply, one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h0 : ∑ i, Ak i = 0 := hA1 k
  rw [← Finset.mul_sum, ← Finset.sum_mul, h0, zero_mul, mul_zero]

/-- **Hansen, proof of Theorem 11.12** (p. 330): in the normal sample the sample mean `Ȳ` is
independent of the sample covariance `Σ̂`. -/
theorem wish_mean_indep [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    IndepFun (fun y : EuclideanSpace ℝ (r × c) ↦ fun a ↦ wishMean y a) wishSampleCov
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  obtain ⟨A, -, hAtA, hA1⟩ := wish_centre_rows (r := r)
  have h := (wish_mean_indep_rows μ hS A hA1).comp (φ := id)
    (ψ := fun v ↦ ((Fintype.card r : ℝ) - 1)⁻¹ • wishartStat (toLp 2 v)) measurable_id
    (by unfold wishartStat; fun_prop)
  refine h.congr (ae_of_all _ fun y ↦ rfl) (ae_of_all _ fun y ↦ ?_)
  exact (wish_sampleCov_eq A hAtA y).symm

/-- In the normal sample with `m = 1`, `Ȳ ~ N(μ, σ²/n)`. -/
theorem wish_mean_law_one [Nonempty r] (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0)
      (gaussianReal μ0 (σ ^ 2 / Fintype.card r).toNNReal)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  set ν := multivariateGaussian (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
    ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef :=
    PosSemidef.one.kronecker (PosSemidef.one.smul (by positivity))
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × Fin 1) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set L0 : EuclideanSpace ℝ (r × Fin 1) →L[ℝ] ℝ :=
    ∑ i, (Fintype.card r : ℝ)⁻¹ • EuclideanSpace.proj (i, (0 : Fin 1))
  have hL0 : ∀ y, L0 y = wishMean y 0 := fun y ↦ by
    simp [L0, wishMean, Finset.mul_sum]
  have hG : HasGaussianLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0) ν := by
    have h := hid.map L0
    convert h using 1
    funext y
    exact (hL0 y).symm
  have hco : ∀ p, MemLp (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ y p) 2 ν := fun p ↦
    (hid.map (EuclideanSpace.proj p)).memLp_two
  have hc : ∀ p q, cov[fun x : EuclideanSpace ℝ (r × Fin 1) ↦ x p, fun x ↦ x q; ν] =
      ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) p q :=
    fun p q ↦ covariance_eval_multivariateGaussian hIS p q
  have e1 : (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0) =
      fun y ↦ ∑ i, (Fintype.card r : ℝ)⁻¹ * y (i, 0) := by
    funext y; simp [wishMean, Finset.mul_sum]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  congr 1
  · have h1 : ∫ y, wishMean y 0 ∂ν = L0 (∫ y, y ∂ν) := by
      rw [← L0.integral_comp_comm (φ := fun y ↦ y) hid.integrable]
      simp only [hL0]
    rw [h1, integral_id_multivariateGaussian, hL0]
    simp only [wishMean, wishRowMean, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  · rw [← covariance_self hG.aemeasurable, e1,
      covariance_fun_sum_fun_sum (fun i ↦ (hco (i, 0)).const_mul _)
        (fun j ↦ (hco (j, 0)).const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [hc, kronecker_apply, one_apply, Matrix.smul_apply, ite_true, smul_eq_mul,
      mul_one, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    field_simp

/-- In the normal sample with `m = 1` and `n ≥ 2`, `(n − 1)s²/σ² ~ χ²_{n−1}`, `s² = Σ̂₀₀`
(Theorem 11.10 with `W₁(n − 1, σ²/(n − 1)) = (σ²/(n − 1))χ²_{n−1}`). -/
theorem wish_sampleVar_one (hn : 2 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦
        ((Fintype.card r : ℝ) - 1) / σ ^ 2 * wishSampleCov y 0 0)
      (chiSq (Fintype.card r - 1))
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  have : Nonempty r := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Fin (Fintype.card r - 1)) := ⟨⟨0, by omega⟩⟩
  have hn1 : (0 : ℝ) < (Fintype.card r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
    linarith
  set σ' := σ / √((Fintype.card r : ℝ) - 1)
  have hσ' : 0 < σ' := div_pos hσ (Real.sqrt_pos.2 hn1)
  have hσ'2 : σ' ^ 2 = σ ^ 2 / ((Fintype.card r : ℝ) - 1) := by
    rw [div_pow, Real.sq_sqrt hn1.le]
  have hS : ((Fintype.card r : ℝ) - 1)⁻¹ • (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      σ' ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_smul, hσ'2, inv_mul_eq_div]
  have h1 := wish_hasLaw_sampleCov (fun _ : Fin 1 ↦ μ0)
    (PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ σ ^ 2)) (HasLaw.id (μ := multivariateGaussian
      (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
      ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))))
  rw [hS] at h1
  have h2 := HasLaw.comp ⟨(by fun_prop : Measurable fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ W 0 0)
    |>.aemeasurable, wish_one hσ'⟩ h1
  rw [Fintype.card_fin] at h2
  have h3 : ((chiSq (Fintype.card r - 1)).map fun x ↦ σ' ^ 2 * x).map
      (fun x ↦ ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x) = chiSq (Fintype.card r - 1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x ↦ ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x) ∘ fun x ↦ σ' ^ 2 * x) = id := by
      funext x
      simp only [Function.comp_apply, id, hσ'2, ← mul_assoc]
      field_simp
    rw [hid, Measure.map_id]
  exact HasLaw.comp ⟨(by fun_prop : Measurable fun x : ℝ ↦
    ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x).aemeasurable, h3⟩ h2

/-- Hotelling's statistic `T² = n(Ȳ − μ)'Σ̂⁻¹(Ȳ − μ)` (Hansen, p. 329). -/
noncomputable def wishHotelling {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (μ : c → ℝ) (y : EuclideanSpace ℝ (r × c)) : ℝ :=
  Fintype.card r * ((fun a ↦ wishMean y a - μ a) ⬝ᵥ
    ((wishSampleCov y)⁻¹ *ᵥ fun a ↦ wishMean y a - μ a))

omit [DecidableEq r] in
/-- For `m = 1`, `T² = n(Ȳ − μ)²/s²` with `s² = Σ̂₀₀`. -/
theorem wish_hotelling_fin_one (μ : Fin 1 → ℝ) (y : EuclideanSpace ℝ (r × Fin 1)) :
    wishHotelling μ y = Fintype.card r * (wishMean y 0 - μ 0) ^ 2 / wishSampleCov y 0 0 := by
  rw [wishHotelling, inv_def, det_unique, adjugate_fin_one]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.default_eq_zero, Fin.isValue,
    Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']
  ring

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `s² ≥ 0`. -/
theorem wish_sampleCov_nonneg (hn : 2 ≤ Fintype.card r) (y : EuclideanSpace ℝ (r × c)) (a : c) :
    0 ≤ wishSampleCov y a a := by
  have : (2 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
  simp only [wishSampleCov, of_apply]
  exact mul_nonneg (inv_nonneg.2 (by linarith)) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- **Hansen, Theorem 11.12** (p. 330) for `m = 1`, with the correct scaling: if `Y₁, …, Yₙ` are
independent `N(μ, σ²)`, `n ≥ 2`, then Hotelling's `T² = n(Ȳ − μ)²/s² ~ F(1, n − 1)`, which is
`m(n − 1)/(n − m) · F(m, n − m)` at `m = 1`. -/
theorem wish_hotelling_one (hn : 2 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0) (fDist 1 (Fintype.card r - 1))
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  have : Nonempty r := Fintype.card_pos_iff.1 (by omega)
  set ν := multivariateGaussian (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
    ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  set n : ℝ := (Fintype.card r : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  -- `Z = √n(Ȳ − μ)/σ ~ N(0, 1)`
  have hZ : HasLaw (fun y ↦ √n / σ * (wishMean y 0 - μ0)) (gaussianReal 0 1) ν := by
    have h := gaussianReal_const_mul (gaussianReal_sub_const (wish_mean_law_one (r := r) μ0 hσ)
      μ0) (√n / σ)
    have e : gaussianReal (√n / σ * (μ0 - μ0))
        (NNReal.mk ((√n / σ) ^ 2) (sq_nonneg _) * (σ ^ 2 / (Fintype.card r : ℝ)).toNNReal) =
        gaussianReal 0 1 := by
      congr 1
      · ring
      · ext
        simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', div_pow,
          Real.sq_sqrt hnpos.le]
        rw [max_eq_left (by positivity)]
        simp only [n]
        field_simp
    rwa [e] at h
  -- `V = (n − 1)s²/σ² ~ χ²_{n−1}`
  have hV := wish_sampleVar_one hn μ0 hσ
  -- independence
  have hZV : IndepFun (fun y ↦ √n / σ * (wishMean y 0 - μ0))
      (fun y ↦ (n - 1) / σ ^ 2 * wishSampleCov y 0 0) ν :=
    (wish_mean_indep (fun _ : Fin 1 ↦ μ0) (PosSemidef.one.smul (by positivity))).comp
      (φ := fun v ↦ √n / σ * (v 0 - μ0)) (ψ := fun W ↦ (n - 1) / σ ^ 2 * W 0 0)
      (by fun_prop) (by fun_prop)
  have hT := tf_hasLaw_studentT hZ hV hZV
  have hT2 := HasLaw.comp ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable,
    tf_studentT_sq (Fintype.card r - 1)⟩ hT
  refine hT2.congr (ae_of_all _ fun y ↦ ?_)
  have hs := wish_sampleCov_nonneg hn y 0
  have hcast : ((Fintype.card r - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Function.comp_apply, wish_hotelling_fin_one, hcast]
  rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt hnpos.le]
  change n * _ / _ = _
  simp only [n] at *
  rcases hs.lt_or_eq with hs | hs
  · field_simp
  · rw [← hs]; simp

/-- **Hansen, Theorem 11.12, printed scaling refuted**: Hansen prints
`T² ~ m/((n − m)(n − 1)) F(m, n − m)`. At `m = 1` and `n ≥ 3` that is `(n − 1)⁻² F(1, n − 1)`,
which is not the law of `T²` (`wish_hotelling_one`: `T² ~ F(1, n − 1)`, the correct
`m(n − 1)/(n − m) F(m, n − m)`). -/
theorem wish_hotelling_printed_false (hn : 3 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0)
      ((fDist 1 (Fintype.card r - 1)).map fun x ↦
        1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1)) * x)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  intro h
  have h' := wish_hotelling_one (r := r) (by omega) μ0 hσ
  set F := fDist 1 (Fintype.card r - 1)
  have hF : IsProbabilityMeasure F := tf_fDist_isProbabilityMeasure one_pos (by omega)
  have hn3 : (3 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
  set c := 1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1))
  have hn1 : (0 : ℝ) < (Fintype.card r : ℝ) - 1 := by linarith
  have hc : 0 < c := div_pos one_pos (mul_pos hn1 hn1)
  have hc1 : 1 < 1 / c := by
    simp only [c, one_div_one_div]; nlinarith
  have heq : F = F.map fun x ↦ c * x := h'.map_eq.symm.trans h.map_eq
  have hlt := cv_fDist_cdf_lt one_pos (by omega : 0 < Fintype.card r - 1)
    (by linarith : (0 : ℝ) < 1 / c) hc1
  rw [cdf_eq_real, cdf_eq_real] at hlt
  have hpre : (fun x ↦ c * x) ⁻¹' Set.Iic 1 = Set.Iic (1 / c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hc]
    rw [mul_comm]
  have h1 : F.real (Set.Iic 1) = F.real (Set.Iic (1 / c)) := by
    conv_lhs => rw [heq]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre]
  linarith

/-- The printed and the correct scalings of Theorem 11.12 differ by the factor `(n − 1)²`, so
they agree only when `n = 2`: `m/((n − m)(n − 1)) ≠ m(n − 1)/(n − m)` for `1 ≤ m < n`, `n ≥ 3`. -/
theorem wish_hotelling_constants {n m : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hn : 3 ≤ n) :
    m / ((n - m) * (n - 1)) ≠ m * (n - 1) / (n - m) := by
  intro h
  have h1 : 0 < n - m := by linarith
  have h2 : 0 < n - 1 := by linarith
  field_simp at h
  nlinarith

/-- **Hansen, Definition 11.2, as printed is false**: Hansen defines `W_m(n, Σ)` as the law of
`Y'Y` for `Y ~ N(μ, Iₙ ⊗ Σ)` with a general mean `μ`; but with a nonzero mean `Y'Y` is a
noncentral Wishart variable. For `n = m = 1`, `Σ = 1`, `μ = 1`, `Y² ` does not have the law
`W₁(1, 1) = χ²₁` that Hansen's remark `W₁(n, σ²) = σ²χ²ₙ` requires: `E[Y²] = 2 ≠ 1`. The definition
needs `μ = 0` (`wishart`). -/
theorem wish_def_printed_false : ¬ HasLaw (fun y : ℝ ↦ y ^ 2) (chiSq 1) (gaussianReal 1 1) := by
  intro h
  have hm := (chisq_mean_variance one_pos).1
  have h1 : ∫ y, y ^ 2 ∂(gaussianReal 1 1) = ∫ x, x ∂(chiSq 1) := h.integral_eq
  rw [hm, Nat.cast_one] at h1
  have hv : Var[id; gaussianReal 1 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simp only [Pi.pow_apply, id] at hv
  rw [integral_id_gaussianReal, h1] at hv
  norm_num at hv

end Econometrics.SamplingDistributions
