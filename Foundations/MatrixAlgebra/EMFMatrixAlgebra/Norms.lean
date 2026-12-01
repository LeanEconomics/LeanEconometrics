/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Rayleigh
import EMFMatrixAlgebra.MoorePenrose
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Vector and matrix norms

Hansen (2022), §§A.22–A.23, pp. 976–978.

* The Euclidean norm `‖a‖ = (a'a)^{1/2}` (`vnorm`) is a norm (`norms_vnorm_norm_axioms`); the
  `p`-norms, the 1-norm and the sup-norm all equal `|a|` for `m = 1` (`norms_scalar_case`).
* The Frobenius norm `‖A‖_F = ‖vec A‖ = (tr A'A)^{1/2}` (`fnorm`, `norms_fnorm_eq`); for
  symmetric `A`, `‖A‖_F = (∑ λ²)^{1/2}` (`eq_A_16`); `‖ab'‖_F = ‖a‖‖b‖` and `‖aa'‖_F = ‖a‖²`
  (`eq_A_17`).
* The spectral norm `‖A‖ = λ_max(A'A)^{1/2}` (`snorm`): it is the norm induced by the Euclidean
  norm, `‖A‖ = max_{x'x=1} ‖Ax‖` (`norms_snorm_induced`); `‖Ax‖ ≤ ‖A‖‖x‖`
  (`norms_snorm_consistent`); the triangle inequality and sub-multiplicativity
  (`norms_snorm_add_le`, `norms_snorm_mul_le`); `‖A‖ ≤ ‖A‖_F` (`eq_A_18`) and
  `‖A‖_F ≤ √r ‖A‖` with `r = rank A` (`eq_A_19`); `‖ab'‖ = ‖a‖‖b‖ = ‖ab'‖_F` for rank one
  (`norms_snorm_vecMulVec`); for symmetric `A`, `‖A‖ = max|λⱼ|`, and `‖A'A‖ = ‖A‖²`
  (`norms_snorm_symmetric`).
* Singular values (§A.12): `σⱼ = λⱼ(A'A)^{1/2} ≥ 0`, the number of nonzero ones is `rank A`
  (`norms_singular_values`), the nonzero ones of `A` and `A'` agree with multiplicity
  (`norms_singular_values_transpose`), and for `A ≥ 0` they are the eigenvalues
  (`norms_singular_values_psd`).

The spectral norm is defined for `k ≥ 1` columns (for `k = 0` it is `0`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Hansen, §A.22, p. 977: the Euclidean norm `‖a‖ = (a'a)^{1/2}`. -/
noncomputable def vnorm {n : Type*} [Fintype n] (a : n → ℝ) : ℝ := Real.sqrt (a ⬝ᵥ a)

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
theorem norms_vnorm_eq {n : Type*} [Fintype n] (a : n → ℝ) :
    vnorm a = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ n)‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `‖a‖² = a'a` and `‖a‖ ≥ 0`. -/
theorem norms_vnorm_sq {n : Type*} [Fintype n] (a : n → ℝ) :
    vnorm a ^ 2 = a ⬝ᵥ a ∧ 0 ≤ vnorm a :=
  ⟨Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)), Real.sqrt_nonneg _⟩

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- Hansen, §A.22, p. 976: the Euclidean norm is a norm: `‖ca‖ = |c|‖a‖`, the triangle inequality
`‖a + b‖ ≤ ‖a‖ + ‖b‖`, and `‖a‖ = 0 ⇒ a = 0`. -/
theorem norms_vnorm_norm_axioms {n : Type*} [Fintype n] (c : ℝ) (a b : n → ℝ) :
    vnorm (c • a) = |c| * vnorm a ∧ vnorm (a + b) ≤ vnorm a + vnorm b ∧
      (vnorm a = 0 → a = 0) := by
  simp only [norms_vnorm_eq]
  refine ⟨by rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs], ?_, fun h => ?_⟩
  · rw [WithLp.toLp_add]
    exact norm_add_le _ _
  · have := norm_eq_zero.mp h
    exact (WithLp.toLp_eq_zero 2).mp this

/-- Hansen, §A.22, p. 977: for `m = 1` the `p`-norms (`p ≥ 1`), the 1-norm, the Euclidean norm and
the sup-norm all coincide with `|a|`. -/
theorem norms_scalar_case (a : Fin 1 → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    (∑ i, |a i| ^ p) ^ (1 / p) = |a 0| ∧ ∑ i, |a i| = |a 0| ∧ vnorm a = |a 0| ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i => |a i|) = |a 0| := by
  refine ⟨?_, by simp, ?_, by simp⟩
  · rw [Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by linarith),
      Real.rpow_one]
  · rw [vnorm, dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]

omit [DecidableEq k] in
/-- `vec A` has squared length `∑ᵢⱼ aᵢⱼ²`. -/
theorem norms_vec_dot (A : Matrix m k ℝ) : vec A ⬝ᵥ vec A = ∑ i, ∑ j, A i j ^ 2 := by
  rw [vec_dotProduct_vec]
  simp only [trace, diag, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- Hansen, §A.23, p. 977: the Frobenius norm `‖A‖_F = (∑ᵢⱼ aᵢⱼ²)^{1/2}`. -/
noncomputable def fnorm (A : Matrix m k ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

omit [DecidableEq k] in
/-- Hansen, §A.23, p. 977: `‖A‖_F = ‖vec(A)‖ = (tr(A'A))^{1/2}`. -/
theorem norms_fnorm_eq (A : Matrix m k ℝ) :
    fnorm A = vnorm (vec A) ∧ fnorm A = Real.sqrt (Aᵀ * A).trace := by
  refine ⟨by rw [fnorm, vnorm, norms_vec_dot], ?_⟩
  rw [fnorm, ← norms_vec_dot, vec_dotProduct_vec]

/-- Hansen, (A.16), p. 977: for real symmetric `A`, `‖A‖_F = (∑ λ²)^{1/2}`. -/
theorem eq_A_16 {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    fnorm A = Real.sqrt (∑ i, hA.eigenvalues i ^ 2) := by
  rw [(norms_fnorm_eq A).2]
  congr 1
  have hsymm : Aᵀ = A := (loewner_isHermitian_iff A).mp hA
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hA
  have hAe := (theorem_A_3 hA).1
  calc (Aᵀ * A).trace = (A * A).trace := by rw [hsymm]
    _ = (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ *
          (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ)).trace := by rw [← hAe]
    _ = (eigenH hA * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) *
          (eigenH hA)ᵀ).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (eigenH hA)ᵀ (eigenH hA), h₁, Matrix.one_mul]
    _ = (diagonal hA.eigenvalues * diagonal hA.eigenvalues *
          ((eigenH hA)ᵀ * eigenH hA)).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ i, hA.eigenvalues i ^ 2 := by
        rw [h₁, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
        simp only [sq]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `‖uv'‖_F = ‖u‖‖v‖` for vectors of any lengths. -/
theorem norms_fnorm_vecMulVec {p q : Type*} [Fintype p] [Fintype q] (u : p → ℝ) (v : q → ℝ) :
    fnorm (vecMulVec u v) = vnorm u * vnorm v := by
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  rw [fnorm, vnorm, vnorm, ← Real.sqrt_mul hu]
  congr 1
  rw [dotProduct, dotProduct, Finset.sum_mul_sum]
  simp only [vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq k] in
/-- Hansen, (A.17), p. 977: `‖ab'‖_F = ‖a‖‖b‖`, and in particular `‖aa'‖_F = ‖a‖²`. -/
theorem eq_A_17 (a : m → ℝ) (b : k → ℝ) (c : m → ℝ) :
    fnorm (vecMulVec a b) = vnorm a * vnorm b ∧ fnorm (vecMulVec c c) = vnorm c ^ 2 :=
  ⟨norms_fnorm_vecMulVec a b, by rw [norms_fnorm_vecMulVec, sq]⟩

/-! ### The spectral norm -/

/-- Hansen, §A.23, p. 977: the spectral norm `‖A‖ = λ_max(A'A)^{1/2}` (for `k ≥ 1` columns). -/
noncomputable def snorm (A : Matrix m k ℝ) : ℝ :=
  if h : 0 < Fintype.card k then Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, h⟩) else 0

/-- The spectral norm for `k ≥ 1` columns. -/
theorem norms_snorm_def (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    snorm A = Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩) := by
  simp [snorm, hk]

/-- The spectral norm is `0` when there are no columns. -/
theorem norms_snorm_of_card (A : Matrix m k ℝ) (hk : ¬ 0 < Fintype.card k) : snorm A = 0 := by
  simp [snorm, hk]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `x'A'Ax = ‖Ax‖²`. -/
theorem norms_gram_quad [Fintype m] [Fintype k] (A : Matrix m k ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = vnorm (A *ᵥ x) ^ 2 := by
  rw [(norms_vnorm_sq _).1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, dotProduct_comm]

/-- Hansen, §A.23, p. 978: the spectral norm is the norm induced by the Euclidean norm,
`‖A‖ = max_{x'x=1} ‖Ax‖`, and `‖A‖² = λ_max(A'A)`. -/
theorem norms_snorm_induced (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = vnorm (A *ᵥ x)} (snorm A) ∧
      snorm A ^ 2 = (mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩ := by
  obtain ⟨⟨⟨x0, hx0, hq0⟩, hub⟩, -, -, -⟩ := extrema_rayleigh_max (mp_gram_isHermitian A) hk
  have hs : snorm A = Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩) := by
    rw [norms_snorm_def A hk]
  have hnn : 0 ≤ (mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩ := by
    rw [hq0, norms_gram_quad]; positivity
  refine ⟨⟨⟨x0, hx0, ?_⟩, ?_⟩, by rw [hs, Real.sq_sqrt hnn]⟩
  · rw [hs, hq0, norms_gram_quad, Real.sqrt_sq (norms_vnorm_sq _).2]
  · rintro q ⟨x, hx, rfl⟩
    rw [hs, ← Real.sqrt_sq (norms_vnorm_sq (A *ᵥ x)).2]
    exact Real.sqrt_le_sqrt (by rw [← norms_gram_quad]; exact hub ⟨x, hx, rfl⟩)

/-- Hansen, §A.23, p. 978, consistency: `‖Ax‖ ≤ ‖A‖‖x‖`. -/
theorem norms_snorm_consistent (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) (x : k → ℝ) :
    vnorm (A *ᵥ x) ≤ snorm A * vnorm x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vnorm]
  · have hpos : 0 < vnorm x := Real.sqrt_pos.mpr (extrema_dot_self_pos hx)
    set u := (vnorm x)⁻¹ • x with hu
    have hu1 : u ⬝ᵥ u = 1 := by
      rw [hu, smul_dotProduct, dotProduct_smul, smul_smul, ← (norms_vnorm_sq x).1, smul_eq_mul]
      field_simp
    have h := (norms_snorm_induced A hk).1.2 ⟨u, hu1, rfl⟩
    have hAu : vnorm (A *ᵥ u) = (vnorm x)⁻¹ * vnorm (A *ᵥ x) := by
      rw [hu, mulVec_smul, (norms_vnorm_norm_axioms _ _ 0).1, abs_of_pos (inv_pos.mpr hpos)]
    rw [hAu, inv_mul_le_iff₀ hpos] at h
    linarith

/-- Hansen, §A.23, p. 978: the spectral norm satisfies the triangle inequality. -/
theorem norms_snorm_add_le (A B : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    snorm (A + B) ≤ snorm A + snorm B := by
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A + B) hk).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  rw [hq, add_mulVec]
  calc vnorm (A *ᵥ x + B *ᵥ x) ≤ vnorm (A *ᵥ x) + vnorm (B *ᵥ x) :=
        (norms_vnorm_norm_axioms 1 _ _).2.1
    _ ≤ snorm A * vnorm x + snorm B * vnorm x :=
        add_le_add (norms_snorm_consistent A hk x) (norms_snorm_consistent B hk x)
    _ = snorm A + snorm B := by rw [hx1, mul_one, mul_one]

/-- Hansen, §A.23, p. 978: the spectral norm is sub-multiplicative, `‖AB‖ ≤ ‖A‖‖B‖`. -/
theorem norms_snorm_mul_le {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix m k ℝ)
    (B : Matrix k p ℝ) (hk : 0 < Fintype.card k) (hp : 0 < Fintype.card p) :
    snorm (A * B) ≤ snorm A * snorm B := by
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A * B) hp).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  have hA0 : 0 ≤ snorm A := by
    rw [norms_snorm_def A hk]; exact Real.sqrt_nonneg _
  rw [hq, ← mulVec_mulVec]
  calc vnorm (A *ᵥ (B *ᵥ x)) ≤ snorm A * vnorm (B *ᵥ x) := norms_snorm_consistent A hk _
    _ ≤ snorm A * (snorm B * vnorm x) :=
        mul_le_mul_of_nonneg_left (norms_snorm_consistent B hp x) hA0
    _ = snorm A * snorm B := by rw [hx1, mul_one]

/-- The eigenvalues of `A'A` are nonnegative, and `tr(A'A)` is their sum. -/
theorem norms_gram_eigen (A : Matrix m k ℝ) :
    (∀ i, 0 ≤ (mp_gram_isHermitian A).eigenvalues i) ∧
      (Aᵀ * A).trace = ∑ i, (mp_gram_isHermitian A).eigenvalues i := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    rw [(eigen_eigenvalues_eigenIdx _ j).1, ← eigen_eigenVec_quad, norms_gram_quad]
    positivity
  · rw [(mp_gram_isHermitian A).trace_eq_sum_eigenvalues]
    simp

/-- Hansen, (A.18), p. 978: `‖A‖ ≤ ‖A‖_F`. -/
theorem eq_A_18 (A : Matrix m k ℝ) : snorm A ≤ fnorm A := by
  by_cases hk : 0 < Fintype.card k
  · obtain ⟨hnn, htr⟩ := norms_gram_eigen A
    rw [(norms_fnorm_eq A).2, norms_snorm_def A hk, htr]
    apply Real.sqrt_le_sqrt
    rw [← (eigen_eigenvalues_eigenIdx (mp_gram_isHermitian A) ⟨0, hk⟩).1]
    exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _)
  · rw [norms_snorm_of_card A hk]
    exact Real.sqrt_nonneg _

/-- Hansen, (A.19), p. 978: for `A` of rank `r`, `‖A‖_F ≤ √r ‖A‖`. -/
theorem eq_A_19 (A : Matrix m k ℝ) : fnorm A ≤ Real.sqrt A.rank * snorm A := by
  by_cases hk : 0 < Fintype.card k
  · have hG := mp_gram_isHermitian A
    obtain ⟨hnn, htr⟩ := norms_gram_eigen A
    have hle : ∀ i, hG.eigenvalues i ≤ hG.eigenvalues₀ ⟨0, hk⟩ :=
      fun i => (extrema_eigenvalues_le hG hk i).2
    have hrank : A.rank = (Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0)).card := by
      rw [← rank_transpose_mul_self, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsum : ∑ i, hG.eigenvalues i ≤ A.rank * hG.eigenvalues₀ ⟨0, hk⟩ := by
      rw [← Finset.sum_filter_ne_zero, hrank, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => hle i
    rw [(norms_fnorm_eq A).2, norms_snorm_def A hk, htr, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hsum
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    simp [fnorm, snorm]

/-- Hansen, §A.23, p. 978: for rank one the two norms agree, `‖ab'‖ = ‖a‖‖b‖ = ‖ab'‖_F`. -/
theorem norms_snorm_vecMulVec (a : m → ℝ) (b : k → ℝ) (hk : 0 < Fintype.card k) :
    snorm (vecMulVec a b) = vnorm a * vnorm b := by
  refine le_antisymm ((eq_A_18 _).trans (eq_A_17 a b a).1.le) ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [vnorm, snorm, hk]
  · have hpos : 0 < vnorm b := Real.sqrt_pos.mpr (extrema_dot_self_pos hb)
    have h := norms_snorm_consistent (vecMulVec a b) hk b
    rw [vecMulVec_mulVec] at h
    have e : vnorm (MulOpposite.op (b ⬝ᵥ b) • a) = vnorm b ^ 2 * vnorm a := by
      rw [show (MulOpposite.op (b ⬝ᵥ b) • a) = (b ⬝ᵥ b) • a by ext; simp [mul_comm],
        (norms_vnorm_norm_axioms _ _ 0).1, ← (norms_vnorm_sq b).1,
        abs_of_nonneg (sq_nonneg _)]
    rw [e] at h
    nlinarith [(norms_vnorm_sq a).2]

/-! ### Singular values (§A.12) -/

/-- Hansen, §A.12, p. 966: the singular values `σⱼ = λⱼ(A'A)^{1/2}` are real and nonnegative,
and their number of nonzero ones is `rank A`. -/
theorem norms_singular_values (A : Matrix m k ℝ) :
    (∀ j, 0 ≤ Real.sqrt ((mp_gram_isHermitian A).eigenvalues j)) ∧
      Fintype.card {j // Real.sqrt ((mp_gram_isHermitian A).eigenvalues j) ≠ 0} = A.rank := by
  refine ⟨fun j => Real.sqrt_nonneg _, ?_⟩
  rw [← rank_transpose_mul_self, (mp_gram_isHermitian A).rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
    rw [Ne, Real.sqrt_eq_zero ((norms_gram_eigen A).1 j)])

omit [DecidableEq k] in
/-- Hansen, §A.12, p. 966: the nonzero singular values of `A` and `A'` are the same: for `μ ≠ 0`
the multiplicities of `μ` as an eigenvalue of `A'A` and of `AA'` agree. -/
theorem norms_singular_values_transpose [DecidableEq m] [DecidableEq k] (A : Matrix m k ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) :
    (Aᵀ * A).charpoly.roots.count μ = (A * Aᵀ).charpoly.roots.count μ :=
  theorem_A_2_4 Aᵀ A μ hμ

/-- Hansen, §A.12, p. 966: for `A ≥ 0` the singular values are the eigenvalues: the multisets
`{λᵢ(A'A)^{1/2}}` and `{λᵢ(A)}` agree. -/
theorem norms_singular_values_psd {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    Finset.univ.val.map (fun i => Real.sqrt ((mp_gram_isHermitian A).eigenvalues i)) =
      Finset.univ.val.map hA.isHermitian.eigenvalues := by
  have hAh := hA.isHermitian
  have hsymm : Aᵀ = A := (loewner_isHermitian_iff A).mp hAh
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hAh
  have hr : ∀ f : k → ℝ, (∏ i, (Polynomial.X - Polynomial.C (f i))).roots =
      Finset.univ.val.map f := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (f i)) =
        (Finset.univ.val.map f).map (fun a => Polynomial.X - Polynomial.C a) := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have h1 : (Aᵀ * A).charpoly = ∏ i, (Polynomial.X -
      Polynomial.C ((mp_gram_isHermitian A).eigenvalues i)) := by
    simpa using (mp_gram_isHermitian A).charpoly_eq
  have h2 : (Aᵀ * A).charpoly = ∏ i, (Polynomial.X -
      Polynomial.C (hAh.eigenvalues i ^ 2)) := by
    have hAe := (theorem_A_3 hAh).1
    have e : Aᵀ * A = eigenH hAh * (diagonal hAh.eigenvalues * diagonal hAh.eigenvalues *
        (eigenH hAh)ᵀ) := by
      calc Aᵀ * A = A * A := by rw [hsymm]
        _ = eigenH hAh * diagonal hAh.eigenvalues * (eigenH hAh)ᵀ *
            (eigenH hAh * diagonal hAh.eigenvalues * (eigenH hAh)ᵀ) := by rw [← hAe]
        _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (eigenH hAh)ᵀ (eigenH hAh), h₁, Matrix.one_mul]
    rw [e, charpoly_mul_comm, Matrix.mul_assoc, h₁, Matrix.mul_one, diagonal_mul_diagonal,
      charpoly_diagonal]
    simp only [sq]
  have hroots := congrArg Polynomial.roots (h1.symm.trans h2)
  rw [hr, hr] at hroots
  have e : Finset.univ.val.map (fun i => Real.sqrt ((mp_gram_isHermitian A).eigenvalues i)) =
      (Finset.univ.val.map (mp_gram_isHermitian A).eigenvalues).map Real.sqrt := by
    rw [Multiset.map_map]; rfl
  rw [e, hroots, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact Real.sqrt_sq (hA.eigenvalues_nonneg i)

/-- Hansen, §A.23, p. 978: for symmetric `A`, `‖A‖ = maxⱼ |λⱼ|`; and `λ_max(A'A) = ‖A'A‖`, i.e.
`‖A'A‖ = ‖A‖²` for every `A`. -/
theorem norms_snorm_symmetric {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k)
    (B : Matrix m k ℝ) :
    snorm A = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hk))
        (fun i => |hA.eigenvalues i|) ∧
      snorm (Bᵀ * B) = snorm B ^ 2 := by
  have hne : (Finset.univ : Finset k).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hk)
  -- the symmetric case
  have hsym : ∀ {C : Matrix k k ℝ} (hC : C.IsHermitian), snorm C =
      Finset.univ.sup' hne (fun i => |hC.eigenvalues i|) := by
    intro C hC
    set M := Finset.univ.sup' hne (fun i => |hC.eigenvalues i|) with hM
    obtain ⟨h₁, -⟩ := eigen_H_orthonormal hC
    have hM0 : 0 ≤ M := by
      obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hk
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i => |hC.eigenvalues i|)
        (Finset.mem_univ i0))
    have hHv : ∀ v : k → ℝ, vnorm (eigenH hC *ᵥ v) ^ 2 = v ⬝ᵥ v := by
      intro v
      rw [← norms_gram_quad, h₁, one_mulVec]
    have hCx : ∀ x : k → ℝ, C *ᵥ x = eigenH hC *ᵥ (diagonal hC.eigenvalues *ᵥ
        ((eigenH hC)ᵀ *ᵥ x)) := by
      intro x
      conv_lhs => rw [(theorem_A_3 hC).1]
      rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hG : IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = vnorm (C *ᵥ x)} M := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => |hC.eigenvalues i|)
        refine ⟨fun a => eigenH hC a i, ?_, ?_⟩
        · have := eigen_col_dotProduct hC i i
          simpa using this
        · rw [eigen_mulVec_col, (norms_vnorm_norm_axioms _ _ 0).1, hM, hi]
          have := eigen_col_dotProduct hC i i
          simp only [↓reduceIte] at this
          rw [vnorm, this, Real.sqrt_one, mul_one]
      · rintro q ⟨x, hx, rfl⟩
        rw [← Real.sqrt_sq (norms_vnorm_sq _).2, ← Real.sqrt_sq hM0]
        apply Real.sqrt_le_sqrt
        rw [hCx, hHv, ← sq_abs M]
        have hy := eigen_dotProduct_self hC x
        rw [hx] at hy
        simp only [dotProduct, mulVec_diagonal]
        calc ∑ i, hC.eigenvalues i * ((eigenH hC)ᵀ *ᵥ x) i *
              (hC.eigenvalues i * ((eigenH hC)ᵀ *ᵥ x) i)
            ≤ ∑ i, M ^ 2 * ((eigenH hC)ᵀ *ᵥ x) i ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : |hC.eigenvalues i| ≤ M := Finset.le_sup' (fun i => |hC.eigenvalues i|)
                (Finset.mem_univ i)
              have : hC.eigenvalues i ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
              nlinarith [sq_nonneg (((eigenH hC)ᵀ *ᵥ x) i)]
          _ = |M| ^ 2 := by rw [← Finset.mul_sum, ← hy, mul_one, sq_abs]
    exact (norms_snorm_induced C hk).1.unique hG
  refine ⟨hsym hA, ?_⟩
  have hG := mp_gram_isHermitian B
  rw [hsym hG, (norms_snorm_induced B hk).2]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [abs_of_nonneg ((norms_gram_eigen B).1 i)]
    exact (extrema_eigenvalues_le hG hk i).2
  · rw [← (eigen_eigenvalues_eigenIdx hG ⟨0, hk⟩).1]
    exact (le_abs_self _).trans (Finset.le_sup' (fun i => |hG.eigenvalues i|)
      (Finset.mem_univ _))

end Econometrics.MatrixAlgebra
