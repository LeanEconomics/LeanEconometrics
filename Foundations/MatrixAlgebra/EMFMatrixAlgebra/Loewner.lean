/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Basic
import EMFMatrixAlgebra.Eigen
import Mathlib.Analysis.Matrix.Order

/-!
# Positive definite matrices, the square root, and the Loewner order

Hansen (2022), Theorem A.4 parts 1–6 (§A.10, p. 965), the matrix square root (§A.13, p. 967),
and the Loewner-order facts both books use (new infrastructure).

`A ≥ B` (Loewner) is written `(A − B).PosSemidef`; Mathlib's order `A ≤ B` under
`open scoped MatrixOrder` is the same relation (`loewner_le_iff`).

* Theorem A.4: `G'BG ≥ 0` for `B ≥ 0`, and `> 0` when `G` has full column rank and `B > 0`
  (`theorem_A_4_1`); `A > 0` is nonsingular with `A⁻¹ > 0` (`theorem_A_4_2`); `A > 0` iff
  symmetric with positive eigenvalues (`theorem_A_4_3`); the spectral form with nonnegative
  (positive) eigenvalues (`theorem_A_4_4`); `rank A` = number of positive eigenvalues
  (`theorem_A_4_5`); `A⁻¹ = HΛ⁻¹H'` (`theorem_A_4_6`).
* The square root `psdSqrt hA = HΛ^{1/2}H'` of `A ≥ 0`: symmetric, `≥ 0`, squares to `A`
  (`loewner_sqrt_mul_self`), and nonsingular when `A > 0`.
* The Loewner order: congruence `A ≥ B ⇒ C'AC ≥ C'BC` (`loewner_congr`); inverse antitone
  `A ≥ B > 0 ⇔ B⁻¹ ≥ A⁻¹` (`loewner_inv_antitone`, `loewner_inv_le_iff`), by Schur complements
  of `[A I; I B⁻¹]`; determinant monotone `A ≥ B > 0 ⇒ det A ≥ det B` (`loewner_det_mono`);
  trace monotone; and the efficient-weight sandwich
  `(G'WG)⁻¹G'WΩWG(G'WG)⁻¹ ≥ (G'Ω⁻¹G)⁻¹` (`loewner_sandwich`), with Hayashi's use on p. 171
  (`W = I`; `loewner_ols_gls`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]

omit [Fintype k] [DecidableEq k] in
/-- For real matrices, symmetric (`IsHermitian`) means `A' = A`. -/
theorem loewner_isHermitian_iff (A : Matrix k k ℝ) : A.IsHermitian ↔ Aᵀ = A := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-! ### Theorem A.4 -/

omit [Fintype k] [DecidableEq k] [DecidableEq r] in
/-- Full column rank (rank `= r`) of a `k × r` matrix means `Gc = 0 ⇒ c = 0`. -/
theorem loewner_rank_eq_card_iff_injective [Finite k] (G : Matrix k r ℝ) :
    G.rank = Fintype.card r ↔ Function.Injective G.mulVec := by
  classical
  have := Fintype.ofFinite k
  rw [← rank_transpose_mul_self, basic_rank_eq_card_iff, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h c d hcd
    apply h
    rw [← mulVec_mulVec, ← mulVec_mulVec, hcd]
  · intro h c d hcd
    have h0 : (Gᵀ * G) *ᵥ (c - d) = 0 := by rw [mulVec_sub, hcd, sub_self]
    have hq : (G *ᵥ (c - d)) ⬝ᵥ (G *ᵥ (c - d)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0, zero_dotProduct]
    have hG0 : G *ᵥ (c - d) = G *ᵥ 0 := by
      rw [dotProduct_self_eq_zero.mp hq, mulVec_zero]
    exact sub_eq_zero.mp (h hG0)

omit [DecidableEq k] [DecidableEq r] in
/-- **Theorem A.4.1** (Hansen, p. 965): if `B ≥ 0` then `A = G'BG ≥ 0`; if moreover `G` has full
column rank and `B > 0`, then `A > 0`. -/
theorem theorem_A_4_1 (B : Matrix k k ℝ) (G : Matrix k r ℝ) :
    (B.PosSemidef → (Gᵀ * B * G).PosSemidef) ∧
      (B.PosDef → G.rank = Fintype.card r → (Gᵀ * B * G).PosDef) := by
  classical
  refine ⟨fun hB => ?_, fun hB hG => ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same G
  · have := hB.conjTranspose_mul_mul_same ((loewner_rank_eq_card_iff_injective G).mp hG)
    simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- **Theorem A.4.2** (Hansen, p. 965): if `A > 0` then `A` is nonsingular and `A⁻¹ > 0`. -/
theorem theorem_A_4_2 {A : Matrix k k ℝ} (hA : A.PosDef) : A.det ≠ 0 ∧ A⁻¹.PosDef :=
  ⟨(hA.det_pos).ne', hA.inv⟩

/-- **Theorem A.4.3** (Hansen, p. 965): `A > 0` if and only if `A` is symmetric and all its
eigenvalues are positive. -/
theorem theorem_A_4_3 (A : Matrix k k ℝ) :
    A.PosDef ↔ ∃ hA : A.IsHermitian, ∀ i, 0 < hA.eigenvalues i :=
  ⟨fun h => ⟨h.isHermitian, h.eigenvalues_pos⟩,
    fun ⟨hA, h⟩ => hA.posDef_iff_eigenvalues_pos.mpr h⟩

/-- **Theorem A.4.4** (Hansen, p. 965): for `A ≥ 0`, `A = HΛH'` with `H'H = I` and the diagonal of
`Λ` nonnegative; all of them are positive if and only if `A > 0`. -/
theorem theorem_A_4_4 {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    A = eigenH hA.isHermitian * diagonal hA.isHermitian.eigenvalues * (eigenH hA.isHermitian)ᵀ ∧
      (eigenH hA.isHermitian)ᵀ * eigenH hA.isHermitian = 1 ∧
      (∀ i, 0 ≤ hA.isHermitian.eigenvalues i) ∧
      ((∀ i, 0 < hA.isHermitian.eigenvalues i) ↔ A.PosDef) :=
  ⟨(theorem_A_3 hA.isHermitian).1, (theorem_A_3 hA.isHermitian).2, hA.eigenvalues_nonneg,
    hA.isHermitian.posDef_iff_eigenvalues_pos.symm⟩

/-- **Theorem A.4.5** (Hansen, p. 965): the rank of `A ≥ 0` equals the number of strictly positive
eigenvalues. -/
theorem theorem_A_4_5 {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    A.rank = Fintype.card {i // 0 < hA.isHermitian.eigenvalues i} := by
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun h => lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm h), fun h => h.ne'⟩)

/-- Hansen, §A.9, p. 965: for symmetric nonsingular `A`, `A⁻¹ = HΛ⁻¹H'`, so `A⁻¹` has the
eigenvectors of `A` and eigenvalues `λᵢ⁻¹`. -/
theorem loewner_inv_spectral {A : Matrix k k ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    A⁻¹ = eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ := by
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hA
  have hAe := (theorem_A_3 hA).1
  have hne : ∀ i, hA.eigenvalues i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hA.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  apply inv_eq_right_inv
  calc A * (eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ)
      = eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ *
          (eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ) := by
        rw [← hAe]
    _ = eigenH hA * (diagonal hA.eigenvalues * ((eigenH hA)ᵀ * eigenH hA) *
          diagonal (fun i => (hA.eigenvalues i)⁻¹)) * (eigenH hA)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h₁, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => hA.eigenvalues i * (hA.eigenvalues i)⁻¹) = 1 := by
          funext i
          exact mul_inv_cancel₀ (hne i)
        have hd : diagonal (1 : k → ℝ) = 1 := diagonal_one
        rw [this, hd, Matrix.mul_one, h₂]

/-- **Theorem A.4.6** (Hansen, p. 965): if `A > 0` then `A⁻¹ = HΛ⁻¹H'`. -/
theorem theorem_A_4_6 {A : Matrix k k ℝ} (hA : A.PosDef) :
    A⁻¹ = eigenH hA.isHermitian * diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) *
      (eigenH hA.isHermitian)ᵀ :=
  loewner_inv_spectral hA.isHermitian hA.det_pos.ne'

/-! ### The matrix square root -/

/-- Hansen, §A.13, p. 967: the symmetric square root `A^{1/2} = HΛ^{1/2}H'` of a real symmetric
`A` (meaningful for `A ≥ 0`). -/
noncomputable def psdSqrt {A : Matrix k k ℝ} (hA : A.IsHermitian) : Matrix k k ℝ :=
  eigenH hA * diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigenH hA)ᵀ

/-- The square root is symmetric. -/
theorem loewner_sqrt_transpose {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    (psdSqrt hA)ᵀ = psdSqrt hA := by
  rw [psdSqrt, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- Hansen, §A.13, p. 967: for `A ≥ 0`, `A^{1/2}A^{1/2} = A`. -/
theorem loewner_sqrt_mul_self {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    psdSqrt hA.isHermitian * psdSqrt hA.isHermitian = A := by
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hA.isHermitian
  conv_rhs => rw [(theorem_A_3 hA.isHermitian).1]
  rw [psdSqrt]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (eigenH hA.isHermitian), h₁, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  congr 3
  funext i
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

/-- Hansen, §A.13, p. 967: the square root of `A ≥ 0` is `≥ 0`, and `> 0` when `A > 0`. -/
theorem loewner_sqrt_posSemidef {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA.isHermitian).PosSemidef := by
  have hD : (diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))).PosSemidef :=
    PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
  have := hD.mul_mul_conjTranspose_same (eigenH hA.isHermitian)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- The determinant of the square root: `det A^{1/2} = ∏ √λᵢ`, so `(det A^{1/2})² = det A`. -/
theorem loewner_det_sqrt {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA.isHermitian).det ^ 2 = A.det := by
  rw [sq, ← det_mul, loewner_sqrt_mul_self hA]

/-- For `A > 0` the square root is nonsingular. -/
theorem loewner_sqrt_det_ne_zero {A : Matrix k k ℝ} (hA : A.PosDef) :
    (psdSqrt hA.isHermitian).det ≠ 0 := by
  intro h
  have := loewner_det_sqrt hA.posSemidef
  rw [h] at this
  exact hA.det_pos.ne' (by rw [← this]; ring)

/-! ### The Loewner order -/

omit [Fintype k] [DecidableEq k] in
open scoped MatrixOrder in
/-- Mathlib's matrix order is the Loewner order: `A ≤ B ↔ B − A ≥ 0`. -/
theorem loewner_le_iff (A B : Matrix k k ℝ) : A ≤ B ↔ (B - A).PosSemidef := Matrix.le_iff

omit [Fintype r] [DecidableEq k] [DecidableEq r] in
/-- Congruence preserves the Loewner order: `A ≥ B ⇒ C'AC ≥ C'BC`. -/
theorem loewner_congr [Finite r] {A B : Matrix k k ℝ} (h : (A - B).PosSemidef) (C : Matrix k r ℝ) :
    (Cᵀ * A * C - Cᵀ * B * C).PosSemidef := by
  have := Fintype.ofFinite r
  have := h.conjTranspose_mul_mul_same C
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at this
  exact this

omit [DecidableEq k] in
/-- The Loewner order is monotone for the trace: `A ≥ B ⇒ tr A ≥ tr B`. -/
theorem loewner_trace_mono {A B : Matrix k k ℝ} (h : (A - B).PosSemidef) :
    B.trace ≤ A.trace := by
  have := h.trace_nonneg
  rw [trace_sub] at this
  linarith

omit [Fintype k] [DecidableEq k] in
/-- A positive definite plus a positive semi-definite matrix is positive definite. -/
theorem loewner_posDef_add {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := hA.add_posSemidef hB

/-- The inverse is antitone in the Loewner order: if `A ≥ B > 0` then `B⁻¹ ≥ A⁻¹`. The proof uses
the two Schur complements of `[A I; I B⁻¹]`. -/
theorem loewner_inv_antitone {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (A - B).PosSemidef) : (B⁻¹ - A⁻¹).PosSemidef := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  let : Invertible B⁻¹ :=
    invertibleOfIsUnitDet B⁻¹ (isUnit_iff_ne_zero.mpr hB.inv.det_pos.ne')
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have h₂ := PosDef.fromBlocks₂₂ A (1 : Matrix k k ℝ) hB.inv
  have h₁ := PosDef.fromBlocks₁₁ (1 : Matrix k k ℝ) B⁻¹ hA
  rw [conjTranspose_one, Matrix.mul_one, nonsing_inv_nonsing_inv B hBu, Matrix.one_mul] at h₂
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at h₁
  exact h₁.mp (h₂.mpr h)

/-- Hansen/Hayashi, the Loewner order and inverses: for `A, B > 0`, `A ≥ B ⇔ B⁻¹ ≥ A⁻¹`. -/
theorem loewner_inv_le_iff {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A - B).PosSemidef ↔ (B⁻¹ - A⁻¹).PosSemidef := by
  refine ⟨loewner_inv_antitone hA hB, fun h => ?_⟩
  have := loewner_inv_antitone hB.inv hA.inv h
  rwa [nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')] at this

/-- The determinant is monotone in the Loewner order: if `A ≥ B > 0` then `det A ≥ det B`. -/
theorem loewner_det_mono {A B : Matrix k k ℝ} (hB : B.PosDef) (h : (A - B).PosSemidef) :
    B.det ≤ A.det := by
  have hBh := hB.isHermitian
  have hSt : (psdSqrt hBh)ᵀ = psdSqrt hBh := loewner_sqrt_transpose hBh
  have hSS : psdSqrt hBh * psdSqrt hBh = B := loewner_sqrt_mul_self hB.posSemidef
  have hSdet : (psdSqrt hBh).det ≠ 0 := loewner_sqrt_det_ne_zero hB
  have hSu : IsUnit (psdSqrt hBh).det := isUnit_iff_ne_zero.mpr hSdet
  have hTBT : (psdSqrt hBh)⁻¹ * B * (psdSqrt hBh)⁻¹ = 1 := by
    have e : (psdSqrt hBh)⁻¹ * (psdSqrt hBh * psdSqrt hBh) * (psdSqrt hBh)⁻¹ = 1 := by
      rw [← Matrix.mul_assoc (psdSqrt hBh)⁻¹, nonsing_inv_mul _ hSu, Matrix.one_mul,
        mul_nonsing_inv _ hSu]
    rwa [hSS] at e
  have hCI : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹ - 1).PosSemidef := by
    have := h.conjTranspose_mul_mul_same (psdSqrt hBh)⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSt, Matrix.mul_sub,
      Matrix.sub_mul, hTBT] at this
  have hAh : Aᵀ = A := by
    have := h.isHermitian.add hB.isHermitian
    rw [sub_add_cancel, loewner_isHermitian_iff] at this
    exact this
  have hCh : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).IsHermitian := by
    rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_nonsing_inv, hSt, hAh,
      Matrix.mul_assoc]
  have hlam : ∀ i, 1 ≤ hCh.eigenvalues i := by
    intro i
    have h2 := (hCI.conjTranspose_mul_mul_same (eigenH hCh)).diag_nonneg (i := i)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, eigen_HtAH hCh,
      Matrix.mul_one, (eigen_H_orthonormal hCh).1] at h2
    simp only [Matrix.sub_apply, diagonal_apply_eq, one_apply_eq] at h2
    linarith
  have hdetC : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).det = A.det / B.det := by
    have hdB : B.det = (psdSqrt hBh).det * (psdSqrt hBh).det := by rw [← det_mul, hSS]
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hdB]
    field_simp
  have hdetC1 : 1 ≤ ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).det := by
    rw [hCh.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id]
    exact Finset.one_le_prod₀ fun i _ => hlam i
  rw [hdetC, le_div_iff₀ hB.det_pos] at hdetC1
  linarith

/-- The efficient-weight sandwich lemma: for `Ω > 0`, symmetric `W`, and `G'WG`, `G'Ω⁻¹G`
nonsingular, `(G'WG)⁻¹G'WΩWG(G'WG)⁻¹ ≥ (G'Ω⁻¹G)⁻¹` (GMM with weight `W` versus the efficient
weight `Ω⁻¹`; the difference is `DΩD'` with `D = (G'WG)⁻¹G'W − (G'Ω⁻¹G)⁻¹G'Ω⁻¹`). -/
theorem loewner_sandwich {Ω W : Matrix k k ℝ} (hΩ : Ω.PosDef) (hW : Wᵀ = W) (G : Matrix k r ℝ)
    (hGW : (Gᵀ * W * G).det ≠ 0) (hGΩ : (Gᵀ * Ω⁻¹ * G).det ≠ 0) :
    ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * Ω * W * G) * (Gᵀ * W * G)⁻¹ -
      (Gᵀ * Ω⁻¹ * G)⁻¹).PosSemidef := by
  have hΩu : IsUnit Ω.det := isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'
  have hPu : IsUnit (Gᵀ * W * G).det := isUnit_iff_ne_zero.mpr hGW
  have hQu : IsUnit (Gᵀ * Ω⁻¹ * G).det := isUnit_iff_ne_zero.mpr hGΩ
  have hΩt : Ωᵀ = Ω := (loewner_isHermitian_iff Ω).mp hΩ.isHermitian
  have hOt : Ω⁻¹ᵀ = Ω⁻¹ := by rw [transpose_nonsing_inv, hΩt]
  have hPt : (Gᵀ * W * G)⁻¹ᵀ = (Gᵀ * W * G)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hW,
      Matrix.mul_assoc]
  have hQt : (Gᵀ * Ω⁻¹ * G)⁻¹ᵀ = (Gᵀ * Ω⁻¹ * G)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hOt,
      Matrix.mul_assoc]
  have e3 : ∀ X : Matrix r r ℝ, (Gᵀ * W * G)⁻¹ * (Gᵀ * (W * (G * X))) = X := fun X => by
    rw [show Gᵀ * (W * (G * X)) = Gᵀ * W * G * X by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, nonsing_inv_mul _ hPu, Matrix.one_mul]
  have e4 : Gᵀ * (W * (G * (Gᵀ * W * G)⁻¹)) = 1 := by
    rw [show Gᵀ * (W * (G * (Gᵀ * W * G)⁻¹)) = Gᵀ * W * G * (Gᵀ * W * G)⁻¹ by
      simp only [Matrix.mul_assoc], mul_nonsing_inv _ hPu]
  have e5 : ∀ X : Matrix r r ℝ, (Gᵀ * Ω⁻¹ * G)⁻¹ * (Gᵀ * (Ω⁻¹ * (G * X))) = X := fun X => by
    rw [show Gᵀ * (Ω⁻¹ * (G * X)) = Gᵀ * Ω⁻¹ * G * X by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, nonsing_inv_mul _ hQu, Matrix.one_mul]
  set P := (Gᵀ * W * G)⁻¹ with hP
  set Q := (Gᵀ * Ω⁻¹ * G)⁻¹ with hQ
  set Oi := Ω⁻¹ with hOi
  have e1 : ∀ X : Matrix k r ℝ, Ω * (Oi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOi, mul_nonsing_inv Ω hΩu, Matrix.one_mul]
  have e2 : ∀ X : Matrix k r ℝ, Oi * (Ω * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOi, nonsing_inv_mul Ω hΩu, Matrix.one_mul]
  set D := P * Gᵀ * W - Q * Gᵀ * Oi with hD
  have hDt : Dᴴ = W * G * P - Oi * G * Q := by
    rw [conjTranspose_eq_transpose_of_trivial, hD, transpose_sub]
    simp only [transpose_mul, transpose_transpose, hW, hOt, hPt, hQt, Matrix.mul_assoc]
  have hPSD := hΩ.posSemidef.mul_mul_conjTranspose_same D
  have key : D * Ω * Dᴴ = P * (Gᵀ * W * Ω * W * G) * P - Q := by
    rw [hDt, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, e5,
      Matrix.mul_one]
    abel
  rw [← key]
  exact hPSD

/-- Hayashi, Analytical Exercise 2.7, p. 171, (∗): for `V > 0` and `X` with `X'X` nonsingular,
`(X'X)⁻¹(X'VX)(X'X)⁻¹ ≥ (X'V⁻¹X)⁻¹` (OLS against GLS; `W = I` in `loewner_sandwich`). -/
theorem loewner_ols_gls {V : Matrix k k ℝ} (hV : V.PosDef) (X : Matrix k r ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) :
    ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have := loewner_sandwich hV transpose_one X (by rwa [Matrix.mul_one]) hXV
  simpa only [Matrix.mul_one] using this

end Econometrics.MatrixAlgebra
