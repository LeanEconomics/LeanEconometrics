/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Testing
import EMFMatrixAlgebra.Idempotent

/-!
# The efficient GMM estimator

Hayashi, *Econometrics* (2000), §3.5, pp. 212–214, with Analytical Exercises 1, 3 and 4
(pp. 244–246), footnote 11 and Review Question 3.5.4.

Proved:
* **Analytical Exercise 1**: a symmetric idempotent matrix is positive semidefinite
  (`exercise_3_1`, F1's `idem_posSemidef`);
* (3.5.11), **Proposition 3.5**: `(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹ ≥ (Σ'S⁻¹Σ)⁻¹` for every symmetric `W`
  with `Σ'WΣ` nonsingular (F1's `loewner_sandwich`), with equality at `W = S⁻¹`
  (`eq_3_5_11`, `prop_3_5`);
* **Analytical Exercise 3**, the book's own route: `C'C = S⁻¹` exists (`gEff_exists_C`),
  (a) `Q = Σ'S⁻¹Σ − Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ = H'M_GH` (`exercise_3_3_a`), (b) `M_G` is symmetric
  idempotent and `Q ≥ 0` (`exercise_3_3_b`), and `A − B ≥ 0` through `B⁻¹ − A⁻¹ = Q`
  (`exercise_3_3`);
* footnote 11: `W` is efficient if and only if `Σ'W = CΣ'S⁻¹` for some `C`
  (`footnote_11_suff`, `footnote_11_nec`);
* **Analytical Exercise 4**: with `zᵢ` the first `L` instruments, the OLS asymptotic variance is
  the GMM sandwich with the singular `W = diag(A⁻¹, 0)`, and it is no smaller than the efficient
  one (`exercise_3_4`);
* (3.5.12)–(3.5.16): the efficient GMM estimator `δ̂(Ŝ⁻¹)` is consistent and asymptotically
  normal with `Avar = (Σ'S⁻¹Σ)⁻¹` (`eq_3_5_13`), (3.5.14) is consistent (`eq_3_5_14`), and the
  `t` and Wald statistics (3.5.15)–(3.5.16) have their limits (`eq_3_5_15`, `eq_3_5_16`);
* the two-step efficient GMM procedure (p. 213) under Assumptions 3.1–3.6 (`gEff_two_step`)
  and **Review Question 3.5.4** (three-step GMM, `review_3_5_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped MatrixOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### The matrix inequality -/

/-- Hayashi, **Analytical Exercise 1** (p. 244): a symmetric idempotent matrix is positive
semidefinite. -/
theorem exercise_3_1 {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.transpose = A)
    (hAA : A * A = A) : A.PosSemidef :=
  idem_posSemidef ((loewner_isHermitian_iff A).2 hA) hAA

/-- Hayashi, (3.5.11), p. 213: for every symmetric `W` with `Σ'WΣ` nonsingular and `S` positive
definite (with `Σ'S⁻¹Σ` nonsingular),
`(Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹ − (Σ'S⁻¹Σ)⁻¹` is positive semidefinite (F1's `loewner_sandwich`; `W`
need not be positive definite, as Analytical Exercise 4 notes). -/
theorem eq_3_5_11 (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef :=
  loewner_sandwich hS hW A hQ hG

/-- `(Σ'S⁻¹Σ)⁻¹Σ'S⁻¹SS⁻¹Σ(Σ'S⁻¹Σ)⁻¹ = (Σ'S⁻¹Σ)⁻¹`: the sandwich at `W = S⁻¹`. -/
theorem gEff_sandwich_inv (A : Matrix k l ℝ) {S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    sandwich A S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hmid : A.transpose * S⁻¹ * S * S⁻¹ * A = A.transpose * S⁻¹ * A := by
    rw [Matrix.mul_assoc (A.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
  rw [sandwich, hmid, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG),
    Matrix.mul_one]

/-- Hayashi, **Proposition 3.5** (p. 212): `(Σ_xz'S⁻¹Σ_xz)⁻¹` is a lower bound for the
asymptotic variances (3.5.1) of the GMM estimators with symmetric `W` (`Σ'WΣ` nonsingular), and
it is attained at `W = S⁻¹`. Here `S` is positive definite and `Σ_xz` has full column rank. -/
theorem prop_3_5 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {S : Matrix k k ℝ}
    (hS : S.PosDef) :
    (∀ W : Matrix k k ℝ, W.transpose = W → (A.transpose * W * A).det ≠ 0 →
      (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef) ∧
    sandwich A S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
  have hG := (gasy_QW_posDef hS.inv hA).det_pos.ne'
  exact ⟨fun W hW hQ => eq_3_5_11 A hW hQ hS hG, gEff_sandwich_inv A hS.det_pos.ne' hG⟩

/-! ### Analytical Exercise 3 -/

omit [Fintype k] [DecidableEq k] in
/-- A nonsingular `C` with `C'C = S⁻¹` exists for positive definite `S` (Hayashi, Analytical
Exercise 3(a), p. 245): `C = (S^{1/2})⁻¹`. -/
theorem gEff_exists_C [Fintype k] [DecidableEq k] {S : Matrix k k ℝ} (hS : S.PosDef) :
    ∃ C : Matrix k k ℝ, C.det ≠ 0 ∧ C.transpose * C = S⁻¹ := by
  obtain ⟨hRt, hRR, hdetR, -⟩ := gq_sqrt_facts hS
  refine ⟨(CFC.sqrt S)⁻¹, ?_, ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_det_iff.2 hdetR).ne_zero
  · rw [Matrix.transpose_nonsing_inv, hRt, ← Matrix.mul_inv_rev, hRR]

/-- Hayashi, Analytical Exercise 3 (p. 245): `M_G = I − G(G'G)⁻¹G'`. -/
noncomputable def annG (G : Matrix k l ℝ) : Matrix k k ℝ :=
  1 - G * (G.transpose * G)⁻¹ * G.transpose

/-- Hayashi, **Analytical Exercise 3(a)** (p. 245): if `C'C = S⁻¹` (`C` nonsingular) and `W` is
symmetric, then with `H = CΣ`, `G = C'⁻¹WΣ`,
`Q = Σ'S⁻¹Σ − Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ = H'M_GH`. -/
theorem exercise_3_3_a (A : Matrix k l ℝ) {W S C : Matrix k k ℝ} (hW : W.transpose = W)
    (hS : S.det ≠ 0) (hC : C.det ≠ 0) (hCC : C.transpose * C = S⁻¹) :
    A.transpose * S⁻¹ * A - A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
        (A.transpose * W * A) =
      (C * A).transpose * annG (C.transpose⁻¹ * W * A) * (C * A) := by
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
  have hGG : (C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A) =
      A.transpose * W * S * W * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, ← hSinv]
    simp only [Matrix.mul_assoc]
  have hHG : (C * A).transpose * (C.transpose⁻¹ * W * A) = A.transpose * W * A := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hGH : (C.transpose⁻¹ * W * A).transpose * (C * A) = A.transpose * W * A := by
    rw [← Matrix.transpose_transpose ((C.transpose⁻¹ * W * A).transpose * (C * A)),
      Matrix.transpose_mul, Matrix.transpose_transpose, hHG, Matrix.transpose_mul,
      Matrix.transpose_mul, hW, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hHH : (C * A).transpose * (C * A) = A.transpose * S⁻¹ * A := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  rw [annG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHH]
  congr 1
  have e : (C * A).transpose * (C.transpose⁻¹ * W * A *
      ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A))⁻¹ *
      (C.transpose⁻¹ * W * A).transpose) * (C * A) =
      ((C * A).transpose * (C.transpose⁻¹ * W * A)) *
      ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A))⁻¹ *
      ((C.transpose⁻¹ * W * A).transpose * (C * A)) := by
    simp only [Matrix.mul_assoc]
  rw [e, hHG, hGH, hGG]

/-- Hayashi, **Analytical Exercise 3(b)** (p. 245): if `G'G` is nonsingular, `M_G` is symmetric
and idempotent, so `Q = H'M_GH` is positive semidefinite. -/
theorem exercise_3_3_b (G : Matrix k l ℝ) (hG : (G.transpose * G).det ≠ 0) (H : Matrix k l ℝ) :
    (annG G).transpose = annG G ∧ annG G * annG G = annG G ∧
      (H.transpose * annG G * H).PosSemidef := by
  have hGu : IsUnit (G.transpose * G).det := isUnit_iff_ne_zero.2 hG
  have hsym : (G.transpose * G)⁻¹.transpose = (G.transpose * G)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : (annG G).transpose = annG G := by
    rw [annG, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hP : (G * (G.transpose * G)⁻¹ * G.transpose) * (G * (G.transpose * G)⁻¹ * G.transpose) =
      G * (G.transpose * G)⁻¹ * G.transpose := by
    calc (G * (G.transpose * G)⁻¹ * G.transpose) * (G * (G.transpose * G)⁻¹ * G.transpose)
        = G * (G.transpose * G)⁻¹ * ((G.transpose * G) * (G.transpose * G)⁻¹) * G.transpose := by
          simp only [Matrix.mul_assoc]
      _ = G * (G.transpose * G)⁻¹ * G.transpose := by
          rw [Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
  have hi : annG G * annG G = annG G := by
    rw [annG, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP]
    abel
  refine ⟨ht, hi, ?_⟩
  exact (theorem_A_4_1 (annG G) H).1 (exercise_3_1 ht hi)

omit [DecidableEq k] in
/-- `Σ'WSWΣ` is positive definite when `S` is, `W` symmetric and `Σ'WΣ` nonsingular. -/
theorem gEff_mid_posDef (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef) :
    (A.transpose * W * S * W * A).PosDef := by
  have hrk : (W * A).rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width (W * A))
    have h1 : (A.transpose * (W * A)).rank ≤ (W * A).rank := Matrix.rank_mul_le_right _ _
    rw [← Matrix.mul_assoc, Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ))] at h1
    exact h1
  have h := (theorem_A_4_1 S (W * A)).2 hS hrk
  rw [Matrix.transpose_mul, hW] at h
  simpa only [Matrix.mul_assoc] using h

/-- Hayashi, **Analytical Exercise 3** (p. 245), the book's route to (3.5.11): with
`A = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` and `B = (Σ'S⁻¹Σ)⁻¹` (both positive definite), `B⁻¹ − A⁻¹ = Q`
(`A⁻¹ = Σ'WΣ(Σ'WSWΣ)⁻¹Σ'WΣ`), `Q ≥ 0` by parts (a)–(b), hence `A − B ≥ 0` ("`A ≥ B` iff
`B⁻¹ ≥ A⁻¹`", F1's `loewner_inv_le_iff`). -/
theorem exercise_3_3 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {W : Matrix k k ℝ}
    (hW : W.transpose = W) (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ}
    (hS : S.PosDef) :
    (sandwich A W S)⁻¹ = A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
        (A.transpose * W * A) ∧
      ((A.transpose * S⁻¹ * A)⁻¹⁻¹ - (sandwich A W S)⁻¹).PosSemidef ∧
      (sandwich A W S - (A.transpose * S⁻¹ * A)⁻¹).PosSemidef := by
  have hQu : IsUnit (A.transpose * W * A).det := isUnit_iff_ne_zero.2 hQ
  have hM := gEff_mid_posDef A hW hQ hS
  have hMu : IsUnit (A.transpose * W * S * W * A).det :=
    isUnit_iff_ne_zero.2 hM.det_pos.ne'
  have hBpd : (A.transpose * S⁻¹ * A)⁻¹.PosDef := (gasy_QW_posDef hS.inv hA).inv
  have hGu : IsUnit (A.transpose * S⁻¹ * A).det :=
    isUnit_iff_ne_zero.2 (gasy_QW_posDef hS.inv hA).det_pos.ne'
  have hApd := gtest_sandwich_posDef A hW hQ hS
  have hinv : (sandwich A W S)⁻¹ = A.transpose * W * A * (A.transpose * W * S * W * A)⁻¹ *
      (A.transpose * W * A) := by
    rw [sandwich, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hQu]
    simp only [Matrix.mul_assoc]
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hS
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hGG : ((C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A)).det ≠ 0 := by
    have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
      rw [← Matrix.mul_inv_rev, hCC,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
    have e : (C.transpose⁻¹ * W * A).transpose * (C.transpose⁻¹ * W * A) =
        A.transpose * W * S * W * A := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose, ← hSinv]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hM.det_pos.ne'
  have hQpsd : ((A.transpose * S⁻¹ * A)⁻¹⁻¹ - (sandwich A W S)⁻¹).PosSemidef := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hGu, hinv,
      exercise_3_3_a A hW hS.det_pos.ne' hC hCC]
    exact (exercise_3_3_b _ hGG _).2.2
  refine ⟨hinv, hQpsd, ?_⟩
  exact (loewner_inv_le_iff hApd hBpd).2 hQpsd

/-! ### Footnote 11 -/

/-- Hayashi, footnote 11 (p. 212), sufficiency: if `Σ'W = CΣ'S⁻¹` for some `C` (with `W`
symmetric, `S` nonsingular and symmetric, `Σ'WΣ` and `Σ'S⁻¹Σ` nonsingular), the GMM estimator
with this `W` is efficient: `Avar = (Σ'S⁻¹Σ)⁻¹`. -/
theorem footnote_11_suff (A : Matrix k l ℝ) {W S : Matrix k k ℝ} (hW : W.transpose = W)
    (hS : S.det ≠ 0) (hSt : S.transpose = S) (hQ : (A.transpose * W * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) {C : Matrix l l ℝ}
    (hC : A.transpose * W = C * (A.transpose * S⁻¹)) :
    sandwich A W S = (A.transpose * S⁻¹ * A)⁻¹ := by
  set G := A.transpose * S⁻¹ * A
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hSit : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hWA : W * A = S⁻¹ * A * C.transpose := by
    have := congrArg Matrix.transpose hC
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSit] at this
    rw [this, Matrix.mul_assoc]
  have hQ1 : A.transpose * W * A = C * G := by
    rw [hC]; simp only [G, Matrix.mul_assoc]
  have hQ2 : A.transpose * W * A = G * C.transpose := by
    rw [Matrix.mul_assoc, hWA]; simp only [G, Matrix.mul_assoc]
  have hdetC : IsUnit C.det := by
    have h := isUnit_iff_ne_zero.2 hQ
    rw [hQ1, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hCt : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  have hmid : A.transpose * W * S * W * A = C * G * C.transpose := by
    rw [Matrix.mul_assoc _ W A, hWA, hC]
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]
  rw [sandwich, hmid]
  nth_rewrite 1 [hQ1]
  rw [hQ2, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc G⁻¹ * C⁻¹ * (C * G * C.transpose) * (C.transpose⁻¹ * G⁻¹)
      = G⁻¹ * (C⁻¹ * C) * G * (C.transpose * C.transpose⁻¹) * G⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = G⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdetC, Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one,
          Matrix.mul_one, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]

/-- Hayashi, footnote 11 (p. 212), necessity (Newey and McFadden, 1994): if the GMM estimator
with a symmetric `W` (`Σ'WΣ` nonsingular, `Σ` of full column rank, `S` positive definite) is
efficient, `Avar = (Σ'S⁻¹Σ)⁻¹`, then `Σ'W = CΣ'S⁻¹` for some `C`. Proof through Analytical
Exercise 3: `Q = H'M_GH = 0` forces `M_GH = 0`. -/
theorem footnote_11_nec (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) {W : Matrix k k ℝ}
    (hW : W.transpose = W) (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ}
    (hS : S.PosDef) (heff : sandwich A W S = (A.transpose * S⁻¹ * A)⁻¹) :
    ∃ C : Matrix l l ℝ, A.transpose * W = C * (A.transpose * S⁻¹) := by
  obtain ⟨hinv, -, -⟩ := exercise_3_3 A hA hW hQ hS
  have hGu : IsUnit (A.transpose * S⁻¹ * A).det :=
    isUnit_iff_ne_zero.2 (gasy_QW_posDef hS.inv hA).det_pos.ne'
  have hM := gEff_mid_posDef A hW hQ hS
  have hQu : IsUnit (A.transpose * W * A).det := isUnit_iff_ne_zero.2 hQ
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hS
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCtu : IsUnit C.transpose.det := by rwa [Matrix.det_transpose]
  set G := C.transpose⁻¹ * W * A
  set H := C * A
  have hSinv : C⁻¹ * C.transpose⁻¹ = S := by
    rw [← Matrix.mul_inv_rev, hCC,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
  have hGG : G.transpose * G = A.transpose * W * S * W * A := by
    simp only [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, ← hSinv]
    simp only [Matrix.mul_assoc]
  have hGGd : (G.transpose * G).det ≠ 0 := by rw [hGG]; exact hM.det_pos.ne'
  -- `Q = 0`
  have hQ0 : H.transpose * annG G * H = 0 := by
    rw [← exercise_3_3_a A hW hS.det_pos.ne' hC hCC, ← hinv, heff,
      Matrix.nonsing_inv_nonsing_inv _ hGu, sub_self]
  -- hence `M_G H = 0`
  obtain ⟨ht, hi, -⟩ := exercise_3_3_b G hGGd H
  have hMH : annG G * H = 0 := by
    have h1 : (annG G * H).transpose * (annG G * H) = 0 := by
      rw [Matrix.transpose_mul, ht, Matrix.mul_assoc, ← Matrix.mul_assoc (annG G) (annG G), hi,
        ← Matrix.mul_assoc, hQ0]
    exact Matrix.conjTranspose_mul_self_eq_zero.1
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1)
  -- `H = G(G'G)⁻¹G'H`, multiply by `C'` and transpose
  have hH : H = G * ((G.transpose * G)⁻¹ * (G.transpose * H)) := by
    have := hMH
    rw [annG, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.trans (by simp only [Matrix.mul_assoc])
  obtain ⟨D, hD⟩ : ∃ D : Matrix l l ℝ, D = (G.transpose * G)⁻¹ * (G.transpose * H) := ⟨_, rfl⟩
  rw [← hD] at hH
  have hGH : G.transpose * H = A.transpose * W * A := by
    simp only [G, H]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul _ hCu, Matrix.one_mul]
  -- `S⁻¹Σ = C'CΣ = C'H = C'GD = WΣD`
  have hS1 : S⁻¹ * A = W * A * D := by
    rw [← hCC, Matrix.mul_assoc, show C * A = H from rfl, hH]
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.transpose, Matrix.mul_nonsing_inv _ hCtu, Matrix.one_mul]
  have hDu : IsUnit D.det := by
    rw [hD, Matrix.det_mul, hGH]
    exact (Matrix.isUnit_nonsing_inv_det_iff.2 (isUnit_iff_ne_zero.2 hGGd)).mul hQu
  have hSit : S⁻¹.transpose = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (loewner_isHermitian_iff S).1 hS.isHermitian]
  have hT : A.transpose * S⁻¹ = D.transpose * (A.transpose * W) := by
    have := congrArg Matrix.transpose hS1
    simp only [Matrix.transpose_mul, hSit, hW] at this
    rw [this]
  have hDt : IsUnit D.transpose.det := by rwa [Matrix.det_transpose]
  refine ⟨D.transpose⁻¹, ?_⟩
  rw [hT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDt, Matrix.one_mul]

/-! ### Analytical Exercise 4 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 4** (pp. 245–246, answer p. 254): let the first `L`
instruments be the regressors (`xᵢ = (zᵢ, xᵢ₂)`, `Σ_xz = [Σ_zz; Σ₂]`), `S` positive definite with
leading block `A = E(εᵢ²zᵢzᵢ')`, and `W = diag(A⁻¹, 0)` (singular). Then `WSW = W`,
`Σ'WΣ = Σ_zz'A⁻¹Σ_zz`, the GMM sandwich (3.5.1) with this `W` is the OLS asymptotic variance
`Σ_zz⁻¹A(Σ_zz')⁻¹` (2.3.4), and it is no smaller than the efficient `(Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_4 {m : Type*} [Fintype m] [DecidableEq m] (Szz : Matrix l l ℝ)
    (hSzz : Szz.det ≠ 0) (S2 : Matrix m l ℝ) {A : Matrix l l ℝ} (hA : A.det ≠ 0)
    (B : Matrix l m ℝ) (D : Matrix m m ℝ) (hS : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    Matrix.fromBlocks A⁻¹ 0 0 (0 : Matrix m m ℝ) * Matrix.fromBlocks A B B.transpose D *
        Matrix.fromBlocks A⁻¹ 0 0 0 = Matrix.fromBlocks A⁻¹ 0 0 0 ∧
      (Matrix.fromRows Szz S2).transpose * Matrix.fromBlocks A⁻¹ 0 0 0 *
        Matrix.fromRows Szz S2 = Szz.transpose * A⁻¹ * Szz ∧
      sandwich (Matrix.fromRows Szz S2) (Matrix.fromBlocks A⁻¹ 0 0 0)
        (Matrix.fromBlocks A B B.transpose D) = Szz⁻¹ * A * Szz.transpose⁻¹ ∧
      (Szz⁻¹ * A * Szz.transpose⁻¹ - ((Matrix.fromRows Szz S2).transpose *
        (Matrix.fromBlocks A B B.transpose D)⁻¹ * Matrix.fromRows Szz S2)⁻¹).PosSemidef := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hSu : IsUnit Szz.det := isUnit_iff_ne_zero.2 hSzz
  have hStu : IsUnit Szz.transpose.det := by rwa [Matrix.det_transpose]
  set W : Matrix (l ⊕ m) (l ⊕ m) ℝ := Matrix.fromBlocks A⁻¹ 0 0 0
  set Xz := Matrix.fromRows Szz S2
  have hWSW : W * Matrix.fromBlocks A B B.transpose D * W = W := by
    simp only [W, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul]
  have hQ : Xz.transpose * W * Xz = Szz.transpose * A⁻¹ * Szz := by
    simp only [Xz, W, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows, Matrix.zero_mul]
  have hQd : (Xz.transpose * W * Xz).det ≠ 0 := by
    rw [hQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hSzz (Matrix.isUnit_nonsing_inv_det_iff.2 hAu).ne_zero) hSzz
  have hQinv : (Szz.transpose * A⁻¹ * Szz)⁻¹ = Szz⁻¹ * A * Szz.transpose⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hAu,
      Matrix.mul_assoc]
  have hsand : sandwich Xz W (Matrix.fromBlocks A B B.transpose D) =
      Szz⁻¹ * A * Szz.transpose⁻¹ := by
    have hmid : Xz.transpose * W * Matrix.fromBlocks A B B.transpose D * W * Xz =
        Xz.transpose * W * Xz := by
      calc Xz.transpose * W * Matrix.fromBlocks A B B.transpose D * W * Xz
          = Xz.transpose * (W * Matrix.fromBlocks A B B.transpose D * W) * Xz := by
            simp only [Matrix.mul_assoc]
        _ = Xz.transpose * W * Xz := by rw [hWSW]
    rw [sandwich, hmid, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQd),
      Matrix.mul_one, hQ, hQinv]
  have hWt : W.transpose = W := by
    simp only [W, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_nonsing_inv]
    congr 1
    have := (loewner_isHermitian_iff _).1 hS.isHermitian
    rw [Matrix.fromBlocks_transpose] at this
    have h11 := congrArg Matrix.toBlocks₁₁ this
    simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
    rw [h11]
  have hrk : Xz.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_width Xz)
    have h1 : (Xz.transpose * W * Xz).rank ≤ Xz.rank := Matrix.rank_mul_le_right _ _
    rw [Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQd))] at h1
    exact h1
  have hG := (gasy_QW_posDef hS.inv hrk).det_pos.ne'
  refine ⟨hWSW, hQ, hsand, ?_⟩
  rw [← hsand]
  exact eq_3_5_11 Xz hWt hQd hS hG

/-! ### The efficient GMM estimator -/

/-- Hayashi, (3.5.12)–(3.5.13), p. 213: under Assumptions 3.1–3.5, if `Ŝ →p S` (each `Ŝ`
measurable), the efficient GMM estimator `δ̂(Ŝ⁻¹) = (S_xz'Ŝ⁻¹S_xz)⁻¹S_xz'Ŝ⁻¹s_xy` is consistent
and `√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem eq_3_5_13 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInMeasure P (gmmEst y z x (fun n ω => (Shat n ω)⁻¹)) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) := by
  have hSpd := gset_smat_posDef h5
  have hinv := cmt_plimMat_inv hS h5.S_nonsing
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  have hSt : (smatG P y z x δ)⁻¹.transpose = (smatG P y z x δ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gset_smat_transpose]
  have hWm : ∀ n, Measurable fun ω => (Shat n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (hSm n)
  have hb := prop_3_1_b h h5 hWm hinv hSt hG
  rw [gEff_sandwich_inv _ h5.S_nonsing hG] at hb
  exact ⟨prop_3_1_a h hinv hG, hb⟩

/-- Hayashi, (3.5.14), p. 213: when `Ŝ` is nonsingular the estimated sandwich (3.5.2) with
`Ŵ = Ŝ⁻¹` is `(S_xz'Ŝ⁻¹S_xz)⁻¹`, and under Assumptions 3.1–3.5 with `Ŝ →p S` it converges to
`Avar(δ̂(Ŝ⁻¹)) = (Σ_xz'S⁻¹Σ_xz)⁻¹`. -/
theorem eq_3_5_14 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    (∀ n ω, (Shat n ω).det ≠ 0 →
      ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 →
      sandwich (sxz x z n ω) (Shat n ω)⁻¹ (Shat n ω) =
        ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) ∧
    PlimMat P (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹)
      ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ := by
  have hG := (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).det_pos.ne'
  exact ⟨fun n ω h1 h2 => gEff_sandwich_inv _ h1 h2,
    cmt_plimMat_inv (gasy_plim_Q (gset_plim_sxz h) (cmt_plimMat_inv hS h5.S_nonsing)) hG⟩

/-- Hayashi, (3.5.15), p. 213: the efficient GMM `t`-ratio
`tₗ = √n(δ̂ₗ(Ŝ⁻¹) − δ̄ₗ)/√(((S_xz'Ŝ⁻¹S_xz)⁻¹)ₗₗ)` is asymptotically `N(0, 1)` under
`H₀ : δₗ = δ̄ₗ`. -/
theorem eq_3_5_15 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution (tStat (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) j (δ j))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hG := gasy_QW_posDef (gset_smat_posDef h5).inv h.rank
  refine gtest_t hG.inv (eq_3_5_13 h h5 hS hSm).2 (eq_3_5_14 h h5 hS).2 (fun n => ?_) j
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (hSm n))) hA)

/-- Hayashi, (3.5.16), p. 213: the efficient GMM Wald statistic
`W = n(Rδ̂(Ŝ⁻¹) − r)'{R(S_xz'Ŝ⁻¹S_xz)⁻¹R'}⁻¹(Rδ̂(Ŝ⁻¹) − r)` (the linear case of (3.5.16)) is
asymptotically `χ²(#r)` under `H₀ : Rδ = r`. -/
theorem eq_3_5_16 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹)) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hG := gasy_QW_posDef (gset_smat_posDef h5).inv h.rank
  refine gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x
    (fun n => setup_measurable_inv.comp (hSm n))) hG.inv (eq_3_5_13 h h5 hS hSm).2
    (eq_3_5_14 h h5 hS).2 (fun n => ?_) R hR r h0
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (hSm n))) hA)

/-- Hayashi, p. 213, the **two-step efficient GMM procedure**: under Assumptions 3.1–3.6, take
any measurable `Ŵ →p W` (symmetric, `Σ'WΣ` nonsingular; e.g. `Ŵ = S_xx⁻¹`), compute the residuals
from `δ̂(Ŵ)` and `Ŝ` by (3.5.10) (Step 1); then `δ̂(Ŝ⁻¹)` (Step 2) is consistent, asymptotically
normal and efficient: `√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem gEff_two_step {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n))
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    PlimMat P (sHatG y z x (gmmEst y z x What)) (smatG P y z x δ) ∧
    TendstoInMeasure P (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹))
      atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) := by
  have hS := prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36 h5.g_sq
    (prop_3_1_a h hW hQ)
  have hSm := gestS_measurable h.meas_y h.meas_z h.meas_x
    (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
  exact ⟨hS, eq_3_5_13 h h5 hS hSm⟩

/-- Hayashi, **Review Question 3.5.4** (p. 216, three-step GMM): recomputing `Ŝ` by (3.5.10)
from the residuals of any consistent (measurable) second-step estimator `δ̂₂` again gives a
consistent `Ŝ` (Proposition 3.4), so the third-step estimator `δ̂(Ŝ⁻¹)` is consistent,
asymptotically normal and efficient, with the same `Avar = (Σ'S⁻¹Σ)⁻¹`: the asymptotic
distribution depends on `Ŵ` only through its limit. -/
theorem review_3_5_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {δ₂ : ℕ → Ω → EuclideanSpace ℝ l} (hδm : ∀ n, Measurable (δ₂ n))
    (hδ : TendstoInMeasure P δ₂ atTop (fun _ => δ)) :
    TendstoInMeasure P (gmmEst y z x (fun n ω => (sHatG y z x δ₂ n ω)⁻¹)) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x δ₂ n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ *
        sigmaXZ P x z)⁻¹) :=
  eq_3_5_13 h h5 (prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36 h5.g_sq hδ)
    (gestS_measurable h.meas_y h.meas_z h.meas_x hδm)

end Hayashi.SingleEquationGMM
