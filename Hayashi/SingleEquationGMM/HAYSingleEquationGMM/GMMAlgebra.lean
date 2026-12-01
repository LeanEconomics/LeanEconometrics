/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Setup
import EMFExtremumEstimators.Trinity

/-!
# The algebra of the GMM estimator

Hayashi, *Econometrics* (2000), §3.4, pp. 204–208, with Analytical Exercise 8(b) (p. 248).

Proved, for an arbitrary `K × L` matrix `A` (the book's `S_xz`), weighting matrix `W` and vector
`b` (the book's `s_xy`):
* the first-order condition (3.4.7) holds at `δ̂ = (A'WA)⁻¹A'Wb` (3.4.8) and has no other
  solution when `A'WA` is nonsingular (`eq_3_4_7`, `galg_foc_unique`);
* the exact decomposition `J(δ̃) = J(δ̂) + n(δ̂ − δ̃)'A'WA(δ̂ − δ̃)` for symmetric `W`
  (`galg_jStat_decomp`, the identity of Analytical Exercise 8(b)), hence `δ̂` is the unique
  minimiser of `J` (Definition 3.1, (3.4.5) and (3.4.8): `eq_3_4_8`, `galg_argmin_unique`) when
  `W` is positive semidefinite and `A'WA` nonsingular;
* the IV estimator (3.4.4) is the GMM estimator when `K = L` (`eq_3_4_4`) and the minimised
  `J` is then `0` (`galg_just_identified_J`);
* the sampling error (3.4.11) (`eq_3_4_11`) and its all-sample form for the data
  (`galg_gmmEst_sub`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.ExtremumEstimators

variable {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [DecidableEq k] [DecidableEq l] in
/-- The Euclidean inner product is the dot product of the coordinates. -/
theorem galg_inner_eq (u v : EuclideanSpace ℝ k) : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

omit [DecidableEq k] in
/-- `δ̂` in coordinates: `(A'WA)⁻¹A'Wb`. -/
theorem galg_gmmCoef_ofLp (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) :
    (gmmCoef A W b).ofLp =
      (A.transpose * W * A)⁻¹ *ᵥ (A.transpose *ᵥ (W *ᵥ b.ofLp)) := by
  simp [gmmCoef, mulVecE, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq k] in
/-- `MA = I` for `M = (A'WA)⁻¹A'W` when `A'WA` is nonsingular. -/
theorem galg_M_mul (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0) :
    (A.transpose * W * A)⁻¹ * A.transpose * W * A = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ)]

omit [DecidableEq k] in
/-- Hayashi, (3.4.7), p. 207: the first-order condition `A'Wb = A'WA δ̂` holds at
`δ̂ = (A'WA)⁻¹A'Wb` when `A'WA` is nonsingular. -/
theorem eq_3_4_7 (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (b : EuclideanSpace ℝ k) :
    A.transpose *ᵥ (W *ᵥ b.ofLp) = (A.transpose * W * A) *ᵥ (gmmCoef A W b).ofLp := by
  rw [galg_gmmCoef_ofLp]
  conv_rhs => rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ),
    Matrix.one_mulVec]

omit [DecidableEq k] in
/-- Hayashi, p. 207: when `A'WA` is nonsingular, (3.4.8) is the only solution of (3.4.7). -/
theorem galg_foc_unique (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l)
    (hd : A.transpose *ᵥ (W *ᵥ b.ofLp) = (A.transpose * W * A) *ᵥ d.ofLp) :
    d = gmmCoef A W b := by
  have h := eq_3_4_7 A W hQ b
  rw [h] at hd
  have h2 := congrArg (fun v => (A.transpose * W * A)⁻¹ *ᵥ v) hd
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ),
    Matrix.one_mulVec] at h2
  exact (WithLp.ofLp_injective 2 h2).symm

omit [DecidableEq k] in
/-- The residual moments at `δ̂` are orthogonal to the columns of `WA`:
`A'W(b − Aδ̂) = 0`. -/
theorem galg_foc_resid (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) :
    A.transpose *ᵥ (W *ᵥ (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp)) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, eq_3_4_7 A W hQ b]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_self]

omit [DecidableEq k] in
/-- The core quadratic decomposition: for symmetric `W` and nonsingular `A'WA`,
`(b − Ad)'W(b − Ad) = (b − Aδ̂)'W(b − Aδ̂) + (δ̂ − d)'A'WA(δ̂ − d)`. -/
theorem galg_quad_decomp (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : l → ℝ) :
    (b.ofLp - A *ᵥ d) ⬝ᵥ (W *ᵥ (b.ofLp - A *ᵥ d)) =
      (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp) ⬝ᵥ (W *ᵥ (b.ofLp - A *ᵥ (gmmCoef A W b).ofLp)) +
        ((gmmCoef A W b).ofLp - d) ⬝ᵥ ((A.transpose * W * A) *ᵥ ((gmmCoef A W b).ofLp - d)) := by
  set e := (gmmCoef A W b).ofLp
  set u := b.ofLp - A *ᵥ e
  set v := e - d
  have hsplit : b.ofLp - A *ᵥ d = u + A *ᵥ v := by
    simp only [u, v, Matrix.mulVec_sub]
    abel
  have h0 : A.transpose *ᵥ (W *ᵥ u) = 0 := galg_foc_resid A W hQ b
  have hc1 : (A *ᵥ v) ⬝ᵥ (W *ᵥ u) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0,
      zero_dotProduct]
  have hc2 : u ⬝ᵥ (W *ᵥ (A *ᵥ v)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW, dotProduct_comm]
    exact hc1
  have hq : (A *ᵥ v) ⬝ᵥ (W *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((A.transpose * W * A) *ᵥ v) := by
    have e1 : (A *ᵥ v) ⬝ᵥ (W *ᵥ (A *ᵥ v)) = v ⬝ᵥ (A.transpose *ᵥ (W *ᵥ (A *ᵥ v))) := by
      rw [Matrix.dotProduct_mulVec v A.transpose, Matrix.vecMul_transpose]
    rw [e1]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc1, hc2, hq]
  ring

omit [DecidableEq k] in
/-- Hayashi, Analytical Exercise 8(b) (p. 248) for an arbitrary `δ̃` and symmetric `W`:
`J(δ̃, W) = J(δ̂(W), W) + n(δ̂(W) − δ̃)'(S_xz'WS_xz)(δ̂(W) − δ̃)`. -/
theorem galg_jStat_decomp (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l) :
    jStat c A W b d = jStat c A W b (gmmCoef A W b) +
      c * inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A) (gmmCoef A W b - d)) := by
  simp only [jStat, galg_inner_eq, mulVecE, WithLp.ofLp_sub]
  rw [galg_quad_decomp A W hW hQ b d.ofLp]
  ring

omit [DecidableEq k] in
/-- Hayashi, Definition 3.1, (3.4.5) and (3.4.8), pp. 206–207: if `W` is positive semidefinite
and `A'WA` nonsingular, `δ̂ = (A'WA)⁻¹A'Wb` minimises `J(·, W)` (for any `c = n ≥ 0`). -/
theorem eq_3_4_8 {c : ℝ} (hc : 0 ≤ c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k)
    (d : EuclideanSpace ℝ l) : jStat c A W b (gmmCoef A W b) ≤ jStat c A W b d := by
  have hWt : W.transpose = W := by
    have := hW.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [galg_jStat_decomp c A W hWt hQ b d, le_add_iff_nonneg_right]
  refine mul_nonneg hc ?_
  have hpsd : (A.transpose * W * A).PosSemidef := by
    have := hW.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [galg_inner_eq]
  simp only [mulVecE, WithLp.ofLp_toLp]
  have := hpsd.dotProduct_mulVec_nonneg (gmmCoef A W b - d).ofLp
  simpa using this

omit [DecidableEq k] in
/-- Hayashi, p. 207: the minimiser is unique. If `W` is positive semidefinite, `A'WA`
nonsingular and `c = n > 0`, then `J(d, W) = J(δ̂, W)` forces `d = δ̂`. -/
theorem galg_argmin_unique {c : ℝ} (hc : 0 < c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k)
    (d : EuclideanSpace ℝ l) (hd : jStat c A W b d ≤ jStat c A W b (gmmCoef A W b)) :
    d = gmmCoef A W b := by
  have hWt : W.transpose = W := by
    have := hW.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpd : (A.transpose * W * A).PosDef := by
    have hpsd : (A.transpose * W * A).PosSemidef := by
      have := hW.conjTranspose_mul_mul_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact hpsd.posDef_iff_det_ne_zero.2 hQ
  rw [galg_jStat_decomp c A W hWt hQ b d] at hd
  have hq : inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A) (gmmCoef A W b - d))
      ≤ 0 := by
    have : c * inner ℝ (gmmCoef A W b - d) (mulVecE (A.transpose * W * A)
        (gmmCoef A W b - d)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hc
  by_contra hne
  have hv : (gmmCoef A W b - d).ofLp ≠ 0 := by
    intro h0
    apply hne
    have : gmmCoef A W b - d = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    exact (sub_eq_zero.1 this).symm
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [galg_inner_eq] at hq
  simp only [mulVecE, WithLp.ofLp_toLp, star_trivial] at hq hpos
  linarith

/-- Hayashi, (3.4.4) and p. 207: when `K = L` and `A = S_xz` and `W` are nonsingular, the GMM
estimator (3.4.8) is the IV estimator `δ̂_IV = S_xz⁻¹s_xy`. -/
theorem eq_3_4_4 (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) : gmmCoef A W b = mulVecE A⁻¹ b := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hAt : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have hinv : (A.transpose * W * A)⁻¹ = A⁻¹ * W⁻¹ * A.transpose⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [gmmCoef, hinv]
  congr 1
  rw [show A⁻¹ * W⁻¹ * A.transpose⁻¹ * A.transpose * W =
      A⁻¹ * W⁻¹ * (A.transpose⁻¹ * A.transpose) * W by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hWu, Matrix.mul_one]

/-- Hayashi, **Review Question 3.4.2** (p. 207): if the equation is just identified (`K = L`,
`S_xz` and `W` nonsingular), the minimised `J(δ̂(W), W)` is `0`. -/
theorem galg_just_identified_J (c : ℝ) (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) : jStat c A W b (gmmCoef A W b) = 0 := by
  rw [eq_3_4_4 A W hA hW b]
  have h : b - mulVecE A (mulVecE A⁻¹ b) = 0 := by
    rw [an_mulVecE_mulVecE, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), an_one_mulVecE,
      sub_self]
  simp [jStat, h]

omit [DecidableEq k] in
/-- Hayashi, (3.4.11), p. 207: if `b = Aδ + ḡ` (3.4.9) and `A'WA` is nonsingular, then
`δ̂ − δ = (A'WA)⁻¹A'Wḡ`. -/
theorem eq_3_4_11 (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (δ : EuclideanSpace ℝ l) (g : EuclideanSpace ℝ k) :
    gmmCoef A W (mulVecE A δ + g) - δ = mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W) g := by
  rw [gmmCoef, trin_mulVecE_add, an_mulVecE_mulVecE, galg_M_mul A W hQ, an_one_mulVecE]
  abel

omit [DecidableEq k] in
/-- The sampling error in a form valid for every `A`: `δ̂ − δ = Mḡ + (MA − I)δ` with
`M = (A'WA)⁻¹A'W` (the second term vanishes when `A'WA` is nonsingular). -/
theorem galg_coef_sub (A : Matrix k l ℝ) (W : Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (g : EuclideanSpace ℝ k) :
    gmmCoef A W (mulVecE A δ + g) - δ =
      mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W) g +
        mulVecE ((A.transpose * W * A)⁻¹ * A.transpose * W * A - 1) δ := by
  rw [gmmCoef, trin_mulVecE_add, an_mulVecE_mulVecE, slutsky_mulVecE_sub, an_one_mulVecE]
  abel

omit [DecidableEq k] in
/-- Hayashi, (3.4.11), p. 207, for the data, valid for every sample:
`δ̂(Ŵ) − δ = M̂ḡ + (M̂S_xz − I)δ`, `M̂ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵ`. -/
theorem galg_gmmEst_sub {Ω : Type*} (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) :
    gmmEst y z x What n ω - δ =
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω) (gbarG y z x δ n ω) +
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω * sxz x z n ω - 1) δ := by
  rw [gmmEst, eq_3_4_9 y z x δ n ω, galg_coef_sub]

end Hayashi.SingleEquationGMM
