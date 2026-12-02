/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.AugmentedDF
import HAYFiniteSampleOLS.Partitioned
import EMFMatrixAlgebra.Partitioned

/-!
# The augmented autoregression: OLS algebra under the unit-root null

Hayashi, *Econometrics*, §9.4, pp. 586–591: the OLS estimate of the augmented autoregression
(9.4.3), `y_t = ρ y_{t−1} + ζ_1 Δy_{t−1} + ⋯ + ζ_p Δy_{t−p} + ε_t`, its sampling error
(9.4.8)–(9.4.11) with the scaling `Υ_T = diag(T, √T, …, √T)` of (9.4.12), the `t`-value
(9.4.23), and the standard error of regression.

The regression is written for an arbitrary design: `n` observations, the lagged changes as a
matrix `Z` (columns indexed by `κ`, `p` of them in the book) and the lagged level as a vector `L`,
so that the same algebra serves the regressions with intercept and trend (Props 9.7–9.8) after
the deterministic regressors have been partialled out. The design is `X = [Z ⋮ L]` (`adfDesign`):
the level regressor is placed last, which only relabels the coefficients (the book's `ρ̂` is
`adfRhoHat`, its `ζ̂` is `adfZetaHat`).

With `c = n` (the sample size `T`), the rescaled moments of (9.4.13) are
`a = c⁻² L'L`, `b = c⁻¹ L'ε` (the first element of `c_T`), `m = c⁻¹ Z'L` (√T times the
off-diagonal block of `A_T`), `G = c⁻¹ Z'Z` (the lower-right block of `A_T`), `v = c⁻¹ Z'ε`.
Under the null `Y = L + Zζ + ε` (`ρ = 1`) the normal equations give, wherever `G` and the
Schur complement `a − c⁻¹ m'G⁻¹m` are nonsingular (`adf_ols_null`):

* `X'X` is nonsingular;
* `T(ρ̂ − 1) = (b − m'G⁻¹v)/(a − T⁻¹ m'G⁻¹m)`, the first row of `A_T⁻¹ c_T` (9.4.10);
* `ζ̂ − ζ = G⁻¹(v − (ρ̂ − 1) m)`;
* the `(ρ, ρ)` element of `(X'X)⁻¹` is `1/(T² (a − T⁻¹ m'G⁻¹m))`, so that
  `t = T(ρ̂ − 1) √(a − T⁻¹m'G⁻¹m)/s` (9.4.23);
* `e'e = ε'ε − T v'(ζ̂ − ζ) − T b (ρ̂ − 1)`.

The proofs use the partitioned normal equations (Hayashi, Analytical Exercise 1.4(a),
`fwl_normal_equations`), the Schur-complement determinant and the partitioned inverse
(`part_inv_block_22`).
-/

namespace Hayashi.UnitRoots

open Finset
open Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
open scoped Matrix

variable {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]

/-- Hayashi, (9.4.7), p. 587: the design `X = [Z ⋮ L]` of the augmented autoregression, lagged
changes `Z` first and the lagged level `L` last. -/
noncomputable def adfDesign (Z : Matrix n κ ℝ) (L : n → ℝ) : Matrix n (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols Z (Matrix.replicateCol (Fin 1) L)

/-- Hayashi, (9.4.8), p. 587: the OLS estimate `ρ̂` of the coefficient of `y_{t−1}`. -/
noncomputable def adfRhoHat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  olsCoef (adfDesign Z L) Y (Sum.inr 0)

/-- Hayashi, (9.4.8), p. 587: the OLS estimates `ζ̂_j` of the coefficients of the lagged
changes. -/
noncomputable def adfZetaHat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : κ → ℝ :=
  fun j => olsCoef (adfDesign Z L) Y (Sum.inl j)

/-- Hayashi, p. 591: the OLS `s² = e'e/(T − K)` of the augmented autoregression. -/
noncomputable def adfS2 (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ := olsS2 (adfDesign Z L) Y

/-- Hayashi, (9.4.23), p. 591: the `t`-value for `ρ = 1`,
`(ρ̂ − 1)/(s √((ρ, ρ) element of (X'X)⁻¹))`. -/
noncomputable def adfTStat (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  (adfRhoHat Z L Y - 1) / (√(adfS2 Z L Y) *
    √((((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0)))

/-- Hayashi, (9.4.13), p. 588: `G = T⁻¹ Σ z_t z_t'`, the lower-right block of `A_T`. -/
noncomputable def adfG (Z : Matrix n κ ℝ) : Matrix κ κ ℝ := (Fintype.card n : ℝ)⁻¹ • (Zᵀ * Z)

/-- Hayashi, (9.4.13), p. 588: `T⁻¹ Σ z_t w_t` (for `w = L`, `√T` times the off-diagonal block
of `A_T`; for `w = ε`, `T^{−1/2}` times the second block of `c_T`). -/
noncomputable def adfM (Z : Matrix n κ ℝ) (w : n → ℝ) : κ → ℝ :=
  (Fintype.card n : ℝ)⁻¹ • (Zᵀ *ᵥ w)

/-- Hayashi, (9.4.13), p. 588: the `(1, 1)` element `T⁻² Σ y_{t−1}²` of `A_T`. -/
noncomputable def adfA (L : n → ℝ) : ℝ := ((Fintype.card n : ℝ) ^ 2)⁻¹ * (L ⬝ᵥ L)

/-- Hayashi, (9.4.13), p. 588: the first element `T⁻¹ Σ y_{t−1} ε_t` of `c_T`. -/
noncomputable def adfB (L ε : n → ℝ) : ℝ := (Fintype.card n : ℝ)⁻¹ * (L ⬝ᵥ ε)

/-- The Schur complement `a − T⁻¹ m'G⁻¹m` (`T⁻²` times `y'M_Z y`). -/
noncomputable def adfDen (Z : Matrix n κ ℝ) (L : n → ℝ) : ℝ :=
  adfA L - (Fintype.card n : ℝ)⁻¹ * (adfM Z L ⬝ᵥ ((adfG Z)⁻¹ *ᵥ adfM Z L))

/-- `b − m'G⁻¹v` (`T⁻¹` times `y'M_Z ε`). -/
noncomputable def adfNum (Z : Matrix n κ ℝ) (L ε : n → ℝ) : ℝ :=
  adfB L ε - adfM Z L ⬝ᵥ ((adfG Z)⁻¹ *ᵥ adfM Z ε)

omit [Fintype κ] [DecidableEq κ] in
/-- `X'X` in blocks. -/
theorem adf_gram_eq (Z : Matrix n κ ℝ) (L : n → ℝ) :
    (adfDesign Z L)ᵀ * adfDesign Z L = Matrix.fromBlocks (Zᵀ * Z)
      (Zᵀ * Matrix.replicateCol (Fin 1) L) ((Matrix.replicateCol (Fin 1) L)ᵀ * Z)
      ((Matrix.replicateCol (Fin 1) L)ᵀ * Matrix.replicateCol (Fin 1) L) := by
  rw [adfDesign, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]

/-- A `1 × 1` matrix is the constant matrix of its entry, and its inverse has entry `x⁻¹`. -/
theorem adf_inv_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']

omit [DecidableEq κ] in
/-- `L'(Zδ) = (Z'L)'δ`. -/
theorem adf_dot_mulVec (Z : Matrix n κ ℝ) (L : n → ℝ) (δ : κ → ℝ) :
    L ⬝ᵥ (Z *ᵥ δ) = (Zᵀ *ᵥ L) ⬝ᵥ δ := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- **The augmented autoregression under the null** (Hayashi, (9.4.8)–(9.4.13), (9.4.23),
pp. 587–591). For `Y = L + Zζ + ε` (`ρ = 1`), `T = n > 0`, `det G ≠ 0` and Schur complement
`D = a − T⁻¹ m'G⁻¹m ≠ 0`: `X'X` is nonsingular, `T(ρ̂ − 1) = (b − m'G⁻¹v)/D`,
`ζ̂ − ζ = G⁻¹(v − (ρ̂ − 1)m)`, the `(ρ, ρ)` element of `(X'X)⁻¹` is `1/(T² D)`, and
`e'e = ε'ε − T v'(ζ̂ − ζ) − T b (ρ̂ − 1)`. -/
theorem adf_ols_null (Z : Matrix n κ ℝ) (L ε : n → ℝ) (ζ : κ → ℝ)
    (hn : 0 < Fintype.card n) (hG : (adfG Z).det ≠ 0) (hD : adfDen Z L ≠ 0) :
    ((adfDesign Z L)ᵀ * adfDesign Z L).det ≠ 0 ∧
      (Fintype.card n : ℝ) * (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) =
        adfNum Z L ε / adfDen Z L ∧
      adfZetaHat Z L (L + Z *ᵥ ζ + ε) - ζ = (adfG Z)⁻¹ *ᵥ
        (adfM Z ε - (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) • adfM Z L) ∧
      (((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0) =
        1 / ((Fintype.card n : ℝ) ^ 2 * adfDen Z L) ∧
      olsResid (adfDesign Z L) (L + Z *ᵥ ζ + ε) ⬝ᵥ olsResid (adfDesign Z L) (L + Z *ᵥ ζ + ε) =
        ε ⬝ᵥ ε - (Fintype.card n : ℝ) * (adfM Z ε ⬝ᵥ (adfZetaHat Z L (L + Z *ᵥ ζ + ε) - ζ)) -
          (Fintype.card n : ℝ) * adfB L ε * (adfRhoHat Z L (L + Z *ᵥ ζ + ε) - 1) := by
  set c : ℝ := (Fintype.card n : ℝ) with hc_def
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set S : Matrix κ κ ℝ := Zᵀ * Z with hS_def
  set Lc : Matrix n (Fin 1) ℝ := Matrix.replicateCol (Fin 1) L with hLc
  have hGS : adfG Z = c⁻¹ • S := rfl
  have hSdet : S.det ≠ 0 := by
    rw [hGS, Matrix.det_smul] at hG
    exact right_ne_zero_of_mul hG
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hSdet
  have hGinv : (adfG Z)⁻¹ = c • S⁻¹ := by
    rw [hGS]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hSu]
  set u : κ → ℝ := Zᵀ *ᵥ L with hu
  set w : κ → ℝ := Zᵀ *ᵥ ε with hw
  set K : ℝ := L ⬝ᵥ L - u ⬝ᵥ (S⁻¹ *ᵥ u) with hK
  have hDK : adfDen Z L = (c ^ 2)⁻¹ * K := by
    simp only [adfDen, adfA, adfM, hGinv, ← hu, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hK]
    field_simp
    ring
  have hNK : adfNum Z L ε = c⁻¹ * (L ⬝ᵥ ε - u ⬝ᵥ (S⁻¹ *ᵥ w)) := by
    simp only [adfNum, adfB, adfM, hGinv, ← hu, ← hw, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hKne : K ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDK
    exact hD hDK
  -- the Schur complement as a `1 × 1` matrix
  have hSc : (Lcᵀ * Lc - Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)) 0 0 = K := by
    have e1 : (Lcᵀ * Lc) 0 0 = L ⬝ᵥ L := by
      rw [hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mul_replicateCol_apply]
    have e2 : (Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)) 0 0 = u ⬝ᵥ (S⁻¹ *ᵥ u) := by
      rw [hLc, Matrix.transpose_replicateCol, ← Matrix.replicateCol_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
        ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol_apply,
        adf_dot_mulVec]
    rw [Matrix.sub_apply, e1, e2]
  have hScdet : (Lcᵀ * Lc - Lcᵀ * Z * S⁻¹ * (Zᵀ * Lc)).det ≠ 0 := by
    rw [Matrix.det_fin_one, hSc]; exact hKne
  have hXX := adf_gram_eq Z L
  have hdet : ((adfDesign Z L)ᵀ * adfDesign Z L).det ≠ 0 := by
    rw [hXX]
    let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hSu
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact mul_ne_zero hSdet hScdet
  -- the normal equations in blocks
  set Y := L + Z *ᵥ ζ + ε with hY
  set b := olsCoef (adfDesign Z L) Y with hb
  set r : ℝ := b (Sum.inr 0) - 1 with hr
  set δ : κ → ℝ := (b ∘ Sum.inl) - ζ with hδ
  obtain ⟨hn1, hn2⟩ := fwl_normal_equations Z Lc hdet Y
  change (Zᵀ * Z) *ᵥ (b ∘ Sum.inl) + (Zᵀ * Lc) *ᵥ (b ∘ Sum.inr) = Zᵀ *ᵥ Y at hn1
  change (Lcᵀ * Z) *ᵥ (b ∘ Sum.inl) + (Lcᵀ * Lc) *ᵥ (b ∘ Sum.inr) = Lcᵀ *ᵥ Y at hn2
  have hbinr : (b ∘ Sum.inr) = fun _ => b (Sum.inr 0) := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  have hZL : (Zᵀ * Lc) *ᵥ (b ∘ Sum.inr) = b (Sum.inr 0) • u := by
    rw [hbinr, ← Matrix.mulVec_mulVec, hLc]
    have : Matrix.replicateCol (Fin 1) L *ᵥ (fun _ => b (Sum.inr 0)) = b (Sum.inr 0) • L := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this, Matrix.mulVec_smul]
  have hE1 : S *ᵥ δ + r • u = w := by
    have h := hn1
    have e : Zᵀ *ᵥ Y = u + S *ᵥ ζ + w := by
      rw [hY, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [hZL, e] at h
    rw [hδ, Matrix.mulVec_sub, hr, sub_smul, one_smul]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  have hE2 : u ⬝ᵥ δ + r * (L ⬝ᵥ L) = L ⬝ᵥ ε := by
    have h := congrFun hn2 0
    have e1 : ((Lcᵀ * Z) *ᵥ (b ∘ Sum.inl)) 0 = L ⬝ᵥ (Z *ᵥ (b ∘ Sum.inl)) := by
      rw [← Matrix.mulVec_mulVec, hLc, Matrix.transpose_replicateCol,
        Matrix.replicateRow_mulVec_eq_const]
      rfl
    have e2 : ((Lcᵀ * Lc) *ᵥ (b ∘ Sum.inr)) 0 = b (Sum.inr 0) * (L ⬝ᵥ L) := by
      rw [hbinr, hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mul_replicateCol]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      ring
    have e3 : (Lcᵀ *ᵥ Y) 0 = L ⬝ᵥ L + L ⬝ᵥ (Z *ᵥ ζ) + L ⬝ᵥ ε := by
      rw [hLc, Matrix.transpose_replicateCol, Matrix.replicateRow_mulVec_eq_const]
      simp only [Function.const_apply, hY, dotProduct_add]
    rw [Pi.add_apply, e1, e2, e3, adf_dot_mulVec, adf_dot_mulVec] at h
    rw [hδ, dotProduct_sub, hr]
    linarith
  -- solve
  have hδeq : δ = S⁻¹ *ᵥ (w - r • u) := by
    rw [← hE1, add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSu,
      Matrix.one_mulVec]
  have hrK : r * K = L ⬝ᵥ ε - u ⬝ᵥ (S⁻¹ *ᵥ w) := by
    rw [hδeq, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hE2
    rw [hK]
    linarith
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · change c * r = _
    rw [hNK, hDK, ← hrK]
    field_simp
  · change δ = _
    rw [hδeq, hGinv]
    change S⁻¹ *ᵥ (w - r • u) = (c • S⁻¹) *ᵥ (c⁻¹ • w - r • c⁻¹ • u)
    rw [smul_comm r c⁻¹ u, ← smul_sub, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  · have hb22 := part_inv_block_22 S (Zᵀ * Lc) (Lcᵀ * Z) (Lcᵀ * Lc) hSdet hScdet
    have e : (((adfDesign Z L)ᵀ * adfDesign Z L)⁻¹) (Sum.inr 0) (Sum.inr 0) =
        (Matrix.fromBlocks S (Zᵀ * Lc) (Lcᵀ * Z) (Lcᵀ * Lc))⁻¹.toBlocks₂₂ 0 0 := by
      rw [hXX]; rfl
    rw [e, hb22, adf_inv_fin_one, hSc, hDK]
    field_simp
  · -- `e'e = e'ε` and `e = ε − Zδ − rL`
    set X := adfDesign Z L with hX
    have hne := (eq_1_2_3 X hdet Y).2
    have he : olsResid X Y = ε - Z *ᵥ δ - r • L := by
      have hcol : Matrix.replicateCol (Fin 1) L *ᵥ (b ∘ Sum.inr) = b (Sum.inr 0) • L := by
        rw [hbinr]; funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      have hXb : X *ᵥ b = Z *ᵥ (b ∘ Sum.inl) + b (Sum.inr 0) • L := by
        rw [hX, adfDesign, Matrix.fromCols_mulVec, hcol]
      have e0 : olsResid X Y = Y - X *ᵥ b := rfl
      rw [e0, hXb, hδ, hr, Matrix.mulVec_sub, sub_smul, one_smul, hY]
      abel
    have hee : olsResid X Y ⬝ᵥ olsResid X Y = olsResid X Y ⬝ᵥ ε := by
      have h1 : olsResid X Y ⬝ᵥ (X *ᵥ b) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hne, zero_dotProduct]
      have h2 : Y = X *ᵥ b + olsResid X Y := by rw [olsResid]; abel
      have h3 : olsResid X Y ⬝ᵥ Y = olsResid X Y ⬝ᵥ ε := by
        have hXc : X *ᵥ Sum.elim ζ (fun _ => 1) = L + Z *ᵥ ζ := by
          rw [hX, adfDesign, Matrix.fromCols_mulVec_sumElim]
          have : Matrix.replicateCol (Fin 1) L *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = L := by
            funext i; simp [Matrix.mulVec, dotProduct]
          rw [this, add_comm]
        have h4 : olsResid X Y ⬝ᵥ (X *ᵥ Sum.elim ζ (fun _ => 1)) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hne, zero_dotProduct]
        have hYeq : Y = X *ᵥ Sum.elim ζ (fun _ => 1) + ε := by rw [hXc]
        calc olsResid X Y ⬝ᵥ Y = olsResid X Y ⬝ᵥ (X *ᵥ Sum.elim ζ (fun _ => 1) + ε) := by
              rw [← hYeq]
          _ = olsResid X Y ⬝ᵥ ε := by rw [dotProduct_add, h4, zero_add]
      calc olsResid X Y ⬝ᵥ olsResid X Y = olsResid X Y ⬝ᵥ (Y - X *ᵥ b) := by
            rw [olsResid]
        _ = olsResid X Y ⬝ᵥ ε := by rw [dotProduct_sub, h1, sub_zero, h3]
    rw [hee, he, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (Z *ᵥ δ) ε, adf_dot_mulVec, adfM, adfB, smul_dotProduct, smul_eq_mul,
      dotProduct_comm L ε]
    change _ = ε ⬝ᵥ ε - c * (c⁻¹ * (w ⬝ᵥ δ)) - c * (c⁻¹ * (ε ⬝ᵥ L)) * r
    field_simp
    ring

end Hayashi.UnitRoots
