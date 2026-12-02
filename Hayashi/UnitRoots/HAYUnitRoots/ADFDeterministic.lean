/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFRegression

/-!
# The augmented autoregression with deterministic regressors: Frisch–Waugh

Hayashi, *Econometrics*, §9.4, pp. 595–597, and Analytical Exercise 5 (p. 610, hint): the
augmented autoregression with intercept (9.4.33) or with intercept and trend (9.4.36) is the
regression of `y_t` on `[D ⋮ Z ⋮ y_{t−1}]` with deterministic regressors `D` (`adfDesignD`). By
the Frisch–Waugh theorem (Hayashi, Analytical Exercise 1.4, `fwl`) its estimates of
`(ζ, ρ)` are those of the regression of `M_D y` on `[M_D Z ⋮ M_D y_{t−1}]`, `M_D` the
annihilator of `D`, and the corresponding block of `(X'X)⁻¹` is the inverse of the transformed
`X'X` (partitioned inverse, `part_inv_block_22`). Hence:

* `adfd_coef_eq`: `ρ̂`, `ζ̂` of the full regression are those of the transformed regression (for
  every sample: when the transformed `X'X` is singular, so is the full one, and both estimates are
  the `0` of the Lean inverse);
* `adfd_t_eq`: the `t`-value of the full regression is the transformed one times
  `√((n − K − d)/(n − K))` (`K = p + 1` stochastic regressors, `d` deterministic ones), the
  degrees-of-freedom correction of `s²`;
* `adfd_gram_det`: `det X'X = det(D'D) · det(X̃'X̃)`.
-/

namespace Hayashi.UnitRoots

open Finset
open Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
open scoped Matrix

variable {n κ d : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Fintype d]
  [DecidableEq d]

omit [DecidableEq n] [Fintype κ] [DecidableEq κ] in
/-- `M [Z ⋮ L] = [MZ ⋮ ML]`. -/
theorem adfd_mul_design (M : Matrix n n ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) :
    M * adfDesign Z L = adfDesign (M * Z) (M *ᵥ L) := by
  rw [adfDesign, Matrix.mul_fromCols, ← Matrix.replicateCol_mulVec]
  rfl

/-- Hayashi, (9.4.33) and (9.4.36), pp. 595–597: the design `[D ⋮ Z ⋮ y_{t−1}]` with the
deterministic regressors `D` first. -/
noncomputable def adfDesignD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) :
    Matrix n (d ⊕ (κ ⊕ Fin 1)) ℝ :=
  Matrix.fromCols D (adfDesign Z L)

/-- The OLS `ρ̂` of the regression with deterministic regressors. -/
noncomputable def adfRhoD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  olsCoef (adfDesignD D Z L) Y (Sum.inr (Sum.inr 0))

/-- The OLS `ζ̂` of the regression with deterministic regressors. -/
noncomputable def adfZetaD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : κ → ℝ :=
  fun j => olsCoef (adfDesignD D Z L) Y (Sum.inr (Sum.inl j))

/-- The `t`-value for `ρ = 1` in the regression with deterministic regressors. -/
noncomputable def adfTD (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) : ℝ :=
  (adfRhoD D Z L Y - 1) / (√(olsS2 (adfDesignD D Z L) Y) *
    √((((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr (Sum.inr 0))
      (Sum.inr (Sum.inr 0))))

omit [Fintype κ] [DecidableEq κ] in
/-- `X'X` of the full design in blocks, and the Schur complement of `D'D` is `X̃'X̃` for
`X̃ = M_D [Z ⋮ L]`. -/
theorem adfd_schur (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ) (hD : (Dᵀ * D).det ≠ 0) :
    (adfDesignD D Z L)ᵀ * adfDesignD D Z L = Matrix.fromBlocks (Dᵀ * D) (Dᵀ * adfDesign Z L)
      ((adfDesign Z L)ᵀ * D) ((adfDesign Z L)ᵀ * adfDesign Z L) ∧
    (adfDesign Z L)ᵀ * adfDesign Z L - (adfDesign Z L)ᵀ * D * (Dᵀ * D)⁻¹ *
        (Dᵀ * adfDesign Z L) =
      (adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ * adfDesign (annMat D * Z) (annMat D *ᵥ L) := by
  refine ⟨by rw [adfDesignD, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols], ?_⟩
  rw [← adfd_mul_design, Matrix.transpose_mul, idem_annMat_transpose,
    Matrix.mul_assoc ((adfDesign Z L)ᵀ) (annMat D), ← Matrix.mul_assoc (annMat D) (annMat D),
    idem_annMat_idempotent D hD, annMat, projMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- `det X'X = det(D'D) · det(X̃'X̃)`. -/
theorem adfd_gram_det (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L : n → ℝ)
    (hD : (Dᵀ * D).det ≠ 0) :
    ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det = (Dᵀ * D).det *
      ((adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ *
        adfDesign (annMat D * Z) (annMat D *ᵥ L)).det := by
  obtain ⟨h1, h2⟩ := adfd_schur D Z L hD
  rw [h1]
  let _ : Invertible (Dᵀ * D) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hD)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, h2]

/-- **Frisch–Waugh for the augmented autoregression** (Hayashi, Analytical Exercise 5 hint,
p. 610): the estimates of `(ζ, ρ)` with deterministic regressors `D` are those of the regression
of `M_D Y` on `[M_D Z ⋮ M_D L]`, and the `(ζ, ρ)` block of `(X'X)⁻¹` is `(X̃'X̃)⁻¹`. -/
theorem adfd_coef_eq (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ)
    (hD : (Dᵀ * D).det ≠ 0) :
    (∀ i, olsCoef (adfDesignD D Z L) Y (Sum.inr i) =
      olsCoef (adfDesign (annMat D * Z) (annMat D *ᵥ L)) (annMat D *ᵥ Y) i) ∧
    ∀ i i', (((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr i) (Sum.inr i') =
      (((adfDesign (annMat D * Z) (annMat D *ᵥ L))ᵀ *
        adfDesign (annMat D * Z) (annMat D *ᵥ L))⁻¹) i i' := by
  set X₂ := adfDesign Z L with hX₂
  set Xt := adfDesign (annMat D * Z) (annMat D *ᵥ L) with hXt
  by_cases hX : (Xtᵀ * Xt).det = 0
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det = 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt, hX, mul_zero]
    have hi1 := Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hfull]; exact not_isUnit_zero)
    have hi2 := Matrix.nonsing_inv_apply_not_isUnit (Xtᵀ * Xt)
      (by rw [hX]; exact not_isUnit_zero)
    refine ⟨fun i => ?_, fun i i' => ?_⟩
    · simp only [olsCoef, hi1, hi2, Matrix.zero_mulVec, Pi.zero_apply]
    · rw [hi1, hi2]; rfl
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det ≠ 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt]; exact mul_ne_zero hD hX
    obtain ⟨h1, h2⟩ := adfd_schur D Z L hD
    refine ⟨fun i => ?_, fun i i' => ?_⟩
    · have h := congrFun (fwl D X₂ hD hfull Y).1 i
      rw [adfd_mul_design] at h
      exact h
    · have hb := part_inv_block_22 (Dᵀ * D) (Dᵀ * X₂) (X₂ᵀ * D) (X₂ᵀ * X₂) hD
        (by rw [h2, ← hXt]; exact hX)
      rw [h2] at hb
      have e : (((adfDesignD D Z L)ᵀ * adfDesignD D Z L)⁻¹) (Sum.inr i) (Sum.inr i') =
          (Matrix.fromBlocks (Dᵀ * D) (Dᵀ * X₂) (X₂ᵀ * D) (X₂ᵀ * X₂))⁻¹.toBlocks₂₂ i i' := by
        rw [h1]; rfl
      rw [e, hb]

/-- The `t`-value with deterministic regressors is the transformed `t`-value times the
degrees-of-freedom factor `√((n − K − d)/(n − K))`, `K = card κ + 1`, `d = card d`. -/
theorem adfd_t_eq (D : Matrix n d ℝ) (Z : Matrix n κ ℝ) (L Y : n → ℝ) (hD : (Dᵀ * D).det ≠ 0)
    (hn : Fintype.card κ + 1 + Fintype.card d < Fintype.card n) :
    adfTD D Z L Y = adfTStat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) *
      √(((Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d) /
        ((Fintype.card n : ℝ) - (Fintype.card κ + 1))) := by
  set Xt := adfDesign (annMat D * Z) (annMat D *ᵥ L) with hXt
  obtain ⟨hc, hi⟩ := adfd_coef_eq D Z L Y hD
  have hρ : adfRhoD D Z L Y = adfRhoHat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) :=
    hc (Sum.inr 0)
  have hv := hi (Sum.inr 0) (Sum.inr 0)
  unfold adfTD adfTStat
  rw [hρ, hv]
  set v := ((Xtᵀ * Xt)⁻¹) (Sum.inr 0) (Sum.inr 0)
  set r := adfRhoHat (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) - 1
  have hN1 : (0 : ℝ) < (Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d := by
    have : ((Fintype.card κ + 1 + Fintype.card d : ℕ) : ℝ) < Fintype.card n := by exact_mod_cast hn
    push_cast at this; linarith
  have hN2 : (0 : ℝ) < (Fintype.card n : ℝ) - (Fintype.card κ + 1) := by
    have := (Nat.cast_nonneg (α := ℝ) (Fintype.card d)); linarith
  by_cases hX : (Xtᵀ * Xt).det = 0
  · have hv0 : v = 0 := by
      have := Matrix.nonsing_inv_apply_not_isUnit (Xtᵀ * Xt) (by rw [hX]; exact not_isUnit_zero)
      simp only [v, this, Matrix.zero_apply]
    simp [hv0]
  · have hfull : ((adfDesignD D Z L)ᵀ * adfDesignD D Z L).det ≠ 0 := by
      rw [adfd_gram_det D Z L hD, ← hXt]; exact mul_ne_zero hD hX
    have he := (fwl D (adfDesign Z L) hD hfull Y).2
    rw [adfd_mul_design] at he
    have he' : olsResid (adfDesignD D Z L) Y = olsResid Xt (annMat D *ᵥ Y) := he.symm
    have hs : olsS2 (adfDesignD D Z L) Y = adfS2 (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) *
        (((Fintype.card n : ℝ) - (Fintype.card κ + 1)) /
          ((Fintype.card n : ℝ) - (Fintype.card κ + 1) - Fintype.card d)) := by
      unfold adfS2 olsS2
      rw [he']
      simp only [Fintype.card_sum, Fintype.card_unique, Nat.cast_add, Nat.cast_one]
      set E := olsResid Xt (annMat D *ᵥ Y) ⬝ᵥ olsResid Xt (annMat D *ᵥ Y)
      set a : ℝ := (Fintype.card n : ℝ) - (Fintype.card κ + 1)
      rw [show (Fintype.card n : ℝ) - (Fintype.card d + (Fintype.card κ + 1)) =
        a - Fintype.card d by ring, div_mul_div_comm, mul_comm a,
        mul_div_mul_right _ _ hN2.ne']
    rw [hs]
    have hs0 : 0 ≤ adfS2 (annMat D * Z) (annMat D *ᵥ L) (annMat D *ᵥ Y) := by
      unfold adfS2 olsS2
      refine div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
      simp only [Fintype.card_sum, Fintype.card_unique, Nat.cast_add, Nat.cast_one]
      linarith
    rw [Real.sqrt_mul hs0, Real.sqrt_div' _ hN1.le, Real.sqrt_div' _ hN2.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

end Hayashi.UnitRoots
