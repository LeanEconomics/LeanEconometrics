/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Estimators
import EMFMatrixAlgebra.Loewner

/-!
# Determinants of the 2SLS variance and the two-step residual (Hansen §§12.17–12.18)

Hansen, *Econometrics* (2022), §12.17, pp. 354–355, and §12.18, p. 356.

* `var_rotation` (p. 354): `V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` is invariant to `Z ↦ CZ`, `C`
  nonsingular (`Q_ZZ ↦ CQ_ZZC'`, `Q_ZX ↦ CQ_ZX`).
* `var_more_instruments` (pp. 354–355): with uncorrelated instrument blocks `Z = (Z_a, Z_b)`
  (`E[ZZ']` block diagonal), `Q_XZQ_ZZ⁻¹Q_ZX = Q_XaQ_a⁻¹Q_aX + Q_XbQ_b⁻¹Q_bX`, so
  `avar[β̂] ≤ avar[β̂_a]` in the Loewner order, with a nonzero difference when `E[Z_bX'] ≠ 0`
  (F1's `loewner_inv_antitone`).
* (12.41) (`eq_12_41`): the second-stage residual of the two-step computation is
  `v̂ = ê + Ûβ̂_2sls` (`Û = X − X̂`), not the 2SLS residual `ê`.
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 354: `V⁰_β` is invariant to rotations of the instruments: for `C` nonsingular,
`(CQ_ZX)'(CQ_ZZC')⁻¹(CQ_ZX) = Q_XZQ_ZZ⁻¹Q_ZX`. -/
theorem var_rotation (A : Matrix l k ℝ) (Q : Matrix l l ℝ) (hQ : Q.det ≠ 0)
    (C : Matrix l l ℝ) (hC : C.det ≠ 0) :
    (C * A)ᵀ * (C * Q * Cᵀ)⁻¹ * (C * A) = Aᵀ * Q⁻¹ * A := by
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCt : IsUnit Cᵀ.det := by rwa [det_transpose]
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul]
  calc Aᵀ * Cᵀ * (Cᵀ⁻¹ * (Q⁻¹ * C⁻¹)) * (C * A)
      = Aᵀ * (Cᵀ * Cᵀ⁻¹) * Q⁻¹ * (C⁻¹ * C) * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * Q⁻¹ * A := by
      rw [Matrix.mul_nonsing_inv _ hCt, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one,
        Matrix.mul_one]

/-- Hansen, pp. 354–355: with `E[ZZ'] = diag(Q_a, Q_b)` (uncorrelated instrument blocks) and
`Q_ZX = [Q_aX; Q_bX]`, `Q_XZQ_ZZ⁻¹Q_ZX = Q_XaQ_a⁻¹Q_aX + Q_XbQ_b⁻¹Q_bX`; if `Q_a`, `Q_b > 0`,
`σ² > 0` and `Q_XaQ_a⁻¹Q_aX > 0`, then
`avar[β̂] = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ² ≤ (Q_XaQ_a⁻¹Q_aX)⁻¹σ² = avar[β̂_a]`, and the two differ when
`Q_bX ≠ 0`. -/
theorem var_more_instruments {la lb : Type*} [Fintype la] [DecidableEq la] [Fintype lb]
    [DecidableEq lb] (Qa : Matrix la la ℝ) (Qb : Matrix lb lb ℝ) (hQa : Qa.PosDef)
    (hQb : Qb.PosDef) (Aa : Matrix la k ℝ) (Ab : Matrix lb k ℝ)
    (hG : (Aaᵀ * Qa⁻¹ * Aa).PosDef) {σ2 : ℝ} (hσ : 0 < σ2) :
    (fromRows Aa Ab)ᵀ * (fromBlocks Qa 0 0 Qb)⁻¹ * fromRows Aa Ab =
        Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab ∧
      (σ2 • (Aaᵀ * Qa⁻¹ * Aa)⁻¹ - σ2 • (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹).PosSemidef ∧
      (Ab ≠ 0 → σ2 • (Aaᵀ * Qa⁻¹ * Aa)⁻¹ ≠ σ2 • (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹) := by
  have hQau : IsUnit Qa := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    hQa.det_pos.ne')
  have hQbu : IsUnit Qb := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    hQb.det_pos.ne')
  have hinv : (fromBlocks Qa 0 0 Qb)⁻¹ = fromBlocks Qa⁻¹ 0 0 Qb⁻¹ := by
    rw [inv_fromBlocks_zero₂₁_of_isUnit_iff Qa 0 Qb ⟨fun _ => hQbu, fun _ => hQau⟩]
    simp
  have h1 : (fromRows Aa Ab)ᵀ * (fromBlocks Qa 0 0 Qb)⁻¹ * fromRows Aa Ab =
      Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab := by
    rw [hinv, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [Matrix.mul_assoc]
  have hB : (Abᵀ * Qb⁻¹ * Ab).PosSemidef := by
    have h := hQb.inv.posSemidef.conjTranspose_mul_mul_same Ab
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hsum : (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab).PosDef := hG.add_posSemidef hB
  have hle := loewner_inv_antitone hsum hG (by rwa [add_sub_cancel_left])
  refine ⟨h1, ?_, fun hAb heq => hAb ?_⟩
  · rw [← smul_sub]
    exact hle.smul hσ.le
  · have h2 : (Aaᵀ * Qa⁻¹ * Aa)⁻¹ = (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹ :=
      smul_right_injective _ hσ.ne' heq
    have h3 : Aaᵀ * Qa⁻¹ * Aa = Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab := by
      have := congrArg Inv.inv h2
      rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'),
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hsum.det_pos.ne')] at this
    have h4 : Abᵀ * Qb⁻¹ * Ab = 0 := by
      have := congrArg (· - Aaᵀ * Qa⁻¹ * Aa) h3
      simpa using this.symm
    -- `Ab'Qb⁻¹Ab = 0` with `Qb⁻¹ > 0` forces `Ab = 0`
    ext i j
    have hq : (Ab *ᵥ Pi.single j 1) ⬝ᵥ (Qb⁻¹ *ᵥ (Ab *ᵥ Pi.single j 1)) = 0 := by
      have key : (Ab *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ ((Qb⁻¹ * Ab) *ᵥ Pi.single j 1) =
          Pi.single j (1 : ℝ) ⬝ᵥ ((Abᵀ * (Qb⁻¹ * Ab)) *ᵥ Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec (M := Abᵀ)]
        conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [Matrix.mulVec_mulVec, key, ← Matrix.mul_assoc, h4, Matrix.zero_mulVec,
        dotProduct_zero]
    have hv : Ab *ᵥ Pi.single j 1 = 0 := by
      by_contra hne
      have hpos := hQb.inv.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

variable {m : Type*} [Fintype m]

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, (12.41), p. 356: the second-stage regression `Y = X̂β̂ + v̂` of the two-step method has
residuals `v̂ = ê + Ûβ̂` with `ê = Y − Xβ̂` the 2SLS residual and `Û = X − X̂` the first-stage
residuals; so `v̂ ≠ ê` unless `Ûβ̂ = 0`. -/
theorem eq_12_41 (X Xhat : Matrix m k ℝ) (y : m → ℝ) (b : k → ℝ) :
    y - Xhat *ᵥ b = (y - X *ᵥ b) + (X - Xhat) *ᵥ b := by
  rw [Matrix.sub_mulVec]
  abel

end Hansen.InstrumentalVariables
