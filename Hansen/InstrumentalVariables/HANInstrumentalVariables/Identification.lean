/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Instance
import HAYSingleEquationGMM.Identification

/-!
# Instruments, the reduced form and identification (Hansen §§12.5, 12.7–12.8)

Hansen, *Econometrics* (2022), §12.5, pp. 336–337, §12.7, pp. 339–340, §12.8, p. 340.

The data are the sequence `(Yᵢ, Xᵢ, Zᵢ)` of Hayashi's single-equation GMM project, in its
order: `Y` the dependent variable, `X ∈ ℝᵏ` the regressors (Hayashi's `zᵢ`), `Z ∈ ℝˡ` the
instruments (Hayashi's `xᵢ`), so that `E[ZX'] = sigmaXZ P Z X` and `E[ZZ'] = sigmaXX P Z`.

* **Definition 12.1** (`IsInstrument`): `E[Ze] = 0`, `E[ZZ'] > 0`, `rank E[ZX'] = k`; jointly
  satisfiable with an endogenous regressor, over-identified (`ident_instance_over`).
* The reduced form (12.10)–(12.17): with `X = (Z₁, Y₂)` and `Z = (Z₁, Z₂)`,
  `Γ̄ = [I Γ₁₂; 0 Γ₂₂]` (`gammaBar`), `E[ZZ']⁻¹E[ZX'] = Γ̄` (`ident_gammaBar_eq`), and
  `λ = E[ZZ']⁻¹E[ZY₁] = Γ̄β`, i.e. `λ₁ = β₁ + Γ₁₂β₂`, `λ₂ = Γ₂₂β₂` ((12.14)–(12.16),
  `eq_12_16`, `ident_lambda_eq`).
* Identification (§12.8): `β` is the unique solution of `λ = Γ̄β` iff `rank Γ̄ = k` (12.22)
  (`eq_12_22`, Hayashi's `ident_unique_iff`), iff `rank E[ZX'] = k` (12.23)
  (`ident_rank_eq`), iff `rank Γ₂₂ = k₂` (`ident_rank_gammaBar_iff`); the explicit solutions
  `β = (Γ̄'Γ̄)⁻¹Γ̄'λ`, `β₂ = (Γ₂₂'Γ₂₂)⁻¹Γ₂₂'λ₂`, `β₁ = λ₁ − Γ₁₂β₂`, and `β₂ = Γ₂₂⁻¹λ₂` when
  `ℓ₂ = k₂` (`ident_solution`, `ident_solution_just`); the order condition `ℓ ≥ k`
  (Hayashi `eq_3_3_5`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Definition 12.1 -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Definition 12.1** (p. 336): the `ℓ × 1` random vector `Z` is an instrumental
variable for `Y = X'β + e` if (12.5) `E[Ze] = 0`, (12.6) `E[ZZ'] > 0` and (12.7)
`rank E[ZX'] = k`, with `e = Y − X'β`. -/
structure IsInstrument : Prop where
  /-- (12.5): `E[Ze] = 0`. -/
  orth : ∀ a, ∫ ω, Z 0 ω a * olsErr y X β 0 ω ∂P = 0
  /-- (12.6): `E[ZZ'] > 0`. -/
  posDef : (sigmaXX P Z).PosDef
  /-- (12.7): `rank E[ZX'] = k`. -/
  rank : (sigmaXZ P Z X).rank = Fintype.card k

/-- `E[ZZ'] = I₂` in Hayashi's Gaussian design. -/
theorem ident_ginst_sigmaXX : sigmaXX ginstP ginstX = 1 := by
  have := ginst_isProb
  have h00 : ∫ ω, ginstX 0 ω 0 * ginstX 0 ω 0 ∂ginstP = 1 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstX 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  have h01 : ∫ ω, ginstX 0 ω 0 * ginstX 0 ω 1 ∂ginstP = 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstX 0 ω 1) = ginstMono 0 1 1 0 := by
      funext ω; simp [ginstX, ginstMono]
    rw [e, ginst_E, ginst_m0, ginst_m1]
    simp
  have h10 : ∫ ω, ginstX 0 ω 1 * ginstX 0 ω 0 ∂ginstP = 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstX 0 ω 0) = ginstMono 0 1 1 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m1]
    simp
  have h11 : ∫ ω, ginstX 0 ω 1 * ginstX 0 ω 1 ∂ginstP = 1 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstX 0 ω 1) = ginstMono 0 0 2 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  rw [← Matrix.one_fin_two.symm]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [sigmaXX, h00, h01, h10, h11]

/-- **Definition 12.1** is satisfiable with an endogenous regressor and `ℓ > k`: in Hayashi's
Gaussian design (`yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`, `Zᵢ = (ξᵢ, ζᵢ)`, `β = 0`) `Z` is an instrument
(`ℓ = 2 > k = 1`), while the regressor is endogenous: `E[Xe] = E[(ξ + ε)ε] = 1 ≠ 0`. -/
theorem ident_instance_over :
    IsInstrument ginstP ginstY ginstZ ginstX 0 ∧
      ∫ ω, ginstZ 0 ω 0 * olsErr ginstY ginstZ 0 0 ω ∂ginstP = 1 := by
  have := ginst_isProb
  obtain ⟨h, -, -, -⟩ := ginst_over
  refine ⟨⟨fun a => h.orthogonality 0 a, ?_, h.rank⟩, ?_⟩
  · rw [ident_ginst_sigmaXX]
    exact Matrix.PosDef.one
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstZ 0 ω 0 * olsErr ginstY ginstZ 0 0 ω) =
        fun ω => ginstMono 1 1 0 0 ω + ginstMono 2 0 0 0 ω := by
      funext ω; simp [ginstZ, ginst_err, ginstMono]; ring
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
      ginst_m0, ginst_m1, ginst_m2]
    norm_num

/-! ### The reduced form -/

variable {k₁ k₂ l₂ : Type*} [Fintype k₁] [Fintype k₂] [Fintype l₂] [DecidableEq k₁]
  [DecidableEq k₂] [DecidableEq l₂]

/-- Hansen, (12.16), p. 339: `Γ̄ = [I_{k₁} Γ₁₂; 0 Γ₂₂]`, rows indexed by `Z = (Z₁, Z₂)` and
columns by `X = (Z₁, Y₂)`. -/
def gammaBar (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) :
    Matrix (k₁ ⊕ l₂) (k₁ ⊕ k₂) ℝ :=
  fromBlocks 1 G12 0 G22

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- Hansen, (12.14)–(12.16), p. 339: `λ = Γ̄β` reads `λ₁ = β₁ + Γ₁₂β₂` and `λ₂ = Γ₂₂β₂`. -/
theorem eq_12_16 (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) :
    gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim (β₁ + G12 *ᵥ β₂) (G22 *ᵥ β₂) := by
  rw [gammaBar, fromBlocks_mulVec]
  simp [Function.comp_def]

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, (12.11) and (12.16), pp. 339–340: since `X₁ = Z₁`,
`E[ZX'] = [E[ZZ₁'], E[ZY₂']]`, and `E[ZZ']⁻¹E[ZX'] = Γ̄` with
`Γ = E[ZZ']⁻¹E[ZY₂'] = [Γ₁₂; Γ₂₂]`. -/
theorem ident_gammaBar_eq (Qzz : Matrix (k₁ ⊕ l₂) (k₁ ⊕ l₂) ℝ) (hQ : Qzz.det ≠ 0)
    (Qzy : Matrix (k₁ ⊕ l₂) k₂ ℝ) :
    Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy =
      gammaBar ((Qzz⁻¹ * Qzy).submatrix Sum.inl id) ((Qzz⁻¹ * Qzy).submatrix Sum.inr id) := by
  have hI : Qzz⁻¹ * Qzz = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ)
  ext i j
  rcases j with j | j
  · have h1 : (Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy) i (Sum.inl j) =
        (Qzz⁻¹ * Qzz) i (Sum.inl j) := by
      simp [Matrix.mul_apply, fromCols]
    rw [h1, hI]
    rcases i with i | i <;> simp [gammaBar, Matrix.one_apply]
  · have h1 : (Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy) i (Sum.inr j) =
        (Qzz⁻¹ * Qzy) i j := by
      simp [Matrix.mul_apply, fromCols]
    rw [h1]
    rcases i with i | i <;> simp [gammaBar]

omit [DecidableEq k₂] in
/-- Hansen, (12.13) and (12.16), pp. 339–340: with `E[ZY₁] = E[ZX']β` (that is, `E[Ze] = 0`),
the reduced-form coefficient `λ = E[ZZ']⁻¹E[ZY₁]` equals `Γ̄β`. -/
theorem ident_lambda_eq (Qzz : Matrix (k₁ ⊕ l₂) (k₁ ⊕ l₂) ℝ) (hQ : Qzz.det ≠ 0)
    (Qzy : Matrix (k₁ ⊕ l₂) k₂ ℝ) (β : k₁ ⊕ k₂ → ℝ) :
    Qzz⁻¹ *ᵥ (fromCols (Qzz.submatrix id Sum.inl) Qzy *ᵥ β) =
      gammaBar ((Qzz⁻¹ * Qzy).submatrix Sum.inl id) ((Qzz⁻¹ * Qzy).submatrix Sum.inr id) *ᵥ β := by
  rw [Matrix.mulVec_mulVec, ident_gammaBar_eq Qzz hQ Qzy]

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- `Γ̄v = 0` iff `v₁ + Γ₁₂v₂ = 0` and `Γ₂₂v₂ = 0`; hence `Γ̄` is injective iff `Γ₂₂` is. -/
theorem ident_gammaBar_injective_iff (G12 : Matrix k₁ k₂ ℝ)
    (G22 : Matrix l₂ k₂ ℝ) :
    Function.Injective (gammaBar G12 G22).mulVec ↔ Function.Injective G22.mulVec := by
  constructor
  · intro h u v huv
    have h1 := @h (Sum.elim (-(G12 *ᵥ u)) u) (Sum.elim (-(G12 *ᵥ v)) v) (by
      rw [eq_12_16, eq_12_16, huv]
      simp)
    funext j
    exact congrFun h1 (Sum.inr j)
  · intro h u v huv
    have hu : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by
      funext i; rcases i <;> rfl
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      funext i; rcases i <;> rfl
    rw [hu, hv, eq_12_16, eq_12_16] at huv
    have h2 : G22 *ᵥ (u ∘ Sum.inr) = G22 *ᵥ (v ∘ Sum.inr) := by
      funext j; exact congrFun huv (Sum.inr j)
    have h3 := h h2
    have h4 : u ∘ Sum.inl + G12 *ᵥ (u ∘ Sum.inr) = v ∘ Sum.inl + G12 *ᵥ (v ∘ Sum.inr) := by
      funext j; exact congrFun huv (Sum.inl j)
    rw [h3] at h4
    have h5 := add_right_cancel h4
    rw [hu, hv, h3, h5]

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- Hansen, p. 340: `rank Γ̄ = k` if and only if `rank Γ₂₂ = k₂` ("by the upper-diagonal
structure of `Γ̄`"): identification rests on `Γ₂₂`. -/
theorem ident_rank_gammaBar_iff [Finite l₂] (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) :
    (gammaBar G12 G22).rank = Fintype.card (k₁ ⊕ k₂) ↔ G22.rank = Fintype.card k₂ := by
  rw [loewner_rank_eq_card_iff_injective, loewner_rank_eq_card_iff_injective,
    ident_gammaBar_injective_iff]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hansen, (12.22), p. 340: `β` is the unique solution of `λ = Γβ` if and only if
`rank Γ = k` (Hayashi's `ident_unique_iff`). -/
theorem eq_12_22 [Finite l] (G : Matrix l k ℝ) {β : k → ℝ} {lam : l → ℝ} (h : G *ᵥ β = lam) :
    (∀ b, G *ᵥ b = lam → b = β) ↔ G.rank = Fintype.card k :=
  ident_unique_iff G h

omit [DecidableEq k] in
/-- Hansen, (12.23), p. 340: with `E[ZZ']` nonsingular, `rank E[ZX'] = rank Γ` for
`Γ = E[ZZ']⁻¹E[ZX']`, so (12.22) and (12.23) are equivalent. -/
theorem ident_rank_eq (Qzz : Matrix l l ℝ) (hQ : Qzz.det ≠ 0)
    (Qzx : Matrix l k ℝ) : (Qzz⁻¹ * Qzx).rank = Qzx.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det _ _
    (by rw [Matrix.det_nonsing_inv]; exact (isUnit_iff_ne_zero.2 hQ).ringInverse)

omit [DecidableEq l] in
/-- Hansen, p. 340 (least squares on `λ = Γβ`): if `rank Γ = k` then `Γ'Γ` is nonsingular and
`β = (Γ'Γ)⁻¹Γ'λ`. -/
theorem ident_solution_ls (G : Matrix l k ℝ) (hG : G.rank = Fintype.card k) (β : k → ℝ) :
    (Gᵀ * G).det ≠ 0 ∧ (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ (G *ᵥ β)) = β := by
  have hd : (Gᵀ * G).det ≠ 0 := by
    rw [← basic_rank_eq_card_iff, rank_transpose_mul_self, hG]
  refine ⟨hd, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Gᵀ * G)⁻¹ Gᵀ G,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]

omit [DecidableEq l₂] in
/-- Hansen, p. 340: if `rank Γ₂₂ = k₂` and `λ = Γ̄β`, then `β₂ = (Γ₂₂'Γ₂₂)⁻¹Γ₂₂'λ₂` and
`β₁ = λ₁ − Γ₁₂β₂`. -/
theorem ident_solution (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ)
    (hG : G22.rank = Fintype.card k₂) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) (lam1 : k₁ → ℝ)
    (lam2 : l₂ → ℝ) (h : gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim lam1 lam2) :
    β₂ = (G22ᵀ * G22)⁻¹ *ᵥ (G22ᵀ *ᵥ lam2) ∧ β₁ = lam1 - G12 *ᵥ β₂ := by
  rw [eq_12_16] at h
  have h1 : β₁ + G12 *ᵥ β₂ = lam1 := by funext j; exact congrFun h (Sum.inl j)
  have h2 : G22 *ᵥ β₂ = lam2 := by funext j; exact congrFun h (Sum.inr j)
  refine ⟨?_, by rw [← h1]; abel⟩
  rw [← h2, (ident_solution_ls G22 hG β₂).2]

omit [DecidableEq k₁] [DecidableEq l₂] in
/-- Hansen, p. 340, the just-identified case `ℓ₂ = k₂`: `β₂ = Γ₂₂⁻¹λ₂`,
`β₁ = λ₁ − Γ₁₂Γ₂₂⁻¹λ₂`. -/
theorem ident_solution_just [DecidableEq k₁] (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix k₂ k₂ ℝ)
    (hG : G22.det ≠ 0) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) (lam1 : k₁ → ℝ) (lam2 : k₂ → ℝ)
    (h : gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim lam1 lam2) :
    β₂ = G22⁻¹ *ᵥ lam2 ∧ β₁ = lam1 - G12 *ᵥ (G22⁻¹ *ᵥ lam2) := by
  rw [eq_12_16] at h
  have h1 : β₁ + G12 *ᵥ β₂ = lam1 := by funext j; exact congrFun h (Sum.inl j)
  have h2 : G22 *ᵥ β₂ = lam2 := by funext j; exact congrFun h (Sum.inr j)
  have hb : β₂ = G22⁻¹ *ᵥ lam2 := by
    rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG),
      Matrix.one_mulVec]
  refine ⟨hb, ?_⟩
  rw [← hb, ← h1]
  abel

end Hansen.InstrumentalVariables
