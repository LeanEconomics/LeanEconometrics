/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.LinearProjection
import EMFMatrixAlgebra.Partitioned

/-!
# Regression sub-vectors, coefficient decomposition, omitted variables, best approximation

Hansen, *Econometrics* (2022), §§2.22–2.25, pp. 41–44.

The regressors are partitioned as `X = (X₁, X₂)` (`catX X₁ X₂`, indexed by `k₁ ⊕ k₂`), so that
`Q_XX` is the block matrix `[Q₁₁ Q₁₂; Q₂₁ Q₂₂]` (`qXX_catX`, with cross moments `qXZ`).

Proved:
* (2.43): the partitioned inverse of `Q_XX`, from F1's (A.3)
  (`Econometrics.MatrixAlgebra.eq_A_3`), and §2.22: `β₁ = Q₁₁·₂⁻¹Q₁Y·₂`, `β₂ = Q₂₂·₁⁻¹Q₂Y·₁`;
* §2.23 (coefficient decomposition): for scalar `X₁`, `E[u₁²] = Q₁₁·₂`,
  `E[u₁Y] = Q₁Y − γ₂′Q₂Y` and `β₁ = E[u₁Y]/E[u₁²]` with `u₁` the error of projecting `X₁` on `X₂`;
* §2.24 (omitted variable bias): `γ₁ = β₁ + Γ₁₂β₂` with `Γ₁₂ = Q₁₁⁻¹Q₁₂` the coefficient of the
  projection of `X₂` on `X₁`; `γ₁ = β₁` iff `Q₁₂β₂ = 0`; with three blocks
  `γ₁ = β₁ + Γ₁₂β₂ + Γ₁₃β₃` and `δ₁ = β₁ + Γ₁₃·₂β₃` (the claim that the two biases cannot be
  ranked is `ovb_cannot_rank` in `Examples`);
* §2.25 (best linear approximation): `d(b) = S(b) − E[e²]`, `E[Xm(X)] = E[XY]` and
  (2.46)–(2.48): the minimiser of `d` is the linear projection coefficient.
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {k₁ k₂ k₃ : Type*}

/-- Hansen, §2.22, p. 41: the cross moment matrix `E[XZ′]` (`Q₁₂ = E[X₁X₂′]`). -/
noncomputable def qXZ (P : Measure Ω) (X : Ω → k₁ → ℝ) (Z : Ω → k₂ → ℝ) : Matrix k₁ k₂ ℝ :=
  fun i j => ∫ ω, X ω i * Z ω j ∂P

/-- Hansen, (2.41), p. 41: the partitioned regressor vector `X = (X₁, X₂)`. -/
def catX (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ) : Ω → k₁ ⊕ k₂ → ℝ :=
  fun ω => Sum.elim (X₁ ω) (X₂ ω)

/-- Hansen, §2.22, p. 41: `Q_XX = [Q₁₁ Q₁₂; Q₂₁ Q₂₂]`. -/
theorem qXX_catX (P : Measure Ω) (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ) :
    qXX P (catX X₁ X₂) = fromBlocks (qXX P X₁) (qXZ P X₁ X₂) (qXZ P X₂ X₁) (qXX P X₂) := by
  ext (i | i) (j | j) <;> rfl

/-- Hansen, §2.22, p. 41: `Q_XY = (Q₁Y, Q₂Y)`. -/
theorem qXY_catX (P : Measure Ω) (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ) (Y : Ω → ℝ) :
    qXY P (catX X₁ X₂) Y = Sum.elim (qXY P X₁ Y) (qXY P X₂ Y) := by
  funext i
  rcases i with i | i <;> rfl

omit mΩ in
/-- `X′β = X₁′β₁ + X₂′β₂` ((2.42)). -/
theorem catX_dot [Fintype k₁] [Fintype k₂] (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ) (ω : Ω)
    (b : k₁ ⊕ k₂ → ℝ) :
    catX X₁ X₂ ω ⬝ᵥ b = X₁ ω ⬝ᵥ (b ∘ Sum.inl) + X₂ ω ⬝ᵥ (b ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type, catX]

/-- `E[WZ′]b = E[WX₁′]b₁ + E[WX₂′]b₂` for `Z = (X₁, X₂)`. -/
theorem qXZ_catX_mulVec [Fintype k₁] [Fintype k₂] {k : Type*} (P : Measure Ω)
    (W : Ω → k → ℝ) (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ) (b : k₁ ⊕ k₂ → ℝ) :
    qXZ P W (catX X₁ X₂) *ᵥ b =
      qXZ P W X₁ *ᵥ (b ∘ Sum.inl) + qXZ P W X₂ *ᵥ (b ∘ Sum.inr) := by
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, Function.comp_apply]
  rfl

/-- Assumption 2.1 passes to any sub-vector of the regressors (a principal submatrix of a
positive definite matrix is positive definite), with any square-integrable dependent variable. -/
theorem assumption21_sub {k k' : Type*} {X : Ω → k → ℝ} {Y : Ω → ℝ}
    (h : Assumption21 P X Y) {e : k' → k} (he : Function.Injective e) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) : Assumption21 P (fun ω => X ω ∘ e) Z :=
  ⟨hZ, fun i => h.memLp_X (e i), h.posDef.submatrix he⟩

/-- Assumption 2.1 for `X = (X₁, X₂)` gives it for `X₁` (with any square-integrable `Z`). -/
theorem assumption21_left {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ}
    {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Assumption21 P X₁ Z :=
  assumption21_sub h Sum.inl_injective hZ

/-- Assumption 2.1 for `X = (X₁, X₂)` gives it for `X₂` (with any square-integrable `Z`). -/
theorem assumption21_right {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ}
    {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Assumption21 P X₂ Z :=
  assumption21_sub h Sum.inr_injective hZ

/-- A positive definite matrix has nonzero determinant. -/
theorem part_det_ne_zero_of_posDef {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℝ}
    (hM : M.PosDef) : M.det ≠ 0 :=
  ((isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero

/-- Under Assumption 2.1 for `(X₁, X₂)`: `Q₁₁`, `Q₂₂` and the Schur complements
`Q₁₁·₂ = Q₁₁ − Q₁₂Q₂₂⁻¹Q₂₁`, `Q₂₂·₁ = Q₂₂ − Q₂₁Q₁₁⁻¹Q₁₂` are nonsingular. -/
theorem part_dets [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) :
    (qXX P X₁).det ≠ 0 ∧ (qXX P X₂).det ≠ 0 ∧
      (qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁).det ≠ 0 ∧
      (qXX P X₂ - qXZ P X₂ X₁ * (qXX P X₁)⁻¹ * qXZ P X₁ X₂).det ≠ 0 := by
  have h1 := part_det_ne_zero_of_posDef (assumption21_left h h.memLp_Y).posDef
  have h2 := part_det_ne_zero_of_posDef (assumption21_right h h.memLp_Y).posDef
  have hQ := part_det_ne_zero_of_posDef h.posDef
  rw [qXX_catX] at hQ
  refine ⟨h1, h2, ?_, ?_⟩
  · let i₂ : Invertible (qXX P X₂) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h2)
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv] at hQ
    exact right_ne_zero_of_mul hQ
  · let i₁ : Invertible (qXX P X₁) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h1)
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hQ
    exact right_ne_zero_of_mul hQ

/-- Hansen, (2.43), p. 41: the partitioned inverse
`Q_XX⁻¹ = [Q₁₁·₂⁻¹, −Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹; −Q₂₂·₁⁻¹Q₂₁Q₁₁⁻¹, Q₂₂·₁⁻¹]`
(F1's (A.3), `Econometrics.MatrixAlgebra.eq_A_3`). -/
theorem eq_2_43 [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) :
    (qXX P (catX X₁ X₂))⁻¹ =
      fromBlocks (qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁)⁻¹
        (-((qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁)⁻¹ * qXZ P X₁ X₂ *
          (qXX P X₂)⁻¹))
        (-((qXX P X₂ - qXZ P X₂ X₁ * (qXX P X₁)⁻¹ * qXZ P X₁ X₂)⁻¹ * qXZ P X₂ X₁ *
          (qXX P X₁)⁻¹))
        (qXX P X₂ - qXZ P X₂ X₁ * (qXX P X₁)⁻¹ * qXZ P X₁ X₂)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := part_dets h
  rw [qXX_catX]
  exact Econometrics.MatrixAlgebra.eq_A_3 _ _ _ _ h1 h2 h3 h4

/-- The upper block of `Q_XX⁻¹v`: `Q₁₁·₂⁻¹(v₁ − Q₁₂Q₂₂⁻¹v₂)`. -/
theorem part_inv_mulVec_inl [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y)
    (v₁ : k₁ → ℝ) (v₂ : k₂ → ℝ) :
    ((qXX P (catX X₁ X₂))⁻¹ *ᵥ Sum.elim v₁ v₂) ∘ Sum.inl =
      (qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁)⁻¹ *ᵥ
        (v₁ - qXZ P X₁ X₂ *ᵥ ((qXX P X₂)⁻¹ *ᵥ v₂)) := by
  rw [eq_2_43 h, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← sub_eq_add_neg]

/-- The lower block of `Q_XX⁻¹v`: `Q₂₂·₁⁻¹(v₂ − Q₂₁Q₁₁⁻¹v₁)`. -/
theorem part_inv_mulVec_inr [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y)
    (v₁ : k₁ → ℝ) (v₂ : k₂ → ℝ) :
    ((qXX P (catX X₁ X₂))⁻¹ *ᵥ Sum.elim v₁ v₂) ∘ Sum.inr =
      (qXX P X₂ - qXZ P X₂ X₁ * (qXX P X₁)⁻¹ * qXZ P X₁ X₂)⁻¹ *ᵥ
        (v₂ - qXZ P X₂ X₁ *ᵥ ((qXX P X₁)⁻¹ *ᵥ v₁)) := by
  rw [eq_2_43 h, fromBlocks_mulVec, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, add_comm,
    ← sub_eq_add_neg]

/-- Hansen, §2.22, p. 42: `β₁ = Q₁₁·₂⁻¹Q₁Y·₂` and `β₂ = Q₂₂·₁⁻¹Q₂Y·₁`, where
`Q₁Y·₂ = Q₁Y − Q₁₂Q₂₂⁻¹Q₂Y` and `Q₂Y·₁ = Q₂Y − Q₂₁Q₁₁⁻¹Q₁Y`. -/
theorem eq_2_43_beta [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) :
    projCoef P (catX X₁ X₂) Y ∘ Sum.inl =
        (qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁)⁻¹ *ᵥ
          (qXY P X₁ Y - qXZ P X₁ X₂ *ᵥ ((qXX P X₂)⁻¹ *ᵥ qXY P X₂ Y)) ∧
      projCoef P (catX X₁ X₂) Y ∘ Sum.inr =
        (qXX P X₂ - qXZ P X₂ X₁ * (qXX P X₁)⁻¹ * qXZ P X₁ X₂)⁻¹ *ᵥ
          (qXY P X₂ Y - qXZ P X₂ X₁ *ᵥ ((qXX P X₁)⁻¹ *ᵥ qXY P X₁ Y)) := by
  rw [projCoef, qXY_catX]
  exact ⟨part_inv_mulVec_inl h _ _, part_inv_mulVec_inr h _ _⟩

/-- `E[Wᵢ(Z′b)] = (E[WZ′]b)ᵢ`. -/
theorem part_integral_mul_dot {k k' : Type*} [Fintype k'] {W : Ω → k → ℝ}
    (hW : ∀ i, MemLp (fun ω => W ω i) 2 P) {Z : Ω → k' → ℝ}
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 P) (b : k' → ℝ) (i : k) :
    ∫ ω, W ω i * (Z ω ⬝ᵥ b) ∂P = (qXZ P W Z *ᵥ b) i := by
  have e2 : (fun ω => W ω i * (Z ω ⬝ᵥ b)) = fun ω => (Z ω ⬝ᵥ b) * W ω i := by
    funext ω; ring
  rw [e2, lp_integral_dot_mul hZ (hW i)]
  simp only [mulVec, dotProduct, qXZ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (b j)]
  congr 1
  congr 1
  funext ω
  ring

/-- The projection of `Y = Z′b + e` on `W`, when `e` is orthogonal to `W`, has coefficient
`E[WW′]⁻¹E[WZ′]b` (the computation behind §§2.23–2.24). -/
theorem part_proj_of_orth {k k' : Type*} [Fintype k] [Fintype k'] [DecidableEq k]
    {W : Ω → k → ℝ} {Z : Ω → k' → ℝ} {Y : Ω → ℝ} (hW : ∀ i, MemLp (fun ω => W ω i) 2 P)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 P) (hY : MemLp Y 2 P) (b : k' → ℝ)
    (horth : ∀ i, ∫ ω, W ω i * (Y ω - Z ω ⬝ᵥ b) ∂P = 0) :
    projCoef P W Y = (qXX P W)⁻¹ *ᵥ (qXZ P W Z *ᵥ b) := by
  have hq : qXY P W Y = qXZ P W Z *ᵥ b := by
    funext i
    have e : (fun ω => W ω i * (Y ω - Z ω ⬝ᵥ b)) =
        fun ω => W ω i * Y ω - W ω i * (Z ω ⬝ᵥ b) := by
      funext ω; ring
    have i1 : Integrable (fun ω => W ω i * Y ω) P := (hW i).integrable_mul hY
    have i2 : Integrable (fun ω => W ω i * (Z ω ⬝ᵥ b)) P :=
      (hW i).integrable_mul (lp_memLp_dot hZ b)
    have := horth i
    rw [e, integral_sub i1 i2, part_integral_mul_dot hW hZ b i, sub_eq_zero] at this
    exact this
  rw [projCoef, hq]

/-- The long projection error is orthogonal to every regressor. -/
theorem part_long_orth [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y)
    (c : k₁ ⊕ k₂) :
    ∫ ω, catX X₁ X₂ ω c * (Y ω - catX X₁ X₂ ω ⬝ᵥ projCoef P (catX X₁ X₂) Y) ∂P = 0 :=
  (theorem_2_9_4 h).2 c

/-- Hansen, §2.24, p. 43 (omitted variable bias): the short-regression coefficient on `X₁` is
`γ₁ = β₁ + Γ₁₂β₂` with `Γ₁₂ = Q₁₁⁻¹Q₁₂`. -/
theorem ovb_short_long [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) :
    projCoef P X₁ Y = projCoef P (catX X₁ X₂) Y ∘ Sum.inl +
      ((qXX P X₁)⁻¹ * qXZ P X₁ X₂) *ᵥ (projCoef P (catX X₁ X₂) Y ∘ Sum.inr) := by
  have h1 := assumption21_left h h.memLp_Y
  rw [part_proj_of_orth h1.memLp_X h.memLp_X h.memLp_Y _ (fun i => part_long_orth h (Sum.inl i)),
    qXZ_catX_mulVec, mulVec_add, ← mulVec_mulVec]
  congr 1
  have hu : IsUnit (qXX P X₁).det := (isUnit_iff_isUnit_det _).mp h1.posDef.isUnit
  change (qXX P X₁)⁻¹ *ᵥ (qXX P X₁ *ᵥ _) = _
  rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- Hansen, §2.24, p. 43: column `j` of `Γ₁₂ = Q₁₁⁻¹Q₁₂` is the coefficient of the projection of
`X₂ⱼ` on `X₁`. -/
theorem ovb_gamma_col [Fintype k₁] [DecidableEq k₁] (X₁ : Ω → k₁ → ℝ) (X₂ : Ω → k₂ → ℝ)
    (j : k₂) :
    (fun i => ((qXX P X₁)⁻¹ * qXZ P X₁ X₂) i j) = projCoef P X₁ (fun ω => X₂ ω j) := by
  funext i
  simp only [projCoef, mul_apply, mulVec, dotProduct, qXY, qXZ]

/-- Hansen, §2.24, p. 43: `γ₁ = β₁` if and only if `Q₁₂β₂ = 0` (either `X₂` is uncorrelated with
`X₁` or `β₂ = 0`). -/
theorem ovb_iff [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {Y : Ω → ℝ} (h : Assumption21 P (catX X₁ X₂) Y) :
    projCoef P X₁ Y = projCoef P (catX X₁ X₂) Y ∘ Sum.inl ↔
      qXZ P X₁ X₂ *ᵥ (projCoef P (catX X₁ X₂) Y ∘ Sum.inr) = 0 := by
  have h1 := assumption21_left h h.memLp_Y
  have hu : IsUnit (qXX P X₁).det := (isUnit_iff_isUnit_det _).mp h1.posDef.isUnit
  rw [ovb_short_long h, ← mulVec_mulVec]
  constructor
  · intro he
    have h0 : (qXX P X₁)⁻¹ *ᵥ (qXZ P X₁ X₂ *ᵥ (projCoef P (catX X₁ X₂) Y ∘ Sum.inr)) = 0 := by
      have := congrArg (fun v => v - projCoef P (catX X₁ X₂) Y ∘ Sum.inl) he
      simpa using this
    have := congrArg (fun v => qXX P X₁ *ᵥ v) h0
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu] using this
  · intro h0
    rw [h0, mulVec_zero, add_zero]

/-- Hansen, §2.24, p. 44 (three nested projections): the short coefficient is
`γ₁ = β₁ + Γ₁₂β₂ + Γ₁₃β₃`. -/
theorem ovb_three_short [Fintype k₁] [Fintype k₂] [Fintype k₃] [DecidableEq k₁]
    [DecidableEq k₂] [DecidableEq k₃] {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {X₃ : Ω → k₃ → ℝ}
    {Y : Ω → ℝ} (h : Assumption21 P (catX (catX X₁ X₂) X₃) Y) :
    projCoef P X₁ Y = projCoef P (catX (catX X₁ X₂) X₃) Y ∘ Sum.inl ∘ Sum.inl +
      ((qXX P X₁)⁻¹ * qXZ P X₁ X₂) *ᵥ (projCoef P (catX (catX X₁ X₂) X₃) Y ∘ Sum.inl ∘ Sum.inr) +
      ((qXX P X₁)⁻¹ * qXZ P X₁ X₃) *ᵥ (projCoef P (catX (catX X₁ X₂) X₃) Y ∘ Sum.inr) := by
  have h12 := assumption21_left h h.memLp_Y
  have h1 := assumption21_left h12 h.memLp_Y
  have hu : IsUnit (qXX P X₁).det := (isUnit_iff_isUnit_det _).mp h1.posDef.isUnit
  rw [part_proj_of_orth h1.memLp_X h.memLp_X h.memLp_Y _
      (fun i => part_long_orth h (Sum.inl (Sum.inl i))),
    qXZ_catX_mulVec, qXZ_catX_mulVec, mulVec_add, mulVec_add, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2
  change (qXX P X₁)⁻¹ *ᵥ (qXX P X₁ *ᵥ _) = _
  rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rfl

/-- Hansen, §2.24, p. 44 (three nested projections): the medium coefficient is
`δ₁ = β₁ + Γ₁₃·₂β₃` with `Γ₁₃·₂ = Q₁₁·₂⁻¹Q₁₃·₂`, `Q₁₃·₂ = Q₁₃ − Q₁₂Q₂₂⁻¹Q₂₃`. -/
theorem ovb_three_medium [Fintype k₁] [Fintype k₂] [Fintype k₃] [DecidableEq k₁]
    [DecidableEq k₂] [DecidableEq k₃] {X₁ : Ω → k₁ → ℝ} {X₂ : Ω → k₂ → ℝ} {X₃ : Ω → k₃ → ℝ}
    {Y : Ω → ℝ} (h : Assumption21 P (catX (catX X₁ X₂) X₃) Y) :
    projCoef P (catX X₁ X₂) Y ∘ Sum.inl =
      projCoef P (catX (catX X₁ X₂) X₃) Y ∘ Sum.inl ∘ Sum.inl +
      (qXX P X₁ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₁)⁻¹ *ᵥ
        ((qXZ P X₁ X₃ - qXZ P X₁ X₂ * (qXX P X₂)⁻¹ * qXZ P X₂ X₃) *ᵥ
          (projCoef P (catX (catX X₁ X₂) X₃) Y ∘ Sum.inr)) := by
  have h12 := assumption21_left h h.memLp_Y
  set β := projCoef P (catX (catX X₁ X₂) X₃) Y
  have hu : IsUnit (qXX P (catX X₁ X₂)).det :=
    (isUnit_iff_isUnit_det _).mp h12.posDef.isUnit
  have hsplit : qXZ P (catX X₁ X₂) X₃ *ᵥ (β ∘ Sum.inr) =
      Sum.elim (qXZ P X₁ X₃ *ᵥ (β ∘ Sum.inr)) (qXZ P X₂ X₃ *ᵥ (β ∘ Sum.inr)) := by
    funext i
    rcases i with i | i <;> rfl
  have hcancel : (qXX P (catX X₁ X₂))⁻¹ *ᵥ
      (qXZ P (catX X₁ X₂) (catX X₁ X₂) *ᵥ (β ∘ Sum.inl)) = β ∘ Sum.inl := by
    change (qXX P (catX X₁ X₂))⁻¹ *ᵥ (qXX P (catX X₁ X₂) *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [part_proj_of_orth h12.memLp_X h.memLp_X h.memLp_Y _
      (fun i => part_long_orth h (Sum.inl i)), qXZ_catX_mulVec, mulVec_add, hcancel, hsplit]
  funext i
  simp only [Pi.add_apply, Function.comp_apply]
  congr 1
  have := congrFun (part_inv_mulVec_inl h12 (qXZ P X₁ X₃ *ᵥ (β ∘ Sum.inr))
    (qXZ P X₂ X₃ *ᵥ (β ∘ Sum.inr))) i
  simp only [Function.comp_apply] at this
  rw [this, sub_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- Hansen, §2.23, pp. 42 (coefficient decomposition), for a scalar `X₁` and the projection
`X₁ = X₂′γ₂ + u₁` of `X₁` on the other regressors `X₂`: `E[u₁²] = Q₁₁·₂ = Q₁₁ − Q₁₂Q₂₂⁻¹Q₂₁`,
`E[u₁Y] = Q₁Y − γ₂′Q₂Y`, and the coefficient on `X₁` in the projection of `Y` on `(X₁, X₂)` is
`β₁ = E[u₁Y]/E[u₁²]`, the simple regression coefficient of `Y` on `u₁`. -/
theorem coef_decomposition [Fintype k₂] [DecidableEq k₂] {X₁ : Ω → ℝ} {X₂ : Ω → k₂ → ℝ}
    {Y : Ω → ℝ} (h : Assumption21 P (catX (fun ω (_ : Unit) => X₁ ω) X₂) Y) :
    ∫ ω, projErr P X₂ X₁ ω ^ 2 ∂P =
        qYY P X₁ - qXY P X₂ X₁ ⬝ᵥ ((qXX P X₂)⁻¹ *ᵥ qXY P X₂ X₁) ∧
      ∫ ω, projErr P X₂ X₁ ω * Y ω ∂P =
        ∫ ω, X₁ ω * Y ω ∂P - projCoef P X₂ X₁ ⬝ᵥ qXY P X₂ Y ∧
      projCoef P (catX (fun ω (_ : Unit) => X₁ ω) X₂) Y (Sum.inl ()) =
        (∫ ω, projErr P X₂ X₁ ω * Y ω ∂P) / ∫ ω, projErr P X₂ X₁ ω ^ 2 ∂P := by
  set Xc := catX (fun ω (_ : Unit) => X₁ ω) X₂
  have hX₁ : MemLp X₁ 2 P := h.memLp_X (Sum.inl ())
  have h2 : Assumption21 P X₂ X₁ := assumption21_right h hX₁
  set γ := projCoef P X₂ X₁
  set u := projErr P X₂ X₁
  have hu : MemLp u 2 P := (theorem_2_9_4 h2).1
  have huX : ∀ j, ∫ ω, X₂ ω j * u ω ∂P = 0 := (theorem_2_9_4 h2).2
  set β := projCoef P Xc Y
  set e := projErr P Xc Y
  have he : MemLp e 2 P := (theorem_2_9_4 h).1
  have heX : ∀ c, ∫ ω, Xc ω c * e ω ∂P = 0 := (theorem_2_9_4 h).2
  have hX₂γ := lp_memLp_dot h2.memLp_X γ
  have hX₂β := lp_memLp_dot h2.memLp_X (β ∘ Sum.inr)
  -- `E[u₁(X₂′b)] = 0`
  have hA : ∀ b, ∫ ω, u ω * (X₂ ω ⬝ᵥ b) ∂P = 0 := by
    intro b
    have e1 : (fun ω => u ω * (X₂ ω ⬝ᵥ b)) = fun ω => (X₂ ω ⬝ᵥ b) * u ω := by
      funext ω; ring
    rw [e1, lp_integral_dot_mul h2.memLp_X hu]
    simp [huX]
  -- `E[u₁e] = 0`
  have hB : ∫ ω, u ω * e ω ∂P = 0 := by
    have e1 : (fun ω => u ω * e ω) = fun ω => X₁ ω * e ω - (X₂ ω ⬝ᵥ γ) * e ω := by
      funext ω
      change (X₁ ω - X₂ ω ⬝ᵥ γ) * e ω = _
      ring
    have i1 : Integrable (fun ω => X₁ ω * e ω) P := hX₁.integrable_mul he
    have i2 : Integrable (fun ω => (X₂ ω ⬝ᵥ γ) * e ω) P := hX₂γ.integrable_mul he
    rw [e1, integral_sub i1 i2, lp_integral_dot_mul h2.memLp_X he]
    have h1 : ∫ ω, X₁ ω * e ω ∂P = 0 := heX (Sum.inl ())
    have h3 : ∀ j, ∫ ω, X₂ ω j * e ω ∂P = 0 := fun j => heX (Sum.inr j)
    simp [h1, h3]
  -- `E[u₁X₁] = E[u₁²]`
  have hC : ∫ ω, u ω * X₁ ω ∂P = ∫ ω, u ω ^ 2 ∂P := by
    have e1 : (fun ω => u ω * X₁ ω) = fun ω => u ω ^ 2 + u ω * (X₂ ω ⬝ᵥ γ) := by
      funext ω
      change (X₁ ω - X₂ ω ⬝ᵥ γ) * X₁ ω = (X₁ ω - X₂ ω ⬝ᵥ γ) ^ 2 + (X₁ ω - X₂ ω ⬝ᵥ γ) * _
      ring
    have i1 : Integrable (fun ω => u ω ^ 2) P := hu.integrable_sq
    have i2 : Integrable (fun ω => u ω * (X₂ ω ⬝ᵥ γ)) P := hu.integrable_mul hX₂γ
    rw [e1, integral_add i1 i2, hA, add_zero]
  -- `Y = X₁β₁ + X₂′β₂ + e`
  have hYd : ∀ ω, Y ω = X₁ ω * β (Sum.inl ()) + X₂ ω ⬝ᵥ (β ∘ Sum.inr) + e ω := by
    intro ω
    have hc : Xc ω ⬝ᵥ β = (fun (_ : Unit) => X₁ ω) ⬝ᵥ (β ∘ Sum.inl) +
        X₂ ω ⬝ᵥ (β ∘ Sum.inr) := catX_dot _ _ ω β
    have h1 : (fun (_ : Unit) => X₁ ω) ⬝ᵥ (β ∘ Sum.inl) = X₁ ω * β (Sum.inl ()) := by
      simp [dotProduct]
    rw [h1] at hc
    change Y ω = _ + _ + (Y ω - Xc ω ⬝ᵥ β)
    rw [hc]
    ring
  have hY2 : ∫ ω, u ω * Y ω ∂P = β (Sum.inl ()) * ∫ ω, u ω ^ 2 ∂P := by
    have e1 : (fun ω => u ω * Y ω) = fun ω => β (Sum.inl ()) * (u ω * X₁ ω) +
        u ω * (X₂ ω ⬝ᵥ (β ∘ Sum.inr)) + u ω * e ω := by
      funext ω
      rw [hYd ω]
      ring
    have i1 : Integrable (fun ω => β (Sum.inl ()) * (u ω * X₁ ω)) P :=
      (hu.integrable_mul hX₁).const_mul _
    have i2 : Integrable (fun ω => u ω * (X₂ ω ⬝ᵥ (β ∘ Sum.inr))) P := hu.integrable_mul hX₂β
    have i12 : Integrable (fun ω => β (Sum.inl ()) * (u ω * X₁ ω) +
        u ω * (X₂ ω ⬝ᵥ (β ∘ Sum.inr))) P := i1.add i2
    have i3 : Integrable (fun ω => u ω * e ω) P := hu.integrable_mul he
    rw [e1, integral_add i12 i3, integral_add i1 i2, integral_const_mul, hA, hB, hC]
    ring
  -- `E[u₁²] > 0`
  have hpos : 0 < ∫ ω, u ω ^ 2 ∂P := by
    set α : Unit ⊕ k₂ → ℝ := Sum.elim (fun _ => 1) (-γ)
    have hα : α ≠ 0 := fun h0 => by
      have := congrFun h0 (Sum.inl ())
      simp [α] at this
    have hq := h.posDef.dotProduct_mulVec_pos hα
    simp only [star_trivial] at hq
    rw [qXX_quad h.memLp_X] at hq
    convert hq using 3 with ω
    rw [catX_dot]
    simp only [α, dotProduct, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_one, mul_neg, Finset.sum_neg_distrib]
    change (X₁ ω - X₂ ω ⬝ᵥ γ) ^ 2 = _
    simp only [dotProduct]
    ring
  refine ⟨eq_2_36 h2, ?_, ?_⟩
  · have e1 : (fun ω => u ω * Y ω) = fun ω => X₁ ω * Y ω - (X₂ ω ⬝ᵥ γ) * Y ω := by
      funext ω
      change (X₁ ω - X₂ ω ⬝ᵥ γ) * Y ω = _
      ring
    have i1 : Integrable (fun ω => X₁ ω * Y ω) P := hX₁.integrable_mul h.memLp_Y
    have i2 : Integrable (fun ω => (X₂ ω ⬝ᵥ γ) * Y ω) P := hX₂γ.integrable_mul h.memLp_Y
    rw [e1, integral_sub i1 i2, lp_integral_dot_mul h2.memLp_X h.memLp_Y]
    rfl
  · rw [hY2, mul_div_assoc, div_self hpos.ne', mul_one]

/-- Hansen, §2.25, p. 44: the mean-square approximation error `d(b) = E[(m(X) − X′b)²]`. -/
noncomputable def approxErr {k : Type*} [Fintype k] (P : Measure Ω) (X : Ω → k → ℝ)
    (Y : Ω → ℝ) (b : k → ℝ) : ℝ :=
  ∫ ω, (cef P X Y ω - X ω ⬝ᵥ b) ^ 2 ∂P

/-- Hansen, §2.25, p. 44, and Exercise 2.19: `E[Xm(X)] = E[XY]` (law of iterated
expectations). -/
theorem eq_2_47_moment {k : Type*} [IsProbabilityMeasure P] {X : Ω → k → ℝ}
    (hXm : Measurable X) {Y : Ω → ℝ} (h : Assumption21 P X Y) :
    qXY P X (cef P X Y) = qXY P X Y := by
  funext i
  have hg : StronglyMeasurable (fun x : k → ℝ => x i) :=
    (measurable_pi_apply i).stronglyMeasurable
  exact (theorem_2_3 hXm hg ((h.memLp_X i).integrable_mul h.memLp_Y)
    (h.memLp_Y.integrable one_le_two)).symm

/-- Hansen, §2.25, p. 44: `d(b) = S(b) − E[e²]` with `e` the CEF error, so `d` and `S` have the
same minimisers. -/
theorem approxErr_eq {k : Type*} [Fintype k] [IsProbabilityMeasure P] {X : Ω → k → ℝ}
    (hXm : Measurable X) {Y : Ω → ℝ} (h : Assumption21 P X Y) (b : k → ℝ) :
    approxErr P X Y b = mspe P X Y b - ∫ ω, cefErr P X Y ω ^ 2 ∂P := by
  have hg : StronglyMeasurable (fun x : k → ℝ => x ⬝ᵥ b) :=
    (continuous_id.dotProduct continuous_const).measurable.stronglyMeasurable
  have hd := cef_mse_decomp_sigma hXm.comap_le h.memLp_Y (cef_comp_stronglyMeasurable X hg)
    (lp_memLp_dot h.memLp_X b)
  unfold approxErr mspe cefErr cef
  rw [hd]
  ring

/-- Hansen, (2.46)–(2.48), p. 44 (best linear approximation), and Exercise 2.19: `b` minimises
`d(b) = E[(m(X) − X′b)²]` if and only if `b = (E[XX′])⁻¹E[Xm(X)] = (E[XX′])⁻¹E[XY]`, the linear
projection coefficient. -/
theorem eq_2_46_48 {k : Type*} [Fintype k] [DecidableEq k] [IsProbabilityMeasure P]
    {X : Ω → k → ℝ} (hXm : Measurable X) {Y : Ω → ℝ} (h : Assumption21 P X Y) (b : k → ℝ) :
    (∀ c, approxErr P X Y b ≤ approxErr P X Y c) ↔
      b = (qXX P X)⁻¹ *ᵥ qXY P X (cef P X Y) ∧ b = projCoef P X Y := by
  have hm : Assumption21 P X (cef P X Y) :=
    ⟨h.memLp_Y.condExp one_le_two, h.memLp_X, h.posDef⟩
  have h2 := theorem_2_9_2 hm b
  have hmom := eq_2_47_moment hXm h
  rw [projCoef, hmom] at h2
  rw [hmom]
  change _ ↔ b = (qXX P X)⁻¹ *ᵥ qXY P X Y ∧ b = (qXX P X)⁻¹ *ᵥ qXY P X Y
  rw [and_self, ← h2]
  rfl

end Hansen.ConditionalExpectation
