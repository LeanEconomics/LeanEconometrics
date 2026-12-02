/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Estimators
import HAYMaximumLikelihoodExamples.LIML
import EMFMatrixAlgebra.GenEigen

/-!
# Limited information maximum likelihood (Hansen §12.13)

Hansen, *Econometrics* (2022), §12.13, pp. 347–349. Data: `Y₁ = y` (`n × 1`), the endogenous
regressors `Y₂` (`n × k₂`), the instruments `Z` (`n × ℓ`) with the included exogenous
regressors `Z₁ = ZS` among them, `X = [Z₁, Y₂]`, `Ỹ = [Y₁, Y₂]` (`limlYt`). `M₁ = I − P_{Z₁}`
and `M_Z = I − P_Z` are F1's `annMat`.

The variance ratio `γ'Ỹ'M₁Ỹγ/γ'Ỹ'M_ZỸγ` and its minimum `κ̂` (12.36) are Hayashi's
(8.6.10) (`Hayashi.MaximumLikelihoodExamples.limlK`); the `k`-class estimator (12.37) is
Hayashi's (8.6.9) (`kClass`, with `κ = 0` least squares and `κ = 1` 2SLS: `kclass_ols`,
`kclass_tsls`); `κ̂ ≥ 1` and `κ̂ = 1` in the just-identified case are Hayashi's
`liml_k_ge_one`, `liml_just_identified` (restated as `liml_kappa_ge_one`).

Proved here (new):
* the minimum is attained, at the generalised eigenvector of `Ỹ'M₁Ỹ` with respect to
  `Ỹ'M_ZỸ` of the smallest generalised eigenvalue, which is `κ̂` (`liml_attained`, from F1's
  generalised Rayleigh principle `geneig_rayleigh_min`);
* the first-order condition (12.38): at any minimiser `γ̂ = (1, −β̂₂')'`,
  `Y₂'(M₁ − κ̂M_Z)(Y₁ − Y₂β̂₂) = 0` (`eq_12_38`); in fact `(Ỹ'M₁Ỹ − κ̂Ỹ'M_ZỸ)γ̂ = 0`
  (`liml_kernel`), because `Ỹ'M₁Ỹ − κ̂Ỹ'M_ZỸ` is positive semidefinite;
* (12.37): with `β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), the LIML estimator `(β̂₁, β̂₂)` is the
  `k`-class estimator with `κ = κ̂` (`eq_12_37`, `liml_eq_kclass`). This is the identity
  Hayashi (p. 541) cites to Davidson–MacKinnon and which the Hayashi project left open;
* the IV form with instrument `X̃ = (I − κ̂M_Z)X = [Z₁, Y₂ − κ̂Û₂]`, `Û₂ = M_ZY₂`
  (`liml_iv_form`), and the form `(X'P_ZX − μ̂X'M_ZX)⁻¹(X'P_ZY₁ − μ̂X'M_ZY₁)`,
  `μ̂ = κ̂ − 1` (p. 356, `liml_mu_form`), with `μ̂` the minimum of
  `γ'Ỹ'(P_Z − P₁)Ỹγ/γ'Ỹ'M_ZỸγ` (`liml_mu`).

Printed slip (corrections): the first-order condition and (12.38) on p. 349 write `X₂` for the
endogenous regressors in some places and `Y₂` in others (`Y₂'M₁(…) − κ̂X₂'M_Z(…)`); they are the
same variable (`X₂ = Y₂`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.MaximumLikelihoodExamples

variable {m l k₁ k₂ : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
  [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

/-- Hansen, p. 347: `Ỹ = [Y₁, Y₂]`. -/
def limlYt (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) : Matrix m (Unit ⊕ k₂) ℝ :=
  fromCols (Matrix.of fun i _ => y i) Y2

/-- Hansen, p. 348: the normalised vector `γ = (1, −β₂')'`. -/
def limlGam (β₂ : k₂ → ℝ) : Unit ⊕ k₂ → ℝ := Sum.elim (fun _ => 1) (-β₂)

omit [Fintype m] [DecidableEq m] [DecidableEq k₂] in
/-- `Ỹγ = Y₁ − Y₂β₂` for `γ = (1, −β₂')'`. -/
theorem liml_Yt_gam (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (β₂ : k₂ → ℝ) :
    limlYt y Y2 *ᵥ limlGam β₂ = y - Y2 *ᵥ β₂ := by
  rw [limlYt, limlGam, fromCols_mulVec_sumElim]
  funext i
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- The `Y₂` rows of `Ỹ'v`. -/
theorem liml_Yt_transpose_inr (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (v : m → ℝ) (j : k₂) :
    ((limlYt y Y2)ᵀ *ᵥ v) (Sum.inr j) = (Y2ᵀ *ᵥ v) j := by
  rw [limlYt, transpose_fromCols, fromRows_mulVec]
  rfl

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- `Ỹ'AỸ` is symmetric for symmetric `A`. -/
theorem liml_sandwich_isHermitian (Yt : Matrix m (Unit ⊕ k₂) ℝ) {A : Matrix m m ℝ}
    (hA : Aᵀ = A) : (Ytᵀ * A * Yt).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, hA, Matrix.mul_assoc]

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- `Ỹ'M Ỹ` is positive semidefinite for symmetric idempotent `M`. -/
theorem liml_sandwich_posSemidef [Finite k₂] (Yt : Matrix m (Unit ⊕ k₂) ℝ) {A : Matrix m m ℝ}
    (hA : Aᵀ = A) (hAA : A * A = A) : (Ytᵀ * A * Yt).PosSemidef := by
  have := Fintype.ofFinite k₂
  have h := posSemidef_conjTranspose_mul_self (A * Yt)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hA,
    show Ytᵀ * A * (A * Yt) = Ytᵀ * (A * A) * Yt by simp only [Matrix.mul_assoc], hAA] at h
  exact h

omit [DecidableEq k₂] in
/-- Hansen, p. 348 (12.36), with Hayashi's `liml_W_sub` and `liml_k_ge_one`: if `Z₁ = ZS` is
among the instruments and `Ỹ'M_ZỸ > 0`, then `κ̂ ≥ 1`. -/
theorem liml_kappa_ge_one (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (S : Matrix l k₁ ℝ) (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (Yt : Matrix m (Unit ⊕ k₂) ℝ)
    (hW : (Ytᵀ * annMat Z * Yt).PosDef) :
    1 ≤ limlK (Ytᵀ * annMat (Z * S) * Yt) (Ytᵀ * annMat Z * Yt) :=
  liml_k_ge_one hW (liml_W_sub Z hZ S hZ1 Yt).2

/-- Every variance ratio is at least `κ̂` (`W₁ ≥ 0`, `W > 0`). -/
theorem liml_ratio_ge {ι : Type*} [Fintype ι] {W1 W : Matrix ι ι ℝ} (h1 : W1.PosSemidef)
    (hW : W.PosDef) {b : ι → ℝ} (hb : b ≠ 0) :
    limlK W1 W ≤ b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b) := by
  refine csInf_le ⟨0, ?_⟩ ⟨b, hb, rfl⟩
  rintro r ⟨b', hb', rfl⟩
  have h1' := h1.dotProduct_mulVec_nonneg b'
  have h2' := (hW.dotProduct_mulVec_pos hb').le
  simp only [star_trivial] at h1' h2'
  exact div_nonneg h1' h2'

/-- Hansen, p. 348: the minimum (12.34)/(12.36) is attained, and `κ̂` is the smallest
generalised eigenvalue of `W₁ = Ỹ'M₁Ỹ` with respect to `W = Ỹ'M_ZỸ` (F1's
`geneig_rayleigh_min`). -/
theorem liml_attained {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {W1 W : Matrix ι ι ℝ}
    (h1 : W1.PosSemidef) (hW : W.PosDef) :
    ∃ γ : ι → ℝ, γ ≠ 0 ∧ limlK W1 W = γ ⬝ᵥ (W1 *ᵥ γ) / γ ⬝ᵥ (W *ᵥ γ) ∧
      limlK W1 W = genEig hW h1.isHermitian ⟨Fintype.card ι - 1, by
        have := Fintype.card_pos (α := ι); omega⟩ := by
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨⟨⟨x0, hx0, hq0⟩, -⟩, hlb⟩ := geneig_rayleigh_min hW h1.isHermitian hk
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    simp at hx0
  set μ := genEig hW h1.isHermitian ⟨Fintype.card ι - 1, by omega⟩
  have hle : limlK W1 W ≤ μ := by
    have := liml_ratio_ge h1 hW hx0ne
    rwa [hx0, div_one, ← hq0] at this
  have hge : μ ≤ limlK W1 W := by
    refine le_csInf ⟨_, x0, hx0ne, rfl⟩ ?_
    rintro r ⟨b, hb, rfl⟩
    exact hlb b hb
  have heq : limlK W1 W = μ := le_antisymm hle hge
  refine ⟨x0, hx0ne, ?_, heq⟩
  rw [heq, hx0, div_one, hq0]

/-- Hansen, p. 349: `W₁ − κ̂W` is positive semidefinite, and at a minimiser `γ̂` of the variance
ratio `(W₁ − κ̂W)γ̂ = 0`. -/
theorem liml_kernel {ι : Type*} [Fintype ι] {W1 W : Matrix ι ι ℝ} (h1 : W1.PosSemidef)
    (hW : W.PosDef) {γ : ι → ℝ} (hγ : γ ≠ 0)
    (hmin : limlK W1 W = γ ⬝ᵥ (W1 *ᵥ γ) / γ ⬝ᵥ (W *ᵥ γ)) :
    (W1 - limlK W1 W • W).PosSemidef ∧ (W1 - limlK W1 W • W) *ᵥ γ = 0 := by
  have hpsd : (W1 - limlK W1 W • W).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine h1.isHermitian.sub ?_
      rw [IsHermitian, conjTranspose_smul, star_trivial, hW.isHermitian.eq]
    · simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      by_cases hx : x = 0
      · simp [hx]
      · have hpos := hW.dotProduct_mulVec_pos hx
        simp only [star_trivial] at hpos
        have hr := liml_ratio_ge h1 hW hx
        rw [le_div_iff₀ hpos] at hr
        linarith
  refine ⟨hpsd, ?_⟩
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hpos := hW.dotProduct_mulVec_pos hγ
  simp only [star_trivial] at hpos ⊢
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hmin, div_mul_cancel₀ _ hpos.ne', sub_self]

omit [DecidableEq k₂] in
/-- Hansen, (12.38), p. 349 (the first-order condition): if `γ̂ = (1, −β̂₂')'` minimises the
variance ratio (12.34), then `Y₂'(M₁ − κ̂M_Z)(Y₁ − Y₂β̂₂) = 0`, i.e.
`Y₂'(M₁ − κ̂M_Z)Y₂β̂₂ = Y₂'(M₁ − κ̂M_Z)Y₁` (printed with `X₂` for `Y₂` in places). -/
theorem eq_12_38 (Z : Matrix m l ℝ) (Z1 : Matrix m k₁ ℝ) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ)
    (hW : ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2).PosDef) (hZ1 : (Z1ᵀ * Z1).det ≠ 0)
    (β₂ : k₂ → ℝ)
    (hmin : limlK ((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) =
      limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2) *ᵥ limlGam β₂) /
        limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) *ᵥ limlGam β₂)) :
    Y2ᵀ *ᵥ ((annMat Z1 - limlK ((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) = 0 := by
  set Yt := limlYt y Y2
  set κ := limlK (Ytᵀ * annMat Z1 * Yt) (Ytᵀ * annMat Z * Yt)
  have h1 : (Ytᵀ * annMat Z1 * Yt).PosSemidef :=
    liml_sandwich_posSemidef Yt (idem_annMat_transpose Z1) (idem_annMat_idempotent Z1 hZ1)
  have hγ : limlGam β₂ ≠ 0 := by
    intro h
    have := congrFun h (Sum.inl ())
    simp [limlGam] at this
  have hk := (liml_kernel h1 hW hγ hmin).2
  have e2 : Yt *ᵥ limlGam β₂ = y - Y2 *ᵥ β₂ := liml_Yt_gam y Y2 β₂
  have e : (Ytᵀ * annMat Z1 * Yt - κ • (Ytᵀ * annMat Z * Yt)) *ᵥ limlGam β₂ =
      Ytᵀ *ᵥ ((annMat Z1 - κ • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) := by
    rw [← e2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [e] at hk
  funext j
  have := congrFun hk (Sum.inr j)
  rw [liml_Yt_transpose_inr] at this
  exact this

/-- `M_Z Z₁ = 0` and `M_Z M₁ = M_Z` when `Z₁ = ZS`. -/
theorem liml_ann_nested (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) :
    annMat Z * (Z * S) = 0 ∧ (Z * S)ᵀ * annMat Z = 0 ∧
      annMat Z * annMat (Z * S) = annMat Z := by
  have hPZ : projMat Z * (Z * S) = Z * S := Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S
  have h1 : annMat Z * (Z * S) = 0 := by rw [annMat, Matrix.sub_mul, Matrix.one_mul, hPZ,
    sub_self]
  have h2 : (Z * S)ᵀ * annMat Z = 0 := by
    have h := congrArg transpose h1
    rwa [transpose_mul, idem_annMat_transpose, transpose_zero] at h
  refine ⟨h1, h2, ?_⟩
  have e : annMat (Z * S) = 1 - projMat (Z * S) := rfl
  rw [e, Matrix.mul_sub, Matrix.mul_one, projMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- **Hansen, (12.37), p. 348 and pp. 349** (the derivation at the end of §12.13): if `β̂₂`
satisfies (12.38) for some `κ`, and `β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), then `(β̂₁, β̂₂)`
solves the `k`-class normal equations `X'(I − κM_Z)Xβ = X'(I − κM_Z)Y₁`, `X = [Z₁, Y₂]`; so
when `X'(I − κM_Z)X` is nonsingular it is the `k`-class estimator. -/
theorem eq_12_37 (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (κ : ℝ)
    (β₂ : k₂ → ℝ)
    (h38 : Y2ᵀ *ᵥ ((annMat (Z * S) - κ • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) = 0)
    (hK : ((fromCols (Z * S) Y2)ᵀ * (1 - κ • annMat Z) * fromCols (Z * S) Y2).det ≠ 0) :
    kClass κ (fromCols (Z * S) Y2) Z y =
      Sum.elim (((Z * S)ᵀ * (Z * S))⁻¹ *ᵥ ((Z * S)ᵀ *ᵥ (y - Y2 *ᵥ β₂))) β₂ := by
  obtain ⟨hMZ1, hZ1M, hMM⟩ := liml_ann_nested Z hZ S
  set Z1 := Z * S
  set X := fromCols Z1 Y2
  set A : Matrix m m ℝ := 1 - κ • annMat Z
  set β₁ := (Z1ᵀ * Z1)⁻¹ *ᵥ (Z1ᵀ *ᵥ (y - Y2 *ᵥ β₂))
  set u := y - Y2 *ᵥ β₂
  have hZ1u : IsUnit (Z1ᵀ * Z1).det := isUnit_iff_ne_zero.2 hZ1
  -- the fitted part: `Z₁β̂₁ = P₁u`
  have hfit : Z1 *ᵥ β₁ = projMat Z1 *ᵥ u := by
    simp only [β₁, u, projMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- the residual `Xβ̂ − Y₁ = −M₁u`
  have hres : X *ᵥ Sum.elim β₁ β₂ - y = -(annMat Z1 *ᵥ u) := by
    rw [fromCols_mulVec_sumElim, hfit, annMat, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [u]
    abel
  have hnorm : (Xᵀ * A * X) *ᵥ Sum.elim β₁ β₂ = Xᵀ *ᵥ (A *ᵥ y) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_sub, hres, Matrix.mulVec_neg, Matrix.mulVec_neg, neg_eq_zero]
    rw [transpose_fromCols, fromRows_mulVec]
    have hb1 : Z1ᵀ *ᵥ (A *ᵥ (annMat Z1 *ᵥ u)) = 0 := by
      have e : Z1ᵀ * A = Z1ᵀ := by
        simp only [A, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hZ1M, smul_zero, sub_zero]
      rw [Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec, idem_transpose_mul_annMat Z1 hZ1,
        Matrix.zero_mulVec]
    have hb2 : Y2ᵀ *ᵥ (A *ᵥ (annMat Z1 *ᵥ u)) = 0 := by
      have e : A *ᵥ (annMat Z1 *ᵥ u) = (annMat Z1 - κ • annMat Z) *ᵥ u := by
        simp only [A, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          hMM]
      rw [e]
      exact h38
    rw [hb1, hb2]
    funext i
    rcases i <;> rfl
  change (Xᵀ * A * X)⁻¹ *ᵥ (Xᵀ *ᵥ (A *ᵥ y)) = _
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hK),
    Matrix.one_mulVec]

/-- **Hansen, (12.34)–(12.37), pp. 348–349: LIML is the `k`-class estimator with the smallest
root `κ̂`.** If `γ̂ = (1, −β̂₂')'` minimises the variance ratio (12.34) and
`β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), then `(β̂₁, β̂₂)` is the `k`-class estimator
`(X'(I − κ̂M_Z)X)⁻¹X'(I − κ̂M_Z)Y₁` with `κ̂` the minimum (12.36) (when that matrix is
nonsingular). Hayashi (p. 541, (8.6.9)) cites this to Davidson–MacKinnon; it is proved here. -/
theorem liml_eq_kclass (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ)
    (hW : ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2).PosDef) (β₂ : k₂ → ℝ)
    (hmin : limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) =
      limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2) *ᵥ limlGam β₂) /
        limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) *ᵥ limlGam β₂))
    (hK : ((fromCols (Z * S) Y2)ᵀ * (1 - limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) • annMat Z) * fromCols (Z * S) Y2).det ≠ 0) :
    kClass (limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2)) (fromCols (Z * S) Y2) Z y =
      Sum.elim (((Z * S)ᵀ * (Z * S))⁻¹ *ᵥ ((Z * S)ᵀ *ᵥ (y - Y2 *ᵥ β₂))) β₂ :=
  eq_12_37 Z hZ S hZ1 y Y2 _ β₂ (eq_12_38 Z (Z * S) y Y2 hW hZ1 β₂ hmin) hK

/-- Hansen, p. 349: the `k`-class estimator is the IV estimator with instrument
`X̃ = (I − κM_Z)X`, and `X̃ = [Z₁, Y₂ − κÛ₂]` with `Û₂ = M_ZY₂` the reduced-form residuals. -/
theorem liml_iv_form (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (Y2 : Matrix m k₂ ℝ) (y : m → ℝ) (κ : ℝ) :
    kClass κ (fromCols (Z * S) Y2) Z y =
        (((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ * fromCols (Z * S) Y2)⁻¹ *ᵥ
          (((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ *ᵥ y) ∧
      (1 - κ • annMat Z) * fromCols (Z * S) Y2 =
        fromCols (Z * S) (Y2 - κ • (annMat Z * Y2)) := by
  have hsym : (1 - κ • annMat Z)ᵀ = 1 - κ • annMat Z := by
    rw [transpose_sub, transpose_one, transpose_smul, idem_annMat_transpose]
  have ht : ((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ =
      (fromCols (Z * S) Y2)ᵀ * (1 - κ • annMat Z) := by
    rw [transpose_mul, hsym]
  refine ⟨?_, ?_⟩
  · rw [ht, kClass]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_fromCols, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      (liml_ann_nested Z hZ S).1, smul_zero, sub_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]

/-- Hansen, p. 356: with `μ = κ − 1`, `I − κM_Z = P_Z − μM_Z`, so the `k`-class estimator is
`(X'P_ZX − μX'M_ZX)⁻¹(X'P_ZY₁ − μX'M_ZY₁)`. -/
theorem liml_mu_form {k : Type*} [Fintype k] [DecidableEq k] (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (y : m → ℝ) (κ : ℝ) :
    kClass κ X Z y = (Xᵀ * projMat Z * X - (κ - 1) • (Xᵀ * annMat Z * X))⁻¹ *ᵥ
      ((Xᵀ * projMat Z) *ᵥ y - (κ - 1) • ((Xᵀ * annMat Z) *ᵥ y)) := by
  have e : (1 : Matrix m m ℝ) - κ • annMat Z = projMat Z - (κ - 1) • annMat Z := by
    rw [annMat, sub_smul, one_smul, smul_sub]
    abel
  rw [kClass, e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Hansen, p. 356: `μ̂ = κ̂ − 1` is the minimum of the ratio `γ'(W₁ − W)γ/γ'Wγ` (with
`W₁ − W = Ỹ'(P_Z − P₁)Ỹ`, Hayashi's `liml_W_sub`, and `P_Z − P₁ = P₂`, `est_projMat_split`). -/
theorem liml_mu {ι : Type*} [Fintype ι] [Nonempty ι] {W1 W : Matrix ι ι ℝ}
    (h1 : W1.PosSemidef) (hW : W.PosDef) :
    limlK W1 W - 1 = limlK (W1 - W) W := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hshift : {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ ((W1 - W) *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} =
      (fun r => r - 1) '' {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} := by
    ext r
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
      have hpos := hW.dotProduct_mulVec_pos hb
      simp only [star_trivial] at hpos
      rw [sub_mulVec, dotProduct_sub, sub_div, div_self hpos.ne']
    · rintro ⟨r', ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      have hpos := hW.dotProduct_mulVec_pos hb
      simp only [star_trivial] at hpos
      rw [sub_mulVec, dotProduct_sub, sub_div, div_self hpos.ne']
  rw [limlK, limlK, hshift]
  have hne : {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)}.Nonempty :=
    ⟨_, Pi.single i 1, by simp, rfl⟩
  have hbdd : BddBelow {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨b', hb', rfl⟩
    have h1' := h1.dotProduct_mulVec_nonneg b'
    have h2' := (hW.dotProduct_mulVec_pos hb').le
    simp only [star_trivial] at h1' h2'
    exact div_nonneg h1' h2'
  exact Monotone.map_csInf_of_continuousAt (f := fun r : ℝ => r - 1)
    (continuous_sub_right 1).continuousAt (fun a b h => sub_le_sub_right h 1) hne hbdd

end Hansen.InstrumentalVariables
