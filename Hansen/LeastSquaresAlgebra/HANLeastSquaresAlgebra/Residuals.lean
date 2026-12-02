/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Moments

/-!
# Residuals, the projection and annihilator matrices, error variance and R²

Hansen, *Econometrics* (2022), §§3.8–3.15, pp. 70–77.

Most of these facts are proved, in matrix form, in Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and
in the projection API of the Foundations (`EMFMatrixAlgebra`: `projMat`, `annMat`); here they are
stated in Hansen's form (sums over observations, Hansen's numbering), citing those proofs.

Proved:
* (3.14)–(3.17): `Yᵢ = Xᵢ'β̂ + êᵢ`, `Σ Xᵢêᵢ = 0`, mean residual zero with a constant
  (`eq_3_15`, `eq_3_16`, `eq_3_17`);
* §3.9: `α̂ = Ȳ − X̄'β̂` and the demeaned formula (3.18) in both printed forms
  (`res_intercept`, `eq_3_18`);
* **Theorem 3.2** (`theorem_3_2`);
* §3.11: `PZ = Z` for `Z = XΓ`, `PY = Ŷ`, and for `X = 1ₙ`, `P = n⁻¹1ₙ1ₙ'`, `PY = 1ₙȲ`
  (`res_projMat_mul_range`, `res_projMat_fitted`, `res_projMat_oneCol`);
* **Theorem 3.3**, corrected (`theorem_3_3`, `res_theorem_3_3_part4`), with the counterexamples
  `theorem_3_3_printed_false_rank` and `theorem_3_3_part4_printed_false`;
* §3.12: (3.21)–(3.24) (`eq_3_21`, `eq_3_22`, `eq_3_23`, `eq_3_24`), and `M` for `X = 1ₙ`
  demeans (`res_annMat_oneCol`);
* §3.13: `σ̃²`, `σ̂²` ((3.25)–(3.27)), (3.28) (`eq_3_28`) and `σ̃² − σ̂² = n⁻¹e'Pe ≥ 0`
  (`res_sigmaTilde2_sub_sigmaHat2`);
* §3.14: (3.29), (3.30), the analysis of variance in both forms, and the two forms of `R²`
  (`eq_3_29`, `eq_3_30`, `res_anova`, `res_anova_centred`, `res_rsq_two_forms`);
* §3.15: `Ŷ` is the point of the range space `R(X)` closest to `Y`, and `ê ⟂ R(X)`
  (`res_projection_closest`).

Correction (docs/corrections.md, items 1–2): Theorem 3.3 assumes only `n ≥ k`; the inverse
`(X'X)⁻¹` needs `rank X = k`, and part 4 ("the eigenvalues of `P` are 1 and 0") has no zero
eigenvalue when `k = n`.
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §3.8 Least squares residuals -/

/-- Hansen, (3.14)–(3.15), p. 70: `Yᵢ = Ŷᵢ + êᵢ = Xᵢ'β̂ + êᵢ`. -/
theorem eq_3_15 (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    y i = fitted X y i + olsResid X y i ∧ y i = X i ⬝ᵥ olsCoef X y + olsResid X y i := by
  simp only [fitted, olsResid, Pi.sub_apply, mulVec]
  constructor <;> ring

/-- Hansen, (3.16), p. 71: `Σ Xᵢêᵢ = 0`. -/
theorem eq_3_16 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    ∑ i, olsResid X y i • X i = 0 := by
  rw [← (eq_1_2_6 X (olsResid X y)).2]
  exact (eq_1_2_3 X hX y).2

/-- Hansen, (3.17), p. 71: when `Xᵢ` contains a constant, `n⁻¹ Σ êᵢ = 0`. -/
theorem eq_3_17 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, olsResid X y i = 0 := by
  rw [alg_sum_resid_eq_zero X hX y hc, mul_zero]

/-! ### §3.9 Demeaned regressors -/

variable {k₂ : Type*} [Fintype k₂] [DecidableEq k₂]

/-- The vector of sample means `X̄` of the columns of `X`. -/
noncomputable def colMeans (X : Matrix n k ℝ) : k → ℝ := fun j => sampleMean fun i => X i j

omit [Fintype k] [DecidableEq k] in
/-- `Σ (Xᵢ − X̄) = 0`. -/
theorem res_sum_sub_colMeans [Nonempty n] (X : Matrix n k ℝ) : ∑ i, (X i - colMeans X) = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext j
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, colMeans, sampleMean, Pi.zero_apply]
  field_simp
  ring

omit [Fintype k] [DecidableEq k] [Fintype k₂] [DecidableEq k₂] in
/-- `Σ (Yᵢ − Ȳ) = 0`. -/
theorem res_sum_sub_mean [Nonempty n] (y : n → ℝ) : ∑ i, (y i - sampleMean y) = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean]
  field_simp
  ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §3.9, p. 71: with the intercept `α̂` and slopes `β̂` (regressors `[1ₙ X]`), the first
normal equation gives `α̂ = Ȳ − X̄'β̂` (Hayashi's `fwl_demeaned_normal_equations`). -/
theorem res_intercept [Nonempty n] (X : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X)ᵀ * fromCols (oneCol n) X).det ≠ 0) (y : n → ℝ) :
    olsCoef (fromCols (oneCol n) X) y (Sum.inl 0) =
      sampleMean y - colMeans X ⬝ᵥ fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j) := by
  have h := (fwl_demeaned_normal_equations X hX y).1
  unfold colMeans
  linarith

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (3.18), p. 71, both printed forms: the slope coefficients of the regression on
`[1ₙ X]` are `β̂ = (Σ Xᵢ(Xᵢ − X̄)')⁻¹ Σ Xᵢ(Yᵢ − Ȳ) = (Σ (Xᵢ − X̄)(Xᵢ − X̄)')⁻¹ Σ (Xᵢ − X̄)(Yᵢ − Ȳ)`,
least squares on demeaned data without an intercept (Hayashi's `fwl_demeaned`). -/
theorem eq_3_18 [Nonempty n] (X : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X)ᵀ * fromCols (oneCol n) X).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
        (∑ i, vecMulVec (X i) (X i - colMeans X))⁻¹ *ᵥ ∑ i, (y i - sampleMean y) • X i ∧
      (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
        (∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X))⁻¹ *ᵥ
          ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
  classical
  obtain ⟨-, -, hy, hXc⟩ := fwl_centering_props y X
  have h2 : (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
      (∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X))⁻¹ *ᵥ
        ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
    rw [fwl_demeaned X hX y, olsCoef, (eq_1_2_6 (centering n * X) (centering n *ᵥ y)).1,
      (eq_1_2_6 (centering n * X) (centering n *ᵥ y)).2, hXc, hy]
    rfl
  refine ⟨?_, h2⟩
  rw [h2]
  have hA : ∑ i, vecMulVec (X i) (X i - colMeans X) =
      ∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X) := by
    have : ∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X) =
        ∑ i, vecMulVec (X i) (X i - colMeans X) -
          vecMulVec (colMeans X) (∑ i, (X i - colMeans X)) := by
      ext a b
      simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.sub_apply, Pi.sub_apply,
        Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, res_sum_sub_colMeans, vecMulVec_zero, sub_zero]
  have hc : ∑ i, (y i - sampleMean y) • X i =
      ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
    have : ∑ i, (y i - sampleMean y) • (X i - colMeans X) =
        ∑ i, (y i - sampleMean y) • X i - (∑ i, (y i - sampleMean y)) • colMeans X := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _
    rw [this, res_sum_sub_mean, zero_smul, sub_zero]
  rw [hA, hc]

/-! ### §3.10 Matrix notation -/

/-- Hansen, **Theorem 3.2** (p. 73): `β̂ = (X'X)⁻¹(X'Y)`, `ê = Y − Xβ̂`, `X'ê = 0`. -/
theorem theorem_3_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) ∧ olsResid X y = y - X *ᵥ olsCoef X y ∧
      Xᵀ *ᵥ olsResid X y = 0 :=
  ⟨rfl, rfl, (eq_1_2_3 X hX y).2⟩

/-! ### §3.11 The projection matrix -/

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, p. 73: `PX = X`, and `PZ = Z` for every `Z = XΓ` in the range space of `X`. -/
theorem res_projMat_mul_range (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (Γ : Matrix k k₂ ℝ) : projMat X * X = X ∧ projMat X * (X * Γ) = X * Γ := by
  refine ⟨idem_projMat_mul_self X hX, ?_⟩
  rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]

/-- Hansen, p. 73: `PY = X(X'X)⁻¹X'Y = Xβ̂ = Ŷ`, the hat matrix. -/
theorem res_projMat_fitted (X : Matrix n k ℝ) (y : n → ℝ) :
    projMat X *ᵥ y = fitted X y := (alg_fitted_eq_proj X y).symm

/-- Hansen, p. 73: for `X = 1ₙ`, `P = 1ₙ(1ₙ'1ₙ)⁻¹1ₙ' = n⁻¹1ₙ1ₙ'` and `PY = 1ₙȲ`. -/
theorem res_projMat_oneCol [Nonempty n] (y : n → ℝ) :
    projMat (oneCol n) *ᵥ y = (fun _ => sampleMean y) ∧
      projMat (oneCol n) = (Fintype.card n : ℝ)⁻¹ • Matrix.of fun (_ _ : n) => (1 : ℝ) := by
  classical
  have hP : ∀ v : n → ℝ, projMat (oneCol n) *ᵥ v = fun _ => sampleMean v := by
    intro v
    rw [← alg_fitted_eq_proj, fitted, fwl_ols_oneCol]
    ext i
    simp [mulVec, dotProduct, oneCol]
  refine ⟨hP y, ?_⟩
  ext i j
  have h := congrFun (hP (Pi.single j 1)) i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, sampleMean, Finset.sum_pi_single']
  simp [div_eq_inv_mul]

/-! ### Theorem 3.3 -/

/-- Hansen, **Theorem 3.3** (p. 74), corrected: for an `n × k` matrix `X` of **rank `k`** (the
printed hypothesis `n ≥ k` does not make `X'X` invertible; corrections, item 1), the projection
matrix `P` is (1) symmetric, (2) idempotent, (3) `tr P = k`, (4) its eigenvalues are `0` or `1`,
(5) exactly `k` eigenvalues equal `1` and `n − k` equal `0`, and (6) `rank P = k`. The proofs are
F1's projection API (`idem_projMat_*`, `idem_rank_eq_trace`). -/
theorem theorem_3_3 [DecidableEq n] (X : Matrix n k ℝ) (hX : X.rank = Fintype.card k) :
    (projMat X)ᵀ = projMat X ∧ projMat X * projMat X = projMat X ∧
      (projMat X).trace = Fintype.card k ∧
      (∀ i, (idem_projMat_isHermitian X).eigenvalues i = 0 ∨
        (idem_projMat_isHermitian X).eigenvalues i = 1) ∧
      (Fintype.card {i // (idem_projMat_isHermitian X).eigenvalues i = 1} = Fintype.card k ∧
        Fintype.card {i // (idem_projMat_isHermitian X).eigenvalues i = 0} =
          Fintype.card n - Fintype.card k) ∧
      (projMat X).rank = Fintype.card k := by
  classical
  have hdet : (Xᵀ * X).det ≠ 0 := (idem_gram_det_ne_zero_iff X).mpr hX
  have hH := idem_projMat_isHermitian X
  have hI := idem_projMat_idempotent X hdet
  have h01 := idem_eigenvalues hH hI
  have h1 : Fintype.card {i // hH.eigenvalues i = 1} = Fintype.card k := by
    rw [← (idem_rank_eq_trace hH hI).2, idem_rank_projMat X hdet]
  refine ⟨idem_projMat_transpose X, hI, idem_trace_projMat X hdet, h01, ⟨h1, ?_⟩,
    idem_rank_projMat X hdet⟩
  rw [← h1, ← Fintype.card_subtype_compl]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rcases h01 i with h | h <;> simp [h])

/-- Hansen, Theorem 3.3.4 (p. 74), corrected: for `X` of rank `k`, `0` is an eigenvalue of `P`
exactly when `k < n`, and `1` is an eigenvalue exactly when `k > 0`. So "the eigenvalues of `P`
are 1 and 0" holds (both occur) only for `0 < k < n`. -/
theorem res_theorem_3_3_part4 [DecidableEq n] (X : Matrix n k ℝ) (hX : X.rank = Fintype.card k) :
    ((∃ i, (idem_projMat_isHermitian X).eigenvalues i = 0) ↔ Fintype.card k < Fintype.card n) ∧
      ((∃ i, (idem_projMat_isHermitian X).eigenvalues i = 1) ↔ 0 < Fintype.card k) := by
  obtain ⟨-, -, -, -, ⟨h1, h0⟩, -⟩ := theorem_3_3 X hX
  have hkn : Fintype.card k ≤ Fintype.card n := hX ▸ X.rank_le_card_height
  constructor
  · rw [← Fintype.card_pos_iff.trans (nonempty_subtype), h0]
    omega
  · rw [← Fintype.card_pos_iff.trans (nonempty_subtype), h1]

/-- Hansen, Theorem 3.3 (p. 74), printed hypothesis "`n ≥ k`" is not enough: `X = 0` (`n = 2`,
`k = 1`) has `n ≥ k`, yet `tr P = 0 ≠ k` and `rank P = 0 ≠ k` (with `(X'X)⁻¹` undefined; Lean's
convention `0⁻¹ = 0` gives `P = 0`). -/
theorem theorem_3_3_printed_false_rank :
    Fintype.card (Fin 1) ≤ Fintype.card (Fin 2) ∧
      (projMat (0 : Matrix (Fin 2) (Fin 1) ℝ)).trace ≠ Fintype.card (Fin 1) ∧
      (projMat (0 : Matrix (Fin 2) (Fin 1) ℝ)).rank ≠ Fintype.card (Fin 1) := by
  have hP : projMat (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by simp [projMat]
  refine ⟨by simp, ?_, ?_⟩
  · rw [hP]; simp
  · rw [hP, rank_zero]; simp

/-- Hansen, Theorem 3.3.4 (p. 74), printed: "the eigenvalues of `P` are 1 and 0" fails when
`k = n`: for `X = I₁` (`n = k = 1`, rank 1) `P` has no zero eigenvalue. -/
theorem theorem_3_3_part4_printed_false :
    ¬ ∃ i, (idem_projMat_isHermitian (1 : Matrix (Fin 1) (Fin 1) ℝ)).eigenvalues i = 0 := by
  rw [(res_theorem_3_3_part4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp)).1]
  simp

/-! ### §3.12 The annihilator matrix -/

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, (3.21), p. 74: `MX = 0`; `MZ = 0` for `Z = XΓ` in the range space of `X`; `MP = 0`;
`M` is symmetric and idempotent. -/
theorem eq_3_21 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (Γ : Matrix k k₂ ℝ) :
    annMat X * X = 0 ∧ annMat X * (X * Γ) = 0 ∧ annMat X * projMat X = 0 ∧
      (annMat X)ᵀ = annMat X ∧ annMat X * annMat X = annMat X := by
  refine ⟨idem_annMat_mul_self X hX, ?_, (idem_projMat_mul_annMat X hX).2,
    idem_annMat_transpose X, idem_annMat_idempotent X hX⟩
  rw [← Matrix.mul_assoc, idem_annMat_mul_self X hX, Matrix.zero_mul]

/-- Hansen, (3.22), p. 75: `tr M = n − k`, and hence `rank M = n − k`. -/
theorem eq_3_22 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (annMat X).trace = Fintype.card n - Fintype.card k ∧
      ((annMat X).rank : ℝ) = Fintype.card n - Fintype.card k :=
  ⟨idem_trace_annMat X hX, idem_rank_annMat X hX⟩

/-- Hansen, (3.23), p. 75: `MY = Y − PY = Y − Xβ̂ = ê`. -/
theorem eq_3_23 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) :
    annMat X *ᵥ y = olsResid X y :=
  (alg_resid_eq_ann X y).1.symm

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 75: for `X = 1ₙ` the annihilator creates demeaned values, `MY = Y − 1ₙȲ`
(Hayashi's `fwl_centering_props`). -/
theorem res_annMat_oneCol [DecidableEq n] [Nonempty n] (y : n → ℝ) :
    annMat (oneCol n) *ᵥ y = y - fun _ => sampleMean y :=
  (fwl_centering_props y (0 : Matrix n n ℝ)).2.2.1

/-- Hansen, (3.24), p. 75: if `Y = Xβ + e`, then `ê = MY = M(Xβ + e) = Me`. -/
theorem eq_3_24 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (e : n → ℝ) : olsResid X (X *ᵥ β + e) = annMat X *ᵥ e :=
  alg_resid_eq_ann_err X hX β e

/-! ### §3.13 Estimation of error variance -/

/-- Hansen, (3.25) and (3.27), p. 75: the idealised estimator `σ̃² = n⁻¹ Σ eᵢ² = n⁻¹e'e`
computed from the (unobserved) errors. -/
noncomputable def sigmaTilde2 (e : n → ℝ) : ℝ := (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ e)

/-- Hansen, (3.26)–(3.27), p. 75: the feasible estimator `σ̂² = n⁻¹ Σ êᵢ² = n⁻¹ê'ê`. -/
noncomputable def sigmaHat2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * (olsResid X y ⬝ᵥ olsResid X y)

/-- Hansen, (3.26), p. 75: the sum form `σ̂² = n⁻¹ Σ êᵢ²`. -/
theorem res_sigmaHat2_sum (X : Matrix n k ℝ) (y : n → ℝ) :
    sigmaHat2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, olsResid X y i ^ 2 := by
  simp [sigmaHat2, dotProduct, sq]

/-- Hansen, (3.28), p. 75: if `Y = Xβ + e`, `σ̂² = n⁻¹ê'ê = n⁻¹e'MMe = n⁻¹e'Me`. -/
theorem eq_3_28 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (e : n → ℝ) : sigmaHat2 X (X *ᵥ β + e) = (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (annMat X *ᵥ e)) := by
  rw [sigmaHat2, (eq_1_2_12 X hX β e).2]

/-- Hansen, p. 76: `σ̃² − σ̂² = n⁻¹e'e − n⁻¹e'Me = n⁻¹e'Pe ≥ 0`; the feasible estimator is
numerically smaller than the idealised one. -/
theorem res_sigmaTilde2_sub_sigmaHat2 (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    sigmaTilde2 e - sigmaHat2 X (X *ᵥ β + e) =
        (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) ∧
      sigmaHat2 X (X *ᵥ β + e) ≤ sigmaTilde2 e := by
  classical
  have h : sigmaTilde2 e - sigmaHat2 X (X *ᵥ β + e) =
      (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) := by
    rw [eq_3_28 X hX β e, sigmaTilde2, annMat, sub_mulVec, one_mulVec, dotProduct_sub]
    ring
  refine ⟨h, ?_⟩
  have hP := ((idem_projMat_annMat_posSemidef X hX).1).dotProduct_mulVec_nonneg e
  rw [star_trivial] at hP
  have : 0 ≤ (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hP
  linarith

/-! ### §3.14 Analysis of variance -/

/-- Hansen, (3.29), p. 76: `Y = PY + MY = Ŷ + ê`. -/
theorem eq_3_29 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) :
    y = projMat X *ᵥ y + annMat X *ᵥ y ∧ y = fitted X y + olsResid X y := by
  constructor
  · rw [annMat, sub_mulVec, one_mulVec]; abel
  · rw [olsResid, fitted]; abel

/-- Hansen, (3.30), p. 76: the decomposition is orthogonal, `Ŷ'ê = (PY)'(MY) = Y'PMY = 0`. -/
theorem eq_3_30 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    fitted X y ⬝ᵥ olsResid X y = 0 ∧ (projMat X *ᵥ y) ⬝ᵥ (annMat X *ᵥ y) = 0 := by
  refine ⟨alg_fitted_dot_resid X hX y, ?_⟩
  rw [← alg_fitted_eq_proj, ← (alg_resid_eq_ann X y).1]
  exact alg_fitted_dot_resid X hX y

/-- Hansen, p. 76: `Y'Y = Ŷ'Ŷ + ê'ê`, i.e. `Σ Yᵢ² = Σ Ŷᵢ² + Σ êᵢ²` (Hayashi's `eq_1_2_15`). -/
theorem res_anova (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    ∑ i, y i ^ 2 = ∑ i, fitted X y i ^ 2 + ∑ i, olsResid X y i ^ 2 := by
  have h := eq_1_2_15 X hX y
  simpa [dotProduct, sq] using h

/-- Hansen, p. 76, the analysis-of-variance formula: when `X` contains a constant,
`(Ŷ − 1ₙȲ)'ê = 0` and `Σ (Yᵢ − Ȳ)² = Σ (Ŷᵢ − Ȳ)² + Σ êᵢ²` (Hayashi's `eq_1_2_17`). -/
theorem res_anova_centred (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (fitted X y - fun _ => sampleMean y) ⬝ᵥ olsResid X y = 0 ∧
      ∑ i, (y i - sampleMean y) ^ 2 =
        ∑ i, (fitted X y i - sampleMean y) ^ 2 + ∑ i, olsResid X y i ^ 2 := by
  refine ⟨?_, eq_1_2_17 X hX y hc⟩
  rw [sub_dotProduct, alg_fitted_dot_resid X hX y]
  have hs := alg_sum_resid_eq_zero X hX y hc
  simp only [dotProduct, ← Finset.mul_sum, hs, mul_zero, sub_zero]

/-- Hansen, p. 76: the two printed forms of the coefficient of determination agree when `X`
contains a constant: `R² = Σ (Ŷᵢ − Ȳ)²/Σ (Yᵢ − Ȳ)² = 1 − Σ êᵢ²/Σ (Yᵢ − Ȳ)²` (Hayashi's `rsq`,
`alg_rsq_bounds`), and `0 ≤ R² ≤ 1`. -/
theorem res_rsq_two_forms (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (hy : 0 < tss y) :
    (∑ i, (fitted X y i - sampleMean y) ^ 2) / tss y = 1 - (∑ i, olsResid X y i ^ 2) / tss y ∧
      0 ≤ rsq X y ∧ rsq X y ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := alg_rsq_bounds X hX y hc hy
  refine ⟨?_, h2, h3⟩
  rw [← h1, rsq]
  simp [dotProduct, sq]

/-! ### §3.15 Projections -/

/-- Hansen, §3.15, p. 77: the fitted value `Ŷ = PY` lies in the range space `R(X)`, the residual
`ê = Y − Ŷ` is orthogonal to every vector of `R(X)`, and `Ŷ` is the point of `R(X)` closest to
`Y`. -/
theorem res_projection_closest (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    (∃ b, fitted X y = X *ᵥ b) ∧ (∀ b, (X *ᵥ b) ⬝ᵥ olsResid X y = 0) ∧
      ∀ b, (y - fitted X y) ⬝ᵥ (y - fitted X y) ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) := by
  refine ⟨⟨olsCoef X y, rfl⟩, fun b => ?_, fun b => ?_⟩
  · rw [dotProduct_comm, alg_dot_mulVec, (eq_1_2_3 X hX y).2, zero_dotProduct]
  · exact (eq_1_2_1 X hX y b).2

end Hansen.LeastSquaresAlgebra
