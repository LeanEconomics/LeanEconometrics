/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Residuals
import EMFMatrixAlgebra.LinearSystems
import Mathlib.Algebra.Order.Chebyshev

/-!
# Leverage, leave-one-out regression, influence, computation and collinearity

Hansen, *Econometrics* (2022), §§3.19–3.24, pp. 81–89.

The leverage value `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ` (3.40) is Hayashi's `leverage` (Hayashi's `pᵢ`), and the
leave-one-out formula is Hayashi's (1.2.19) (`Hayashi.FiniteSampleOLS.eq_1_2_19`); here they are
put in Hansen's form.

Proved:
* **Theorem 3.6** (`theorem_3_6`): `0 ≤ hᵢᵢ ≤ 1`, `hᵢᵢ ≥ 1/n` with an intercept (new here, by
  Cauchy–Schwarz on `hᵢᵢ = Σⱼ Pⱼᵢ²` and `Σⱼ Pⱼᵢ = 1`), `Σ hᵢᵢ = k`;
* the maximal leverage `h̄` (3.41): `k/n ≤ h̄ ≤ 1`, complete balance `hᵢᵢ = h̄ = k/n`, and a
  dummy regressor equal to `1` for a single observation gives `hᵢᵢ = 1` and `êᵢ = 0`
  (`hBar`, `lev_hBar_bounds`, `lev_balanced`, `lev_single_dummy`);
* the leave-one-out estimator (3.42) (`looCoef`, `eq_3_42`); `X₍₋ᵢ₎` has full rank iff
  `hᵢᵢ < 1`, by `det(X'X − XᵢXᵢ') = det(X'X)(1 − hᵢᵢ)` (`lev_det_loo`, `lev_loo_rank_iff`);
* **Theorem 3.7**, corrected with the hypothesis `hᵢᵢ < 1` (`theorem_3_7`), and the
  counterexample `theorem_3_7_printed_false` (`hᵢᵢ = 1`: the leave-one-out least squares problem
  has minimisers with different predictions, so `β̂₍₋ᵢ₎` and `ẽᵢ` are undefined);
* (3.45) `ẽ = M*ê` with `M* = (Iₙ − diag hᵢᵢ)⁻¹` (`eq_3_45`), (3.46) (`looSigma2`, `eq_3_46`);
* §3.21: (3.48), `Ŷᵢ − Ỹᵢ = hᵢᵢẽᵢ`, and `Influence = max|Ŷᵢ − Ỹᵢ| = max|hᵢᵢẽᵢ|` (`eq_3_48`,
  `lev_fitted_sub_loo`, `lev_influence`);
* §3.23: (3.50) and (3.51) are algebraically identical (`eq_3_50_3_51`, F1's `linsys_unique`);
* §3.24: `X'X` is singular iff the columns of `X` are linearly dependent, and the collinearity
  cases 1, 3, 4 and 6 (`lev_collinear_iff`, `lev_collinear_repeated`, `lev_dummy_sq`,
  `lev_collinear_zero_col`, `lev_collinear_wide`).
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §3.19 Leverage values -/

/-- `hᵢᵢ = Σⱼ Pⱼᵢ²`, since `P` is symmetric and idempotent. -/
theorem lev_leverage_eq_sum_sq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    leverage X i = ∑ j, projMat X j i ^ 2 := by
  have hT := idem_projMat_transpose X
  have h := congrFun (congrFun (idem_projMat_idempotent X hX) i) i
  rw [eq_1_2_20, ← h, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, ← hT, transpose_apply, hT]

/-- With an intercept, `Σⱼ Pⱼᵢ = 1`: the vector of ones lies in the range of `X`, so `P1 = 1`. -/
theorem lev_sum_projMat_col (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (i : n) : ∑ j, projMat X j i = 1 := by
  obtain ⟨c, hc⟩ := hc
  have h1 : projMat X *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 :=
    (idem_projMat_mulVec_eq_self_iff X hX _).mpr ⟨c, hc.symm⟩
  have := congrFun h1 i
  simp only [mulVec, dotProduct, mul_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← idem_projMat_transpose X, transpose_apply, idem_projMat_transpose]

/-- Hansen, **Theorem 3.6** (p. 82), for `X` of rank `k` (needed for `(X'X)⁻¹` in (3.40); as
throughout the chapter): (1) `0 ≤ hᵢᵢ ≤ 1`; (2) `hᵢᵢ ≥ 1/n` if `X` includes an intercept;
(3) `Σᵢ hᵢᵢ = k`. Parts 1 and 3 are Hayashi's (1.2.21) (`eq_1_2_21`). -/
theorem theorem_3_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ i, 0 ≤ leverage X i ∧ leverage X i ≤ 1) ∧
      ((∃ c : k → ℝ, X *ᵥ c = fun _ => 1) → ∀ i, (Fintype.card n : ℝ)⁻¹ ≤ leverage X i) ∧
      ∑ i, leverage X i = Fintype.card k := by
  refine ⟨(eq_1_2_21 X hX).1, fun hc i => ?_, (eq_1_2_21 X hX).2⟩
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => projMat X j i)
  rw [lev_sum_projMat_col X hX hc i, ← lev_leverage_eq_sum_sq X hX i, Finset.card_univ] at hcs
  rw [inv_le_iff_one_le_mul₀' hn]
  simpa using hcs

/-- Hansen, (3.41), p. 82: the maximal leverage value `h̄ = maxᵢ hᵢᵢ`. -/
noncomputable def hBar [Nonempty n] (X : Matrix n k ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (leverage X)

/-- Hansen, p. 82: `k/n ≤ h̄ ≤ 1` (the average leverage is `k/n` by Theorem 3.6.3). -/
theorem lev_hBar_bounds [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (Fintype.card k : ℝ) / Fintype.card n ≤ hBar X ∧ hBar X ≤ 1 := by
  obtain ⟨h01, -, hsum⟩ := theorem_3_6 X hX
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [div_le_iff₀ hn, ← hsum]
    calc ∑ i, leverage X i ≤ ∑ _i : n, hBar X :=
          Finset.sum_le_sum fun i hi => Finset.le_sup' (leverage X) hi
      _ = hBar X * Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · exact Finset.sup'_le _ _ fun i _ => (h01 i).2

/-- Hansen, p. 82: complete balance — if all leverage values are equal then
`hᵢᵢ = h̄ = k/n`. -/
theorem lev_balanced [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (heq : ∀ i j, leverage X i = leverage X j) (i : n) :
    leverage X i = (Fintype.card k : ℝ) / Fintype.card n ∧ hBar X = leverage X i := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum := (theorem_3_6 X hX).2.2
  have hc : ∑ j, leverage X j = Fintype.card n * leverage X i := by
    rw [Finset.sum_congr rfl fun j _ => heq j i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  refine ⟨by rw [eq_div_iff hn, mul_comm, ← hc, hsum], ?_⟩
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => (heq j i).le) ?_
  exact Finset.le_sup' (leverage X) (Finset.mem_univ i)

/-- Hansen, p. 82: the most extreme case `h̄ = 1` occurs with a dummy regressor that equals `1`
for observation `i` only: then `hᵢᵢ = 1`, and the residual `êᵢ = 0` whatever `Y`. -/
theorem lev_single_dummy [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n)
    (j : k) (hj : ∀ l, X l j = if l = i then 1 else 0) (y : n → ℝ) :
    leverage X i = 1 ∧ olsResid X y i = 0 := by
  have hs : projMat X *ᵥ Pi.single i 1 = Pi.single i 1 := by
    refine (idem_projMat_mulVec_eq_self_iff X hX _).mpr ⟨Pi.single j 1, ?_⟩
    ext l
    simp [mulVec, dotProduct, Pi.single_apply, hj]
  have hcol : ∀ l, projMat X l i = if l = i then 1 else 0 := fun l => by
    have := congrFun hs l
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  refine ⟨by rw [eq_1_2_20, hcol]; simp, ?_⟩
  rw [(alg_resid_eq_ann X y).1, annMat, sub_mulVec, one_mulVec, Pi.sub_apply]
  have : (projMat X *ᵥ y) i = y i := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun l _ hl => by
      rw [← idem_projMat_transpose X, transpose_apply, hcol]; simp [hl]) (by simp)]
    rw [← idem_projMat_transpose X, transpose_apply, hcol]; simp
  rw [this, sub_self]

/-! ### §3.20 Leave-one-out regression -/

/-- Hansen, (3.42), p. 83: the leave-one-out estimator `β̂₍₋ᵢ₎`, least squares on the sample
without observation `i`. -/
noncomputable def looCoef [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : k → ℝ :=
  olsCoef (X.submatrix (fun j : {j // j ≠ i} => j.1) id) (fun j => y j.1)

/-- Hansen, p. 83: the leave-one-out prediction error `ẽᵢ = Yᵢ − Ỹᵢ = Yᵢ − Xᵢ'β̂₍₋ᵢ₎`. -/
noncomputable def looResid [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : ℝ :=
  y i - X i ⬝ᵥ looCoef X y i

omit [Fintype k] [DecidableEq k] in
/-- `Σ_{j≠i} XⱼXⱼ' = X'X − XᵢXᵢ'` and `Σ_{j≠i} XⱼYⱼ = X'Y − XᵢYᵢ`. -/
theorem lev_loo_moments [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    (X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ * X.submatrix (fun j : {j // j ≠ i} => j.1) id
        = Xᵀ * X - vecMulVec (X i) (X i) ∧
      (X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ *ᵥ (fun j => y j.1) =
        Xᵀ *ᵥ y - y i • X i := by
  set Xd := X.submatrix (fun j : {j // j ≠ i} => j.1) id
  constructor
  · rw [(eq_1_2_6 Xd (fun j => y j.1)).1, (eq_1_2_6 X y).1]
    exact alg_sum_ne i (fun j => vecMulVec (X j) (X j))
  · rw [(eq_1_2_6 Xd (fun j => y j.1)).2, (eq_1_2_6 X y).2]
    exact alg_sum_ne i (fun j => y j • X j)

/-- Hansen, (3.42), p. 83: `β̂₍₋ᵢ₎ = (Σ_{j≠i} XⱼXⱼ')⁻¹(Σ_{j≠i} XⱼYⱼ) = (X'X − XᵢXᵢ')⁻¹(X'Y − XᵢYᵢ)
= (X₍₋ᵢ₎'X₍₋ᵢ₎)⁻¹X₍₋ᵢ₎'Y₍₋ᵢ₎`. -/
theorem eq_3_42 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    looCoef X y i = (∑ j : {j // j ≠ i}, vecMulVec (X j) (X j))⁻¹ *ᵥ
        ∑ j : {j // j ≠ i}, y j • X j ∧
      looCoef X y i = (Xᵀ * X - vecMulVec (X i) (X i))⁻¹ *ᵥ (Xᵀ *ᵥ y - y i • X i) := by
  obtain ⟨h1, h2⟩ := lev_loo_moments X y i
  constructor
  · unfold looCoef olsCoef
    rw [(eq_1_2_6 _ (fun j : {j // j ≠ i} => y j.1)).1,
      (eq_1_2_6 _ (fun j : {j // j ≠ i} => y j.1)).2]
    rfl
  · unfold looCoef olsCoef
    rw [h1, h2]

/-- `det(X'X − XᵢXᵢ') = det(X'X)(1 − hᵢᵢ)` (the matrix determinant lemma, F1's
`basic_det_add_smul_vecMulVec`). -/
theorem lev_det_loo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    (Xᵀ * X - vecMulVec (X i) (X i)).det = (Xᵀ * X).det * (1 - leverage X i) := by
  have h := basic_det_add_smul_vecMulVec (Xᵀ * X) hX (X i) (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h, leverage]
  ring

/-- Hansen, p. 83 (implicit in (3.42)): when `X'X` is nonsingular, `X₍₋ᵢ₎'X₍₋ᵢ₎` is nonsingular
(so that `β̂₍₋ᵢ₎` exists) if and only if `hᵢᵢ < 1`. -/
theorem lev_loo_rank_iff [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    ((X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ *
        X.submatrix (fun j : {j // j ≠ i} => j.1) id).det ≠ 0 ↔ leverage X i < 1 := by
  rw [(lev_loo_moments X 0 i).1, lev_det_loo X hX i]
  have hle := ((eq_1_2_21 X hX).1 i).2
  constructor
  · intro h
    refine lt_of_le_of_ne hle fun he => h ?_
    rw [he, sub_self, mul_zero]
  · intro h
    exact mul_ne_zero hX (sub_ne_zero.mpr (ne_of_gt h))

/-- Hansen, **Theorem 3.7** (p. 83), corrected with the hypothesis `hᵢᵢ < 1` (equivalently,
`X₍₋ᵢ₎` has full rank, `lev_loo_rank_iff`): the leave-one-out estimator and prediction error are
`β̂₍₋ᵢ₎ = β̂ − (X'X)⁻¹Xᵢẽᵢ` (3.43) and `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ` (3.44). The core is Hayashi's
(1.2.19) (`eq_1_2_19`). -/
theorem theorem_3_7 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    looCoef X y i = olsCoef X y - looResid X y i • ((Xᵀ * X)⁻¹ *ᵥ X i) ∧
      looResid X y i = (1 - leverage X i)⁻¹ * olsResid X y i := by
  have hd := eq_1_2_19 X hX y i hi.ne
  have h1 : looCoef X y i = olsCoef X y -
      ((1 - leverage X i)⁻¹ * olsResid X y i) • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
    rw [sub_eq_iff_eq_add] at hd
    rw [looCoef, hd, neg_smul, neg_add_eq_sub]
  have h2 : looResid X y i = (1 - leverage X i)⁻¹ * olsResid X y i := by
    have hq : (1 - leverage X i) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
    have hl : X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) = leverage X i := rfl
    rw [looResid, h1, dotProduct_sub, dotProduct_smul, smul_eq_mul, hl]
    have he : olsResid X y i = y i - X i ⬝ᵥ olsCoef X y := rfl
    rw [he]
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [h1, h2]

/-- Hansen, Theorem 3.7 (p. 83), printed without the hypothesis `hᵢᵢ < 1`: false. With
`X = I₂` (rank 2) and `i = 0`, `h₀₀ = 1` (a dummy equal to one for observation `0` only, p. 82),
`X₍₋₀₎'X₍₋₀₎` is singular, and for every `Y` the leave-one-out least squares problem has two
minimisers `b`, `b'` whose predictions `X₀'b ≠ X₀'b'` differ: `β̂₍₋₀₎`, `Ỹ₀` and `ẽ₀` are not
determined, so (3.43)–(3.44) cannot hold as stated. -/
theorem theorem_3_7_printed_false :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    (Xᵀ * X).det ≠ 0 ∧ leverage X 0 = 1 ∧
      ((X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id)ᵀ *
        X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id).det = 0 ∧
      ∀ y : Fin 2 → ℝ, ∃ b b' : Fin 2 → ℝ,
        (∀ β, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) b ≤
          ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) β) ∧
        (∀ β, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) b' ≤
          ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) β) ∧
        X 0 ⬝ᵥ b ≠ X 0 ⬝ᵥ b' := by
  intro X
  have hX : (Xᵀ * X).det ≠ 0 := by simp [X]
  have hlev : leverage X 0 = 1 := by simp [X, leverage]
  refine ⟨hX, hlev, ?_, fun y => ?_⟩
  · rw [(lev_loo_moments X 0 0).1, lev_det_loo X hX 0, hlev, sub_self, mul_zero]
  · have hz : ∀ c : ℝ, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id)
        (fun j => y j.1) ![c, y 1] = 0 := by
      intro c
      simp only [ssr, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨j, hj⟩ := j
      fin_cases j
      · exact absurd rfl hj
      · simp [X, mulVec, dotProduct, Matrix.one_apply]
    refine ⟨![0, y 1], ![1, y 1], fun β => ?_, fun β => ?_, ?_⟩
    · rw [hz]; exact alg_dot_self_nonneg _
    · rw [hz]; exact alg_dot_self_nonneg _
    · simp [X, dotProduct]

/-- Hansen, (3.45), p. 84: with `M* = (Iₙ − diag{h₁₁, …, hₙₙ})⁻¹ = diag{(1 − hᵢᵢ)⁻¹}`, the
prediction errors are `ẽ = M*ê` (when every `hᵢᵢ < 1`). -/
theorem eq_3_45 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    (1 - diagonal (leverage X))⁻¹ = diagonal (fun i => (1 - leverage X i)⁻¹) ∧
      (fun i => looResid X y i) = diagonal (fun i => (1 - leverage X i)⁻¹) *ᵥ olsResid X y := by
  constructor
  · refine Matrix.inv_eq_right_inv ?_
    rw [← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hlt i)))
  · funext i
    rw [mulVec_diagonal, (theorem_3_7 X hX y i (hlt i)).2]

/-- Hansen, (3.46), p. 84: the sample mean squared prediction error `σ̃² = n⁻¹ Σ ẽᵢ²`. -/
noncomputable def looSigma2 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, looResid X y i ^ 2

/-- Hansen, (3.46), p. 84: `σ̃² = n⁻¹ Σ ẽᵢ² = n⁻¹ Σ (1 − hᵢᵢ)⁻²êᵢ²` (when every `hᵢᵢ < 1`). -/
theorem eq_3_46 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    looSigma2 X y =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, ((1 - leverage X i) ^ 2)⁻¹ * olsResid X y i ^ 2 := by
  rw [looSigma2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(theorem_3_7 X hX y i (hlt i)).2, mul_pow, inv_pow]

/-! ### §3.21 Influential observations -/

/-- Hansen, (3.48), p. 84: `β̂ − β̂₍₋ᵢ₎ = (X'X)⁻¹Xᵢẽᵢ`. -/
theorem eq_3_48 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (i : n)
    (hi : leverage X i < 1) :
    olsCoef X y - looCoef X y i = looResid X y i • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  rw [(theorem_3_7 X hX y i hi).1, sub_sub_cancel]

/-- Hansen, p. 85: `Ŷᵢ − Ỹᵢ = Xᵢ'β̂ − Xᵢ'β̂₍₋ᵢ₎ = Xᵢ'(X'X)⁻¹Xᵢẽᵢ = hᵢᵢẽᵢ`. -/
theorem lev_fitted_sub_loo [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (i : n) (hi : leverage X i < 1) :
    fitted X y i - X i ⬝ᵥ looCoef X y i = leverage X i * looResid X y i := by
  have h : fitted X y i = X i ⬝ᵥ olsCoef X y := rfl
  rw [h, ← dotProduct_sub, eq_3_48 X hX y i hi, dotProduct_smul, smul_eq_mul, leverage, mul_comm]

/-- Hansen, p. 86: `Influence = maxᵢ |Ŷᵢ − Ỹᵢ| = maxᵢ |hᵢᵢẽᵢ|` (when every `hᵢᵢ < 1`). -/
theorem lev_influence [DecidableEq n] [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (hlt : ∀ i, leverage X i < 1) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => |fitted X y i - X i ⬝ᵥ looCoef X y i|) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |leverage X i * looResid X y i|) := by
  congr 1
  funext i
  rw [lev_fitted_sub_loo X hX y i (hlt i)]

/-! ### §3.23 Numerical computation -/

/-- Hansen, (3.50)–(3.51), p. 87: with `A = X'X`, `c = X'Y`, solving `Aβ̂ = c` and computing
`β̂ = A⁻¹c` are algebraically identical (F1's `linsys_unique`). -/
theorem eq_3_50_3_51 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (b : k → ℝ) :
    (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y ↔ b = olsCoef X y :=
  linsys_unique (Xᵀ * X) hX b (Xᵀ *ᵥ y)

/-! ### §3.24 Collinearity errors -/

/-- Hansen, §3.24, p. 88: `X'X` is singular exactly when the regressors are linearly dependent,
`Xc = 0` for some `c ≠ 0` (Hayashi's `alg_gram_det_ne_zero_iff`). -/
theorem lev_collinear_iff (X : Matrix n k ℝ) :
    (Xᵀ * X).det = 0 ↔ ∃ c : k → ℝ, c ≠ 0 ∧ X *ᵥ c = 0 := by
  rw [← not_iff_not, not_exists, ← ne_eq, alg_gram_det_ne_zero_iff]
  exact forall_congr' fun c => by tauto

/-- Hansen, §3.24, p. 88, case 1 (the same regressor twice): two equal columns make `X'X`
singular. -/
theorem lev_collinear_repeated (X : Matrix n k ℝ) (j j' : k) (hjj : j ≠ j')
    (h : ∀ i, X i j = X i j') : (Xᵀ * X).det = 0 := by
  rw [lev_collinear_iff]
  refine ⟨Pi.single j 1 - Pi.single j' 1, fun h0 => ?_, ?_⟩
  · have := congrFun h0 j
    simp [hjj] at this
  · ext i
    rw [mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    simp [mulVec, dotProduct, Pi.single_apply, h]

omit [Fintype n] in
/-- Hansen, §3.24, p. 88, case 3: a dummy variable equals its square, so including both repeats a
regressor. -/
theorem lev_dummy_sq (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) : (fun i => d i ^ 2) = d := by
  funext i
  rcases hd i with h | h <;> simp [h]

/-- Hansen, §3.24, p. 88, cases 4–5: a regressor that is identically zero (a dummy with no
variation in the sub-sample, or an empty interaction) makes `X'X` singular. -/
theorem lev_collinear_zero_col (X : Matrix n k ℝ) (j : k) (h : ∀ i, X i j = 0) :
    (Xᵀ * X).det = 0 := by
  rw [lev_collinear_iff]
  refine ⟨Pi.single j 1, fun h0 => by simpa using congrFun h0 j, ?_⟩
  ext i
  simp [mulVec, dotProduct, Pi.single_apply, h]

/-- Hansen, §3.24, p. 88, case 6: with more regressors than observations, `X'X` is singular. -/
theorem lev_collinear_wide (X : Matrix n k ℝ) (h : Fintype.card n < Fintype.card k) :
    (Xᵀ * X).det = 0 := by
  by_contra hX
  have := (idem_gram_det_ne_zero_iff X).mp hX
  have := X.rank_le_card_height
  omega

end Hansen.LeastSquaresAlgebra
