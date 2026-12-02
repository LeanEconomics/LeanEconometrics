/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Partitioned
import HANLeastSquaresAlgebra.Leverage
import Mathlib.Analysis.Real.Sqrt

/-!
# Exercises of Chapter 3

Hansen, *Econometrics* (2022), §3.26, Exercises 3.1–3.25, pp. 93–96 (the analytic parts).

Exercises 3.24–3.26 are empirical; their analytic content is covered by Theorem 3.5
(`exercise_3_24`) and the normal equations (`exercise_3_25`). Where an exercise asks a question
("Under what condition…?", "Is equality possible?", "For which observations…?") the answer is
stated as an `↔`. Exercise 3.22 is answered "No" with a counterexample (`exercise_3_22`).

Exercise 3.18: `β̂₍₋ᵢ₎ = β̂` iff `êᵢ = 0` or `Xᵢ = 0` (the second case, a zero regressor row, is
easily overlooked). Exercise 3.21: `β̃₁ = β̂₁` and `β̃₂ = β̂₂` iff `Σ X₁ᵢX₂ᵢ = 0` or `β̂ = 0`.
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k k₁ k₂ : Type*} [Fintype n] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 3.1, p. 93: the moment equations `n⁻¹ Σ (Yᵢ − m) = 0` and
`n⁻¹ Σ ((Yᵢ − m)² − s) = 0` have the unique solution `m = Ȳ`, `s = n⁻¹ Σ (Yᵢ − Ȳ)²`: the sample
mean and the (moment) sample variance. -/
theorem exercise_3_1 [Nonempty n] (y : n → ℝ) (m s : ℝ) :
    ((Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m) = 0 ∧
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ((y i - m) ^ 2 - s) = 0) ↔
      m = sampleMean y ∧ s = (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - sampleMean y) ^ 2 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m) = 0 ↔ m = sampleMean y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean,
      mul_eq_zero, inv_eq_zero, eq_div_iff hn]
    constructor
    · rintro (h | h)
      · exact absurd h hn
      · linarith
    · intro h; right; linarith
  have hs : ∀ m', (Fintype.card n : ℝ)⁻¹ * ∑ i, ((y i - m') ^ 2 - s) = 0 ↔
      s = (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m') ^ 2 := by
    intro m'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    have hm' := hm.mp h1
    subst hm'
    exact ⟨rfl, (hs _).mp h2⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨hm.mpr rfl, (hs _).mpr h2⟩

/-- Hansen, Exercise 3.2, p. 93: with `Z = XC`, `C` nonsingular, the regression of `Y` on `Z` has
coefficients `β̃ = C⁻¹β̂` and the same residuals and fitted values as the regression on `X`
(Hayashi's `alg_ols_mul_right`). -/
theorem exercise_3_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix k k ℝ)
    (hC : C.det ≠ 0) (y : n → ℝ) :
    olsCoef (X * C) y = C⁻¹ *ᵥ olsCoef X y ∧ olsResid (X * C) y = olsResid X y ∧
      fitted (X * C) y = fitted X y := by
  obtain ⟨h1, h2⟩ := alg_ols_mul_right X hX C hC y
  refine ⟨h1, h2, ?_⟩
  have e : ∀ Z : Matrix n k ℝ, fitted Z y = y - olsResid Z y := fun Z => by
    rw [olsResid, fitted, sub_sub_cancel]
  rw [e, e, h2]

/-- Hansen, Exercise 3.3, p. 94: `X'ê = 0`. -/
theorem exercise_3_3 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    Xᵀ *ᵥ olsResid X y = 0 :=
  (eq_1_2_3 X hX y).2

/-- Hansen, Exercise 3.4, p. 94: for `X = [X₁ X₂]`, `X₂'ê = 0` (and `X₁'ê = 0`). -/
theorem exercise_3_4 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    X₂ᵀ *ᵥ olsResid (fromCols X₁ X₂) y = 0 ∧ X₁ᵀ *ᵥ olsResid (fromCols X₁ X₂) y = 0 := by
  have h := (eq_1_2_3 _ hX y).2
  rw [fwl_transpose_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h
  exact ⟨h.2, h.1⟩

/-- Hansen, Exercise 3.5, p. 94: regressing the residuals `ê` on `X` gives the coefficient `0`. -/
theorem exercise_3_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X (olsResid X y) = 0 := by
  rw [olsCoef, (eq_1_2_3 X hX y).2, mulVec_zero]

/-- Hansen, Exercise 3.6, p. 94: regressing `Ŷ = X(X'X)⁻¹X'Y` on `X` gives `β̂`. -/
theorem exercise_3_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X (fitted X y) = olsCoef X y := by
  have h := (alg_ols_add_mulVec X hX 0 (olsCoef X y)).1
  rw [zero_add] at h
  rw [fitted, h, olsCoef, mulVec_zero, mulVec_zero, zero_add]

/-- Hansen, Exercise 3.7, p. 94: if `X = [X₁ X₂]` then `PX₁ = X₁` and `MX₁ = 0`. -/
theorem exercise_3_7 [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    projMat (fromCols X₁ X₂) * X₁ = X₁ ∧ annMat (fromCols X₁ X₂) * X₁ = 0 := by
  have hX₁ : X₁ = fromCols X₁ X₂ * fromRows (1 : Matrix k₁ k₁ ℝ) 0 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hP := (res_projMat_mul_range _ hX (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ))).2
  have hM := (eq_3_21 _ hX (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ))).2.1
  rw [← hX₁] at hP hM
  exact ⟨hP, hM⟩

/-- Hansen, Exercise 3.8, p. 94: `MM = M` (F1's `idem_annMat_idempotent`). -/
theorem exercise_3_8 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    annMat X * annMat X = annMat X :=
  idem_annMat_idempotent X hX

/-- Hansen, Exercise 3.9, p. 94: `tr M = n − k` (F1's `idem_trace_annMat`). -/
theorem exercise_3_9 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (annMat X).trace = Fintype.card n - Fintype.card k :=
  idem_trace_annMat X hX

/-- Hansen, Exercise 3.10, p. 94: if `X = [X₁ X₂]` and `X₁'X₂ = 0` then `P = P₁ + P₂`. -/
theorem exercise_3_10 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (h12 : X₁ᵀ * X₂ = 0) :
    projMat (fromCols X₁ X₂) = projMat X₁ + projMat X₂ := by
  obtain ⟨h₁, h₂⟩ := prt_gram_blocks X₁ X₂ hX
  set X := fromCols X₁ X₂
  set P := projMat X
  set Q := projMat X₁ + projMat X₂
  have h21 : X₂ᵀ * X₁ = 0 := by rw [← transpose_transpose (X₂ᵀ * X₁), transpose_mul,
    transpose_transpose, h12, transpose_zero]
  have hQ : Q = X * fromRows ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) ((X₂ᵀ * X₂)⁻¹ * X₂ᵀ) := by
    rw [fromCols_mul_fromRows]
    simp only [Q, projMat, Matrix.mul_assoc]
  have hQX : Q * X = X := by
    simp only [Q, X, mul_fromCols, Matrix.add_mul]
    rw [idem_projMat_mul_self X₁ h₁, idem_projMat_mul_self X₂ h₂]
    simp only [projMat, Matrix.mul_assoc, h12, h21, Matrix.mul_zero]
    ext i (j | j) <;> simp
  have hPQ : P * Q = Q := by rw [hQ, ← Matrix.mul_assoc, idem_projMat_mul_self X hX]
  have hQP : Q * P = P := by simp only [P, projMat, ← Matrix.mul_assoc, hQX]
  have hQt : Qᵀ = Q := by
    simp only [Q, transpose_add, idem_projMat_transpose]
  calc P = Pᵀ := (idem_projMat_transpose X).symm
    _ = (Q * P)ᵀ := by rw [hQP]
    _ = P * Q := by rw [transpose_mul, idem_projMat_transpose, hQt]
    _ = Q := hPQ

/-- Hansen, Exercise 3.11, p. 94: when `X` contains a constant, `n⁻¹ Σ Ŷᵢ = Ȳ`. -/
theorem exercise_3_11 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, fitted X y i = sampleMean y := by
  have hs := alg_sum_resid_eq_zero X hX y hc
  have : ∑ i, fitted X y i = ∑ i, y i := by
    have h : ∀ i, fitted X y i = y i - olsResid X y i := fun i => by
      simp [olsResid, fitted]
    simp only [h, Finset.sum_sub_distrib, hs, sub_zero]
  rw [this, sampleMean, div_eq_inv_mul]

/-! ### Exercises 3.12–3.13: dummy variables -/

/-- The regressors `[1ₙ D₁ D₂]` of (3.52), with `D₂ = 1 − D₁`. -/
def ex312X52 (d : n → ℝ) : Matrix n (Fin 3) ℝ := Matrix.of fun i j => ![1, d i, 1 - d i] j

/-- The regressors `[D₁ D₂]` of (3.53). -/
def ex312X53 (d : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![d i, 1 - d i] j

/-- The regressors `[1ₙ D₁]` of (3.54). -/
def ex312X54 (d : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![1, d i] j

/-- The reparametrisation `[D₁ D₂] = [1ₙ D₁] C`. -/
def ex312C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -1]

/-- `[D₁ D₂]` has full rank when both groups are non-empty. -/
theorem ex312_det53 (d : n → ℝ) (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) :
    ((ex312X53 d)ᵀ * ex312X53 d).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro c hc
  obtain ⟨i, hi⟩ := h1
  obtain ⟨l, hl⟩ := h0
  have a : c 0 = 0 := by
    simpa [ex312X53, mulVec, dotProduct, Fin.sum_univ_two, hi] using congrFun hc i
  have b : c 1 = 0 := by
    simpa [ex312X53, mulVec, dotProduct, Fin.sum_univ_two, hl] using congrFun hc l
  funext j; fin_cases j
  · exact a
  · exact b

/-- `[1ₙ D₁]` has full rank when both groups are non-empty. -/
theorem ex312_det54 (d : n → ℝ) (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) :
    ((ex312X54 d)ᵀ * ex312X54 d).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro c hc
  obtain ⟨i, hi⟩ := h1
  obtain ⟨l, hl⟩ := h0
  have b : c 0 = 0 := by
    simpa [ex312X54, mulVec, dotProduct, Fin.sum_univ_two, hl] using congrFun hc l
  have a : c 0 + c 1 = 0 := by
    simpa [ex312X54, mulVec, dotProduct, Fin.sum_univ_two, hi] using congrFun hc i
  funext j; fin_cases j
  · exact b
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]; linarith

/-- Hansen, Exercise 3.12, p. 94: (3.52) cannot be estimated by OLS — the regressors
`[1ₙ D₁ D₂]` are collinear (`D₁ + D₂ = 1ₙ`), so `X'X` is singular; (a) (3.53) and (3.54) are
reparametrisations of each other, `[D₁ D₂] = [1ₙ D₁]C`, with the same residuals and
`μ̂ = α̂₂`, `φ̂ = α̂₁ − α̂₂` (neither is more general); (b) `1ₙ'D₁ = n₁`, `1ₙ'D₂ = n₂`. -/
theorem exercise_3_12 (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) (h1 : ∃ i, d i = 1)
    (h0 : ∃ i, d i = 0) (y : n → ℝ) :
    ((ex312X52 d)ᵀ * ex312X52 d).det = 0 ∧
      (ex312X54 d * ex312C = ex312X53 d ∧
        olsCoef (ex312X54 d) y =
          ![olsCoef (ex312X53 d) y 1, olsCoef (ex312X53 d) y 0 - olsCoef (ex312X53 d) y 1] ∧
        olsResid (ex312X53 d) y = olsResid (ex312X54 d) y) ∧
      (∑ i, d i = ((Finset.univ.filter fun i => d i = 1).card : ℝ) ∧
        ∑ i, (1 - d i) = ((Finset.univ.filter fun i => d i = 0).card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lev_collinear_iff]
    refine ⟨![1, -1, -1], fun h => by simpa using congrFun h 0, ?_⟩
    ext i
    simp [ex312X52, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hXC : ex312X54 d * ex312C = ex312X53 d := by
      ext i j
      fin_cases j <;> simp [ex312X54, ex312X53, ex312C, mul_apply, Fin.sum_univ_two]
      ring
    have hC : ex312C.det ≠ 0 := by simp [ex312C, det_fin_two]
    obtain ⟨hb, hr⟩ := alg_ols_mul_right (ex312X54 d) (ex312_det54 d h1 h0) ex312C hC y
    rw [hXC] at hb hr
    refine ⟨hXC, ?_, hr⟩
    have hu : IsUnit ex312C.det := isUnit_iff_ne_zero.mpr hC
    have : olsCoef (ex312X54 d) y = ex312C *ᵥ olsCoef (ex312X53 d) y := by
      rw [hb, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [this]
    ext j
    fin_cases j <;> simp [ex312C, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · constructor
    · rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hd i with h | h <;> simp [h]
    · rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hd i with h | h <;> simp [h]

/-- The group means: `Ȳ₁ = Σ D₁ᵢYᵢ / Σ D₁ᵢ` (men) and `Ȳ₂ = Σ D₂ᵢYᵢ / Σ D₂ᵢ` (women). -/
noncomputable def groupMeans (d v : n → ℝ) : Fin 2 → ℝ :=
  ![(∑ i, d i * v i) / ∑ i, d i, (∑ i, (1 - d i) * v i) / ∑ i, (1 - d i)]

/-- The within-group demeaned variable `v − D₁v̄₁ − D₂v̄₂`. -/
noncomputable def groupDemean (d v : n → ℝ) : n → ℝ :=
  fun i => v i - d i * groupMeans d v 0 - (1 - d i) * groupMeans d v 1

/-- Hansen, Exercise 3.13(a), p. 94: in the regression of `Y` on `[D₁ D₂]`, `γ̂₁ = Ȳ₁` and
`γ̂₂ = Ȳ₂`, the group sample means; consequently the residuals are the within-group demeaned
values `Y − D₁Ȳ₁ − D₂Ȳ₂`. -/
theorem exercise_3_13_a (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) (h1 : ∃ i, d i = 1)
    (h0 : ∃ i, d i = 0) (y : n → ℝ) :
    olsCoef (ex312X53 d) y = groupMeans d y ∧ olsResid (ex312X53 d) y = groupDemean d y := by
  have hdd : ∀ i, d i * d i = d i := fun i => by rcases hd i with h | h <;> simp [h]
  have hd01 : ∀ i, d i * (1 - d i) = 0 := fun i => by rcases hd i with h | h <;> simp [h]
  have hd10 : ∀ i, (1 - d i) * d i = 0 := fun i => by rcases hd i with h | h <;> simp [h]
  have hd11 : ∀ i, (1 - d i) * (1 - d i) = 1 - d i := fun i => by
    rcases hd i with h | h <;> simp [h]
  have hpos : 0 < ∑ i, d i := by
    obtain ⟨i, hi⟩ := h1
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ d j := fun j _ => by rcases hd j with h | h <;> simp [h]
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [hi] at this; linarith
  have hpos' : 0 < ∑ i, (1 - d i) := by
    obtain ⟨i, hi⟩ := h0
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ 1 - d j := fun j _ => by
      rcases hd j with h | h <;> simp [h]
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [hi] at this; linarith
  have hne : (Fintype.card n : ℝ) - ∑ i, d i ≠ 0 := by
    have : ∑ i, (1 - d i) = (Fintype.card n : ℝ) - ∑ i, d i := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hG : (ex312X53 d)ᵀ * ex312X53 d = !![∑ i, d i, 0; 0, ∑ i, (1 - d i)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [ex312X53, mul_apply, hdd, hd01, hd10, hd11]
  have hc : olsCoef (ex312X53 d) y = groupMeans d y := by
    refine (alg_normal_eq_unique _ (ex312_det53 d h1 h0) y ?_).symm
    rw [hG]
    ext j
    fin_cases j <;> simp [groupMeans, mulVec, dotProduct, ex312X53, Fin.sum_univ_two] <;>
      field_simp
  refine ⟨hc, ?_⟩
  rw [olsResid, hc]
  ext i
  simp [groupDemean, mulVec, dotProduct, ex312X53, Fin.sum_univ_two]
  ring

/-- Hansen, Exercise 3.13(b)–(c), pp. 94–95: (b) `Y* = Y − D₁Ȳ₁ − D₂Ȳ₂` and
`X* = X − D₁X̄₁' − D₂X̄₂'` are the residuals of the regressions of `Y` and of the columns of `X`
on the group dummies (within-group demeaning), `Y* = M_D Y`, `X* = M_D X`; (c) hence, by
Frisch–Waugh–Lovell, `β̃ = β̂`: the regression of `Y*` on `X*` reproduces the slope
coefficients of the regression of `Y` on `[D₁ D₂ X]`. -/
theorem exercise_3_13_bc [DecidableEq n] (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) (X : Matrix n k ℝ)
    (hX : ((fromCols (ex312X53 d) X)ᵀ * fromCols (ex312X53 d) X).det ≠ 0) (y : n → ℝ) :
    annMat (ex312X53 d) *ᵥ y = groupDemean d y ∧
      annMat (ex312X53 d) * X = Matrix.of (fun i j => groupDemean d (fun l => X l j) i) ∧
      (fun j => olsCoef (fromCols (ex312X53 d) X) y (Sum.inr j)) =
        olsCoef (Matrix.of fun i j => groupDemean d (fun l => X l j) i) (groupDemean d y) := by
  have h53 := ex312_det53 d h1 h0
  have hY : annMat (ex312X53 d) *ᵥ y = groupDemean d y := by
    rw [← (alg_resid_eq_ann _ y).1, (exercise_3_13_a d hd h1 h0 y).2]
  have hXs : annMat (ex312X53 d) * X = Matrix.of (fun i j => groupDemean d (fun l => X l j) i) := by
    ext i j
    have := congrFun ((alg_resid_eq_ann (ex312X53 d) (fun l => X l j)).1.symm.trans
      (exercise_3_13_a d hd h1 h0 (fun l => X l j)).2) i
    rw [of_apply, ← this]
    rfl
  refine ⟨hY, hXs, ?_⟩
  rw [(fwl _ X h53 hX y).1, hY, hXs]

/-! ### Exercise 3.14: recursive least squares -/

/-- Hansen, Exercise 3.14, p. 95: adding the observation `(Yₙ₊₁, Xₙ₊₁)` to a sample with `X'X`
nonsingular updates the estimate by
`β̂ₙ₊₁ = β̂ₙ + (1 + Xₙ₊₁'(Xₙ'Xₙ)⁻¹Xₙ₊₁)⁻¹(Xₙ'Xₙ)⁻¹Xₙ₊₁(Yₙ₊₁ − Xₙ₊₁'β̂ₙ)` (Sherman–Morrison,
F1's `basic_sherman_morrison`). The enlarged sample is indexed by `Option n`, `none` being the
new observation. -/
theorem exercise_3_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (x : k → ℝ)
    (yn : ℝ) :
    olsCoef (Matrix.of fun o : Option n => o.elim x fun j => X j) (fun o => o.elim yn y) =
      olsCoef X y + ((1 + x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x))⁻¹ * (yn - x ⬝ᵥ olsCoef X y)) •
        ((Xᵀ * X)⁻¹ *ᵥ x) := by
  set Xa : Matrix (Option n) k ℝ := Matrix.of fun o : Option n => o.elim x fun j => X j
  set ya : Option n → ℝ := fun o => o.elim yn y
  have hA : Xaᵀ * Xa = Xᵀ * X + vecMulVec x x := by
    rw [(eq_1_2_6 Xa ya).1, (eq_1_2_6 X y).1, Fintype.sum_option, add_comm]
    rfl
  have hc : Xaᵀ *ᵥ ya = Xᵀ *ᵥ y + yn • x := by
    rw [(eq_1_2_6 Xa ya).2, (eq_1_2_6 X y).2, Fintype.sum_option, add_comm]
    rfl
  have hq : 0 < 1 + x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x) := by
    have hpd : (Xᵀ * X)⁻¹.PosSemidef := ((alg_gram_posDef_iff X).mpr hX).posSemidef.inv
    have := hpd.dotProduct_mulVec_nonneg x
    rw [star_trivial] at this
    linarith
  have key : ∀ v : k → ℝ, ((Xᵀ * X)⁻¹ * vecMulVec x x * (Xᵀ * X)⁻¹) *ᵥ v =
      (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • ((Xᵀ * X)⁻¹ *ᵥ x) := by
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
      show MulOpposite.op (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • x = (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • x by
        ext i; simp [mul_comm], mulVec_smul]
  rw [olsCoef, hA, hc, basic_sherman_morrison (Xᵀ * X) hX x hq.ne', sub_mulVec, smul_mulVec, key,
    mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hb : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = olsCoef X y := rfl
  rw [hb]
  set p := x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x)
  have hq' : 1 + p ≠ 0 := hq.ne'
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-! ### Exercises 3.15–3.16: R² -/

/-- Hansen, Exercise 3.15, p. 95: the sample correlation
`Σ (uᵢ − ū)(vᵢ − v̄) / √(Σ (uᵢ − ū)² Σ (vᵢ − v̄)²)`. -/
noncomputable def sampleCorr (u v : n → ℝ) : ℝ :=
  (∑ i, (u i - sampleMean u) * (v i - sampleMean v)) /
    Real.sqrt ((∑ i, (u i - sampleMean u) ^ 2) * ∑ i, (v i - sampleMean v) ^ 2)

/-- Hansen, Exercise 3.15, p. 95: when `X` contains a constant, `R²` is the square of the sample
correlation between `Y` and `Ŷ`. -/
theorem exercise_3_15 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (hy : 0 < tss y) :
    rsq X y = sampleCorr y (fitted X y) ^ 2 := by
  have hmean : sampleMean (fitted X y) = sampleMean y := by
    rw [sampleMean, ← exercise_3_11 X hX y hc, div_eq_inv_mul]
  set S := ∑ i, (fitted X y i - sampleMean y) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have horth := (res_anova_centred X hX y hc).1
  have hnum : ∑ i, (y i - sampleMean y) * (fitted X y i - sampleMean y) = S := by
    have hsplit : ∀ i, y i - sampleMean y =
        (fitted X y i - sampleMean y) + olsResid X y i := fun i => by
      simp [olsResid, fitted]
    simp only [hsplit, add_mul, Finset.sum_add_distrib]
    simp only [dotProduct, Pi.sub_apply] at horth
    rw [show ∑ i, olsResid X y i * (fitted X y i - sampleMean y) = 0 by
      rw [← horth]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
    simp [S, sq]
  have hr := (alg_rsq_bounds X hX y hc hy).1
  rw [sampleCorr, hmean, hnum, hr]
  change S / tss y = (S / Real.sqrt (tss y * S)) ^ 2
  rw [div_pow, Real.sq_sqrt (mul_nonneg hy.le hS)]
  rcases hS.eq_or_lt with h | h
  · rw [← h]; simp
  · field_simp

/-- Hansen, Exercise 3.16, p. 95: adding regressors cannot lower `R²`: with `R₁²` from the
regression on `X₁` and `R₂²` from the regression on `[X₁ X₂]`, `R₂² ≥ R₁²`, with equality exactly
when `β̂₂ = 0`. -/
theorem exercise_3_16 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) (hy : 0 < tss y) :
    rsq X₁ y ≤ rsq (fromCols X₁ X₂) y ∧
      (rsq X₁ y = rsq (fromCols X₁ X₂) y ↔
        (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = 0) := by
  obtain ⟨h₁, -⟩ := prt_gram_blocks X₁ X₂ hX
  set X := fromCols X₁ X₂
  set b := olsCoef X y
  have hsse1 : olsResid X₁ y ⬝ᵥ olsResid X₁ y = ssr X y (Sum.elim (olsCoef X₁ y) 0) := by
    rw [ssr, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
    rfl
  have hsse : olsResid X y ⬝ᵥ olsResid X y = ssr X y b := rfl
  have hle : ssr X y b ≤ ssr X y (Sum.elim (olsCoef X₁ y) 0) := (eq_1_2_1 X hX y _).2
  constructor
  · rw [rsq, rsq, hsse1, hsse]
    have := div_le_div_of_nonneg_right hle hy.le
    linarith
  · rw [rsq, rsq, hsse1, hsse]
    constructor
    · intro h
      have he : ssr X y (Sum.elim (olsCoef X₁ y) 0) = ssr X y b := by
        field_simp at h; linarith
      have := alg_ols_unique_min X hX y _ he.le
      funext j
      have := congrFun this (Sum.inr j)
      simpa using this.symm
    · intro h2
      have hb : b = Sum.elim (fun j => b (Sum.inl j)) 0 := by
        funext j
        cases j with
        | inl j => rfl
        | inr j => exact congrFun h2 j
      have hfit : X *ᵥ b = X₁ *ᵥ fun j => b (Sum.inl j) := by
        conv_lhs => rw [hb]
        rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]
      have hres : olsResid X y = y - X₁ *ᵥ fun j => b (Sum.inl j) := by
        rw [olsResid, ← hfit]
      have hn1 : X₁ᵀ *ᵥ (y - X₁ *ᵥ fun j => b (Sum.inl j)) = 0 := by
        rw [← hres]; exact (exercise_3_4 X₁ X₂ hX y).2
      have hb1 := alg_normal_eq_unique' X₁ h₁ y hn1
      have : ssr X y b = ssr X y (Sum.elim (olsCoef X₁ y) 0) := by
        rw [← hb1]
        conv_lhs => rw [hb]
      rw [this]

/-! ### Exercises 3.17–3.20: leave-one-out -/

/-- Hansen, Exercise 3.17, p. 95: when every `hᵢᵢ < 1`, `σ̃² ≥ σ̂²` ((3.46) against (3.26)), with
equality exactly when `êᵢ = 0` for every observation with `hᵢᵢ > 0`. -/
theorem exercise_3_17 [DecidableEq n] [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (hlt : ∀ i, leverage X i < 1) :
    sigmaHat2 X y ≤ looSigma2 X y ∧
      (sigmaHat2 X y = looSigma2 X y ↔ ∀ i, leverage X i = 0 ∨ olsResid X y i = 0) := by
  have h0 : ∀ i, 0 ≤ leverage X i := fun i => ((eq_1_2_21 X hX).1 i).1
  have hn : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hdiff : looSigma2 X y - sigmaHat2 X y = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 := by
    rw [eq_3_46 X hX y hlt, res_sigmaHat2_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i, 0 ≤ (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 := by
    intro i
    have hp : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    have hle : (1 - leverage X i) ^ 2 ≤ 1 := by nlinarith [h0 i, hlt i]
    have : 1 ≤ ((1 - leverage X i) ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr hle
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hsum : 0 ≤ ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 :=
    Finset.sum_nonneg fun i _ => hterm i
  refine ⟨by nlinarith [mul_nonneg hn.le hsum], ?_⟩
  have hzero : ∀ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 ↔
      leverage X i = 0 ∨ olsResid X y i = 0 := by
    intro i
    have hp : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    rw [mul_eq_zero, sub_eq_zero, inv_eq_one, sq_eq_zero_iff]
    constructor
    · rintro (h | h)
      · left
        have : 1 - leverage X i = 1 := by nlinarith [h]
        linarith
      · exact Or.inr h
    · rintro (h | h)
      · left; rw [h]; norm_num
      · exact Or.inr h
  constructor
  · intro h
    have h' : ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 := by
      have : (Fintype.card n : ℝ)⁻¹ *
          ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 := by
        rw [← hdiff, h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hn.ne'
    intro i
    exact (hzero i).mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp h' i
      (Finset.mem_univ i))
  · intro h
    have h' : ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => (hzero i).mpr (h i)
    have := hdiff
    rw [h', mul_zero, sub_eq_zero] at this
    exact this.symm

/-- Hansen, Exercise 3.18, p. 95: when `hᵢᵢ < 1`, `β̂₍₋ᵢ₎ = β̂` exactly when `êᵢ = 0` (equivalently
`ẽᵢ = 0`) or the regressor row `Xᵢ` is zero. -/
theorem exercise_3_18 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    (looCoef X y i = olsCoef X y ↔ olsResid X y i = 0 ∨ X i = 0) ∧
      (olsResid X y i = 0 ↔ looResid X y i = 0) := by
  have hq : (1 - leverage X i)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hi))
  have he : olsResid X y i = 0 ↔ looResid X y i = 0 := by
    rw [(theorem_3_7 X hX y i hi).2, mul_eq_zero, or_iff_right hq]
  refine ⟨?_, he⟩
  rw [(theorem_3_7 X hX y i hi).1, sub_eq_self, smul_eq_zero, ← he]
  have hinj : (Xᵀ * X)⁻¹ *ᵥ X i = 0 ↔ X i = 0 := by
    constructor
    · intro h
      have := congrArg (fun v => (Xᵀ * X) *ᵥ v) h
      simp only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), one_mulVec,
        mulVec_zero] at this
      exact this
    · intro h; rw [h, mulVec_zero]
  rw [hinj]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 3.19, p. 95: in the intercept-only model `Yᵢ = β + eᵢ` (with `n ≥ 2`), the
leave-one-out prediction error is `ẽᵢ = (n/(n − 1))(Yᵢ − Ȳ)`. -/
theorem exercise_3_19 [DecidableEq n] (y : n → ℝ) (hn : 1 < Fintype.card n) (i : n) :
    looResid (oneCol n) y i =
      (Fintype.card n / (Fintype.card n - 1 : ℝ)) * (y i - sampleMean y) := by
  have : Nonempty n := ⟨i⟩
  have hdet := (fwl_oneCol_gram (n := n)).2
  have hcard : (1 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hlev : leverage (oneCol n) i = (Fintype.card n : ℝ)⁻¹ := by
    rw [eq_1_2_20, (res_projMat_oneCol y).2]
    simp
  have hlt : leverage (oneCol n) i < 1 := by
    rw [hlev]; exact inv_lt_one_of_one_lt₀ hcard
  have hres : olsResid (oneCol n) y i = y i - sampleMean y := by
    rw [← eq_3_23, res_annMat_oneCol]; rfl
  rw [(theorem_3_7 (oneCol n) hdet y i hlt).2, hlev, hres]
  have h1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card n : ℝ) ≠ 0 := by linarith
  field_simp

/-- `Pⱼᵢ = Xⱼ'(X'X)⁻¹Xᵢ`. -/
theorem ex_projMat_apply (X : Matrix n k ℝ) (j i : n) :
    projMat X j i = X j ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp only [projMat, mul_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Hansen, Exercise 3.20, p. 95: the leave-one-out estimator
`σ̂²₍₋ᵢ₎ = (n − 1)⁻¹ Σ_{j≠i} (Yⱼ − Xⱼ'β̂₍₋ᵢ₎)²` of `σ²` equals
`(n/(n − 1))σ̂² − êᵢ²/((n − 1)(1 − hᵢᵢ))` (when `hᵢᵢ < 1`). -/
theorem exercise_3_20 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    ((Fintype.card n : ℝ) - 1)⁻¹ * ∑ j : {j // j ≠ i}, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 =
      Fintype.card n / (Fintype.card n - 1 : ℝ) * sigmaHat2 X y -
        olsResid X y i ^ 2 / ((Fintype.card n - 1) * (1 - leverage X i)) := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨hb, he⟩ := theorem_3_7 X hX y i hi
  have hq : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsym : ∀ a b, projMat X a b = projMat X b a := fun a b => by
    rw [← transpose_apply (projMat X) b a, idem_projMat_transpose]
  have hr : ∀ j, y j - X j ⬝ᵥ looCoef X y i =
      olsResid X y j + looResid X y i * projMat X j i := by
    intro j
    rw [hb, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← ex_projMat_apply]
    have : olsResid X y j = y j - X j ⬝ᵥ olsCoef X y := rfl
    rw [this]
    ring
  have hPe : ∑ j, olsResid X y j * projMat X j i = 0 := by
    have h0 : projMat X *ᵥ olsResid X y = 0 := by
      rw [(alg_resid_eq_ann X y).1, mulVec_mulVec, (idem_projMat_mul_annMat X hX).1,
        zero_mulVec]
    have := congrFun h0 i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym, mul_comm]
  have hfull : ∑ j, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 =
      olsResid X y ⬝ᵥ olsResid X y + looResid X y i ^ 2 * leverage X i := by
    have hexp : ∀ j, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 = olsResid X y j * olsResid X y j +
        2 * looResid X y i * (olsResid X y j * projMat X j i) +
        looResid X y i ^ 2 * projMat X j i ^ 2 := fun j => by rw [hr j]; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPe, ← lev_leverage_eq_sum_sq X hX i, mul_zero,
      add_zero]
    rfl
  have hri : y i - X i ⬝ᵥ looCoef X y i = looResid X y i := rfl
  have hsub := alg_sum_ne i (fun j => (y j - X j ⬝ᵥ looCoef X y i) ^ 2)
  rw [hsub, hfull, hri, sigmaHat2, he]
  by_cases h1 : (Fintype.card n : ℝ) - 1 = 0
  · simp [h1]
  · field_simp
    ring

/-- Hansen, Exercise 3.21, p. 95: the regressors `X = [X₁ X₂]` with scalar `X₁ᵢ`, `X₂ᵢ`. -/
def ex321X (x₁ x₂ : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![x₁ i, x₂ i] j

/-- Hansen, Exercise 3.21, p. 95: the "one regressor at a time" estimators
`β̃₁ = Σ X₁ᵢYᵢ/Σ X₁ᵢ²`, `β̃₂ = Σ X₂ᵢYᵢ/Σ X₂ᵢ²` equal the joint estimators `β̂₁`, `β̂₂` exactly
when the regressors are orthogonal, `Σ X₁ᵢX₂ᵢ = 0`, or the joint estimate is `β̂ = 0`. -/
theorem exercise_3_21 (x₁ x₂ y : n → ℝ) (hX : ((ex321X x₁ x₂)ᵀ * ex321X x₁ x₂).det ≠ 0) :
    (olsCoef (Matrix.of fun i (_ : Fin 1) => x₁ i) y 0 = olsCoef (ex321X x₁ x₂) y 0 ∧
        olsCoef (Matrix.of fun i (_ : Fin 1) => x₂ i) y 0 = olsCoef (ex321X x₁ x₂) y 1) ↔
      (∑ i, x₁ i * x₂ i = 0 ∨ olsCoef (ex321X x₁ x₂) y = 0) := by
  set b := olsCoef (ex321X x₁ x₂) y
  have hpos : ∀ c : Fin 2, 0 < ∑ i, ex321X x₁ x₂ i c ^ 2 := by
    intro c
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (ex321X x₁ x₂ i c)).eq_or_lt with h | h
    · exfalso
      refine hX (lev_collinear_zero_col _ c fun i => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (ex321X x₁ x₂ j c)).mp
        h.symm i (Finset.mem_univ i)
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · exact h
  have h1 : 0 < ∑ i, x₁ i ^ 2 := hpos 0
  have h2 : 0 < ∑ i, x₂ i ^ 2 := hpos 1
  rw [eq_3_7 x₁ y h1, eq_3_7 x₂ y h2]
  have hn : ((ex321X x₁ x₂)ᵀ * ex321X x₁ x₂) *ᵥ b = (ex321X x₁ x₂)ᵀ *ᵥ y :=
    (eq_1_2_3 _ hX y).1
  clear_value b
  have n0 := congrFun hn 0
  have n1 := congrFun hn 1
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, ex321X, of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at n0 n1
  set S₁₁ := ∑ i, x₁ i ^ 2
  set S₂₂ := ∑ i, x₂ i ^ 2
  set S := ∑ i, x₁ i * x₂ i
  have e11 : ∑ i, x₁ i * x₁ i = S₁₁ := by simp [S₁₁, sq]
  have e22 : ∑ i, x₂ i * x₂ i = S₂₂ := by simp [S₂₂, sq]
  have e21 : ∑ i, x₂ i * x₁ i = S := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e11] at n0
  rw [e22, e21] at n1
  have c1 : (∑ i, x₁ i * y i) / S₁₁ = b 0 ↔ S * b 1 = 0 := by
    rw [div_eq_iff h1.ne']
    constructor <;> intro h <;> linarith
  have c2 : (∑ i, x₂ i * y i) / S₂₂ = b 1 ↔ S * b 0 = 0 := by
    rw [div_eq_iff h2.ne']
    constructor <;> intro h <;> linarith
  rw [c1, c2]
  constructor
  · rintro ⟨hb1, hb0⟩
    by_cases hS : S = 0
    · exact Or.inl hS
    · right
      funext j
      fin_cases j
      · exact (mul_eq_zero.mp hb0).resolve_left hS
      · exact (mul_eq_zero.mp hb1).resolve_left hS
  · rintro (hS | hb)
    · rw [hS]; simp
    · rw [hb]; simp

/-- Hansen, Exercise 3.22, p. 96: if `X₁'X₂ = 0`, regressing the residuals `ũ` of `Y` on `X₁` on
`X₂` reproduces the coefficient `β̂₂` of the joint regression. (Without orthogonality the answer
is "No": `exercise_3_22_counterexample`; the correct two-step regression also residualises
`X₂`, Theorem 3.5.) -/
theorem exercise_3_22 [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (h12 : X₁ᵀ * X₂ = 0) (y : n → ℝ) :
    olsCoef X₂ (olsResid X₁ y) = fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j) := by
  classical
  have hMX : annMat X₁ * X₂ = X₂ := by
    simp only [annMat, projMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h12,
      Matrix.mul_zero, sub_zero]
  have hXM : X₂ᵀ * annMat X₁ = X₂ᵀ := by
    rw [← idem_annMat_transpose X₁, ← transpose_mul, hMX]
  rw [prt_coef_inr X₁ X₂ hX y, hXM, olsCoef, (alg_resid_eq_ann X₁ y).1]
  congr 1
  rw [mulVec_mulVec, hXM]

/-- Hansen, Exercise 3.22, p. 96: in general `β̃₂ ≠ β̂₂`. With `X₁ = 1₃`, `X₂ = (0, 1, 2)'` and
`Y = (0, 1, 2)'`, the joint regression gives `β̂₂ = 1`, while regressing the residuals
`ũ = (−1, 0, 1)'` on `X₂` gives `β̃₂ = 2/5`. -/
theorem exercise_3_22_counterexample :
    let X₁ := oneCol (Fin 3)
    let X₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => (i : ℝ)
    let y : Fin 3 → ℝ := fun i => (i : ℝ)
    ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0 ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = ![1] ∧
      olsCoef X₂ (olsResid X₁ y) = ![2 / 5] := by
  intro X₁ X₂ y
  have hdet : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0 := by
    rw [alg_gram_det_ne_zero_iff]
    intro d hd
    have a := congrFun hd 0
    have b := congrFun hd 1
    simp [X₁, X₂, mulVec, dotProduct, oneCol] at a b
    funext j
    rcases j with j | j <;> fin_cases j
    · simpa using a
    · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      linarith
  have hb : olsCoef (fromCols X₁ X₂) y = Sum.elim ![0] ![1] := by
    refine (alg_normal_eq_unique' _ hdet y ?_).symm
    have : y - fromCols X₁ X₂ *ᵥ Sum.elim ![0] ![1] = 0 := by
      rw [fromCols_mulVec_sumElim]
      ext i
      simp [X₁, X₂, y, oneCol]
    rw [this, mulVec_zero]
  refine ⟨hdet, ?_, ?_⟩
  · rw [hb]; rfl
  · have hm : sampleMean y = 1 := by
      simp [sampleMean, y, Fin.sum_univ_three]
      norm_num
    have hu : olsResid X₁ y = fun i : Fin 3 => (i : ℝ) - 1 := by
      rw [← eq_3_23, res_annMat_oneCol, hm]
      rfl
    rw [hu, show X₂ = Matrix.of fun (i : Fin 3) (_ : Fin 1) => (i : ℝ) from rfl,
      eq_3_7 (fun i : Fin 3 => (i : ℝ)) _ (by simp [Fin.sum_univ_three]; norm_num)]
    funext j
    simp [Fin.sum_univ_three]
    norm_num

/-- The block matrix `C = [I −I; 0 I]` of Exercise 3.23. -/
def exC (m : Type*) [DecidableEq m] : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  fromBlocks (1 : Matrix m m ℝ) (-1) 0 1

/-- Hansen, Exercise 3.23, p. 96: `Z = [X₁, X₂ − X₁] = XC` with the nonsingular
`C = [I −I; 0 I]`, so the regressions of `Y` on `X` and on `Z` have the same residuals and
`σ̃² = σ̂²` (Exercise 3.2). -/
theorem exercise_3_23 [Fintype k₁] [DecidableEq k₁] (X₁ X₂ : Matrix n k₁ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    fromCols X₁ (X₂ - X₁) = fromCols X₁ X₂ * exC k₁ ∧
      olsResid (fromCols X₁ (X₂ - X₁)) y = olsResid (fromCols X₁ X₂) y ∧
      sigmaHat2 (fromCols X₁ (X₂ - X₁)) y = sigmaHat2 (fromCols X₁ X₂) y := by
  have hZ : fromCols X₁ (X₂ - X₁) = fromCols X₁ X₂ * exC k₁ := by
    rw [exC, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_add_eq_sub]
  have hC : (exC k₁).det ≠ 0 := by
    rw [exC, det_fromBlocks_zero₂₁]; simp
  have hr := (alg_ols_mul_right _ hX _ hC y).2
  rw [← hZ] at hr
  exact ⟨hZ, hr, by rw [sigmaHat2, sigmaHat2, hr]⟩

/-- Hansen, Exercise 3.24(b)–(c), p. 96 (analytic content): the residual regression reproduces
the slope `β̂₂` and the sum of squared errors of the full regression (Theorem 3.5); its `R²`
is computed about a different dependent variable `ẽ₁` and need not agree. -/
theorem exercise_3_24 [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        olsCoef (annMat X₁ * X₂) (olsResid X₁ y) ∧
      olsResid (annMat X₁ * X₂) (olsResid X₁ y) ⬝ᵥ olsResid (annMat X₁ * X₂) (olsResid X₁ y) =
        olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y := by
  obtain ⟨-, -, h3, h4⟩ := theorem_3_5 X₁ X₂ hX y
  exact ⟨h3, by rw [h4]⟩

/-- Hansen, Exercise 3.25, p. 96 (analytic content): with an intercept, the normal equations make
`Σ êᵢ = 0`, `Σ Xⱼᵢêᵢ = 0` for every regressor `j`, and `Σ Ŷᵢêᵢ = 0` (parts (a), (b), (c), (f));
the sums (d), (e), (g) are not restricted. -/
theorem exercise_3_25 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    ∑ i, olsResid X y i = 0 ∧ (∀ j, ∑ i, X i j * olsResid X y i = 0) ∧
      ∑ i, fitted X y i * olsResid X y i = 0 := by
  refine ⟨alg_sum_resid_eq_zero X hX y hc, fun j => ?_, ?_⟩
  · have := congrFun (eq_1_2_3 X hX y).2 j
    simpa [mulVec, dotProduct] using this
  · simpa [dotProduct] using alg_fitted_dot_resid X hX y

end Hansen.LeastSquaresAlgebra
