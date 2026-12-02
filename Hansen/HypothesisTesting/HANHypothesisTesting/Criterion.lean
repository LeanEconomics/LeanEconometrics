/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.MinimumDistance
import EMFMatrixAlgebra.MoorePenrose

/-!
# Criterion-based statistics: minimum distance, F and Hausman (algebra)

Hansen, *Econometrics* (2022), §§9.11–9.15, pp. 232–236.

Proved (finite-sample algebra, for linear hypotheses `H₀ : R'β = θ₀` with `R` of rank `q`):
* §9.11: the criterion statistic `J = J(β̃) − J(β̂) ≥ 0` for nested minimisation
  (`crit_J_nonneg`), and `J(β̂) = 0` for the minimum distance criterion (`eq_9_9`);
* §9.12: for any symmetric nonsingular weight `Ŵ`, the minimum distance statistic is
  `J = n(R'β̂ − θ₀)'(R'Ŵ⁻¹R)⁻¹(R'β̂ − θ₀)` (`crit_mdJ_eq`); with `Ŵ = V̂_β⁻¹` the efficient
  statistic is the Wald statistic, `J* = W` (`crit_jStar_eq_wald`);
* §9.13: `SSE(β) = nσ̂² + s²J⁰(β)` (`crit_ssr_decomp`), so `β̃_cls` minimises `J⁰` over
  `R'β = θ₀` (`eq_9_11`), and
  `J⁰ = W⁰` (`crit_jZero_eq_waldHom`), with `W⁰` the homoskedastic Wald statistic (9.7);
* §9.14: the two forms (9.12)–(9.13) of the F statistic (`eq_9_12_13`), `F = J⁰/q`
  (`crit_fStat_eq_jZero`), and the algebraic part of **Theorem 9.6**, `F = W⁰/q`
  (`theorem_9_6`); `SSE(β̃_cls) − SSE(β̂) = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)`
  (`crit_ssr_diff`);
* §9.15: for every generalised inverse `A⁻` of `A = V̂R(R'V̂R)⁻¹R'V̂` (in particular the
  Moore–Penrose inverse), `β̂ − β̃_emd` lies in the column space of `A` and
  `H = n(β̂ − β̃_emd)'A⁻(β̂ − β̃_emd) = n(β̂ − β̃_emd)'R(R'V̂R)⁻¹R'(β̂ − β̃_emd) = W`
  (`crit_hausman_eq_wald`).

Correction (§9.15, p. 236): the printed step `(V̂R(R'V̂R)⁻¹R'V̂)⁻ = R(R'V̂R)⁻¹R'` with `⁻` the
Moore–Penrose inverse is false (F1 `mp_hausman_printed_false`); `R(R'V̂R)⁻¹R'` is only a reflexive
generalised inverse (F1 `mp_hausman_reflexive`). The Hausman statistic itself is right, because
the quadratic form is the same for every generalised inverse on the column space (F1
`mp_quadForm_invariant`), which is how `crit_hausman_eq_wald` is proved.

Conventions are those of Hansen Ch 8: `R` is `k × q`, vectors are `k → ℝ`, `X` is the `n × k`
data matrix, `mdJ`, `mdCoef`, `clsCoef` and Hayashi's `ssr`, `olsCoef`.
-/

namespace Hansen.HypothesisTesting

open Matrix
open Hansen.RestrictedEstimation Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-! ### §9.11 Criterion-based tests -/

omit [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hansen, §9.11, p. 232: if `β̂` minimises `J` over `B` and `β̃ ∈ B₀ ⊂ B`, then
`J = J(β̃) − J(β̂) ≥ 0`. -/
theorem crit_J_nonneg {β : Type*} (J : β → ℝ) {B B₀ : Set β} (hB : B₀ ⊆ B) {bhat btil : β}
    (hmin : ∀ b ∈ B, J bhat ≤ J b) (hbtil : btil ∈ B₀) : 0 ≤ J btil - J bhat :=
  sub_nonneg.2 (hmin btil (hB hbtil))

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hansen, (9.9), p. 232: the minimum distance criterion vanishes at `β̂`, `J(β̂) = 0`, so the
minimum distance statistic is `J = J(β̃_md)`. -/
theorem eq_9_9 (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) : mdJ nn b W b = 0 := by
  simp [mdJ]

/-! ### §9.12 The minimum distance statistic for linear hypotheses -/

omit [DecidableEq k] in
/-- The core identity: with `G = R'AR` nonsingular and `u = RG⁻¹d`, `u'Au = d'G⁻¹d`. -/
theorem crit_quad_core (A : Matrix k k ℝ) (R : Matrix k q ℝ) (hG : (Rᵀ * A * R).det ≠ 0)
    (d : q → ℝ) :
    (R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d)) ⬝ᵥ (A *ᵥ (R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d))) =
      d ⬝ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d) := by
  set M := (Rᵀ * A * R)⁻¹
  have hGM : (Rᵀ * A * R) * M = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)
  have h1 : (R *ᵥ (M *ᵥ d)) ⬝ᵥ (A *ᵥ (R *ᵥ (M *ᵥ d))) =
      (M *ᵥ d) ⬝ᵥ ((Rᵀ * A * R) *ᵥ (M *ᵥ d)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [h1, mulVec_mulVec, hGM, one_mulVec, dotProduct_comm]

omit [DecidableEq k] [DecidableEq q] in
/-- `(A *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u)` for symmetric `A`. -/
theorem crit_dot_symm {A : Matrix k k ℝ} (hA : Aᵀ = A) (u : k → ℝ) :
    (A *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- Hansen, §9.12, p. 232: for a linear hypothesis `R'β = θ₀` and a symmetric nonsingular weight
`Ŵ` with `R'Ŵ⁻¹R` nonsingular, the minimum distance statistic is
`J = J(β̃_md) = n(R'β̂ − θ₀)'(R'Ŵ⁻¹R)⁻¹(R'β̂ − θ₀)`. -/
theorem crit_mdJ_eq (nn : ℝ) (b : k → ℝ) {W : Matrix k k ℝ} (hWt : Wᵀ = W) (hW : W.det ≠ 0)
    (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ) :
    mdJ nn b W (mdCoef b W R c) =
      nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  set d := Rᵀ *ᵥ b - c
  set M := (Rᵀ * W⁻¹ * R)⁻¹
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hWi : (W⁻¹)ᵀ = W⁻¹ := by rw [transpose_nonsing_inv, hWt]
  have hx : b - mdCoef b W R c = W⁻¹ *ᵥ (R *ᵥ (M *ᵥ d)) := by
    rw [mdCoef, sub_sub_cancel, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hWW : W *ᵥ (W⁻¹ *ᵥ (R *ᵥ (M *ᵥ d))) = R *ᵥ (M *ᵥ d) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hWu, one_mulVec]
  rw [mdJ, hx, hWW, crit_dot_symm hWi, crit_quad_core W⁻¹ R hRW d]

/-- Hansen, §9.12, p. 233: with the efficient weight `Ŵ = V̂_β⁻¹` (`V̂_β` symmetric, nonsingular,
`R'V̂_βR` nonsingular), the efficient minimum distance statistic equals the Wald statistic:
`J* = n(β̂ − β̃_emd)'V̂_β⁻¹(β̂ − β̃_emd) = n(R'β̂ − θ₀)'(R'V̂_βR)⁻¹(R'β̂ − θ₀) = W`. -/
theorem crit_jStar_eq_wald (nn : ℝ) (b : k → ℝ) {V : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hV : V.det ≠ 0) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) (c : q → ℝ) :
    mdJ nn b V⁻¹ (mdCoef b V⁻¹ R c) =
      nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hV)
  have hVit : (V⁻¹)ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hdet : V⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det V (isUnit_iff_ne_zero.2 hV)).ne_zero
  have h := crit_mdJ_eq nn b hVit hdet R (by rwa [hVi]) c
  rwa [hVi] at h

/-! ### §§9.13–9.14 Homoskedastic minimum distance and F statistics -/

/-- Hansen, p. 234: the bias-corrected error variance `s² = SSE(β̂)/(n − k)`. -/
noncomputable def critS2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - Fintype.card k)

/-- Hansen, (9.7), p. 231: the homoskedastic Wald statistic
`W⁰ = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/s²`. -/
noncomputable def waldHom (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) / critS2 X y

/-- Hansen, §9.13, p. 233: the homoskedastic minimum distance criterion
`J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)/s²`, `Q̂_XX = n⁻¹X'X`. -/
noncomputable def jZeroFn (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : ℝ :=
  mdJ (Fintype.card n) (olsCoef X y) ((critS2 X y)⁻¹ • ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))) β

/-- Hansen, p. 234: the statistic `J⁰ = J⁰(β̃_cls)`. -/
noncomputable def jZero (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  jZeroFn X y (clsCoef X y R c)

/-- Hansen, (9.13), p. 234: the F statistic `F = (SSE(β̃_cls) − SSE(β̂_ols))/(qs²)`. -/
noncomputable def fStat (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  (ssr X y (clsCoef X y R c) - ssr X y (olsCoef X y)) / (Fintype.card q * critS2 X y)

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Scaling the weight scales the criterion: `J(β; aŴ) = aJ(β; Ŵ)`. -/
theorem crit_mdJ_smul (nn a : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (β : k → ℝ) :
    mdJ nn b (a • W) β = a * mdJ nn b W β := by
  simp only [mdJ, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- `β̃_cls` is the minimum distance estimator with weight `X'X`. -/
theorem crit_cls_eq_md (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    clsCoef X y R c = mdCoef (olsCoef X y) (Xᵀ * X) R c := by
  rw [eq_8_8, mdCoef]

/-- Hansen, p. 234 (with (8.21)): for `X'X` nonsingular and `R` of rank `q`,
`SSE(β̃_cls) − SSE(β̂) = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)`. -/
theorem crit_ssr_diff (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) :
    ssr X y (clsCoef X y R c) - ssr X y (olsCoef X y) =
      (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) := by
  have hXt : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hRW : (Rᵀ * (Xᵀ * X)⁻¹ * R).det ≠ 0 := cls_det_ne_zero X hX R hR
  have h1 := (eq_1_2_1 X hX y (clsCoef X y R c)).1
  have h2 := crit_mdJ_eq 1 (olsCoef X y) hXt hX R hRW c
  rw [← crit_cls_eq_md, mdJ, one_mul] at h2
  rw [h1, h2]
  ring

/-- Hansen, (8.21), p. 234: `SSE(β) = nσ̂² + s²J⁰(β)` for every `β` (`nσ̂² = SSE(β̂)`). -/
theorem crit_ssr_decomp [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hs : critS2 X y ≠ 0) (β : k → ℝ) :
    ssr X y β = ssr X y (olsCoef X y) + critS2 X y * jZeroFn X y β := by
  have h := eq_8_21 X hX y β
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [jZeroFn, crit_mdJ_smul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, h]
  rw [olsResid, ssr]
  field_simp

/-- Hansen, (9.11), p. 234: by (8.21) the minimisers of `SSE(β)` and `J⁰(β)` coincide, so the
constrained least squares estimator `β̃_cls` minimises `J⁰` over `R'β = θ₀` (for `s² > 0`). -/
theorem eq_9_11 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) (hs : 0 < critS2 X y) :
    Rᵀ *ᵥ clsCoef X y R c = c ∧
      ∀ β, Rᵀ *ᵥ β = c → jZeroFn X y (clsCoef X y R c) ≤ jZeroFn X y β := by
  obtain ⟨⟨hc, hmin⟩, -⟩ := eq_8_3 X hX R hR y c
  refine ⟨hc, fun β hβ => ?_⟩
  have h1 := hmin β hβ
  rw [crit_ssr_decomp X hX y hs.ne', crit_ssr_decomp X hX y hs.ne' β] at h1
  exact le_of_mul_le_mul_left (by linarith) hs

/-- Hansen, §9.13, p. 234: for linear hypotheses the homoskedastic minimum distance statistic is
the homoskedastic Wald statistic, `J⁰ = W⁰`. -/
theorem crit_jZero_eq_waldHom [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ)
    (hs : critS2 X y ≠ 0) :
    jZero X y R c = waldHom X y R c := by
  have h := crit_ssr_decomp X hX y hs (clsCoef X y R c)
  rw [waldHom, ← crit_ssr_diff X hX y R hR c, jZero, h]
  field_simp
  ring

/-- Hansen, (9.12)–(9.13), p. 234: with `σ̃² = SSE(β̃_cls)/n` and `σ̂² = SSE(β̂)/n`,
`F = ((σ̃² − σ̂²)/q)/(σ̂²/(n − k)) = (SSE(β̃_cls) − SSE(β̂))/(qs²)`. -/
theorem eq_9_12_13 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    ((ssr X y (clsCoef X y R c) / Fintype.card n - ssr X y (olsCoef X y) / Fintype.card n) /
        Fintype.card q) /
      (ssr X y (olsCoef X y) / Fintype.card n / ((Fintype.card n : ℝ) - Fintype.card k)) =
      fStat X y R c := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [fStat, critS2, ← sub_div, div_right_comm _ (Fintype.card n : ℝ),
    div_right_comm (ssr X y (olsCoef X y)) (Fintype.card n : ℝ),
    div_div_div_cancel_right₀ hn, div_div]

/-- Hansen, p. 234: `F = J⁰/q`, the homoskedastic minimum distance statistic divided by the
number of restrictions (from (8.21)). -/
theorem crit_fStat_eq_jZero [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) (hs : critS2 X y ≠ 0) :
    fStat X y R c = jZero X y R c / Fintype.card q := by
  have h := crit_ssr_decomp X hX y hs (clsCoef X y R c)
  rw [fStat, jZero, h]
  field_simp
  ring

/-- Hansen, **Theorem 9.6** (p. 235), algebraic part: for linear hypotheses `R'β = θ₀` the F
statistic equals the homoskedastic Wald statistic divided by `q`, `F = W⁰/q`. -/
theorem theorem_9_6 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) (hs : critS2 X y ≠ 0) :
    fStat X y R c = waldHom X y R c / Fintype.card q := by
  rw [crit_fStat_eq_jZero X hX y R c hs, crit_jZero_eq_waldHom X hX y R hR c hs]

/-! ### §9.15 The Hausman statistic -/

omit [DecidableEq k] [DecidableEq q] in
/-- Hansen, §9.15, p. 236: `β̂ − β̃_emd = V̂R(R'V̂R)⁻¹(R'β̂ − θ₀)` lies in the column space of
`A = V̂R(R'V̂R)⁻¹R'V̂`. -/
theorem crit_hausman_range [DecidableEq q] {V : Matrix k k ℝ} (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) (d : q → ℝ) :
    (V * R * (Rᵀ * V * R)⁻¹) *ᵥ d =
      (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ (R *ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ d)) := by
  have hM : (Rᵀ * V * R) * (Rᵀ * V * R)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hRV)
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  calc V * R * (Rᵀ * V * R)⁻¹ = V * R * (Rᵀ * V * R)⁻¹ * ((Rᵀ * V * R) * (Rᵀ * V * R)⁻¹) := by
        rw [hM, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Hansen, §9.15, pp. 235–236 (with the correction of p. 236): for symmetric nonsingular `V̂`
with `R'V̂R` nonsingular, `β̃_emd = β̂ − V̂R(R'V̂R)⁻¹(R'β̂ − θ₀)`, and **every** generalised
inverse `G` of `A = V̂R(R'V̂R)⁻¹R'V̂` (in particular its Moore–Penrose inverse) gives the same
Hausman statistic, `H = n(β̂ − β̃_emd)'G(β̂ − β̃_emd) = n(β̂ − β̃_emd)'R(R'V̂R)⁻¹R'(β̂ − β̃_emd)
= n(R'β̂ − θ₀)'(R'V̂R)⁻¹(R'β̂ − θ₀) = W`. -/
theorem crit_hausman_eq_wald (nn : ℝ) (b : k → ℝ) {V : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hV : V.det ≠ 0) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) (c : q → ℝ)
    {G : Matrix k k ℝ} (hG : IsGenInverse (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) G) :
    nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ (G *ᵥ (b - mdCoef b V⁻¹ R c))) =
        nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ ((R * (Rᵀ * V * R)⁻¹ * Rᵀ) *ᵥ
          (b - mdCoef b V⁻¹ R c))) ∧
      nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ (G *ᵥ (b - mdCoef b V⁻¹ R c))) =
        nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  set d := Rᵀ *ᵥ b - c
  set M := (Rᵀ * V * R)⁻¹
  set A := V * R * M * Rᵀ * V
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have hx : b - mdCoef b V⁻¹ R c = (V * R * M) *ᵥ d :=
    (eq_8_37_alg hVt hV R hRV b c).1
  have hAt : Aᵀ = A := by
    have hMt : Mᵀ = M := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVt,
        ← Matrix.mul_assoc]
    simp only [A, transpose_mul, hVt, hMt, transpose_transpose, Matrix.mul_assoc]
  have hrange : ∃ z, b - mdCoef b V⁻¹ R c = A *ᵥ z :=
    ⟨R *ᵥ (M *ᵥ d), by rw [hx]; exact crit_hausman_range R hRV d⟩
  have hinv := mp_quadForm_invariant hAt hG (mp_hausman_reflexive V R hRV).1 _ hrange
  have hW : (b - mdCoef b V⁻¹ R c) ⬝ᵥ ((R * M * Rᵀ) *ᵥ (b - mdCoef b V⁻¹ R c)) =
      d ⬝ᵥ (M *ᵥ d) := by
    have hRx : Rᵀ *ᵥ (b - mdCoef b V⁻¹ R c) = d := by
      rw [hx, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hRV), one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRx]
  refine ⟨by rw [hinv], by rw [hinv, hW]⟩

end Hansen.HypothesisTesting
