/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.CLS
import EMFMatrixAlgebra.Loewner
import HANAsymptoticLeastSquares.JointDistribution

/-!
# Minimum distance and efficient minimum distance: the algebra

Hansen, *Econometrics* (2022), §8.5, (8.24) of §8.6, §§8.8–8.9, §8.11, §8.13 and §8.16,
pp. 202–218, with Exercises 8.4(b), 8.10, 8.14–8.17 and 8.18(a), pp. 218–220.

The minimum distance estimator minimises `J(β) = n(β̂ − β)'Ŵ(β̂ − β)` over `R'β = c`; everything
here is deterministic matrix algebra in `β̂`, `Ŵ`, `V_β` (the limits are in `Asymptotics`).

Proved:
* (8.21) `SSE(β) = nσ̂² + J⁰(β)` (`eq_8_21`); (8.22)–(8.23) the Lagrange conditions and the closed
  form, which is the unique constrained minimiser of `J` (`eq_8_22`, `eq_8_23`); Exercise 8.10:
  with `Ŵ = Q̂_XX` it is CLS (`exercise_8_10`);
* `β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` when `R'β = c` (`md_sub`), and (8.24):
  `(I − W⁻¹R(R'W⁻¹R)⁻¹R')V_β(I − W⁻¹R(R'W⁻¹R)⁻¹R')' = V_β(W)` (`eq_8_24`);
* Exercise 8.14 (`V_β(V_β⁻¹) = V_β,emd`, `exercise_8_14`), (8.27) (Exercise 8.15, `eq_8_27`) and
  (8.28) (`eq_8_28`, through the identity `V_β(W) − V_β,emd = (P_W − P_V)V_β(P_W − P_V)'`,
  `md_diff_eq`); the reparametrised form of (8.28) is F1's efficient-weight sandwich inequality
  `loewner_sandwich` (`md_sandwich`);
* §8.16: the block computations of the proof of (8.28), with the corrected `(2,2)` block
  (`sec_8_16_blocks`) and a counterexample to the printed one (`sec_8_16_printed_false`,
  corrections item 1);
* the Hausman equality (8.37) in its algebraic form (`eq_8_37_alg`);
* (8.30)–(8.31) for the exclusion restriction (`eq_8_30`, `eq_8_31`), Exercise 8.4(b)
  (`exercise_8_4_b`), and the numbers (8.32)–(8.34) of the heteroskedastic design of §7.4
  (`eq_8_32_8_34`, Exercise 8.17);
* Exercise 8.18(a): EMD under `β₁ = β₂` with independent samples is
  `(V̂₁⁻¹ + V̂₂⁻¹)⁻¹(V̂₁⁻¹β̂₁ + V̂₂⁻¹β̂₂)`, with variance `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`);
* (8.38)–(8.39): the minimum distance projection `β*_md` is the constrained minimiser of
  `(β − β₀)'W(β − β₀)` (`eq_8_38_argmin`).
-/

namespace Hansen.RestrictedEstimation

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hansen, (8.19), p. 202: the minimum distance criterion `J(β) = n(β̂ − β)'Ŵ(β̂ − β)`. -/
noncomputable def mdJ (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (β : k → ℝ) : ℝ :=
  nn * ((b - β) ⬝ᵥ (W *ᵥ (b - β)))

/-- Hansen, (8.23), p. 203: `β̃_md = β̂ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(R'β̂ − c)`. -/
noncomputable def mdCoef (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    k → ℝ :=
  b - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)

/-- Hansen, (8.22), p. 203: `λ̃_md = n(R'Ŵ⁻¹R)⁻¹(R'β̂ − c)`. -/
noncomputable def mdLambda (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) : q → ℝ :=
  nn • ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))

/-- The linear map `Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` of (8.40). -/
noncomputable def mdP (W : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  1 - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ

/-- Hansen, (8.24), p. 204: `V_β(W) = V_β − W⁻¹R(R'W⁻¹R)⁻¹R'V_β − V_βR(R'W⁻¹R)⁻¹R'W⁻¹
+ W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹`. -/
noncomputable def mdV (V W : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  V - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V - V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ +
    W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹

/-- Hansen, (8.26), p. 206: `V_β,emd = V_β − V_βR(R'V_βR)⁻¹R'V_β`. -/
noncomputable def emdV (V : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  V - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V

omit [Fintype q] [DecidableEq q] in
/-- `(W⁻¹)' = W⁻¹` for symmetric `W`. -/
theorem md_inv_transpose {W : Matrix k k ℝ} (hW : Wᵀ = W) : W⁻¹ᵀ = W⁻¹ := by
  rw [transpose_nonsing_inv, hW]

omit [DecidableEq k] in
/-- `(R'WR)⁻¹` is symmetric for symmetric `W` (in right-associated form). -/
theorem md_lam_transpose {W : Matrix k k ℝ} (hW : Wᵀ = W) (R : Matrix k q ℝ) :
    (Rᵀ * (W * R))⁻¹ᵀ = (Rᵀ * (W * R))⁻¹ := by
  rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hW,
    Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq q] in
/-- `R'WR > 0` for `W > 0` and `R` of rank `q` (Hansen, p. 197). -/
theorem md_RWR_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (Rᵀ * W * R).PosDef :=
  (theorem_A_4_1 W R).2 hW hR

omit [DecidableEq q] in
/-- `R'W⁻¹R > 0` for `W > 0` and `R` of rank `q`. -/
theorem md_RWiR_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (Rᵀ * W⁻¹ * R).PosDef :=
  md_RWR_posDef hW.inv hR

/-- Exercise 8.5 for minimum distance: `R'β̃_md = c` whenever `R'Ŵ⁻¹R` is nonsingular. -/
theorem md_constraint (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) : Rᵀ *ᵥ mdCoef b W R c = c := by
  have hu := isUnit_iff_ne_zero.mpr hRW
  have e : Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)) =
      ((Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [mdCoef, mulVec_sub, e, mul_nonsing_inv _ hu, one_mulVec]
  abel

/-- Hansen, (8.40), first two lines: if `R'β = c`, then
`β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` (an exact identity). -/
theorem md_sub (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) {β : k → ℝ} {c : q → ℝ}
    (hβ : Rᵀ *ᵥ β = c) : mdCoef b W R c - β = mdP W R *ᵥ (b - β) := by
  rw [mdCoef, mdP, sub_mulVec, one_mulVec, ← hβ, ← mulVec_sub]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Hansen, (8.39)–(8.40): for any `c*`, with `β*ₙ = β − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(c* − c)` and
`R'β = c*`, `β̃_md − β*ₙ = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)`. -/
theorem md_sub_pseudo (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) {β : k → ℝ}
    {c cs : q → ℝ} (hβ : Rᵀ *ᵥ β = cs) :
    mdCoef b W R c - (β - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (cs - c)) =
      mdP W R *ᵥ (b - β) := by
  rw [← md_sub b W R hβ, mdCoef, mdCoef, ← hβ]
  simp only [mulVec_sub]
  abel

/-! ### Minimisation -/

omit [DecidableEq q] in
/-- The Pythagorean decomposition behind (8.23): for `R'β = c` and symmetric invertible `W`,
`(β̂ − β)'W(β̂ − β) = (β̂ − β̃)'W(β̂ − β̃) + (β̃ − β)'W(β̃ − β)`. -/
theorem md_decomp [DecidableEq q] (b : k → ℝ) {W : Matrix k k ℝ} (hWt : Wᵀ = W)
    (hW : W.det ≠ 0) (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ)
    {β : k → ℝ} (hβ : Rᵀ *ᵥ β = c) :
    (b - β) ⬝ᵥ (W *ᵥ (b - β)) =
      (b - mdCoef b W R c) ⬝ᵥ (W *ᵥ (b - mdCoef b W R c)) +
        (mdCoef b W R c - β) ⬝ᵥ (W *ᵥ (mdCoef b W R c - β)) := by
  have hWu := isUnit_iff_ne_zero.mpr hW
  set d := b - mdCoef b W R c with hd
  set u := mdCoef b W R c - β with hu
  have hdv : d = (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) := by
    rw [hd, mdCoef, sub_sub_cancel]
  have hWd : W *ᵥ d = R *ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c)) := by
    rw [hdv, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hRu : Rᵀ *ᵥ u = 0 := by
    rw [hu, mulVec_sub, md_constraint b W R c hRW, hβ, sub_self]
  have hcross : d ⬝ᵥ (W *ᵥ u) = 0 := by
    rw [alg_dot_mulVec, hWt, hWd, dotProduct_comm, alg_dot_mulVec, hRu, zero_dotProduct]
  have hsplit : b - β = d + u := by rw [hd, hu]; abel
  have hcross' : u ⬝ᵥ (W *ᵥ d) = 0 := by
    rw [alg_dot_mulVec, hWt, dotProduct_comm]; exact hcross
  rw [hsplit, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross, hcross']
  ring

/-- Hansen, (8.23), p. 203 (with the definition of `β̃_md` on p. 203): for `Ŵ > 0`, `R` of rank
`q` and `n > 0`, `β̃_md` satisfies `R'β̃_md = c`, minimises `J(β)` over `R'β = c`, and is the only
minimiser. -/
theorem eq_8_23 {nn : ℝ} (hn : 0 < nn) (b : k → ℝ) {W : Matrix k k ℝ} (hW : W.PosDef)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) :
    (Rᵀ *ᵥ mdCoef b W R c = c ∧
      ∀ β, Rᵀ *ᵥ β = c → mdJ nn b W (mdCoef b W R c) ≤ mdJ nn b W β) ∧
    ∀ β, Rᵀ *ᵥ β = c → (∀ β', Rᵀ *ᵥ β' = c → mdJ nn b W β ≤ mdJ nn b W β') →
      β = mdCoef b W R c := by
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hRW : (Rᵀ * W⁻¹ * R).det ≠ 0 := (md_RWiR_posDef hW hR).det_pos.ne'
  have hdet : W.det ≠ 0 := hW.det_pos.ne'
  have hc := md_constraint b W R c hRW
  have hnn : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (W *ᵥ v) := fun v => by
    have := hW.posSemidef.dotProduct_mulVec_nonneg v
    simpa using this
  refine ⟨⟨hc, fun β hβ => ?_⟩, fun β hβ hmin => ?_⟩
  · rw [mdJ, mdJ, md_decomp b hWt hdet R hRW c hβ]
    have := hnn (mdCoef b W R c - β)
    nlinarith
  · have h1 := hmin _ hc
    rw [mdJ, mdJ, md_decomp b hWt hdet R hRW c hβ] at h1
    have h0 : (mdCoef b W R c - β) ⬝ᵥ (W *ᵥ (mdCoef b W R c - β)) = 0 := by
      have := hnn (mdCoef b W R c - β)
      nlinarith
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos (x := mdCoef b W R c - β)
      (sub_ne_zero.mpr (Ne.symm hne))
    simp only [star_trivial] at hpos
    linarith

/-- Hansen, (8.22)–(8.23), p. 203 (Exercise 8.10): the pair `(β̃_md, λ̃_md)` solves the first-order
conditions `−nŴ(β̂ − β) + Rλ = 0`, `R'β − c = 0` of `½J(β) + λ'(R'β − c)`, and is their only
solution. -/
theorem eq_8_22 {nn : ℝ} (hn : nn ≠ 0) (b : k → ℝ) {W : Matrix k k ℝ} (hW : W.det ≠ 0)
    (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ) :
    (-(nn • (W *ᵥ (b - mdCoef b W R c))) + R *ᵥ mdLambda nn b W R c = 0 ∧
      Rᵀ *ᵥ mdCoef b W R c - c = 0) ∧
    ∀ β μ, -(nn • (W *ᵥ (b - β))) + R *ᵥ μ = 0 → Rᵀ *ᵥ β - c = 0 →
      β = mdCoef b W R c ∧ μ = mdLambda nn b W R c := by
  have hWu := isUnit_iff_ne_zero.mpr hW
  have hRu := isUnit_iff_ne_zero.mpr hRW
  have hWd : W *ᵥ (b - mdCoef b W R c) = R *ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c)) := by
    rw [mdCoef, sub_sub_cancel, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hWu, Matrix.one_mul]
  refine ⟨⟨?_, sub_eq_zero.mpr (md_constraint b W R c hRW)⟩, fun β μ h1 h2 => ?_⟩
  · rw [hWd, mdLambda, mulVec_smul, neg_add_eq_zero]
  · have hb : b - β = nn⁻¹ • (W⁻¹ *ᵥ (R *ᵥ μ)) := by
      have : nn • (W *ᵥ (b - β)) = R *ᵥ μ := neg_add_eq_zero.mp h1
      rw [← this, mulVec_smul, smul_smul, inv_mul_cancel₀ hn, one_smul, mulVec_mulVec,
        nonsing_inv_mul _ hWu, one_mulVec]
    have hμ : μ = mdLambda nn b W R c := by
      have e : Rᵀ *ᵥ b - c = nn⁻¹ • ((Rᵀ * W⁻¹ * R) *ᵥ μ) := by
        have : Rᵀ *ᵥ b - c = Rᵀ *ᵥ (b - β) := by rw [mulVec_sub, sub_eq_zero.mp h2]
        rw [this, hb, mulVec_smul]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [mdLambda, e, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hRu, one_mulVec, smul_smul,
        mul_inv_cancel₀ hn, one_smul]
    refine ⟨?_, hμ⟩
    have : β = b - nn⁻¹ • (W⁻¹ *ᵥ (R *ᵥ μ)) := by rw [← hb]; abel
    rw [this, hμ, mdLambda, mdCoef, mulVec_smul, mulVec_smul, smul_smul, inv_mul_cancel₀ hn,
      one_smul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

variable {n : Type*} [Fintype n]

/-- Hansen, (8.21), p. 203: with `σ̂² = n⁻¹ Σ êᵢ²` and `J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)`,
`Q̂_XX = n⁻¹X'X`, `SSE(β) = nσ̂² + J⁰(β)`. -/
theorem eq_8_21 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (β : k → ℝ) :
    ssr X y β = Fintype.card n * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) +
      mdJ (Fintype.card n) (olsCoef X y) ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)) β := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [(eq_1_2_1 X hX y β).1, mdJ, smul_mulVec, dotProduct_smul, smul_eq_mul, ssr, ← olsResid]
  field_simp

/-- Hansen, Exercise 8.10, p. 219 (and p. 203): the minimum distance estimator with
`Ŵ = Q̂_XX = n⁻¹X'X` is the CLS estimator. -/
theorem exercise_8_10 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    mdCoef (olsCoef X y) ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)) R c = clsCoef X y R c := by
  rw [eq_8_9, mdCoef]

/-! ### Asymptotic variances: (8.24)–(8.28) -/

/-- Hansen, (8.24), p. 204: `(Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R')V_β(Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R')' = V_β(W)` for
symmetric `W`. -/
theorem eq_8_24 (V : Matrix k k ℝ) {W : Matrix k k ℝ} (hW : Wᵀ = W) (R : Matrix k q ℝ) :
    mdP W R * V * (mdP W R)ᵀ = mdV V W R := by
  have hWi := md_inv_transpose hW
  have hL := md_lam_transpose (W := W⁻¹) hWi R
  simp only [mdP, mdV, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, hWi, hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

omit [DecidableEq k] in
/-- `V_β,emd` is symmetric when `V_β` is. -/
theorem md_emdV_transpose {V : Matrix k k ℝ} (hV : Vᵀ = V) (R : Matrix k q ℝ) :
    (emdV V R)ᵀ = emdV V R := by
  have hL := md_lam_transpose hV R
  simp only [emdV, transpose_sub, transpose_mul, transpose_transpose, hV, Matrix.mul_assoc, hL]

omit [DecidableEq k] in
/-- `R'V_β,emd = 0` and `V_β,emd R = 0`. -/
theorem md_emdV_R {V : Matrix k k ℝ} {R : Matrix k q ℝ} (hRV : (Rᵀ * V * R).det ≠ 0) :
    Rᵀ * emdV V R = 0 ∧ emdV V R * R = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hRV
  constructor
  · have e : Rᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) = (Rᵀ * V * R) * (Rᵀ * V * R)⁻¹ * (Rᵀ * V) :=
      by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.mul_sub, e, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  · have e : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R = V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) :=
      by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.sub_mul, e, nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]

/-- Hansen, Exercise 8.14, p. 219: (8.26) is (8.24) with `W = V_β⁻¹`: `V_β(V_β⁻¹) = V_β,emd`. -/
theorem exercise_8_14 {V : Matrix k k ℝ} (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) : mdV V V⁻¹ R = emdV V R := by
  have hu := isUnit_iff_ne_zero.mpr hRV
  rw [mdV, emdV, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)]
  have key : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V =
      V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
    have e : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V =
        V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
      simp only [Matrix.mul_assoc]
    rw [e, nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [key]
  abel

omit [DecidableEq k] in
/-- Hansen, (8.27), p. 206 (Exercise 8.15): `V_β,emd ≤ V_β` for `V_β > 0` and `R` of rank `q`:
`V_β − V_β,emd = V_βR(R'V_βR)⁻¹R'V_β ≥ 0`. -/
theorem eq_8_27 {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (V - emdV V R).PosSemidef := by
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hP := (md_RWR_posDef hV hR).inv.posSemidef.mul_mul_conjTranspose_same (V * R)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hVt] at hP
  have e : V - emdV V R = V * R * (Rᵀ * V * R)⁻¹ * (Rᵀ * V) := by
    rw [emdV, sub_sub_cancel]; simp only [Matrix.mul_assoc]
  rwa [e]

/-- The key identity behind (8.28): with `P_W = Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'`,
`V_β(W) − V_β,emd = (P_W − P_{V⁻¹})V_β(P_W − P_{V⁻¹})'` (for symmetric invertible `V_β`, `W`). -/
theorem md_diff_eq {V W : Matrix k k ℝ} (hVt : Vᵀ = V) (hV : V.det ≠ 0) (hWt : Wᵀ = W)
    (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) :
    (mdP W R - mdP V⁻¹ R) * V * (mdP W R - mdP V⁻¹ R)ᵀ = mdV V W R - emdV V R := by
  have hVu := isUnit_iff_ne_zero.mpr hV
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ hVu
  have hVit : (V⁻¹)ᵀ = V⁻¹ := md_inv_transpose hVt
  have hBV : mdP V⁻¹ R * V = emdV V R := by
    rw [mdP, hVi, Matrix.sub_mul, Matrix.one_mul, emdV]
  obtain ⟨hRE, hER⟩ := md_emdV_R hRV
  have hEt := md_emdV_transpose hVt R
  -- `E P' = E` for `P = P_W` and `P = P_{V⁻¹}`
  have hEP : ∀ U : Matrix k k ℝ, emdV V R * (1 - U * R * (Rᵀ * U * R)⁻¹ * Rᵀ)ᵀ = emdV V R :=
    fun U => by
      rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one]
      have : emdV V R * (U * R * (Rᵀ * U * R)⁻¹ * Rᵀ)ᵀ = 0 := by
        rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hER, Matrix.zero_mul]
      rw [this, sub_zero]
  have hBVB : mdP V⁻¹ R * V * (mdP V⁻¹ R)ᵀ = emdV V R := by rw [hBV, mdP, hEP]
  have hBVA : mdP V⁻¹ R * V * (mdP W R)ᵀ = emdV V R := by rw [hBV, mdP, hEP]
  have hAVB : mdP W R * V * (mdP V⁻¹ R)ᵀ = emdV V R := by
    have := congrArg transpose hBVA
    rwa [transpose_mul, transpose_mul, transpose_transpose, hVt, hEt, ← Matrix.mul_assoc]
      at this
  have hAVA := eq_8_24 V hWt R
  rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAVA, hAVB,
    hBVA, hBVB]
  abel

/-- Hansen, (8.28), p. 206 (proved in §8.16, p. 217): for `V_β > 0`, any `W > 0` and `R` of rank
`q`, `V_β,emd ≤ V_β(W)`. -/
theorem eq_8_28 {V W : Matrix k k ℝ} (hV : V.PosDef) (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (mdV V W R - emdV V R).PosSemidef := by
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  rw [← md_diff_eq hVt hV.det_pos.ne' hWt R (md_RWR_posDef hV hR).det_pos.ne']
  have := hV.posSemidef.mul_mul_conjTranspose_same (mdP W R - mdP V⁻¹ R)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- Hansen, (8.27) as a consequence of (8.28): with `W = V_β⁻¹`, `V_β(W)` equals `V_β,emd`
(Exercise 8.14), so (8.28) is an equality there; and `V_β,emd ≤ V_β`. -/
theorem md_emd_le {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) :
    mdV V V⁻¹ R = emdV V R ∧ (V - emdV V R).PosSemidef :=
  ⟨exercise_8_14 hV.det_pos.ne' R (md_RWR_posDef hV hR).det_pos.ne', eq_8_27 hV hR⟩

/-- The reparametrised form of (8.28) (Hansen, §8.16): if the restricted parameter space is
`{β₀ + Gγ}` (`R'G = 0`), minimum distance estimation of `γ` with weight `W` has asymptotic
variance `(G'WG)⁻¹G'WV_βWG(G'WG)⁻¹`, and `W = V_β⁻¹` is optimal. This is F1's efficient-weight
sandwich inequality (`loewner_sandwich`), cited here. -/
theorem md_sandwich {m : Type*} [Fintype m] [DecidableEq m] {V W : Matrix k k ℝ} (hV : V.PosDef)
    (hW : Wᵀ = W) (G : Matrix k m ℝ) (hGW : (Gᵀ * W * G).det ≠ 0)
    (hGV : (Gᵀ * V⁻¹ * G).det ≠ 0) :
    ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * V * W * G) * (Gᵀ * W * G)⁻¹ -
      (Gᵀ * V⁻¹ * G)⁻¹).PosSemidef :=
  loewner_sandwich hV hW G hGW hGV

/-! ### §8.16: the block computation -/

/-- Hansen, §8.16, p. 217, proof of (8.28), with the corrected `(2,2)` block: if `R'_⊥V_βR = 0`
then `R'V*_β = 0`, `R'_⊥V*_βR_⊥ = R'_⊥V_βR_⊥`, `R'V_β(W) = 0` and
`R'_⊥V_β(W)R_⊥ = R'_⊥V_βR_⊥ + R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥` (the book prints `W`
for `W⁻¹`), so `C'(V_β(W) − V*_β)C` has the single nonzero block
`R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥`. -/
theorem sec_8_16_blocks {m : Type*} {V W : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hWt : Wᵀ = W) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (Rp : Matrix k m ℝ) (hp : Rpᵀ * V * R = 0) :
    Rᵀ * emdV V R = 0 ∧ Rpᵀ * emdV V R * Rp = Rpᵀ * V * Rp ∧
      Rᵀ * mdV V W R = 0 ∧
      Rpᵀ * mdV V W R * Rp = Rpᵀ * V * Rp +
        Rpᵀ * W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ * Rp := by
  have hu := isUnit_iff_ne_zero.mpr hRW
  have hRE := (md_emdV_R hRV).1
  have hpt : Rᵀ * V * Rp = 0 := by
    have := congrArg transpose hp
    rwa [transpose_mul, transpose_mul, transpose_transpose, hVt, transpose_zero,
      ← Matrix.mul_assoc] at this
  have hRP : Rᵀ * mdP W R = 0 := by
    have e : Rᵀ * (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ) =
        (Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
    rw [mdP, Matrix.mul_sub, Matrix.mul_one, e, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  refine ⟨hRE, ?_, ?_, ?_⟩
  · have e : Rpᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) * Rp =
        (Rpᵀ * V * R) * (Rᵀ * V * R)⁻¹ * (Rᵀ * V * Rp) := by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.mul_sub, Matrix.sub_mul, e, hp, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      Matrix.mul_assoc]
  · rw [← eq_8_24 V hWt R, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRP, Matrix.zero_mul,
      Matrix.zero_mul]
  · rw [← eq_8_24 V hWt R]
    have hWi := md_inv_transpose hWt
    have hL := md_lam_transpose (W := W⁻¹) hWi R
    simp only [mdP, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, hWi, hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have e1 : Rpᵀ * (V * (R * ((Rᵀ * (W⁻¹ * R))⁻¹ * (Rᵀ * (W⁻¹ * Rp))))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.zero_mul]
    have e2 : Rpᵀ * (W⁻¹ * (R * ((Rᵀ * (W⁻¹ * R))⁻¹ * (Rᵀ * (V * Rp))))) = 0 := by
      have : Rᵀ * (V * Rp) = 0 := by rw [← Matrix.mul_assoc]; exact hpt
      rw [this, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    rw [e1, e2]
    abel

/-- Hansen, §8.16, p. 217, **as printed: false** (corrections item 1). With `k = 2`, `q = 1`,
`R = (1, 0)'`, `R_⊥ = (0, 1)'`, `V_β = I₂` (so `R'_⊥V_βR = 0`) and `W = [[2, 1], [1, 1]]`, the
printed `(2,2)` term `R'_⊥WR(R'WR)⁻¹R'V_βR(R'WR)⁻¹R'WR_⊥ = 1/4` differs from the correct
`R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥ = 1`. -/
theorem sec_8_16_printed_false :
    let R : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Rp : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    Rpᵀ * W * R * (Rᵀ * W * R)⁻¹ * Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * R *
        (Rᵀ * W * R)⁻¹ * Rᵀ * W * Rp = !![1 / 4] ∧
      Rpᵀ * W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * R *
        (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ * Rp = !![1] ∧
      (!![1 / 4] : Matrix (Fin 1) (Fin 1) ℝ) ≠ !![1] := by
  intro R Rp W
  have hWi : W⁻¹ = !![1, -1; -1, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have h1 : Rᵀ * W * R = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [R, W, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : Rᵀ * W⁻¹ * R = !![1] := by
    rw [hWi]; ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have i1 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have i2 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, i1]
    ext i j; fin_cases i; fin_cases j
    simp [R, Rp, W, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [h2, i2, hWi]
    ext i j; fin_cases i; fin_cases j
    simp [R, Rp, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this

/-! ### The Hausman equality (8.37), algebraic form -/

/-- Hansen, §8.11, p. 208: `√n(β̂ − β̃_emd) = V̂_βR(R'V̂_βR)⁻¹√n(R'β̂ − c)`, and the variance
of the limit `V_βR(R'V_βR)⁻¹R'V_β` equals `V_β − V_β,emd` (the Hausman equality (8.37)):
`(Iₖ − P_{V⁻¹})V_β(Iₖ − P_{V⁻¹})' = V_β − V_β,emd`. -/
theorem eq_8_37_alg {V : Matrix k k ℝ} (hVt : Vᵀ = V) (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) (b : k → ℝ) (c : q → ℝ) :
    b - mdCoef b V⁻¹ R c = (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) ∧
      (1 - mdP V⁻¹ R) * V * (1 - mdP V⁻¹ R)ᵀ = V - emdV V R := by
  have hVu := isUnit_iff_ne_zero.mpr hV
  have hu := isUnit_iff_ne_zero.mpr hRV
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ hVu
  refine ⟨by rw [mdCoef, hVi, sub_sub_cancel], ?_⟩
  have hL := md_lam_transpose hVt R
  rw [mdP, hVi, sub_sub_cancel, emdV, sub_sub_cancel]
  simp only [transpose_mul, transpose_transpose, hVt, Matrix.mul_assoc, hL]
  have e : R * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * (V * (R * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * V)))))) =
      R * (((Rᵀ * (V * R))⁻¹ * (Rᵀ * (V * R))) * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * V))) := by
    simp only [Matrix.mul_assoc]
  have hu' : IsUnit (Rᵀ * (V * R)).det := by rw [← Matrix.mul_assoc]; exact hu
  rw [e, nonsing_inv_mul _ hu', Matrix.one_mul]

/-! ### (8.38): the minimum distance projection -/

/-- Hansen, (8.38), p. 213: the minimum distance projection
`β*_md = β₀ − W⁻¹R(R'W⁻¹R)⁻¹(c* − c)` (with `R'β₀ = c*`) is the vector satisfying `R'β = c` closest
to `β₀` in the norm `(β − β₀)'W(β − β₀)`, and the only minimiser. -/
theorem eq_8_38_argmin (β₀ : k → ℝ) {W : Matrix k k ℝ} (hW : W.PosDef) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hβ₀ : Rᵀ *ᵥ β₀ = cs) :
    mdCoef β₀ W R c = β₀ - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (cs - c) ∧
      Rᵀ *ᵥ mdCoef β₀ W R c = c ∧
      (∀ β, Rᵀ *ᵥ β = c → mdJ 1 β₀ W (mdCoef β₀ W R c) ≤ mdJ 1 β₀ W β) ∧
      ∀ β, Rᵀ *ᵥ β = c → (∀ β', Rᵀ *ᵥ β' = c → mdJ 1 β₀ W β ≤ mdJ 1 β₀ W β') →
        β = mdCoef β₀ W R c := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := eq_8_23 one_pos β₀ hW R hR c
  exact ⟨by rw [mdCoef, hβ₀], h1, h2, h3⟩

/-! ### Exclusion restrictions revisited: (8.30)–(8.34) -/

variable {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

omit [DecidableEq k₁] in
/-- `R'VR = V₂₂` for the selector (8.2). -/
theorem md_exclR_RVR (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (exclR k₁ k₂)ᵀ * V * exclR k₁ k₂ = V.toBlocks₂₂ := by
  ext i j
  simp [exclR, mul_apply, Fintype.sum_sum_type, transpose_fromRows, fromCols, toBlocks₂₂,
    Matrix.one_apply]

omit [DecidableEq k₁] in
/-- `VR = [V₁₂; V₂₂]` for the selector (8.2). -/
theorem md_exclR_VR (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    V * exclR k₁ k₂ = fromRows V.toBlocks₁₂ V.toBlocks₂₂ := by
  ext i j
  cases i <;> simp [exclR, mul_apply, Fintype.sum_sum_type, toBlocks₁₂, toBlocks₂₂,
    Matrix.one_apply]

/-- Hansen, (8.30), p. 207 (Exercise 8.16): under the exclusion restriction `β₂ = 0` the
efficient minimum distance estimator of `β₁` is `β̄₁ = β̂₁ − V̂₁₂V̂₂₂⁻¹β̂₂`. -/
theorem eq_8_30 (b : k₁ ⊕ k₂ → ℝ) {V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ} (hV : V.det ≠ 0) :
    (fun i => mdCoef b V⁻¹ (exclR k₁ k₂) 0 (Sum.inl i)) =
      (fun i => b (Sum.inl i)) - (V.toBlocks₁₂ * V.toBlocks₂₂⁻¹) *ᵥ (fun j => b (Sum.inr j)) := by
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)
  rw [mdCoef, hVi, md_exclR_RVR, md_exclR_VR, cls_exclR_mulVec, sub_zero]
  funext i
  simp [mulVec, dotProduct, mul_apply]

omit [DecidableEq k₁] in
/-- Hansen, (8.31), p. 207 (Exercise 8.16): under the exclusion restriction the efficient
minimum distance estimator of `β₁` has asymptotic variance `V₁₁ − V₁₂V₂₂⁻¹V₂₁`, the `(1,1)` block
of `V_β,emd`. -/
theorem eq_8_31 (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (emdV V (exclR k₁ k₂)).toBlocks₁₁ =
      V.toBlocks₁₁ - V.toBlocks₁₂ * V.toBlocks₂₂⁻¹ * V.toBlocks₂₁ := by
  have hRV : (exclR k₁ k₂)ᵀ * V = fromCols V.toBlocks₂₁ V.toBlocks₂₂ := by
    ext i j
    cases j <;> simp [exclR, mul_apply, Fintype.sum_sum_type, transpose_fromRows, fromCols,
      toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]
  have e : V * exclR k₁ k₂ * ((exclR k₁ k₂)ᵀ * V * exclR k₁ k₂)⁻¹ * (exclR k₁ k₂)ᵀ * V =
      fromRows V.toBlocks₁₂ V.toBlocks₂₂ * V.toBlocks₂₂⁻¹ *
        fromCols V.toBlocks₂₁ V.toBlocks₂₂ := by
    rw [md_exclR_RVR, md_exclR_VR, Matrix.mul_assoc _ _ V, hRV]
  rw [emdV, e]
  ext i j
  simp [toBlocks₁₁, mul_apply]

/-- Hansen, Exercise 8.4(b), p. 218: in `Y = α + X'β + e` under `β = 0`, the efficient minimum
distance estimator of `α` is `α̃ = α̂ − V̂_αβV̂_ββ⁻¹β̂` (`(8.30)` with `β₁ = α`). -/
theorem exercise_8_4_b (b : Fin 1 ⊕ k₂ → ℝ) {V : Matrix (Fin 1 ⊕ k₂) (Fin 1 ⊕ k₂) ℝ}
    (hV : V.det ≠ 0) :
    mdCoef b V⁻¹ (exclR (Fin 1) k₂) 0 (Sum.inl 0) =
      b (Sum.inl 0) - ((V.toBlocks₁₂ * V.toBlocks₂₂⁻¹) *ᵥ (fun j => b (Sum.inr j))) 0 := by
  have := congrFun (eq_8_30 b hV) 0
  simpa using this

/-- The selector `R = (0, 1)'` of the exclusion `β₂ = 0` for `k = 2`. -/
def exclR2 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Hansen, (8.32)–(8.34), p. 207 (Exercise 8.17), for the heteroskedastic design of §7.4
(`Q₁₁ = Q₂₂ = 1`, `Q₁₂ = 1/2`, `Ω₁₁ = Ω₂₂ = 1`, `Ω₁₂ = 7/8`, see Hansen Ch 7's
`jd_example_moments`): `Q₁₁·₂ = 3/4`, `avar[β̂₁] = 2/3`, `avar[β̃₁] = 1` (CLS, the `(1,1)` entry of
`V_β(Q_XX)`) and `avar[β̄₁] = 5/8` (EMD, the `(1,1)` entry of `V_β,emd`). -/
theorem eq_8_32_8_34 :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := !![1, 7 / 8; 7 / 8, 1]
    Q 0 0 - Q 0 1 * (Q 1 1)⁻¹ * Q 1 0 = 3 / 4 ∧
      (Q⁻¹ * Ω * Q⁻¹) 0 0 = 2 / 3 ∧
      mdV (Q⁻¹ * Ω * Q⁻¹) Q exclR2 0 0 = 1 ∧
      emdV (Q⁻¹ * Ω * Q⁻¹) exclR2 0 0 = 5 / 8 := by
  intro Q Ω
  have hQi : Q⁻¹ = (4 / 3 : ℝ) • !![1, -1 / 2; -1 / 2, 1] :=
    Hansen.AsymptoticLeastSquares.jd_example_qinv
  have hV : Q⁻¹ * Ω * Q⁻¹ = (2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] :=
    Hansen.AsymptoticLeastSquares.jd_example_vbeta.2
  have h1 : exclR2ᵀ * Q⁻¹ * exclR2 = !![4 / 3] := by
    rw [hQi]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : exclR2ᵀ * (Q⁻¹ * Ω * Q⁻¹) * exclR2 = !![2 / 3] := by
    rw [hV]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]
  have i1 : (!![4 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 4] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have i2 : (!![2 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hQt : Qᵀ = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hRt : exclR2ᵀ = (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j; fin_cases i; fin_cases j <;> simp [exclR2]
  have f1 : Q⁻¹ * exclR2 = !![-2 / 3; 4 / 3] := by
    rw [hQi]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have f2 : (!![-2 / 3; 4 / 3] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![3 / 4] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![-1 / 2; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have f3 : (!![-1 / 2; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) =
      !![0, -1 / 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP : mdP Q exclR2 = !![1, 1 / 2; 0, 0] := by
    rw [mdP, h1, i1, f1, f2, hRt, f3]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have g1 : ((2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] : Matrix (Fin 2) (Fin 2) ℝ) * exclR2 =
      !![1 / 6; 2 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have g2 : (!![1 / 6; 2 / 3] : Matrix (Fin 2) (Fin 1) ℝ) * (!![3 / 2] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![1 / 4; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have g3 : (!![1 / 4; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) =
      !![0, 1 / 4; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨by simp [Q]; norm_num, by rw [hV]; simp, ?_, ?_⟩
  · rw [← eq_8_24 _ hQt, hP, hV]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [emdV, h2, i2, hV, g1, g2, hRt, g3]
    simp
    norm_num

/-! ### Exercise 8.18: two independent samples -/

/-- The restriction `β₁ − β₂ = 0` on the stacked `(β₁, β₂)`: `R = [I; −I]`. -/
def diffR (k : Type*) [DecidableEq k] : Matrix (k ⊕ k) k ℝ := fromRows 1 (-1)

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `(V₁⁻¹ + V₂⁻¹)⁻¹ = V₂(V₁ + V₂)⁻¹V₁` for nonsingular `V₁`, `V₂`, `V₁ + V₂`. -/
theorem md_inv_add_inv [DecidableEq k] {V₁ V₂ : Matrix k k ℝ} (h₁ : V₁.det ≠ 0)
    (h₂ : V₂.det ≠ 0) (h₁₂ : (V₁ + V₂).det ≠ 0) :
    (V₁⁻¹ + V₂⁻¹)⁻¹ = V₂ * (V₁ + V₂)⁻¹ * V₁ := by
  have u₁ := isUnit_iff_ne_zero.mpr h₁
  have u₂ := isUnit_iff_ne_zero.mpr h₂
  have u₁₂ := isUnit_iff_ne_zero.mpr h₁₂
  refine Matrix.inv_eq_right_inv ?_
  have e : (V₁⁻¹ + V₂⁻¹) * V₂ = V₁⁻¹ * (V₁ + V₂) := by
    rw [Matrix.add_mul, nonsing_inv_mul _ u₂, Matrix.mul_add, nonsing_inv_mul _ u₁, add_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc V₁⁻¹, mul_nonsing_inv _ u₁₂,
    Matrix.mul_one, nonsing_inv_mul _ u₁]

omit [Fintype q] [DecidableEq q] in
/-- Hansen, Exercise 8.18(a), p. 219: with independent samples, `V̂ = diag(V̂₁, V̂₂)` and the
restriction `β₁ = β₂`, the efficient minimum distance estimator of the common `β` is
`β̃ = (V̂₁⁻¹ + V̂₂⁻¹)⁻¹(V̂₁⁻¹β̂₁ + V̂₂⁻¹β̂₂)`, and (for part (b)) the `(1,1)` block of `V_β,emd` is
`(V₁⁻¹ + V₂⁻¹)⁻¹`. -/
theorem exercise_8_18_a (b₁ b₂ : k → ℝ) {V₁ V₂ : Matrix k k ℝ} (h₁ : V₁.det ≠ 0)
    (h₂ : V₂.det ≠ 0) (h₁₂ : (V₁ + V₂).det ≠ 0) :
    (fun i => mdCoef (Sum.elim b₁ b₂) (fromBlocks V₁ 0 0 V₂)⁻¹ (diffR k) 0 (Sum.inl i)) =
        (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) ∧
      (fun i => mdCoef (Sum.elim b₁ b₂) (fromBlocks V₁ 0 0 V₂)⁻¹ (diffR k) 0 (Sum.inr i)) =
        (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) ∧
      (emdV (fromBlocks V₁ 0 0 V₂) (diffR k)).toBlocks₁₁ = (V₁⁻¹ + V₂⁻¹)⁻¹ := by
  have u₁ := isUnit_iff_ne_zero.mpr h₁
  have u₂ := isUnit_iff_ne_zero.mpr h₂
  have u₁₂ := isUnit_iff_ne_zero.mpr h₁₂
  have hinv := md_inv_add_inv h₁ h₂ h₁₂
  set V := fromBlocks V₁ 0 0 V₂ with hVdef
  have hdet : V.det ≠ 0 := by rw [hVdef, det_fromBlocks_zero₂₁]; exact mul_ne_zero h₁ h₂
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hVR : V * diffR k = fromRows V₁ (-V₂) := by
    rw [hVdef, diffR, fromBlocks_mul_fromRows]; simp
  have hRV : (diffR k)ᵀ * V = fromCols V₁ (-V₂) := by
    rw [hVdef, diffR, transpose_fromRows, fromCols_mul_fromBlocks]; simp
  have hRVR : (diffR k)ᵀ * V * diffR k = V₁ + V₂ := by
    rw [Matrix.mul_assoc, hVR, diffR, transpose_fromRows, fromCols_mul_fromRows]
    simp
  have hRb : (diffR k)ᵀ *ᵥ Sum.elim b₁ b₂ = b₁ - b₂ := by
    rw [diffR, transpose_fromRows]
    funext i
    simp [mulVec, dotProduct, fromCols, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
  set S := (V₁ + V₂)⁻¹ with hS
  have hTS : (V₁ + V₂) * S = 1 := mul_nonsing_inv _ u₁₂
  have hST : S * (V₁ + V₂) = 1 := nonsing_inv_mul _ u₁₂
  have hsum : V₂ * S = 1 - V₁ * S := by
    rw [eq_sub_iff_add_eq, ← Matrix.add_mul, add_comm, hTS]
  have hsum' : V₁ * S = 1 - V₂ * S := by rw [hsum]; abel
  have e2 : V₂ * S * V₁ = V₁ * S * V₂ := by
    calc V₂ * S * V₁ = (V₁ + V₂) * S * V₁ - V₁ * S * V₁ := by
          rw [Matrix.add_mul, Matrix.add_mul]; abel
      _ = V₁ - V₁ * S * V₁ := by rw [hTS, Matrix.one_mul]
      _ = V₁ * S * (V₁ + V₂) - V₁ * S * V₁ := by
          rw [Matrix.mul_assoc V₁ S (V₁ + V₂), hST, Matrix.mul_one]
      _ = V₁ * S * V₂ := by rw [Matrix.mul_add]; abel
  have hrhs : (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) =
      (V₂ * S) *ᵥ b₁ + (V₁ * S) *ᵥ b₂ := by
    rw [hinv, mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ V₁ V₁⁻¹,
      mul_nonsing_inv _ u₁, Matrix.mul_one, e2, Matrix.mul_assoc _ V₂ V₂⁻¹,
      mul_nonsing_inv _ u₂, Matrix.mul_one]
  have hmd : mdCoef (Sum.elim b₁ b₂) V⁻¹ (diffR k) 0 = Sum.elim b₁ b₂ -
      Sum.elim ((V₁ * S) *ᵥ (b₁ - b₂)) ((-V₂ * S) *ᵥ (b₁ - b₂)) := by
    rw [mdCoef, hVi, hVR, hRVR, hRb, sub_zero, fromRows_mul, fromRows_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmd, hrhs]
    funext i
    simp only [Pi.sub_apply, Sum.elim_inl]
    rw [hsum, sub_mulVec, one_mulVec, mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [hmd, hrhs]
    funext i
    simp only [Pi.sub_apply, Sum.elim_inr, neg_mul, neg_mulVec, Pi.neg_apply]
    rw [hsum', sub_mulVec, one_mulVec, mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · have e : V * diffR k * ((diffR k)ᵀ * V * diffR k)⁻¹ * (diffR k)ᵀ * V =
        fromBlocks (V₁ * S * V₁) (V₁ * S * -V₂) (-V₂ * S * V₁) (-V₂ * S * -V₂) := by
      rw [hRVR, hVR, Matrix.mul_assoc _ _ V, hRV, fromRows_mul, fromRows_mul_fromCols]
    rw [emdV, e, hinv]
    ext i j
    have h1 : V₁ - V₁ * S * V₁ = V₂ * S * V₁ := by
      rw [hsum, Matrix.sub_mul, Matrix.one_mul]
    have := congrFun (congrFun h1 i) j
    simpa [toBlocks₁₁, hVdef] using this

end Hansen.RestrictedEstimation
