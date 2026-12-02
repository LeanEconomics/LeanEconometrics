/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Asymptotics
import HAYSingleEquationGMM.Efficiency

/-!
# Efficient GMM and 2SLS (Hansen §§13.8–13.9)

Hansen, *Econometrics* (2022), §§13.8–13.9, pp. 419–420. Notation as in `HANGMM.Asymptotics`:
`V(W) = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` is Hayashi's `sandwich Q W Ω`.

* **Theorem 13.4** (`theorem_13_4`): with `Ŵ →p W₀ = Ω⁻¹`, `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`;
  the substitution `V(Ω⁻¹) = (Q'Ω⁻¹Q)⁻¹` (`geff_sandwich_inv`, Hayashi's `gEff_sandwich_inv`).
* **Theorem 13.5** (`theorem_13_5`): `V(W) − (Q'Ω⁻¹Q)⁻¹ ≥ 0` for every `W > 0` (Hayashi's
  `eq_3_5_11`, F1's `loewner_sandwich`).
* **Printed error** (corrections 1): the claim that "≥" can be replaced with ">" when `W ≠ Ω⁻¹`
  is false. `V(cW) = V(W)` for `c ≠ 0` (`geff_sandwich_smul`), so `W = 2Ω⁻¹ ≠ Ω⁻¹` gives
  equality even when overidentified (`theorem_13_5_printed_false`), and in the just-identified
  case `V(W) = (Q'Ω⁻¹Q)⁻¹` for every `W` (`geff_just`, `theorem_13_5_printed_false_just`). The
  corrected statement (`theorem_13_5_eq_iff`): `V(W) = V(Ω⁻¹)` iff `Q'W = MQ'Ω⁻¹` for some
  nonsingular `k × k` matrix `M` (Hayashi's footnote 11, `footnote_11_suff`, `footnote_11_nec`);
  otherwise `V(W) − V(Ω⁻¹)` is a nonzero positive semidefinite matrix (`theorem_13_5_corrected`),
  which need not be positive definite.
* **Theorem 13.6** (`theorem_13_6`): under conditional homoskedasticity the 2SLS weight is
  efficient: `Ω = σ²E[ZZ']`, `V(E[ZZ']⁻¹) = (Q'Ω⁻¹Q)⁻¹`, and `√n(β̂_2sls − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`
  (Hayashi's `prop_3_9_a_efficient`, Hansen Chapter 12's `asy_homoskedastic`, `theorem_12_2`).
* Chamberlain's (1987) semiparametric efficiency bound (p. 420) is cited by Hansen without proof;
  not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM
open Hansen.InstrumentalVariables

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  [DecidableEq l] {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-! ### Algebra of the asymptotic variance -/

/-- Hansen, p. 419: substituting `W = Ω⁻¹` into (13.7),
`V_β = (Q'Ω⁻¹Q)⁻¹(Q'Ω⁻¹ΩΩ⁻¹Q)(Q'Ω⁻¹Q)⁻¹ = (Q'Ω⁻¹Q)⁻¹`. -/
theorem geff_sandwich_inv (Q : Matrix l k ℝ) {Om : Matrix l l ℝ}
    (hOm : Om.det ≠ 0) (hG : (Qᵀ * Om⁻¹ * Q).det ≠ 0) :
    sandwich Q Om⁻¹ Om = (Qᵀ * Om⁻¹ * Q)⁻¹ :=
  gEff_sandwich_inv Q hOm hG

omit [DecidableEq l] in
/-- Hansen, p. 418 (scale invariance): `V(cW) = V(W)` for `c ≠ 0`. -/
theorem geff_sandwich_smul (Q : Matrix l k ℝ) (W Om : Matrix l l ℝ) {c : ℝ} (hc : c ≠ 0) :
    sandwich Q (c • W) Om = sandwich Q W Om := by
  have h1 : Qᵀ * (c • W) * Q = c • (Qᵀ * W * Q) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have h2 : Qᵀ * (c • W) * Om * (c • W) * Q = (c * c) • (Qᵀ * W * Om * W * Q) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [sandwich, sandwich, h1, h2, Hansen.HypothesisTesting.ttest_inv_smul hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show c⁻¹ * (c * c * c⁻¹) = 1 by field_simp, one_smul]

/-- Hansen, p. 418: in the just-identified case (`Q` square and nonsingular) `V(W)` does not
depend on `W`: `V(W) = Q⁻¹ΩQ'⁻¹ = (Q'Ω⁻¹Q)⁻¹` for every nonsingular `W`. -/
theorem geff_just (Q W Om : Matrix k k ℝ) (hQ : Q.det ≠ 0) (hW : W.det ≠ 0)
    (hOm : Om.det ≠ 0) : sandwich Q W Om = (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hQt : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  have hinv : (Qᵀ * W * Q)⁻¹ = Q⁻¹ * W⁻¹ * Qᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hinv2 : (Qᵀ * Om⁻¹ * Q)⁻¹ = Q⁻¹ * Om * Qᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hOu,
      Matrix.mul_assoc]
  rw [sandwich, hinv, hinv2]
  have e1 : Q⁻¹ * W⁻¹ * Qᵀ⁻¹ * (Qᵀ * W * Om * W * Q) * (Q⁻¹ * W⁻¹ * Qᵀ⁻¹) =
      Q⁻¹ * (W⁻¹ * (Qᵀ⁻¹ * Qᵀ) * W) * Om * (W * (Q * Q⁻¹) * W⁻¹) * Qᵀ⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.nonsing_inv_mul _ hQt, Matrix.mul_nonsing_inv _ hQu]
  simp only [Matrix.mul_one, Matrix.nonsing_inv_mul _ hWu,
    Matrix.mul_nonsing_inv _ hWu]

/-! ### Theorems 13.4 and 13.5 -/

/-- Hansen, **Theorem 13.4** (p. 419): under Assumption 12.2 with `W = Ω⁻¹` (or any measurable
`Ŵ →p Ω⁻¹`, p. 419), `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_4 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n))
    (hW : PlimMat P What (smatG P y X Z β)⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z What n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have hOi := h.omega_posDef.inv
  rw [← geff_sandwich_inv _ h.omega_posDef.det_pos.ne'
    (gdist_QWQ_posDef h.base hOi).det_pos.ne']
  exact (theorem_13_3 h hWm hW hOi).2

/-- Hansen, **Theorem 13.5** (p. 419), the inequality (Exercise 13.4): for every `W > 0`,
`(Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹ − (Q'Ω⁻¹Q)⁻¹ ≥ 0`, so `avar[β̂_gmm] ≤ avar[β̃_gmm]` for the efficient
`β̂_gmm` and any other GMM estimator `β̃_gmm`. Stated for any `Q` of full column rank and
`Ω > 0` (Assumption 12.2 supplies both: `geff_theorem_13_5_assumption`). -/
theorem theorem_13_5 (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k) {Om : Matrix l l ℝ}
    (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosSemidef :=
  eq_3_5_11 Q (gdist_transpose_eq hW) (gasy_QW_posDef hW hQ).det_pos.ne' hOm
    (gasy_QW_posDef hOm.inv hQ).det_pos.ne'

/-- Theorem 13.5 under Assumption 12.2: `V(W) − V(Ω⁻¹) ≥ 0` with `Q = E[ZX']`, `Ω = E[ZZ'e²]`. -/
theorem geff_theorem_13_5_assumption (h : Assumption122 P y X Z β) {W : Matrix l l ℝ}
    (hW : W.PosDef) :
    (sandwich (sigmaXZ P Z X) W (smatG P y X Z β) - ((sigmaXZ P Z X).transpose *
      (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹).PosSemidef :=
  theorem_13_5 _ h.base.rank h.omega_posDef hW

/-- Hansen, Theorem 13.5, corrected (corrections 1): for `W > 0`, `Ω > 0` and `Q` of full
column rank, `V(W) = (Q'Ω⁻¹Q)⁻¹` if and only if `Q'W = MQ'Ω⁻¹` for some nonsingular `k × k`
matrix `M`. (Hayashi's footnote 11; the nonsingularity of `M` follows from
`Q'WQ = M(Q'Ω⁻¹Q)`.) -/
theorem theorem_13_5_eq_iff (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k)
    {Om : Matrix l l ℝ} (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    sandwich Q W Om = (Qᵀ * Om⁻¹ * Q)⁻¹ ↔
      ∃ M : Matrix k k ℝ, M.det ≠ 0 ∧ Qᵀ * W = M * (Qᵀ * Om⁻¹) := by
  have hWt := gdist_transpose_eq hW
  have hQW := (gasy_QW_posDef hW hQ).det_pos.ne'
  have hG := (gasy_QW_posDef hOm.inv hQ).det_pos.ne'
  constructor
  · intro heff
    obtain ⟨C, hC⟩ := footnote_11_nec Q hQ hWt hQW hOm heff
    refine ⟨C, fun h0 => hQW ?_, hC⟩
    rw [hC, Matrix.mul_assoc, Matrix.det_mul, h0, zero_mul]
  · rintro ⟨M, -, hM⟩
    exact footnote_11_suff Q hWt hOm.det_pos.ne' (gdist_transpose_eq hOm) hQW hG hM

/-- Hansen, Theorem 13.5, corrected (corrections 1): `V(W) − V(Ω⁻¹)` is positive semidefinite,
and it is zero exactly when `Q'W = MQ'Ω⁻¹` for a nonsingular `M`; when that fails it is a nonzero
positive semidefinite matrix. -/
theorem theorem_13_5_corrected (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k)
    {Om : Matrix l l ℝ} (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosSemidef ∧
      (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹ = 0 ↔
        ∃ M : Matrix k k ℝ, M.det ≠ 0 ∧ Qᵀ * W = M * (Qᵀ * Om⁻¹)) := by
  refine ⟨theorem_13_5 Q hQ hOm hW, ?_⟩
  rw [sub_eq_zero]
  exact theorem_13_5_eq_iff Q hQ hOm hW

/-- The overidentified design of the counterexample: `ℓ = 2`, `k = 1`, `Q = (1, 0)'`. -/
def geffQ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `Q = (1, 0)'` has full column rank. -/
theorem geff_geffQ_rank : geffQ.rank = Fintype.card (Fin 1) := by
  rw [Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective]
  intro u v huv
  funext i
  have := congrFun huv 0
  fin_cases i
  simpa [geffQ, Matrix.mulVec, dotProduct] using this

/-- Hansen, Theorem 13.5, **printed claim refuted** (corrections 1): "the inequality `≥` can be
replaced with `>` if `W ≠ Ω⁻¹`" is false. With `ℓ = 2 > k = 1`, `Q = (1, 0)'`, `Ω = I`,
`W = 2I ≠ Ω⁻¹`, `V(W) − V(Ω⁻¹) = 0` is not positive definite. -/
theorem theorem_13_5_printed_false :
    ¬ ∀ (Q : Matrix (Fin 2) (Fin 1) ℝ) (Om W : Matrix (Fin 2) (Fin 2) ℝ),
      Q.rank = Fintype.card (Fin 1) → Om.PosDef → W.PosDef → W ≠ Om⁻¹ →
        (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosDef := by
  intro hcl
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hW : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := hI.smul (by norm_num)
  have hne : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [inv_one]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  have h := hcl geffQ 1 _ geff_geffQ_rank hI hW hne
  have hW' : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by rw [inv_one]
  rw [hW', geff_sandwich_smul _ _ _ (by norm_num), geff_sandwich_inv _ (by simp)
    (gasy_QW_posDef hI.inv geff_geffQ_rank).det_pos.ne', sub_self] at h
  have := h.dotProduct_mulVec_pos (x := fun _ => 1) (fun h0 => by simpa using congrFun h0 0)
  simp at this

/-- Hansen, Theorem 13.5, **printed claim refuted in the just-identified case** (corrections 1):
with `ℓ = k = 2`, `Q = Ω = I` and `W = diag(1, 2)` (not a multiple of `Ω⁻¹`),
`V(W) = V(Ω⁻¹)`. -/
theorem theorem_13_5_printed_false_just :
    ¬ ∀ (Q Om W : Matrix (Fin 2) (Fin 2) ℝ),
      Q.rank = Fintype.card (Fin 2) → Om.PosDef → W.PosDef → W ≠ Om⁻¹ →
        (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosDef := by
  intro hcl
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hW : (Matrix.diagonal ![(1 : ℝ), 2]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hne : Matrix.diagonal ![(1 : ℝ), 2] ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [inv_one]
    intro h
    have := congrFun (congrFun h 1) 1
    norm_num at this
  have hr : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = Fintype.card (Fin 2) := Matrix.rank_one
  have h := hcl 1 1 _ hr hI hW hne
  rw [geff_just 1 _ 1 (by simp) hW.det_pos.ne' (by simp), sub_self] at h
  have := h.dotProduct_mulVec_pos (x := fun _ => 1) (fun h0 => by simpa using congrFun h0 0)
  simp at this

/-! ### Theorem 13.6 -/

/-- Hansen, **Theorem 13.6** (p. 420): under Assumption 12.2 and `E[e² | Z] = σ²`, 2SLS is
efficient GMM: `Ω = σ²E[ZZ']` (so the efficient weight `Ω⁻¹` is the 2SLS weight `E[ZZ']⁻¹` up
to scale), `V(E[ZZ']⁻¹) = (Q'Ω⁻¹Q)⁻¹`, and `√n(β̂_2sls − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_6 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    smatG P y X Z β = σ2 • sigmaXX P Z ∧
      sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
        ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have heff := (prop_3_9_a_efficient (asy_gmmAssumptions h.base) (asy_assumption35 h) h37
    h.base.z_sq).1
  refine ⟨(asy_homoskedastic h h37).1, heff, ?_⟩
  rw [← heff]
  exact theorem_12_2 h

end Hansen.GMM
