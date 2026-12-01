/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.CTest

/-!
# Hypothesis testing by the likelihood-ratio principle

Hayashi, *Econometrics* (2000), §3.7, pp. 222–225, with Analytical Exercise 8 (p. 248) and
Review Questions 3.7.1–3.7.2 (p. 225).

Proved, for linear restrictions `Rδ = r`:
* **Analytical Exercise 8**: (a) the restricted GMM estimator
  `δ̄ = δ̂ − Q⁻¹R'[RQ⁻¹R']⁻¹(Rδ̂ − r)` (`Q = S_xz'ŴS_xz`, `rCoef`) satisfies the constraint and the
  first-order conditions with `λ = 2n[RQ⁻¹R']⁻¹(Rδ̂ − r)`, and minimises `J(·, Ŵ)` subject to
  `Rδ = r` (`exercise_3_8_a`); (b) `J(δ̄, Ŵ) = J(δ̂, Ŵ) + n(δ̂ − δ̄)'Q(δ̂ − δ̄)` (`exercise_3_8_b`);
  (c) `LR = J(δ̄) − J(δ̂) = n(Rδ̂ − r)'[RQ⁻¹R']⁻¹(Rδ̂ − r)` (`exercise_3_8_c`), which with
  `Ŵ = Ŝ⁻¹` is the Wald statistic (3.5.8) (`Avar̂ = (S_xz'Ŝ⁻¹S_xz)⁻¹`, (3.5.14));
* **Proposition 3.8 (c)**: `LR = W` numerically (`prop_3_8_c`); (a)–(b) for linear hypotheses:
  `LR − W →p 0` and `LR →d χ²(#r)` (`prop_3_8_b_linear`, `prop_3_8_a_linear`);
* (3.7.3): when `K = L` (e.g. the regression model, `zᵢ = xᵢ`) `J(δ̂) = 0` and `LR = J(δ̄)`
  (`eq_3_7_3`); the variable addition test (3.7.4)–(3.7.6): the restricted `J` of the
  augmented regression is Hansen's `J` for the restricted equation, so `LR = J`
  (`lrt_variable_addition`);
* **Review Questions 3.7.1** (`review_3_7_1`) and **3.7.2** (`review_3_7_2`, with the symmetry
  of `Ŝ`, `lrt_sHat_symm`).

Proposition 3.8 (a)–(b) for nonlinear restrictions `a(δ) = 0` is not formalised here (the book
defers its proof to §7.4); see the source map.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l]
  [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-- Hayashi, Analytical Exercise 8(a) (p. 248): the restricted GMM estimator
`δ̄ = δ̂ − Q⁻¹R'[RQ⁻¹R']⁻¹(Rδ̂ − r)`, `Q = A'WA`. -/
noncomputable def rCoef (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) : EuclideanSpace ℝ l :=
  gmmCoef A W b - mulVecE ((A.transpose * W * A)⁻¹ * R.transpose *
    (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹) (mulVecE R (gmmCoef A W b) - r)

/-- Hayashi, (3.7.2), p. 222: `LR = J(δ̄, Ŵ) − J(δ̂, Ŵ)`. -/
noncomputable def lrStat (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) : ℝ :=
  jStat c A W b (rCoef A W b R r) - jStat c A W b (gmmCoef A W b)

omit [DecidableEq k] in
/-- The two facts behind Analytical Exercise 8: `Rδ̄ = r` and `Q(δ̂ − δ̄) = R'μ` with
`μ = [RQ⁻¹R']⁻¹(Rδ̂ − r)`. -/
theorem lrt_basic (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q) (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    mulVecE R (rCoef A W b R r) = r ∧
      mulVecE (A.transpose * W * A) (gmmCoef A W b - rCoef A W b R r) =
        mulVecE R.transpose (mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹
          (mulVecE R (gmmCoef A W b) - r)) := by
  set Q := A.transpose * W * A
  set H := R * Q⁻¹ * R.transpose
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  refine ⟨?_, ?_⟩
  · rw [rCoef, trin_mulVecE_sub, an_mulVecE_mulVecE]
    have : R * (Q⁻¹ * R.transpose * H⁻¹) = H * H⁻¹ := by simp only [H, Matrix.mul_assoc]
    rw [this, Matrix.mul_nonsing_inv _ hHu, an_one_mulVecE]
    abel
  · rw [rCoef, sub_sub_cancel, an_mulVecE_mulVecE, an_mulVecE_mulVecE]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu, Matrix.one_mul]

omit [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 8(a)** (p. 248): with `Q = S_xz'ŴS_xz` and `RQ⁻¹R'`
nonsingular, `δ̄` satisfies `Rδ̄ = r` and the first-order conditions
`−2nS_xz'Ŵs_xy + 2nQδ̄ + R'λ = 0` with `λ = 2n[RQ⁻¹R']⁻¹(Rδ̂ − r)`; if moreover `Ŵ` is
positive semidefinite, `δ̄` minimises `J(·, Ŵ)` subject to `Rδ = r`. -/
theorem exercise_3_8_a (c : ℝ) (hc : 0 ≤ c) (A : Matrix k l ℝ) {W : Matrix k k ℝ}
    (hW : W.PosSemidef) (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    mulVecE R (rCoef A W b R r) = r ∧
    -(2 * c) • mulVecE (A.transpose * W) b + (2 * c) • mulVecE (A.transpose * W * A)
        (rCoef A W b R r) + mulVecE R.transpose ((2 * c) •
          mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹
            (mulVecE R (gmmCoef A W b) - r)) = 0 ∧
    ∀ d, mulVecE R d = r → jStat c A W b (rCoef A W b R r) ≤ jStat c A W b d := by
  obtain ⟨hR, hQd⟩ := lrt_basic A W b R r hQ hH
  have hWt : W.transpose = W := (loewner_isHermitian_iff W).1 hW.isHermitian
  have hfoc : mulVecE (A.transpose * W) b = mulVecE (A.transpose * W * A) (gmmCoef A W b) := by
    ext i
    have := congrFun (eq_3_4_7 A W hQ b) i
    simpa [mulVecE, Matrix.mulVec_mulVec] using this
  refine ⟨hR, ?_, fun d hd => ?_⟩
  · rw [hfoc, ols_mulVecE_smul, ← hQd, trin_mulVecE_sub]
    simp only [smul_sub, neg_smul]
    abel
  · set e := gmmCoef A W b
    set db := rCoef A W b R r
    set Q := A.transpose * W * A
    have hQt : Q.transpose = Q := by
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hWt, Matrix.mul_assoc]
    have hpsd : Q.PosSemidef := (theorem_A_4_1 W A).1 hW
    have hcross : inner ℝ (db - d) (mulVecE Q (e - db)) = 0 := by
      rw [hQd, ← slutsky_inner_mulVecE, trin_mulVecE_sub, hR, hd, sub_self, inner_zero_left]
    have hcross' : inner ℝ (e - db) (mulVecE Q (db - d)) = 0 := by
      have h := slutsky_inner_mulVecE Q (e - db) (db - d)
      rw [hQt] at h
      rw [← h, real_inner_comm]
      exact hcross
    have hnn : 0 ≤ inner ℝ (db - d) (mulVecE Q (db - d)) := by
      rw [galg_inner_eq]
      exact hpsd.dotProduct_mulVec_nonneg _
    have hdec := galg_jStat_decomp c A W hWt hQ b d
    have hdec' := galg_jStat_decomp c A W hWt hQ b db
    have hsplit : e - d = (e - db) + (db - d) := by abel
    rw [hdec, hdec', hsplit, trin_mulVecE_add, inner_add_left, inner_add_right,
      inner_add_right, hcross, hcross']
    nlinarith [mul_nonneg hc hnn]

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 8(b)** (p. 248): for symmetric `Ŵ`,
`J(δ̄, Ŵ) = J(δ̂(Ŵ), Ŵ) + n(δ̂(Ŵ) − δ̄)'(S_xz'ŴS_xz)(δ̂(Ŵ) − δ̄)` (for any `δ̄`; the hint's use of
the first-order conditions `S_xz'Ŵ(s_xy − S_xzδ̂(Ŵ)) = 0`). -/
theorem exercise_3_8_b (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) (db : EuclideanSpace ℝ l) :
    jStat c A W b db = jStat c A W b (gmmCoef A W b) +
      c * inner ℝ (gmmCoef A W b - db) (mulVecE (A.transpose * W * A) (gmmCoef A W b - db)) :=
  galg_jStat_decomp c A W hW hQ b db

omit [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 8(c)** (p. 248): for symmetric `Ŵ` with `Q = S_xz'ŴS_xz` and
`RQ⁻¹R'` nonsingular, `LR = J(δ̄) − J(δ̂) = n(Rδ̂ − r)'[RQ⁻¹R']⁻¹(Rδ̂ − r)`. -/
theorem exercise_3_8_c (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hW : W.transpose = W)
    (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * W * A).det ≠ 0)
    (hH : (R * (A.transpose * W * A)⁻¹ * R.transpose).det ≠ 0) :
    lrStat c A W b R r = c * inner ℝ (mulVecE R (gmmCoef A W b) - r)
      (mulVecE (R * (A.transpose * W * A)⁻¹ * R.transpose)⁻¹ (mulVecE R (gmmCoef A W b) - r)) := by
  obtain ⟨-, hQd⟩ := lrt_basic A W b R r hQ hH
  set Q := A.transpose * W * A
  set H := R * Q⁻¹ * R.transpose
  set v := mulVecE R (gmmCoef A W b) - r
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  have hd : gmmCoef A W b - rCoef A W b R r =
      mulVecE (Q⁻¹ * R.transpose) (mulVecE H⁻¹ v) := by
    rw [← an_mulVecE_mulVecE, ← hQd, an_mulVecE_mulVecE, Matrix.nonsing_inv_mul _ hQu,
      an_one_mulVecE]
  rw [lrStat, exercise_3_8_b c A W hW hQ b (rCoef A W b R r), add_sub_cancel_left, hQd, hd,
    real_inner_comm, slutsky_inner_mulVecE, an_mulVecE_mulVecE, an_mulVecE_mulVecE,
    Matrix.transpose_transpose]
  have : R * (Q⁻¹ * R.transpose) * H⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu]
  rw [this, an_one_mulVecE, real_inner_comm]

/-- Hayashi, (3.7.2), p. 222, for the data: `LR = J(δ̄(Ŝ⁻¹), Ŝ⁻¹) − J(δ̂(Ŝ⁻¹), Ŝ⁻¹)`. -/
noncomputable def lrGMM (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  lrStat n (sxz x z n ω) (Shat n ω)⁻¹ (sxy y x n ω) R r

omit mΩ in
/-- Hayashi, **Proposition 3.8 (c)** (p. 222) and Analytical Exercise 8(c): for linear
restrictions and the same `Ŝ` (symmetric) used throughout, `LR` equals the Wald statistic
(3.5.8)/(3.5.16) with `Avar̂ = (S_xz'Ŝ⁻¹S_xz)⁻¹` on every sample where `S_xz'Ŝ⁻¹S_xz` and
`R(S_xz'Ŝ⁻¹S_xz)⁻¹R'` are nonsingular. -/
theorem prop_3_8_c (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) (hSt : (Shat n ω).transpose = Shat n ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0)
    (hH : (R * ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹ *
      R.transpose).det ≠ 0) :
    lrGMM y z x Shat R r n ω = waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
      (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) n ω := by
  have hWt : (Shat n ω)⁻¹.transpose = (Shat n ω)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  rw [lrGMM, exercise_3_8_c _ _ _ hWt _ R r hQ hH, waldLin]
  rfl

omit [DecidableEq k] in
/-- `ω ↦ LR` is measurable for measurable `A`, `W`, `b`. -/
theorem lrt_measurable {Ω' : Type*} [MeasurableSpace Ω'] {A : Ω' → Matrix k l ℝ}
    {W : Ω' → Matrix k k ℝ} {b : Ω' → EuclideanSpace ℝ k} (hA : Measurable A)
    (hW : Measurable W) (hb : Measurable b) (c : ℝ) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) : Measurable fun ω => lrStat c (A ω) (W ω) (b ω) R r := by
  have hAt : Measurable fun ω => (A ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt hW) hA)
  have he := gset_measurable_gmmCoef hA hW hb
  have hHi : Measurable fun ω => (R * ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
      measurable_const hQi) measurable_const)
  have hM : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose *
      (R * ((A ω).transpose * W ω * A ω)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_matMul (setup_measurable_matMul hQi measurable_const) hHi
  have hv : Measurable fun ω => mulVecE R (gmmCoef (A ω) (W ω) (b ω)) - r :=
    ((slutsky_continuous_mulVecE R).measurable.comp he).sub measurable_const
  have hrc : Measurable fun ω => rCoef (A ω) (W ω) (b ω) R r :=
    he.sub (setup_measurable_mulVecE.comp (hM.prodMk hv))
  have hJ : ∀ {d : Ω' → EuclideanSpace ℝ l}, Measurable d →
      Measurable fun ω => jStat c (A ω) (W ω) (b ω) (d ω) := fun {d} hd => by
    have hres : Measurable fun ω => b ω - mulVecE (A ω) (d ω) :=
      hb.sub (setup_measurable_mulVecE.comp (hA.prodMk hd))
    exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hres.prodMk (setup_measurable_mulVecE.comp (hW.prodMk hres))))
  exact (hJ hrc).sub (hJ he)

/-- Hayashi, **Proposition 3.8 (b)** (p. 222) for linear restrictions `Rδ = r`: under
Assumptions 3.1–3.5 with a consistent symmetric `Ŝ` and `R` of full row rank,
`LR − W →p 0` (indeed `LR = W` with probability approaching one). -/
theorem prop_3_8_b_linear {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) (R : Matrix q l ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) :
    TendstoInMeasure P (fun n ω => lrGMM y z x Shat R r n ω -
      waldLin R r (gmmEst y z x (fun n ω => (Shat n ω)⁻¹))
        (fun n ω => ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω)⁻¹) n ω) atTop 0 := by
  have hSpd := gset_smat_posDef h5
  have hGpd := gasy_QW_posDef hSpd.inv h.rank
  have hA := gset_plim_sxz h
  have hSi := cmt_plimMat_inv hS h5.S_nonsing
  have hb1 := review_3_4_5 hA hSi hGpd.det_pos.ne'
  have hHpd : (R * ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ *
      R.transpose).PosDef := by
    have := (theorem_A_4_1 _ R.transpose).2 hGpd.inv (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hH := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const (P := P) R)
    (cmt_plimMat_inv (gasy_plim_Q hA hSi) hGpd.det_pos.ne')) (gasy_plimMat_const (P := P)
      R.transpose)
  have hb2 := setup_prob_det_eq_zero hH hHpd.det_pos.ne'
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hb1.add hb2) (fun _ => zero_le) fun n =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
  apply hω
  rw [prop_3_8_c y z x Shat R r n ω (hSt n ω) hne.1 hne.2, sub_self]

/-- Hayashi, **Proposition 3.8 (a)** (p. 222) for linear restrictions: under the hypotheses of
`prop_3_8_b_linear` with measurable `Ŝ`, `LR →d χ²(#r)` under `H₀ : Rδ = r` (the same limit as
the Wald statistic). -/
theorem prop_3_8_a_linear [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω)
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (lrGMM y z x Shat R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hW := eq_3_5_16 h h5 hS hSm R hR r h0
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hW
    (prop_3_8_b_linear h h5 hS hSt R hR r) fun n => ?_
  exact (lrt_measurable (gset_measurable_sxz h.meas_x h.meas_z n)
    (setup_measurable_inv.comp (hSm n)) (setup_measurable_sxy h.meas_y h.meas_x n) _ R
    r).aemeasurable

/-- Hayashi, (3.7.3), p. 224: when the equation is just identified (`K = L`, e.g. the regression
model of Chapter 2 with `zᵢ = xᵢ`, whose efficient GMM estimator is OLS), `J(δ̂, Ŵ) = 0` and
`LR = J(δ̄, Ŵ)`. -/
theorem eq_3_7_3 (c : ℝ) (A W : Matrix k k ℝ) (hA : A.det ≠ 0) (hW : W.det ≠ 0)
    (b : EuclideanSpace ℝ k) (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) :
    lrStat c A W b R r = jStat c A W b (rCoef A W b R r) := by
  rw [lrStat, galg_just_identified_J c A W hA hW b, sub_zero]

omit [DecidableEq k] in
/-- `J` with regressors `x` evaluated at `Fd` is `J` with regressors `F'x` at `d`. -/
theorem lrt_jStat_comp {k₁ : Type*} [Fintype k₁] (c : ℝ) (Sxx : Matrix k k ℝ)
    (F : Matrix k k₁ ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ k₁) :
    jStat c Sxx W b (mulVecE F d) = jStat c (Sxx * F) W b d := by
  simp only [jStat, an_mulVecE_mulVecE]

/-- Hayashi, §3.7 (the variable addition test, (3.7.4)–(3.7.6), pp. 224–225): in the augmented
regression on all instruments `xᵢ` (`S_xz = S_xx` square and nonsingular) with the restriction
`Rγ = 0` describing `γ = Fδ` (the restricted equation has regressors `zᵢ = F'xᵢ`, the book's
`x_{i1}`, so its `S_xz = S_xxF`), the unrestricted `J` is `0` and the restricted minimum of `J`
is Hansen's `J` for the restricted equation: `LR = J(δ̂(Ŵ), Ŵ)` (and by Proposition 3.8(c) and
Review Question 3.6.4 these are also `W` and `C`). -/
theorem lrt_variable_addition {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (c : ℝ) (hc : 0 ≤ c)
    (Sxx : Matrix k k ℝ) (hSxx : Sxx.det ≠ 0) {W : Matrix k k ℝ} (hW : W.PosDef)
    (F : Matrix k k₁ ℝ) (R : Matrix q k ℝ) (hRF : R * F = 0)
    (hker : ∀ g, mulVecE R g = 0 → ∃ d, g = mulVecE F d)
    (hQ1 : ((Sxx * F).transpose * W * (Sxx * F)).det ≠ 0)
    (hH : (R * (Sxx.transpose * W * Sxx)⁻¹ * R.transpose).det ≠ 0) (b : EuclideanSpace ℝ k) :
    lrStat c Sxx W b R 0 = jStat c (Sxx * F) W b (gmmCoef (Sxx * F) W b) := by
  have hQ : (Sxx.transpose * W * Sxx).det ≠ 0 :=
    (gasy_QW_posDef hW (Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hSxx)))).det_pos.ne'
  rw [eq_3_7_3 c Sxx W hSxx hW.det_pos.ne' b R 0]
  obtain ⟨hR, -, hmin⟩ := exercise_3_8_a c hc Sxx hW.posSemidef b R 0 hQ hH
  apply le_antisymm
  · have hfeas : mulVecE R (mulVecE F (gmmCoef (Sxx * F) W b)) = 0 := by
      rw [an_mulVecE_mulVecE, hRF]
      simp [mulVecE]
    have := hmin _ hfeas
    rwa [lrt_jStat_comp] at this
  · obtain ⟨d₀, hd₀⟩ := hker _ hR
    rw [hd₀, lrt_jStat_comp]
    exact eq_3_4_8 hc _ hW.posSemidef hQ1 b d₀

omit [Fintype q] [DecidableEq q] in
/-- Hayashi, **Review Question 3.7.1** (p. 225): in the regression model (`zᵢ = xᵢ`,
`s_xy = X'y/n`, `S_xx = X'X/n`) with symmetric `Ŝ`, the distance at the restricted estimator is
`J(δ̄) = y'X(nŜ)⁻¹X'y − 2y'X(nŜ)⁻¹(X'X)δ̄ + δ̄'(X'X)(nŜ)⁻¹(X'X)δ̄`, which is `LR` because
`J(δ̂) = 0` (`eq_3_7_3`). -/
theorem review_3_7_1 {n : ℝ} (hn : n ≠ 0) (XtX : Matrix k k ℝ) (Xty : EuclideanSpace ℝ k)
    {S : Matrix k k ℝ} (hS : S.det ≠ 0) (hSt : S.transpose = S) (db : EuclideanSpace ℝ k) :
    jStat n (n⁻¹ • XtX) S⁻¹ (n⁻¹ • Xty) db =
      inner ℝ Xty (mulVecE (n • S)⁻¹ Xty) -
        2 * inner ℝ Xty (mulVecE (n • S)⁻¹ (mulVecE XtX db)) +
        inner ℝ (mulVecE XtX db) (mulVecE (n • S)⁻¹ (mulVecE XtX db)) := by
  have hM : (n • S)⁻¹ = n⁻¹ • S⁻¹ := by
    have := Matrix.inv_smul' S (Units.mk0 n hn) (isUnit_iff_ne_zero.2 hS)
    rw [Units.smul_def, Units.smul_def] at this
    simpa using this
  have hsm : ∀ (c : ℝ) (B : Matrix k k ℝ) (v : EuclideanSpace ℝ k),
      mulVecE (c • B) v = c • mulVecE B v := fun c B v => by
    ext i
    simp [mulVecE, Matrix.smul_mulVec]
  set M := (n • S)⁻¹
  have hMt : M.transpose = M := by
    rw [hM, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hSt]
  have hsym : ∀ v w : EuclideanSpace ℝ k, inner ℝ v (mulVecE M w) = inner ℝ w (mulVecE M v) :=
    fun v w => by rw [real_inner_comm, slutsky_inner_mulVecE, hMt]
  set u := Xty - mulVecE XtX db
  have e1 : n⁻¹ • Xty - mulVecE (n⁻¹ • XtX) db = n⁻¹ • u := by
    rw [hsm, ← smul_sub]
  have e2 : jStat n (n⁻¹ • XtX) S⁻¹ (n⁻¹ • Xty) db = inner ℝ u (mulVecE M u) := by
    rw [jStat, e1, hM, hsm, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [e2, trin_mulVecE_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    hsym (mulVecE XtX db) Xty]
  ring

omit [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] [DecidableEq l] mΩ in
/-- `Ŝ` of (3.5.10) is symmetric. -/
theorem lrt_sHat_symm (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (sHatG y z x δhat n ω).transpose = sHatG y z x δhat n ω := by
  ext a b
  simp only [sHatG, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

/-- Hayashi, **Review Question 3.7.2** (p. 225): forming `Ŝ` by (3.5.10) from the residuals of
any estimator `δ̃` that is consistent under the null (e.g. the restricted regression) gives a
consistent `Ŝ` (Proposition 3.4), so under Assumptions 3.1–3.6 `LR →d χ²(#r)`; since the same
`Ŝ` is used throughout, `LR = W` numerically (`prop_3_8_c`), and with the variable-addition
structure also `= C = J` (`lrt_variable_addition`, `review_3_6_4`). -/
theorem review_3_7_2 [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) {δt : ℕ → Ω → EuclideanSpace ℝ l}
    (hδm : ∀ n, Measurable (δt n)) (hδ : TendstoInMeasure P δt atTop (fun _ => δ))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (lrGMM y z x (sHatG y z x δt) R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  prop_3_8_a_linear h h5 (prop_3_4 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h36
    h5.g_sq hδ) (gestS_measurable h.meas_y h.meas_z h.meas_x hδm)
    (lrt_sHat_symm y z x δt) R hR r h0

end Hayashi.SingleEquationGMM
