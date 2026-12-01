/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.GMMAlgebra
import HAYLargeSampleTheory.OLSAsymptotics
import EMFMatrixAlgebra.Loewner

/-!
# Large-sample properties of the GMM estimator

Hayashi, *Econometrics* (2000), §3.5, pp. 208–212, with Review Questions 3.4.5 and 3.5.2–3.5.3
(pp. 208, 215).

Proved:
* **Proposition 3.1**: (a) consistency `δ̂(Ŵ) →p δ` under Assumptions 3.1–3.4 (`prop_3_1_a`);
  (b) asymptotic normality `√n(δ̂(Ŵ) − δ) →d N(0, Avar(δ̂(Ŵ)))` with the sandwich (3.5.1) under
  Assumptions 3.1–3.5 (`prop_3_1_b`), through (3.5.3) (`eq_3_5_3`); (c) the estimate (3.5.2) is
  consistent for any consistent `Ŝ` (`prop_3_1_c`). The weighting matrix is only required to be
  symmetric with `Σ_xz'WΣ_xz` nonsingular, which covers Definition 3.1 (`W` positive definite,
  `gasy_QW_posDef`) and the singular `W` of **Review Questions 3.4.5 and 3.5.2**
  (`review_3_4_5`, `review_3_5_2`);
* **Proposition 3.2**: `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` for residuals from any consistent estimator
  (`prop_3_2`, a corollary of Chapter 2's Review Question 2.3.5 with `zᵢ` as regressors, with
  (3.5.4)–(3.5.6) as `eq_3_5_5`, `eq_3_5_6`);
* **Review Question 3.5.3**: `√n δ̂(Ŵ₁) − √n δ̂(Ŵ₂) →p 0` when `Ŵ₁` and `Ŵ₂` have the same
  limit (`review_3_5_3`).

As in Chapter 2, the book's `δ̂(Ŵ) − δ = M̂ḡ` (3.4.11) holds only when `S_xz'ŴS_xz` is
nonsingular; the extra term `(M̂S_xz − I)δ` vanishes off an event whose probability tends to `0`
and is negligible even after multiplication by `√n`.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Probability limits of the matrices -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 92: `xₙ →p β`, `yₙ →p γ` give `xₙ − yₙ →p β − γ`. -/
theorem gasy_plim_sub {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω}
    {X Y : ℕ → Ω → E} {β γ : E} (hX : TendstoInMeasure P X atTop (fun _ => β))
    (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun _ => β - γ) :=
  theorem_6_6_pair (g := fun p : E × E => p.1 - p.2) hX hY
    (continuous_fst.sub continuous_snd).continuousAt

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Transposes of convergent random matrices converge. -/
theorem gasy_plimMat_transpose {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    (h : PlimMat P A A₀) :
    PlimMat P (fun n ω => (A n ω).transpose) A₀.transpose := fun i j => h j i

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- A constant random matrix converges to itself. -/
theorem gasy_plimMat_const {P : Measure Ω} (A : Matrix k l ℝ) :
    PlimMat P (fun (_ : ℕ) (_ : Ω) => A) A := fun _ _ =>
  modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- `S_xz'ŴS_xz →p Σ_xz'WΣ_xz`. -/
theorem gasy_plim_Q [Finite l] {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀) :
    PlimMat P (fun n ω => (A n ω).transpose * W n ω * A n ω) (A₀.transpose * W₀ * A₀) :=
  cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hA) hW) hA

omit [DecidableEq k] in
/-- `M̂ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵ →p M = (Σ_xz'WΣ_xz)⁻¹Σ_xz'W` when `Σ_xz'WΣ_xz` is nonsingular. -/
theorem gasy_plim_M {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    PlimMat P (fun n ω => ((A n ω).transpose * W n ω * A n ω)⁻¹ * (A n ω).transpose * W n ω)
      ((A₀.transpose * W₀ * A₀)⁻¹ * A₀.transpose * W₀) :=
  cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_inv (gasy_plim_Q hA hW) hQ)
    (gasy_plimMat_transpose hA)) hW

omit [DecidableEq k] in
/-- `M̂A − I = Q⁻¹Q − I` with `Q = A'WA`. -/
theorem gasy_M_mul_sub (A : Matrix k l ℝ) (W : Matrix k k ℝ) :
    (A.transpose * W * A)⁻¹ * A.transpose * W * A - 1 =
      (A.transpose * W * A)⁻¹ * (A.transpose * W * A) - 1 := by
  simp only [Matrix.mul_assoc]

omit [DecidableEq k] in
/-- Hayashi, Review Question 3.4.5 (p. 208) and the probability-one statement of p. 207: if
`S_xz →p Σ_xz`, `Ŵ →p W` and `Σ_xz'WΣ_xz` is nonsingular (`W` may be singular), then
`P(S_xz'ŴS_xz singular) → 0`: the GMM estimator (3.4.8) is well defined with probability
approaching one. -/
theorem review_3_4_5 {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    Tendsto (fun n => P {ω | ((A n ω).transpose * W n ω * A n ω).det = 0}) atTop (𝓝 0) :=
  setup_prob_det_eq_zero (gasy_plim_Q hA hW) hQ

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 206 and Definition 3.1: if `W` is positive definite and `Σ_xz` has full column
rank (Assumption 3.4), `Σ_xz'WΣ_xz` is positive definite, hence nonsingular. -/
theorem gasy_QW_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {A : Matrix k l ℝ}
    (hA : A.rank = Fintype.card l) : (A.transpose * W * A).PosDef :=
  (theorem_A_4_1 W A).2 hW hA

omit [DecidableEq k] in
/-- The negligible term: `c(n)·(M̂S_xz − I)δ →p 0` for any scalars `c(n)` (e.g. `√n`). -/
theorem gasy_plim_remainder {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hA : PlimMat P A A₀) (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) (c : ℕ → ℝ) (δ : EuclideanSpace ℝ l) :
    TendstoInMeasure P (fun n ω => c n • mulVecE (((A n ω).transpose * W n ω * A n ω)⁻¹ *
      (A n ω).transpose * W n ω * A n ω - 1) δ) atTop 0 := by
  have h := setup_plim_inv_mul_sub (gasy_plim_Q hA hW) hQ c δ
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [gasy_M_mul_sub]

/-! ### Proposition 3.1 -/

omit [DecidableEq k] in
/-- Hayashi, **Proposition 3.1 (a)** (p. 209): under Assumptions 3.1–3.4, if `Ŵ →p W` with
`Σ_xz'WΣ_xz` nonsingular (e.g. `W` positive definite, `gasy_QW_posDef`), then
`plim δ̂(Ŵ) = δ`. -/
theorem prop_3_1_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {What : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (gmmEst y z x What) atTop (fun _ => δ) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M (gset_plim_sxz h) hW hQ) (gset_plim_gbar h)
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW hQ (fun _ => 1) δ
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, galg_gmmEst_sub]
  · ext a
    simp [mulVecE]

omit [DecidableEq k] in
/-- With symmetric `W`, `MSM' = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` for `M = (Σ'WΣ)⁻¹Σ'W` (3.5.1). -/
theorem gasy_MSM (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (S : Matrix k k ℝ) :
    ((A.transpose * W * A)⁻¹ * A.transpose * W) * S *
      ((A.transpose * W * A)⁻¹ * A.transpose * W).transpose = sandwich A W S := by
  have hQt : (A.transpose * W * A).transpose = A.transpose * W * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hQt, sandwich]
  simp only [Matrix.mul_assoc]

omit mΩ [DecidableEq k] in
/-- Hayashi, (3.5.3), p. 210: `√n(δ̂(Ŵ) − δ) = M̂·√nḡ + √n(M̂S_xz − I)δ`, the last term being `0`
whenever `S_xz'ŴS_xz` is nonsingular. -/
theorem eq_3_5_3 {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (What : ℕ → Ω → Matrix k k ℝ) (δ : EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) :
    √(n : ℝ) • (gmmEst y z x What n ω - δ) =
      mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ * (sxz x z n ω).transpose *
        What n ω) (√(n : ℝ) • gbarG y z x δ n ω) +
      √(n : ℝ) • mulVecE (((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω * sxz x z n ω - 1) δ := by
  rw [galg_gmmEst_sub, smul_add, ols_mulVecE_smul]

/-- Hayashi, **Proposition 3.1 (b)** (p. 209): under Assumptions 3.1–3.5, if `Ŵ →p W` with
`W` symmetric and `Σ_xz'WΣ_xz` nonsingular (and each `Ŵ` measurable),
`√n(δ̂(Ŵ) − δ) →d N(0, Avar(δ̂(Ŵ)))`, `Avar(δ̂(Ŵ)) = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` (3.5.1). -/
theorem prop_3_1_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W (smatG P y z x δ))) := by
  have hclt := gset_clt h h5.mds h5.g_sq
  have hS := (gset_smat_posDef h5).posSemidef
  have hM := gasy_plim_M (gset_plim_sxz h) hW hQ
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((sxz x z n ω).transpose * What n ω *
      sxz x z n ω)⁻¹ * (sxz x z n ω).transpose * What n ω) (√(n : ℝ) • gbarG y z x δ n ω)) P :=
    fun n => by
    have hA := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
    have h1 : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ *
        (sxz x z n ω).transpose * What n ω :=
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)) hAt) (hWm n)
    have h2 : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact (setup_measurable_mulVecE.comp (h1.prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hM hmeas
  rw [gasy_MSM _ hWt] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) P :=
    fun n => (((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm n).sub
      measurable_const).const_smul (√(n : ℝ))).aemeasurable
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW hQ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, eq_3_5_3]
  abel

omit [DecidableEq k] in
/-- Hayashi, **Proposition 3.1 (c)** (p. 209): if `Ŝ →p S` and `Ŵ →p W` with
`Σ_xz'WΣ_xz` nonsingular, then under Assumption 3.2 (and 3.4, for `S_xz →p Σ_xz`)
`Avar(δ̂(Ŵ))^ = (S_xz'ŴS_xz)⁻¹S_xz'ŴŜŴS_xz(S_xz'ŴS_xz)⁻¹ →p Avar(δ̂(Ŵ))` (3.5.2). -/
theorem prop_3_1_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {What : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hW : PlimMat P What W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} {S : Matrix k k ℝ} (hS : PlimMat P Shat S) :
    PlimMat P (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P x z) W S) := by
  have hA := gset_plim_sxz h
  have hQi := cmt_plimMat_inv (gasy_plim_Q hA hW) hQ
  have hmid := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul
    (gasy_plimMat_transpose hA) hW) hS) hW) hA
  exact cmt_plimMat_mul (cmt_plimMat_mul hQi hmid) hQi

/-- Hayashi, **Review Question 3.5.2** (p. 215): all of Proposition 3.1 holds for a singular `W`
as long as `Σ_xz'WΣ_xz` is nonsingular (here with `W` symmetric): consistency, asymptotic
normality with (3.5.1) and consistency of (3.5.2). -/
theorem review_3_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    TendstoInMeasure P (gmmEst y z x What) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W (smatG P y z x δ))) ∧
    PlimMat P (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P x z) W (smatG P y z x δ)) :=
  ⟨prop_3_1_a h hW hQ, prop_3_1_b h h5 hWm hW hWt hQ, prop_3_1_c h hW hQ hS⟩

/-- Hayashi, **Review Question 3.5.3** (p. 215): if `Ŵ₁` and `Ŵ₂` converge to the same `W`
(so `Ŵ₁ − Ŵ₂ →p 0`) with `Σ_xz'WΣ_xz` nonsingular, then under Assumptions 3.1–3.5
`√n δ̂(Ŵ₁) − √n δ̂(Ŵ₂) →p 0` (Lemma 2.4(b) applied to `[M̂₁ − M̂₂]√nḡ`). -/
theorem review_3_5_3 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁ W₂ : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (hW₁ : PlimMat P W₁ W)
    (hW₂ : PlimMat P W₂ W) (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • gmmEst y z x W₁ n ω -
      √(n : ℝ) • gmmEst y z x W₂ n ω) atTop 0 := by
  have hclt := gset_clt h h5.mds h5.g_sq
  have hM₁ := gasy_plim_M (gset_plim_sxz h) hW₁ hQ
  have hM₂ := gasy_plim_M (gset_plim_sxz h) hW₂ hQ
  have hD : PlimMat P (fun n ω => (((sxz x z n ω).transpose * W₁ n ω * sxz x z n ω)⁻¹ *
      (sxz x z n ω).transpose * W₁ n ω) - (((sxz x z n ω).transpose * W₂ n ω * sxz x z n ω)⁻¹ *
      (sxz x z n ω).transpose * W₂ n ω)) 0 := fun i j => by
    have := gasy_plim_sub (hM₁ i j) (hM₂ i j)
    rw [sub_self] at this
    exact this
  have h1 := slutsky_isop_mulVecE hclt hD
  have h2 := gasy_plim_remainder (gset_plim_sxz h) hW₁ hQ (fun n => √(n : ℝ)) δ
  have h3 := gasy_plim_remainder (gset_plim_sxz h) hW₂ hQ (fun n => √(n : ℝ)) δ
  have h4 := cmt_plim_add (E := EuclideanSpace ℝ l) (β := 0) (γ := 0 - 0) h1
    (gasy_plim_sub (β := 0) (γ := 0) h2 h3)
  simp only [sub_self, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e1 := eq_3_5_3 (y := y) (z := z) (x := x) W₁ δ n ω
  have e2 := eq_3_5_3 (y := y) (z := z) (x := x) W₂ δ n ω
  rw [smul_sub] at e1 e2
  have e3 : √(n : ℝ) • gmmEst y z x W₁ n ω - √(n : ℝ) • gmmEst y z x W₂ n ω =
      (√(n : ℝ) • gmmEst y z x W₁ n ω - √(n : ℝ) • δ) -
        (√(n : ℝ) • gmmEst y z x W₂ n ω - √(n : ℝ) • δ) := by abel
  beta_reduce
  rw [e3, e1, e2, slutsky_mulVecE_sub]
  abel

end Hayashi.SingleEquationGMM
