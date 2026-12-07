import HAYSingleEquationGMM.LRTest
import HAYSingleEquationGMM.CTest
import HAYSingleEquationGMM.Identification
import EMFMatrixAlgebra.Partitioned
import HAYSingleEquationGMM.Homoskedasticity
import EMFMatrixAlgebra.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import HAYSingleEquationGMM.Instance
import HAYSingleEquationGMM.TwoSLS
import HAYLargeSampleTheory.Homoskedasticity
import HAYFiniteSampleOLS.CramerRao
import EMFSamplingDistributions.CondExpIndep
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear GMM in the single-equation format

Hayashi, *Econometrics* (2000), §4.3, p. 268 and Table 4.1, p. 270: "Propositions 3.1, 3.3,
and 3.5–3.8 are valid as stated for the multiple-equation model", because the
multiple-equation GMM estimator is the single-equation GMM formula `(S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy`
(3.4.8) with suitably defined `S_xz`, `s_xy` and `ḡ`. This module makes that observation
precise. A *linear GMM structure* (`LinGMM`) consists of random sample moments
`A = S_xz` (`K × L`), `b = s_xy` and `ḡ` with the sampling identity `s_xy = S_xzδ + ḡ` (3.4.9),
`S_xz →p Σ_xz` of full column rank, `ḡ →p 0` and `√n ḡ →d N(0, S)` with `S` positive definite:
exactly the three "key observations" of p. 209 that the proofs of Chapter 3 use. Chapter 3's
data model is one instance; the multiple-equation model with separate coefficients (block
diagonal `S_xz`, §4.2) and with common coefficients (stacked `S_xz`, §4.6) are others (`Setup`).

Proved for every linear GMM structure, from the abstract lemmas of Chapter 3
(`HAYSingleEquationGMM`):
* Proposition 3.1: consistency, asymptotic normality with the sandwich (3.5.1) and consistency
  of its estimate (3.5.2) (`lgmm_consistent`, `lgmm_normal`, `lgmm_avar`);
* Review Question 3.5.3: weighting matrices with the same limit give asymptotically equivalent
  estimators (`lgmm_equiv`);
* Proposition 3.3: the robust `t`, linear Wald and nonlinear Wald tests (`lgmm_t`, `lgmm_wald`,
  `lgmm_wald_nl`);
* efficient GMM (3.5.13)–(3.5.16) (`lgmm_eff`, `lgmm_eff_avar`, `lgmm_eff_t`, `lgmm_eff_wald`);
* Proposition 3.6: Hansen's `J →d χ²(K − L)`, also with two different estimates of `S`
  (Review Question 3.6.1) (`lgmm_jtest`, `lgmm_jtest_two`);
* Proposition 3.7: `C = J − J₁ →d χ²(K − K₁)` for a subset `F'ḡ` of the orthogonality
  conditions (`lgmm_ctest`), through the sub-structure `lgmm_sub`;
* Proposition 3.8 for linear restrictions: `LR = W` numerically and `LR →d χ²(#r)`
  (`lgmm_lr_eq_wald`, `lgmm_lr_sub_wald`, `lgmm_lr`);
* the asymptotic bias under misspecification, Hayashi (4.4.4), p. 274: if `ḡ →p g₀ ≠ 0` then
  `δ̂ →p δ + (Σ'WΣ)⁻¹Σ'Wg₀` (`lgmm_bias`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM
open Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

omit [DecidableEq l] in
variable (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → Matrix k l ℝ)
  (b g : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (A₀ : Matrix k l ℝ)
  (S : Matrix k k ℝ) in
/-- Hayashi, §4.3 and Table 4.1 (pp. 268–270): a *linear GMM structure* in the single-equation
format. `A n = S_xz`, `b n = s_xy` and `g n = ḡ` are measurable random moments with
`s_xy = S_xzδ + ḡ` ((3.4.9), (4.2.4)); `S_xz →p Σ_xz = A₀` of full column rank (Assumptions
3.4/4.4/4.4'); `ḡ →p 0` (orthogonality conditions); `√n ḡ →d N(0, S)` with `S` positive
definite (Assumptions 3.5/4.5 and the ergodic stationary m.d.s. CLT). -/
structure LinGMM : Prop where
  /-- `S_xz` is measurable. -/
  meas_A : ∀ n, Measurable (A n)
  /-- `ḡ` is measurable. -/
  meas_g : ∀ n, Measurable (g n)
  /-- The sampling identity `s_xy = S_xzδ + ḡ`. -/
  sampling : ∀ n ω, b n ω = mulVecE (A n ω) δ + g n ω
  /-- `S_xz →p Σ_xz`. -/
  plim_A : PlimMat P A A₀
  /-- `ḡ →p 0`. -/
  plim_g : TendstoInMeasure P g atTop (fun _ => 0)
  /-- `√n ḡ →d N(0, S)`. -/
  clt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • g n ω) atTop id (fun _ => P)
    (multivariateGaussian 0 S)
  /-- `S` is positive definite. -/
  S_posDef : S.PosDef
  /-- `Σ_xz` has full column rank. -/
  rank : A₀.rank = Fintype.card l

/-- Hayashi, (3.4.8) and (4.2.3), p. 266: the GMM estimator `δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy`
of a linear GMM structure. -/
noncomputable def lgmmEst (A : ℕ → Ω → Matrix k l ℝ) (W : ℕ → Ω → Matrix k k ℝ)
    (b : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  gmmCoef (A n ω) (W n ω) (b n ω)

/-- Hayashi, Proposition 3.6 and Table 4.1, p. 270: `J(δ̂(S̃⁻¹), Ŝ⁻¹) = n·gₙ(δ̂)'Ŝ⁻¹gₙ(δ̂)`,
`gₙ(δ̃) = s_xy − S_xzδ̃`; with `S̃ = Ŝ` it is Hansen's `J` statistic. -/
noncomputable def lgmmJ (A : ℕ → Ω → Matrix k l ℝ) (Stil Shat : ℕ → Ω → Matrix k k ℝ)
    (b : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  jStat n (A n ω) (Shat n ω)⁻¹ (b n ω) (lgmmEst A (fun n ω => (Stil n ω)⁻¹) b n ω)

/-- The matrix `N̂ = B̃'Ŝ⁻¹B̃` with `B̃ = I − S_xz(S_xz'S̃⁻¹S_xz)⁻¹S_xz'S̃⁻¹`, so that
`J = (√nḡ)'N̂(√nḡ)` (Analytical Exercise 3.5). -/
noncomputable def lgmmN (A : ℕ → Ω → Matrix k l ℝ) (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ)
    (ω : Ω) : Matrix k k ℝ :=
  (bMat (A n ω) (Stil n ω)⁻¹).transpose * (Shat n ω)⁻¹ * bMat (A n ω) (Stil n ω)⁻¹

/-! ### Measurability -/

omit [DecidableEq l] in
/-- `s_xy` is measurable in a linear GMM structure. -/
theorem lgmm_measurable_b {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) (n : ℕ) : Measurable (b n) := by
  have e : b n = fun ω => mulVecE (A n ω) δ + g n ω := funext fun ω => h.sampling n ω
  rw [e]
  exact (setup_measurable_mulVecE.comp ((h.meas_A n).prodMk measurable_const)).add (h.meas_g n)

/-- The GMM estimator is measurable when `Ŵ` is. -/
theorem lgmm_measurable_est {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {W : ℕ → Ω → Matrix k k ℝ}
    (hWm : ∀ n, Measurable (W n)) (n : ℕ) : Measurable (lgmmEst A W b n) :=
  gset_measurable_gmmCoef (h.meas_A n) (hWm n) (lgmm_measurable_b h n)

omit [DecidableEq k] [DecidableEq l] in
/-- The transpose of a measurable random matrix is measurable. -/
theorem lgmm_measurable_transpose {m p : Type*} {A : Ω → Matrix m p ℝ} (hA : Measurable A) :
    Measurable fun ω => (A ω).transpose :=
  Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix

omit [DecidableEq k] in
/-- The estimated sandwich (3.5.2) is measurable. -/
theorem lgmm_measurable_sandwich {A : Ω → Matrix k l ℝ} {W S : Ω → Matrix k k ℝ}
    (hA : Measurable A) (hW : Measurable W) (hS : Measurable S) :
    Measurable fun ω => sandwich (A ω) (W ω) (S ω) := by
  have hAt := lgmm_measurable_transpose hA
  have hQi : Measurable fun ω => ((A ω).transpose * W ω * A ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt hW) hA)
  have hmid : Measurable fun ω => (A ω).transpose * W ω * S ω * W ω * A ω :=
    setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul
      (setup_measurable_matMul hAt hW) hS) hW) hA
  exact setup_measurable_matMul (setup_measurable_matMul hQi hmid) hQi

/-- `(S_xz'Ŝ⁻¹S_xz)⁻¹` is measurable. -/
theorem lgmm_measurable_effAvar {A : Ω → Matrix k l ℝ} {S : Ω → Matrix k k ℝ}
    (hA : Measurable A) (hS : Measurable S) :
    Measurable fun ω => ((A ω).transpose * (S ω)⁻¹ * A ω)⁻¹ :=
  setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
    (lgmm_measurable_transpose hA) (setup_measurable_inv.comp hS)) hA)

/-! ### Proposition 3.1 -/

/-- Hayashi, **Proposition 3.1 (a)** (p. 209) for a linear GMM structure (§4.3, p. 268): if
`Ŵ →p W` with `Σ_xz'WΣ_xz` nonsingular, `δ̂(Ŵ) →p δ`. -/
theorem lgmm_consistent {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {W : ℕ → Ω → Matrix k k ℝ}
    {W₀ : Matrix k k ℝ} (hW : PlimMat P W W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    TendstoInMeasure P (lgmmEst A W b) atTop (fun _ => δ) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M h.plim_A hW hQ) h.plim_g
  have h2 := gasy_plim_remainder h.plim_A hW hQ (fun _ => 1) δ
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, lgmmEst, h.sampling n ω, galg_coef_sub]
  · ext a
    simp [mulVecE]

/-- Hayashi, **Proposition 3.1 (b)** (p. 209) for a linear GMM structure: if `Ŵ →p W` with `W`
symmetric and `Σ_xz'WΣ_xz` nonsingular (and `Ŵ` measurable),
`√n(δ̂(Ŵ) − δ) →d N(0, (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹)` (3.5.1). -/
theorem lgmm_normal {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {W : ℕ → Ω → Matrix k k ℝ}
    (hWm : ∀ n, Measurable (W n)) {W₀ : Matrix k k ℝ} (hW : PlimMat P W W₀)
    (hWt : W₀.transpose = W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (lgmmEst A W b n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich A₀ W₀ S)) := by
  have hM := gasy_plim_M h.plim_A hW hQ
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((A n ω).transpose * W n ω *
      A n ω)⁻¹ * (A n ω).transpose * W n ω) (√(n : ℝ) • g n ω)) P := fun n => by
    have hAt := lgmm_measurable_transpose (h.meas_A n)
    have h1 : Measurable fun ω => ((A n ω).transpose * W n ω * A n ω)⁻¹ * (A n ω).transpose *
        W n ω :=
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) (h.meas_A n))) hAt)
        (hWm n)
    exact (setup_measurable_mulVecE.comp (h1.prodMk ((h.meas_g n).const_smul
      (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian h.S_posDef.posSemidef h.clt hM hmeas
  rw [gasy_MSM _ hWt] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (lgmmEst A W b n ω - δ)) P :=
    fun n => (((lgmm_measurable_est h hWm n).sub measurable_const).const_smul
      (√(n : ℝ))).aemeasurable
  have h2 := gasy_plim_remainder h.plim_A hW hQ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, lgmmEst, h.sampling n ω, galg_coef_sub, smul_add, ols_mulVecE_smul]
  abel

omit [DecidableEq k] in
/-- Hayashi, **Proposition 3.1 (c)** (p. 209) for a linear GMM structure: with `Ŝ →p S` and
`Ŵ →p W` (`Σ'WΣ` nonsingular), the estimate (3.5.2) converges to the sandwich (3.5.1). -/
theorem lgmm_avar {P : Measure Ω} {A : ℕ → Ω → Matrix k l ℝ} {A₀ : Matrix k l ℝ}
    (hA : PlimMat P A A₀) {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ}
    (hW : PlimMat P W W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} {S : Matrix k k ℝ} (hS : PlimMat P Shat S) :
    PlimMat P (fun n ω => sandwich (A n ω) (W n ω) (Shat n ω)) (sandwich A₀ W₀ S) := by
  have hQi := cmt_plimMat_inv (gasy_plim_Q hA hW) hQ
  have hmid := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul
    (gasy_plimMat_transpose hA) hW) hS) hW) hA
  exact cmt_plimMat_mul (cmt_plimMat_mul hQi hmid) hQi

/-- Hayashi, **Review Question 3.5.3** (p. 215) for a linear GMM structure, used for (4.4.4)
(p. 273): if `Ŵ₁` and `Ŵ₂` have the same limit `W` (`Σ'WΣ` nonsingular),
`√n δ̂(Ŵ₁) − √n δ̂(Ŵ₂) →p 0`. -/
theorem lgmm_equiv {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {W₁ W₂ : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hW₁ : PlimMat P W₁ W) (hW₂ : PlimMat P W₂ W)
    (hQ : (A₀.transpose * W * A₀).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • lgmmEst A W₁ b n ω -
      √(n : ℝ) • lgmmEst A W₂ b n ω) atTop 0 := by
  have hM₁ := gasy_plim_M h.plim_A hW₁ hQ
  have hM₂ := gasy_plim_M h.plim_A hW₂ hQ
  have hD : PlimMat P (fun n ω => (((A n ω).transpose * W₁ n ω * A n ω)⁻¹ *
      (A n ω).transpose * W₁ n ω) - (((A n ω).transpose * W₂ n ω * A n ω)⁻¹ *
      (A n ω).transpose * W₂ n ω)) 0 := fun i j => by
    have := gasy_plim_sub (hM₁ i j) (hM₂ i j)
    rw [sub_self] at this
    exact this
  have h1 := slutsky_isop_mulVecE h.clt hD
  have h2 := gasy_plim_remainder h.plim_A hW₁ hQ (fun n => √(n : ℝ)) δ
  have h3 := gasy_plim_remainder h.plim_A hW₂ hQ (fun n => √(n : ℝ)) δ
  have h4 := cmt_plim_add (E := EuclideanSpace ℝ l) (β := 0) (γ := 0 - 0) h1
    (gasy_plim_sub (β := 0) (γ := 0) h2 h3)
  simp only [sub_self, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e1 := galg_coef_sub (A n ω) (W₁ n ω) δ (g n ω)
  have e2 := galg_coef_sub (A n ω) (W₂ n ω) δ (g n ω)
  have e3 : √(n : ℝ) • lgmmEst A W₁ b n ω - √(n : ℝ) • lgmmEst A W₂ b n ω =
      √(n : ℝ) • (lgmmEst A W₁ b n ω - δ) - √(n : ℝ) • (lgmmEst A W₂ b n ω - δ) := by
    rw [smul_sub, smul_sub]
    abel
  beta_reduce
  rw [e3]
  simp only [lgmmEst, h.sampling n ω]
  rw [e1, e2]
  simp only [smul_add, ols_mulVecE_smul, slutsky_mulVecE_sub]
  module

/-! ### Proposition 3.3 -/

/-- Hayashi, **Proposition 3.3 (a)** (p. 211) for a linear GMM structure: under `H₀ : δⱼ = δ̄ⱼ`
the robust `t`-ratio with the estimated sandwich is asymptotically `N(0, 1)`. -/
theorem lgmm_t {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {W : ℕ → Ω → Matrix k k ℝ}
    (hWm : ∀ n, Measurable (W n)) {W₀ : Matrix k k ℝ} (hW : PlimMat P W W₀)
    (hWt : W₀.transpose = W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    (j : l) :
    TendstoInDistribution (tStat (lgmmEst A W b) (fun n ω => sandwich (A n ω) (W n ω)
      (Shat n ω)) j (δ j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  gtest_t (gtest_sandwich_posDef A₀ hWt hQ h.S_posDef) (lgmm_normal h hWm hW hWt hQ)
    (lgmm_avar h.plim_A hW hQ hS)
    (fun n => lgmm_measurable_sandwich (h.meas_A n) (hWm n) (hSm n)) j

/-- Hayashi, **Proposition 3.3 (b)** (p. 211) for a linear GMM structure: under `H₀ : Rδ = r`
(`R` of full row rank) the Wald statistic with the estimated sandwich is asymptotically
`χ²(#r)`; for the multiple-equation model this tests cross-equation restrictions (p. 268). -/
theorem lgmm_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {W : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (W n)) {W₀ : Matrix k k ℝ}
    (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (lgmmEst A W b) (fun n ω => sandwich (A n ω) (W n ω)
      (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  gtest_wald (lgmm_measurable_est h hWm) (gtest_sandwich_posDef A₀ hWt hQ h.S_posDef)
    (lgmm_normal h hWm hW hWt hQ) (lgmm_avar h.plim_A hW hQ hS)
    (fun n => lgmm_measurable_sandwich (h.meas_A n) (hWm n) (hSm n)) R hR r h0

/-- Hayashi, **Proposition 3.3 (c)** (p. 211) for a linear GMM structure: the nonlinear Wald
statistic for `H₀ : a(δ) = 0` (`a` differentiable with derivative `A(δ)` of full row rank,
`A(·)` continuous at `δ`) is asymptotically `χ²(#a)`. -/
theorem lgmm_wald_nl {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {W : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (W n)) {W₀ : Matrix k k ℝ}
    (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ l → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G δ)
    {Da : EuclideanSpace ℝ l → Matrix q l ℝ} (hDm : Measurable Da)
    (hDc : ∀ i j, ContinuousAt (fun z => Da z i j) δ)
    (hDG : ∀ v, G v = mulVecE (Da δ) v) (hrank : (Da δ).rank = Fintype.card q) (h0 : a δ = 0) :
    TendstoInDistribution (waldNLin a Da (lgmmEst A W b) (fun n ω => sandwich (A n ω) (W n ω)
      (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  gtest_wald_nl (lgmm_measurable_est h hWm) (lgmm_consistent h hW hQ)
    (gtest_sandwich_posDef A₀ hWt hQ h.S_posDef) (lgmm_normal h hWm hW hWt hQ)
    (lgmm_avar h.plim_A hW hQ hS)
    (fun n => lgmm_measurable_sandwich (h.meas_A n) (hWm n) (hSm n)) ham ha hDm hDc hDG
    hrank h0

/-! ### Efficient GMM -/

omit [DecidableEq l] in
/-- `S` is symmetric in a linear GMM structure. -/
theorem lgmm_S_transpose {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) : S.transpose = S :=
  (loewner_isHermitian_iff S).1 h.S_posDef.isHermitian

omit [DecidableEq l] in
/-- `Σ_xz'S⁻¹Σ_xz` is positive definite in a linear GMM structure. -/
theorem lgmm_G_posDef {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) : (A₀.transpose * S⁻¹ * A₀).PosDef :=
  gasy_QW_posDef h.S_posDef.inv h.rank

/-- Hayashi, (3.5.13) and (4.3.3), p. 271, for a linear GMM structure: with a consistent
(measurable) `Ŝ`, the efficient GMM estimator `δ̂(Ŝ⁻¹)` is consistent and
`√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem lgmm_eff {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInMeasure P (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 (A₀.transpose * S⁻¹ * A₀)⁻¹) := by
  have hSd := h.S_posDef.det_pos.ne'
  have hinv := cmt_plimMat_inv hS hSd
  have hG := (lgmm_G_posDef h).det_pos.ne'
  have hSt : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, lgmm_S_transpose h]
  have hb := lgmm_normal h (fun n => setup_measurable_inv.comp (hSm n)) hinv hSt hG
  rw [gEff_sandwich_inv _ hSd hG] at hb
  exact ⟨lgmm_consistent h hinv hG, hb⟩

/-- Hayashi, (3.5.14) and (4.3.4), p. 271, for a linear GMM structure: the estimated sandwich
with `Ŵ = Ŝ⁻¹` is `(S_xz'Ŝ⁻¹S_xz)⁻¹` when `Ŝ` and `S_xz'Ŝ⁻¹S_xz` are nonsingular, and it
converges to `(Σ_xz'S⁻¹Σ_xz)⁻¹`. -/
theorem lgmm_eff_avar {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat S) :
    (∀ n ω, (Shat n ω).det ≠ 0 → ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω).det ≠ 0 →
      sandwich (A n ω) (Shat n ω)⁻¹ (Shat n ω) =
        ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹) ∧
    PlimMat P (fun n ω => ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹)
      (A₀.transpose * S⁻¹ * A₀)⁻¹ :=
  ⟨fun _ _ h1 h2 => gEff_sandwich_inv _ h1 h2, cmt_plimMat_inv (gasy_plim_Q h.plim_A
    (cmt_plimMat_inv hS h.S_posDef.det_pos.ne')) (lgmm_G_posDef h).det_pos.ne'⟩

/-- Hayashi, (3.5.15), p. 213, for a linear GMM structure: the efficient GMM `t`-ratio with
`Avar̂ = (S_xz'Ŝ⁻¹S_xz)⁻¹` is asymptotically `N(0, 1)` under `H₀ : δⱼ = δ̄ⱼ`. -/
theorem lgmm_eff_t {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution (tStat (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b)
      (fun n ω => ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹) j (δ j))
      atTop id (fun _ => P) (gaussianReal 0 1) :=
  gtest_t (lgmm_G_posDef h).inv (lgmm_eff h hS hSm).2 (lgmm_eff_avar h hS).2
    (fun n => lgmm_measurable_effAvar (h.meas_A n) (hSm n)) j

/-- Hayashi, (3.5.16), p. 213, for a linear GMM structure: the efficient GMM Wald statistic for
`H₀ : Rδ = r` is asymptotically `χ²(#r)`. -/
theorem lgmm_eff_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b)
      (fun n ω => ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹)) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) :=
  gtest_wald (lgmm_measurable_est h (fun n => setup_measurable_inv.comp (hSm n)))
    (lgmm_G_posDef h).inv (lgmm_eff h hS hSm).2 (lgmm_eff_avar h hS).2
    (fun n => lgmm_measurable_effAvar (h.meas_A n) (hSm n)) R hR r h0

/-! ### Proposition 3.6 -/

/-- Analytical Exercise 3.5(a) for a linear GMM structure: when `S_xz'S̃⁻¹S_xz` is nonsingular,
`J(δ̂(S̃⁻¹), Ŝ⁻¹) = (√nḡ)'N̂(√nḡ)`. -/
theorem lgmm_J_eq {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ)
    (ω : Ω) (hQ : ((A n ω).transpose * (Stil n ω)⁻¹ * A n ω).det ≠ 0) :
    lgmmJ A Stil Shat b n ω =
      inner ℝ (√(n : ℝ) • g n ω) (mulVecE (lgmmN A Stil Shat n ω) (√(n : ℝ) • g n ω)) := by
  rw [lgmmJ, jStat, lgmmEst, h.sampling n ω, jtest_resid _ _ hQ, jtest_quad, lgmmN]

/-- The core of Proposition 3.6 for a linear GMM structure: with `S̃, Ŝ →p S`,
`J − (√nḡ)'N̂(√nḡ) →p 0`, `N̂ →p B'S⁻¹B`, and `N̂` and `J` are measurable. -/
theorem lgmm_J_approx {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S) {Stil Shat : ℕ → Ω → Matrix k k ℝ}
    (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInMeasure P (fun n ω => lgmmJ A Stil Shat b n ω - inner ℝ
      (√(n : ℝ) • g n ω) (mulVecE (lgmmN A Stil Shat n ω) (√(n : ℝ) • g n ω))) atTop 0 ∧
    PlimMat P (lgmmN A Stil Shat) ((bMat A₀ S⁻¹).transpose * S⁻¹ * bMat A₀ S⁻¹) ∧
    (∀ n, Measurable (lgmmN A Stil Shat n)) ∧ (∀ n, Measurable (lgmmJ A Stil Shat b n)) := by
  have hSd := h.S_posDef.det_pos.ne'
  have hG := (lgmm_G_posDef h).det_pos.ne'
  have hA := h.plim_A
  have hSi := cmt_plimMat_inv hS hSd
  have hSti := cmt_plimMat_inv hSt hSd
  have hB : PlimMat P (fun n ω => bMat (A n ω) (Stil n ω)⁻¹) (bMat A₀ S⁻¹) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hA
      (cmt_plimMat_inv (gasy_plim_Q hA hSti) hG)) (gasy_plimMat_transpose hA)) hSti
    intro i j
    exact gasy_plim_sub ((gasy_plimMat_const (P := P) (1 : Matrix k k ℝ)) i j) (h1 i j)
  have hN := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hB) hSi) hB
  have hNm : ∀ n, Measurable (lgmmN A Stil Shat n) := fun n => by
    have hAm := h.meas_A n
    have hAt := lgmm_measurable_transpose hAm
    have hWi : Measurable fun ω => (Stil n ω)⁻¹ := setup_measurable_inv.comp (hStm n)
    have hPm : Measurable fun ω => A n ω * ((A n ω).transpose * (Stil n ω)⁻¹ *
        A n ω)⁻¹ * (A n ω).transpose * (Stil n ω)⁻¹ :=
      setup_measurable_matMul (setup_measurable_matMul
        (setup_measurable_matMul hAm (setup_measurable_inv.comp (setup_measurable_matMul
          (setup_measurable_matMul hAt hWi) hAm))) hAt) hWi
    have hBm : Measurable fun ω => bMat (A n ω) (Stil n ω)⁻¹ :=
      Measurable.of_eval_matrix _ fun i j => measurable_const.sub hPm.eval_matrix
    exact setup_measurable_matMul (setup_measurable_matMul
      (lgmm_measurable_transpose hBm) (setup_measurable_inv.comp (hSm n))) hBm
  have hJm : ∀ n, Measurable (lgmmJ A Stil Shat b n) := fun n => by
    have hd := lgmm_measurable_est h (fun n => setup_measurable_inv.comp (hStm n)) n
    have hres : Measurable fun ω => b n ω - mulVecE (A n ω)
        (lgmmEst A (fun n ω => (Stil n ω)⁻¹) b n ω) :=
      (lgmm_measurable_b h n).sub (setup_measurable_mulVecE.comp ((h.meas_A n).prodMk hd))
    exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hres.prodMk (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
        (hSm n)).prodMk hres))))
  refine ⟨?_, hN, hNm, hJm⟩
  have hbad := review_3_4_5 hA hSti hG
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
  change ((A n ω).transpose * (Stil n ω)⁻¹ * A n ω).det = 0
  by_contra hne
  apply hω
  rw [lgmm_J_eq h Stil Shat n ω hne, sub_self]

/-- Hayashi, **Proposition 3.6** in the generality of **Review Question 3.6.1** (pp. 217, 221),
for a linear GMM structure with `K > L`: for any two consistent (measurable) estimates `S̃`, `Ŝ`
of `S`, `J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem lgmm_jtest_two [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (lgmmJ A Stil Shat b) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  obtain ⟨happ, hN, hNm, hJm⟩ := lgmm_J_approx h hSt hS hSm hStm
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • g n ω)
      (mulVecE (lgmmN A Stil Shat n ω) (√(n : ℝ) • g n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • g n ω := (h.meas_g n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNm n).prodMk hv)))).aemeasurable
  have h1 := slutsky_quadForm h.clt hN hqm
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 (jtest_law h.S_posDef h.rank hKL)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 happ
    fun n => (hJm n).aemeasurable

/-- Hayashi, **Proposition 3.6** (Hansen's test of overidentifying restrictions, p. 217) for a
linear GMM structure with `K > L`; for the multiple-equation model the degrees of freedom are
`Σₘ Kₘ − Σₘ Lₘ` (p. 268): `J(δ̂(Ŝ⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem lgmm_jtest [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (lgmmJ A Shat Shat b) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) :=
  lgmm_jtest_two hKL h hS hS hSm hSm

/-! ### Proposition 3.7 -/

omit [DecidableEq l] in
/-- Hayashi, (3.6.3)–(3.6.6), p. 218, for a linear GMM structure: the orthogonality conditions
`F'g` (`F : K × K₁` of full column rank, with `F'Σ_xz` of full column rank) form a linear GMM
structure with moments `F'S_xz`, `F's_xy`, `F'ḡ` and `S₁₁ = F'SF`. -/
theorem lgmm_sub {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ}
    (h : LinGMM P A b g δ A₀ S) (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * A₀).rank = Fintype.card l) :
    LinGMM P (fun n ω => F.transpose * A n ω) (fun n ω => mulVecE F.transpose (b n ω))
      (fun n ω => mulVecE F.transpose (g n ω)) δ (F.transpose * A₀)
      (F.transpose * S * F) := by
  have hc := h.clt.continuous_comp (slutsky_continuous_mulVecE F.transpose)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE F.transpose).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE F.transpose h.S_posDef.posSemidef⟩
  rw [Matrix.transpose_transpose] at hc'
  refine ⟨fun n => setup_measurable_matMul measurable_const (h.meas_A n),
    fun n => (slutsky_continuous_mulVecE F.transpose).measurable.comp (h.meas_g n),
    fun n ω => ?_, cmt_plimMat_mul (gasy_plimMat_const F.transpose) h.plim_A, ?_, ?_,
    (theorem_A_4_1 S F).2 h.S_posDef hF, h1⟩
  · rw [h.sampling n ω, trin_mulVecE_add, an_mulVecE_mulVecE]
  · have := theorem_6_6 h.plim_g (slutsky_continuous_mulVecE F.transpose).continuousAt
    simpa [mulVecE] using this
  · refine hc'.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp [Function.comp_apply, ols_mulVecE_smul]

/-- Hayashi, (3.6.10), p. 220, for a linear GMM structure: `C = J − J₁`, with `J₁` computed from
the orthogonality conditions `F'ḡ` and an estimate `Ŝ₁₁` of `S₁₁`. -/
noncomputable def lgmmC {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (A : ℕ → Ω → Matrix k l ℝ)
    (F : Matrix k k₁ ℝ) (Shat : ℕ → Ω → Matrix k k ℝ) (S11 : ℕ → Ω → Matrix k₁ k₁ ℝ)
    (b : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  lgmmJ A Shat Shat b n ω - lgmmJ (fun n ω => F.transpose * A n ω) S11 S11
    (fun n ω => mulVecE F.transpose (b n ω)) n ω

/-- Hayashi, **Proposition 3.7** (p. 220) for a linear GMM structure: for a subset `F'ḡ`
(`F` of full column rank `K₁ < K`, `F'Σ_xz` of full column rank) and consistent measurable
`Ŝ`, `Ŝ₁₁`, `C = J − J₁ →d χ²(K − K₁)`; for the multiple-equation model `K − K₁` is the total
number of suspect instruments from different equations (p. 268). -/
theorem lgmm_ctest {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * A₀).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ} (hS11 : PlimMat P S11 (F.transpose * S * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (lgmmC A F Shat S11 b) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  have h₁ := lgmm_sub h F hF h1
  have hS₁pd := h₁.S_posDef
  obtain ⟨happ, hN, hNm, hJm⟩ := lgmm_J_approx h hS hS hSm hSm
  obtain ⟨happ₁, hN₁, hNm₁, hJm₁⟩ := lgmm_J_approx h₁ hS11 hS11 hS11m hS11m
  set Nh : ℕ → Ω → Matrix k k ℝ := fun n ω =>
    lgmmN A Shat Shat n ω - F * lgmmN (fun n ω => F.transpose * A n ω) S11 S11 n ω *
      F.transpose
  have hNh : PlimMat P Nh ((bMat A₀ S⁻¹).transpose * S⁻¹ * bMat A₀ S⁻¹ -
      F * ((bMat (F.transpose * A₀) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * A₀) (F.transpose * S * F)⁻¹) *
        F.transpose) := fun i j =>
    gasy_plim_sub (hN i j) ((cmt_plimMat_mul (cmt_plimMat_mul
      (gasy_plimMat_const (P := P) F) hN₁) (gasy_plimMat_const (P := P) F.transpose)) i j)
  have hNhm : ∀ n, Measurable (Nh n) := fun n =>
    Measurable.of_eval_matrix _ fun i j => (hNm n).eval_matrix.sub
      (setup_measurable_matMul (setup_measurable_matMul measurable_const (hNm₁ n))
        measurable_const).eval_matrix
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • g n ω)
      (mulVecE (Nh n ω) (√(n : ℝ) • g n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • g n ω := (h.meas_g n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNhm n).prodMk hv)))).aemeasurable
  have hq := slutsky_quadForm h.clt hNh hqm
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C h.S_posDef
  have hS1d : (F.transpose * S * F).det ≠ 0 := hS₁pd.det_pos.ne'
  obtain ⟨C₁, hC₁, hCC₁⟩ := gEff_exists_C hS₁pd
  have hAA : ((C₀ * A₀).transpose * (C₀ * A₀)).det ≠ 0 := by
    have e : (C₀ * A₀).transpose * (C₀ * A₀) = A₀.transpose * S⁻¹ * A₀ := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rw [e]
    exact (lgmm_G_posDef h).det_pos.ne'
  have hAA₁ : ((C₁ * (F.transpose * A₀)).transpose * (C₁ * (F.transpose * A₀))).det ≠ 0 := by
    have e : (C₁ * (F.transpose * A₀)).transpose * (C₁ * (F.transpose * A₀)) =
        (F.transpose * A₀).transpose * (F.transpose * S * F)⁻¹ * (F.transpose * A₀) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [e]
    exact (lgmm_G_posDef h₁).det_pos.ne'
  obtain ⟨-, -, -, -, hMDt, hMDi, hrk, -⟩ :=
    ctest_algebra h.S_posDef.det_pos.ne' hC₀ hCC hC₁ hS1d hCC₁ A₀ hAA hAA₁
  have hrk' : (annMat (C₀ * A₀) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * A₀)))).rank =
      Fintype.card k - Fintype.card k₁ := by
    have : ((annMat (C₀ * A₀) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * A₀)))).rank : ℝ) =
        ((Fintype.card k - Fintype.card k₁ : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hK.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law h.S_posDef hC₀ hCC hMDt hMDi (by rw [hrk']; omega)
  rw [← ctest_N_eq hC₀ hCC hCC₁ A₀ hAA hAA₁, hrk'] at hlaw
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw hq hlaw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_
    fun n => ((hJm n).sub (hJm₁ n)).aemeasurable
  have h3 := gasy_plim_sub (β := 0) (γ := 0) happ happ₁
  rw [sub_self] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e : √(n : ℝ) • mulVecE F.transpose (g n ω) =
      mulVecE F.transpose (√(n : ℝ) • g n ω) := (ols_mulVecE_smul _ _ _).symm
  have e2 : ∀ (N₁ : Matrix k₁ k₁ ℝ) (u : EuclideanSpace ℝ k),
      inner ℝ (mulVecE F.transpose u) (mulVecE N₁ (mulVecE F.transpose u)) =
        inner ℝ u (mulVecE (F * N₁ * F.transpose) u) := fun N₁ u => by
    rw [slutsky_inner_mulVecE, Matrix.transpose_transpose, an_mulVecE_mulVecE,
      an_mulVecE_mulVecE, Matrix.mul_assoc]
  simp only [Pi.sub_apply, lgmmC, Nh, slutsky_mulVecE_sub, inner_sub_right]
  rw [e, e2]
  ring

/-! ### Proposition 3.8 for linear restrictions -/

/-- Hayashi, (3.7.2), p. 222, for a linear GMM structure: `LR = J(δ̄, Ŝ⁻¹) − J(δ̂, Ŝ⁻¹)`, `δ̄`
the estimator restricted by `Rδ = r`. -/
noncomputable def lgmmLR {q : Type*} [Fintype q] [DecidableEq q] (A : ℕ → Ω → Matrix k l ℝ)
    (Shat : ℕ → Ω → Matrix k k ℝ) (b : ℕ → Ω → EuclideanSpace ℝ k) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  lrStat n (A n ω) (Shat n ω)⁻¹ (b n ω) R r

omit mΩ in
/-- Hayashi, **Proposition 3.8 (c)** (p. 222) for a linear GMM structure: with the same
symmetric `Ŝ` throughout, `LR` equals the efficient Wald statistic on every sample where
`S_xz'Ŝ⁻¹S_xz` and `R(S_xz'Ŝ⁻¹S_xz)⁻¹R'` are nonsingular. -/
theorem lgmm_lr_eq_wald {q : Type*} [Fintype q] [DecidableEq q] (A : ℕ → Ω → Matrix k l ℝ)
    (Shat : ℕ → Ω → Matrix k k ℝ) (b : ℕ → Ω → EuclideanSpace ℝ k) (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) (hSt : (Shat n ω).transpose = Shat n ω)
    (hQ : ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω).det ≠ 0)
    (hH : (R * ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹ * R.transpose).det ≠ 0) :
    lgmmLR A Shat b R r n ω = waldLin R r (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b)
      (fun n ω => ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹) n ω := by
  have hWt : (Shat n ω)⁻¹.transpose = (Shat n ω)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  rw [lgmmLR, exercise_3_8_c _ _ _ hWt _ R r hQ hH, waldLin]
  rfl

/-- Hayashi, **Proposition 3.8 (b)** (p. 222) for a linear GMM structure and linear
restrictions: `LR − W →p 0` (`R` of full row rank, `Ŝ` symmetric and consistent). -/
theorem lgmm_lr_sub_wald {q : Type*} [Fintype q] [DecidableEq q] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ}
    (h : LinGMM P A b g δ A₀ S) {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S)
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) (R : Matrix q l ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) :
    TendstoInMeasure P (fun n ω => lgmmLR A Shat b R r n ω -
      waldLin R r (lgmmEst A (fun n ω => (Shat n ω)⁻¹) b)
        (fun n ω => ((A n ω).transpose * (Shat n ω)⁻¹ * A n ω)⁻¹) n ω) atTop 0 := by
  have hGpd := lgmm_G_posDef h
  have hA := h.plim_A
  have hSi := cmt_plimMat_inv hS h.S_posDef.det_pos.ne'
  have hb1 := review_3_4_5 hA hSi hGpd.det_pos.ne'
  have hHpd : (R * (A₀.transpose * S⁻¹ * A₀)⁻¹ * R.transpose).PosDef := by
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
  rw [lgmm_lr_eq_wald A Shat b R r n ω (hSt n ω) hne.1 hne.2, sub_self]

/-- Hayashi, **Proposition 3.8 (a)** (p. 222) for a linear GMM structure and linear
restrictions (cross-equation restrictions for the multiple-equation model, p. 268): under
`H₀ : Rδ = r`, `LR →d χ²(#r)`. -/
theorem lgmm_lr {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (h : LinGMM P A b g δ A₀ S)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S) (hSm : ∀ n, Measurable (Shat n))
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) (R : Matrix q l ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (lgmmLR A Shat b R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _ (lgmm_eff_wald h hS hSm R hR r h0)
    (lgmm_lr_sub_wald h hS hSt R hR r) fun n => (lrt_measurable (h.meas_A n)
      (setup_measurable_inv.comp (hSm n)) (lgmm_measurable_b h n) _ R r).aemeasurable

/-! ### Misspecification -/

omit [DecidableEq k] in
/-- Hayashi, (4.4.4), p. 274: if the orthogonality conditions fail, so that `ḡ →p g₀` (possibly
`≠ 0`), while `S_xz →p Σ_xz` and `Ŵ →p W` with `Σ_xz'WΣ_xz` nonsingular, then
`plim δ̂(Ŵ) − δ = (Σ_xz'WΣ_xz)⁻¹Σ_xz'Wg₀`. -/
theorem lgmm_bias {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix k l ℝ}
    {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} {A₀ : Matrix k l ℝ}
    (hb : ∀ n ω, b n ω = mulVecE (A n ω) δ + g n ω) (hA : PlimMat P A A₀)
    {g₀ : EuclideanSpace ℝ k} (hg : TendstoInMeasure P g atTop (fun _ => g₀))
    {W : ℕ → Ω → Matrix k k ℝ} {W₀ : Matrix k k ℝ} (hW : PlimMat P W W₀)
    (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    TendstoInMeasure P (lgmmEst A W b) atTop
      (fun _ => δ + mulVecE ((A₀.transpose * W₀ * A₀)⁻¹ * A₀.transpose * W₀) g₀) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M hA hW hQ) hg
  have h2 := gasy_plim_remainder hA hW hQ (fun _ => 1) δ
  have h3 := cmt_plim_add h1 h2
  simp only [WithLp.toLp_zero, add_zero] at h3
  have h4 := modes_tendstoInMeasure_iff_sub.1 h3
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [one_smul, lgmmEst, hb n ω]
  rw [← sub_sub, galg_coef_sub]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The multiple-equation model and multiple-equation GMM

Hayashi, *Econometrics* (2000), §§4.1–4.2, pp. 259–267, and the common-coefficient model of
§4.6, pp. 286–288. There are `M` equations `yᵢₘ = zᵢₘ'δₘ + εᵢₘ`, indexed by an arbitrary finite
type `ι`; equation `m` has `Lₘ` regressors (`EuclideanSpace ℝ (ll m)`) and `Kₘ` instruments
(`EuclideanSpace ℝ (kk m)`), so the stacked moment vector is indexed by the `Σ`-type
`Σ m, kk m` (`Σₘ Kₘ` entries) and the stacked coefficient by `Σ m, ll m`. Observations are
`i = 0, 1, …` (the book's `1, 2, …`).

Defined here: the joint observation `wᵢ` (Assumption 4.2, `meW`), `gᵢ = g(wᵢ; δ)` (4.1.4)–(4.1.5)
(`meG`), the stacked `δ` (4.1.6) (`meStack`), `σ_xy` and the block-diagonal `Σ_xz` (4.1.9)
(`meSigmaXY`, `meSigmaXZ`), `S = E(gᵢgᵢ')` (4.1.11) (`meSmat`), the sample moments `s_xy` and
block-diagonal `S_xz` (4.2.2) (`meSxy`, `meSxz`), `ḡ` (4.2.5) (`meGbar`), the multiple-equation
GMM estimator (4.2.3) (`meEst`); Assumptions 4.1–4.3 (`MEAssumptions`), 4.4 (`Assumption44`),
4.5 (`Assumption45`), 4.6 (`Assumption46`) and 4.7 (`Assumption47`); and for common coefficients
(§4.6) the stacked `Σ_xz` (4.6.4) and `S_xz` (4.6.5) (`ccSigmaXZ`, `ccSxz`) and Assumption 4.4'
(`Assumption44'`). A model with common coefficients is the model of §4.1 with `Lₘ = L` and
`δₘ = δ` for every `m` (Assumption 4.1').

Proved: (4.1.8) `E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` (`eq_4_1_8`); identification ⇔ `Σ_xz` of full
column rank ⇔ Assumption 4.4 (`eq_4_1_10`, `me_rank_iff`); the `(m, h)` block of `S` (4.1.11)
(`eq_4_1_11`); (4.2.1)–(4.2.2) `gₙ(δ̃) = s_xy − S_xzδ̃` (`eq_4_2_2`); (4.2.4)–(4.2.5) (`eq_4_2_4`,
`eq_4_2_5`); the written-out form (4.2.6) (`eq_4_2_6`); joint ergodic stationarity implies it for
each equation (`me_erg_eq`); the key limits `S_xz →p Σ_xz`, `ḡ →p 0`, `√nḡ →d N(0, S)`
(`me_plim_sxz`, `me_plim_gbar`, `me_clt`); and the reductions to linear GMM structures
(`me_linGMM`, and `cc_linGMM` for common coefficients, with (4.6.3) `cc_eq_4_6_3` and (4.6.5)
`cc_eq_4_6_5`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Data and moments -/

/-- Hayashi, Assumption 4.2 (p. 261): the joint observation `wᵢ`, the collection of
`(yᵢₘ, zᵢₘ, xᵢₘ)` over the equations. -/
def meW (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (t : ℕ) (ω : Ω) :
    (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m) :=
  fun m => (y m t ω, z m t ω, x m t ω)

/-- Hayashi, (4.1.5), p. 262: the map `wᵢ ↦ g(wᵢ; δ̃)`, whose `(m, k)` entry is
`xᵢₘₖ(yᵢₘ − zᵢₘ'δ̃ₘ)`. -/
noncomputable def meGmap (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) :
    EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => ((w p.1).1 - inner ℝ (w p.1).2.1 (d p.1)) * (w p.1).2.2 p.2

/-- Hayashi, (4.1.4)–(4.1.5), p. 262: `gᵢ = g(wᵢ; δ̃) = (xᵢ₁εᵢ₁, …, x_{iM}ε_{iM})`, the stacked
`Σₘ Kₘ` orthogonality conditions. -/
noncomputable def meG (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    ℕ → Ω → EuclideanSpace ℝ (Σ m, kk m) :=
  fun t ω => meGmap d (meW y z x t ω)

/-- Hayashi, (4.1.6), p. 263: the stacked coefficient vector `δ = (δ₁', …, δ_M')'`. -/
def meStack (d : (m : ι) → EuclideanSpace ℝ (ll m)) : EuclideanSpace ℝ (Σ m, ll m) :=
  WithLp.toLp 2 fun p => d p.1 p.2

/-- Hayashi, (4.1.9), p. 263: the stacked `σ_xy = (E(xᵢ₁yᵢ₁)', …, E(x_{iM}y_{iM})')'`. -/
noncomputable def meSigmaXY (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) : EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => sigmaXY P (y p.1) (x p.1) p.2

/-- Hayashi, (4.1.9), p. 263: the block-diagonal `Σ_xz = diag(E(xᵢ₁zᵢ₁'), …, E(x_{iM}z_{iM}'))`. -/
noncomputable def meSigmaXZ (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) : Matrix (Σ m, kk m) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => sigmaXZ P (x m) (z m)

/-- Hayashi, (4.1.11), p. 264: `S = E(gᵢgᵢ')`, whose `(m, h)` block is `E(εᵢₘεᵢₕxᵢₘxᵢₕ')`. -/
noncomputable def meSmat (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => ∫ ω, meG y z x d 0 ω p * meG y z x d 0 ω q ∂P

/-- Hayashi, (4.2.2), p. 266: the stacked `s_xy = ((1/n)Σᵢ xᵢ₁yᵢ₁, …, (1/n)Σᵢ x_{iM}y_{iM})`. -/
noncomputable def meSxy (y : ι → ℕ → Ω → ℝ) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, kk m) :=
  WithLp.toLp 2 fun p => sxy (y p.1) (x p.1) n ω p.2

/-- Hayashi, (4.2.2), p. 266: the block-diagonal `S_xz = diag((1/n)Σᵢ xᵢₘzᵢₘ')`. -/
noncomputable def meSxz (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => sxz (x m) (z m) n ω

/-- Hayashi, (4.2.5), p. 266: `ḡ = (1/n)Σᵢ gᵢ` (at a hypothetical `δ̃` it is `gₙ(δ̃)`, (4.2.1)). -/
noncomputable def meGbar (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, kk m) :=
  sampleMean (meG y z x d) n ω

/-- Hayashi, (4.2.3), p. 266: the multiple-equation GMM estimator
`δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy` with a `Σₘ Kₘ × Σₘ Kₘ` weighting matrix `Ŵ`. -/
noncomputable def meEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  lgmmEst (meSxz x z) W (meSxy y x) n ω

/-! ### The assumptions -/

variable (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
  (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) in
/-- Hayashi, **Assumptions 4.1–4.3** (pp. 259–261). (4.1) linearity is the definition of
`εᵢₘ = yᵢₘ − zᵢₘ'δₘ`. (4.2) the joint process `{wᵢ}` is stationary and ergodic (jointly across
equations). (4.3) `E(xᵢₘ·εᵢₘ) = 0` for each `m` (with `E(gᵢ)` existing); no cross
orthogonalities are assumed. The cross moments `E(xᵢₘzᵢₘ')` exist (as for Assumption 4.4). -/
structure MEAssumptions : Prop where
  /-- The dependent variables are measurable. -/
  meas_y : ∀ m t, Measurable (y m t)
  /-- The regressors are measurable. -/
  meas_z : ∀ m t, Measurable (z m t)
  /-- The instruments are measurable. -/
  meas_x : ∀ m t, Measurable (x m t)
  /-- Assumption 4.2: `{wᵢ}` is jointly stationary. -/
  stationary : IsStrictlyStationary P (meW y z x)
  /-- Assumption 4.2: `{wᵢ}` is ergodic. -/
  ergodic : IsErgodicProc P (meW y z x)
  /-- The cross moments `E(xᵢₘₖzᵢₘⱼ)` exist. -/
  xz_int : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P
  /-- `E(gᵢ)` exists. -/
  g_int : ∀ m, Integrable (gmmG (y m) (z m) (x m) (δ m) 0) P
  /-- Assumption 4.3: `E(xᵢₘₖεᵢₘ) = 0`. -/
  orthogonality : ∀ m t a, ∫ ω, x m t ω a * olsErr (y m) (z m) (δ m) t ω ∂P = 0

/-- Hayashi, **Assumption 4.4** (rank condition, p. 264): for each `m`, `E(xᵢₘzᵢₘ')`
(`Kₘ × Lₘ`) has full column rank. -/
def Assumption44 (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) : Prop :=
  ∀ m, (sigmaXZ P (x m) (z m)).rank = Fintype.card (ll m)

variable (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
  (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) in
/-- Hayashi, **Assumption 4.5** (p. 264): `{gᵢ}` is a joint martingale difference sequence with
finite second moments, and `S = E(gᵢgᵢ')` is nonsingular. -/
structure Assumption45 : Prop where
  /-- `{gᵢ}` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (meG y z x δ)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG y z x δ 0) 2 P
  /-- `S` is nonsingular. -/
  S_nonsing : (meSmat P y z x δ).det ≠ 0

/-- Hayashi, **Assumption 4.6** (finite fourth moments, p. 269): `E[(xᵢₘₖzᵢₕⱼ)²]` is finite for
all `k, j, m, h`. -/
def Assumption46 (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) : Prop :=
  ∀ m h a j, MemLp (fun ω => x m 0 ω a * z h 0 ω j) 2 P

/-- Hayashi, **Assumption 4.7** (conditional homoskedasticity, p. 274):
`E(εᵢₘεᵢₕ | xᵢₘ, xᵢₕ) = σₘₕ` for all `m, h` (the conditional expectation presupposes that
`εᵢₘεᵢₕ` is integrable, which is part of the statement). -/
def Assumption47 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (σ : Matrix ι ι ℝ) : Prop :=
  ∀ m h t, Integrable (fun ω => olsErr (y m) (z m) (δ m) t ω * olsErr (y h) (z h) (δ h) t ω) P ∧
    P[fun ω => olsErr (y m) (z m) (δ m) t ω * olsErr (y h) (z h) (δ h) t ω |
      MeasurableSpace.comap (fun ω => (x m t ω, x h t ω)) inferInstance] =ᵐ[P] fun _ => σ m h

/-! ### Coordinates -/

omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The `(m, k)` entry of `gᵢ` is the `k`-th entry of the single-equation `gᵢₘ = xᵢₘεᵢₘ`. -/
theorem me_G_apply (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (t : ℕ) (ω : Ω) (p : Σ m, kk m) :
    meG y z x d t ω p = gmmG (y p.1) (z p.1) (x p.1) (d p.1) t ω p.2 := by
  simp [meG, meGmap, meW, gmmG, olsErr]

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The `(m, k)` entry of `ḡ` is the `k`-th entry of the single-equation `ḡₘ`. -/
theorem me_gbar_apply (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (p : Σ m, kk m) :
    meGbar y z x d n ω p = gbarG (y p.1) (z p.1) (x p.1) (d p.1) n ω p.2 := by
  simp only [meGbar, gbarG, sampleMean, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, me_G_apply]

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- A block-diagonal matrix times a stacked vector, entrywise: `(diag(Aₘ)v)ₘₖ = (Aₘvₘ)ₖ`. -/
theorem me_blockDiag_mulVecE (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (v : EuclideanSpace ℝ (Σ m, ll m)) (p : Σ m, kk m) :
    mulVecE (blockDiagonal' A) v p = (A p.1 *ᵥ fun j => v ⟨p.1, j⟩) p.2 := by
  have h := congrFun (part_blockDiagonal_mulVec A v.ofLp p.1) p.2
  exact h

omit mΩ in
omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `S_xz` times a stacked coefficient vector. -/
theorem me_sxz_mulVecE (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) (p : Σ m, kk m) :
    mulVecE (meSxz x z n ω) (meStack d) p = mulVecE (sxz (x p.1) (z p.1) n ω) (d p.1) p.2 := by
  rw [meSxz, me_blockDiag_mulVecE]
  rfl

/-! ### Identification (§4.1) -/

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.8), p. 263: if the cross moments exist,
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` for every hypothetical `δ̃`. -/
theorem eq_4_1_8 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) (p : Σ m, kk m) :
    ∫ ω, meG y z x d 0 ω p ∂P =
      (meSigmaXY P y x - mulVecE (meSigmaXZ P x z) (meStack d)) p := by
  obtain ⟨m, a⟩ := p
  rw [PiLp.sub_apply, meSigmaXZ, me_blockDiag_mulVecE]
  simp only [me_G_apply, gmmG, olsErr, PiLp.smul_apply, smul_eq_mul, meSigmaXY, sigmaXY,
    meStack, Matrix.mulVec, dotProduct, sigmaXZ, Matrix.of_apply]
  have hint : ∀ b, Integrable (fun ω => x m 0 ω a * z m 0 ω b * d m b) P := fun b =>
    (hxz m a b).mul_const _
  have e : (fun ω => (y m 0 ω - inner ℝ (z m 0 ω) (d m)) * x m 0 ω a) =
      fun ω => x m 0 ω a * y m 0 ω - ∑ b, x m 0 ω a * z m 0 ω b * d m b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    rw [mul_comm, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, integral_sub (hxy m a) (integrable_finsetSum _ fun b _ => hint b),
    integral_finsetSum _ fun b _ => hint b]
  congr 1
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

omit [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Injectivity of a block-diagonal matrix is injectivity of every block. -/
theorem me_blockDiag_injective_iff (A : (m : ι) → Matrix (kk m) (ll m) ℝ) :
    Function.Injective (blockDiagonal' A).mulVec ↔ ∀ m, Function.Injective (A m).mulVec := by
  constructor
  · intro hA m v w hvw
    have h0 : (A m) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    set u : (Σ m, ll m) → ℝ := Sigma.uncurry (Pi.single m (v - w) : (m' : ι) → ll m' → ℝ)
    have hu : blockDiagonal' A *ᵥ u = blockDiagonal' A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext p
      have := congrFun (part_blockDiagonal_mulVec A u p.1) p.2
      simp only [partVec] at this
      rw [Pi.zero_apply, this]
      by_cases hm : p.1 = m
      · obtain ⟨m', a⟩ := p
        simp only at hm
        subst hm
        have e : partVec u m' = v - w := by
          funext j
          simp [u, partVec, Sigma.uncurry]
        change (A m' *ᵥ partVec u m') a = 0
        rw [e, h0, Pi.zero_apply]
      · have e : partVec u p.1 = 0 := by
          funext j
          simp [u, partVec, Sigma.uncurry, hm]
        rw [e, Matrix.mulVec_zero, Pi.zero_apply]
    have hu0 := hA hu
    funext j
    have h1 : u ⟨m, j⟩ = 0 := congrFun hu0 ⟨m, j⟩
    have h2 : u ⟨m, j⟩ = v j - w j := by simp [u, Sigma.uncurry]
    rw [h2] at h1
    exact sub_eq_zero.1 h1
  · intro hA u v huv
    funext p
    have h1 := congrFun (part_blockDiagonal_mulVec A u p.1)
    have h2 := congrFun (part_blockDiagonal_mulVec A v p.1)
    have e : (A p.1 *ᵥ partVec u p.1) = A p.1 *ᵥ partVec v p.1 := by
      funext j
      rw [← h1 j, ← h2 j, huv]
    exact congrFun (hA p.1 e) p.2

omit [∀ m, Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264: since `Σ_xz` is block diagonal, it has full column rank `Σₘ Lₘ` if and
only if each block `E(xᵢₘzᵢₘ')` has full column rank `Lₘ` (so Assumption 4.4 is the rank
condition for identification). -/
theorem me_rank_iff [∀ m, Finite (kk m)] (A : (m : ι) → Matrix (kk m) (ll m) ℝ) :
    (blockDiagonal' A).rank = Fintype.card (Σ m, ll m) ↔
      ∀ m, (A m).rank = Fintype.card (ll m) := by
  classical
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [loewner_rank_eq_card_iff_injective, me_blockDiag_injective_iff]
  exact forall_congr' fun m => (loewner_rank_eq_card_iff_injective (A m)).symm

omit [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Under Assumption 4.3 and the existence of the cross moments, `σ_xy = Σ_xzδ` (the system
(4.1.10) at the true `δ`). -/
theorem me_sigma_eq {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P) :
    (meSigmaXZ P x z) *ᵥ (meStack δ).ofLp = (meSigmaXY P y x).ofLp := by
  funext p
  have e := eq_4_1_8 hxy h.xz_int δ p
  have h0 : ∫ ω, meG y z x δ 0 ω p ∂P = 0 := by
    simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul]
    rw [← h.orthogonality p.1 0 p.2]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [h0, PiLp.sub_apply] at e
  have := sub_eq_zero.1 e.symm
  simpa [mulVecE] using this.symm

omit [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.10) and Assumption 4.4, pp. 263–264: under Assumption 4.3 (and existence of
the cross moments), `δ̃ = δ` is the only solution of `Σ_xzδ̃ = σ_xy` if and only if `Σ_xz` has
full column rank, if and only if Assumption 4.4 holds. -/
theorem eq_4_1_10 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P) :
    ((∀ d, (meSigmaXZ P x z) *ᵥ d = (meSigmaXY P y x).ofLp → d = (meStack δ).ofLp) ↔
      (meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m)) ∧
    ((meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m) ↔ Assumption44 P x z) :=
  ⟨ident_unique_iff _ (me_sigma_eq h hxy), me_rank_iff _⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.1.11), p. 264: the `(m, h)` block of `S = E(gᵢgᵢ')` is `E(εᵢₘεᵢₕxᵢₘxᵢₕ')`. -/
theorem eq_4_1_11 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (m h : ι) :
    partBlock (meSmat P y z x d) m h = Matrix.of fun a b =>
      ∫ ω, olsErr (y m) (z m) (d m) 0 ω * olsErr (y h) (z h) (d h) 0 ω *
        (x m 0 ω a * x h 0 ω b) ∂P := by
  ext a b
  simp only [partBlock, meSmat, Matrix.of_apply, me_G_apply, gmmG, PiLp.smul_apply,
    smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-! ### Multiple-equation GMM defined (§4.2) -/

omit mΩ [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.1)–(4.2.2), p. 265: `gₙ(δ̃) = s_xy − S_xzδ̃` with the stacked `s_xy` and the
block-diagonal `S_xz`. -/
theorem eq_4_2_2 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    meGbar y z x d n ω = meSxy y x n ω - mulVecE (meSxz x z n ω) (meStack d) := by
  ext p
  rw [me_gbar_apply, PiLp.sub_apply, me_sxz_mulVecE]
  have := congrArg (fun v : EuclideanSpace ℝ (kk p.1) => v p.2)
    (eq_3_4_2 (y p.1) (z p.1) (x p.1) n ω (d p.1))
  simpa [gnG, meSxy] using this

omit mΩ [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.4)–(4.2.5), p. 266: `s_xy = S_xzδ + ḡ`, where `ḡ = gₙ(δ)` is the stacked
vector of the equations' `(1/n)Σᵢ xᵢₘεᵢₘ`. -/
theorem eq_4_2_5 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) :
    meSxy y x n ω = mulVecE (meSxz x z n ω) (meStack δ) + meGbar y z x δ n ω := by
  rw [eq_4_2_2]
  abel

omit mΩ [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (4.2.4), p. 266: the sampling error `δ̂(Ŵ) − δ = (S_xz'ŴS_xz)⁻¹S_xz'Ŵḡ` when
`S_xz'ŴS_xz` is nonsingular. -/
theorem eq_4_2_4 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω)
    (hQ : ((meSxz x z n ω).transpose * W n ω * meSxz x z n ω).det ≠ 0) :
    meEst y z x W n ω - meStack δ = mulVecE (((meSxz x z n ω).transpose * W n ω *
      meSxz x z n ω)⁻¹ * (meSxz x z n ω).transpose * W n ω) (meGbar y z x δ n ω) := by
  rw [meEst, lgmmEst, eq_4_2_5 y z x δ n ω, eq_3_4_11 _ _ hQ]

omit mΩ [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, (4.2.6), p. 267 (formulas (A.6)–(A.7)): written out in full, the `(m, h)` block of
`S_xz'ŴS_xz` is `((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕzᵢₕ')` and the `m`-th block of `S_xz'Ŵs_xy` is
`Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕyᵢₕ)`. -/
theorem eq_4_2_6 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (n : ℕ) (ω : Ω) (m h : ι) :
    partBlock ((meSxz x z n ω).transpose * W * meSxz x z n ω) m h =
      (sxz (x m) (z m) n ω).transpose * partBlock W m h * sxz (x h) (z h) n ω ∧
    partVec (((meSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp) m =
      ∑ h, ((sxz (x m) (z m) n ω).transpose * partBlock W m h) *ᵥ (sxy (y h) (x h) n ω).ofLp := by
  have hT : (meSxz x z n ω).transpose = blockDiagonal' fun m => (sxz (x m) (z m) n ω).transpose :=
    blockDiagonal'_transpose _
  refine ⟨?_, ?_⟩
  · rw [hT, meSxz, part_block_diag_mul_diag]
  · rw [part_mulVec_block]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [hT, part_block_mul, Finset.sum_eq_single m]
    · rw [part_block_blockDiagonal_self]
      rfl
    · intro j _ hj
      rw [part_block_blockDiagonal_ne _ (Ne.symm hj), Matrix.zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-! ### Large-sample building blocks -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → Fintype (ll m)]
  [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The joint observation is measurable. -/
theorem me_measurable_W {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t)) (t : ℕ) :
    Measurable (meW y z x t) :=
  measurable_pi_iff.2 fun m => (hy m t).prodMk ((hz m t).prodMk (hx m t))

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The map `wᵢ ↦ g(wᵢ; δ̃)` is continuous, hence measurable. -/
theorem me_measurable_Gmap [Finite ι] [∀ m, Finite (kk m)] (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Measurable (meGmap (kk := kk) d) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)).measurable
  have hw : Continuous fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m) =>
      w p.1 := continuous_apply p.1
  exact (hw.fst.sub (hw.snd.fst.inner continuous_const)).mul
    ((continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp hw.snd.snd))

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `gᵢ` is measurable. -/
theorem me_measurable_G [Finite ι] {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) (t : ℕ) :
    Measurable (meG y z x d t) :=
  (me_measurable_Gmap d).comp (me_measurable_W h.meas_y h.meas_z h.meas_x t)

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 261: joint ergodic stationarity of `{wᵢ}` (Assumption 4.2) implies that every
equation's `{(yᵢₘ, zᵢₘ, xᵢₘ)}` is ergodic stationary (the converse fails in general). -/
theorem me_erg_eq {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (m : ι) :
    IsStrictlyStationary P (fun t ω => (y m t ω, z m t ω, x m t ω)) ∧
      IsErgodicProc P (fun t ω => (y m t ω, z m t ω, x m t ω)) :=
  ⟨stat_comp (me_measurable_W h.meas_y h.meas_z h.meas_x) h.stationary (measurable_pi_apply m),
    erg_comp h.ergodic (measurable_pi_apply m)⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `{gᵢ}` is ergodic stationary under Assumption 4.2. -/
theorem me_erg_G [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) :
    IsStrictlyStationary P (meG y z x d) ∧ IsErgodicProc P (meG y z x d) :=
  ⟨stat_comp (me_measurable_W h.meas_y h.meas_z h.meas_x) h.stationary (me_measurable_Gmap d),
    erg_comp h.ergodic (me_measurable_Gmap d)⟩

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `gᵢ` is integrable with `E(gᵢ) = 0` under Assumption 4.3. -/
theorem me_integral_G {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) :
    Integrable (meG y z x δ 0) P ∧ ∫ ω, meG y z x δ 0 ω ∂P = 0 := by
  have hint : Integrable (meG y z x δ 0) P := by
    refine (integrable_piLp_iff).2 fun p => ?_
    have := (EuclideanSpace.proj (𝕜 := ℝ) p.2).integrable_comp (h.g_int p.1)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [me_G_apply]
  refine ⟨hint, ?_⟩
  ext p
  rw [clt_integral_euclidean_apply hint p]
  simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h.orthogonality p.1 0 p.2]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 268 (key observation (1) of p. 209): under Assumption 4.2, `S_xz →p Σ_xz`. -/
theorem me_plim_sxz {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) : PlimMat P (meSxz x z) (meSigmaXZ P x z) := by
  classical
  rintro ⟨m, a⟩ ⟨m', b⟩
  by_cases hmh : m = m'
  · subst hmh
    obtain ⟨hst, herg⟩ := me_erg_eq h m
    simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_eq]
    exact gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m) a b
  · simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_ne _ _ _ hmh]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 268 (key observation (2)): under Assumptions 4.2–4.3, `ḡ →p 0`. -/
theorem me_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) :
    TendstoInMeasure P (meGbar y z x δ) atTop (fun _ => 0) := by
  obtain ⟨hst, herg⟩ := me_erg_G h δ
  obtain ⟨hint, h0⟩ := me_integral_G h
  have h2 := (theorem_14_9 (me_measurable_G h δ) hst herg hint).2
  rw [h0] at h2
  exact h2

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264 and key observation (3): under Assumptions 4.2 and 4.5, by the ergodic
stationary martingale differences CLT, `√nḡ →d N(0, S)`, `S = E(gᵢgᵢ')`. -/
theorem me_clt {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • meGbar y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (meSmat P y z x δ)) := by
  obtain ⟨ℱ, hm⟩ := h5.mds
  obtain ⟨hst, herg⟩ := me_erg_G h δ
  have hclt := theorem_14_11 hm (me_measurable_G h δ) hst herg h5.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [meGbar, sampleMean, smul_smul, clt_sqrt_mul_inv]

omit [(m : ι) → DecidableEq (ll m)] in
/-- `S` is positive definite under Assumption 4.5. -/
theorem me_smat_posDef {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h5 : Assumption45 P y z x δ) : (meSmat P y z x δ).PosDef := by
  obtain ⟨ℱ, hmds⟩ := h5.mds
  have h1 := clt_covMat_posSemidef h5.g_sq
  rw [mdsclt_covMat_eq hmds 0] at h1
  exact h1.posDef_iff_det_ne_zero.2 h5.S_nonsing

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `ḡ` is measurable. -/
theorem me_measurable_gbar {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (d : (m : ι) → EuclideanSpace ℝ (ll m)) (n : ℕ) :
    Measurable (meGbar y z x d n) :=
  randomSample_measurable_sampleMean (me_measurable_G h d) n

omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- `S_xz` is measurable. -/
theorem me_measurable_sxz {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (n : ℕ) : Measurable (meSxz x z n) := by
  classical
  refine Measurable.of_eval_matrix _ fun p q => ?_
  obtain ⟨m, a⟩ := p
  obtain ⟨m', b⟩ := q
  by_cases hmh : m = m'
  · subst hmh
    simp only [meSxz, blockDiagonal'_apply_eq]
    exact (gset_measurable_sxz (h.meas_x m) (h.meas_z m) n).eval_matrix
  · simp only [meSxz, blockDiagonal'_apply_ne _ _ _ hmh]
    exact measurable_const

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, §4.3 and Table 4.1 (pp. 268–270): under Assumptions 4.1–4.5 the multiple-equation
model is a linear GMM structure with `S_xz` block diagonal (4.2.2), `s_xy` stacked, `ḡ` (4.2.5),
`Σ_xz` block diagonal (4.1.9) and `S` (4.1.11); hence Propositions 3.1, 3.3 and 3.5–3.8 hold
for multiple-equation GMM. -/
theorem me_linGMM {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ) :
    LinGMM P (meSxz x z) (meSxy y x) (meGbar y z x δ) (meStack δ) (meSigmaXZ P x z)
      (meSmat P y z x δ) :=
  ⟨me_measurable_sxz h, me_measurable_gbar h δ, eq_4_2_5 y z x δ, me_plim_sxz h,
    me_plim_gbar h, me_clt h h5, me_smat_posDef h5, (me_rank_iff _).2 h4⟩

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 264 ("the assumptions we made for the single-equation model apply to each
equation"): under Assumptions 4.1–4.4 every equation satisfies Assumptions 3.1–3.4, so the
results of Chapter 3 apply equation by equation. -/
theorem me_eq_gmmAssumptions {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (m : ι) :
    GMMAssumptions P (y m) (z m) (x m) (δ m) :=
  ⟨h.meas_y m, h.meas_z m, h.meas_x m, (me_erg_eq h m).1, (me_erg_eq h m).2, h.xz_int m,
    h.g_int m, h.orthogonality m, h4 m⟩

/-! ### Common coefficients (§4.6) -/

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Hayashi, (4.6.4), p. 287: with common coefficients `Σ_xz = [E(xᵢ₁zᵢ₁'); …; E(x_{iM}z_{iM}')]`
is stacked (`Σₘ Kₘ × L`), not block diagonal. -/
noncomputable def ccSigmaXZ (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) : Matrix (Σ m, kk m) l ℝ :=
  Matrix.of fun p j => sigmaXZ P (x p.1) (z p.1) p.2 j

/-- Hayashi, (4.6.5), p. 287: with common coefficients
`S_xz = [(1/n)Σᵢ xᵢ₁zᵢ₁'; …; (1/n)Σᵢ x_{iM}z_{iM}']`. -/
noncomputable def ccSxz (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : Matrix (Σ m, kk m) l ℝ :=
  Matrix.of fun p j => sxz (x p.1) (z p.1) n ω p.2 j

/-- Hayashi, Assumption 4.1' and (4.2.3) with (4.6.5), p. 288: the GMM estimator with common
coefficients, `δ̂(Ŵ) = (S_xz'ŴS_xz)⁻¹S_xz'Ŵs_xy` with the stacked `S_xz`. -/
noncomputable def ccEst (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  lgmmEst (ccSxz x z) W (meSxy y x) n ω

/-- Hayashi, **Assumption 4.4'** (identification with common coefficients, p. 287): the
`Σₘ Kₘ × L` matrix `Σ_xz` of (4.6.4) has full column rank. -/
def Assumption44' (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) : Prop :=
  (ccSigmaXZ P x z).rank = Fintype.card l

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, (4.6.3), p. 287: with common coefficients and existing cross moments,
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` with the stacked `Σ_xz` (4.6.4). -/
theorem cc_eq_4_6_3 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    (hxy : ∀ m a, Integrable (fun ω => x m 0 ω a * y m 0 ω) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    (d : EuclideanSpace ℝ l) (p : Σ m, kk m) :
    ∫ ω, meG (ll := fun _ => l) y z x (fun _ => d) 0 ω p ∂P =
      (meSigmaXY P y x - mulVecE (ccSigmaXZ P x z) d) p := by
  obtain ⟨m, a⟩ := p
  simp only [me_G_apply, gmmG, olsErr, PiLp.smul_apply, smul_eq_mul, meSigmaXY, sigmaXY,
    PiLp.sub_apply, mulVecE, ccSigmaXZ, Matrix.mulVec, dotProduct, sigmaXZ, Matrix.of_apply,
    WithLp.ofLp_toLp]
  have hint : ∀ b, Integrable (fun ω => x m 0 ω a * z m 0 ω b * d b) P := fun b =>
    (hxz m a b).mul_const _
  have e : (fun ω => (y m 0 ω - inner ℝ (z m 0 ω) d) * x m 0 ω a) =
      fun ω => x m 0 ω a * y m 0 ω - ∑ b, x m 0 ω a * z m 0 ω b * d b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    rw [mul_comm, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, integral_sub (hxy m a) (integrable_finsetSum _ fun b _ => hint b),
    integral_finsetSum _ fun b _ => hint b]
  congr 1
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [DecidableEq l] in
/-- Hayashi, (4.6.5), p. 287 ("it is left to you to verify"): with common coefficients
`gₙ(δ̃) = s_xy − S_xzδ̃` with the stacked `S_xz`; in particular `s_xy = S_xzδ + ḡ`. -/
theorem cc_eq_4_6_5 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω) (d : EuclideanSpace ℝ l) :
    meGbar (ll := fun _ => l) y z x (fun _ => d) n ω =
      meSxy y x n ω - mulVecE (ccSxz x z n ω) d := by
  ext p
  rw [me_gbar_apply, PiLp.sub_apply]
  have := congrArg (fun v : EuclideanSpace ℝ (kk p.1) => v p.2)
    (eq_3_4_2 (y p.1) (z p.1) (x p.1) n ω d)
  simpa [gnG, meSxy, mulVecE, ccSxz, Matrix.mulVec, dotProduct, gset_sxz_apply] using this

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [DecidableEq l] in
/-- Hayashi, p. 288: with common coefficients, `S_xz →p Σ_xz` (stacked) under Assumption 4.2. -/
theorem cc_plim_sxz {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {δ : EuclideanSpace ℝ l} (h : MEAssumptions (ll := fun _ => l) P y z x (fun _ => δ)) :
    PlimMat P (ccSxz x z) (ccSigmaXZ P x z) := by
  rintro ⟨m, a⟩ b
  obtain ⟨hst, herg⟩ := me_erg_eq h m
  exact gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m) a b

omit [DecidableEq l] in
/-- Hayashi, p. 288: under Assumptions 4.1', 4.2, 4.3, 4.4' and 4.5 the model with common
coefficients is a linear GMM structure with the stacked `S_xz` and `Σ_xz` (4.6.4)–(4.6.5);
"large-sample theory … is the same as that with separate coefficients". -/
theorem cc_linGMM {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {δ : EuclideanSpace ℝ l} (h : MEAssumptions (ll := fun _ => l) P y z x (fun _ => δ))
    (h4 : Assumption44' P x z) (h5 : Assumption45 (ll := fun _ => l) P y z x (fun _ => δ)) :
    LinGMM P (ccSxz x z) (meSxy y x) (meGbar (ll := fun _ => l) y z x (fun _ => δ)) δ
      (ccSigmaXZ P x z) (meSmat (ll := fun _ => l) P y z x (fun _ => δ)) := by
  refine ⟨fun n => ?_, me_measurable_gbar h _, fun n ω => ?_, cc_plim_sxz h, me_plim_gbar h,
    me_clt h h5, me_smat_posDef h5, h4⟩
  · exact Measurable.of_eval_matrix _ fun p j =>
      (gset_measurable_sxz (h.meas_x p.1) (h.meas_z p.1) n).eval_matrix
  · rw [cc_eq_4_6_5]
    abel

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Large-sample theory of multiple-equation GMM

Hayashi, *Econometrics* (2000), §4.3, pp. 268–271, with Analytical Exercise 6 (p. 313).

"Provided that `δ`, `Σ_xz`, `S`, `gᵢ`, `s_xy` and `S_xz` are as defined in the previous
sections and that 'Assumption 3.x' is replaced by 'Assumption 4.x', Propositions 3.1, 3.3, and
3.5–3.8 are valid as stated for the multiple-equation model" (p. 268). Through `me_linGMM` they
are the linear-GMM theorems of `LinearGMM`:
* Proposition 3.1 (`mgmm_consistent`, `mgmm_normal`, `mgmm_avar`);
* Proposition 3.3, which tests cross-equation restrictions (`mgmm_t`, `mgmm_wald`,
  `mgmm_wald_nl`);
* Proposition 3.5 (`mgmm_prop_3_5`), efficient GMM (4.3.3)–(4.3.4) (`eq_4_3_3`, `eq_4_3_4`);
* Proposition 3.6 with `Σₘ Kₘ − Σₘ Lₘ = Σₘ(Kₘ − Lₘ)` degrees of freedom (`mgmm_jtest`,
  `mgmm_df`), Proposition 3.7 (`mgmm_ctest`) and Proposition 3.8 (`mgmm_lr`).

Proposition 3.2 "does not apply to multiple equations as is": **Proposition 4.1** (the
consistency of `σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ`, Analytical Exercise 6) is `prop_4_1`; Assumption 4.6,
`Ŝ` of (4.3.2) and **Proposition 4.2** are `meShat` and `prop_4_2`. Both follow from one
lemma on weighted residual cross moments (`me_resid_cross`), whose algebra is the
decomposition of the book's answer to Exercise 6 (`me_resid_algebra`). With them the two-step
efficient multiple-equation GMM estimator is efficient for any consistent first step
(`mgmm_two_step`, p. 271).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Propositions 3.1, 3.3, 3.5–3.8 for multiple equations -/

/-- Hayashi, §4.3 (p. 268), **Proposition 3.1 (a)** for multiple-equation GMM: under
Assumptions 4.1–4.4, if `Ŵ →p W` (`Σₘ Kₘ × Σₘ Kₘ`) with `Σ_xz'WΣ_xz` nonsingular,
`δ̂(Ŵ) →p δ`. Assumption 4.5 enters only through the bundled `S`. -/
theorem mgmm_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hW : PlimMat P W W₀) (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (meEst y z x W) atTop (fun _ => meStack δ) :=
  lgmm_consistent (me_linGMM h h4 h5) hW hQ

/-- Hayashi, §4.3, **Proposition 3.1 (b)** for multiple-equation GMM: under Assumptions
4.1–4.5, `√n(δ̂(Ŵ) − δ) →d N(0, (Σ_xz'WΣ_xz)⁻¹Σ_xz'WSWΣ_xz(Σ_xz'WΣ_xz)⁻¹)`. -/
theorem mgmm_normal {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (meEst y z x W n ω - meStack δ)) atTop
      id (fun _ => P) (multivariateGaussian 0 (sandwich (meSigmaXZ P x z) W₀ (meSmat P y z x δ))) :=
  lgmm_normal (me_linGMM h h4 h5) hWm hW hWt hQ

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, §4.3, **Proposition 3.1 (c)** for multiple-equation GMM: with `Ŝ →p S`, the
estimated sandwich converges to `Avar(δ̂(Ŵ))`. -/
theorem mgmm_avar {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    PlimMat P (fun n ω => sandwich (meSxz x z n ω) (W n ω) (Shat n ω))
      (sandwich (meSigmaXZ P x z) W₀ (meSmat P y z x δ)) :=
  lgmm_avar (me_plim_sxz h) hW hQ hS

/-- Hayashi, §4.3, **Proposition 3.3 (a)** for multiple-equation GMM: the robust `t`-ratio of
any coefficient of any equation is asymptotically `N(0, 1)` under the null. -/
theorem mgmm_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : Σ m, ll m) :
    TendstoInDistribution (tStat (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω) (W n ω)
      (Shat n ω)) j (meStack δ j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  lgmm_t (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm j

/-- Hayashi, §4.3 and Example 4.2 (continued), p. 268, **Proposition 3.3 (b)** for
multiple-equation GMM: linear cross-equation restrictions `H₀ : Rδ = r` (`R` of full row rank)
are tested by the Wald statistic, asymptotically `χ²(#r)`. -/
theorem mgmm_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q (Σ m, ll m) ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) (h0 : mulVecE R (meStack δ) = r) :
    TendstoInDistribution (waldLin R r (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω)
      (W n ω) (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  lgmm_wald (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm R hR r h0

/-- Hayashi, §4.3 and Example 4.2 (continued), p. 268, **Proposition 3.3 (c)** for
multiple-equation GMM: nonlinear cross-equation restrictions `a(δ) = 0` are tested by the
nonlinear Wald statistic, asymptotically `χ²(#a)`. -/
theorem mgmm_wald_nl {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hWm : ∀ n, Measurable (W n))
    {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀)
    (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ (Σ m, ll m) → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ (Σ m, ll m) →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G (meStack δ))
    {Da : EuclideanSpace ℝ (Σ m, ll m) → Matrix q (Σ m, ll m) ℝ} (hDm : Measurable Da)
    (hDc : ∀ i j, ContinuousAt (fun u => Da u i j) (meStack δ))
    (hDG : ∀ v, G v = mulVecE (Da (meStack δ)) v)
    (hrank : (Da (meStack δ)).rank = Fintype.card q) (h0 : a (meStack δ) = 0) :
    TendstoInDistribution (waldNLin a Da (meEst y z x W) (fun n ω => sandwich (meSxz x z n ω)
      (W n ω) (Shat n ω))) atTop id (fun _ => P) (chiSq (Fintype.card q)) :=
  lgmm_wald_nl (me_linGMM h h4 h5) hWm hW hWt hQ hS hSm ham ha hDm hDc hDG hrank h0

/-- Hayashi, §4.3 (p. 268), **Proposition 3.5** for multiple-equation GMM: with `Σ_xz` block
diagonal of full column rank (Assumption 4.4) and `S` positive definite, `(Σ_xz'S⁻¹Σ_xz)⁻¹` is a
lower bound for the asymptotic variances of multiple-equation GMM with symmetric `W`, attained
at `W = S⁻¹`. -/
theorem mgmm_prop_3_5 {P : Measure Ω} (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (h4 : Assumption44 P x z)
    {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef) :
    (∀ W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ, W.transpose = W →
      ((meSigmaXZ P x z).transpose * W * meSigmaXZ P x z).det ≠ 0 →
      (sandwich (meSigmaXZ P x z) W S -
        ((meSigmaXZ P x z).transpose * S⁻¹ * meSigmaXZ P x z)⁻¹).PosSemidef) ∧
    sandwich (meSigmaXZ P x z) S⁻¹ S = ((meSigmaXZ P x z).transpose * S⁻¹ * meSigmaXZ P x z)⁻¹ :=
  prop_3_5 _ ((me_rank_iff _).2 h4) hS

/-- Hayashi, (4.3.3), p. 271: under Assumptions 4.1–4.5 and a consistent (measurable) `Ŝ`, the
efficient multiple-equation GMM estimator `δ̂(Ŝ⁻¹)` is consistent and
`√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)`. -/
theorem eq_4_3_3 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInMeasure P (meEst y z x (fun n ω => (Shat n ω)⁻¹)) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω - meStack δ)) atTop id (fun _ => P)
      (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) :=
  lgmm_eff (me_linGMM h h4 h5) hS hSm

/-- Hayashi, (4.3.4), p. 271: `Avar(δ̂(Ŝ⁻¹))^ = (S_xz'Ŝ⁻¹S_xz)⁻¹` (the estimated sandwich when
`Ŝ` and `S_xz'Ŝ⁻¹S_xz` are nonsingular) is consistent for `(Σ_xz'S⁻¹Σ_xz)⁻¹`. -/
theorem eq_4_3_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    (∀ n ω, (Shat n ω).det ≠ 0 →
      ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω).det ≠ 0 →
      sandwich (meSxz x z n ω) (Shat n ω)⁻¹ (Shat n ω) =
        ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω)⁻¹) ∧
    PlimMat P (fun n ω => ((meSxz x z n ω).transpose * (Shat n ω)⁻¹ * meSxz x z n ω)⁻¹)
      ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  lgmm_eff_avar (me_linGMM h h4 h5) hS

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Table 4.1 (p. 270): under Assumption 4.4 (so `Kₘ ≥ Lₘ` for each `m`, the order
condition), the degrees of freedom `Σₘ Kₘ − Σₘ Lₘ` of `J` equal `Σₘ(Kₘ − Lₘ)`. -/
theorem mgmm_df {P : Measure Ω} {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (h4 : Assumption44 P x z) :
    Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m) =
      ∑ m, (Fintype.card (kk m) - Fintype.card (ll m)) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  have hle : ∀ m ∈ Finset.univ, Fintype.card (ll m) ≤ Fintype.card (kk m) := fun m _ =>
    eq_3_3_5 _ (h4 m)
  zify [Finset.sum_le_sum hle, hle]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_sub (hle m (Finset.mem_univ m))]

/-- Hayashi, §4.3 (p. 268), **Proposition 3.6** for multiple-equation GMM: under Assumptions
4.1–4.5 with `Σₘ Kₘ > Σₘ Lₘ` and a consistent (measurable) `Ŝ`,
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) →d χ²(Σₘ Kₘ − Σₘ Lₘ)`. -/
theorem mgmm_jtest {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ m, kk m))
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (lgmmJ (meSxz x z) Shat Shat (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m))) :=
  lgmm_jtest hKL (me_linGMM h h4 h5) hS hSm

/-- Hayashi, §4.3 (p. 268), **Proposition 3.7** for multiple-equation GMM: for a subset `F'gᵢ`
of the orthogonality conditions (`F` of full column rank `K₁`, `F'Σ_xz` of full column rank),
`C = J − J₁ →d χ²(Σₘ Kₘ − K₁)`, `Σₘ Kₘ − K₁` being the total number of suspect instruments
from different equations. -/
theorem mgmm_ctest {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card (Σ m, kk m))
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (F : Matrix (Σ m, kk m) k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * meSigmaXZ P x z).rank = Fintype.card (Σ m, ll m))
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * meSmat P y z x δ * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (lgmmC (meSxz x z) F Shat S11 (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card k₁)) :=
  lgmm_ctest hK (me_linGMM h h4 h5) F hF h1 hS hSm hS11 hS11m

/-- Hayashi, §4.3 (p. 268), **Proposition 3.8** for multiple-equation GMM and linear
cross-equation restrictions: `LR = J(δ̄) − J(δ̂) →d χ²(#r)` under `H₀ : Rδ = r`. -/
theorem mgmm_lr {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω)
    (R : Matrix q (Σ m, ll m) ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R (meStack δ) = r) :
    TendstoInDistribution (lgmmLR (meSxz x z) Shat (meSxy y x) R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  lgmm_lr (me_linGMM h h4 h5) hS hSm hSt R hR r h0

/-! ### Residual cross moments: Propositions 4.1 and 4.2 -/

/-- Exchanging a coefficient sum with a time average:
`Σ_b D_b·(c Σₜ Eₜ Zₜ_b φₜ) = c Σₜ Eₜ(Σ_b Zₜ_b D_b)φₜ`. -/
theorem me_sum_swap {L : Type*} [Fintype L] (N : Finset ℕ) (c : ℝ) (E φ : ℕ → ℝ)
    (Z : ℕ → L → ℝ) (D : L → ℝ) :
    ∑ b, D b * (c * ∑ t ∈ N, E t * Z t b * φ t) = c * ∑ t ∈ N, E t * (∑ b, Z t b * D b) * φ t := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

/-- The algebra of Analytical Exercise 6 (p. 313; answer p. 321): with
`ε̂ₘ = εₘ − zₘ'(δ̂ₘ − δₘ)`, the weighted average `c Σₜ ε̂ₜₘε̂ₜₕφₜ` splits into
`c Σ εₘεₕφ` minus the two cross terms plus the quadratic term. -/
theorem me_resid_algebra {L1 L2 : Type*} [Fintype L1] [Fintype L2] (N : Finset ℕ) (c : ℝ)
    (E1 E2 φ : ℕ → ℝ) (Z1 : ℕ → L1 → ℝ) (Z2 : ℕ → L2 → ℝ) (D1 : L1 → ℝ) (D2 : L2 → ℝ) :
    c * ∑ t ∈ N, (E1 t - ∑ a, Z1 t a * D1 a) * (E2 t - ∑ b, Z2 t b * D2 b) * φ t =
      c * ∑ t ∈ N, E1 t * E2 t * φ t - ∑ b, D2 b * (c * ∑ t ∈ N, E1 t * Z2 t b * φ t) -
        ∑ a, D1 a * (c * ∑ t ∈ N, E2 t * Z1 t a * φ t) +
        ∑ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) := by
  have e4 : ∑ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) =
      c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * (∑ a, Z1 t a * D1 a) * φ t := by
    have h1 : ∀ a, ∑ b, D1 a * D2 b * (c * ∑ t ∈ N, Z1 t a * Z2 t b * φ t) =
        D1 a * (c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * Z1 t a * φ t) := fun a => by
      have e : c * ∑ t ∈ N, (∑ b, Z2 t b * D2 b) * Z1 t a * φ t =
          c * ∑ t ∈ N, Z1 t a * (∑ b, Z2 t b * D2 b) * φ t := by
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e, ← me_sum_swap N c (fun t => Z1 t a) φ Z2 D2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [h1]
    exact me_sum_swap N c (fun t => ∑ b, Z2 t b * D2 b) φ Z1 D1
  rw [me_sum_swap, me_sum_swap, e4, ← mul_sub, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → Fintype (ll m)]
  [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- The ergodic theorem for a sample moment `(1/n)Σᵢ f(wᵢ)` of the joint observation
(Assumption 4.2; Hayashi, p. 102). -/
theorem me_ergmean {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {f : ((m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) → ℝ}
    (hf : Measurable f) (hint : Integrable (fun ω => f (meW y z x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      f (meW y z x t ω)) atTop (fun _ => ∫ ω, f (meW y z x 0 ω) ∂P) := by
  have h := (ergthm_comp (me_measurable_W hy hz hx) hst herg hf hint).2
  exact h.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

/-- The real inner product as a coordinate sum, `⟨u, v⟩ = Σⱼ uⱼvⱼ`. -/
theorem me_inner_eq_sum {l : Type*} [Fintype l] (u v : EuclideanSpace ℝ l) :
    inner ℝ u v = ∑ j, u j * v j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, the core of Propositions 4.1–4.2 (Analytical Exercise 6 and p. 269): under
Assumptions 4.1–4.2, for consistent `δ̂ₘ`, `δ̂ₕ`, residuals `ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ` and a measurable
weight `φ(wᵢ)`, `(1/n)Σᵢ ε̂ᵢₘε̂ᵢₕφ(wᵢ) →p E(εᵢₘεᵢₕφ(wᵢ))`, provided the moments `E(εₘεₕφ)`,
`E(εₘzₕφ)`, `E(εₕzₘφ)` and `E(zₘzₕ'φ)` exist. -/
theorem me_resid_cross [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (m h : ι)
    {φ : ((m : ι) → ℝ × EuclideanSpace ℝ (ll m) × EuclideanSpace ℝ (kk m)) → ℝ}
    (hφ : Measurable φ)
    (h1 : Integrable (fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
      φ (meW y z x 0 ω)) P)
    (h2 : ∀ c, Integrable (fun ω => olsErr (y m) (z m) (δ m) 0 ω * z h 0 ω c *
      φ (meW y z x 0 ω)) P)
    (h3 : ∀ c, Integrable (fun ω => olsErr (y h) (z h) (δ h) 0 ω * z m 0 ω c *
      φ (meW y z x 0 ω)) P)
    (h4 : ∀ c e, Integrable (fun ω => z m 0 ω c * z h 0 ω e * φ (meW y z x 0 ω)) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : TendstoInMeasure P (δhat m) atTop (fun _ => δ m))
    (hδh : TendstoInMeasure P (δhat h) atTop (fun _ => δ h)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω)) *
        φ (meW y z x t ω)) atTop
      (fun _ => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
        φ (meW y z x 0 ω) ∂P) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  -- the coordinates of the joint observation
  have hcz : ∀ (j : ι) (c : ll j), Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w j).2.1 c := fun j c =>
    (covstat_measurable_coord c).comp ((measurable_pi_apply j).snd.fst)
  have hce : ∀ j : ι, Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w j).1 - inner ℝ (w j).2.1 (δ j) := fun j =>
    (measurable_pi_apply j).fst.sub (((continuous_fst.comp (continuous_snd.comp
      (continuous_apply j))).inner continuous_const).measurable)
  -- the four averages
  have l1 := me_ergmean hy hz hx hst herg (((hce m).mul (hce h)).mul hφ) h1
  have hd : ∀ j, TendstoInMeasure P (δhat j) atTop (fun _ => δ j) → ∀ c,
      TendstoInMeasure P (fun n ω => (δhat j n ω - δ j) c) atTop (fun _ => 0) := by
    intro j hj c
    have h0 := modes_tendstoInMeasure_iff_sub.1 hj
    simpa using (modes_tendstoInMeasure_euclidean_iff.1 h0) c
  have l2 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, (δhat h n ω - δ h) b * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsErr (y m) (z m) (δ m) t ω * z h t ω b * φ (meW y z x t ω)))
      atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun b _ => cmt_plim_mul (hd h hδh b)
      (me_ergmean hy hz hx hst herg (((hce m).mul (hcz h b)).mul hφ) (h2 b))
    simp only [zero_mul, Finset.sum_const_zero] at this
    exact this
  have l3 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, (δhat m n ω - δ m) a * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsErr (y h) (z h) (δ h) t ω * z m t ω a * φ (meW y z x t ω)))
      atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun a _ => cmt_plim_mul (hd m hδm a)
      (me_ergmean hy hz hx hst herg (((hce h).mul (hcz m a)).mul hφ) (h3 a))
    simp only [zero_mul, Finset.sum_const_zero] at this
    exact this
  have l4 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b, (δhat m n ω - δ m) a *
      (δhat h n ω - δ h) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z m t ω a * z h t ω b *
        φ (meW y z x t ω))) atTop (fun _ => 0) := by
    have := setup_plim_sum Finset.univ fun a _ => setup_plim_sum Finset.univ fun b _ =>
      cmt_plim_mul (cmt_plim_mul (hd m hδm a) (hd h hδh b))
        (me_ergmean hy hz hx hst herg (((hcz m a).mul (hcz h b)).mul hφ) (h4 a b))
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  have l := cmt_plim_add (gasy_plim_sub (gasy_plim_sub l1 l2) l3) l4
  simp only [sub_zero, add_zero] at l
  refine l.congr_left fun n => Eventually.of_forall fun ω => ?_
  have er : ∀ (j : ι) (t : ℕ), y j t ω - inner ℝ (z j t ω) (δhat j n ω) =
      olsErr (y j) (z j) (δ j) t ω - ∑ a, z j t ω a * (δhat j n ω - δ j) a := fun j t => by
    rw [eq_3_5_4 (y j) (z j) (δ j) (δhat j n ω) t ω, me_inner_eq_sum]
  simp only [er]
  rw [me_resid_algebra]
  rfl

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.1** (consistent estimation of contemporaneous error cross-equation
moments, pp. 268–269) and **Analytical Exercise 6** (p. 313): under Assumptions 4.1 and 4.2,
with `E(zᵢₘzᵢₕ')` and `E(εᵢₘεᵢₕ)` finite for all `m, h` (that is, `zᵢₘ` and `εᵢₘ` square
integrable), and consistent `δ̂ₘ`, `σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ →p σₘₕ = E(εᵢₘεᵢₕ)` (4.3.1). -/
theorem prop_4_1 [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hz2 : ∀ m, MemLp (z m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) (m h : ι) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω)))
      atTop (fun _ => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω ∂P) := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  have hzc : ∀ j c, MemLp (fun ω => z j 0 ω c) 2 P := fun j c => lln_memLp_two_coord (hz2 j) c
  have h := me_resid_cross hy hz hx hst herg (δ := δ) m h (φ := fun _ => 1) measurable_const
    (by simp only [mul_one]; exact (he2 m).integrable_mul (he2 h))
    (fun c => by simp only [mul_one]; exact (he2 m).integrable_mul (hzc h c))
    (fun c => by simp only [mul_one]; exact (he2 h).integrable_mul (hzc m c))
    (fun c e => by simp only [mul_one]; exact (hzc m c).integrable_mul (hzc h e)) (hδ m) (hδ h)
  simpa using h

/-- Hayashi, (4.3.2), p. 269: `Ŝ`, whose `(m, h)` block is `(1/n)Σᵢ ε̂ᵢₘε̂ᵢₕxᵢₘxᵢₕ'` with
`ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ`. -/
noncomputable def meShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y p.1 t ω - inner ℝ (z p.1 t ω) (δhat p.1 n ω)) *
      (y q.1 t ω - inner ℝ (z q.1 t ω) (δhat q.1 n ω)) * (x p.1 t ω p.2 * x q.1 t ω q.2)

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.2** (consistent estimation of `S`, p. 269): under Assumptions 4.1,
4.2 and 4.6 with `E(gᵢgᵢ')` finite, if each `δ̂ₘ` is consistent then `Ŝ` of (4.3.2) is consistent
for `S`. -/
theorem prop_4_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (h46 : Assumption46 P z x)
    (hg2 : MemLp (meG y z x δ 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (meSmat P y z x δ) := by
  rintro ⟨m, a⟩ ⟨h, b⟩
  have hga : MemLp (fun ω => olsErr (y m) (z m) (δ m) 0 ω * x m 0 ω a) 2 P := by
    have := lln_memLp_two_coord hg2 ⟨m, a⟩
    simpa [me_G_apply, gmmG] using this
  have hgb : MemLp (fun ω => olsErr (y h) (z h) (δ h) 0 ω * x h 0 ω b) 2 P := by
    have := lln_memLp_two_coord hg2 ⟨h, b⟩
    simpa [me_G_apply, gmmG] using this
  have hxa : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w m).2.2 a :=
    (covstat_measurable_coord a).comp ((measurable_pi_apply m).snd.snd)
  have hxb : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w h).2.2 b :=
    (covstat_measurable_coord b).comp ((measurable_pi_apply h).snd.snd)
  have hres := me_resid_cross hy hz hx hst herg (δ := δ) m h (hxa.mul hxb)
    ((hga.integrable_mul hgb).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring))
    (fun c => ((hga.integrable_mul (h46 h h b c)).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring)))
    (fun c => ((hgb.integrable_mul (h46 m m a c)).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, meW]; ring)))
    (fun c e => (((h46 m m a c).integrable_mul (h46 h h b e)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, meW]; ring)))
    (hδ m) (hδ h)
  have e : ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω *
      ((meW y z x 0 ω m).2.2 a * (meW y z x 0 ω h).2.2 b) ∂P = meSmat P y z x δ ⟨m, a⟩ ⟨h, b⟩ := by
    simp only [meSmat, Matrix.of_apply, me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, meW]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [← e]
  exact hres

omit [∀ m, Fintype (kk m)] [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `Ŝ` of (4.3.2) is measurable when the `δ̂ₘ` are. -/
theorem me_measurable_Shat [∀ m, Finite (kk m)] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδ : ∀ m n, Measurable (δhat m n))
    (n : ℕ) : Measurable (meShat y z x δhat n) := by
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine Measurable.of_eval_matrix _ fun p q => ?_
  simp only [meShat, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  have hr : ∀ j : ι, Measurable fun ω => y j t ω - inner ℝ (z j t ω) (δhat j n ω) := fun j =>
    (hy j t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hz j t).prodMk (hδ j n)))
  exact ((hr p.1).mul (hr q.1)).mul (((covstat_measurable_coord p.2).comp (hx p.1 t)).mul
    ((covstat_measurable_coord q.2).comp (hx q.1 t)))

/-- Hayashi, p. 271, the **two-step efficient multiple-equation GMM** estimator: under
Assumptions 4.1–4.6, compute `Ŝ` by (4.3.2) from any consistent measurable first-step `δ̂ₘ`
(e.g. FIVE or equation-by-equation efficient GMM); then `δ̂(Ŝ⁻¹)` is consistent and
`√n(δ̂(Ŝ⁻¹) − δ) →d N(0, (Σ_xz'S⁻¹Σ_xz)⁻¹)` — "the choice of the initial estimator does not affect
the asymptotic distribution". -/
theorem mgmm_two_step {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (meSmat P y z x δ) ∧
    TendstoInMeasure P (meEst y z x (fun n ω => (meShat y z x δhat n ω)⁻¹)) atTop
      (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (meEst y z x (fun n ω => (meShat y z x δhat n ω)⁻¹) n ω - meStack δ)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  exact ⟨hS, eq_4_3_3 h h4 h5 hS
    (me_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)⟩

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Single-equation versus multiple-equation estimation

Hayashi, *Econometrics* (2000), §4.4, pp. 271–274, with Review Question 4.4.1.

* (4.4.1): equation-by-equation GMM is the multiple-equation GMM estimator with a block-diagonal
  weighting matrix — `S_xz'ŴS_xz` and `(S_xz'ŴS_xz)⁻¹S_xz'Ŵ` are block diagonal (formulas (A.5),
  (A.9)) — whenever every equation's `S_xz,m'ŴₘₘS_xz,m` is nonsingular (`me_gmmCoef_blockDiag`,
  `eq_4_4_1`); equation-by-equation 2SLS is the case `Ŵₘₘ = S_xx,m⁻¹` (`review_4_4_1`).
* **Proposition 4.3 (a)**: if every equation is just identified, equation-by-equation and
  multiple-equation GMM (any nonsingular weights) are numerically equal to the IV estimator
  `S_xz⁻¹s_xy` (`prop_4_3_a`).
* (4.4.2)–(4.4.3) and **Proposition 4.3 (b)**: if the equations are "unrelated", `S` is block
  diagonal, `S⁻¹` is the block diagonal of the `Sₘₘ⁻¹` (`eq_4_4_3`), and efficient
  equation-by-equation GMM is asymptotically equivalent to efficient multiple-equation GMM:
  `√n` times the difference `→p 0` (`prop_4_3_b`; the version with the weighting matrices is
  `eq_4_4_4_equiv`).
* (4.4.4), "joint estimation can be hazardous": if the orthogonality conditions fail,
  `plim δ̂(Ŵ) − δ = (Σ'WΣ)⁻¹Σ'W E(gᵢ)` (`eq_4_4_4`); with block-diagonal `W` (equation-by-equation
  GMM) the bias of an equation whose own orthogonality conditions hold is zero
  (`eq_4_4_4_ebe`). That the bias of the other equations can be nonzero under joint estimation
  is Analytical Exercise 9 (`Exercises`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Block-diagonal weighting matrices -/

/-- The `m`-th block `vₘ` of a stacked vector, as a vector of `ℝ^{Kₘ}`. -/
def meBlock (v : EuclideanSpace ℝ (Σ m, kk m)) (m : ι) : EuclideanSpace ℝ (kk m) :=
  WithLp.toLp 2 fun a => v ⟨m, a⟩

/-- Hayashi, (4.4.1), p. 271: the equation-by-equation GMM estimator, the stack of the
single-equation estimators `δ̂ₘ(Ŵₘₘ) = (S_xz,m'ŴₘₘS_xz,m)⁻¹S_xz,m'Ŵₘₘs_xy,m`. -/
noncomputable def meEbe (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  WithLp.toLp 2 fun p => gmmEst (y p.1) (z p.1) (x p.1) (Wm p.1) n ω p.2

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (A.5) and (A.9) as used on p. 271: for block-diagonal `A` and `W` with every
`Aₘ'WₘAₘ` nonsingular, `(A'WA)⁻¹A'W` is block diagonal with blocks `(Aₘ'WₘAₘ)⁻¹Aₘ'Wₘ`. -/
theorem me_M_blockDiag (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0) :
    ((blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A)⁻¹ *
        (blockDiagonal' A).transpose * blockDiagonal' W =
      blockDiagonal' fun m => ((A m).transpose * W m * A m)⁻¹ * (A m).transpose * W m := by
  have hM : (blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A =
      blockDiagonal' fun m => (A m).transpose * W m * A m := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  rw [hM, part_blockDiagonal_inv _ hQ, blockDiagonal'_transpose, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (4.4.1), p. 271, at the level of the moments: with block-diagonal `A = S_xz` and
`W = diag(Ŵₘₘ)`, the multiple-equation GMM formula is, block by block, the single-equation
formula `(Aₘ'ŴₘₘAₘ)⁻¹Aₘ'Ŵₘₘbₘ`, whenever every `Aₘ'ŴₘₘAₘ` is nonsingular. -/
theorem me_gmmCoef_blockDiag (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0)
    (b : EuclideanSpace ℝ (Σ m, kk m)) (p : Σ m, ll m) :
    gmmCoef (blockDiagonal' A) (blockDiagonal' W) b p =
      gmmCoef (A p.1) (W p.1) (meBlock b p.1) p.2 := by
  rw [gmmCoef, me_M_blockDiag A W hQ, me_blockDiag_mulVecE]
  rfl

omit mΩ in
omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, **(4.4.1)**, p. 271: the equation-by-equation GMM estimator with weights `Ŵₘₘ` is
the multiple-equation GMM estimator `δ̂(Ŵ)` with `Ŵ = diag(Ŵ₁₁, …, Ŵ_MM)` (on every sample on
which each `S_xz,m'ŴₘₘS_xz,m` is nonsingular): "the equation-by-equation GMM is a particular
multiple-equation GMM". -/
theorem eq_4_4_1 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω)
    (hQ : ∀ m, ((sxz (x m) (z m) n ω).transpose * Wm m n ω * sxz (x m) (z m) n ω).det ≠ 0) :
    meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω = meEbe y z x Wm n ω := by
  ext p
  rw [meEst, lgmmEst, meSxz, me_gmmCoef_blockDiag _ _ hQ]
  rfl

omit mΩ in
/-- Hayashi, **Review Question 4.4.1** (p. 274): equation-by-equation 2SLS is the
multiple-equation GMM estimator (4.2.3) with `Ŵ` block diagonal and
`Ŵₘₘ = ((1/n)Σᵢ xᵢₘxᵢₘ')⁻¹` (where the blocks `S_xz,m'S_xx,m⁻¹S_xz,m` are nonsingular). -/
theorem review_4_4_1 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (hQ : ∀ m, ((sxz (x m) (z m) n ω).transpose * (sxx (x m) n ω)⁻¹ *
      sxz (x m) (z m) n ω).det ≠ 0) :
    meEst y z x (fun n ω => blockDiagonal' fun m => (sxx (x m) n ω)⁻¹) n ω =
      WithLp.toLp 2 fun p => tsls (y p.1) (z p.1) (x p.1) n ω p.2 :=
  eq_4_4_1 y z x (fun m n ω => (sxx (x m) n ω)⁻¹) n ω hQ

/-! ### Proposition 4.3 (a): just-identified systems -/

/-- A block-diagonal matrix with nonsingular square blocks is nonsingular, with the
block-diagonal inverse. -/
theorem me_blockDiag_det_ne_zero (A : (m : ι) → Matrix (kk m) (kk m) ℝ)
    (hA : ∀ m, (A m).det ≠ 0) : (blockDiagonal' A).det ≠ 0 := by
  have h : blockDiagonal' A * blockDiagonal' (fun m => (A m)⁻¹) = 1 := by
    rw [← blockDiagonal'_mul]
    have : (fun m => A m * (A m)⁻¹) = (1 : ∀ m, Matrix (kk m) (kk m) ℝ) := by
      funext m
      exact mul_nonsing_inv (A m) (isUnit_iff_ne_zero.mpr (hA m))
    rw [this, blockDiagonal'_one]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

omit mΩ in
/-- Hayashi, **Proposition 4.3 (a)** (p. 273): if every equation is just identified
(`Lₘ = Kₘ`, `S_xz,m` square and nonsingular), the multiple-equation GMM estimator with any
nonsingular `Ŵ` equals the multiple-equation IV estimator `S_xz⁻¹s_xy`, which is the collection of
the single-equation IV estimators `S_xz,m⁻¹s_xy,m`, which equal the equation-by-equation GMM
estimators with any nonsingular `Ŵₘₘ`. -/
theorem prop_4_3_a (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω)
    (hA : ∀ m, (sxz (x m) (z m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0)
    (hWm : ∀ m, (Wm m n ω).det ≠ 0) :
    meEst y z x W n ω = mulVecE (meSxz x z n ω)⁻¹ (meSxy y x n ω) ∧
    (∀ p : Σ m, kk m, meEst y z x W n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2) ∧
    meEst y z x W n ω = meEbe y z x Wm n ω := by
  have hdet := me_blockDiag_det_ne_zero (fun m => sxz (x m) (z m) n ω) hA
  have h1 : meEst y z x W n ω = mulVecE (meSxz x z n ω)⁻¹ (meSxy y x n ω) := by
    rw [meEst, lgmmEst]
    unfold meSxz
    rw [eq_3_4_4 _ _ hdet hW]
  have h2 : ∀ p : Σ m, kk m, meEst y z x W n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2 := fun p => by
    rw [h1, meSxz, part_blockDiagonal_inv _ hA, me_blockDiag_mulVecE]
    rfl
  refine ⟨h1, h2, ?_⟩
  ext p
  rw [h2 p]
  simp only [meEbe, gmmEst, eq_3_4_4 _ _ (hA p.1) (hWm p.1)]

/-! ### Proposition 4.3 (b): unrelated equations -/

omit [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] in
omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] in
/-- Block-diagonal random matrices converge in probability when their blocks do (Hayashi
(4.4.2), p. 272). -/
theorem me_plim_blockDiag {P : Measure Ω} {W : (m : ι) → ℕ → Ω → Matrix (kk m) (ll m) ℝ}
    {W₀ : (m : ι) → Matrix (kk m) (ll m) ℝ} (hW : ∀ m, PlimMat P (W m) (W₀ m)) :
    PlimMat P (fun n ω => blockDiagonal' fun m => W m n ω) (blockDiagonal' W₀) := by
  rintro ⟨m, a⟩ ⟨m', b⟩
  by_cases hmh : m = m'
  · subst hmh
    simp only [blockDiagonal'_apply_eq]
    exact hW m a b
  · simp only [blockDiagonal'_apply_ne _ _ _ hmh]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] in
/-- The diagonal blocks `Sₘₘ` of a positive definite `S` are positive definite. -/
theorem me_partBlock_posDef {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef) (m : ι) :
    (partBlock S m m).PosDef :=
  hS.submatrix (e := Sigma.mk m) sigma_mk_injective

/-- Hayashi, **(4.4.3)**, p. 272: if the equations are "unrelated", `E(εᵢₘεᵢₕxᵢₘxᵢₕ') = 0` for
`m ≠ h`, then `S` is block diagonal, `S = diag(S₁₁, …, S_MM)`, and (for `S` positive definite)
`S⁻¹ = diag(S₁₁⁻¹, …, S_MM⁻¹)`, the probability limit (4.4.2) of the efficient
equation-by-equation weighting matrix. -/
theorem eq_4_4_3 {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef)
    (hunrel : ∀ m h, m ≠ h → partBlock S m h = 0) :
    S = blockDiagonal' (fun m => partBlock S m m) ∧
      S⁻¹ = blockDiagonal' (fun m => (partBlock S m m)⁻¹) := by
  have hS' : S = blockDiagonal' (fun m => partBlock S m m) := by
    ext ⟨m, a⟩ ⟨m', b⟩
    by_cases hmh : m = m'
    · subst hmh
      simp [partBlock]
    · rw [blockDiagonal'_apply_ne _ _ _ hmh]
      exact congrFun (congrFun (hunrel m m' hmh) a) b
  refine ⟨hS', ?_⟩
  conv_lhs => rw [hS']
  exact part_blockDiagonal_inv _ fun m => (me_partBlock_posDef hS m).det_pos.ne'

/-- Hayashi, p. 272 and Review Question 3.5.3, the step to (4.4.4): if the equations are
unrelated and `Ŵ = diag(Ŵ₁₁, …, Ŵ_MM)` with `Ŵₘₘ →p Sₘₘ⁻¹` (efficient equation-by-equation
weighting), then `Ŵ − Ŝ⁻¹ →p 0` for consistent `Ŝ`, and
`√n δ̂(Ŵ) − √n δ̂(Ŝ⁻¹) →p 0`. -/
theorem eq_4_4_4_equiv {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω -
        √(n : ℝ) • meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have hL := me_linGMM h h4 h5
  have hS' := eq_4_4_3 hL.S_posDef hunrel
  have h1 : PlimMat P (fun n ω => blockDiagonal' fun m => Wm m n ω) (meSmat P y z x δ)⁻¹ := by
    rw [hS'.2]
    exact me_plim_blockDiag hWm
  exact lgmm_equiv hL h1 (cmt_plimMat_inv hS hL.S_posDef.det_pos.ne')
    (lgmm_G_posDef hL).det_pos.ne'

/-- `S_xz,m'ŴₘₘS_xz,m` is nonsingular with probability approaching one when `Ŵₘₘ →p Sₘₘ⁻¹`. -/
theorem me_prob_block_singular {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹) (m : ι) :
    Tendsto (fun n => P {ω | ((sxz (x m) (z m) n ω).transpose * Wm m n ω *
      sxz (x m) (z m) n ω).det = 0}) atTop (𝓝 0) := by
  obtain ⟨hst, herg⟩ := me_erg_eq h m
  have hA := gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m)
  have hpd := me_partBlock_posDef (me_smat_posDef h5) m
  exact review_3_4_5 hA (hWm m) (gasy_QW_posDef hpd.inv (h4 m)).det_pos.ne'

/-- Hayashi, **Proposition 4.3 (b)** (p. 273): if the equations are "unrelated" in the sense of
(4.4.3), the efficient equation-by-equation GMM estimator (each equation estimated by
single-equation GMM with `Ŵₘₘ →p Sₘₘ⁻¹`) and the efficient multiple-equation GMM estimator
`δ̂(Ŝ⁻¹)` are asymptotically equivalent: `√n` times their difference converges to zero in
probability. -/
theorem prop_4_3_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (meEbe y z x Wm n ω -
      meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω)) atTop 0 := by
  have h1 := eq_4_4_4_equiv h h4 h5 hunrel hWm hS
  -- the two estimators differ only where some block is singular
  have hbad : Tendsto (fun (n : ℕ) => P {ω | √(n : ℝ) • meEbe y z x Wm n ω -
      √(n : ℝ) • meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω ≠ 0}) atTop
      (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) =>
      me_prob_block_singular h h4 h5 hWm m
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hne
    push Not at hne
    apply hω
    rw [eq_4_4_1 y z x Wm n ω hne, sub_self]
  have h2 := setup_tendstoInMeasure_of_ne_zero hbad
  have h3 := cmt_plim_add (β := 0) (γ := 0) h2 h1
  rw [add_zero] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [smul_sub]
  abel

/-! ### Misspecification: (4.4.4) -/

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Without the orthogonality conditions, `ḡ →p E(gᵢ)` under Assumption 4.2 when `E(gᵢ)`
exists (the ergodic theorem). -/
theorem me_plim_gbar_mean {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hint : Integrable (meG y z x δ 0) P) :
    TendstoInMeasure P (meGbar y z x δ) atTop (fun _ => ∫ ω, meG y z x δ 0 ω ∂P) :=
  (theorem_14_9 (fun t => (me_measurable_Gmap δ).comp (me_measurable_W hy hz hx t))
    (stat_comp (me_measurable_W hy hz hx) hst (me_measurable_Gmap δ))
    (erg_comp herg (me_measurable_Gmap δ)) hint).2

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, **(4.4.4)**, p. 274: if the orthogonality conditions fail (for instance only for
the `M`-th equation, `E(x_{iM}ε_{iM}) ≠ 0`), then under Assumption 4.2, `S_xz →p Σ_xz` and
`Ŵ →p W` (`Σ_xz'WΣ_xz` nonsingular), `plim δ̂(Ŵ) − δ = (Σ_xz'WΣ_xz)⁻¹Σ_xz'W E(gᵢ)`, where `E(gᵢ)`
stacks the `E(xᵢₘεᵢₘ)`. -/
theorem eq_4_4_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hint : Integrable (meG y z x δ 0) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hW : PlimMat P W W₀) (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (meEst y z x W) atTop (fun _ => meStack δ +
      mulVecE (((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z)⁻¹ *
        (meSigmaXZ P x z).transpose * W₀) (∫ ω, meG y z x δ 0 ω ∂P)) := by
  have hA : PlimMat P (meSxz x z) (meSigmaXZ P x z) := by
    classical
    rintro ⟨m, a⟩ ⟨m', b⟩
    by_cases hmh : m = m'
    · subst hmh
      simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_eq]
      exact gset_plim_sxz' (hy m) (hz m) (hx m)
        (stat_comp (me_measurable_W hy hz hx) hst (measurable_pi_apply m))
        (erg_comp herg (measurable_pi_apply m)) (hxz m) a b
    · simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_ne _ _ _ hmh]
      exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  exact lgmm_bias (eq_4_2_5 y z x δ) hA (me_plim_gbar_mean hy hz hx hst herg hint) hW hQ

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, p. 274: "this problem does not arise for the equation-by-equation GMM which
constrains `Ŵ` to be block diagonal": with `W = diag(Wₘₘ)` (each `Σ_xz,m'WₘₘΣ_xz,m`
nonsingular) the asymptotic bias `(Σ'WΣ)⁻¹Σ'W E(gᵢ)` of (4.4.4) in equation `m` is
`(Σₘ'WₘₘΣₘ)⁻¹Σₘ'Wₘₘ E(xᵢₘεᵢₘ)`, zero whenever equation `m`'s own orthogonality conditions hold. -/
theorem eq_4_4_4_ebe (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0)
    (g₀ : EuclideanSpace ℝ (Σ m, kk m)) (m : ι) (hm : meBlock g₀ m = 0) (j : ll m) :
    mulVecE (((blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A)⁻¹ *
      (blockDiagonal' A).transpose * blockDiagonal' W) g₀ ⟨m, j⟩ = 0 := by
  rw [me_M_blockDiag A W hQ, me_blockDiag_mulVecE]
  have e : (fun a => g₀ ⟨m, a⟩) = 0 := funext fun a => congrFun (congrArg WithLp.ofLp hm) a
  simp only at e ⊢
  rw [e, Matrix.mulVec_zero, Pi.zero_apply]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditional homoskedasticity and the FIVE estimator

Hayashi, *Econometrics* (2000), §4.5, pp. 274–276.

* (4.5.1)–(4.5.2): under Assumption 4.7 the `(m, h)` block of `S` is `σₘₕE(xᵢₘxᵢₕ')`
  (`eq_4_5_1`, `eq_4_5_2`), with `σₘₕ = E(εᵢₘεᵢₕ)` (`homo_sigma_eq`).
* p. 275, "since by Assumption 4.5 `S` is finite, this decomposition implies that `E(xᵢₘxᵢₕ')`
  exists and is finite": proved (`homo_x_memLp`, `homo_xx_integrable`), with `σₘₘ > 0`
  (`homo_sigma_pos`) and `E(xᵢₘxᵢₘ')` positive definite (`homo_sigmaXX_posDef`).
* (4.5.3)–(4.5.4): the FIVE estimate of `S` (`fiveShat`, from `σ̂ₘₕ`, `meSigmaHat`) and the FIVE
  estimator `δ̂_FIVE = δ̂(Ŝ⁻¹)` (`fiveEst`).
* **Proposition 4.4** (a)–(d) (`prop_4_4_a`–`prop_4_4_d`), with the usual first step, the
  equation-by-equation 2SLS estimator, consistent (`five_tsls_consistent`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Definitions -/

/-- Hayashi, (4.5.6), p. 277: `Σ = E(εᵢεᵢ')`, the `M × M` matrix of the `σₘₕ = E(εᵢₘεᵢₕ)`. -/
noncomputable def meSigma (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) :
    Matrix ι ι ℝ :=
  Matrix.of fun m h => ∫ ω, olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω ∂P

/-- Hayashi, (4.5.4) and (4.5.7), pp. 275–277: `Σ̂`, the matrix of
`σ̂ₘₕ = (1/n)Σᵢ ε̂ᵢₘε̂ᵢₕ` with `ε̂ᵢₘ = yᵢₘ − zᵢₘ'δ̂ₘ`. -/
noncomputable def meSigmaHat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun m h => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y m t ω - inner ℝ (z m t ω) (δhat m n ω)) * (y h t ω - inner ℝ (z h t ω) (δhat h n ω))

/-- The sample cross moments `(1/n)Σᵢ xᵢₘxᵢₕ'` of the instruments, as a partitioned matrix. -/
noncomputable def meSxx (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x p.1 t ω p.2 * x q.1 t ω q.2

/-- The population cross moments `E(xᵢₘxᵢₕ')` of the instruments, as a partitioned matrix. -/
noncomputable def meSigmaXX (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => ∫ ω, x p.1 0 ω p.2 * x q.1 0 ω q.2 ∂P

/-- Hayashi, (4.5.2), p. 275: the matrix whose `(m, h)` block is `σₘₕE(xᵢₘxᵢₕ')`. -/
noncomputable def homoS (σ : Matrix ι ι ℝ) (X : Matrix (Σ m, kk m) (Σ m, kk m) ℝ) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  Matrix.of fun p q => σ p.1 q.1 * X p q

/-- Hayashi, (4.5.3), p. 275: the FIVE estimate of `S`, whose `(m, h)` block is
`σ̂ₘₕ·(1/n)Σᵢ xᵢₘxᵢₕ'`. -/
noncomputable def fiveShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ m, kk m) (Σ m, kk m) ℝ :=
  homoS (meSigmaHat y z δhat n ω) (meSxx x n ω)

/-- Hayashi, p. 276: the FIVE estimator `δ̂_FIVE = δ̂(Ŝ⁻¹)` with `Ŝ` of (4.5.3). -/
noncomputable def fiveEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  meEst y z x (fun n ω => (fiveShat y z x δhat n ω)⁻¹) n ω

/-! ### (4.5.1)–(4.5.2) -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumption 4.7, `E(εᵢₘεᵢₕ) = σₘₕ` by the law of total expectations,
i.e. `Σ = (σₘₕ)`. -/
theorem homo_sigma_eq {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h47 : Assumption47 P y z x δ σ) :
    meSigma P y z δ = σ := by
  ext m h
  have hm : MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω)) inferInstance ≤ mΩ :=
    ((hx m 0).prodMk (hx h 0)).comap_le
  simp only [meSigma, Matrix.of_apply]
  rw [← integral_condExp hm, integral_congr_ae (h47 m h 0).2]
  simp

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.1)**, p. 275: under Assumptions 4.5 (`E(gᵢgᵢ')` finite) and 4.7,
`E(εᵢₘεᵢₕxᵢₘₐxᵢₕᵦ) = σₘₕE(xᵢₘₐxᵢₕᵦ)` — by the law of total expectations, linearity of conditional
expectations and conditional homoskedasticity. -/
theorem eq_4_5_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (hg2 : MemLp (meG y z x δ 0) 2 P)
    (h47 : Assumption47 P y z x δ σ) (p q : Σ m, kk m) :
    meSmat P y z x δ p q = σ p.1 q.1 * ∫ ω, x p.1 0 ω p.2 * x q.1 0 ω q.2 ∂P := by
  obtain ⟨m, a⟩ := p
  obtain ⟨h, b⟩ := q
  have hm : MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω)) inferInstance ≤ mΩ :=
    ((hx m 0).prodMk (hx h 0)).comap_le
  have hc := comap_measurable (m := (inferInstance : MeasurableSpace
    (EuclideanSpace ℝ (kk m) × EuclideanSpace ℝ (kk h)))) (fun ω => (x m 0 ω, x h 0 ω))
  have hab : StronglyMeasurable[MeasurableSpace.comap (fun ω => (x m 0 ω, x h 0 ω))
      inferInstance] fun ω => x m 0 ω a * x h 0 ω b :=
    (((covstat_measurable_coord a).comp hc.fst).mul
      ((covstat_measurable_coord b).comp hc.snd)).stronglyMeasurable
  have he : (fun ω => meG y z x δ 0 ω ⟨m, a⟩ * meG y z x δ 0 ω ⟨h, b⟩) =
      (fun ω => x m 0 ω a * x h 0 ω b) *
        fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω := by
    funext ω
    simp only [me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x m 0 ω a * x h 0 ω b) *
      fun ω => olsErr (y m) (z m) (δ m) 0 ω * olsErr (y h) (z h) (δ h) 0 ω) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 _).integrable_mul (lln_memLp_two_coord hg2 _)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod (h47 m h 0).1
  simp only [meSmat, Matrix.of_apply]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(h47 m h 0).2] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.2)**, p. 275: under Assumptions 4.5 and 4.7, `S` is the matrix whose
`(m, h)` block is `σₘₕE(xᵢₘxᵢₕ')`. -/
theorem eq_4_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (hg2 : MemLp (meG y z x δ 0) 2 P)
    (h47 : Assumption47 P y z x δ σ) : meSmat P y z x δ = homoS σ (meSigmaXX P x) := by
  ext p q
  rw [eq_4_5_1 hx hg2 h47 p q]
  rfl

/-! ### Moments implied by Assumptions 4.5 and 4.7 -/

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7, `σₘₘ E(xᵢₘₐ²) > 0` for every instrument
(the diagonal of the positive definite `S`), so `σₘₘ > 0` whenever equation `m` has an
instrument. -/
theorem homo_diag_pos {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) (a : kk m) :
    0 < σ m m * ∫ ω, x m 0 ω a * x m 0 ω a ∂P := by
  have h := (me_smat_posDef h5).diag_pos (i := ⟨m, a⟩)
  rwa [eq_4_5_1 hx h5.g_sq h47] at h

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: `σₘₘ = E(εᵢₘ²) > 0` for an equation with at least one instrument. -/
theorem homo_sigma_pos {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) (a : kk m) : 0 < σ m m := by
  have h := homo_diag_pos hx h5 h47 m a
  have hσ : 0 ≤ σ m m := by
    rw [← homo_sigma_eq hx h47]
    exact integral_nonneg fun ω => mul_self_nonneg _
  have hx2 : 0 ≤ ∫ ω, x m 0 ω a * x m 0 ω a ∂P := integral_nonneg fun ω => mul_self_nonneg _
  rcases hσ.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h
    exact absurd h (lt_irrefl 0)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: "since by Assumption 4.5 `S` is finite, this decomposition implies that
`E(xᵢₘxᵢₕ')` exists and is finite": under Assumptions 4.5 and 4.7 every `xᵢₘ` is square
integrable. -/
theorem homo_x_memLp {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) : MemLp (x m 0) 2 P := by
  refine (memLp_piLp_iff).2 fun a => ?_
  have h := homo_diag_pos hx h5 h47 m a
  have hne : (∫ ω, x m 0 ω a * x m 0 ω a ∂P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl 0 h
  have hint : Integrable (fun ω => x m 0 ω a * x m 0 ω a) P := by
    by_contra hn
    exact hne (integral_undef hn)
  have hmeas : AEStronglyMeasurable (fun ω => x m 0 ω a) P :=
    ((covstat_measurable_coord a).comp (hx m 0)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact hint.congr (Eventually.of_forall fun ω => by simp only; ring)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7 every cross moment `E(xᵢₘₐxᵢₕᵦ)` exists. -/
theorem homo_xx_integrable {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (p q : Σ m, kk m) :
    Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P :=
  (lln_memLp_two_coord (homo_x_memLp hx h5 h47 p.1) p.2).integrable_mul
    (lln_memLp_two_coord (homo_x_memLp hx h5 h47 q.1) q.2)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 275: under Assumptions 4.5 and 4.7, `E(xᵢₘxᵢₘ')` is positive definite (the
`(m, m)` block `σₘₘE(xᵢₘxᵢₘ')` of `S` is positive definite). -/
theorem homo_sigmaXX_posDef {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ m t, Measurable (x m t)) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (m : ι) : (sigmaXX P (x m)).PosDef := by
  by_cases hk : IsEmpty (kk m)
  · exact Matrix.PosDef.of_dotProduct_mulVec_pos
      ((loewner_isHermitian_iff _).2 (ols_sigmaXX_transpose P (x m)))
      fun v hv => absurd (Subsingleton.elim v 0) hv
  · obtain ⟨a⟩ := not_isEmpty_iff.1 hk
    have hσ := homo_sigma_pos hx h5 h47 m a
    have hblk := me_partBlock_posDef (me_smat_posDef h5) m
    have e : partBlock (meSmat P y z x δ) m m = σ m m • sigmaXX P (x m) := by
      ext a b
      simp only [partBlock, eq_4_5_1 hx h5.g_sq h47, sigmaXX, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
    rw [e] at hblk
    have := hblk.smul (inv_pos.2 hσ)
    rwa [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul] at this

/-! ### Proposition 4.4 -/

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- Under Assumption 4.7 (which presupposes `E(εᵢₘ²)`), each `εᵢₘ` is square integrable. -/
theorem homo_err_memLp {P : Measure Ω} {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hy : ∀ m t, Measurable (y m t)) (hz : ∀ m t, Measurable (z m t))
    (h47 : Assumption47 P y z x δ σ) (m : ι) : MemLp (olsErr (y m) (z m) (δ m) 0) 2 P := by
  have hmeas := (setup_measurable_err (hy m) (hz m) (δ m) 0).aestronglyMeasurable (μ := P)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact (h47 m m 0).1.congr (Eventually.of_forall fun ω => by simp only; ring)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.4 (a)** (p. 276): under Assumptions 4.1–4.5 and 4.7 with
`E(zᵢₘzᵢₕ')` finite (footnote 3: needed for `σ̂ₘₕ` to be consistent, Proposition 4.1), and
consistent `δ̂ₘ`, the FIVE estimate (4.5.3) is consistent: `Ŝ →p S`. -/
theorem prop_4_4_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ)
    (h47 : Assumption47 P y z x δ σ) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fiveShat y z x δhat) (meSmat P y z x δ) := by
  intro p q
  have hσ := prop_4_1 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2
    (homo_err_memLp h.meas_y h.meas_z h47) hδ p.1 q.1
  have hxm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.2 p.2 * (w q.1).2.2 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.snd)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.snd))
  have hxx := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hxm
    (homo_xx_integrable h.meas_x h5 h47 p q)
  have hprod := cmt_plim_mul hσ hxx
  rw [eq_4_5_1 h.meas_x h5.g_sq h47, ← homo_sigma_eq h.meas_x h47]
  exact hprod

omit [∀ m, Fintype (kk m)] [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- The FIVE estimate (4.5.3) is measurable when the first-step `δ̂ₘ` are. -/
theorem five_measurable_Shat [∀ m, Finite (kk m)] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδ : ∀ m n, Measurable (δhat m n))
    (n : ℕ) : Measurable (fiveShat y z x δhat n) := by
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  refine Measurable.of_eval_matrix _ fun p q => ?_
  simp only [fiveShat, homoS, meSigmaHat, meSxx, Matrix.of_apply]
  have hr : ∀ (j : ι) (t : ℕ), Measurable fun ω => y j t ω - inner ℝ (z j t ω) (δhat j n ω) :=
    fun j t => (hy j t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hz j t).prodMk (hδ j n)))
  exact (measurable_const.mul (Finset.measurable_sum _ fun t _ => (hr p.1 t).mul (hr q.1 t))).mul
    (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      ((covstat_measurable_coord p.2).comp (hx p.1 t)).mul
        ((covstat_measurable_coord q.2).comp (hx q.1 t))))

/-- Hayashi, **Proposition 4.4 (b)** (p. 276): under the hypotheses of (a) with measurable
`δ̂ₘ`, `δ̂_FIVE = δ̂(Ŝ⁻¹)` is consistent and asymptotically normal with
`Avar(δ̂_FIVE) = (Σ_xz'S⁻¹Σ_xz)⁻¹` (4.3.3), and efficient: this is the lower bound of
Proposition 3.5 for every multiple-equation GMM estimator. -/
theorem prop_4_4_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInMeasure P (fiveEst y z x δhat) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fiveEst y z x δhat n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹) ∧
    (∀ W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ, W.transpose = W →
      ((meSigmaXZ P x z).transpose * W * meSigmaXZ P x z).det ≠ 0 →
      (sandwich (meSigmaXZ P x z) W (meSmat P y z x δ) -
        ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹).PosSemidef) :=
  ⟨(eq_4_3_3 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
      (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)).1,
    (eq_4_3_3 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
      (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)).2,
    (mgmm_prop_3_5 x z h4 (me_smat_posDef h5)).1⟩

/-- Hayashi, **Proposition 4.4 (c)** (p. 276): the estimated asymptotic variance (4.3.4),
`(S_xz'Ŝ⁻¹S_xz)⁻¹` with the FIVE `Ŝ`, is consistent for `Avar(δ̂_FIVE)`. -/
theorem prop_4_4_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fun n ω => ((meSxz x z n ω).transpose * (fiveShat y z x δhat n ω)⁻¹ *
      meSxz x z n ω)⁻¹) ((meSigmaXZ P x z).transpose * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  (eq_4_3_4 h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)).2

/-- Hayashi, **Proposition 4.4 (d)** (Sargan's statistic, p. 276): with `Σₘ Kₘ > Σₘ Lₘ`,
`J(δ̂_FIVE, Ŝ⁻¹) = n·gₙ(δ̂_FIVE)'Ŝ⁻¹gₙ(δ̂_FIVE) →d χ²(Σₘ(Kₘ − Lₘ))` (`mgmm_df`). -/
theorem prop_4_4_d {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ m, kk m))
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInDistribution (lgmmJ (meSxz x z) (fiveShat y z x δhat) (fiveShat y z x δhat)
      (meSxy y x)) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ m, kk m) - Fintype.card (Σ m, ll m))) :=
  mgmm_jtest hKL h h4 h5 (prop_4_4_a h h5 h47 hz2 hδ)
    (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm)

/-- Hayashi, p. 276: "usually, the initial estimator `δ̂ₘ` needed to calculate `Ŝ` is the 2SLS
estimator": under Assumptions 4.1–4.5 and 4.7, equation-by-equation 2SLS is measurable and
consistent (Proposition 3.9(a) for each equation, with `E(xᵢₘxᵢₘ')` finite and nonsingular by
`homo_x_memLp` and `homo_sigmaXX_posDef`). -/
theorem five_tsls_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ) (m : ι) :
    (∀ n, Measurable (tsls (y m) (z m) (x m) n)) ∧
      TendstoInMeasure P (tsls (y m) (z m) (x m)) atTop (fun _ => δ m) :=
  ⟨fun n => gset_measurable_gmmEst (h.meas_y m) (h.meas_z m) (h.meas_x m)
      (fun n => setup_measurable_inv.comp (setup_measurable_sxx (h.meas_x m) n)) n,
    (prop_3_9_a (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
      (homo_sigmaXX_posDef h.meas_x h5 h47 m).det_pos.ne').1⟩

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# 3SLS, SUR and the multivariate regression

Hayashi, *Econometrics* (2000), §4.5, pp. 276–283.

With a common set of `K` instruments `xᵢₘ = xᵢ`, the stacked moment index `Σ m, Kₘ` is
`Σ (_ : ι), k`; a Kronecker product `Σ ⊗ B` is the partitioned matrix with `(m, h)` block
`σₘₕB` (`kronS`, equal to Mathlib's `Σ ⊗ₖ B` after the reindexing `Σ (_ : ι), k ≃ ι × k`,
`kronS_reindex`, the content of Hayashi's (A.11)–(A.15)).

* **3SLS**: (4.5.8) `gᵢ = εᵢ ⊗ xᵢ` (`eq_4_5_8`); (4.5.9) `S = Σ ⊗ E(xᵢxᵢ')`, with `Σ` and
  `E(xᵢxᵢ')` nonsingular (`eq_4_5_9`, `tsls_nonsingular`); (4.5.10) `Ŝ = Σ̂ ⊗ S_xx` is the FIVE
  `Ŝ` (`eq_4_5_10`) and `Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`; (4.5.11) `Ŵₘₕ = σ̂ᵐʰS_xx⁻¹` (`eq_4_5_11`);
  (4.5.12)–(4.5.14) the 3SLS normal equations with `Âₘₕ` and `ĉₘₕ` (`eq_4_5_12`);
  (4.5.15)–(4.5.17) `Avar(δ̂_3SLS)` with `Aₘₕ` (`eq_4_5_15`); **Proposition 4.5** (a)–(c)
  (`prop_4_5_a`–`prop_4_5_c`), with the first step 2SLS.
* **SUR** (`xᵢ` the union of the `zᵢₘ`, encoded as `zᵢₘ = Dₘ'xᵢ`): the "disappearance of `x`"
  (4.5.13′), (4.5.14′), (4.5.16′) (`eq_4_5_13'`, `eq_4_5_14'`, `eq_4_5_16'`); 2SLS is OLS
  (`sur_tsls_ols`); `E(zᵢₘzᵢₕ')` finite is implied (`sur_z_memLp`); **Proposition 4.6** (a)–(c)
  (`prop_4_6_a`–`prop_4_6_c`) with the first step OLS.
* **Multivariate regression** (`zᵢₘ = xᵢ`): SUR, and multiple-equation GMM with any weighting
  matrix, is equation-by-equation OLS (`mvr_ols`); (4.5.22)–(4.5.23)
  `Avar(δ̂) = Σ ⊗ E(xᵢxᵢ')⁻¹` (`eq_4_5_22`, `eq_4_5_23`); and, for SUR versus OLS, the equations
  are "unrelated" iff `σₘₕ = 0` (`sur_unrelated_iff`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators
open scoped Kronecker

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Kronecker products in partitioned form -/

/-- Hayashi, (A.11), as used in (4.5.9): `Σ ⊗ B` as the partitioned matrix with `(m, h)` block
`σₘₕB`. -/
def kronS (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ :=
  Matrix.of fun p q => Sg p.1 q.1 * B p.2 q.2

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- `kronS Σ B` is Mathlib's Kronecker product `Σ ⊗ₖ B` after reindexing `Σ (_ : ι), k ≃ ι × k`. -/
theorem kronS_reindex (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    reindex (Equiv.sigmaEquivProd ι k) (Equiv.sigmaEquivProd ι k) (kronS Sg B) = Sg ⊗ₖ B := by
  ext ⟨m, a⟩ ⟨h, b⟩
  simp [kronS]

omit [DecidableEq ι] [DecidableEq k] in
/-- Hayashi, (A.13): `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`, in partitioned form. -/
theorem kronS_mul (A C : Matrix ι ι ℝ) (B D : Matrix k k ℝ) :
    kronS A B * kronS C D = kronS (A * C) (B * D) := by
  ext p q
  simp only [kronS, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype ι] [Fintype k] in
/-- `I ⊗ I = I` in partitioned form. -/
theorem kronS_one : kronS (1 : Matrix ι ι ℝ) (1 : Matrix k k ℝ) = 1 := by
  ext ⟨m, a⟩ ⟨h, b⟩
  simp only [kronS, Matrix.of_apply, Matrix.one_apply]
  by_cases hmh : m = h
  · subst hmh
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hmh]

/-- Hayashi, (A.15) (Theorem A.7.7): `(Σ ⊗ B)⁻¹ = Σ⁻¹ ⊗ B⁻¹` for nonsingular `Σ`, `B`. -/
theorem kronS_inv {Sg : Matrix ι ι ℝ} {B : Matrix k k ℝ} (hS : Sg.det ≠ 0) (hB : B.det ≠ 0) :
    (kronS Sg B)⁻¹ = kronS Sg⁻¹ B⁻¹ := by
  apply inv_eq_right_inv
  rw [kronS_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB), kronS_one]

/-- Hayashi, (A.14) (Theorem A.7.6): `det(Σ ⊗ B) = (det Σ)^K (det B)^M`. -/
theorem kronS_det (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (kronS Sg B).det = Sg.det ^ Fintype.card k * B.det ^ Fintype.card ι := by
  rw [← det_reindex_self (Equiv.sigmaEquivProd ι k), kronS_reindex, theorem_A_7_6]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, (4.5.11) in matrix form: the `(m, h)` block of `Σ ⊗ B` is `σₘₕB`. -/
theorem kronS_partBlock (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) (m h : ι) :
    partBlock (kronS Sg B) m h = Sg m h • B := by
  ext a b
  simp [partBlock, kronS]

omit [Fintype ι] [Fintype k] [DecidableEq k] in
/-- `I_M ⊗ B` is block diagonal with all blocks `B`. -/
theorem kronS_one_left (B : Matrix k k ℝ) :
    kronS (1 : Matrix ι ι ℝ) B = blockDiagonal' fun _ => B := by
  ext ⟨m, a⟩ ⟨h, b⟩
  by_cases hmh : m = h
  · subst hmh
    simp [kronS]
  · simp [kronS, Matrix.one_apply, hmh, blockDiagonal'_apply_ne _ _ _ hmh]

/-! ### 3SLS (common instruments) -/

omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [Fintype k] [DecidableEq k] in
/-- Hayashi, **(4.5.8)**, p. 277: with common instruments `xᵢₘ = xᵢ`, `gᵢ = εᵢ ⊗ xᵢ`: the
`(m, a)` entry of `gᵢ` is `εᵢₘxᵢₐ`. -/
theorem eq_4_5_8 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) (t : ℕ) (ω : Ω)
    (m : ι) (a : k) :
    meG (kk := fun _ => k) y z (fun _ => xc) δ t ω ⟨m, a⟩ =
      olsErr (y m) (z m) (δ m) t ω * xc t ω a := by
  rw [me_G_apply]
  simp [gmmG]

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, **(4.5.9)**, p. 277: with common instruments, under Assumptions 4.5 and 4.7,
`S = Σ ⊗ E(xᵢxᵢ')`. -/
theorem eq_4_5_9 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (hg2 : MemLp (meG (kk := fun _ => k) y z (fun _ => xc) δ 0) 2 P)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ) :
    meSmat (kk := fun _ => k) P y z (fun _ => xc) δ = kronS σ (sigmaXX P xc) := by
  ext p q
  rw [eq_4_5_1 (fun _ => hx) hg2 h47]
  rfl

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, p. 277: the Kronecker decomposition (4.5.9) and the nonsingularity of `S`
(Assumption 4.5) imply that both `Σ` and `E(xᵢxᵢ')` are nonsingular (with at least one equation
and one instrument). -/
theorem tsls_nonsingular [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ) :
    σ.det ≠ 0 ∧ (sigmaXX P xc).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_4_5_9 hx h5.g_sq h47, kronS_det] at h
  exact ⟨fun h0 => h (by rw [h0, zero_pow Fintype.card_ne_zero, zero_mul]),
    fun h0 => h (by rw [h0, zero_pow Fintype.card_ne_zero, mul_zero])⟩

/-- Hayashi, (4.5.10), p. 277: the 3SLS estimate `Ŝ = Σ̂ ⊗ (1/n)Σᵢ xᵢxᵢ'`. -/
noncomputable def tslsShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ :=
  kronS (meSigmaHat y z δhat n ω) (sxx xc n ω)

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.10)**, p. 277: with common instruments the FIVE estimate (4.5.3) is
`Ŝ = Σ̂ ⊗ S_xx`, and `Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹` when `Σ̂` and `S_xx` are nonsingular. -/
theorem eq_4_5_10 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) :
    fiveShat (kk := fun _ => k) y z (fun _ => xc) δhat n ω = tslsShat y z xc δhat n ω ∧
    ((meSigmaHat y z δhat n ω).det ≠ 0 → (sxx xc n ω).det ≠ 0 →
      (tslsShat y z xc δhat n ω)⁻¹ = kronS (meSigmaHat y z δhat n ω)⁻¹ (sxx xc n ω)⁻¹) := by
  refine ⟨?_, fun h1 h2 => kronS_inv h1 h2⟩
  ext p q
  simp [fiveShat, homoS, tslsShat, kronS, meSxx, setup_sxx_apply]

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.11)**, p. 278: `Ŵₘₕ` (the `(m, h)` block of `Ŵ = Ŝ⁻¹`) is
`σ̂ᵐʰ·((1/n)Σᵢ xᵢxᵢ')⁻¹`, `σ̂ᵐʰ` the `(m, h)` element of `Σ̂⁻¹`. -/
theorem eq_4_5_11 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (h1 : (meSigmaHat y z δhat n ω).det ≠ 0) (h2 : (sxx xc n ω).det ≠ 0)
    (m h : ι) :
    partBlock (tslsShat y z xc δhat n ω)⁻¹ m h =
      (meSigmaHat y z δhat n ω)⁻¹ m h • (sxx xc n ω)⁻¹ := by
  rw [(eq_4_5_10 y z xc δhat n ω).2 h1 h2, kronS_partBlock]

/-- Hayashi, (4.5.13), p. 278: `Âₘₕ = ((1/n)Σᵢ zᵢₘxᵢ')((1/n)Σᵢ xᵢxᵢ')⁻¹((1/n)Σᵢ xᵢzᵢₕ')`. -/
noncomputable def tslsAhat (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m h : ι) : Matrix (ll m) (ll h) ℝ :=
  (sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹ * sxz xc (z h) n ω

/-- Hayashi, (4.5.14), p. 278: `ĉₘₕ = ((1/n)Σᵢ zᵢₘxᵢ')((1/n)Σᵢ xᵢxᵢ')⁻¹((1/n)Σᵢ xᵢyᵢₕ)`. -/
noncomputable def tslsChat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m h : ι) : ll m → ℝ :=
  ((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ (sxy (y h) xc n ω).ofLp

omit mΩ [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.12)–(4.5.14)** and (4.5.17), p. 278: with `Ŵ = Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`, the
`(m, h)` block of `S_xz'ŴS_xz` (the inverse of the estimated `Avar`, (4.5.17)) is `σ̂ᵐʰÂₘₕ` and
the `m`-th block of `S_xz'Ŵs_xy` is `Σₕ σ̂ᵐʰĉₘₕ`; the 3SLS estimator solves the normal equations
`(S_xz'ŴS_xz)δ̂_3SLS = S_xz'Ŵs_xy` (when `S_xz'ŴS_xz` is nonsingular), i.e. (4.5.12). -/
theorem eq_4_5_12 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) (h1 : (meSigmaHat y z δhat n ω).det ≠ 0) (h2 : (sxx xc n ω).det ≠ 0)
    (m h : ι) :
    partBlock ((meSxz (fun _ => xc) z n ω).transpose * (tslsShat y z xc δhat n ω)⁻¹ *
      meSxz (fun _ => xc) z n ω) m h = (meSigmaHat y z δhat n ω)⁻¹ m h • tslsAhat z xc n ω m h ∧
    partVec (((meSxz (fun _ => xc) z n ω).transpose * (tslsShat y z xc δhat n ω)⁻¹) *ᵥ
      (meSxy y (fun _ => xc) n ω).ofLp) m =
      ∑ h, (meSigmaHat y z δhat n ω)⁻¹ m h • tslsChat y z xc n ω m h := by
  obtain ⟨e1, e2⟩ := eq_4_2_6 y z (fun _ => xc) (tslsShat y z xc δhat n ω)⁻¹ n ω m h
  refine ⟨?_, ?_⟩
  · rw [e1, eq_4_5_11 y z xc δhat n ω h1 h2, tslsAhat, Matrix.mul_smul, Matrix.smul_mul]
  · rw [e2]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [eq_4_5_11 y z xc δhat n ω h1 h2, tslsChat, Matrix.mul_smul, Matrix.smul_mulVec]

/-- Hayashi, (4.5.16), p. 278: `Aₘₕ = E(zᵢₘxᵢ')[E(xᵢxᵢ')]⁻¹E(xᵢzᵢₕ')`. -/
noncomputable def tslsA (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (m h : ι) : Matrix (ll m) (ll h) ℝ :=
  (sigmaXZ P xc (z m)).transpose * (sigmaXX P xc)⁻¹ * sigmaXZ P xc (z h)

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **(4.5.15)–(4.5.16)**, p. 278: with `S = Σ ⊗ E(xᵢxᵢ')` (`Σ`, `E(xᵢxᵢ')`
nonsingular), the `(m, h)` block of `Σ_xz'S⁻¹Σ_xz` — the inverse of `Avar(δ̂_3SLS)` — is
`σᵐʰAₘₕ`. -/
theorem eq_4_5_15 (P : Measure Ω) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) {σ : Matrix ι ι ℝ} (hσ : σ.det ≠ 0)
    (hxx : (sigmaXX P xc).det ≠ 0) (m h : ι) :
    partBlock ((meSigmaXZ P (fun _ => xc) z).transpose * (kronS σ (sigmaXX P xc))⁻¹ *
      meSigmaXZ P (fun _ => xc) z) m h = σ⁻¹ m h • tslsA P z xc m h := by
  have hT : (meSigmaXZ P (fun _ => xc) z).transpose =
      blockDiagonal' fun m => (sigmaXZ P xc (z m)).transpose := blockDiagonal'_transpose _
  rw [hT, meSigmaXZ, part_block_diag_mul_diag, kronS_inv hσ hxx, kronS_partBlock, tslsA,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Hayashi, Proposition 4.5, p. 279: the 3SLS estimator, `δ̂(Ŝ⁻¹)` with `Ŝ = Σ̂ ⊗ S_xx`
computed from first-step residuals `δ̂ₘ`. -/
noncomputable def tslsEst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Σ m, ll m) :=
  meEst (kk := fun _ => k) y z (fun _ => xc) (fun n ω => (tslsShat y z xc δhat n ω)⁻¹) n ω

/-- Equation-by-equation 2SLS with the common instruments, the first step of 3SLS. -/
noncomputable def tslsFirst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m => tsls (y m) (z m) xc

omit mΩ [(m : ι) → DecidableEq (ll m)] [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- The FIVE and 3SLS estimates of `S` coincide with common instruments (as functions). -/
theorem five_eq_tslsShat (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    fiveShat (kk := fun _ => k) y z (fun _ => xc) δhat = tslsShat y z xc δhat := by
  funext n ω
  ext p q
  simp [fiveShat, homoS, tslsShat, kronS, meSxx, setup_sxx_apply]

omit mΩ in
/-- The 3SLS estimator is the FIVE estimator with common instruments. -/
theorem tsls_eq_five (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    tslsEst y z xc δhat = fiveEst (kk := fun _ => k) y z (fun _ => xc) δhat := by
  funext n ω
  simp only [tslsEst, fiveEst, five_eq_tslsShat]

/-- Hayashi, **Proposition 4.5 (a)** (p. 279): under Assumptions 4.1–4.5 and 4.7 with common
instruments and `E(zᵢₘzᵢₕ')` finite, with `Σ̂` from the 2SLS residuals, `δ̂_3SLS` (4.5.12) is
consistent, asymptotically normal and efficient with `Avar(δ̂_3SLS)` given by (4.5.15). -/
theorem prop_4_5_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    TendstoInMeasure P (tslsEst y z xc (tslsFirst y z xc)) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (tslsEst y z xc (tslsFirst y z xc) n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P (fun _ => xc) z).transpose *
          (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ * meSigmaXZ P (fun _ => xc) z)⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((meSigmaXZ P (fun _ => xc) z).transpose * W * meSigmaXZ P (fun _ => xc) z).det ≠ 0 →
      (sandwich (meSigmaXZ P (fun _ => xc) z) W (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ) -
        ((meSigmaXZ P (fun _ => xc) z).transpose *
          (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) z)⁻¹).PosSemidef) := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  rw [tsls_eq_five]
  exact prop_4_4_b h h4 h5 h47 hz2 (fun m n => (hf m).1 n) fun m => (hf m).2

/-- Hayashi, **Proposition 4.5 (b)** (p. 279): the estimated asymptotic variance (4.5.17) is
consistent for `Avar(δ̂_3SLS)`. -/
theorem prop_4_5_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    PlimMat P (fun n ω => ((meSxz (fun _ => xc) z n ω).transpose *
      (tslsShat y z xc (tslsFirst y z xc) n ω)⁻¹ * meSxz (fun _ => xc) z n ω)⁻¹)
      ((meSigmaXZ P (fun _ => xc) z).transpose *
        (meSmat (kk := fun _ => k) P y z (fun _ => xc) δ)⁻¹ * meSigmaXZ P (fun _ => xc) z)⁻¹ := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  have := prop_4_4_c h h4 h5 h47 hz2 (δhat := tslsFirst y z xc) fun m => (hf m).2
  rw [five_eq_tslsShat] at this
  exact this

/-- Hayashi, **Proposition 4.5 (c)** (Sargan's statistic, p. 279): with `MK > Σₘ Lₘ`,
`J(δ̂_3SLS, Ŝ⁻¹) →d χ²(MK − Σₘ Lₘ)`, `Ŝ = Σ̂ ⊗ S_xx`. -/
theorem prop_4_5_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) z)
    (h5 : Assumption45 (kk := fun _ => k) P y z (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y z (fun _ => xc) δ σ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) :
    TendstoInDistribution (lgmmJ (meSxz (fun _ => xc) z) (tslsShat y z xc (tslsFirst y z xc))
      (tslsShat y z xc (tslsFirst y z xc)) (meSxy y (fun _ => xc))) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m))) := by
  have hf := fun m => five_tsls_consistent h h4 h5 h47 m
  have := prop_4_4_d hKL h h4 h5 h47 hz2 (fun m n => (hf m).1 n) fun m => (hf m).2
  rw [five_eq_tslsShat] at this
  exact this

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, p. 279: the degrees of freedom of Proposition 4.5(c), `MK − Σₘ Lₘ`. -/
theorem prop_4_5_df : Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m) =
    Fintype.card ι * Fintype.card k - ∑ m, Fintype.card (ll m) := by
  rw [Fintype.card_sigma, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### SUR: the disappearance of `x` -/

omit mΩ [DecidableEq k] in
/-- Sample cross moments of linear combinations of the instruments:
`(1/n)Σᵢ (A'xᵢ)(B'xᵢ)' = A'((1/n)Σᵢ xᵢxᵢ')B`. -/
theorem sur_sxz_lin {p q : Type*} (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (A : Matrix k p ℝ) (B : Matrix k q ℝ) (n : ℕ) (ω : Ω) :
    sxz (fun t ω => mulVecE A.transpose (xc t ω)) (fun t ω => mulVecE B.transpose (xc t ω)) n ω =
      A.transpose * sxx xc n ω * B := by
  ext i j
  simp only [gset_sxz_apply, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, setup_sxx_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun t _ => by ring

omit mΩ [Fintype k] [DecidableEq k] in
/-- `S_xx` is symmetric. -/
theorem sur_sxx_transpose (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (sxx xc n ω).transpose = sxx xc n ω := by
  ext a b
  simp only [Matrix.transpose_apply, setup_sxx_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `x = I'x`: the instruments as the trivial linear combination. -/
theorem sur_mulVecE_one (v : EuclideanSpace ℝ k) : mulVecE (1 : Matrix k k ℝ) v = v := by
  ext a
  simp [mulVecE]

omit mΩ [DecidableEq k] in
/-- `(1/n)Σᵢ xᵢ(B'xᵢ)' = S_xxB`. -/
theorem sur_sxz (xc : ℕ → Ω → EuclideanSpace ℝ k) {q : Type*} (B : Matrix k q ℝ)
    (n : ℕ) (ω : Ω) :
    sxz xc (fun t ω => mulVecE B.transpose (xc t ω)) n ω = sxx xc n ω * B := by
  classical
  have h := sur_sxz_lin xc (1 : Matrix k k ℝ) B n ω
  simp only [sur_mulVecE_one, Matrix.transpose_one, Matrix.one_mul] at h
  exact h

omit mΩ [DecidableEq k] in
/-- `(1/n)Σᵢ (A'xᵢ)yᵢ = A'((1/n)Σᵢ xᵢyᵢ)`. -/
theorem sur_sxy (xc : ℕ → Ω → EuclideanSpace ℝ k) {p : Type*} [Fintype p] (A : Matrix k p ℝ)
    (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sxy y (fun t ω => mulVecE A.transpose (xc t ω)) n ω = mulVecE A.transpose (sxy y xc n ω) := by
  ext i
  simp only [sxy, sampleMean, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, WithLp.ofLp_smul,
    Pi.smul_apply, WithLp.ofLp_toLp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit mΩ [∀ m, Fintype (ll m)] in
/-- Hayashi, **(4.5.13′)**, p. 280: if `zᵢₘ = Dₘ'xᵢ` for every `m` (the regressors are among the
instruments; the SUR assumption (4.5.18)) and `S_xx` is nonsingular, `x` "disappears":
`Âₘₕ = (1/n)Σᵢ zᵢₘzᵢₕ'`. -/
theorem eq_4_5_13' (xc : ℕ → Ω → EuclideanSpace ℝ k) (D : (m : ι) → Matrix k (ll m) ℝ)
    (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) (m h : ι) :
    tslsAhat (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc n ω m h =
      sxz (fun t ω => mulVecE (D m).transpose (xc t ω))
        (fun t ω => mulVecE (D h).transpose (xc t ω)) n ω := by
  rw [tslsAhat, sur_sxz, sur_sxz, sur_sxz_lin, Matrix.transpose_mul, sur_sxx_transpose]
  have hu : IsUnit (sxx xc n ω).det := isUnit_iff_ne_zero.2 hxx
  calc (D m).transpose * sxx xc n ω * (sxx xc n ω)⁻¹ * (sxx xc n ω * D h)
      = (D m).transpose * (sxx xc n ω * (sxx xc n ω)⁻¹) * sxx xc n ω * D h := by
        simp only [Matrix.mul_assoc]
    _ = (D m).transpose * sxx xc n ω * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, **(4.5.14′)**, p. 280: under the SUR assumption `ĉₘₕ = (1/n)Σᵢ zᵢₘyᵢₕ`. -/
theorem eq_4_5_14' (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (D : (m : ι) → Matrix k (ll m) ℝ) (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) (m h : ι) :
    tslsChat y (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc n ω m h =
      (sxy (y h) (fun t ω => mulVecE (D m).transpose (xc t ω)) n ω).ofLp := by
  rw [tslsChat, sur_sxz, sur_sxy, Matrix.transpose_mul, sur_sxx_transpose, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hxx), Matrix.mul_one]
  rfl

omit [DecidableEq k] in
/-- Population cross moments of linear combinations of the instruments, when `E(xᵢxᵢ')`
exists: `E((A'xᵢ)(B'xᵢ)') = A'E(xᵢxᵢ')B`. -/
theorem sur_sigmaXZ_lin {P : Measure Ω} {p q : Type*}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P)
    (A : Matrix k p ℝ) (B : Matrix k q ℝ) :
    sigmaXZ P (fun t ω => mulVecE A.transpose (xc t ω)) (fun t ω => mulVecE B.transpose (xc t ω)) =
      A.transpose * sigmaXX P xc * B := by
  ext i j
  simp only [sigmaXZ, sigmaXX, Matrix.of_apply, mulVecE, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.mul_apply, WithLp.ofLp_toLp]
  have e : (fun ω => (∑ a, A a i * xc 0 ω a) * ∑ b, B b j * xc 0 ω b) =
      fun ω => ∑ b, ∑ a, A a i * B b j * (xc 0 ω a * xc 0 ω b) := by
    funext ω
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e, integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    (hxx a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (hxx a b).const_mul _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [integral_const_mul]; ring

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [∀ m, Fintype (ll m)] in
/-- Hayashi, **(4.5.16′)** and its proof, pp. 280–281: if `zᵢₘ = Dₘ'xᵢ` and `E(xᵢxᵢ')` exists and
is nonsingular, `E(zᵢₘxᵢ') = Dₘ'E(xᵢxᵢ')`, `E(xᵢzᵢₕ') = E(xᵢxᵢ')Dₕ`, and
`Aₘₕ = E(zᵢₘzᵢₕ')`. -/
theorem eq_4_5_16' {P : Measure Ω} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) (hdet : (sigmaXX P xc).det ≠ 0)
    (D : (m : ι) → Matrix k (ll m) ℝ) (m h : ι) :
    sigmaXZ P xc (fun t ω => mulVecE (D h).transpose (xc t ω)) = sigmaXX P xc * D h ∧
    tslsA P (fun m t ω => mulVecE (D m).transpose (xc t ω)) xc m h =
      sigmaXZ P (fun t ω => mulVecE (D m).transpose (xc t ω))
        (fun t ω => mulVecE (D h).transpose (xc t ω)) := by
  have e1 : ∀ j, sigmaXZ P xc (fun t ω => mulVecE (D j).transpose (xc t ω)) =
      sigmaXX P xc * D j := fun j => by
    have h := sur_sigmaXZ_lin hxx (1 : Matrix k k ℝ) (D j)
    simp only [sur_mulVecE_one, Matrix.transpose_one, Matrix.one_mul] at h
    exact h
  refine ⟨e1 h, ?_⟩
  rw [tslsA, e1, e1, sur_sigmaXZ_lin hxx, Matrix.transpose_mul, ols_sigmaXX_transpose]
  have hu : IsUnit (sigmaXX P xc).det := isUnit_iff_ne_zero.2 hdet
  calc (D m).transpose * sigmaXX P xc * (sigmaXX P xc)⁻¹ * (sigmaXX P xc * D h)
      = (D m).transpose * (sigmaXX P xc * (sigmaXX P xc)⁻¹) * sigmaXX P xc * D h := by
        simp only [Matrix.mul_assoc]
    _ = (D m).transpose * sigmaXX P xc * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit mΩ in
/-- Hayashi, p. 281 and Review Question 3.8.7: when the regressors are among the instruments
(`zᵢ = D'xᵢ`) and `S_xx` is nonsingular, 2SLS is OLS: `δ̂_2SLS = S_zz⁻¹s_zy`. -/
theorem sur_tsls_ols {p : Type*} [Fintype p] [DecidableEq p] (y : ℕ → Ω → ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (D : Matrix k p ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) :
    tsls y (fun t ω => mulVecE D.transpose (xc t ω)) xc n ω =
      mulVecE (sxx (fun t ω => mulVecE D.transpose (xc t ω)) n ω)⁻¹
        (sxy y (fun t ω => mulVecE D.transpose (xc t ω)) n ω) := by
  have hzz : sxx (fun t ω => mulVecE D.transpose (xc t ω)) n ω = D.transpose * sxx xc n ω * D := by
    rw [← sur_sxz_lin]
    ext a b
    simp [setup_sxx_apply, gset_sxz_apply]
  have hu : IsUnit (sxx xc n ω).det := isUnit_iff_ne_zero.2 hxx
  rw [tsls, gmmEst, gmmCoef, sur_sxz, sur_sxy, hzz, an_mulVecE_mulVecE, Matrix.transpose_mul,
    sur_sxx_transpose]
  congr 1
  have e : D.transpose * sxx xc n ω * (sxx xc n ω)⁻¹ = D.transpose := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  simp only [Matrix.mul_assoc] at e ⊢
  rw [e, ← Matrix.mul_assoc (sxx xc n ω) (sxx xc n ω)⁻¹, mul_nonsing_inv _ hu, Matrix.one_mul]

omit [DecidableEq k] in
/-- Hayashi, p. 281: under the SUR assumption the condition that `E(zᵢₘzᵢₕ')` be finite is not
needed, since it is implied by `E(xᵢxᵢ')` being finite (`zᵢₘ = Dₘ'xᵢ`). -/
theorem sur_z_memLp {P : Measure Ω} {xc : ℕ → Ω → EuclideanSpace ℝ k} (hx2 : MemLp (xc 0) 2 P)
    {p : Type*} [Fintype p] (D : Matrix k p ℝ) :
    MemLp (fun ω => mulVecE D.transpose (xc 0 ω)) 2 P := by
  refine (memLp_piLp_iff).2 fun j => ?_
  have e : (fun ω => mulVecE D.transpose (xc 0 ω) j) = fun ω => ∑ a, D a j * xc 0 ω a := by
    funext ω
    simp [mulVecE, Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum _ fun a _ => (lln_memLp_two_coord hx2 a).const_mul _

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# SUR and the multivariate regression

Hayashi, *Econometrics* (2000), §4.5, pp. 279–283, with Review Questions 4.5.5, 4.5.7, 4.5.8(b)
and 4.5.10.

The SUR assumption (4.5.18), `xᵢ = union of (zᵢ₁, …, z_{iM})`, is encoded by regressors that are
linear combinations of the common instruments, `zᵢₘ = Dₘ'xᵢ` (`surZ`); for Review Questions 4.5.5
and 4.5.7 also by `xᵢ` being a measurable function of `(zᵢ₁, …, z_{iM})` and the `Dₘ` having full
column rank (distinct selections).

* The first step is OLS, which is consistent (`sur_ols_consistent`).
* **Proposition 4.6** (a)–(c) (`prop_4_6_a`, `prop_4_6_avar`, `prop_4_6_b`, `prop_4_6_c`), with
  `E(zᵢₘzᵢₕ')` finite implied rather than assumed (p. 281).
* **Multivariate regression** (`zᵢₘ = xᵢ`): SUR, and multiple-equation GMM with any nonsingular
  weighting matrix, is equation-by-equation OLS (`mvr_ols`, Review Question 4.5.8(b)); its
  Sargan statistic is zero (`review_4_5_10`); (4.5.22)–(4.5.23) (`eq_4_5_22`, `eq_4_5_23`).
* SUR versus OLS (p. 282): the equations are "unrelated" iff `σₘₕ = 0` (`sur_unrelated_iff`).
* Review Question 4.5.5 (`review_4_5_5`) and 4.5.7 (`review_4_5_7`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, (4.5.18), p. 279: regressors drawn from the common instruments, `zᵢₘ = Dₘ'xᵢ`. -/
noncomputable def surZ (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) :
    (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m t ω => mulVecE (D m).transpose (xc t ω)

/-- Hayashi, p. 281: the OLS first step of SUR, `δ̂ₘ = S_zz,m⁻¹s_zy,m`. -/
noncomputable def surFirst (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m) :=
  fun m n ω => mulVecE (sxx (z m) n ω)⁻¹ (sxy (y m) (z m) n ω)

/-- Hayashi, Proposition 4.6, p. 281: the SUR estimator, 3SLS (4.5.12) with `Σ̂` from the OLS
residuals. -/
noncomputable def surEst (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) : ℕ → Ω → EuclideanSpace ℝ (Σ m, ll m) :=
  tslsEst y (surZ D xc) xc (surFirst y (surZ D xc))

omit [Fintype ι] [DecidableEq ι] in
/-- The OLS first step is measurable. -/
theorem sur_measurable_first {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (m : ι) (n : ℕ) : Measurable (surFirst y z m n) :=
  setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
    (setup_measurable_sxx (hz m) n)).prodMk (setup_measurable_sxy (hy m) (hz m) n))

/-- Hayashi, p. 281: under Assumptions 4.1–4.5 and 4.7 with `zᵢₘ = Dₘ'xᵢ`, the
equation-by-equation OLS estimator is consistent (it equals 2SLS whenever `S_xx` is nonsingular,
`sur_tsls_ols`, which happens with probability approaching one). -/
theorem sur_ols_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) (m : ι) :
    TendstoInMeasure P (surFirst y (surZ D xc) m) atTop (fun _ => δ m) := by
  have hts := (five_tsls_consistent h h4 h5 h47 m).2
  have hpd := homo_sigmaXX_posDef h.meas_x h5 h47 m
  have hxx := homo3_plim_sxx (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
  have hbad := setup_prob_det_eq_zero hxx hpd.det_pos.ne'
  have hd : TendstoInMeasure P (fun n ω => surFirst y (surZ D xc) m n ω -
      tsls (y m) (surZ D xc m) xc n ω) atTop 0 := by
    refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
    change (sxx xc n ω).det = 0
    by_contra hne
    apply hω
    change surFirst y (surZ D xc) m n ω - tsls (y m) (surZ D xc m) xc n ω = 0
    have e : tsls (y m) (surZ D xc m) xc n ω = surFirst y (surZ D xc) m n ω :=
      sur_tsls_ols (y m) xc (D m) n ω hne
    rw [e, sub_self]
  have hd' : TendstoInMeasure P (fun n ω => surFirst y (surZ D xc) m n ω -
      tsls (y m) (surZ D xc m) xc n ω) atTop (fun _ => 0) := hd
  have := cmt_plim_add hts hd'
  simp only [add_zero, add_sub_cancel] at this
  exact this

omit mΩ in
/-- SUR is the FIVE estimator with common instruments and the OLS first step. -/
theorem sur_eq_five (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) :
    surEst y D xc = fiveEst (kk := fun _ => k) y (surZ D xc) (fun _ => xc)
      (surFirst y (surZ D xc)) :=
  tsls_eq_five y (surZ D xc) xc (surFirst y (surZ D xc))

/-- Hayashi, **Proposition 4.6 (a)** (p. 281): under Assumptions 4.1–4.5 and 4.7 with
`xᵢ` containing the regressors (`zᵢₘ = Dₘ'xᵢ`), the SUR estimator (4.5.12) with `Âₘₕ`, `ĉₘₕ` of
(4.5.13′)–(4.5.14′) and `Σ̂` from the OLS residuals is consistent, asymptotically normal and
efficient. The finiteness of `E(zᵢₘzᵢₕ')` is not assumed (it follows from that of `E(xᵢxᵢ')`). -/
theorem prop_4_6_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    TendstoInMeasure P (surEst y D xc) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (surEst y D xc n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0
        ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose * W *
        meSigmaXZ P (fun _ => xc) (surZ D xc)).det ≠ 0 →
      (sandwich (meSigmaXZ P (fun _ => xc) (surZ D xc)) W
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ) -
        ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
          (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
            meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹).PosSemidef) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  rw [sur_eq_five]
  exact prop_4_4_b h h4 h5 h47 hz2 (fun m n => sur_measurable_first h.meas_y h.meas_z m n)
    (sur_ols_consistent h h4 h5 h47)

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Proposition 4.6 (a)**, the asymptotic variance (p. 281): `Avar(δ̂_SUR)` is given by
(4.5.15) with `Aₘₕ = E(zᵢₘzᵢₕ')` (4.5.16′): the `(m, h)` block of `Avar(δ̂_SUR)⁻¹` is
`σᵐʰE(zᵢₘzᵢₕ')` (with at least one equation and one instrument). -/
theorem prop_4_6_avar [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) (m h' : ι) :
    partBlock ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
      (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
        meSigmaXZ P (fun _ => xc) (surZ D xc)) m h' =
      σ⁻¹ m h' • sigmaXZ P (surZ D xc m) (surZ D xc h') := by
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x m) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m, a⟩ ⟨m, b⟩
  have e : tslsA P (surZ D xc) xc m h' = sigmaXZ P (surZ D xc m) (surZ D xc h') :=
    (eq_4_5_16' hint hxx D m h').2
  rw [eq_4_5_9 (h.meas_x m) h5.g_sq h47, eq_4_5_15 P _ xc hσ hxx, e]

/-- Hayashi, **Proposition 4.6 (b)** (p. 281): the estimated asymptotic variance (4.5.17) with
`Âₘₕ = (1/n)Σᵢ zᵢₘzᵢₕ'` (4.5.13′) is consistent for `Avar(δ̂_SUR)`; on samples where `Σ̂` and `S_xx`
are nonsingular its inverse has blocks `σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ'`. -/
theorem prop_4_6_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    PlimMat P (fun n ω => ((meSxz (fun _ => xc) (surZ D xc) n ω).transpose *
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
        meSxz (fun _ => xc) (surZ D xc) n ω)⁻¹)
      ((meSigmaXZ P (fun _ => xc) (surZ D xc)).transpose *
        (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)⁻¹ *
          meSigmaXZ P (fun _ => xc) (surZ D xc))⁻¹ ∧
    (∀ n ω, (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0 →
      (sxx xc n ω).det ≠ 0 → ∀ m h',
      partBlock ((meSxz (fun _ => xc) (surZ D xc) n ω).transpose *
        (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
          meSxz (fun _ => xc) (surZ D xc) n ω) m h' =
        (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ m h' •
          sxz (surZ D xc m) (surZ D xc h') n ω) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  have hc := prop_4_4_c h h4 h5 h47 hz2 (sur_ols_consistent h h4 h5 h47)
  rw [five_eq_tslsShat] at hc
  refine ⟨hc, fun n ω h1 h2 m h' => ?_⟩
  have e : tslsAhat (surZ D xc) xc n ω m h' = sxz (surZ D xc m) (surZ D xc h') n ω :=
    eq_4_5_13' xc D n ω h2 m h'
  rw [(eq_4_5_12 y (surZ D xc) xc _ n ω h1 h2 m h').1, e]

/-- Hayashi, **Proposition 4.6 (c)** (Sargan's statistic, p. 281): with `MK > Σₘ Lₘ`,
`J(δ̂_SUR, Ŝ⁻¹) →d χ²(MK − Σₘ Lₘ)`, `Ŝ = Σ̂ ⊗ S_xx` from the OLS residuals. -/
theorem prop_4_6_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m)))]
    (hKL : Fintype.card (Σ m, ll m) < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ) :
    TendstoInDistribution (lgmmJ (meSxz (fun _ => xc) (surZ D xc))
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)))
      (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc))) (meSxy y (fun _ => xc))) atTop id
      (fun _ => P) (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card (Σ m, ll m))) := by
  have hx2 := homo_x_memLp h.meas_x h5 h47
  have hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P := fun m => sur_z_memLp (hx2 m) (D m)
  have hd := prop_4_4_d hKL h h4 h5 h47 hz2
    (fun m n => sur_measurable_first h.meas_y h.meas_z m n) (sur_ols_consistent h h4 h5 h47)
  rw [five_eq_tslsShat] at hd
  exact hd

/-! ### Review Questions 4.5.5 and 4.5.7 -/

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, **Review Question 4.5.7** (identification in SUR, p. 285): under the SUR assumption
with `zᵢₘ = Dₘ'xᵢ`, `Dₘ` of full column rank (`zᵢₘ` a subset of `xᵢ`), Assumptions 4.5 and 4.7
imply Assumption 4.4: `E(xᵢxᵢ')` is nonsingular by the Kronecker decomposition (4.5.9), and
`E(xᵢzᵢₘ') = E(xᵢxᵢ')Dₘ`. -/
theorem review_4_5_7 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ)
    (hD : ∀ m, (D m).rank = Fintype.card (ll m)) :
    Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc) := by
  intro m
  obtain ⟨-, hxx⟩ := tsls_nonsingular hx h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable (fun _ => hx) h5 h47 ⟨m, a⟩ ⟨m, b⟩
  change (sigmaXZ P xc (surZ D xc m)).rank = Fintype.card (ll m)
  have e : sigmaXZ P xc (surZ D xc m) = sigmaXX P xc * D m := (eq_4_5_16' hint hxx D m m).1
  rw [e, loewner_rank_eq_card_iff_injective]
  have hE : Function.Injective (sigmaXX P xc).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hxx))
  have hDi := (loewner_rank_eq_card_iff_injective (D m)).1 (hD m)
  intro u v huv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
  exact hDi (hE huv)

omit [Fintype ι] [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, **Review Question 4.5.5** (p. 285): under the SUR assumption — the common instruments
are a measurable function of the regressors (`xᵢ = F(zᵢ₁, …, z_{iM})`, "`xᵢ` is the union") and
the regressors are among the instruments (`zᵢₘ = Dₘ'xᵢ`) — Assumption 4.7 becomes
`E(εᵢₘεᵢₕ | zᵢ₁, …, z_{iM}) = σₘₕ`: the two conditioning `σ`-fields coincide. -/
theorem review_4_5_5 {P : Measure Ω} {y : ι → ℕ → Ω → ℝ} {D : (m : ι) → Matrix k (ll m) ℝ}
    {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} {F : ((m : ι) → EuclideanSpace ℝ (ll m)) → EuclideanSpace ℝ k}
    (hF : Measurable F) (hunion : ∀ t ω, xc t ω = F (fun m => surZ D xc m t ω)) :
    Assumption47 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ σ ↔
      ∀ m h t, Integrable (fun ω => olsErr (y m) (surZ D xc m) (δ m) t ω *
        olsErr (y h) (surZ D xc h) (δ h) t ω) P ∧
      P[fun ω => olsErr (y m) (surZ D xc m) (δ m) t ω * olsErr (y h) (surZ D xc h) (δ h) t ω |
        MeasurableSpace.comap (fun ω => fun m => surZ D xc m t ω) inferInstance] =ᵐ[P]
          fun _ => σ m h := by
  have hσ : ∀ t, MeasurableSpace.comap (fun ω => (xc t ω, xc t ω)) inferInstance =
      MeasurableSpace.comap (fun ω => fun m => surZ D xc m t ω) inferInstance := fun t => by
    have hz : ∀ m, Measurable fun v : EuclideanSpace ℝ k => mulVecE (D m).transpose v :=
      fun m => (slutsky_continuous_mulVecE _).measurable
    apply le_antisymm
    · have e : (fun ω => (xc t ω, xc t ω)) =
          (fun v => (F v, F v)) ∘ fun ω => fun m => surZ D xc m t ω := by
        funext ω
        simp only [Function.comp_apply, ← hunion]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hF.prodMk hF).comap_le
    · have e : (fun ω => fun m => surZ D xc m t ω) =
          (fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k =>
            fun m => mulVecE (D m).transpose p.1) ∘ fun ω => (xc t ω, xc t ω) := by
        funext ω
        rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun m =>
        (hz m).comp measurable_fst).comap_le
  unfold Assumption47
  simp only [hσ]

/-! ### Multivariate regression -/

omit mΩ in
/-- Hayashi, p. 282 and **Review Question 4.5.8(b)**: in the multivariate regression
(`zᵢₘ = xᵢ` for all `m`, so each equation is just identified), the multiple-equation GMM
estimator with any nonsingular weighting matrix — SUR in particular, with or without
conditional homoskedasticity — is equation-by-equation OLS: its `m`-th block is
`S_xx⁻¹s_xy,m` (when `S_xx` is nonsingular). -/
theorem mvr_ols (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (W : ℕ → Ω → Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (m : ι) (a : k) :
    meEst (kk := fun _ => k) (ll := fun _ => k) y (fun _ => xc) (fun _ => xc) W n ω ⟨m, a⟩ =
      mulVecE (sxx xc n ω)⁻¹ (sxy (y m) xc n ω) a := by
  have h := (prop_4_3_a (kk := fun _ => k) y (fun _ => xc) (fun _ => xc) W
    (fun _ n ω => (sxx xc n ω)⁻¹) n ω (fun _ => hxx) hW
    (fun _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hxx)).ne_zero)).2.1 ⟨m, a⟩
  exact h

omit mΩ in
/-- Hayashi, **Review Question 4.5.10** (p. 286): Sargan's statistic for the multivariate
regression model is zero (on every sample where `S_xx` and `Ŝ` are nonsingular), as for any
just-identified system. -/
theorem review_4_5_10 (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ) (n : ℕ) (ω : Ω)
    (hxx : (sxx xc n ω).det ≠ 0) (hS : (Shat n ω).det ≠ 0) :
    lgmmJ (meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc)) Shat Shat
      (meSxy y (fun _ => xc)) n ω = 0 := by
  have hA := me_blockDiag_det_ne_zero (ι := ι) (kk := fun _ => k)
    (fun _ => sxz xc xc n ω) fun _ => hxx
  have hW : ((Shat n ω)⁻¹).det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
  exact galg_just_identified_J _ _ _ hA hW _

/-- The algebra of (4.5.22)–(4.5.23): with `Σ_xz = I ⊗ E` (block diagonal with blocks `E`,
symmetric and nonsingular) and `S = Σ ⊗ E`, `(Σ_xz'S⁻¹Σ_xz)⁻¹ = Σ ⊗ E⁻¹`. -/
theorem mvr_avar_alg {Sg : Matrix ι ι ℝ} {E : Matrix k k ℝ} (hS : Sg.det ≠ 0) (hE : E.det ≠ 0)
    (hEt : E.transpose = E) :
    ((blockDiagonal' fun _ : ι => E).transpose * (kronS Sg E)⁻¹ *
      blockDiagonal' fun _ : ι => E)⁻¹ = kronS Sg E⁻¹ := by
  have hT : (blockDiagonal' fun _ : ι => E).transpose = kronS 1 E := by
    rw [blockDiagonal'_transpose, hEt, kronS_one_left]
  have hEu := isUnit_iff_ne_zero.2 hE
  rw [hT, ← kronS_one_left, kronS_inv hS hE, kronS_mul, kronS_mul, Matrix.one_mul,
    Matrix.mul_one, mul_nonsing_inv _ hEu, Matrix.one_mul,
    kronS_inv (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero hE,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]

/-- Hayashi, **(4.5.22)**, p. 282: for the multivariate regression under Assumptions 4.5 and
4.7, `Avar(δ̂) = Σ ⊗ [E(xᵢxᵢ')]⁻¹`. -/
theorem eq_4_5_22 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k} {δ : ι → EuclideanSpace ℝ k}
    {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc) δ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc)
      δ σ) :
    ((meSigmaXZ P (fun _ => xc) (fun _ => xc)).transpose *
      (meSmat (kk := fun _ => k) (ll := fun _ => k) P y (fun _ => xc) (fun _ => xc) δ)⁻¹ *
        meSigmaXZ P (fun _ => xc) (fun _ => xc))⁻¹ = kronS σ (sigmaXX P xc)⁻¹ := by
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular hx h5 h47
  rw [eq_4_5_9 hx h5.g_sq h47]
  exact mvr_avar_alg hσ hxx (ols_sigmaXX_transpose P xc)

omit mΩ in
/-- Hayashi, **(4.5.23)**, p. 282: for the multivariate regression, the estimated asymptotic
variance is `Σ̂ ⊗ ((1/n)Σᵢ xᵢxᵢ')⁻¹` (when `Σ̂` and `S_xx` are nonsingular). -/
theorem eq_4_5_23 (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : ι → ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (h1 : (meSigmaHat (ll := fun _ => k) y (fun _ => xc) δhat n ω).det ≠ 0)
    (h2 : (sxx xc n ω).det ≠ 0) :
    ((meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc) n ω).transpose *
      (tslsShat (ll := fun _ => k) y (fun _ => xc) xc δhat n ω)⁻¹ *
        meSxz (kk := fun _ => k) (ll := fun _ => k) (fun _ => xc) (fun _ => xc) n ω)⁻¹ =
      kronS (meSigmaHat (ll := fun _ => k) y (fun _ => xc) δhat n ω) (sxx xc n ω)⁻¹ :=
  mvr_avar_alg h1 h2 (sur_sxx_transpose xc n ω)

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, p. 282, SUR versus OLS (b): with common instruments and `E(xᵢxᵢ') ≠ 0`, the
equations are "unrelated" in the sense of (4.4.3), `σₘₕE(xᵢxᵢ') = 0` for all `m ≠ h` (the
off-diagonal blocks of `S = Σ ⊗ E(xᵢxᵢ')`), if and only if `σₘₕ = 0` for all `m ≠ h`. -/
theorem sur_unrelated_iff (σ : Matrix ι ι ℝ) {E : Matrix k k ℝ} (hE : E ≠ 0) :
    (∀ m h, m ≠ h → partBlock (kronS σ E) m h = 0) ↔ ∀ m h, m ≠ h → σ m h = 0 := by
  simp only [kronS_partBlock, smul_eq_zero, hE, or_false]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Common coefficients: random effects and pooled OLS

Hayashi, *Econometrics* (2000), §4.6, pp. 286–293, with Analytical Exercise 11 (p. 316).

With common coefficients (Assumption 4.1′) `yᵢₘ = zᵢₘ'δ + εᵢₘ`, `δ ∈ ℝᴸ`, the model is the
multiple-equation model with `Lₘ = L`, `δₘ = δ`, and `Σ_xz`, `S_xz` stacked (`Setup`).

* Footnote 8 and p. 287: Assumption 4.4′ holds as soon as one `E(xᵢₘzᵢₘ')` has full column rank
  (`footnote_8`), so it is weaker than Assumption 4.4 (`cc_44_of_44`).
* (4.6.6): the GMM formula written out with (A.8) (`eq_4_6_6`); (4.6.7), the 3SLS estimator with
  common coefficients (`eq_4_6_7`).
* Under the SUR assumption the **random-effects estimator** (4.6.8) (`eq_4_6_8`, `reEst`), its
  `Avar` (4.6.9) (`eq_4_6_9`), and **Proposition 4.7** (a)–(c) (`prop_4_7_a`–`prop_4_7_c`).
* **Pooled OLS** (4.6.11) (`pooledEst`, `eq_4_6_11`), the GMM estimator exploiting (4.6.12)
  (**Analytical Exercise 11**, `exercise_4_11`), consistent and asymptotically normal with
  `Avar` (4.6.13) and its estimate (4.6.14) (`eq_4_6_13`, `eq_4_6_14`).
* "Beautifying the formulas": `Zᵢ` (4.6.15), (4.6.1′), (4.6.16a)–(4.6.16b) (`eq_4_6_1'`,
  `eq_4_6_16a`, `eq_4_6_16b`) and the forms (4.6.8′)–(4.6.14′) (`eq_4_6_8'`, `eq_4_6_9'`,
  `eq_4_6_11'`, `eq_4_6_13'`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, DecidableEq (kk m)]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Identification -/

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, footnote 8 and p. 287: a sufficient condition for Assumption 4.4′ is that
`E(xᵢₘzᵢₘ')` has full column rank for some `m`; the system can be identified even when no
equation is identified individually (Analytical Exercise 5). -/
theorem footnote_8 [Finite ι] [∀ m, Finite (kk m)] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} (m : ι)
    (hm : (sigmaXZ P (x m) (z m)).rank = Fintype.card l) : Assumption44' P x z := by
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro u v huv
  have hinj := (loewner_rank_eq_card_iff_injective _).1 hm
  refine hinj (funext fun a => ?_)
  have := congrFun huv ⟨m, a⟩
  simpa [ccSigmaXZ, Matrix.mulVec, dotProduct] using this

omit [Fintype ι] [∀ m, Fintype (kk m)] [DecidableEq ι] [(m : ι) → DecidableEq (kk m)]
  [DecidableEq l] in
/-- Hayashi, p. 287: Assumption 4.4′ is weaker than Assumption 4.4: if every equation is
identified (with at least one equation), the common-coefficient system is identified. -/
theorem cc_44_of_44 [Finite ι] [∀ m, Finite (kk m)] [Nonempty ι] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    (h4 : Assumption44 (ll := fun _ => l) P x z) : Assumption44' P x z :=
  footnote_8 (Classical.arbitrary ι) (h4 _)

/-! ### The GMM estimator written out -/

/-- The rows of a stacked matrix belonging to equation `m`. -/
def ccRows (A : Matrix (Σ m, kk m) l ℝ) (m : ι) : Matrix (kk m) l ℝ :=
  Matrix.of fun i j => A ⟨m, i⟩ j

omit mΩ [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.6)**, p. 288 (formula (A.8)): with the stacked `S_xz` of (4.6.5),
`S_xz'ŴS_xz = Σₘ Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕzᵢₕ')` and
`S_xz'Ŵs_xy = Σₘ Σₕ ((1/n)Σᵢ zᵢₘxᵢₘ')Ŵₘₕ((1/n)Σᵢ xᵢₕyᵢₕ)`. -/
theorem eq_4_6_6 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (W : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (n : ℕ) (ω : Ω) :
    (ccSxz x z n ω).transpose * W * ccSxz x z n ω =
      ∑ m, ∑ h, (sxz (x m) (z m) n ω).transpose * partBlock W m h * sxz (x h) (z h) n ω ∧
    ((ccSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp =
      ∑ m, ∑ h, ((sxz (x m) (z m) n ω).transpose * partBlock W m h) *ᵥ
        (sxy (y h) (x h) n ω).ofLp := by
  have er : ∀ m, (Matrix.of fun i j => ccSxz x z n ω ⟨m, i⟩ j) = sxz (x m) (z m) n ω :=
    fun m => rfl
  have h1 := part_stacked_transpose_mul (ccSxz x z n ω) W (ccSxz x z n ω)
  simp only [er] at h1
  refine ⟨h1, ?_⟩
  have h := part_stacked_transpose_mul (ccSxz x z n ω) W
    (Matrix.of fun (p : Σ m, kk m) (_ : Unit) => meSxy y x n ω p)
  simp only [er] at h
  funext j
  have := congrFun (congrFun h j) ()
  simp only [Matrix.sum_apply] at this
  simp only [Finset.sum_apply]
  have e1 : (((ccSxz x z n ω).transpose * W) *ᵥ (meSxy y x n ω).ofLp) j =
      ((ccSxz x z n ω).transpose * W * Matrix.of fun (p : Σ m, kk m) (_ : Unit) =>
        meSxy y x n ω p) j () := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, this]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h' _ => ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, meSxy]

/-! ### Kronecker-weighted quadratic forms of stacked matrices -/

omit [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k] in
/-- `Σ ⊗ B` is positive definite when `Σ` and `B` are (Theorem A.7.8 in partitioned form). -/
theorem kronS_posDef [Finite ι] [Finite k] {Sg : Matrix ι ι ℝ} {B : Matrix k k ℝ} (hS : Sg.PosDef)
    (hB : B.PosDef) :
    (kronS Sg B).PosDef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite k
  have h := (hS.kronecker hB).submatrix (e := Equiv.sigmaEquivProd ι k)
    (Equiv.sigmaEquivProd ι k).injective
  convert h using 1
  ext p q
  simp [kronS]

omit [DecidableEq ι] [Fintype l] [DecidableEq l] in
/-- The algebra behind (4.6.7)–(4.6.10) and (4.6.13): for a stacked `A` whose `m`-th block of
rows is `EDₘ` (`E` symmetric and nonsingular), `A'(C ⊗ E⁻¹)A = Σₘ Σₕ cₘₕDₘ'EDₕ`. -/
theorem cc_kron_quad (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) :
    A.transpose * kronS C E⁻¹ * A = ∑ m, ∑ h, C m h • ((D m).transpose * E * D h) := by
  rw [part_stacked_transpose_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  have e1 : (Matrix.of fun i j => A ⟨m, i⟩ j) = E * D m := hA m
  have e2 : (Matrix.of fun i j => A ⟨h, i⟩ j) = E * D h := hA h
  have hu := isUnit_iff_ne_zero.2 hE
  rw [e1, e2, kronS_partBlock, Matrix.transpose_mul, hEt, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc (D m).transpose * E * E⁻¹ * (E * D h)
      = (D m).transpose * (E * E⁻¹) * E * D h := by simp only [Matrix.mul_assoc]
    _ = (D m).transpose * E * D h := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]

omit [Fintype l] [DecidableEq l] in
omit [DecidableEq ι] in
/-- The vector analogue: `A'(C ⊗ E⁻¹)b = Σₘ Σₕ cₘₕDₘ'bₕ` for `b` stacked with blocks `bₕ`. -/
theorem cc_kron_vec (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) (b : (Σ _ : ι, k) → ℝ) :
    (A.transpose * kronS C E⁻¹) *ᵥ b = ∑ m, ∑ h, C m h • ((D m).transpose *ᵥ fun a => b ⟨h, a⟩) :=
    by
  have h := cc_kron_quad (l := Unit) (Matrix.of fun p (_ : Unit) => b p) hE hEt
  have hq := part_stacked_transpose_mul A (kronS C E⁻¹) (Matrix.of fun p (_ : Unit) => b p)
  have hu := isUnit_iff_ne_zero.2 hE
  funext j
  have := congrFun (congrFun hq j) ()
  simp only [Matrix.sum_apply] at this
  have e1 : ((A.transpose * kronS C E⁻¹) *ᵥ b) j =
      (A.transpose * kronS C E⁻¹ * Matrix.of fun p (_ : Unit) => b p) j () := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, this]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h' _ => ?_
  have e2 : (Matrix.of fun i j => A ⟨m, i⟩ j) = E * D m := hA m
  rw [e2, kronS_partBlock, Matrix.transpose_mul, hEt, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, Pi.smul_apply]
  congr 1
  have e3 : (D m).transpose * E * E⁻¹ = (D m).transpose := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [e3]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-! ### 3SLS with common coefficients and the random-effects estimator -/

omit mΩ [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.7)**, p. 289: with common instruments and `Ŵ = Ŝ⁻¹ = Σ̂⁻¹ ⊗ S_xx⁻¹`, the 3SLS
estimator with common coefficients has `S_xz'ŴS_xz = Σₘ Σₕ σ̂ᵐʰ S_zx,m S_xx⁻¹ S_xz,h` and
`S_xz'Ŵs_xy = Σₘ Σₕ σ̂ᵐʰ S_zx,m S_xx⁻¹ s_xy,h`. -/
theorem eq_4_6_7 (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : Sh.det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (ccSxz (kk := fun _ => k) (fun _ => xc) z n ω).transpose * (kronS Sh (sxx xc n ω))⁻¹ *
        ccSxz (kk := fun _ => k) (fun _ => xc) z n ω =
      ∑ m, ∑ h, Sh⁻¹ m h • ((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹ * sxz xc (z h) n ω) ∧
    ((ccSxz (kk := fun _ => k) (fun _ => xc) z n ω).transpose * (kronS Sh (sxx xc n ω))⁻¹) *ᵥ
        (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp =
      ∑ m, ∑ h, Sh⁻¹ m h • (((sxz xc (z m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ
        (sxy (y h) xc n ω).ofLp) := by
  obtain ⟨e1, e2⟩ := eq_4_6_6 (kk := fun _ => k) y z (fun _ => xc)
    (kronS Sh (sxx xc n ω))⁻¹ n ω
  rw [kronS_inv hS hxx] at e1 e2 ⊢
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [kronS_partBlock, Matrix.mul_smul, Matrix.smul_mul]
  · simp only [kronS_partBlock, Matrix.mul_smul, Matrix.smul_mulVec]

omit mΩ [DecidableEq l] in
/-- Hayashi, **(4.6.8)**, p. 289: under the SUR assumption (`zᵢₘ = Dₘ'xᵢ`), `x` disappears from
(4.6.7): `S_xz'ŴS_xz = Σₘ Σₕ σ̂ᵐʰ (1/n)Σᵢ zᵢₘzᵢₕ'` and
`S_xz'Ŵs_xy = Σₘ Σₕ σ̂ᵐʰ (1/n)Σᵢ zᵢₘyᵢₕ` (on samples with `Σ̂`, `S_xx` nonsingular). -/
theorem eq_4_6_8 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : Sh.det ≠ 0) (hxx : (sxx xc n ω).det ≠ 0) :
    (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω).transpose *
        (kronS Sh (sxx xc n ω))⁻¹ *
        ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω =
      ∑ m, ∑ h, Sh⁻¹ m h • sxz (surZ (ll := fun _ => l) D xc m)
        (surZ (ll := fun _ => l) D xc h) n ω ∧
    ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω).transpose *
        (kronS Sh (sxx xc n ω))⁻¹) *ᵥ (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp =
      ∑ m, ∑ h, Sh⁻¹ m h • (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp := by
  obtain ⟨e1, e2⟩ := eq_4_6_7 y (surZ (ll := fun _ => l) D xc) xc Sh n ω hS hxx
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : (sxz xc (surZ (ll := fun _ => l) D xc m) n ω).transpose * (sxx xc n ω)⁻¹ *
        sxz xc (surZ (ll := fun _ => l) D xc h) n ω =
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω :=
      eq_4_5_13' (ll := fun _ => l) xc D n ω hxx m h
    rw [e]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : ((sxz xc (surZ (ll := fun _ => l) D xc m) n ω).transpose * (sxx xc n ω)⁻¹) *ᵥ
        (sxy (y h) xc n ω).ofLp = (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp :=
      eq_4_5_14' (ll := fun _ => l) y xc D n ω hxx m h
    rw [e]

/-- Hayashi, (4.6.8), p. 289: the random-effects estimator, GMM with common coefficients and
`Ŵ = (Σ̂ ⊗ S_xx)⁻¹` under the SUR assumption `zᵢₘ = Dₘ'xᵢ`. -/
noncomputable def reEst (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ l :=
  ccEst (kk := fun _ => k) y (surZ (ll := fun _ => l) D xc) (fun _ => xc)
    (fun n ω => (kronS (Sh n ω) (sxx xc n ω))⁻¹) n ω

omit mΩ in
/-- Hayashi, **(4.6.8)**, p. 289: `δ̂_RE = [Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ']⁻¹ Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘyᵢₕ`
(on samples with `Σ̂` and `S_xx` nonsingular). -/
theorem reEst_eq (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    reEst y D xc Sh n ω = mulVecE (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹
      (WithLp.toLp 2 (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        (sxy (y h) (surZ (ll := fun _ => l) D xc m) n ω).ofLp)) := by
  obtain ⟨e1, e2⟩ := eq_4_6_8 y D xc (Sh n ω) n ω hS hxx
  rw [reEst, ccEst, lgmmEst, gmmCoef, ← e1, ← e2]
  simp only [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype l] [DecidableEq l] in
/-- Hayashi, **(4.6.9)**, p. 289 (formula (A.8) and the disappearance of `x`): under the SUR
assumption with `E(xᵢxᵢ')` existing and nonsingular and `Σ` nonsingular,
`Σ_xz'(Σ ⊗ E(xᵢxᵢ'))⁻¹Σ_xz = Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ')`, the inverse of `Avar(δ̂_RE)`. -/
theorem eq_4_6_9 {P : Measure Ω} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hxx : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) (hdet : (sigmaXX P xc).det ≠ 0)
    {σ : Matrix ι ι ℝ} (hσ : σ.det ≠ 0) :
    (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc)).transpose *
        (kronS σ (sigmaXX P xc))⁻¹ *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc) =
      ∑ m, ∑ h, σ⁻¹ m h • sigmaXZ P (surZ (ll := fun _ => l) D xc m)
        (surZ (ll := fun _ => l) D xc h) := by
  rw [kronS_inv hσ hdet, cc_kron_quad _ hdet (ols_sigmaXX_transpose P xc) D]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
    have e : sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) =
        (D m).transpose * sigmaXX P xc * D h := sur_sigmaXZ_lin hxx (D m) (D h)
    rw [e]
  · intro m
    exact (eq_4_5_16' (ll := fun _ => l) hxx hdet D m m).1

/-! ### Proposition 4.7 -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `S_xx →p E(xᵢxᵢ')` for the common instruments under Assumptions 4.2 and 4.5/4.7 (with at least
one equation). -/
theorem cc_plim_sxx [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : ι → EuclideanSpace ℝ l}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y z (fun _ => xc) δ)
    (hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) :
    PlimMat P (sxx xc) (sigmaXX P xc) := by
  intro a b
  set m₀ := Classical.arbitrary ι
  have hf : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      (w m₀).2.2 a * (w m₀).2.2 b :=
    ((covstat_measurable_coord a).comp ((measurable_pi_apply m₀).snd.snd)).mul
      ((covstat_measurable_coord b).comp ((measurable_pi_apply m₀).snd.snd))
  have := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hf (hint a b)
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [setup_sxx_apply, meW]

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `Σ̂ ⊗ S_xx →p Σ ⊗ E(xᵢxᵢ')` when `Σ̂ →p Σ`. -/
theorem cc_plim_kronS [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : ι → ℕ → Ω → EuclideanSpace ℝ l} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : ι → EuclideanSpace ℝ l}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y z (fun _ => xc) δ)
    (hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P) {Sh : ℕ → Ω → Matrix ι ι ℝ}
    {σ : Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (kronS σ (sigmaXX P xc)) := fun p q =>
  cmt_plim_mul (hSh p.1 q.1) (cc_plim_sxx h hint p.2 q.2)

omit [Fintype k] [Fintype ι] [DecidableEq ι] [DecidableEq k] in
/-- `Σ̂ ⊗ S_xx` is measurable. -/
theorem cc_measurable_kronS [Finite k] {xc : ℕ → Ω → EuclideanSpace ℝ k}
    (hx : ∀ t, Measurable (xc t))
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hShm : ∀ n, Measurable (Sh n)) (n : ℕ) :
    Measurable fun ω => kronS (Sh n ω) (sxx xc n ω) := by
  have := Fintype.ofFinite k
  exact Measurable.of_eval_matrix _ fun _ _ =>
    (hShm n).eval_matrix.mul (setup_measurable_sxx hx n).eval_matrix

/-- Hayashi, **Proposition 4.7 (a)** (p. 290): under Assumptions 4.1′, 4.2, 4.3, 4.4′, 4.5 and 4.7
with `xᵢ` the union of the regressors (`zᵢₘ = Dₘ'xᵢ`) and a consistent (measurable) `Σ̂`, the
random-effects estimator (4.6.8) is consistent, asymptotically normal and efficient, with
`Avar(δ̂_RE) = [Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ')]⁻¹` (4.6.9). -/
theorem prop_4_7_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst y D xc Sh) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (reEst y D xc Sh n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ D xc)) W
          (kronS σ (sigmaXX P xc)) - (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m)
    (surZ (ll := fun _ => l) D xc h))⁻¹).PosSemidef) := by
  have L := cc_linGMM h h4 h5
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x (Classical.arbitrary ι)) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  obtain ⟨hc, hn⟩ := lgmm_eff L hS (cc_measurable_kronS (h.meas_x (Classical.arbitrary ι)) hShm)
  have e9 := eq_4_6_9 (D := D) hint hxx hσ
  rw [hSeq, e9] at hn
  refine ⟨hc, hn, fun W hW hQ => ?_⟩
  have := (prop_3_5 _ L.rank L.S_posDef).1 W hW hQ
  rwa [hSeq, e9] at this

/-- Hayashi, **Proposition 4.7 (b)** (p. 290): the estimated asymptotic variance (4.6.10),
`[Σₘ Σₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘzᵢₕ']⁻¹` (the estimated sandwich (4.3.4) on samples with `Σ̂`, `S_xx`
nonsingular), is consistent for `Avar(δ̂_RE)`. -/
theorem prop_4_7_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    PlimMat P (fun n ω => ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω).transpose *
      (kronS (Sh n ω) (sxx xc n ω))⁻¹ * ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω)⁻¹)
      (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹ ∧
    (∀ n ω, (Sh n ω).det ≠ 0 → (sxx xc n ω).det ≠ 0 →
      ((ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n ω).transpose *
        (kronS (Sh n ω) (sxx xc n ω))⁻¹ * ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc) n
    ω)⁻¹ =
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹) := by
  have L := cc_linGMM h h4 h5
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x (Classical.arbitrary ι)) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  have h1 := (lgmm_eff_avar L hS).2
  rw [hSeq, eq_4_6_9 (D := D) hint hxx hσ] at h1
  exact ⟨h1, fun n ω h1 h2 => by rw [(eq_4_6_8 y D xc (Sh n ω) n ω h1 h2).1]⟩

/-- Hayashi, **Proposition 4.7 (c)** (Sargan's statistic, p. 290): with `MK > L`,
`J(δ̂_RE, Ŝ⁻¹) →d χ²(MK − L)`, `Ŝ = Σ̂ ⊗ S_xx`, `gₙ(δ̃) = s_xy − S_xzδ̃` with (4.6.5). -/
theorem prop_4_7_c [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card (Σ _ : ι, k))
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (lgmmJ (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ D xc))
      (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (fun n ω => kronS (Sh n ω) (sxx xc n ω))
      (meSxy (kk := fun _ => k) y (fun _ => xc))) atTop id (fun _ => P)
      (chiSq (Fintype.card (Σ _ : ι, k) - Fintype.card l)) := by
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨Classical.arbitrary ι, a⟩ ⟨Classical.arbitrary ι, b⟩
  have hSeq := eq_4_5_9 (h.meas_x (Classical.arbitrary ι)) h5.g_sq h47
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx xc n ω)) (meSmat (kk := fun _ => k)
      (ll := fun _ => l) P y (surZ D xc) (fun _ => xc) (fun _ => δ)) := by
    rw [hSeq]
    exact cc_plim_kronS h hint hSh
  exact lgmm_jtest hKL L hS (cc_measurable_kronS (h.meas_x (Classical.arbitrary ι)) hShm)

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Pooled OLS

Hayashi, *Econometrics* (2000), §4.6, pp. 290–291, and Analytical Exercise 11 (p. 316).

Pooled OLS is the common-coefficient GMM estimator (4.6.8) with `σ̂ᵐʰ = 1` for `m = h` and `0`
otherwise, i.e. with `Ŵ = I_M ⊗ S_xx⁻¹` (`pooledGMM`), under the SUR assumption `zᵢₘ = Dₘ'xᵢ`.

* (4.6.11): it equals `[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹Σₘ (1/n)Σᵢ zᵢₘyᵢₘ` (`pooledEst`, `eq_4_6_11`), OLS on
  the pooled sample of size `Mn` (`eq_4_6_11_pooled`).
* (4.6.12) and **Analytical Exercise 11**: it is the efficient GMM estimator exploiting
  `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}ε_{iM}) = 0`, an IV estimator since there are as many orthogonality
  conditions as coefficients (`eq_4_6_12`, `exercise_4_11`).
* (4.6.13)–(4.6.14): consistency and asymptotic normality with the sandwich
  `[Σₘ E(zᵢₘzᵢₘ')]⁻¹[Σₘ Σₕ σₘₕE(zᵢₘzᵢₕ')][Σₘ E(zᵢₘzᵢₘ')]⁻¹` and its consistent estimate
  (`eq_4_6_13`, `eq_4_6_14`); `E(Zᵢ'Zᵢ) = Σₘ E(zᵢₘzᵢₘ')` is nonsingular (Review Question 4.6.7(b),
  `review_4_6_7_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, (4.6.11), p. 291: pooled OLS, `[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹ Σₘ (1/n)Σᵢ zᵢₘyᵢₘ`. -/
noncomputable def pooledEst (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ l :=
  mulVecE (∑ m, sxx (z m) n ω)⁻¹ (∑ m, sxy (y m) (z m) n ω)

/-- Hayashi, p. 290: pooled OLS as a GMM estimator, (4.6.8) with `σ̂ᵐʰ = δₘₕ`, that is the
common-coefficient GMM estimator with `Ŵ = I_M ⊗ ((1/n)Σᵢ xᵢxᵢ')⁻¹`. -/
noncomputable def pooledGMM (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  ccEst (kk := fun _ => k) y (surZ (ll := fun _ => l) D xc) (fun _ => xc)
    (fun n ω => kronS 1 (sxx xc n ω)⁻¹) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- The rows of the stacked `S_xz` under the SUR assumption are `S_xxDₘ`. -/
theorem pooled_rows (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m : ι) :
    ccRows (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω) m =
      sxx xc n ω * D m :=
  sur_sxz xc (D m) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- `(1/n)Σᵢ zᵢₘzᵢₘ' = Dₘ'S_xxDₘ` under the SUR assumption. -/
theorem pooled_szz (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m h : ι) :
    sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω =
      (D m).transpose * sxx xc n ω * D h :=
  sur_sxz_lin xc (D m) (D h) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- `(1/n)Σᵢ zᵢₘzᵢₘ' = Dₘ'S_xxDₘ` (as `S_zz,m`). -/
theorem pooled_sxx_z (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m : ι) : sxx (surZ (ll := fun _ => l) D xc m) n ω = (D m).transpose * sxx xc n ω * D m :=
  pooled_szz D xc n ω m m

/-- Summing a double sum against the identity keeps the diagonal. -/
theorem pooled_sum_one {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : ι → ι → X) :
    ∑ m, ∑ h, (1 : Matrix ι ι ℝ) m h • f m h = ∑ m, f m m := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Matrix.one_apply, ite_smul]

omit mΩ in
/-- Hayashi, **(4.6.11)**, p. 291: pooled OLS, the GMM estimator (4.6.8) with `σ̂ᵐʰ = δₘₕ`, is
`[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹ Σₘ (1/n)Σᵢ zᵢₘyᵢₘ` (on samples with `S_xx` nonsingular). -/
theorem eq_4_6_11 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) :
    pooledGMM y D xc n ω = pooledEst y (surZ (ll := fun _ => l) D xc) n ω := by
  have hEt := sur_sxx_transpose xc n ω
  have hQ := cc_kron_quad (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc)
    n ω) hxx hEt D (pooled_rows D xc n ω) 1
  have hv := cc_kron_vec (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc)
    n ω) hxx hEt D (pooled_rows D xc n ω) 1 (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp
  rw [pooled_sum_one] at hQ hv
  have e1 : ∑ m, (D m).transpose * sxx xc n ω * D m =
      ∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω :=
    Finset.sum_congr rfl fun m _ => (pooled_szz D xc n ω m m).symm
  have e2 : ∑ m, ((D m).transpose *ᵥ fun a => (meSxy (kk := fun _ => k) y (fun _ => xc) n ω) ⟨m, a⟩)
      = (∑ m, sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω).ofLp := by
    rw [WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := sur_sxy xc (D m) (y m) n ω
    rw [show sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω =
      mulVecE (D m).transpose (sxy (y m) xc n ω) from this]
    rfl
  rw [e1] at hQ
  rw [e2] at hv
  rw [pooledGMM, ccEst, lgmmEst, gmmCoef, pooledEst]
  simp only [mulVecE]
  rw [Matrix.mul_assoc _ _ (kronS 1 (sxx xc n ω)⁻¹), ← Matrix.mulVec_mulVec, hv, hQ]

omit mΩ [DecidableEq ι] in
/-- Hayashi, p. 291: pooled OLS "is simply the OLS estimator on the sample of size `Mn`":
`(Σᵢ Σₘ zᵢₘzᵢₘ')⁻¹ Σᵢ Σₘ zᵢₘyᵢₘ` (for `n ≥ 1` with the moment matrix nonsingular). -/
theorem eq_4_6_11_pooled (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ)
    (ω : Ω) (hn : n ≠ 0)
    (hdet : (∑ t ∈ Finset.range n, ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ)).det ≠ 0) :
    pooledEst y z n ω = mulVecE (∑ t ∈ Finset.range n, ∑ m,
        vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ))⁻¹
      (∑ t ∈ Finset.range n, ∑ m, y m t ω • z m t ω) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hA : ∑ m, sxx (z m) n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ∑ m,
      vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ) := by
    simp only [sxx, sampleMeanMat, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hb : ∑ m, sxy (y m) (z m) n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ∑ m,
      y m t ω • z m t ω := by
    simp only [sxy, sampleMean, Finset.smul_sum]
    rw [Finset.sum_comm]
  set A := ∑ t ∈ Finset.range n, ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ)
  have hinv : ((n : ℝ)⁻¹ • A)⁻¹ = (n : ℝ) • A⁻¹ := by
    apply inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn),
      one_smul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
  rw [pooledEst, hA, hb, hinv, ols_mulVecE_smul]
  ext j
  simp only [mulVecE, PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Pi.smul_apply,
    WithLp.ofLp_toLp]
  field_simp

/-! ### Analytical Exercise 11 -/

/-- The `Σₘ Kₘ × L` stacking `F = [D₁; …; D_M]` with `F'gᵢ = Σₘ zᵢₘεᵢₘ`. -/
def pooledF (D : ι → Matrix k l ℝ) : Matrix (Σ _ : ι, k) l ℝ :=
  Matrix.of fun p j => D p.1 p.2 j

omit mΩ [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- Hayashi, **(4.6.12)**, p. 291, and Analytical Exercise 11: under the SUR assumption the `L`
orthogonality conditions `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}ε_{iM}) = 0` are the linear combinations `F'gᵢ` of
the `MK` orthogonality conditions, `F = [D₁; …; D_M]`. -/
theorem eq_4_6_12 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    mulVecE (pooledF D).transpose
        (meG (kk := fun _ => k) (ll := fun _ => l) y (surZ D xc) (fun _ => xc) (fun _ => δ) t ω) =
      ∑ m, olsErr (y m) (surZ (ll := fun _ => l) D xc m) δ t ω • surZ (ll := fun _ => l) D xc m t ω
    := by
  ext j
  simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply, pooledF,
    Matrix.of_apply, Fintype.sum_sigma, me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, surZ, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

omit mΩ [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `F'S_xz = Σₘ (1/n)Σᵢ zᵢₘzᵢₘ'` and `F's_xy = Σₘ (1/n)Σᵢ zᵢₘyᵢₘ`: the sample analogue of the
orthogonality conditions (4.6.12) is `gₙ(δ̃) = Σₘ s_zy,m − (Σₘ S_zz,m)δ̃` (the hint to
Analytical Exercise 11). -/
theorem pooled_F_moments (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (pooledF D).transpose * ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω = ∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω ∧
    mulVecE (pooledF D).transpose (meSxy (kk := fun _ => k) y (fun _ => xc) n ω) =
      ∑ m, sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pooledF, Matrix.of_apply,
      Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : sxx (surZ (ll := fun _ => l) D xc m) n ω i j =
        ((D m).transpose * (sxx xc n ω * D m)) i j := by
      rw [← Matrix.mul_assoc]
      exact congrFun (congrFun (pooled_szz D xc n ω m m) i) j
    have h2 : ∀ a, sxz xc (surZ (ll := fun _ => l) D xc m) n ω a j = (sxx xc n ω * D m) a j :=
      fun a => congrFun (congrFun (sur_sxz xc (D m) n ω) a) j
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_apply, ← h2 a]
    rfl
  · ext j
    simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply, pooledF,
      Matrix.of_apply, Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := congrArg (fun v : EuclideanSpace ℝ l => v j) (sur_sxy xc (D m) (y m) n ω)
    simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
    exact this.symm

omit mΩ [DecidableEq ι] [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 11** (p. 316): for the model of Proposition 4.7, the GMM
estimator exploiting the `L` orthogonality conditions `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}εᵢₘ) = 0` (with any
nonsingular weighting matrix — in particular the efficient one) is the IV estimator solving
`gₙ(δ̃) = 0`, which is pooled OLS (on samples with `Σₘ S_zz,m` nonsingular). -/
theorem exercise_4_11 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (W : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω)
    (hdet : (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) :
    lgmmEst (fun n ω => (pooledF D).transpose * ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω) W
      (fun n ω => mulVecE (pooledF D).transpose (meSxy (kk := fun _ => k) y (fun _ => xc) n ω))
      n ω = pooledEst y (surZ (ll := fun _ => l) D xc) n ω := by
  obtain ⟨e1, e2⟩ := pooled_F_moments y D xc n ω
  rw [lgmmEst, e1, e2, eq_3_4_4 _ _ hdet hW, pooledEst]

/-! ### Asymptotic variance of pooled OLS: (4.6.13)–(4.6.14) -/

omit [Fintype ι] [Fintype k] in
omit [DecidableEq ι] [DecidableEq k] in
/-- `(Σ ⊗ B)' = Σ' ⊗ B'`. -/
theorem kronS_transpose (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (kronS Sg B).transpose = kronS Sg.transpose B.transpose := by
  ext p q
  rfl

/-- The pooled-OLS sandwich: with `A` stacked with blocks `EDₘ`, `W = I ⊗ E⁻¹` and
`S = C ⊗ E`, `sandwich(A, W, S) = [Σₘ Dₘ'EDₘ]⁻¹[Σₘ Σₕ cₘₕDₘ'EDₕ][Σₘ Dₘ'EDₘ]⁻¹`. -/
theorem pooled_sandwich_alg (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) :
    sandwich A (kronS 1 E⁻¹) (kronS C E) =
      (∑ m, (D m).transpose * E * D m)⁻¹ * (∑ m, ∑ h, C m h • ((D m).transpose * E * D h)) *
        (∑ m, (D m).transpose * E * D m)⁻¹ := by
  have hu := isUnit_iff_ne_zero.2 hE
  have hQ := cc_kron_quad A hE hEt D hA 1
  rw [pooled_sum_one] at hQ
  have hmid : A.transpose * kronS (1 : Matrix ι ι ℝ) E⁻¹ * kronS C E *
      kronS (1 : Matrix ι ι ℝ) E⁻¹ * A = A.transpose * kronS C E⁻¹ * A := by
    have : kronS (1 : Matrix ι ι ℝ) E⁻¹ * kronS C E * kronS (1 : Matrix ι ι ℝ) E⁻¹ =
        kronS C E⁻¹ := by
      rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one, nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [← this]
    simp only [Matrix.mul_assoc]
  rw [sandwich, hQ, hmid, cc_kron_quad A hE hEt D hA C]

/-- Hayashi, **(4.6.13)**, p. 291: under the assumptions of Proposition 4.7 (with at least one
equation and one instrument), pooled OLS (the GMM estimator with `Ŵ = I_M ⊗ S_xx⁻¹`) is
consistent and asymptotically normal with
`Avar(δ̂_pooled OLS) = [Σₘ E(zᵢₘzᵢₘ')]⁻¹[Σₘ Σₕ σₘₕE(zᵢₘzᵢₕ')][Σₘ E(zᵢₘzᵢₘ')]⁻¹`. -/
theorem eq_4_6_13 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    TendstoInMeasure P (pooledGMM y D xc) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (pooledGMM y D xc n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m))⁻¹ *
          (∑ m, ∑ h, σ m h •
            sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h)) *
          (∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m)
            (surZ (ll := fun _ => l) D xc m))⁻¹)) := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hEt := ols_sigmaXX_transpose P xc
  have hsxx := cc_plim_sxx h hint
  have hW : PlimMat P (fun n ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹)
      (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹) :=
    fun p q => cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (cmt_plimMat_inv hsxx hdet p.2 q.2)
  have hWm : ∀ n, Measurable fun ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹ := fun n =>
    Measurable.of_eval_matrix _ fun _ _ => measurable_const.mul
      (setup_measurable_inv.comp (setup_measurable_sxx (h.meas_x m₀) n)).eval_matrix
  have hWt : (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹).transpose =
      kronS 1 (sigmaXX P xc)⁻¹ := by
    rw [kronS_transpose, Matrix.transpose_one, Matrix.transpose_nonsing_inv, hEt]
  have hrows : ∀ m, ccRows (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc)
      (surZ (ll := fun _ => l) D xc)) m = sigmaXX P xc * D m := fun m =>
    (eq_4_5_16' (ll := fun _ => l) hint hdet D m m).1
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQpd := gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank
  have hQ := hQpd.det_pos.ne'
  have hzz : ∀ m h', sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h') =
      (D m).transpose * sigmaXX P xc * D h' := fun m h' => sur_sigmaXZ_lin hint (D m) (D h')
  refine ⟨lgmm_consistent L hW hQ, ?_⟩
  have hn := lgmm_normal L hWm hW hWt hQ
  rw [eq_4_5_9 (h.meas_x m₀) h5.g_sq h47, pooled_sandwich_alg _ hdet hEt D hrows σ] at hn
  simp only [hzz]
  exact hn

/-- Hayashi, **(4.6.14)**, p. 291: on samples with `S_xx` nonsingular the estimated sandwich of
pooled OLS is `[Σₘ S_zz,m]⁻¹[Σₘ Σₕ σ̂ₘₕ(1/n)Σᵢ zᵢₘzᵢₕ'][Σₘ S_zz,m]⁻¹`, and (with `Σ̂ →p Σ`) it is
consistent for `Avar(δ̂_pooled OLS)`. -/
theorem eq_4_6_14 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    (∀ n ω, (sxx xc n ω).det ≠ 0 →
      sandwich (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω)
        (kronS 1 (sxx xc n ω)⁻¹) (kronS (Sh n ω) (sxx xc n ω)) =
      (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω)⁻¹ * (∑ m, ∑ h, Sh n ω m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω) *
        (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω)⁻¹) ∧
    PlimMat P (fun n ω => sandwich (ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω) (kronS 1 (sxx xc n ω)⁻¹) (kronS (Sh n ω) (sxx xc n ω)))
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
        (kronS 1 (sigmaXX P xc)⁻¹) (kronS σ (sigmaXX P xc))) := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hsxx := cc_plim_sxx h hint
  have hW : PlimMat P (fun n ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹)
      (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹) :=
    fun p q => cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (cmt_plimMat_inv hsxx hdet p.2 q.2)
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQ := (gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank).det_pos.ne'
  refine ⟨fun n ω hxx => ?_, lgmm_avar (cc_plim_sxz h) hW hQ (cc_plim_kronS h hint hSh)⟩
  rw [pooled_sandwich_alg _ hxx (sur_sxx_transpose xc n ω) D (pooled_rows D xc n ω)]
  simp only [pooled_szz, pooled_sxx_z]

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.7(b)** (p. 296): under the assumptions of Proposition 4.7,
`E(Zᵢ'Zᵢ) = Σₘ E(zᵢₘzᵢₘ')` (4.6.13′) is invertible (replace `Σ⁻¹` by `I` in (a)): it is
`Σ_xz'(I ⊗ E(xᵢxᵢ')⁻¹)Σ_xz` with `Σ_xz` of full column rank. -/
theorem review_4_6_7_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m)).PosDef := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hrows : ∀ m, ccRows (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc)
      (surZ (ll := fun _ => l) D xc)) m = sigmaXX P xc * D m := fun m =>
    (eq_4_5_16' (ll := fun _ => l) hint hdet D m m).1
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQpd := gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank
  rw [cc_kron_quad _ hdet (ols_sigmaXX_transpose P xc) D hrows, pooled_sum_one] at hQpd
  have hzz : ∀ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m) =
      (D m).transpose * sigmaXX P xc * D m := fun m => sur_sigmaXZ_lin hint (D m) (D m)
  simp only [hzz]
  exact hQpd

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Beautifying the formulas; the restriction that isn't

Hayashi, *Econometrics* (2000), §4.6, pp. 292–296, with Review Questions 4.6.1 and 4.6.4–4.6.7.

* (4.6.15) `Zᵢ` (`ccZ`), (4.6.1′) `yᵢ = Zᵢδ + εᵢ` (`eq_4_6_1'`), the algebraic results (4.6.16a)–
  (4.6.16b) (`eq_4_6_16a`, `eq_4_6_16b`), (4.6.17)–(4.6.18) (`eq_4_6_17`, `eq_4_6_18`) and the
  rewritten random-effects and pooled OLS formulas (4.6.8′)–(4.6.14′) (`eq_4_6_8'`, `eq_4_6_9'`,
  `eq_4_6_10'`, `eq_4_6_11'`, `eq_4_6_13'`).
* Review Question 4.6.5, "the restriction that isn't": the model of §4.1 is the common-coefficient
  model with `zᵢₘ` padded by zeros (`ccEmbed`, `review_4_6_5_a`–`review_4_6_5_c`).
* Review Questions 4.6.1 (`review_4_6_1_a`, `review_4_6_1_b`), 4.6.4 (`review_4_6_4`), 4.6.6
  (`review_4_6_6`) and 4.6.7(a) (`review_4_6_7_a`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open scoped Kronecker

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### (4.6.15)–(4.6.18) -/

/-- Hayashi, (4.6.15), p. 292: the `M × L` matrix `Zᵢ` whose `m`-th row is `zᵢₘ'`. -/
def ccZ (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) : Matrix ι l ℝ :=
  Matrix.of fun m j => z m t ω j

omit mΩ [Fintype ι] [DecidableEq ι] [DecidableEq l] in
/-- Hayashi, (4.6.1′), p. 292: `yᵢ = Zᵢδ + εᵢ`, with `yᵢ = (yᵢₘ)ₘ` and `εᵢ = (εᵢₘ)ₘ`. -/
theorem eq_4_6_1' (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    (fun m => y m t ω) = ccZ z t ω *ᵥ δ.ofLp + fun m => olsErr (y m) (z m) δ t ω := by
  funext m
  simp [ccZ, olsErr, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    mul_comm]

omit [DecidableEq ι] [DecidableEq l] in
omit mΩ [Fintype l] in
/-- Hayashi, **(4.6.16b)**, p. 292: for any `M × M` matrix `C`,
`Σₘ Σₕ cₘₕzᵢₘzᵢₕ' = Zᵢ'CZᵢ` and `Σₘ Σₕ cₘₕzᵢₘyᵢₕ = Zᵢ'Cyᵢ`. -/
theorem eq_4_6_16b (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ)
    (C : Matrix ι ι ℝ) (t : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • vecMulVec (z m t ω : l → ℝ) (z h t ω : l → ℝ) =
      (ccZ z t ω).transpose * C * ccZ z t ω ∧
    ∑ m, ∑ h, C m h • (y h t ω • (z m t ω : l → ℝ)) =
      ((ccZ z t ω).transpose * C) *ᵥ fun m => y m t ω := by
  constructor
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, ccZ, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => by ring
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, ccZ, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => by ring

omit [DecidableEq l] in
omit [DecidableEq ι] mΩ [Fintype l] in
/-- Hayashi, **(4.6.16a)**, p. 292: `Σₘ zᵢₘzᵢₘ' = Zᵢ'Zᵢ` and `Σₘ zᵢₘyᵢₘ = Zᵢ'yᵢ` (the case
`C = I` of (4.6.16b)). -/
theorem eq_4_6_16a (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ) = (ccZ z t ω).transpose * ccZ z t ω ∧
    ∑ m, y m t ω • (z m t ω : l → ℝ) = (ccZ z t ω).transpose *ᵥ fun m => y m t ω := by
  classical
  obtain ⟨h1, h2⟩ := eq_4_6_16b z y (1 : Matrix ι ι ℝ) t ω
  rw [pooled_sum_one, Matrix.mul_one] at h1 h2
  exact ⟨h1, h2⟩

omit [DecidableEq l] in
/-- Exchanging three finite sums. -/
theorem me_triple_swap {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq l] in
omit [DecidableEq ι] in
omit mΩ [Fintype l] in
/-- Hayashi, **(4.6.18)**, p. 292: `Σₘ Σₕ cₘₕ(1/n)Σᵢ zᵢₘzᵢₕ' = (1/n)Σᵢ Zᵢ'CZᵢ`. -/
theorem eq_4_6_18 (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (C : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (ccZ z t ω).transpose * C * ccZ z t ω := by
  have e : ∀ t, (ccZ z t ω).transpose * C * ccZ z t ω =
      ∑ m, ∑ h, C m h • vecMulVec (z m t ω : l → ℝ) (z h t ω : l → ℝ) := fun t =>
    ((eq_4_6_16b z (fun _ _ _ => 0) C t ω).1).symm
  ext i j
  simp only [e, sxz, sampleMeanMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Finset.mul_sum]
  rw [me_triple_swap]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun h _ => by ring

omit [DecidableEq l] in
omit [DecidableEq ι] in
omit mΩ in
/-- Hayashi, **(4.6.17)**, p. 292: `Σₘ Σₕ cₘₕ(1/n)Σᵢ zᵢₘyᵢₕ = (1/n)Σᵢ Zᵢ'Cyᵢ`. -/
theorem eq_4_6_17 (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (y : ι → ℕ → Ω → ℝ) (C : Matrix ι ι ℝ)
    (n : ℕ) (ω : Ω) :
    ∑ m, ∑ h, C m h • (sxy (y h) (z m) n ω : l → ℝ) =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ((ccZ z t ω).transpose * C) *ᵥ fun m => y m t ω := by
  have e : ∀ t, ((ccZ z t ω).transpose * C) *ᵥ (fun m => y m t ω) =
      ∑ m, ∑ h, C m h • (y h t ω • (z m t ω : l → ℝ)) := fun t =>
    ((eq_4_6_16b z y C t ω).2).symm
  funext i
  simp only [e, sxy, sampleMean, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [me_triple_swap]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun h _ => by ring

omit mΩ in
/-- Hayashi, **(4.6.8′)**, p. 293: `δ̂_RE = ((1/n)Σᵢ Zᵢ'Σ̂⁻¹Zᵢ)⁻¹ (1/n)Σᵢ Zᵢ'Σ̂⁻¹yᵢ` (on samples
with `Σ̂` and `S_xx` nonsingular). -/
theorem eq_4_6_8' (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    reEst y D xc Sh n ω = mulVecE ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose * (Sh n ω)⁻¹ *
          ccZ (surZ (ll := fun _ => l) D xc) t ω)⁻¹
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        ((ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose * (Sh n ω)⁻¹) *ᵥ
          fun m => y m t ω)) := by
  rw [reEst_eq y D xc Sh n ω hS hxx, eq_4_6_18, eq_4_6_17]

/-- The expectation `E(Zᵢ'CZᵢ)` of the random `L × L` matrix `Z₀'CZ₀`, entry by entry. -/
noncomputable def ccEZCZ (P : Measure Ω) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (C : Matrix ι ι ℝ) : Matrix l l ℝ :=
  Matrix.of fun i j => ∫ ω, ((ccZ z 0 ω).transpose * C * ccZ z 0 ω) i j ∂P

omit [DecidableEq l] in
omit [DecidableEq ι] in
/-- Hayashi, the population form of (4.6.16b): if every `zᵢₘ` is square integrable,
`Σₘ Σₕ cₘₕE(zᵢₘzᵢₕ') = E(Zᵢ'CZᵢ)`. -/
theorem cc_EZCZ (P : Measure Ω) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (C : Matrix ι ι ℝ) :
    ∑ m, ∑ h, C m h • sigmaXZ P (z m) (z h) = ccEZCZ P z C := by
  have hint : ∀ m h i j, Integrable (fun ω => z m 0 ω i * z h 0 ω j) P := fun m h i j =>
    (lln_memLp_two_coord (hz2 m) i).integrable_mul (lln_memLp_two_coord (hz2 h) j)
  ext i j
  simp only [ccEZCZ, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    sigmaXZ]
  have e : ∀ ω, ((ccZ z 0 ω).transpose * C * ccZ z 0 ω) i j =
      ∑ m, ∑ h, C m h * (z m 0 ω i * z h 0 ω j) := fun ω => by
    have := congrFun (congrFun (eq_4_6_16b z (fun _ _ _ => 0) C 0 ω).1 i) j
    rw [← this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp only [e]
  rw [integral_finsetSum Finset.univ fun m _ => integrable_finsetSum Finset.univ fun h _ =>
    (hint m h i j).const_mul (C m h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => (hint m h i j).const_mul _]
  exact Finset.sum_congr rfl fun h _ => by rw [integral_const_mul]

/-- Hayashi, **(4.6.9′)**, p. 293: under the assumptions of Proposition 4.7 (with at least one
equation and instrument), `Avar(δ̂_RE) = (E(Zᵢ'Σ⁻¹Zᵢ))⁻¹`. -/
theorem eq_4_6_9' [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (∑ m, ∑ h, σ⁻¹ m h •
      sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h))⁻¹ =
      (ccEZCZ P (surZ (ll := fun _ => l) D xc) σ⁻¹)⁻¹ := by
  have hx2 := homo_x_memLp h.meas_x h5 h47 (Classical.arbitrary ι)
  rw [cc_EZCZ P _ (fun m => sur_z_memLp hx2 (D m))]

omit [DecidableEq k] in
omit mΩ in
/-- Hayashi, **(4.6.10′)**, p. 293: the estimated `Avar(δ̂_RE)` is `((1/n)Σᵢ Zᵢ'Σ̂⁻¹Zᵢ)⁻¹` (on
samples with `Σ̂`, `S_xx` nonsingular). -/
theorem eq_4_6_10' (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    (∑ m, ∑ h, Sh⁻¹ m h •
      sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹ =
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (ccZ (surZ (ll := fun _ => l) D xc) t ω).transpose *
        Sh⁻¹ * ccZ (surZ (ll := fun _ => l) D xc) t ω)⁻¹ := by
  rw [eq_4_6_18]

omit [DecidableEq ι] mΩ in
/-- Hayashi, **(4.6.11′)**, p. 293: pooled OLS is `((1/n)Σᵢ Zᵢ'Zᵢ)⁻¹(1/n)Σᵢ Zᵢ'yᵢ`. -/
theorem eq_4_6_11' (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    pooledEst y z n ω = mulVecE ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ z t ω).transpose * ccZ z t ω)⁻¹
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (ccZ z t ω).transpose *ᵥ fun m => y m t ω)) := by
  classical
  have h1 := eq_4_6_18 z (1 : Matrix ι ι ℝ) n ω
  have h2 := eq_4_6_17 z y (1 : Matrix ι ι ℝ) n ω
  rw [pooled_sum_one] at h1 h2
  simp only [Matrix.mul_one] at h1 h2
  rw [pooledEst, show (∑ m, sxx (z m) n ω) = ∑ m, sxz (z m) (z m) n ω from rfl, h1, ← h2]
  congr 1
  ext j
  simp [WithLp.ofLp_sum]

/-- Hayashi, **(4.6.13′)**, p. 293: `Avar(δ̂_pooled OLS) = [E(Zᵢ'Zᵢ)]⁻¹E(Zᵢ'ΣZᵢ)[E(Zᵢ'Zᵢ)]⁻¹`,
the form of (4.6.13) when the `zᵢₘ` are square integrable. -/
theorem eq_4_6_13' {P : Measure Ω} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (σ : Matrix ι ι ℝ) :
    (∑ m, sigmaXZ P (z m) (z m))⁻¹ * (∑ m, ∑ h, σ m h • sigmaXZ P (z m) (z h)) *
        (∑ m, sigmaXZ P (z m) (z m))⁻¹ =
      (ccEZCZ P z 1)⁻¹ * ccEZCZ P z σ * (ccEZCZ P z 1)⁻¹ := by
  rw [← cc_EZCZ P z hz2 σ, ← cc_EZCZ P z hz2 1, pooled_sum_one]

/-! ### Review questions -/

omit [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- Hayashi, **Review Question 4.6.4** (p. 294): with common instruments `xᵢₘ = xᵢ`,
`S_xz = (1/n)Σᵢ Zᵢ ⊗ xᵢ` and `s_xy = (1/n)Σᵢ yᵢ ⊗ xᵢ` (in Kronecker form, `xᵢzᵢₘ' = zᵢₘ' ⊗ xᵢ`),
and `Σ_xz = E(Zᵢ ⊗ xᵢ)`. -/
theorem review_4_6_4 (P : Measure Ω) (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (m : ι) (a : k) (j : l) :
    ccSxz (kk := fun _ => k) (fun _ => xc) z n ω ⟨m, a⟩ j = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (ccZ z t ω ⊗ₖ replicateCol Unit (xc t ω : k → ℝ)) (m, a) (j, ()) ∧
    meSxy (kk := fun _ => k) y (fun _ => xc) n ω ⟨m, a⟩ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (replicateCol Unit (fun m => y m t ω) ⊗ₖ replicateCol Unit (xc t ω : k → ℝ))
        (m, a) ((), ()) ∧
    ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) z ⟨m, a⟩ j =
      ∫ ω, (ccZ z 0 ω ⊗ₖ replicateCol Unit (xc 0 ω : k → ℝ)) (m, a) (j, ()) ∂P := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ccSxz, Matrix.of_apply, gset_sxz_apply, kronecker_apply, ccZ,
      replicateCol_apply]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · simp only [meSxy, sxy, sampleMean, kronecker_apply, replicateCol_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      PiLp.smul_apply]
  · simp only [ccSigmaXZ, sigmaXZ, Matrix.of_apply, kronecker_apply, ccZ, replicateCol_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [Fintype ι] [DecidableEq ι] [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.1** (p. 294): if two regressors coincide in every equation
(e.g. `zᵢₘ₁ = zᵢₘ₂ = 1` for all `i, m`), the rank condition (Assumption 4.4′) is violated: two
columns of `Σ_xz` are equal. -/
theorem review_4_6_1_a [Finite ι] {kk : ι → Type*} [∀ m, Finite (kk m)] {P : Measure Ω}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {z : ι → ℕ → Ω → EuclideanSpace ℝ l}
    {j₁ j₂ : l} (hj : j₁ ≠ j₂) (hz : ∀ m ω, z m 0 ω j₁ = z m 0 ω j₂) :
    ¬ Assumption44' P x z := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro hinj
  have h0 : ccSigmaXZ P x z *ᵥ (Pi.single j₁ 1 - Pi.single j₂ 1) = ccSigmaXZ P x z *ᵥ 0 := by
    funext p
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_zero,
      Pi.zero_apply, ccSigmaXZ, sigmaXZ, Matrix.col_apply, Matrix.of_apply, hz, sub_self]
  have := congrFun (hinj h0) j₁
  simp [hj] at this

/-- Hayashi, **Review Question 4.6.1** (p. 294), second part ("would your answer change if
`zᵢₘ₂ = m`? It should"): with a constant instrument and regressors `zᵢₘ = (1, m)'` in a
two-equation system, `Σ_xz = [1 1; 1 2]` has full column rank, whereas `zᵢₘ = (1, 1)'` gives
`[1 1; 1 1]`, of rank one. -/
theorem review_4_6_1_b :
    (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≠ 2 := by
  constructor
  · have h : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]; norm_num
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))]
    simp
  · intro h2
    have h : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = Fintype.card (Fin 2) := by
      simpa using h2
    rw [loewner_rank_eq_card_iff_injective] at h
    have := @h ![1, -1] 0 (by
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have := congrFun this 0
    simp at this

/-- Hayashi, Review Question 4.6.5 (p. 295): the regressors of §4.1 padded with zeros, `zᵢₘ` with
`zᵢₘ*` in the `m`-th block of `Σₘ Lₘ` rows and zeros elsewhere. -/
noncomputable def ccEmbed {ll : ι → Type*} (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    ι → ℕ → Ω → EuclideanSpace ℝ (Σ m, ll m) :=
  fun m t ω => WithLp.toLp 2 fun p => Pi.single (M := fun h => ll h → ℝ) m (zs m t ω).ofLp p.1 p.2

omit mΩ in
/-- Hayashi, **Review Question 4.6.5 (a)** (p. 295): Assumption 4.1 is a special case of
Assumption 4.1′: with the padded regressors and the stacked `δ = (δ₁*', …, δ_M*')'`,
`zᵢₘ'δ = zᵢₘ*'δₘ*`, so the errors of the two formulations coincide. -/
theorem review_4_6_5_a {ll : ι → Type*} [∀ m, Fintype (ll m)]
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (d : (m : ι) → EuclideanSpace ℝ (ll m))
    (m : ι) (t : ℕ) (ω : Ω) :
    inner ℝ (ccEmbed zs m t ω) (meStack d) = inner ℝ (zs m t ω) (d m) := by
  simp only [ccEmbed, meStack, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fintype.sum_sigma]
  rw [Finset.sum_eq_single m]
  · simp
  · intro h _ hm
    simp [hm]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

omit mΩ [Fintype ι] in
/-- Hayashi, **Review Question 4.6.5 (c)** (p. 295): with the padded regressors the stacked
`S_xz` of (4.6.5) is the block-diagonal `S_xz` of (4.2.2), whose `m`-th block is
`(1/n)Σᵢ xᵢₘzᵢₘ*'`, so (4.6.6) becomes (4.2.6). -/
theorem review_4_6_5_c {ll : ι → Type*} {kk : ι → Type*}
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    ccSxz x (ccEmbed zs) n ω = meSxz x zs n ω := by
  ext ⟨m, a⟩ ⟨h, j⟩
  by_cases hmh : m = h
  · subst hmh
    simp [ccSxz, meSxz, gset_sxz_apply, ccEmbed]
  · simp [ccSxz, meSxz, gset_sxz_apply, ccEmbed, blockDiagonal'_apply_ne _ _ _ hmh,
      Ne.symm hmh]

omit [Fintype ι] in
/-- Hayashi, Review Question 4.6.5 (b)–(c) (p. 295), population form: with the padded regressors
`Σ_xz` of (4.6.4) is the block-diagonal `Σ_xz` of (4.1.9). -/
theorem review_4_6_5_c' {ll : ι → Type*} {kk : ι → Type*}
    (P : Measure Ω) (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    ccSigmaXZ P x (ccEmbed zs) = meSigmaXZ P x zs := by
  ext ⟨m, a⟩ ⟨h, j⟩
  by_cases hmh : m = h
  · subst hmh
    simp [ccSigmaXZ, meSigmaXZ, sigmaXZ, ccEmbed]
  · simp [ccSigmaXZ, meSigmaXZ, sigmaXZ, ccEmbed, blockDiagonal'_apply_ne _ _ _ hmh,
      Ne.symm hmh]

/-- Hayashi, **Review Question 4.6.5 (b)** (p. 295): with the padded regressors, Assumption 4.4′
becomes Assumption 4.4. -/
theorem review_4_6_5_b {ll : ι → Type*} [∀ m, Fintype (ll m)]
    {kk : ι → Type*} [∀ m, Finite (kk m)] (P : Measure Ω)
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (zs : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) :
    Assumption44' P x (ccEmbed zs) ↔ Assumption44 P x zs := by
  classical
  have : ∀ m, Fintype (kk m) := fun m => Fintype.ofFinite (kk m)
  rw [Assumption44', review_4_6_5_c' P x zs]
  exact me_rank_iff _

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.6** (p. 295): in the random-effects model (SUR assumption with
`zᵢₘ = Dₘ'xᵢ`, `Dₘ` of full column rank), Assumptions 4.5 and 4.7 imply Assumption 4.4′: they
imply Assumption 4.4 (Review Question 4.5.7), which is stronger. -/
theorem review_4_6_6 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ} (hx : ∀ t, Measurable (xc t))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) (hD : ∀ m, (D m).rank = Fintype.card l) :
    Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc) :=
  cc_44_of_44 (review_4_5_7 (ll := fun _ => l) hx h5 h47 hD)

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.7(a)** (p. 295): under the assumptions of Proposition 4.7,
`E(Zᵢ'Σ⁻¹Zᵢ) = Σₘ Σₕ σᵐʰE(zᵢₘzᵢₕ') = Σ_xz'(Σ⁻¹ ⊗ [E(xᵢxᵢ')]⁻¹)Σ_xz` is nonsingular (indeed
positive definite), `Σ_xz` having full column rank by Assumption 4.4′. -/
theorem review_4_6_7_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (ccEZCZ P (surZ (ll := fun _ => l) D xc) σ⁻¹).PosDef := by
  have L := cc_linGMM h h4 h5
  have m₀ := Classical.arbitrary ι
  obtain ⟨hσ, hxx⟩ := tsls_nonsingular (h.meas_x m₀) h5 h47
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd := lgmm_G_posDef L
  rw [eq_4_5_9 (h.meas_x m₀) h5.g_sq h47, eq_4_6_9 hint hxx hσ,
    cc_EZCZ P _ (fun m => sur_z_memLp (homo_x_memLp h.meas_x h5 h47 m₀) (D m))] at hpd
  exact hpd

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Application: interrelated factor demands (the translog cost function)

Hayashi, *Econometrics* (2000), §4.7, pp. 296–306, with Review Questions 4.7.1–4.7.4.

The translog cost function (4.7.1) is written in the logs `u = (log pⱼ)ⱼ` of the factor prices
(any finite set `J` of inputs) and `q = log Q` (`translog`).

* Footnote 9: the quadratic form only depends on the symmetric part (`footnote_9`).
* (4.7.3): the elasticity of cost with respect to output (`eq_4_7_3`).
* (4.7.5): the log derivative `∂log C/∂log pⱼ = (pⱼ/C)∂C/∂pⱼ` (`eq_4_7_5`); (4.7.6) and **Review
  Question 4.7.1**: `∂log C/∂log pⱼ = αⱼ + Σₖ γⱼₖlog pₖ + γⱼQ log Q` under symmetry (4.7.2), and
  `(γⱼₖ + γₖⱼ)/2` without it (`eq_4_7_6`, `review_4_7_1`).
* (4.7.8)–(4.7.9): the cost function's first and second partial derivatives in the prices and
  the substitution elasticities (`translog_dC`, `translog_d2C_ne`, `translog_d2C_eq`,
  `eq_4_7_9`), unity for the Cobb–Douglas case (`eq_4_7_9_cobbDouglas`).
* Footnotes 11–12: concavity (`footnote_11`, `footnote_12`, `footnote_12_eta`).
* Homogeneity (4.7.10) and **Review Question 4.7.2** (`review_4_7_2`, for `λ > 0`).
* (4.7.11)–(4.7.15): the restrictions, **Review Question 4.7.3** (`review_4_7_3`), the seven
  free parameters and `γ₃₃ = γ₁₁ + 2γ₁₂ + γ₂₂` (`factor_seven_free`), homogeneity imposed
  (`eq_4_7_15`), the singularity of `Σ` and `S` (`factor_sigma_singular`).
* (4.7.16)–(4.7.17): the common-coefficient format (`eq_4_7_17`).
* **Review Question 4.7.4** (`review_4_7_4`), with its hint's `y₁ + y₂ + y₃ = 0` corrected to
  `y₁ + y₂ + y₃ = 1` (the shares add up to one); the conclusions hold for any `y₁ + y₂ + y₃` in
  the column space of `X`.
-/

namespace Hayashi.MultipleEquationGMM

open Matrix Filter Topology Econometrics.MatrixAlgebra

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Hayashi, (4.7.1), p. 297: the translog cost function, as a function of the log prices
`u = (log pⱼ)ⱼ` and `q = log Q` (without the error term):
`log C = α₀ + Σⱼ αⱼuⱼ + ½ Σⱼ Σₖ γⱼₖuⱼuₖ + α_Q q + ½ γ_QQ q² + Σⱼ γⱼQ uⱼ q`. -/
noncomputable def translog (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (u : J → ℝ) (q : ℝ) : ℝ :=
  a0 + ∑ j, a j * u j + (1 / 2) * ∑ j, ∑ k, G j k * u j * u k + aQ * q +
    (1 / 2) * gQQ * q ^ 2 + ∑ j, gQ j * u j * q

omit [DecidableEq J] in
/-- Hayashi, footnote 9, p. 297: `x'Ax = x'[(A + A')/2]x`, so the matrix of the quadratic form
can be taken symmetric without loss of generality. -/
theorem footnote_9 (A : Matrix J J ℝ) (x : J → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (A + A.transpose)) *ᵥ x) := by
  have h : x ⬝ᵥ (A.transpose *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

omit [DecidableEq J] in
/-- Hayashi, (4.7.3), p. 297: `∂log C/∂log Q = α_Q + γ_QQ log Q + Σⱼ γⱼQ log pⱼ` (the reciprocal of
the degree of returns to scale). -/
theorem eq_4_7_3 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) :
    HasDerivAt (fun q => translog a0 aQ gQQ a G gQ u q) (aQ + gQQ * q + ∑ j, gQ j * u j) q := by
  unfold translog
  have h1 : HasDerivAt (fun q : ℝ => aQ * q) aQ q := by
    simpa using (hasDerivAt_id q).const_mul aQ
  have h2 : HasDerivAt (fun q : ℝ => 1 / 2 * gQQ * q ^ 2) (gQQ * q) q := by
    have := ((hasDerivAt_id q).mul (hasDerivAt_id q)).const_mul (1 / 2 * gQQ)
    convert this using 1
    · funext t; simp [sq]
    · simp; ring
  have h3 : HasDerivAt (fun q : ℝ => ∑ j, gQ j * u j * q) (∑ j, gQ j * u j) q := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j (q : ℝ) => gQ j * u j * q)
      (A' := fun j => gQ j * u j) fun j _ => by
        simpa using (hasDerivAt_id q).const_mul (gQ j * u j)
    exact this
  have := (((hasDerivAt_const q (a0 + ∑ j, a j * u j +
    (1 / 2) * ∑ j, ∑ k, G j k * u j * u k)).add h1).add h2).add h3
  convert this using 1
  ring

/-- The translog cost function along the `j`-th log price:
`log C(u + teⱼ) = log C(u) + t(αⱼ + Σₖ (γⱼₖ + γₖⱼ)/2·uₖ + γⱼQ q) + t²γⱼⱼ/2`. -/
theorem translog_line (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (j : J) (t : ℝ) :
    translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q = translog a0 aQ gQQ a G gQ u q +
      t * (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) + t ^ 2 * (G j j / 2) := by
  set e : J → ℝ := Pi.single j 1 with he
  have hs : ∀ f : J → ℝ, ∑ i, e i * f i = f j := fun f => by simp [he, Pi.single_apply]
  have e1 : ∑ i, a i * (u + t • e) i = ∑ i, a i * u i + t * a j := by
    have : ∀ i, a i * (u + t • e) i = a i * u i + t * (e i * a i) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have e3 : ∑ i, gQ i * (u + t • e) i * q = ∑ i, gQ i * u i * q + t * (gQ j * q) := by
    have : ∀ i, gQ i * (u + t • e) i * q = gQ i * u i * q + t * (e i * (gQ i * q)) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have e2 : ∑ i, ∑ k, G i k * (u + t • e) i * (u + t • e) k =
      ∑ i, ∑ k, G i k * u i * u k + t * (∑ k, G j k * u k + ∑ i, G i j * u i) +
        t ^ 2 * G j j := by
    have : ∀ i k, G i k * (u + t • e) i * (u + t • e) k = G i k * u i * u k +
        t * (e i * (G i k * u k)) + t * (e k * (G i k * u i)) + t ^ 2 * (e i * (e k * G i k)) :=
      fun i k => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    ring
  have e4 : ∑ k, (G j k + G k j) / 2 * u k =
      (1 / 2) * (∑ k, G j k * u k + ∑ i, G i j * u i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold translog
  rw [e1, e2, e3, e4]
  ring

/-- The derivative of a quadratic `A + tB + t²C`. -/
theorem factor_poly2_deriv (A B C t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => A + t * B + t ^ 2 * C) (B + 2 * t₀ * C) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ => t * B) B t₀ := by
    simpa using (hasDerivAt_id t₀).mul_const B
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * C) (2 * t₀ * C) t₀ := by
    have := ((hasDerivAt_id t₀).mul (hasDerivAt_id t₀)).mul_const C
    convert this using 1
    · funext t; simp [sq]
    · simp only [id_eq]; ring
  have := ((hasDerivAt_const t₀ A).add h1).add h2
  convert this using 1
  ring

/-- Hayashi, **(4.7.6)** and **Review Question 4.7.1** (p. 298, p. 307): the log partial
derivative of the translog cost function is
`∂log C/∂log pⱼ = αⱼ + Σₖ ½(γⱼₖ + γₖⱼ)log pₖ + γⱼQ log Q`;
with the symmetry (4.7.2) it is `αⱼ + Σₖ γⱼₖ log pₖ + γⱼQ log Q` (the symmetry is used exactly
there; without it the coefficient of `log pₖ` is `(γⱼₖ + γₖⱼ)/2`, p. 298). -/
theorem eq_4_7_6 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (j : J) :
    HasDerivAt (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q)
      (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) 0 ∧
    (G.transpose = G →
      a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q = a j + ∑ k, G j k * u k + gQ j * q) := by
  constructor
  · have h := factor_poly2_deriv (translog a0 aQ gQQ a G gQ u q)
      (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) (G j j / 2) 0
    simp only [mul_zero, zero_mul, add_zero] at h
    have e : (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q) =
        fun t => translog a0 aQ gQQ a G gQ u q + t * (a j + ∑ k, (G j k + G k j) / 2 * u k +
          gQ j * q) + t ^ 2 * (G j j / 2) :=
      funext fun t => translog_line a0 aQ gQQ a G gQ u q j t
    rw [e]
    exact h
  · intro hG
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have : G k j = G j k := congrFun (congrFun hG j) k
    rw [this]
    ring

/-- Hayashi, (4.7.7), p. 298: the right-hand side of the `j`-th cost share equation,
`αⱼ + Σₖ γⱼₖ log pₖ + γⱼQ log Q`. -/
def translogShare (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ) (q : ℝ) (j : J) : ℝ :=
  a j + ∑ k, G j k * u k + gQ j * q

/-- Hayashi, **Review Question 4.7.1** (p. 307): with the symmetry (4.7.2), `∂log C/∂log pⱼ`
equals the share equation (4.7.7). -/
theorem review_4_7_1 (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (u : J → ℝ) (q : ℝ) (j : J) :
    HasDerivAt (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q)
      (translogShare a G gQ u q j) 0 := by
  obtain ⟨h1, h2⟩ := eq_4_7_6 a0 aQ gQQ a G gQ u q j
  rw [h2 hG] at h1
  exact h1

/-- Hayashi, **(4.7.5)**, p. 298 (the chain rule behind it): if `C` is differentiable at
`p > 0` with `C(p) > 0`, then `∂log C/∂log p = (p/C)·∂C/∂p`. -/
theorem eq_4_7_5 {C : ℝ → ℝ} {c' p : ℝ} (hC : HasDerivAt C c' p) (hp : 0 < p) (hCp : 0 < C p) :
    HasDerivAt (fun v => Real.log (C (Real.exp v))) (p / C p * c') (Real.log p) := by
  have he : HasDerivAt Real.exp p (Real.log p) := by
    simpa [Real.exp_log hp] using Real.hasDerivAt_exp (Real.log p)
  have hC' : HasDerivAt C c' (Real.exp (Real.log p)) := by rwa [Real.exp_log hp]
  have hne : (C ∘ Real.exp) (Real.log p) ≠ 0 := by
    rw [Function.comp_apply, Real.exp_log hp]
    exact hCp.ne'
  have h := (hC'.comp (Real.log p) he).log hne
  convert h using 1
  · rfl
  rw [Function.comp_apply, Real.exp_log hp]
  ring

/-- The translog cost function after changing one log price: `log C(u with uₖ := v)`. -/
theorem translog_update (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (u : J → ℝ) (q : ℝ) (k : J) (v : ℝ) :
    translog a0 aQ gQQ a G gQ (Function.update u k v) q =
      translog a0 aQ gQQ a G gQ u q +
        (v - u k) * (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) +
        (v - u k) ^ 2 * (G k k / 2) := by
  have e : Function.update u k v = u + (v - u k) • (Pi.single k 1 : J → ℝ) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [e, translog_line]

/-- The translog cost function in the levels of the prices, `C(p) = exp(log C(log p))`. -/
noncomputable def translogC (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (p : J → ℝ) (q : ℝ) : ℝ :=
  Real.exp (translog a0 aQ gQQ a G gQ (fun i => Real.log (p i)) q)

/-- Hayashi, (4.7.4)–(4.7.7), p. 298 (Shephard's lemma read backwards): under symmetry, at
positive prices, `∂C/∂pₖ = C·sₖ/pₖ` with `sₖ` the share equation (4.7.7). -/
theorem translog_dC (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) (k : J) (hp : 0 < p k) :
    HasDerivAt (fun t : ℝ => translogC a0 aQ gQQ a G gQ (Function.update p k t) q)
      (translogC a0 aQ gQQ a G gQ p q *
        translogShare a G gQ (fun i => Real.log (p i)) q k / p k) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hu : ∀ t, (fun i => Real.log (Function.update p k t i)) = Function.update u k (Real.log t) :=
    fun t => by
      funext i
      by_cases hi : i = k
      · subst hi; simp [u]
      · simp [hi, u]
  have hpoly := factor_poly2_deriv (translog a0 aQ gQQ a G gQ u q)
    (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) (G k k / 2) (Real.log (p k) - u k)
  have hlin : HasDerivAt (fun t : ℝ => Real.log t - u k) (p k)⁻¹ (p k) := by
    simpa using (Real.hasDerivAt_log hp.ne').sub_const (u k)
  have hcomp := (hpoly.comp (p k) hlin).exp
  have hsym : a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q = translogShare a G gQ u q k :=
    (eq_4_7_6 a0 aQ gQQ a G gQ u q k).2 hG
  have hfun : (fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q) =
      fun t => Real.exp (translog a0 aQ gQQ a G gQ u q + (Real.log t - u k) *
        (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) +
          (Real.log t - u k) ^ 2 * (G k k / 2)) := by
    funext t
    rw [translogC, hu, translog_update]
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hcomp using 1
  · rfl
  rw [Function.comp_apply, hz, hsym]
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, translogC]
  ring

omit [Fintype J] in
/-- Changing one coordinate is moving along that coordinate. -/
theorem factor_update_eq (u : J → ℝ) (k : J) (v : ℝ) :
    Function.update u k v = u + (v - u k) • (Pi.single k 1 : J → ℝ) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

/-- The share equation (4.7.7) after changing the `k`-th log price: `sⱼ` moves by `γⱼₖΔuₖ`. -/
theorem translogShare_update (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ) (q : ℝ)
    (j k : J) (v : ℝ) :
    translogShare a G gQ (Function.update u k v) q j =
      translogShare a G gQ u q j + G j k * (v - u k) := by
  rw [factor_update_eq, translogShare, translogShare]
  have : ∀ i, G j i * (u + (v - u k) • (Pi.single k 1 : J → ℝ)) i =
      G j i * u i + (v - u k) * ((Pi.single k 1 : J → ℝ) i * G j i) := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : ∑ i, (Pi.single k 1 : J → ℝ) i * G j i = G j k := by simp [Pi.single_apply]
  rw [hs]
  ring

/-- The first partial derivative `∂C/∂pⱼ = C·sⱼ/pⱼ` (Shephard's lemma, (4.7.4)–(4.7.7)). -/
noncomputable def translogDC (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (p : J → ℝ) (q : ℝ) (j : J) : ℝ :=
  translogC a0 aQ gQQ a G gQ p q * translogShare a G gQ (fun i => Real.log (p i)) q j / p j

omit [Fintype J] in
/-- The logs of updated prices are the updated logs. -/
theorem factor_log_update (p : J → ℝ) (k : J) (t : ℝ) :
    (fun i => Real.log (Function.update p k t i)) =
      Function.update (fun i => Real.log (p i)) k (Real.log t) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

/-- Hayashi, (4.7.8)–(4.7.9), the "routine calculus", cross partials: for `j ≠ k`, under symmetry
and at positive prices, `∂²C/∂pⱼ∂pₖ = C(sⱼsₖ + γⱼₖ)/(pⱼpₖ)`. -/
theorem translog_d2C_ne (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) {j k : J} (hjk : j ≠ k) (hp : 0 < p k) :
    HasDerivAt (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q j)
      (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q j *
        translogShare a G gQ (fun i => Real.log (p i)) q k + G j k) / (p j * p k)) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hC := translog_dC a0 aQ gQQ a hG gQ p q k hp
  have hS : HasDerivAt (fun t => translogShare a G gQ u q j + G j k * (Real.log t - u k))
      (G j k * (p k)⁻¹) (p k) := by
    have := ((Real.hasDerivAt_log hp.ne').sub_const (u k)).const_mul (G j k)
    exact this.const_add _
  have hprod := (hC.mul hS).mul_const (p j)⁻¹
  have hfun : (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q j) =
      fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q *
        (translogShare a G gQ u q j + G j k * (Real.log t - u k)) * (p j)⁻¹ := by
    funext t
    rw [translogDC, factor_log_update, translogShare_update, Function.update_of_ne hjk]
    ring
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hprod using 1
  simp only [Function.update_eq_self, hz, mul_zero, add_zero]
  rw [show u = fun i => Real.log (p i) from rfl]
  field_simp

/-- Hayashi, (4.7.8)–(4.7.9), own second partial: under symmetry, at positive prices,
`∂²C/∂pₖ² = C(sₖ² + γₖₖ − sₖ)/pₖ²`. -/
theorem translog_d2C_eq (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) (k : J) (hp : 0 < p k) :
    HasDerivAt (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q k)
      (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q k ^ 2 +
        G k k - translogShare a G gQ (fun i => Real.log (p i)) q k) / p k ^ 2) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hC := translog_dC a0 aQ gQQ a hG gQ p q k hp
  have hS : HasDerivAt (fun t => translogShare a G gQ u q k + G k k * (Real.log t - u k))
      (G k k * (p k)⁻¹) (p k) := by
    have := ((Real.hasDerivAt_log hp.ne').sub_const (u k)).const_mul (G k k)
    exact this.const_add _
  have hprod := (hC.mul hS).mul (hasDerivAt_inv hp.ne')
  have hfun : (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q k) =
      fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q *
        (translogShare a G gQ u q k + G k k * (Real.log t - u k)) * t⁻¹ := by
    funext t
    rw [translogDC, factor_log_update, translogShare_update, Function.update_self]
    ring
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hprod using 1
  simp only [Pi.mul_apply, Function.update_eq_self, hz, mul_zero, add_zero]
  rw [show u = fun i => Real.log (p i) from rfl]
  field_simp
  ring

/-- Hayashi, (4.7.9), p. 299, the substitution elasticities `ηⱼₖ`. -/
noncomputable def translogEta (G : Matrix J J ℝ) (s : J → ℝ) (j k : J) : ℝ :=
  if j = k then (G j j + s j ^ 2 - s j) / s j ^ 2 else (G j k + s j * s k) / (s j * s k)

/-- Hayashi, **(4.7.8)–(4.7.9)**, p. 299: with `C`, the first partials `Cⱼ = Csⱼ/pⱼ`
(`translog_dC`) and the second partials (`translog_d2C_ne`, `translog_d2C_eq`), the Hicks–Allen
elasticities `ηⱼₖ = C·Cⱼₖ/(CⱼCₖ)` are `(γⱼₖ + sⱼsₖ)/(sⱼsₖ)` for `j ≠ k` and
`(γⱼⱼ + sⱼ² − sⱼ)/sⱼ²` for `j = k` (nonzero shares, positive prices). -/
theorem eq_4_7_9 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (p : J → ℝ)
    (q : ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∀ i, translogShare a G gQ (fun i => Real.log (p i)) q i ≠ 0) (j k : J) :
    (j ≠ k → translogC a0 aQ gQQ a G gQ p q *
        (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q j *
          translogShare a G gQ (fun i => Real.log (p i)) q k + G j k) / (p j * p k)) /
        (translogDC a0 aQ gQQ a G gQ p q j * translogDC a0 aQ gQQ a G gQ p q k) =
      translogEta G (translogShare a G gQ (fun i => Real.log (p i)) q) j k) ∧
    (translogC a0 aQ gQQ a G gQ p q *
        (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q k ^ 2 +
          G k k - translogShare a G gQ (fun i => Real.log (p i)) q k) / p k ^ 2) /
        (translogDC a0 aQ gQQ a G gQ p q k * translogDC a0 aQ gQQ a G gQ p q k) =
      translogEta G (translogShare a G gQ (fun i => Real.log (p i)) q) k k) := by
  have hC : translogC a0 aQ gQQ a G gQ p q ≠ 0 := (Real.exp_pos _).ne'
  have hpj := (hp j).ne'
  have hpk := (hp k).ne'
  have hsj := hs j
  have hsk := hs k
  refine ⟨fun hjk => ?_, ?_⟩
  · rw [translogEta, translogDC, translogDC]
    simp only [hjk, ↓reduceIte]
    field_simp
    ring
  · rw [translogEta, translogDC]
    simp only [↓reduceIte]
    field_simp
    ring

omit [Fintype J] in
/-- Hayashi, p. 299: for the log-linear (Cobb–Douglas) cost function (`γⱼₖ = 0`), the
substitution elasticities between different inputs are unity. -/
theorem eq_4_7_9_cobbDouglas (s : J → ℝ) (hs : ∀ i, s i ≠ 0) {j k : J} (hjk : j ≠ k) :
    translogEta (0 : Matrix J J ℝ) s j k = 1 := by
  rw [translogEta]
  simp only [hjk, ↓reduceIte, Matrix.zero_apply, zero_add]
  exact div_self (mul_ne_zero (hs j) (hs k))

/-! ### Concavity: footnotes 11 and 12 -/

/-- Hayashi, footnote 11, p. 299: with `V` the diagonal matrix of the (positive) `∂C/∂pⱼ`,
`(ηⱼₖ) = C·V⁻¹HV⁻¹`, and `V⁻¹HV⁻¹` is negative semidefinite if and only if `H` is. -/
theorem footnote_11 (H : Matrix J J ℝ) (v : J → ℝ) (hv : ∀ j, v j ≠ 0) :
    (-H).PosSemidef ↔
      (-(diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹))).PosSemidef := by
  have key : ∀ (w : J → ℝ) (M : Matrix J J ℝ), (-M).PosSemidef →
      (-(diagonal w * M * diagonal w)).PosSemidef := fun w M hM => by
    have := hM.conjTranspose_mul_mul_same (diagonal w)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
      Matrix.mul_neg, Matrix.neg_mul] using this
  constructor
  · exact key _ H
  · intro h
    have := key v _ h
    have e : diagonal v * (diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹)) *
        diagonal v = H := by
      have h1 : diagonal v * diagonal (fun j => (v j)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        exact mul_inv_cancel₀ (hv j)
      have h2 : diagonal (fun j => (v j)⁻¹) * diagonal v = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        exact inv_mul_cancel₀ (hv j)
      calc diagonal v * (diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹)) *
            diagonal v
          = (diagonal v * diagonal (fun j => (v j)⁻¹)) * H *
              (diagonal (fun j => (v j)⁻¹) * diagonal v) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [e] at this
    exact this

/-- Hayashi, footnote 12, p. 300, the matrix form of (4.7.9): with positive shares,
`(ηⱼₖ) = S⁻¹[(γⱼₖ) + ss' − S]S⁻¹`, `S = diag(s)`. -/
theorem footnote_12_eta (G : Matrix J J ℝ) (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (j k : J) :
    translogEta G s j k = (diagonal (fun i => (s i)⁻¹) * (G + vecMulVec s s - diagonal s) *
      diagonal (fun i => (s i)⁻¹)) j k := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Matrix.diagonal_apply]
  rw [translogEta]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    field_simp [hs j]
  · simp only [hjk, ↓reduceIte, sub_zero]
    field_simp [hs j, hs k]

/-- `ss' − diag(s)` is negative semidefinite for a vector of shares (nonnegative, summing to
one): `x'(diag(s) − ss')x = Σ sⱼ(xⱼ − Σₖ sₖxₖ)² ≥ 0`. -/
theorem factor_shares_nsd (s : J → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∑ j, s j = 1) :
    (diagonal s - vecMulVec s s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [loewner_isHermitian_iff]
    rw [Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  · set m := ∑ k, s k * x k
    have hv : (vecMulVec s s) *ᵥ x = fun j => s j * m := by
      funext j
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e1 : star x ⬝ᵥ ((diagonal s - vecMulVec s s) *ᵥ x) = ∑ j, s j * x j ^ 2 - m ^ 2 := by
      have hd : diagonal s *ᵥ x = fun j => s j * x j := funext fun j => Matrix.mulVec_diagonal s x j
      rw [Matrix.sub_mulVec, hv, hd, star_trivial, dotProduct_sub]
      simp only [dotProduct]
      have h2 : ∑ j, x j * (s j * m) = m * m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      have h3 : ∑ j, x j * (s j * x j) = ∑ j, s j * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h3]
      ring
    have e2 : ∑ j, s j * (x j - m) ^ 2 = ∑ j, s j * x j ^ 2 - m ^ 2 := by
      have : ∀ j, s j * (x j - m) ^ 2 = s j * x j ^ 2 - 2 * m * (s j * x j) + m ^ 2 * s j :=
        fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1]
      ring
    rw [e1, ← e2]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hs0 j) (sq_nonneg _)

/-- Hayashi, footnote 12 and p. 300 (concavity): for `Γ = (γⱼₖ)` (and at least one
input), the matrix `Γ + ss' − S` of footnote 12 is negative semidefinite for every vector of
cost shares `s` (nonnegative, summing to one) if and only if `Γ` is negative semidefinite:
necessity at `s = (1, 0, …, 0)'`, where `ss' − S = 0`; sufficiency because `ss' − S` is
negative semidefinite. -/
theorem footnote_12 [Nonempty J] {Γ : Matrix J J ℝ} :
    (∀ s : J → ℝ, (∀ j, 0 ≤ s j) → ∑ j, s j = 1 →
        (-(Γ + vecMulVec s s - diagonal s)).PosSemidef) ↔ (-Γ).PosSemidef := by
  constructor
  · intro h
    obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
    have h1 := h (Pi.single j₀ 1) (fun j => by by_cases hj : j = j₀ <;> simp [hj]) (by simp)
    have e : vecMulVec (Pi.single j₀ (1 : ℝ)) (Pi.single j₀ 1) = diagonal (Pi.single j₀ 1) := by
      ext a c
      simp only [vecMulVec_apply, diagonal_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rwa [e, add_sub_cancel_right] at h1
  · intro hΓn s hs0 hs1
    have := hΓn.add (factor_shares_nsd s hs0 hs1)
    convert this using 1
    abel

/-! ### Homogeneity (4.7.10) and Review Question 4.7.2 -/

omit [DecidableEq J] in
/-- The translog cost function after scaling all prices by `λ = eᶜ`. -/
theorem translog_shift (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q c : ℝ) :
    translog a0 aQ gQQ a G gQ (u + c • (fun _ => (1 : ℝ))) q = translog a0 aQ gQQ a G gQ u q +
      c * ∑ j, a j + c * ∑ j, (∑ k, (G j k + G k j) / 2) * u j +
      c ^ 2 * ((1 / 2) * ∑ j, ∑ k, G j k) + c * q * ∑ j, gQ j := by
  unfold translog
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  have e1 : ∑ j, a j * (u j + c) = ∑ j, a j * u j + c * ∑ j, a j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, gQ j * (u j + c) * q = ∑ j, gQ j * u j * q + c * q * ∑ j, gQ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ k, G j k * (u j + c) * (u k + c) = ∑ j, ∑ k, G j k * u j * u k +
      2 * (c * ∑ j, (∑ k, (G j k + G k j) / 2) * u j) + c ^ 2 * ∑ j, ∑ k, G j k := by
    have h1 : ∀ j k, G j k * (u j + c) * (u k + c) = G j k * u j * u k +
        c * (G j k * u j) + c * (G j k * u k) + c ^ 2 * G j k := fun j k => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ j, ∑ k, G j k * u k = ∑ j, ∑ k, G k j * u j := Finset.sum_comm
    rw [h2]
    have h3 : ∑ j, (∑ k, (G j k + G k j) / 2) * u j =
        (1 / 2) * (∑ j, ∑ k, G j k * u j + ∑ j, ∑ k, G k j * u j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3]
    ring
  rw [e1, e2, e3]
  ring

omit [DecidableEq J] in
/-- Hayashi, **(4.7.10)** and **Review Question 4.7.2** (p. 300, p. 307): with the symmetry
restrictions, the translog cost function is homogeneous of degree one in factor prices,
`log C(λp) = log λ + log C(p)` for all `λ > 0` (`c = log λ` ranges over `ℝ`), if and only if
`α₁ + ⋯ + α_J = 1`, every row of `(γⱼₖ)` sums to zero, and `Σⱼ γⱼQ = 0`. (The book's hint
quantifies over "any scalar `λ ≠ 0`"; the logarithms require `λ > 0`.) -/
theorem review_4_7_2 (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) :
    (∀ (c : ℝ) (u : J → ℝ) (q : ℝ),
        translog a0 aQ gQQ a G gQ (u + c • (fun _ => (1 : ℝ))) q =
          c + translog a0 aQ gQQ a G gQ u q) ↔
      (∑ j, a j = 1 ∧ (∀ j, ∑ k, G j k = 0) ∧ ∑ j, gQ j = 0) := by
  classical
  have hsym : ∀ j k, G k j = G j k := fun j k => congrFun (congrFun hG j) k
  have hrow : ∀ j, ∑ k, (G j k + G k j) / 2 = ∑ k, G j k := fun j =>
    Finset.sum_congr rfl fun k _ => by rw [hsym]; ring
  simp only [translog_shift, hrow]
  constructor
  · intro h
    have h0 := h 1 0 0
    have h2 := h 2 0 0
    have hq := h 1 0 1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul,
      one_pow] at h0 h2 hq
    have htot : ∑ j, ∑ k, G j k = 0 := by nlinarith
    have ha : ∑ j, a j = 1 := by nlinarith
    refine ⟨ha, fun j => ?_, by nlinarith⟩
    have hj := h 1 (Pi.single j 1) 0
    simp only [mul_zero, add_zero, one_mul, one_pow, ha, htot,
      Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_mul] at hj
    linarith
  · rintro ⟨ha, hrow0, hq⟩ c u q
    simp only [ha, hrow0, zero_mul, Finset.sum_const_zero, hq]
    ring

/-! ### The restrictions (4.7.11)–(4.7.17) -/

/-- Hayashi, **Review Question 4.7.3** (counting restrictions, p. 307; p. 302): with three
inputs, the adding-up restrictions (4.7.12) on the columns of `(γⱼₖ)`, two of the three
homogeneity restrictions (4.7.13) and one of the symmetry restrictions (4.7.14) imply the third
homogeneity restriction and the other two symmetry restrictions. -/
theorem review_4_7_3 (G : Matrix (Fin 3) (Fin 3) ℝ) (hadd : ∀ k, ∑ j, G j k = 0)
    (h0 : ∑ k, G 0 k = 0) (h1 : ∑ k, G 1 k = 0) (h01 : G 0 1 = G 1 0) :
    ∑ k, G 2 k = 0 ∧ G 0 2 = G 2 0 ∧ G 1 2 = G 2 1 := by
  have c0 := hadd 0
  have c1 := hadd 1
  have c2 := hadd 2
  simp only [Fin.sum_univ_three] at c0 c1 c2 h0 h1 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Hayashi, pp. 301–304: the fifteen parameters of the three share equations (4.7.11) satisfy
the adding-up (4.7.12), homogeneity (4.7.13) and symmetry (4.7.14) restrictions if and only if
they are given by the seven free parameters `(α₁, α₂, γ₁₁, γ₁₂, γ₂₂, γ₁Q, γ₂Q)`; in particular
`γ₃₃ = γ₁₁ + 2γ₁₂ + γ₂₂` (p. 303). -/
theorem factor_seven_free (a : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (gQ : Fin 3 → ℝ) :
    ((∑ j, a j = 1 ∧ (∀ k, ∑ j, G j k = 0) ∧ ∑ j, gQ j = 0) ∧ (∀ j, ∑ k, G j k = 0) ∧
        G.transpose = G) ↔
      ∃ a1 a2 g11 g12 g22 g1Q g2Q : ℝ, a = ![a1, a2, 1 - a1 - a2] ∧
        G = !![g11, g12, -g11 - g12; g12, g22, -g12 - g22;
          -g11 - g12, -g12 - g22, g11 + 2 * g12 + g22] ∧
        gQ = ![g1Q, g2Q, -g1Q - g2Q] := by
  constructor
  · rintro ⟨⟨ha, hcol, hq⟩, hrow, hsym⟩
    have s01 : G 1 0 = G 0 1 := congrFun (congrFun hsym 0) 1
    have r0 := hrow 0
    have r1 := hrow 1
    have r2 := hrow 2
    have c0 := hcol 0
    have c1 := hcol 1
    have c2 := hcol 2
    simp only [Fin.sum_univ_three] at ha hq r0 r1 r2 c0 c1 c2
    refine ⟨a 0, a 1, G 0 0, G 0 1, G 1 1, gQ 0, gQ 1, ?_, ?_, ?_⟩
    · funext j; fin_cases j <;> (simp; try linarith)
    · ext i j; fin_cases i <;> fin_cases j <;> (simp; try linarith)
    · funext j; fin_cases j <;> (simp; try linarith)
  · rintro ⟨a1, a2, g11, g12, g22, g1Q, g2Q, rfl, rfl, rfl⟩
    refine ⟨⟨?_, fun k => ?_, ?_⟩, fun j => ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · fin_cases k <;> (simp [Fin.sum_univ_three]; try ring)
    · simp [Fin.sum_univ_three]
    · fin_cases j <;> (simp [Fin.sum_univ_three]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hayashi, **(4.7.15)**, p. 302: under homogeneity (row `j` of `(γⱼₖ)` sums to zero) the
`j`-th share equation depends on the relative prices:
`Σₖ γⱼₖ log pₖ = γⱼ₁ log(p₁/p₃) + γⱼ₂ log(p₂/p₃)`. -/
theorem eq_4_7_15 (G : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) (hrow : ∑ k, G j k = 0)
    (u : Fin 3 → ℝ) : ∑ k, G j k * u k = G j 0 * (u 0 - u 2) + G j 1 * (u 1 - u 2) := by
  simp only [Fin.sum_univ_three] at hrow ⊢
  have : G j 2 = -G j 0 - G j 1 := by linarith
  rw [this]
  ring

omit [DecidableEq J] in
/-- Hayashi, p. 302: the shares add up to one and the coefficients satisfy the adding-up
restrictions (4.7.12), so the errors of the share equations sum to zero in every observation. -/
theorem factor_errors_sum_zero (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (sh e : J → ℝ) (hsh : ∑ j, sh j = 1) (ha : ∑ j, a j = 1)
    (hcol : ∀ k, ∑ j, G j k = 0) (hq : ∑ j, gQ j = 0)
    (he : ∀ j, sh j = translogShare a G gQ u q j + e j) : ∑ j, e j = 0 := by
  have h : ∑ j, sh j = ∑ j, translogShare a G gQ u q j + ∑ j, e j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => he j
  have hs : ∑ j, translogShare a G gQ u q j = 1 := by
    simp only [translogShare, Finset.sum_add_distrib, ha, ← Finset.sum_mul, hq, zero_mul,
      add_zero]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  linarith

/-- Hayashi, p. 302: if the errors sum to zero in every observation, the error covariance matrix
`Σ = (E(εⱼεₖ))` is singular (`Σ1 = 0`), and so is `S = Σ ⊗ E(xᵢxᵢ')`, in violation of
Assumption 4.5. -/
theorem factor_sigma_singular [Nonempty J] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {e : J → Ω → ℝ} (hint : ∀ j k,
      MeasureTheory.Integrable (fun ω => e j ω * e k ω) P) (hsum : ∀ ω, ∑ j, e j ω = 0)
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] (E : Matrix k k ℝ) :
    (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) *ᵥ (fun _ => 1) = 0 ∧
      (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P).det = 0 ∧
      (kronS (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) E).det = 0 := by
  have h1 : (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) *ᵥ (fun _ => 1) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
    rw [← MeasureTheory.integral_finsetSum _ fun h _ => hint j h]
    simp [← Finset.mul_sum, hsum]
  have h2 : (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P).det = 0 := by
    by_contra hne
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hne))
    have := hinj (h1.trans (Matrix.mulVec_zero _).symm)
    have := congrFun this (Classical.arbitrary J)
    simp at this
  refine ⟨h1, h2, ?_⟩
  rw [kronS_det, h2, zero_pow Fintype.card_ne_zero, zero_mul]

/-- Hayashi, **(4.7.16)–(4.7.17)**, p. 303: with `yᵢ = (s₁, s₂)'`,
`Zᵢ = [1 0 v₁ v₂ 0 log Q 0; 0 1 0 v₁ v₂ 0 log Q]` (`vⱼ = log(pⱼ/p₃)`) and
`δ = (α₁, α₂, γ₁₁, γ₁₂, γ₂₂, γ₁Q, γ₂Q)'`, `Zᵢδ` is the right-hand side of the two share equations
with homogeneity, adding-up and symmetry imposed: the restricted multivariate regression is the
random-effects estimation of a common-coefficient system. -/
theorem eq_4_7_17 (v1 v2 lq a1 a2 g11 g12 g22 g1Q g2Q : ℝ) :
    !![1, 0, v1, v2, 0, lq, 0; 0, 1, 0, v1, v2, 0, lq] *ᵥ ![a1, a2, g11, g12, g22, g1Q, g2Q] =
      ![a1 + g11 * v1 + g12 * v2 + g1Q * lq, a2 + g12 * v1 + g22 * v2 + g2Q * lq] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

omit [DecidableEq J] in
/-- Hayashi, p. 300 (monotonicity): "for any values of coefficients, we can always choose factor
prices and output so that [a share] is violated [negative]" — true as soon as the `j`-th share
equation has a nonzero slope (`γⱼₖ ≠ 0` for some `k`, or `γⱼQ ≠ 0`). -/
theorem factor_monotonicity_violated (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (j : J)
    (h : (∃ k, G j k ≠ 0) ∨ gQ j ≠ 0) :
    ∃ (u : J → ℝ) (q : ℝ), translogShare a G gQ u q j < 0 := by
  classical
  rcases h with ⟨k, hk⟩ | hq
  · refine ⟨fun i => if i = k then -(a j + 1) / G j k else 0, 0, ?_⟩
    simp only [translogShare, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    field_simp
    linarith
  · refine ⟨0, -(a j + 1) / gQ j, ?_⟩
    simp only [translogShare, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    linarith

omit [DecidableEq J] in
/-- Hayashi, p. 300 (monotonicity), the exception: for the log-linear (Cobb–Douglas) cost
function with nonnegative `αⱼ` (`γⱼₖ = 0`, `γⱼQ = 0`) every share is nonnegative at all prices
and outputs, so the unqualified claim "for any values of coefficients" fails. -/
theorem factor_monotonicity_cobbDouglas (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (u : J → ℝ) (q : ℝ)
    (j : J) : 0 ≤ translogShare a 0 0 u q j := by
  simp [translogShare, ha j]

/-! ### Review Question 4.7.4 -/

omit [DecidableEq J] in
/-- Hayashi, **Review Question 4.7.4** (OLS respects singularity, p. 307): with common regressors
`X` (`X'X` nonsingular) and dependent variables with `y₁ + y₂ + y₃ = Xc` (the hint prints
`= 0`; with cost shares the sum is the vector of ones, `Xc` for `c` the unit vector of the
constant), the equation-by-equation OLS estimates sum to `c` — the adding-up restrictions when
`c = e_const` — and the OLS residuals `My₁, My₂, My₃` sum to zero, so the estimated error
covariance matrix `Σ̂ = (1/n)((Myⱼ)'(Myₖ))` is singular. -/
theorem review_4_7_4 {nn K : Type*} [Fintype nn] [DecidableEq nn] [Fintype K] [DecidableEq K]
    (X : Matrix nn K ℝ) (hX : (X.transpose * X).det ≠ 0) (Y : J → nn → ℝ) (c : K → ℝ)
    (hY : ∑ j, Y j = X *ᵥ c) (r : ℝ) :
    ∑ j, (X.transpose * X)⁻¹ *ᵥ (X.transpose *ᵥ Y j) = c ∧
    ∑ j, annMat X *ᵥ Y j = 0 ∧
    (Matrix.of fun j h => r * ((annMat X *ᵥ Y j) ⬝ᵥ (annMat X *ᵥ Y h))) *ᵥ (fun _ => 1) = 0 := by
  have hu : IsUnit (X.transpose * X).det := isUnit_iff_ne_zero.2 hX
  have h1 : ∑ j, (X.transpose * X)⁻¹ *ᵥ (X.transpose *ᵥ Y j) = c := by
    rw [← Matrix.mulVec_sum, ← Matrix.mulVec_sum, hY, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have h2 : ∑ j, annMat X *ᵥ Y j = 0 := by
    rw [← Matrix.mulVec_sum, hY, Matrix.mulVec_mulVec, idem_annMat_mul_self X hX,
      Matrix.zero_mulVec]
  refine ⟨h1, h2, ?_⟩
  funext j
  change ∑ h, r * ((annMat X *ᵥ Y j) ⬝ᵥ (annMat X *ᵥ Y h)) * 1 = 0
  simp only [mul_one, ← Finset.mul_sum, ← dotProduct_sum, h2, dotProduct_zero, mul_zero]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Models satisfying Assumptions 4.1–4.7

Non-vacuity of the assumption bundles of `Setup`. The sample space is Chapter 3's `(ℝ³)^ℕ`
with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables
(`Hayashi.SingleEquationGMM.ginstP`).

* **A two-equation system with common instruments** (`minst_all`): `yᵢ₁ = εᵢ`,
  `zᵢ₁ = ξᵢ + cεᵢ` (endogenous for `c ≠ 0`, `minst_endogenous`), `yᵢ₂ = ζᵢ`, `zᵢ₂ = ξᵢ`, common
  instruments `xᵢ = (ξᵢ, 1)` (`Kₘ = 2 > Lₘ = 1`, `minst_KL`), `δ = 0`. Then `S = I₄`
  (`minst_smat`, so the equations are also "unrelated"), `Σ = I₂`, Assumptions 4.1–4.7 hold, and
  the model is a linear GMM structure (`minst_linGMM`): the hypotheses of Propositions 4.1–4.5.
* **SUR and common coefficients** (`minst_sur`): with `c = 0` the regressors are `zᵢₘ = Dₘ'xᵢ`
  (`minst_surZ`), so the SUR assumptions of Proposition 4.6 hold, and read as a model with the
  common coefficient `δ = 0`, Assumption 4.4' (Proposition 4.7).

The conditional-moment conditions of Assumption 4.7 are proved from the independence of `εᵢ`
from `(ξᵢ, ζᵢ)` and of `ζᵢ` from `ξᵢ` (`minst_condExp_const`, `minst_condExp_eps_zeta`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

/-! ### Independence and conditional moments -/

/-- `ζᵢ` is independent of `ξᵢ`. -/
theorem minst_indep_xi_zeta (t : ℕ) :
    IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) (fun ω => (ω t).2.2) ginstP := by
  have := ginst_isProb
  have := ginst_isProb_mu
  have hl := ginst_sample.2 t
  have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  have hm2 : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2 := hm.snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hm2.fst.aemeasurable hm2.snd.aemeasurable]
  have h3 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) = Prod.snd ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map measurable_snd hm, hl.map_eq, ginstMu, Measure.map_snd_prod]
    simp
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ((ω t).2.1, (ω t).2.2)) = fun ω => (ω t).2 := rfl
  have h4 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = Prod.fst ∘ (fun ω => (ω t).2) from rfl,
      ← Measure.map_map measurable_fst hm2, h3, Measure.map_fst_prod]
    simp
  have h5 : ginstP.map (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) = Prod.snd ∘ (fun ω => (ω t).2) from rfl,
      ← Measure.map_map measurable_snd hm2, h3, Measure.map_snd_prod]
    simp
  rw [e, h3, h4, h5]

/-- If `f` is independent of `X` and `G ⊆ σ(X)`, then `E(f | G) = E(f)`. -/
theorem minst_condExp_const {β : Type*} [MeasurableSpace β] {f : (ℕ → ℝ × ℝ × ℝ) → ℝ}
    {X : (ℕ → ℝ × ℝ × ℝ) → β} (hf : Measurable f) (hX : Measurable X)
    (hind : IndepFun f X ginstP) {G : MeasurableSpace (ℕ → ℝ × ℝ × ℝ)}
    (hG : G ≤ MeasurableSpace.comap X inferInstance) :
    ginstP[f | G] =ᵐ[ginstP] fun _ => ∫ ω, f ω ∂ginstP := by
  have := ginst_isProb
  have hI : Indep (MeasurableSpace.comap f inferInstance) G ginstP :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hind) hG
  exact condExp_indep_eq hf.comap_le (hG.trans hX.comap_le)
    (comap_measurable f).stronglyMeasurable hI

/-- `E(εᵢζᵢ | G) = 0` for every `G ⊆ σ(ξᵢ, ζᵢ)`. -/
theorem minst_condExp_eps_zeta (t : ℕ) {G : MeasurableSpace (ℕ → ℝ × ℝ × ℝ)}
    (hG : G ≤ MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance) :
    ginstP[fun ω => (ω t).1 * (ω t).2.2 | G] =ᵐ[ginstP] fun _ => 0 := by
  have := ginst_isProb
  have hm : Measurable[MeasurableSpace.pi] fun ω : ℕ → ℝ × ℝ × ℝ => ω t := measurable_pi_apply t
  set H := MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance
  have hH : H ≤ MeasurableSpace.pi := hm.snd.comap_le
  have hz : StronglyMeasurable[H] fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 :=
    (measurable_snd.comp (comap_measurable _)).stronglyMeasurable
  have hint1 : Integrable (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1) ginstP :=
    (ginst_int_mono 1 0 0 t).congr (Eventually.of_forall fun ω => by simp [ginstMono])
  have hint2 : Integrable ((fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2) *
      fun ω => (ω t).1) ginstP := by
    refine (ginst_int_mono 1 0 1 t).congr (Eventually.of_forall fun ω => ?_)
    simp [ginstMono, mul_comm]
  have h1 := condExp_mul_of_stronglyMeasurable_left hz hint2 hint1
  have h2 : ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 | H] =ᵐ[ginstP] fun _ => 0 := by
    have := minst_condExp_const hm.fst hm.snd (ginst_indep t) le_rfl
    refine this.trans (Eventually.of_forall fun ω => ?_)
    have e := ginst_E 1 0 0 t
    simp only [ginstMono, pow_one, pow_zero, mul_one] at e
    change _ = (0 : ℝ)
    rw [e]
    simp [integral_id_gaussianReal]
  have h3 : ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | H] =ᵐ[ginstP] fun _ => 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2) =
        (fun ω => (ω t).2.2) * fun ω => (ω t).1 := by funext ω; simp [mul_comm]
    rw [e]
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2, mul_zero]
  have h4 := condExp_condExp_of_le hG hH (μ := ginstP)
    (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2)
  refine h4.symm.trans ?_
  have := condExp_congr_ae (m := G) h3
  refine this.trans ?_
  simp

/-! ### The two-equation model -/

/-- The dependent variables `yᵢ₁ = εᵢ`, `yᵢ₂ = ζᵢ`. -/
def minstY : Fin 2 → ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ := fun m t ω => ![(ω t).1, (ω t).2.2] m

/-- The regressors `zᵢ₁ = ξᵢ + cεᵢ` (endogenous when `c ≠ 0`) and `zᵢ₂ = ξᵢ`. -/
noncomputable def minstZ (c : ℝ) : Fin 2 → ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun m t ω => WithLp.toLp 2 ![(ω t).2.1 + ![c, 0] m * (ω t).1]

/-- The common instruments `xᵢ = (ξᵢ, 1)`. -/
noncomputable def minstX : ℕ → (ℕ → ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => WithLp.toLp 2 ![(ω t).2.1, 1]

/-- The map from an observation to `wᵢ`. -/
noncomputable def minstW (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (m : Fin 2) → ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
  fun m => (![p.1, p.2.2] m, WithLp.toLp 2 ![p.2.1 + ![c, 0] m * p.1],
    WithLp.toLp 2 ![p.2.1, 1])

/-- `minstW` is measurable. -/
theorem minst_measurable_W (c : ℝ) : Measurable (minstW c) := by
  refine measurable_pi_iff.2 fun m => ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · fin_cases m
    · exact measurable_fst
    · exact measurable_snd.snd
  · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)

/-- The variables are measurable. -/
theorem minst_meas (c : ℝ) (m : Fin 2) (t : ℕ) : Measurable (minstY m t) ∧
    Measurable (minstZ c m t) ∧ Measurable (minstX t) := by
  have h : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => minstW c (ω t) m :=
    (measurable_pi_apply m).comp ((minst_measurable_W c).comp (measurable_pi_apply t))
  exact ⟨h.fst, h.snd.fst, h.snd.snd⟩

/-- `wᵢ` is an i.i.d. function of the `i`-th coordinate, hence ergodic stationary. -/
theorem minst_erg (c : ℝ) :
    IsStrictlyStationary ginstP (meW minstY (minstZ c) (fun _ => minstX)) ∧
    IsErgodicProc ginstP (meW minstY (minstZ c) (fun _ => minstX)) := by
  have := ginst_isProb
  exact erg_randomSample (ginst_sample.1.comp (minst_measurable_W c))

/-- The errors at `δ = 0` are the dependent variables. -/
theorem minst_err (c : ℝ) (m : Fin 2) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) :
    olsErr (minstY m) (minstZ c m) 0 t ω = minstY m t ω := by
  simp [olsErr]

/-- `gᵢ` entrywise is a monomial: `εᵢξᵢ, εᵢ, ζᵢξᵢ, ζᵢ`. -/
theorem minst_g (c : ℝ) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) (p : Σ _ : Fin 2, Fin 2) :
    meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c) (fun _ => minstX) 0
      t ω p = ginstMono (if p.1 = 0 then 1 else 0) (if p.2 = 0 then 1 else 0)
        (if p.1 = 0 then 0 else 1) t ω := by
  obtain ⟨m, a⟩ := p
  rw [me_G_apply]
  fin_cases m <;> fin_cases a <;> simp [gmmG, olsErr, minstY, minstX, ginstMono, mul_comm]

/-- `xᵢₖzᵢₕ` as a combination of monomials. -/
theorem minst_xz (c : ℝ) (h : Fin 2) (a : Fin 2) (j : Fin 1) (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) :
    minstX t ω a * minstZ c h t ω j = ginstMono 0 ((if a = 0 then 1 else 0) + 1) 0 t ω +
      ![c, 0] h * ginstMono 1 (if a = 0 then 1 else 0) 0 t ω := by
  fin_cases h <;> fin_cases a <;> fin_cases j <;> simp [minstX, minstZ, ginstMono] <;> ring

/-- `S = E(gᵢgᵢ') = I₄`: in particular the equations are "unrelated". -/
theorem minst_smat (c : ℝ) :
    meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 = 1 := by
  ext p q
  simp only [meSmat, Matrix.of_apply]
  have e : (fun ω => meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
      (fun _ => minstX) 0 0 ω p * meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY
        (minstZ c) (fun _ => minstX) 0 0 ω q) =
      ginstMono ((if p.1 = 0 then 1 else 0) + (if q.1 = 0 then 1 else 0))
        ((if p.2 = 0 then 1 else 0) + (if q.2 = 0 then 1 else 0))
        ((if p.1 = 0 then 0 else 1) + (if q.1 = 0 then 0 else 1)) 0 := by
    funext ω
    rw [minst_g, minst_g]
    simp only [ginstMono]
    ring
  rw [e, ginst_E]
  obtain ⟨m, a⟩ := p
  obtain ⟨h, b⟩ := q
  fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
    simp [ginst_m2]

/-- The conditioning σ-algebra `σ(xᵢ, xᵢ)` is contained in `σ(ξᵢ)`. -/
theorem minst_sigma_le (t : ℕ) :
    MeasurableSpace.comap (fun ω => (minstX t ω, minstX t ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance := by
  set φ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun r => (WithLp.toLp 2 ![r, 1], WithLp.toLp 2 ![r, 1])
  have hφ : Measurable φ := by
    have h1 : Measurable fun r : ℝ => (WithLp.toLp 2 ![r, 1] : EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.measurable_toLp 2 _).comp (by fun_prop)
    exact h1.prodMk h1
  have e : (fun ω => (minstX t ω, minstX t ω)) = φ ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- `σ(ξᵢ) ⊆ σ(ξᵢ, ζᵢ)`. -/
theorem minst_xi_le (t : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2) inferInstance := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) = Prod.fst ∘ fun ω => (ω t).2 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Assumptions 4.1–4.7 hold in the two-equation model for every `c` (with `S = I₄`,
`Σ = I₂`, and square-integrable regressors). -/
theorem minst_all (c : ℝ) :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 ∧
    Assumption44 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
      (minstZ c) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 ∧
    Assumption46 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (minstZ c)
      (fun _ => minstX) ∧
    Assumption47 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
      (fun _ => minstX) 0 1 ∧
    ∀ m, MemLp (minstZ c m 0) 2 ginstP := by
  have := ginst_isProb
  obtain ⟨hst, herg⟩ := minst_erg c
  set G := meG (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
    (fun _ => minstX) 0 with hGdef
  have hGfun : ∀ p, (fun ω => G 0 ω p) = ginstMono (if p.1 = 0 then 1 else 0)
      (if p.2 = 0 then 1 else 0) (if p.1 = 0 then 0 else 1) 0 :=
    fun p => funext fun ω => minst_g c 0 ω p
  have hG0 : ∀ t p, ∫ ω, G t ω p ∂ginstP = 0 := by
    intro t p
    have e : (fun ω => G t ω p) = ginstMono (if p.1 = 0 then 1 else 0)
        (if p.2 = 0 then 1 else 0) (if p.1 = 0 then 0 else 1) t :=
      funext fun ω => minst_g c t ω p
    rw [e, ginst_E]
    obtain ⟨m, a⟩ := p
    fin_cases m <;> fin_cases a <;> simp
  have hGsq : MemLp (G 0) 2 ginstP := memLp_piLp_iff.2 fun p => by
    rw [hGfun p]; exact ginst_memLp_mono _ _ _ _
  have hGint : Integrable (G 0) ginstP := hGsq.integrable one_le_two
  have hGS : RandomSample ginstP G :=
    ginst_sample.1.comp ((me_measurable_Gmap (kk := fun _ => Fin 2) 0).comp
      (minst_measurable_W c))
  have hxz : ∀ h a j, (fun ω => minstX 0 ω a * minstZ c h 0 ω j) =
      fun ω => ginstMono 0 ((if a = 0 then 1 else 0) + 1) 0 0 ω +
        ![c, 0] h * ginstMono 1 (if a = 0 then 1 else 0) 0 0 ω :=
    fun h a j => funext fun ω => minst_xz c h a j 0 ω
  have hrank : ∀ m, (sigmaXZ ginstP minstX (minstZ c m)).rank = Fintype.card (Fin 1) := by
    intro m
    have h00 : sigmaXZ ginstP minstX (minstZ c m) 0 0 = 1 := by
      simp only [sigmaXZ, Matrix.of_apply]
      rw [hxz, integral_add (ginst_int_mono _ _ _ _) ((ginst_int_mono _ _ _ _).const_mul _),
        integral_const_mul, ginst_E, ginst_E]
      simp [ginst_m2]
    rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    have h0 := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00, one_mul] at h0
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  refine ⟨⟨fun m t => (minst_meas c m t).1, fun m t => (minst_meas c m t).2.1,
    fun m t => (minst_meas c m t).2.2, hst, herg, fun m a b => ?_, fun m => ?_,
    fun m t a => ?_⟩, hrank, ⟨⟨_, inst_mdsVec_of_iid hGS hGint fun p => hG0 0 p⟩, hGsq,
    by simp [minst_smat]⟩, fun m h a j => ?_, fun m h t => ?_, fun m => ?_⟩
  · rw [hxz]
    exact (ginst_int_mono _ _ _ _).add ((ginst_int_mono _ _ _ _).const_mul _)
  · refine integrable_piLp_iff.2 fun a => ?_
    have e : (fun ω => gmmG (minstY m) (minstZ c m) (minstX) (0 : EuclideanSpace ℝ (Fin 1)) 0
        ω a) = fun ω => G 0 ω ⟨m, a⟩ := funext fun ω => (me_G_apply (kk := fun _ => Fin 2)
        (ll := fun _ => Fin 1) minstY (minstZ c) (fun _ => minstX) 0 0 ω ⟨m, a⟩).symm
    simp only [Pi.zero_apply]
    rw [e, hGfun]
    exact ginst_int_mono _ _ _ _
  · have e : (fun ω => minstX t ω a * olsErr (minstY m) (minstZ c m)
        (0 : EuclideanSpace ℝ (Fin 1)) t ω) = fun ω => G t ω ⟨m, a⟩ := by
      funext ω
      rw [hGdef, me_G_apply]
      simp [gmmG, mul_comm]
    exact (congrArg (fun f => ∫ ω, f ω ∂ginstP) e).trans (hG0 t _)
  · rw [hxz]
    exact (ginst_memLp_mono _ _ _ _).add ((ginst_memLp_mono _ _ _ _).const_mul _)
  · simp only [Pi.zero_apply, minst_err]
    have hσ := minst_sigma_le t
    have hσ2 := hσ.trans (minst_xi_le t)
    fin_cases m <;> fin_cases h <;> refine ⟨?_, ?_⟩
    · exact (ginst_int_mono 2 0 0 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, sq])
    · have hind := (ginst_indep t).comp (φ := fun e : ℝ => e * e) (ψ := id) (by fun_prop)
        measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1)
        (X := fun ω => (ω t).2) (by fun_prop) (by fun_prop) hind hσ2
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1) = ginstMono 2 0 0 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).1 * (ω t).1 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY])
    · change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, mul_comm])
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1) =
          fun ω => (ω t).1 * (ω t).2.2 := funext fun ω => mul_comm _ _
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [e]
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 0 0 2 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, minstY, sq])
    · have hind := (minst_indep_xi_zeta t).symm.comp (φ := fun e : ℝ => e * e) (ψ := id)
        (by fun_prop) measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2)
        (X := fun ω => (ω t).2.1) (by fun_prop) (by fun_prop) hind hσ
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2) = ginstMono 0 0 2 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).2.2 * (ω t).2.2 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
  · refine memLp_piLp_iff.2 fun j => ?_
    have e : (fun ω => minstZ c m 0 ω j) = fun ω => ginstMono 0 1 0 0 ω +
        ![c, 0] m * ginstMono 1 0 0 0 ω := by
      funext ω
      fin_cases m <;> fin_cases j <;> simp [minstZ, ginstMono]
    rw [e]
    exact (ginst_memLp_mono _ _ _ _).add ((ginst_memLp_mono _ _ _ _).const_mul _)

/-- With `c ≠ 0` the regressor of the first equation is endogenous: `E(zᵢ₁εᵢ₁) = c`. -/
theorem minst_endogenous (c : ℝ) (t : ℕ) :
    ∫ ω, minstZ c 0 t ω 0 * olsErr (minstY 0) (minstZ c 0) 0 t ω ∂ginstP = c := by
  have e : (fun ω => minstZ c 0 t ω 0 * olsErr (minstY 0) (minstZ c 0) 0 t ω) =
      fun ω => ginstMono 1 1 0 t ω + c * ginstMono 2 0 0 t ω := by
    funext ω
    simp [minst_err, minstZ, minstY, ginstMono]
    ring
  rw [e, integral_add (ginst_int_mono _ _ _ _) ((ginst_int_mono _ _ _ _).const_mul _),
    integral_const_mul, ginst_E, ginst_E, ginst_m2]
  simp

/-- The two-equation model with an endogenous regressor (`c = 1`, `K = 4 > L = 2`) is a linear
GMM structure: the hypotheses of Propositions 4.1–4.5 and of the `LinGMM` results hold. -/
theorem minst_linGMM (c : ℝ) :
    haveI := ginst_isProb
    LinGMM ginstP (meSxz (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) (fun _ => minstX)
      (minstZ c)) (meSxy (kk := fun _ => Fin 2) minstY (fun _ => minstX))
      (meGbar (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) minstY (minstZ c)
        (fun _ => minstX) 0) (meStack (ll := fun _ => Fin 1) 0)
      (meSigmaXZ (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
        (minstZ c))
      (meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY (minstZ c)
        (fun _ => minstX) 0) := by
  have := ginst_isProb
  obtain ⟨h, h4, h5, -⟩ := minst_all c
  exact me_linGMM h h4 h5

/-- The model is over-identified: `Σₘ Lₘ = 2 < 4 = Σₘ Kₘ`. -/
theorem minst_KL : Fintype.card (Σ _ : Fin 2, Fin 1) < Fintype.card (Σ _ : Fin 2, Fin 2) := by
  simp

/-- The selection `Dₘ = (1, 0)'`: `zᵢₘ = Dₘ'xᵢ = ξᵢ`. -/
def minstD : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ => Matrix.of fun i _ => if i = 0 then 1 else 0

/-- With `c = 0` the regressors are drawn from the common instruments (the SUR model). -/
theorem minst_surZ : minstZ 0 = surZ minstD minstX := by
  funext m t ω
  ext j
  fin_cases m <;> fin_cases j <;>
    simp [minstZ, surZ, minstD, minstX, mulVecE, Matrix.mulVec, dotProduct]

/-- Hayashi, Propositions 4.6 and 4.7: the SUR model `yᵢ₁ = εᵢ`, `yᵢ₂ = ζᵢ` with common
instruments `xᵢ = (ξᵢ, 1)` and `zᵢₘ = Dₘ'xᵢ = ξᵢ` satisfies Assumptions 4.1–4.5 and 4.7, and
read as a model with the common coefficient `δ = 0`, Assumption 4.4' (Assumption 4.1'). -/
theorem minst_sur :
    MEAssumptions (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption44 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP (fun _ => minstX)
      (surZ minstD minstX) ∧
    Assumption45 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) ∧
    Assumption47 (kk := fun _ => Fin 2) (ll := fun _ => Fin 1) ginstP minstY
      (surZ minstD minstX) (fun _ => minstX) (fun _ => 0) 1 ∧
    Assumption44' (kk := fun _ => Fin 2) ginstP (fun _ => minstX)
      (surZ (ll := fun _ => Fin 1) minstD minstX) := by
  obtain ⟨h, h4, h5, -, h7, -⟩ := minst_all 0
  rw [minst_surZ] at h h4 h5 h7
  refine ⟨h, h4, h5, h7, ?_⟩
  have h00 : ccSigmaXZ (kk := fun _ => Fin 2) ginstP (fun _ => minstX)
      (surZ (ll := fun _ => Fin 1) minstD minstX) ⟨0, 0⟩ 0 = 1 := by
    simp only [ccSigmaXZ, Matrix.of_apply]
    rw [← minst_surZ]
    simp only [sigmaXZ, Matrix.of_apply]
    have hxz : (fun ω => minstX 0 ω 0 * minstZ 0 0 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [minstX, minstZ, ginstMono, sq]
    rw [hxz, ginst_E, ginst_m2]
    simp
  rw [Assumption44', loewner_rank_eq_card_iff_injective]
  intro d e hde
  have h0 := congrFun hde ⟨0, 0⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00, one_mul] at h0
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact h0

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises 1, 2, 7 and 10: data matrices and Kronecker products

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, Analytical Exercises 1, 2, 7 and 10,
pp. 308–316. The system is written with the `Mn` rows of `y`, `ε` and `Z` ordered first by
equation and then by observation (the index type `Σ _ : ι, Fin n`); `X` is the `n × K` data
matrix of the common instruments (Chapter 2's `dataX`), `P = X(X'X)⁻¹X'` (F1's `projMat`), and
`A ⊗ B` on stacked indices is `exKron A B`.

Proved:
* the Kronecker algebra on stacked indices: `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`, `(A ⊗ B)' = A' ⊗ B'`,
  `(A ⊗ B)·diag(Mₘ)` (`ex_kron_mul`, `ex_kron_transpose`, `ex_kron_blockDiag`);
* **Exercise 1**: `y = Zδ + ε` (`exercise_4_1_a`), `Ŝ = Σ̂ ⊗ X'X/n` (`exercise_4_1_b`),
  `δ̂_3SLS = [Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹Z'(Σ̂⁻¹ ⊗ P)y` (`exercise_4_1_c`),
  `Avar̂ = n[Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹` (`exercise_4_1_avar`), `Âₘₕ = Zₘ'PZₕ/n`, `ĉₘₕ = Zₘ'Pyₕ/n`
  (`exercise_4_1_A`, `exercise_4_1_chat`) and `J = (y − Zδ̂)'(Σ̂⁻¹ ⊗ P)(y − Zδ̂)`
  (`exercise_4_1_J`);
* **Exercise 2**: under the SUR assumption `PZₘ = Zₘ`, so `Âₘₕ = Zₘ'Zₕ/n` (`exercise_4_2_a`), and
  SUR is `[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y` with `Avar̂ = n[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹` (`exercise_4_2_b`);
  with `Z = I_M ⊗ X` it is the multivariate regression `[I_M ⊗ (X'X)⁻¹X']y` (`exercise_4_2_c`);
  random effects and pooled OLS in data form (`exercise_4_2_d`, `exercise_4_2_e`); and reordering
  the rows by observation replaces `Σ̂ ⊗ Iₙ` by `Iₙ ⊗ Σ̂` (`exercise_4_2_f`);
* **Exercise 7**: with common regressors and instruments 3SLS is numerically equation-by-equation
  2SLS (`exercise_4_7_a`, sample form `exercise_4_7_a'`), and without a Kronecker weighting
  matrix the equivalence fails (`exercise_4_7_b`);
* **Exercise 10**: adding a just-identified equation does not change the 3SLS asymptotic variance
  of the first equation's coefficients: `A₁₂A₂₂⁻¹A₂₁ = A₁₁`, `σ¹¹ − σ¹²σ²¹/σ²² = 1/σ₁₁`, and the
  upper-left block of the inverse is `σ₁₁A₁₁⁻¹` (`exercise_4_10_a`, `exercise_4_10_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Kronecker products on stacked indices -/

/-- `A ⊗ B` with rows and columns indexed by `Σ`-types: the `((i, a), (j, b))` entry is
`Aᵢⱼ·B_ab`. (`kronS` is the square case.) -/
def exKron {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) :
    Matrix (Σ _ : ι, a) (Σ _ : ι', b) ℝ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

omit [Fintype ι] [DecidableEq ι] in
/-- `kronS` is `exKron`. -/
theorem ex_kronS_eq {k : Type*} (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    kronS Sg B = exKron Sg B := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, (A.11), p. 754: `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`. -/
theorem ex_kron_mul {ι' ι'' a b c : Type*} [Fintype ι'] [Fintype b] (A : Matrix ι ι' ℝ)
    (B : Matrix a b ℝ) (C : Matrix ι' ι'' ℝ) (D : Matrix b c ℝ) :
    exKron A B * exKron C D = exKron (A * C) (B * D) := by
  ext p q
  simp only [exKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, (A.11), p. 754: `(A ⊗ B)' = A' ⊗ B'`. -/
theorem ex_kron_transpose {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) :
    (exKron A B)ᵀ = exKron Aᵀ Bᵀ := by
  ext p q
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `A ⊗ cB = c(A ⊗ B)`. -/
theorem ex_kron_smul {ι' a b : Type*} (A : Matrix ι ι' ℝ) (B : Matrix a b ℝ) (c : ℝ) :
    exKron A (c • B) = c • exKron A B := by
  ext p q
  simp only [exKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
omit [Fintype ι] in
/-- `(A ⊗ B)v` blockwise: the `(i, a)` entry is `∑ⱼ Aᵢⱼ(Bvⱼ)ₐ`. -/
theorem ex_kron_mulVec {ι' a b : Type*} [Fintype ι'] [Fintype b] (A : Matrix ι ι' ℝ)
    (B : Matrix a b ℝ) (v : (Σ _ : ι', b) → ℝ) (p : Σ _ : ι, a) :
    (exKron A B *ᵥ v) p = ∑ j, A p.1 j * (B *ᵥ fun r => v ⟨j, r⟩) p.2 := by
  simp only [exKron, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

/-- `(A ⊗ B)·diag(Mₘ)`: the `((i, a), (h, j))` entry is `Aᵢₕ(BMₕ)ₐⱼ`. -/
theorem ex_kron_blockDiag {a b : Type*} [Fintype b] {ll : ι → Type*} (A : Matrix ι ι ℝ)
    (B : Matrix a b ℝ) (M : (m : ι) → Matrix b (ll m) ℝ) :
    exKron A B * blockDiagonal' M = Matrix.of fun p q => A p.1 q.1 * (B * M q.1) p.2 q.2 := by
  ext p ⟨h, j⟩
  simp only [exKron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single h]
  · simp only [blockDiagonal'_apply_eq, Finset.mul_sum, mul_assoc]
  · intro i _ hi
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [blockDiagonal'_apply_ne M r j hi, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- `(I ⊗ B)·diag(Mₘ) = diag(BMₘ)`. -/
theorem ex_one_kron_blockDiag {a b : Type*} [Fintype b] {ll : ι → Type*} (B : Matrix a b ℝ)
    (M : (m : ι) → Matrix b (ll m) ℝ) :
    exKron (1 : Matrix ι ι ℝ) B * blockDiagonal' M = blockDiagonal' fun m => B * M m := by
  rw [ex_kron_blockDiag]
  ext ⟨i, r⟩ ⟨h, j⟩
  by_cases hih : i = h
  · subst hih
    simp only [Matrix.of_apply, Matrix.one_apply_eq, one_mul, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne (fun m => B * M m) r j hih]
    simp only [Matrix.of_apply, Matrix.one_apply_ne hih, zero_mul]

omit [Fintype ι] in
/-- `diag(X, …, X) = I ⊗ X`. -/
theorem ex_blockDiag_const {a b : Type*} (X : Matrix a b ℝ) :
    blockDiagonal' (fun _ : ι => X) = exKron (1 : Matrix ι ι ℝ) X := by
  ext ⟨i, r⟩ ⟨h, j⟩
  by_cases hih : i = h
  · subst hih
    simp [exKron]
  · rw [blockDiagonal'_apply_ne (fun _ : ι => X) r j hih]
    simp [exKron, Matrix.one_apply_ne hih]

/-- `(I ⊗ X)(A ⊗ B)(I ⊗ X)' = A ⊗ XBX'`. -/
theorem ex_kron_sandwich {nn k : Type*} [Fintype k] (X : Matrix nn k ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * exKron A B * exKron (1 : Matrix ι ι ℝ) Xᵀ =
      exKron A (X * B * Xᵀ) := by
  rw [ex_kron_transpose, transpose_one, transpose_transpose, ex_kron_mul, ex_kron_mul,
    Matrix.one_mul, Matrix.mul_one]

/-! ### Exercise 1: the data-matrix representation of 3SLS -/


variable {Ω : Type*} {ll : ι → Type*} [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)]
  {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, Analytical Exercise 1, p. 308: the `Mn × Σₘ Lₘ` block-diagonal
`Z = diag(Z₁, …, Z_M)` of the first `n` observations. -/
def exZ (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    Matrix (Σ _ : ι, Fin n) (Σ m, ll m) ℝ :=
  blockDiagonal' fun m => dataX (z m) n ω

/-- Hayashi, Analytical Exercise 1, p. 308: the stacked `Mn`-vector `y = (y₁', …, y_M')'`. -/
def exY (y : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : (Σ _ : ι, Fin n) → ℝ := fun p => y p.1 p.2 ω

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- `X'Z = n S_xz`. -/
theorem ex_XtZ {l : Type*} (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (n : ℕ) (ω : Ω) : (dataX x n ω).transpose * dataX z n ω = (n : ℝ) • sxz x z n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply, Matrix.smul_apply,
    gset_sxz_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * z i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- `S_xz = X'Z/n`. -/
theorem ex_sxz_eq {l : Type*} {n : ℕ} (hn : n ≠ 0) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (ω : Ω) :
    sxz x z n ω = (n : ℝ)⁻¹ • ((dataX x n ω).transpose * dataX z n ω) := by
  rw [ex_XtZ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
omit [Fintype k] in
/-- `S_xx = X'X/n`. -/
theorem ex_sxx_eq {n : ℕ} (hn : n ≠ 0) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) :
    sxx x n ω = (n : ℝ)⁻¹ • ((dataX x n ω).transpose * dataX x n ω) := by
  rw [homo_XtX, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `s_xy = X'y/n`. -/
theorem ex_sxy_eq {n : ℕ} (hn : n ≠ 0) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (ω : Ω) : (sxy y x n ω).ofLp = (n : ℝ)⁻¹ • ((dataX x n ω).transpose *ᵥ dataY y n ω) := by
  rw [homo_Xty, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

omit [∀ m, DecidableEq (ll m)] in
omit [(m : ι) → Fintype (ll m)] in
omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, hint (p. 309): `S_xz = (I_M ⊗ X)'Z/n`. -/
theorem ex_meSxz {n : ℕ} (hn : n ≠ 0) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω) :
    meSxz (fun _ => xc) z n ω =
      (n : ℝ)⁻¹ • (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose * exZ z n ω) := by
  rw [exZ, ex_one_kron_blockDiag, ← blockDiagonal'_smul, meSxz]
  congr 1
  funext m
  rw [Pi.smul_apply, ex_sxz_eq hn]

omit [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, hint (p. 309): `s_xy = (I_M ⊗ X)'y/n`. -/
theorem ex_meSxy {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (ω : Ω) : meSxy (kk := fun _ => k) y (fun _ => xc) n ω = (n : ℝ)⁻¹ •
      WithLp.toLp 2 (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose *ᵥ exY y n ω) := by
  ext ⟨m, a⟩
  change sxy (y m) xc n ω a = (n : ℝ)⁻¹ *
    (exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose *ᵥ exY y n ω) ⟨m, a⟩
  rw [ex_kron_mulVec, Finset.sum_eq_single m
    (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
    one_mul]
  have h := congrFun (ex_sxy_eq hn (y m) xc ω) a
  exact h

omit [∀ m, DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: Assumption 4.1 in data form, `y = Zδ + ε`. -/
theorem exercise_4_1_a (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (δ : (m : ι) → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) :
    exY y n ω = exZ z n ω *ᵥ (meStack δ).ofLp +
      exY (fun m => olsErr (y m) (z m) (δ m)) n ω := by
  funext ⟨m, i⟩
  have h := congrFun (part_blockDiagonal_mulVec (fun m => dataX (z m) n ω) (meStack δ).ofLp m) i
  simp only [partVec] at h
  rw [Pi.add_apply, exZ, h]
  simp only [exY, olsErr, dataX, meStack, Matrix.mulVec, dotProduct, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have e : ∑ x, (δ m).ofLp x * (z m (i : ℕ) ω).ofLp x =
      ∑ x, (z m (i : ℕ) ω).ofLp x * partVec (fun p => (δ p.fst).ofLp p.snd) m x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  ring

omit [∀ m, DecidableEq (ll m)] in
omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 1, p. 308: `Ŝ` of (4.5.10) is `Σ̂ ⊗ X'X/n`. -/
theorem exercise_4_1_b {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω) :
    tslsShat y z xc δhat n ω =
      kronS (meSigmaHat y z δhat n ω) ((n : ℝ)⁻¹ • ((dataX xc n ω).transpose * dataX xc n ω)) := by
  rw [← ex_sxx_eq hn]
  rfl

omit [∀ m, DecidableEq (ll m)] in
omit [DecidableEq k] in
/-- `(I ⊗ X)'` applied to the stacked residual, for the 3SLS algebra. -/
theorem ex_core {nn q : Type*} [Fintype nn] [Fintype q] [DecidableEq q] (X : Matrix nn k ℝ)
    (Z : Matrix (Σ _ : ι, nn) q ℝ) (W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ)
    (v : (Σ _ : ι, nn) → ℝ) :
    (gmmCoef (exKron (1 : Matrix ι ι ℝ) Xᵀ * Z) W
      (WithLp.toLp 2 (exKron (1 : Matrix ι ι ℝ) Xᵀ *ᵥ v))).ofLp =
      (Zᵀ * ((exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * W * exKron (1 : Matrix ι ι ℝ) Xᵀ) * Z)⁻¹ *ᵥ
        ((Zᵀ * ((exKron (1 : Matrix ι ι ℝ) Xᵀ)ᵀ * W * exKron (1 : Matrix ι ι ℝ) Xᵀ)) *ᵥ v) := by
  simp only [gmmCoef, mulVecE, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Hayashi, Analytical Exercise 1, p. 308: the 3SLS estimator in data form,
`δ̂_3SLS = [Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹Z'(Σ̂⁻¹ ⊗ P)y` with `P = X(X'X)⁻¹X'`, whenever `Σ̂` and `X'X` are
nonsingular. -/
theorem exercise_4_1_c {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    (tslsEst y z xc δhat n ω).ofLp =
      ((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) * exZ z n ω)⁻¹ *ᵥ
        (((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω))) *ᵥ
          exY y n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsEst, meEst, lgmmEst]
  simp only
  rw [ex_meSxz hn, ex_meSxy hn, exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc,
    tsls_gmmCoef_scale _ _ _ hc (inv_ne_zero hc), ← ex_kronS_eq, kronS_inv hS hX, ex_core,
    ex_kronS_eq, ex_kron_sandwich, ex_kronS_eq, projMat]

/-- Hayashi, Analytical Exercise 1, p. 308: `Avar̂(δ̂_3SLS) = (S_xz'Ŝ⁻¹S_xz)⁻¹ =
n·[Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹`. -/
theorem exercise_4_1_avar {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    ((meSxz (fun _ => xc) z n ω)ᵀ * (tslsShat y z xc δhat n ω)⁻¹ * meSxz (fun _ => xc) z n ω)⁻¹ =
      (n : ℝ) • ((exZ z n ω)ᵀ * kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) *
        exZ z n ω)⁻¹ := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set G := exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose
  set W := (kronS (meSigmaHat y z δhat n ω) ((dataX xc n ω).transpose * dataX xc n ω))⁻¹
  have hW : (tslsShat y z xc δhat n ω)⁻¹ = ((n : ℝ)⁻¹)⁻¹ • W := by
    rw [exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc]
    rfl
  have e : ((n : ℝ)⁻¹ • (G * exZ z n ω))ᵀ * (((n : ℝ)⁻¹)⁻¹ • W) * ((n : ℝ)⁻¹ • (G * exZ z n ω)) =
      (n : ℝ)⁻¹ • ((exZ z n ω)ᵀ * (Gᵀ * W * G) * exZ z n ω) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.transpose_mul, Matrix.mul_assoc]
    congr 1
    field_simp
  rw [ex_meSxz hn, hW, e, homo_inv_smul hc, inv_inv, show W = _ from kronS_inv hS hX,
    ex_kronS_eq, show Gᵀ * exKron _ _ * G = _ from ex_kron_sandwich (dataX xc n ω) _ _,
    ex_kronS_eq, projMat]

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: `Âₘₕ` of (4.5.13) is `Zₘ'PZₕ/n`. -/
theorem exercise_4_1_A {n : ℕ} (hn : n ≠ 0) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) (m h : ι) :
    tslsAhat z xc n ω m h = (n : ℝ)⁻¹ •
      ((dataX (z m) n ω).transpose * projMat (dataX xc n ω) * dataX (z h) n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsAhat, ex_sxz_eq hn, ex_sxz_eq hn, ex_sxx_eq hn, homo_inv_smul hc]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, projMat, Matrix.mul_assoc]
  congr 1
  field_simp

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 1, p. 308: `ĉₘₕ` of (4.5.14) is `Zₘ'Pyₕ/n`. -/
theorem exercise_4_1_chat {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    (m h : ι) :
    tslsChat y z xc n ω m h = (n : ℝ)⁻¹ •
      (((dataX (z m) n ω).transpose * projMat (dataX xc n ω)) *ᵥ dataY (y h) n ω) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [tslsChat, ex_sxz_eq hn, ex_sxy_eq hn, ex_sxx_eq hn, homo_inv_smul hc]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, projMat, Matrix.mul_assoc,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  congr 1
  field_simp

/-- Hayashi, Analytical Exercise 1, p. 308: Hansen's `J` for 3SLS in data form,
`J(δ̂_3SLS, Ŝ⁻¹) = (y − Zδ̂_3SLS)'(Σ̂⁻¹ ⊗ P)(y − Zδ̂_3SLS)`. -/
theorem exercise_4_1_J {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (ω : Ω)
    (hS : (meSigmaHat y z δhat n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    lgmmJ (meSxz (fun _ => xc) z) (tslsShat y z xc δhat) (tslsShat y z xc δhat)
        (meSxy (kk := fun _ => k) y (fun _ => xc)) n ω =
      (exY y n ω - exZ z n ω *ᵥ (tslsEst y z xc δhat n ω).ofLp) ⬝ᵥ
        (kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) *ᵥ
          (exY y n ω - exZ z n ω *ᵥ (tslsEst y z xc δhat n ω).ofLp)) := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set d := tslsEst y z xc δhat n ω
  set G := exKron (1 : Matrix ι ι ℝ) (dataX xc n ω).transpose
  set K := kronS (meSigmaHat y z δhat n ω)⁻¹ ((dataX xc n ω).transpose * dataX xc n ω)⁻¹
  set u := exY y n ω - exZ z n ω *ᵥ d.ofLp
  have hd : lgmmEst (meSxz (fun _ => xc) z) (fun n ω => (tslsShat y z xc δhat n ω)⁻¹)
      (meSxy (kk := fun _ => k) y (fun _ => xc)) n ω = d := rfl
  have hW : (tslsShat y z xc δhat n ω)⁻¹ = ((n : ℝ)⁻¹)⁻¹ • K := by
    rw [exercise_4_1_b hn, ex_kronS_eq, ex_kron_smul, homo_inv_smul hc, ← ex_kronS_eq,
      kronS_inv hS hX]
  have hres : meSxy (kk := fun _ => k) y (fun _ => xc) n ω -
      mulVecE (meSxz (fun _ => xc) z n ω) d = (n : ℝ)⁻¹ • WithLp.toLp 2 (G *ᵥ u) := by
    rw [ex_meSxy hn, ex_meSxz hn]
    ext p
    simp only [mulVecE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
      Pi.smul_apply, u, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, G, mul_sub]
  have hK : Gᵀ * K * G = kronS (meSigmaHat y z δhat n ω)⁻¹ (projMat (dataX xc n ω)) := by
    rw [ex_kronS_eq]
    exact (ex_kron_sandwich (dataX xc n ω) _ _).trans (by rw [projMat])
  have hq : (K *ᵥ (G *ᵥ u)) ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ ((Gᵀ * K * G) *ᵥ u) := by
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Gᵀ, Matrix.vecMul_transpose]
  rw [lgmmJ, hd, jStat, hres, hW, ← hK, ← hq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mulVecE, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, star_trivial,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

/-! ### Exercise 2: SUR, random effects and pooled OLS in data form -/

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
omit [Fintype ι] [(m : ι) → Fintype (ll m)] in
/-- Under the SUR assumption (4.5.18), `Zₘ = XDₘ`. -/
theorem ex_dataX_surZ (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (m : ι) (n : ℕ) (ω : Ω) : dataX (surZ D xc m) n ω = dataX xc n ω * D m := by
  ext i j
  simp only [dataX, surZ, mulVecE, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- If `BMₘ = Mₘ` for every block, `(A ⊗ B)·diag(Mₘ) = (A ⊗ I)·diag(Mₘ)`. -/
theorem ex_kron_P {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix ι ι ℝ) (B : Matrix a a ℝ)
    (M : (m : ι) → Matrix a (ll m) ℝ) (hM : ∀ m, B * M m = M m) :
    exKron A B * blockDiagonal' M = exKron A 1 * blockDiagonal' M := by
  rw [ex_kron_blockDiag, ex_kron_blockDiag]
  simp only [hM, Matrix.one_mul]

omit [(m : ι) → Fintype (ll m)] [(m : ι) → DecidableEq (ll m)] in
/-- If `P' = P` and `PMₘ = Mₘ`, `diag(Mₘ)'(A ⊗ P) = diag(Mₘ)'(A ⊗ I)`. -/
theorem ex_kron_P_left {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix ι ι ℝ)
    (B : Matrix a a ℝ) (hB : Bᵀ = B) (M : (m : ι) → Matrix a (ll m) ℝ)
    (hM : ∀ m, B * M m = M m) :
    (blockDiagonal' M)ᵀ * exKron A B = (blockDiagonal' M)ᵀ * exKron A 1 := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ex_kron_transpose,
    ex_kron_transpose, hB, transpose_one]
  exact ex_kron_P Aᵀ B M hM

omit [DecidableEq ι] [(m : ι) → DecidableEq (ll m)] in
omit [Fintype ι] [(m : ι) → Fintype (ll m)] in
/-- Hayashi, Analytical Exercise 2(a), p. 309: under the SUR assumption `PZₘ = Zₘ`, so
`Âₘₕ = Zₘ'PZₕ/n = Zₘ'Zₕ/n` and `ĉₘₕ = Zₘ'Pyₕ/n = Zₘ'yₕ/n` (with Exercise 1 this is (4.5.13′) and
(4.5.14′), `eq_4_5_13'` and `eq_4_5_14'`). -/
theorem exercise_4_2_a (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) (m h : ι)
    (v : Fin n → ℝ) :
    projMat (dataX xc n ω) * dataX (surZ D xc m) n ω = dataX (surZ D xc m) n ω ∧
    (dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω) * dataX (surZ D xc h) n ω =
      (dataX (surZ D xc m) n ω).transpose * dataX (surZ D xc h) n ω ∧
    ((dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω)) *ᵥ v =
      (dataX (surZ D xc m) n ω).transpose *ᵥ v := by
  have hP : ∀ m, projMat (dataX xc n ω) * dataX (surZ D xc m) n ω = dataX (surZ D xc m) n ω :=
    fun m => by rw [ex_dataX_surZ, ← Matrix.mul_assoc, idem_projMat_mul_self _ hX]
  have hPt : (dataX (surZ D xc m) n ω).transpose * projMat (dataX xc n ω) =
      (dataX (surZ D xc m) n ω).transpose := by
    conv_lhs => rw [← idem_projMat_transpose (dataX xc n ω), ← Matrix.transpose_mul, hP]
  refine ⟨hP m, by rw [hPt], by rw [hPt]⟩

/-- Hayashi, Analytical Exercise 2(b), p. 309: the SUR estimator in data form,
`[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y`, with `Avar̂ = n·[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹`. -/
theorem exercise_4_2_b {n : ℕ} (hn : n ≠ 0) (y : ι → ℕ → Ω → ℝ)
    (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hX : ((dataX xc n ω).transpose * dataX xc n ω).det ≠ 0) :
    (surEst y D xc n ω).ofLp =
      ((exZ (surZ D xc) n ω)ᵀ * kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 *
        exZ (surZ D xc) n ω)⁻¹ *ᵥ (((exZ (surZ D xc) n ω)ᵀ *
          kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1) *ᵥ exY y n ω) ∧
    ((meSxz (fun _ => xc) (surZ D xc) n ω)ᵀ *
        (tslsShat y (surZ D xc) xc (surFirst y (surZ D xc)) n ω)⁻¹ *
          meSxz (fun _ => xc) (surZ D xc) n ω)⁻¹ =
      (n : ℝ) • ((exZ (surZ D xc) n ω)ᵀ *
        kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 *
          exZ (surZ D xc) n ω)⁻¹ := by
  have hP := fun m => (exercise_4_2_a D xc n ω hX m m (fun _ => 0)).1
  have key : (exZ (surZ D xc) n ω)ᵀ *
      kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ (projMat (dataX xc n ω)) =
      (exZ (surZ D xc) n ω)ᵀ *
        kronS (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ 1 :=
    ex_kron_P_left _ _ (idem_projMat_transpose _) _ hP
  refine ⟨?_, ?_⟩
  · rw [surEst, exercise_4_1_c hn _ _ _ _ _ hS hX, key]
  · rw [exercise_4_1_avar hn _ _ _ _ _ hS hX, key]

/-- Hayashi, Analytical Exercise 2(c), p. 309: with `zᵢₘ = xᵢ` for all `m`, `Z = I_M ⊗ X` and SUR
(for any nonsingular `Σ̂`) is the multivariate regression `[I_M ⊗ (X'X)⁻¹X']y`, whose `m`-th block
is `(X'X)⁻¹X'yₘ` (see also `mvr_ols`). -/
theorem exercise_4_2_c {nn : Type*} [Fintype nn] [DecidableEq nn] (A : Matrix ι ι ℝ)
    (X : Matrix nn k ℝ) (hA : A.det ≠ 0) (hX : (Xᵀ * X).det ≠ 0) (v : (Σ _ : ι, nn) → ℝ) :
    ((exKron (1 : Matrix ι ι ℝ) X)ᵀ * exKron A⁻¹ 1 * exKron (1 : Matrix ι ι ℝ) X)⁻¹ *
        ((exKron (1 : Matrix ι ι ℝ) X)ᵀ * exKron A⁻¹ 1) =
      exKron (1 : Matrix ι ι ℝ) ((Xᵀ * X)⁻¹ * Xᵀ) ∧
    ∀ m a, (exKron (1 : Matrix ι ι ℝ) ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ v) ⟨m, a⟩ =
      (((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ fun i => v ⟨m, i⟩) a := by
  have hAi : A⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hA)).ne_zero
  refine ⟨?_, fun m a => ?_⟩
  · rw [ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← ex_kronS_eq, kronS_inv hAi hX,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), ex_kronS_eq, ex_kron_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]
  · rw [ex_kron_mulVec, Finset.sum_eq_single m
      (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
      one_mul]

/-- Hayashi, Analytical Exercise 2, p. 309: the `Mn × L` matrix `Z = [Z₁; …; Z_M]` (∗) of the
common-coefficient model, rows ordered by equation and then by observation. -/
def exZc {l : Type*} (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix (Σ _ : ι, Fin n) l ℝ :=
  Matrix.of fun p j => z p.1 p.2 ω j

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, (A.8): `Z'(A ⊗ Iₙ)Z = ∑ₘ ∑ₕ aₘₕZₘ'Zₕ` for the stacked `Z`. -/
theorem ex_Zc_quad {l : Type*} (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (A : Matrix ι ι ℝ) : (exZc z n ω)ᵀ * exKron A 1 * exZc z n ω =
      ∑ m, ∑ h, A m h • ((dataX (z m) n ω).transpose * dataX (z h) n ω) := by
  rw [part_stacked_transpose_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  have e : partBlock (exKron A (1 : Matrix (Fin n) (Fin n) ℝ)) m h =
      A m h • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [partBlock, exKron, Matrix.one_apply]
  rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rfl

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `Z'(A ⊗ Iₙ)y = ∑ₘ ∑ₕ aₘₕZₘ'yₕ` for the stacked `Z`. -/
theorem ex_Zc_vec {l : Type*} (y : ι → ℕ → Ω → ℝ)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (A : Matrix ι ι ℝ) :
    ((exZc z n ω)ᵀ * exKron A 1) *ᵥ exY y n ω =
      ∑ m, ∑ h, A m h • ((dataX (z m) n ω).transpose *ᵥ dataY (y h) n ω) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, exZc, exKron,
    Matrix.of_apply, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dataX,
    dataY, exY, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun i _ => by ring

omit [∀ m, DecidableEq (ll m)] in
/-- Hayashi, Analytical Exercise 2(d), p. 309: the random-effects estimator (4.6.8) in data form,
`[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ̂⁻¹ ⊗ Iₙ)y` with `Z` as in (∗), and the `Avar̂` (4.6.10),
`(∑ₘ ∑ₕ σ̂ᵐʰS_{zₘzₕ})⁻¹ = n·[Z'(Σ̂⁻¹ ⊗ Iₙ)Z]⁻¹`: the SUR formulas of (b). -/
theorem exercise_4_2_d {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) (hS : (Sh n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (reEst y D xc Sh n ω).ofLp =
      ((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 *
        exZc (surZ (ll := fun _ => l) D xc) n ω)⁻¹ *ᵥ
        (((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1) *ᵥ exY y n ω) ∧
    (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹ =
      (n : ℝ) • ((exZc (surZ (ll := fun _ => l) D xc) n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 *
        exZc (surZ (ll := fun _ => l) D xc) n ω)⁻¹ := by
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  set z := surZ (ll := fun _ => l) D xc
  have hq : ∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exKron (Sh n ω)⁻¹ 1 * exZc z n ω) := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxz_eq hn, smul_comm]
  have hv : ∑ m, ∑ h, (Sh n ω)⁻¹ m h • (sxy (y h) (z m) n ω).ofLp =
      (n : ℝ)⁻¹ • (((exZc z n ω)ᵀ * exKron (Sh n ω)⁻¹ 1) *ᵥ exY y n ω) := by
    rw [ex_Zc_vec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxy_eq hn, smul_comm]
  refine ⟨?_, ?_⟩
  · rw [reEst_eq y D xc Sh n ω hS hxx]
    change (∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (z m) (z h) n ω)⁻¹ *ᵥ
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h • (sxy (y h) (z m) n ω).ofLp) = _
    rw [hq, hv, homo_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_inv, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  · rw [hq, homo_inv_smul hc, inv_inv]

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- `Z'Z = ∑ₘ Zₘ'Zₘ` and `Z'y = ∑ₘ Zₘ'yₘ` for the stacked `Z`. -/
theorem ex_Zc_one {l : Type*} (y : ι → ℕ → Ω → ℝ)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (exZc z n ω)ᵀ * exZc z n ω = ∑ m, (dataX (z m) n ω).transpose * dataX (z m) n ω ∧
    (exZc z n ω)ᵀ *ᵥ exY y n ω = ∑ m, (dataX (z m) n ω).transpose *ᵥ dataY (y m) n ω := by
  classical
  have e1 : exKron (1 : Matrix ι ι ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← ex_kronS_eq, kronS_one]
  have h1 := ex_Zc_quad z n ω 1
  have h2 := ex_Zc_vec y z n ω 1
  rw [e1, Matrix.mul_one, pooled_sum_one] at h1 h2
  exact ⟨h1, h2⟩

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 2(e), p. 310: pooled OLS (4.6.11) is `(Z'Z)⁻¹Z'y`, and its
`Avar̂` (4.6.14) is `n·(Z'Z)⁻¹[Z'(Σ̂ ⊗ Iₙ)Z](Z'Z)⁻¹`. -/
theorem exercise_4_2_e {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (Sh : Matrix ι ι ℝ) (ω : Ω) :
    (pooledEst y z n ω).ofLp =
      ((exZc z n ω)ᵀ * exZc z n ω)⁻¹ *ᵥ ((exZc z n ω)ᵀ *ᵥ exY y n ω) ∧
    (∑ m, sxx (z m) n ω)⁻¹ * (∑ m, ∑ h, Sh m h • sxz (z m) (z h) n ω) * (∑ m, sxx (z m) n ω)⁻¹ =
      (n : ℝ) • (((exZc z n ω)ᵀ * exZc z n ω)⁻¹ * ((exZc z n ω)ᵀ * exKron Sh 1 * exZc z n ω) *
        ((exZc z n ω)ᵀ * exZc z n ω)⁻¹) := by
  classical
  have hc : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  obtain ⟨h1, h2⟩ := ex_Zc_one y z n ω
  have hxx : ∑ m, sxx (z m) n ω = (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exZc z n ω) := by
    rw [h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => ex_sxx_eq hn _ _
  have hxy : (∑ m, sxy (y m) (z m) n ω).ofLp = (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ *ᵥ exY y n ω) := by
    rw [h2, Finset.smul_sum, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun m _ => ex_sxy_eq hn _ _ _
  have hq : ∑ m, ∑ h, Sh m h • sxz (z m) (z h) n ω =
      (n : ℝ)⁻¹ • ((exZc z n ω)ᵀ * exKron Sh 1 * exZc z n ω) := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_sxz_eq hn, smul_comm]
  refine ⟨?_, ?_⟩
  · change (∑ m, sxx (z m) n ω)⁻¹ *ᵥ (∑ m, sxy (y m) (z m) n ω).ofLp = _
    rw [hxx, hxy, homo_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_inv,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  · rw [hxx, hq, homo_inv_smul hc, inv_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp

/-- Reordering the stacked rows from (equation, observation) to (observation, equation). -/
def exReorder (n : ℕ) : (Σ _ : Fin n, ι) ≃ (Σ _ : ι, Fin n) :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

omit [DecidableEq ι] [∀ m, DecidableEq (ll m)] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 2(f), p. 310: with the rows ordered first by observation, the
random-effects and pooled-OLS formulas hold with `Σ̂ ⊗ Iₙ` replaced by `Iₙ ⊗ Σ̂`:
`Z̃'(Iₙ ⊗ A)Z̃ = Z'(A ⊗ Iₙ)Z` and `Z̃'(Iₙ ⊗ A)ỹ = Z'(A ⊗ Iₙ)y` for the reordered `Z̃`, `ỹ`. -/
theorem exercise_4_2_f {l : Type*} {n : ℕ} (Z : Matrix (Σ _ : ι, Fin n) l ℝ)
    (A : Matrix ι ι ℝ) (v : (Σ _ : ι, Fin n) → ℝ) :
    (Z.submatrix (exReorder n) id)ᵀ * exKron (1 : Matrix (Fin n) (Fin n) ℝ) A *
        Z.submatrix (exReorder n) id = Zᵀ * exKron A 1 * Z ∧
    ((Z.submatrix (exReorder n) id)ᵀ * exKron (1 : Matrix (Fin n) (Fin n) ℝ) A) *ᵥ
        (v ∘ exReorder n) = (Zᵀ * exKron A 1) *ᵥ v := by
  have hK : (exKron A (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (exReorder n) (exReorder n) =
      exKron (1 : Matrix (Fin n) (Fin n) ℝ) A := by
    ext p q
    simp only [Matrix.submatrix_apply, exKron, Matrix.of_apply, exReorder, Equiv.trans_apply,
      Equiv.sigmaEquivProd_apply, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
      Prod.fst_swap, Prod.snd_swap]
    ring
  rw [← hK, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.submatrix_mulVec_equiv]
  refine ⟨rfl, ?_⟩
  funext p
  simp [Function.comp_def]

/-! ### Exercise 7: 2SLS and 3SLS with common regressors and instruments -/

omit [DecidableEq k] in
/-- Hayashi, Analytical Exercise 7(a), p. 314: with `S_xz = I_M ⊗ B` and the weight
`Ŵ = Σ̂⁻¹ ⊗ C`, the GMM estimator is `[I_M ⊗ (B'CB)⁻¹B'C]s_xy`: equation-by-equation GMM with the
weight `C`. -/
theorem exercise_4_7_a {l : Type*} [Fintype l] [DecidableEq l] (Sg : Matrix ι ι ℝ)
    (B : Matrix k l ℝ) (C : Matrix k k ℝ) (b : EuclideanSpace ℝ (Σ _ : ι, k)) (hS : Sg.det ≠ 0)
    (hB : (Bᵀ * C * B).det ≠ 0) :
    gmmCoef (exKron (1 : Matrix ι ι ℝ) B) (exKron Sg⁻¹ C) b =
      mulVecE (exKron (1 : Matrix ι ι ℝ) ((Bᵀ * C * B)⁻¹ * Bᵀ * C)) b := by
  have hSi : Sg⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
  have h1 : (exKron (1 : Matrix ι ι ℝ) B)ᵀ * exKron Sg⁻¹ C * exKron (1 : Matrix ι ι ℝ) B =
      exKron Sg⁻¹ (Bᵀ * C * B) := by
    rw [ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have h2 : (exKron Sg⁻¹ (Bᵀ * C * B))⁻¹ = exKron Sg (Bᵀ * C * B)⁻¹ := by
    rw [← ex_kronS_eq, kronS_inv hSi hB,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]
    rfl
  rw [gmmCoef, h1, h2, ex_kron_transpose, transpose_one, ex_kron_mul, ex_kron_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)]

/-- Hayashi, Analytical Exercise 7(a), p. 314: when every equation has the same regressors
`zᵢ` and instruments `xᵢ`, 3SLS is numerically equation-by-equation 2SLS (when `Σ̂`, `S_xx` and
`S_xz'S_xx⁻¹S_xz` are nonsingular). -/
theorem exercise_4_7_a' {l : Type*} [Fintype l] [DecidableEq l] (y : ι → ℕ → Ω → ℝ)
    (zc : ℕ → Ω → EuclideanSpace ℝ l) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δhat : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat (ll := fun _ => l) y (fun _ => zc) δhat n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0)
    (hB : ((sxz xc zc n ω)ᵀ * (sxx xc n ω)⁻¹ * sxz xc zc n ω).det ≠ 0) (m : ι) (a : l) :
    tslsEst (ll := fun _ => l) y (fun _ => zc) xc δhat n ω ⟨m, a⟩ = tsls (y m) zc xc n ω a := by
  have hA : meSxz (kk := fun _ => k) (ll := fun _ => l) (fun _ => xc) (fun _ => zc) n ω =
      exKron (1 : Matrix ι ι ℝ) (sxz xc zc n ω) :=
    ex_blockDiag_const (sxz xc zc n ω)
  have hW : (tslsShat (ll := fun _ => l) y (fun _ => zc) xc δhat n ω)⁻¹ =
      exKron (meSigmaHat (ll := fun _ => l) y (fun _ => zc) δhat n ω)⁻¹ (sxx xc n ω)⁻¹ :=
    kronS_inv hS hxx
  rw [tslsEst, meEst, lgmmEst]
  simp only
  rw [hA, hW, exercise_4_7_a _ _ _ _ hS hB]
  change (exKron (1 : Matrix ι ι ℝ) _ *ᵥ _) ⟨m, a⟩ = _
  rw [ex_kron_mulVec, Finset.sum_eq_single m
    (fun j _ hj => by rw [Matrix.one_apply_ne' hj, zero_mul]) (by simp), Matrix.one_apply_eq,
    one_mul]
  rfl


/-- Hayashi, Analytical Exercise 7(b), p. 314: the instrument-selection matrix `B = (1, 0)'`
(`K = 2`, `L = 1`). -/
def exB7 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- A nonsingular, non-Kronecker factor `L = I + E/2`, `E` linking the first instrument of
equation 1 with the second instrument of equation 2. -/
noncomputable def exL7 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
  Matrix.of fun p q => (if p = q then 1 else 0) + (if p = ⟨0, 0⟩ ∧ q = ⟨1, 1⟩ then 1 / 2 else 0)

/-- `exL7` is injective. -/
theorem ex_L7_injective : Function.Injective exL7.mulVec := by
  intro u w h
  have h11 := congrFun h ⟨1, 1⟩
  have h00 := congrFun h ⟨0, 0⟩
  have h01 := congrFun h ⟨0, 1⟩
  have h10 := congrFun h ⟨1, 0⟩
  simp only [exL7, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
    Fin.sum_univ_two, Fin.isValue] at h11 h00 h01 h10
  norm_num at h11 h00 h01 h10
  funext ⟨m, a⟩
  fin_cases m <;> fin_cases a <;> simp <;> linarith

/-- Hayashi, Analytical Exercise 7(b), p. 314: without conditional homoskedasticity `Ŝ⁻¹` need not
be a Kronecker product, and then the efficient multiple-equation GMM estimator need not be
equation-by-equation 2SLS even with common regressors and instruments: with `S_xx = I₂`,
`S_xz = I₂ ⊗ (1, 0)'` and the positive definite `Ŵ = L'L`, the two differ at `s_xy = e₄`. -/
theorem exercise_4_7_b :
    (exL7ᵀ * exL7).PosDef ∧
    gmmCoef (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7) (exL7ᵀ * exL7)
        (WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 2 => if p = ⟨1, 1⟩ then 1 else 0) ≠
      mulVecE (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((exB7ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exB7)⁻¹ * exB7ᵀ *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 2 => if p = ⟨1, 1⟩ then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · have h := Matrix.PosDef.conjTranspose_mul_self exL7 ex_L7_injective
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · have hQ : (exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7)ᵀ * (exL7ᵀ * exL7) *
        exKron (1 : Matrix (Fin 2) (Fin 2) ℝ) exB7 = 1 := by
      ext ⟨m, a⟩ ⟨h, b⟩
      fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
        simp [exKron, exB7, exL7, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    have hB : exB7ᵀ * exB7 = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      simp [exB7, Matrix.mul_apply]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) => v ⟨0, 0⟩) h
    simp only [gmmCoef, hQ, hB, inv_one, Matrix.one_mul, Matrix.mul_one, mulVecE] at h0
    simp [exKron, exB7, exL7, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two] at h0

/-! ### Exercise 10: adding a just-identified equation -/

/-- Hayashi, Analytical Exercise 10, p. 316: for a nonsingular `2 × 2` `Σ` with `σ₁₁ ≠ 0`,
`σ²² ≠ 0` and `σ¹¹ − σ¹²σ²¹/σ²² = 1/σ₁₁` (`σᵐʰ` the entries of `Σ⁻¹`). -/
theorem exercise_4_10_sigma (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sg.det ≠ 0)
    (h11 : Sg 0 0 ≠ 0) :
    Sg⁻¹ 1 1 ≠ 0 ∧ Sg⁻¹ 0 0 - Sg⁻¹ 0 1 * Sg⁻¹ 1 0 / Sg⁻¹ 1 1 = 1 / Sg 0 0 := by
  rw [Matrix.det_fin_two] at hS
  have e : Sg⁻¹ = (Sg 0 0 * Sg 1 1 - Sg 0 1 * Sg 1 0)⁻¹ •
      !![Sg 1 1, -Sg 0 1; -Sg 1 0, Sg 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Ring.inverse_eq_inv']
  rw [e]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨mul_ne_zero (inv_ne_zero hS) h11, ?_⟩
  field_simp

/-- Hayashi, Analytical Exercise 10(b), p. 316: if `#zᵢ₂ = #xᵢ` (`E(xᵢzᵢ₂') = R` square and
nonsingular), `A₁₂A₂₂⁻¹A₂₁ = A₁₁`, where `Aₘₕ = E(zᵢₘxᵢ')E(xᵢxᵢ')⁻¹E(xᵢzᵢₕ')` with
`E(xᵢzᵢ₁') = Q` and `C = E(xᵢxᵢ')⁻¹`. -/
theorem exercise_4_10_A {k l₁ : Type*} [Fintype k] [DecidableEq k] (Q : Matrix k l₁ ℝ)
    (R C : Matrix k k ℝ)
    (hR : R.det ≠ 0) (hC : C.det ≠ 0) :
    Qᵀ * C * R * (Rᵀ * C * R)⁻¹ * (Rᵀ * C * Q) = Qᵀ * C * Q := by
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hR
  have hRt : IsUnit Rᵀ.det := by rw [det_transpose]; exact hRu
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hRu, Matrix.mul_nonsing_inv_cancel_left _ _ hCu,
    Matrix.nonsing_inv_mul_cancel_left _ _ hRt]

/-- Hayashi, Analytical Exercise 10(a), p. 315: under conditional homoskedasticity the 2SLS
asymptotic variance of the first equation, `(Σ_xz'(σ₁₁Σ_xx)⁻¹Σ_xz)⁻¹`, is `σ₁₁A₁₁⁻¹` with
`A₁₁ = Σ_xz'Σ_xx⁻¹Σ_xz`. -/
theorem exercise_4_10_a {k l₁ : Type*} [Fintype k] [DecidableEq k] [Fintype l₁] [DecidableEq l₁]
    (Q : Matrix k l₁ ℝ)
    (Sxx : Matrix k k ℝ) {s : ℝ} (hs : s ≠ 0) :
    (Qᵀ * (s • Sxx)⁻¹ * Q)⁻¹ = s • (Qᵀ * Sxx⁻¹ * Q)⁻¹ := by
  rw [homo_inv_smul hs, Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hs), inv_inv]

/-- Hayashi, Analytical Exercise 10(b), p. 316: adding a just-identified second equation does not
change the asymptotic variance of the first equation's 3SLS coefficients: the upper-left block of
the inverse of `[σᵐʰAₘₕ]` is `σ₁₁A₁₁⁻¹`, the 2SLS asymptotic variance of (a). -/
theorem exercise_4_10_b {k l₁ : Type*} [Fintype k] [DecidableEq k] [Fintype l₁] [DecidableEq l₁]
    (Q : Matrix k l₁ ℝ)
    (R C : Matrix k k ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.det ≠ 0) (hC : C.det ≠ 0)
    (hA : (Qᵀ * C * Q).det ≠ 0) (hS : Sg.det ≠ 0) (h11 : Sg 0 0 ≠ 0) :
    ((fromBlocks (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R)) (Sg⁻¹ 1 0 • (Rᵀ * C * Q))
      (Sg⁻¹ 1 1 • (Rᵀ * C * R)))⁻¹).toBlocks₁₁ = Sg 0 0 • (Qᵀ * C * Q)⁻¹ := by
  obtain ⟨h22, hσ⟩ := exercise_4_10_sigma Sg hS h11
  have hD : (Sg⁻¹ 1 1 • (Rᵀ * C * R)).det ≠ 0 := by
    rw [det_smul, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ h22) (mul_ne_zero (mul_ne_zero hR hC) hR)
  have hSchur : Sg⁻¹ 0 0 • (Qᵀ * C * Q) - Sg⁻¹ 0 1 • (Qᵀ * C * R) *
      (Sg⁻¹ 1 1 • (Rᵀ * C * R))⁻¹ * (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) = (1 / Sg 0 0) • (Qᵀ * C * Q) := by
    rw [homo_inv_smul h22]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [exercise_4_10_A Q R C hR hC, ← sub_smul, ← hσ]
    congr 1
    field_simp
  have hSd : ((1 / Sg 0 0) • (Qᵀ * C * Q)).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (one_div_ne_zero h11)) hA
  let i₂₂ : Invertible (Sg⁻¹ 1 1 • (Rᵀ * C * R)) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hD)
  let i₁ : Invertible (Sg⁻¹ 0 0 • (Qᵀ * C * Q) - Sg⁻¹ 0 1 • (Qᵀ * C * R) *
      ⅟(Sg⁻¹ 1 1 • (Rᵀ * C * R)) * (Sg⁻¹ 1 0 • (Rᵀ * C * Q))) :=
    invertibleOfIsUnitDet _ (by rw [invOf_eq_nonsing_inv, hSchur]; exact isUnit_iff_ne_zero.mpr hSd)
  let iF := fromBlocks₂₂Invertible (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R))
    (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) (Sg⁻¹ 1 1 • (Rᵀ * C * R))
  have f₂ := invOf_fromBlocks₂₂_eq (Sg⁻¹ 0 0 • (Qᵀ * C * Q)) (Sg⁻¹ 0 1 • (Qᵀ * C * R))
    (Sg⁻¹ 1 0 • (Rᵀ * C * Q)) (Sg⁻¹ 1 1 • (Rᵀ * C * R))
  simp only [invOf_eq_nonsing_inv] at f₂
  rw [f₂, toBlocks_fromBlocks₁₁, hSchur, homo_inv_smul (one_div_ne_zero h11), one_div, inv_inv]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions for §§4.5–4.6

Hayashi, *Econometrics* (2000), Questions for Review 4.5.1–4.5.4, 4.5.6, 4.5.8(a), 4.5.9, 4.6.2
and 4.6.3 (pp. 283–286, 294). (Questions 4.5.5, 4.5.7, 4.5.8(b), 4.5.10 are in `SUR`, 4.6.1 and
4.6.4–4.6.7 in `Beautify` and `PooledOLS`.)

* **4.5.1**: without conditional homoskedasticity the FIVE `Ŝ` (4.5.3) converges to the matrix
  with blocks `σₘₕE(xᵢₘxᵢₕ')` (`review_4_5_1_a`), which need not be `S`
  (`review_4_5_1_a'`: `E(xε) = 0` but `E(ε²x²) ≠ E(ε²)E(x²)`); under it, (4.3.2) is consistent
  for (4.5.2) (`review_4_5_1_b`).
* **4.5.2**: without conditional homoskedasticity FIVE is still consistent and asymptotically
  normal, with the sandwich variance at `plim Ŵ = [σₘₕE(xᵢₘxᵢₕ')]⁻¹` (`review_4_5_2`).
* **4.5.3**: if every equation is just identified, FIVE and equation-by-equation 2SLS are
  numerically the same (both are IV) (`review_4_5_3`).
* **4.5.4**: if `σₘₕ = 0` for `m ≠ h`, FIVE and equation-by-equation 2SLS are asymptotically
  equivalent (`review_4_5_4`).
* **4.5.6**: SUR depends on the instruments only through the regressors, so adding variables to
  `xᵢ` leaves it unchanged (`review_4_5_6`); Sargan's degrees of freedom grow (`prop_4_5_df`).
* **4.5.8(a)**: without conditional homoskedasticity SUR is consistent and asymptotically normal
  (`review_4_5_8_a`).
* **4.5.9**: with only `E(zᵢₘεᵢₘ) = 0`, the efficient GMM estimator is equation-by-equation OLS
  (`review_4_5_9_b`), and SUR need not be consistent: its probability limit is shifted by
  `(A'WA)⁻¹A'W·E(gᵢ)` (`review_4_5_9_a`), nonzero in an example (`review_4_5_9_c`).
* **4.6.2**: the sampling error of random effects (`review_4_6_2_a`) and an example in which the
  limit of the sampling error is not zero (`review_4_6_2_b`).
* **4.6.3**: efficient GMM from `E(zᵢₘεᵢₘ) = 0`, pooled OLS and random effects differ
  (`review_4_6_3`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Questions 4.5.1–4.5.2: FIVE without conditional homoskedasticity -/

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
omit [Fintype ι] in
/-- Hayashi, Review Question 4.5.1, p. 283: without conditional homoskedasticity, the FIVE
estimate (4.5.3) converges to the matrix with `(m, h)` block `σₘₕE(xᵢₘxᵢₕ')` (Assumptions 4.1–4.3,
finite second moments of `zᵢₘ`, `εᵢₘ` and `xᵢₘ`, consistent `δ̂ₘ`); it is consistent for `S` only
if this matrix is `S`, which is what conditional homoskedasticity (4.5.1) delivers. -/
theorem review_4_5_1_a [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ m, kk m, Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fiveShat y z x δhat) (homoS (meSigma P y z δ) (meSigmaXX P x)) := by
  intro p q
  have hσ := prop_4_1 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he2 hδ p.1 q.1
  have hxm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.2 p.2 * (w q.1).2.2 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.snd)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.snd))
  have hx := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hxm (hxx p q)
  exact cmt_plim_mul hσ hx

/-- Hayashi, Review Question 4.5.1, p. 283 ("No"): the limit in `review_4_5_1_a` need not be `S`.
For the law putting mass `1/4` on each of `(x, ε) = (1, ±1), (2, ±2)`, `E(xε) = 0` (even
`E(ε | x) = 0`) but `E(ε²x²) = 17/2 ≠ 25/4 = E(ε²)E(x²)`: with one equation and one instrument,
`S = E(ε²x²)` differs from `σE(x²)`. -/
theorem review_4_5_1_a' :
    ∃ (μ : Measure (Fin 4)) (X E : Fin 4 → ℝ), IsProbabilityMeasure μ ∧
      ∫ i, X i * E i ∂μ = 0 ∧ ∫ i, E i ^ 2 * X i ^ 2 ∂μ ≠ (∫ i, E i ^ 2 ∂μ) * ∫ i, X i ^ 2 ∂μ := by
  have hint : ∀ f : Fin 4 → ℝ, ∫ i, f i ∂((4 : ENNReal)⁻¹ • Measure.count) =
      (1 / 4) * (f 0 + f 1 + f 2 + f 3) := by
    intro f
    rw [integral_smul_measure, integral_count, Fin.sum_univ_four, smul_eq_mul]
    norm_num
  refine ⟨(4 : ENNReal)⁻¹ • Measure.count, ![1, 1, 2, 2], ![1, -1, 2, -2], ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [Fintype.card_fin, ENat.card_eq_coe_fintype_card]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [hint]
    norm_num
  · rw [hint, hint, hint]
    norm_num

omit [(m : ι) → DecidableEq (ll m)] in
/-- Hayashi, Review Question 4.5.1, p. 283 ("Yes"): under conditional homoskedasticity (and
Assumption 4.6, consistent `δ̂ₘ`), the `Ŝ` of (4.3.2) is consistent for (4.5.2), the matrix with
blocks `σₘₕE(xᵢₘxᵢₕ')`. -/
theorem review_4_5_1_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) (h47 : Assumption47 P y z x δ σ)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (meShat y z x δhat) (homoS σ (meSigmaXX P x)) := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  have e : meSmat P y z x δ = homoS σ (meSigmaXX P x) := by
    ext p q
    rw [eq_4_5_1 h.meas_x h5.g_sq h47]
    rfl
  rwa [e] at hS

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)]
  [(m : ι) → DecidableEq (ll m)] in
/-- `homoS Σ E(xx')` is symmetric. -/
theorem review_homoS_transpose (P : Measure Ω) (y : ι → ℕ → Ω → ℝ)
    (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (δ : (m : ι) → EuclideanSpace ℝ (ll m)) :
    (homoS (meSigma P y z δ) (meSigmaXX P x))ᵀ = homoS (meSigma P y z δ) (meSigmaXX P x) := by
  ext p q
  simp only [Matrix.transpose_apply, homoS, meSigma, meSigmaXX, Matrix.of_apply]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  · exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, Review Question 4.5.2, p. 283: without conditional homoskedasticity FIVE is still a
multiple-equation GMM estimator, with `Ŵ = Ŝ⁻¹ →p [σₘₕE(xᵢₘxᵢₕ')]⁻¹` (`review_4_5_1_a`), so it is
consistent and asymptotically normal with the sandwich asymptotic variance; it is efficient only
if this limit is `S⁻¹`, which can fail (`review_4_5_1_a'`). -/
theorem review_4_5_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hz2 : ∀ m, MemLp (z m 0) 2 P) (he2 : ∀ m, MemLp (olsErr (y m) (z m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ m, kk m, Integrable (fun ω => x p.1 0 ω p.2 * x q.1 0 ω q.2) P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)} (hδm : ∀ m n, Measurable (δhat m n))
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m))
    (hH : (homoS (meSigma P y z δ) (meSigmaXX P x)).det ≠ 0)
    (hQ : ((meSigmaXZ P x z)ᵀ * (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ *
      meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (fiveEst y z x δhat) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fiveEst y z x δhat n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich (meSigmaXZ P x z)
        (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ (meSmat P y z x δ))) := by
  have hW := cmt_plimMat_inv (review_4_5_1_a h hz2 he2 hxx hδ) hH
  have hWt : ((homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹)ᵀ =
      (homoS (meSigma P y z δ) (meSigmaXX P x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, review_homoS_transpose]
  exact ⟨mgmm_consistent h h4 h5 hW hQ, mgmm_normal h h4 h5
    (fun n => setup_measurable_inv.comp (five_measurable_Shat h.meas_y h.meas_z h.meas_x hδm n))
    hW hWt hQ⟩

/-! ### Questions 4.5.3–4.5.4: FIVE and equation-by-equation 2SLS -/

omit [∀ m, DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, Review Question 4.5.3, p. 285: if every equation is just identified (`Kₘ = Lₘ`,
`S_xz,m` nonsingular), FIVE and equation-by-equation 2SLS are numerically the same: both are the
equation-by-equation IV estimator `S_xz,m⁻¹s_xy,m`. -/
theorem review_4_5_3 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (hA : ∀ m, (sxz (x m) (z m) n ω).det ≠ 0) (hS : (fiveShat y z x δhat n ω).det ≠ 0)
    (hxx : ∀ m, (sxx (x m) n ω).det ≠ 0) :
    fiveEst y z x δhat n ω = WithLp.toLp 2 (fun p => tsls (y p.1) (z p.1) (x p.1) n ω p.2) ∧
    ∀ p : Σ m, kk m, fiveEst y z x δhat n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2 := by
  have h := prop_4_3_a y z x (fun n ω => (fiveShat y z x δhat n ω)⁻¹)
    (fun m n ω => (sxx (x m) n ω)⁻¹) n ω hA
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hS)).ne_zero
    (fun m => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hxx m))).ne_zero)
  exact ⟨h.2.2, h.2.1⟩

/-- Hayashi, Review Question 4.5.4, p. 285: if the errors are orthogonal to each other
(`σₘₕ = 0` for `m ≠ h`), FIVE and equation-by-equation 2SLS are asymptotically equivalent:
`√n(δ̂_2SLS − δ̂_FIVE) →p 0` (Proposition 4.3(b) with conditional homoskedasticity: the equations
are unrelated, (4.4.3), and 2SLS is efficient single-equation GMM). -/
theorem review_4_5_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    {σ : Matrix ι ι ℝ} (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z)
    (h5 : Assumption45 P y z x δ) (h47 : Assumption47 P y z x δ σ)
    (hσ : ∀ m h, m ≠ h → σ m h = 0) (hz2 : ∀ m, MemLp (z m 0) 2 P)
    {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) •
      (WithLp.toLp 2 (fun p : Σ m, ll m => tsls (y p.1) (z p.1) (x p.1) n ω p.2) -
        fiveEst y z x δhat n ω))
      atTop 0 := by
  have hblock : ∀ m, partBlock (meSmat P y z x δ) m m = σ m m • sigmaXX P (x m) := by
    intro m
    ext a b
    simp only [partBlock, Matrix.smul_apply, smul_eq_mul]
    rw [eq_4_5_1 h.meas_x h5.g_sq h47]
    rfl
  have hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0 := by
    intro m h' hmh
    ext a b
    simp only [partBlock, Matrix.zero_apply]
    rw [eq_4_5_1 h.meas_x h5.g_sq h47, hσ m h' hmh, zero_mul]
  have hpos := fun m => (homo_sigmaXX_posDef h.meas_x h5 h47 m)
  have hσne : ∀ m, IsEmpty (kk m) ∨ σ m m ≠ 0 := fun m => by
    by_cases hk : IsEmpty (kk m)
    · exact Or.inl hk
    · obtain ⟨a⟩ := not_isEmpty_iff.1 hk
      exact Or.inr (homo_sigma_pos h.meas_x h5 h47 m a).ne'
  have hc : ∀ c : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) :=
    fun c ε hε => by simp [not_le.2 hε]
  have hWm : ∀ m, PlimMat P (fun n ω => (σ m m • sxx (x m) n ω)⁻¹)
      (partBlock (meSmat P y z x δ) m m)⁻¹ := by
    intro m
    have hsxx := homo3_plim_sxx (me_eq_gmmAssumptions h h4 m) (homo_x_memLp h.meas_x h5 h47 m)
    have hsm : PlimMat P (fun n ω => σ m m • sxx (x m) n ω) (σ m m • sigmaXX P (x m)) :=
      fun a b => cmt_plim_mul (hc (σ m m)) (hsxx a b)
    rw [hblock]
    refine cmt_plimMat_inv hsm ?_
    rcases hσne m with hk | hne
    · rw [Matrix.det_isEmpty]
      exact one_ne_zero
    · rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hne) (hpos m).det_pos.ne'
  have hb := prop_4_3_b h h4 h5 hunrel hWm (prop_4_4_a h h5 h47 hz2 hδ)
  have e : ∀ n ω, meEbe y z x (fun m n ω => (σ m m • sxx (x m) n ω)⁻¹) n ω =
      WithLp.toLp 2 (fun p : Σ m, ll m => tsls (y p.1) (z p.1) (x p.1) n ω p.2) := by
    intro n ω
    simp only [meEbe]
    congr 1
    funext p
    rcases hσne p.1 with hk | hne
    · have e1 : (σ p.1 p.1 • sxx (x p.1) n ω)⁻¹ = (sxx (x p.1) n ω)⁻¹ := by
        ext a
        exact (hk.false a).elim
      simp only [gmmEst, tsls, e1]
    · simp only [tsls, gmmEst, homo_inv_smul hne, homo3_gmmCoef_smul _ _ (inv_ne_zero hne)]
  simp only [e] at hb
  exact hb

/-! ### Question 4.5.6: SUR does not depend on the extra instruments -/


variable {k : Type*} [Fintype k] [DecidableEq k]

omit mΩ in
/-- The SUR estimator through the regressors only: by (4.5.12)–(4.5.14′), its normal equations
are `[σ̂ᵐʰS_{zₘzₕ}]δ̂ = (∑ₕ σ̂ᵐʰs_{zₘyₕ})ₘ`, which do not involve `xᵢ`. -/
theorem review_sur_formula (y : ι → ℕ → Ω → ℝ) (D : (m : ι) → Matrix k (ll m) ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) :
    (surEst y D xc n ω).ofLp =
      (Matrix.of fun (p q : Σ m, ll m) =>
        (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ p.1 q.1 *
          sxz (surZ D xc p.1) (surZ D xc q.1) n ω p.2 q.2)⁻¹ *ᵥ
      (fun p : Σ m, ll m => ∑ h, (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω)⁻¹ p.1 h *
        sxy (y h) (surZ D xc p.1) n ω p.2) := by
  have h12 := eq_4_5_12 y (surZ D xc) xc (surFirst y (surZ D xc)) n ω hS hxx
  rw [surEst, tslsEst, meEst, lgmmEst]
  simp only [gmmCoef, mulVecE]
  rw [← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 2
  · ext ⟨m, a⟩ ⟨h, b⟩
    have e := congrFun (congrFun (h12 m h).1 a) b
    simp only [partBlock, Matrix.smul_apply, smul_eq_mul] at e
    rw [Matrix.of_apply, ← Matrix.mul_assoc, e,
      show tslsAhat (surZ D xc) xc n ω m h = _ from eq_4_5_13' xc D n ω hxx m h]
    rfl
  · funext ⟨m, a⟩
    have e := congrFun (h12 m m).2 a
    simp only [partVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [Matrix.mulVec_mulVec, e]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show tslsChat y (surZ D xc) xc n ω m h = _ from eq_4_5_14' y xc D n ω hxx m h]
    rfl

omit mΩ in
/-- Hayashi, Review Question 4.5.6, p. 285: adding variables (such as `MEDᵢ`) to the common
instruments `xᵢ` while keeping the regressors `zᵢₘ` does not change the SUR estimator: `xᵢ`
"disappears" from (4.5.13′), (4.5.14′). (Sargan's statistic changes: its degrees of freedom
`Σₘ(K − Lₘ)` grow, `prop_4_5_df`.) -/
theorem review_4_5_6 {k' : Type*} [Fintype k'] [DecidableEq k'] (y : ι → ℕ → Ω → ℝ)
    (D : (m : ι) → Matrix k (ll m) ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (D' : (m : ι) → Matrix k' (ll m) ℝ) (xc' : ℕ → Ω → EuclideanSpace ℝ k')
    (hz : surZ D xc = surZ D' xc') (n : ℕ) (ω : Ω)
    (hS : (meSigmaHat y (surZ D xc) (surFirst y (surZ D xc)) n ω).det ≠ 0)
    (hxx : (sxx xc n ω).det ≠ 0) (hxx' : (sxx xc' n ω).det ≠ 0) :
    surEst y D xc n ω = surEst y D' xc' n ω := by
  have h1 := review_sur_formula y D xc n ω hS hxx
  have hS' := hS
  rw [hz] at hS' h1
  have h2 := review_sur_formula y D' xc' n ω hS' hxx'
  ext p
  exact congrFun (h1.trans h2.symm) p

/-! ### Question 4.5.8(a): SUR without conditional homoskedasticity -/

/-- Hayashi, Review Question 4.5.8(a), p. 285: without conditional homoskedasticity SUR (FIVE
with common instruments, `sur_eq_five`) is still consistent and asymptotically normal, with the
sandwich variance at `plim Ŵ = (Σ ⊗ E(xᵢxᵢ'))⁻¹` (given a consistent first step); it is efficient
only if `S = Σ ⊗ E(xᵢxᵢ')`. -/
theorem review_4_5_8_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {D : (m : ι) → Matrix k (ll m) ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (h4 : Assumption44 (kk := fun _ => k) P (fun _ => xc) (surZ D xc))
    (h5 : Assumption45 (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ)
    (hz2 : ∀ m, MemLp (surZ D xc m 0) 2 P)
    (he2 : ∀ m, MemLp (olsErr (y m) (surZ D xc m) (δ m) 0) 2 P)
    (hxx : ∀ p q : Σ _ : ι, k, Integrable (fun ω => xc 0 ω p.2 * xc 0 ω q.2) P)
    (hδ : ∀ m, TendstoInMeasure P (surFirst y (surZ D xc) m) atTop (fun _ => δ m))
    (hH : (homoS (meSigma P y (surZ D xc) δ) (meSigmaXX (kk := fun _ => k) P
      (fun _ => xc))).det ≠ 0)
    (hQ : ((meSigmaXZ P (fun _ => xc) (surZ D xc))ᵀ * (homoS (meSigma P y (surZ D xc) δ)
      (meSigmaXX (kk := fun _ => k) P (fun _ => xc)))⁻¹ *
        meSigmaXZ P (fun _ => xc) (surZ D xc)).det ≠ 0) :
    TendstoInMeasure P (surEst y D xc) atTop (fun _ => meStack δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (surEst y D xc n ω - meStack δ))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich
        (meSigmaXZ P (fun _ => xc) (surZ D xc)) (homoS (meSigma P y (surZ D xc) δ)
          (meSigmaXX (kk := fun _ => k) P (fun _ => xc)))⁻¹
        (meSmat (kk := fun _ => k) P y (surZ D xc) (fun _ => xc) δ))) := by
  rw [sur_eq_five]
  exact review_4_5_2 h h4 h5 hz2 he2 hxx (sur_measurable_first h.meas_y h.meas_z) hδ hH hQ


/-! ### Question 4.5.9: the role of the cross orthogonalities -/

omit [∀ m, DecidableEq (ll m)] in
omit mΩ in
/-- Hayashi, Review Question 4.5.9, p. 285 ("It is OLS"): if the only orthogonality conditions are
`E(zᵢₘεᵢₘ) = 0`, each equation is just identified with `xᵢₘ = zᵢₘ`, so every multiple-equation
GMM estimator, in particular the efficient one under conditional homoskedasticity, is
equation-by-equation OLS `S_zz,m⁻¹s_zy,m`. -/
theorem review_4_5_9_b (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ) (n : ℕ) (ω : Ω)
    (hzz : ∀ m, (sxz (z m) (z m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (p : Σ m, kk m) :
    meEst y z z W n ω p = mulVecE (sxz (z p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (z p.1) n ω) p.2 :=
  (prop_4_3_a y z z W (fun _ _ _ => 1) n ω hzz hW fun _ => by simp).2.1 p

/-- The population moments of the example of `review_4_5_9_c`: `E(xᵢzᵢₘ')` with `xᵢ = (zᵢ₁, zᵢ₂)`,
`E(zᵢₘzᵢₕ) = δₘₕ`. -/
def rqA9 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = p.1 then 1 else 0

/-- Hayashi, Review Question 4.5.9, p. 285 ("Not necessarily"): with `E(zᵢₘεᵢₘ) = 0` but the
cross moment `E(zᵢ₁εᵢ₂) = 1`, the SUR moments `E(xᵢεᵢₘ)` are `g₀ ≠ 0`, and with
`Σ⁻¹ = [2 1; 1 2]` the probability limit of SUR is `δ + (A'WA)⁻¹A'Wg₀` (`lgmm_bias`) whose first
entry is `δ₁ + 1/2`: SUR is inconsistent. -/
theorem review_4_5_9_c :
    let g₀ : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2) :=
      WithLp.toLp 2 fun p => if p = ⟨1, 0⟩ then 1 else 0
    let W₀ := exKron !![(2 : ℝ), 1; 1, 2] (1 : Matrix (Fin 2) (Fin 2) ℝ)
    g₀ ⟨0, 0⟩ = 0 ∧ g₀ ⟨1, 1⟩ = 0 ∧
      mulVecE ((rqA9ᵀ * W₀ * rqA9)⁻¹ * rqA9ᵀ * W₀) g₀ ⟨0, 0⟩ = 1 / 2 := by
  intro g₀ W₀
  have hQ : rqA9ᵀ * W₀ * rqA9 = (2 : ℝ) • 1 := by
    ext ⟨m, a⟩ ⟨h, b⟩
    fin_cases m <;> fin_cases a <;> fin_cases h <;> fin_cases b <;>
      simp [W₀, rqA9, exKron, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  refine ⟨by simp [g₀], by simp [g₀], ?_⟩
  rw [hQ, homo_inv_smul two_ne_zero, inv_one]
  simp [mulVecE, g₀, W₀, rqA9, exKron, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_sigma, Fin.sum_univ_two]

/-! ### Questions 4.6.2–4.6.3 -/

omit mΩ in
/-- Hayashi, Review Question 4.6.2, p. 294 (the hint): the sampling error of the random-effects
estimator, `δ̂_RE − δ = [∑ₘ∑ₕ σ̂ᵐʰS_{zₘzₕ}]⁻¹∑ₘ∑ₕ σ̂ᵐʰ(1/n)Σᵢ zᵢₘεᵢₕ`. It vanishes in the limit
only if the cross moments `E(zᵢₘεᵢₕ)` (`m ≠ h`) are zero or offset (`review_4_6_2_b`). -/
theorem review_4_6_2_a {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (Sh : ℕ → Ω → Matrix ι ι ℝ) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω)
    (hS : (Sh n ω).det ≠ 0) (hxx : (sxx xc n ω).det ≠ 0)
    (hQ : (∑ m, ∑ h, (Sh n ω)⁻¹ m h • sxz (surZ (ll := fun _ => l) D xc m)
      (surZ (ll := fun _ => l) D xc h) n ω).det ≠ 0) :
    reEst y D xc Sh n ω - δ = mulVecE (∑ m, ∑ h, (Sh n ω)⁻¹ m h •
      sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω)⁻¹
      (∑ m, ∑ h, (Sh n ω)⁻¹ m h • gbarG (y h) (surZ (ll := fun _ => l) D xc h)
        (surZ (ll := fun _ => l) D xc m) δ n ω) := by
  set z := surZ (ll := fun _ => l) D xc
  set A := (Sh n ω)⁻¹
  set Q := ∑ m, ∑ h, A m h • sxz (z m) (z h) n ω
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have e1 : WithLp.toLp 2 (∑ m, ∑ h, A m h • (sxy (y h) (z m) n ω).ofLp) =
      mulVecE Q δ + ∑ m, ∑ h, A m h • gbarG (y h) (z h) (z m) δ n ω := by
    have e : ∀ m h, sxy (y h) (z m) n ω =
        mulVecE (sxz (z m) (z h) n ω) δ + gbarG (y h) (z h) (z m) δ n ω :=
      fun m h => eq_3_4_9 _ _ _ _ _ _
    ext p
    simp only [e, smul_add, Finset.sum_add_distrib, PiLp.add_apply, WithLp.ofLp_add,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVecE, Q, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    symm
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => Finset.sum_comm)
  rw [reEst_eq y D xc Sh n ω hS hxx]
  change mulVecE Q⁻¹ (WithLp.toLp 2 (∑ m, ∑ h, A m h • (sxy (y h) (z m) n ω).ofLp)) - δ = _
  rw [e1]
  ext p
  simp only [mulVecE, PiLp.sub_apply, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hQu, Matrix.one_mulVec, Pi.add_apply]
  ring

/-- Hayashi, Review Question 4.6.2, p. 294 ("Not necessarily"): with `L = 1`, `M = 2`,
`Σ⁻¹ = [2 1; 1 2]`, `E(zᵢₘzᵢₕ) = δₘₕ` and `E(zᵢₘεᵢₕ)` zero except the cross moment
`E(zᵢ₁εᵢ₂) = 1`, the limit `[∑σᵐʰE(zᵢₘzᵢₕ)]⁻¹∑σᵐʰE(zᵢₘεᵢₕ)` of the sampling error is `1/4 ≠ 0`
although every `E(zᵢₘεᵢₘ) = 0`. -/
theorem review_4_6_2_b :
    let Si : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Ezε : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    (∀ m, Ezε m m = 0) ∧
      (∑ m, ∑ h, Si m h * (1 : Matrix (Fin 2) (Fin 2) ℝ) m h)⁻¹ *
        (∑ m, ∑ h, Si m h * Ezε m h) = 1 / 4 := by
  intro Si Ezε
  refine ⟨fun m => by fin_cases m <;> simp [Ezε], ?_⟩
  simp [Si, Ezε, Fin.sum_univ_two, Matrix.one_apply]
  norm_num

/-- `diag(1, 2)⁻¹ = diag(1, 1/2)`. -/
theorem rq_inv_diag : (Matrix.diagonal ![(1 : ℝ), 2])⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

/-- `[1 1/2; 1/2 2]⁻¹ = [8/7 −2/7; −2/7 4/7]`. -/
theorem rq_inv_sigma : (!![(1 : ℝ), 1 / 2; 1 / 2, 2])⁻¹ = !![8 / 7, -2 / 7; -2 / 7, 4 / 7] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hayashi, Review Question 4.6.3, p. 294 ("No", "No"): the efficient GMM estimator exploiting
only `E(zᵢₘεᵢₘ) = 0` (`xᵢₘ = zᵢₘ`, `Ŝ` with blocks `σ̂ₘₕS_{zₘzₕ}`) is neither pooled OLS nor
random effects. With `L = 1`, `M = 2`, `S_{zₘzₕ} = δₘₕ`, `Σ̂ = [1 1/2; 1/2 2]`
(so `Ŝ = diag(1, 2)`), `s_{z₁y₁} = 1`,
`s_{z₂y₂} = 0`, `s_{z₁y₂} = 2`, `s_{z₂y₁} = 0`: efficient GMM `= 2/3`, pooled
OLS `= 1/2` and random effects (4.6.8) `= 1/3`. -/
theorem review_4_6_3 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Szy : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 0]
    let Si := (!![(1 : ℝ), 1 / 2; 1 / 2, 2])⁻¹
    gmmCoef A (Matrix.diagonal ![(1 : ℝ), 2])⁻¹ b 0 = 2 / 3 ∧ gmmCoef A 1 b 0 = 1 / 2 ∧
      (∑ m, ∑ h, Si m h * (1 : Matrix (Fin 2) (Fin 2) ℝ) m h)⁻¹ *
        (∑ m, ∑ h, Si m h * Szy m h) = 1 / 3 := by
  intro A b Szy Si
  have h1 : Aᵀ * Matrix.diagonal ![(1 : ℝ), 1 / 2] * A = (3 / 2 : ℝ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have h2 : Aᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [rq_inv_diag, gmmCoef, h1, homo_inv_smul (by norm_num), inv_one]
    simp [mulVecE, A, b, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal]
  · rw [gmmCoef, h2, homo_inv_smul two_ne_zero, inv_one]
    simp [mulVecE, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Si, rq_inv_sigma]
    simp [Szy, Fin.sum_univ_two, Matrix.one_apply]
    norm_num

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises 3, 4, 5, 8 and 9

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, pp. 310–315.

* **Exercise 3** (GLS interpretation of SUR and RE): the stronger assumptions imply the weaker
  (`exercise_4_3_a`); with `Σ` known, SUR and RE are Chapter 1's GLS estimator with error
  variance `Σ ⊗ Iₙ` (`exercise_4_3_c_ii`, `exercise_4_3_d_ii`), unbiased with variance
  `[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` (`exercise_4_3_c_iii`), and `n·Var` is `[σᵐʰS_{zₘzₕ}]⁻¹`
  (`exercise_4_3_c_iv`), whose probability limit is `Avar(δ̂_SUR)` (`exercise_4_3_c_iv'`).
* **Exercise 4** (standard errors): `(S_xz'Ŝ⁻¹S_xz)⁻¹` is consistent (`exercise_4_4_a`),
  equation-by-equation `Avar̂` (∗) is consistent (`exercise_4_4_b`), (∗) is the `(m, m)` block of
  (∗∗) (`exercise_4_4_c`), the multiple-equation standard errors are no larger
  (`exercise_4_4_d`), and for FIVE/2SLS `Ŝₘₘ = σ̂ₘₘS_xx,m` (`exercise_4_4_f`).
* **Exercise 5** (cross-equation restrictions): the LW69 equation alone is not identified
  (`exercise_4_5_a`), the system can be (`exercise_4_5_b`), but not if `IQ` and `MED` are
  uncorrelated (`exercise_4_5_c`).
* **Exercise 9** (omitted regressor in SUR): `y = X̄β + β₃d + ε` (`exercise_4_9_a`), the SUR
  estimator (`exercise_4_9_b`), `β̂_SUR = β + β₃a + b` with the moment forms of `a`, `b`
  (`exercise_4_9_c`), `plim b = 0` (`exercise_4_9_d_b`) and `plim a ≠ 0` in general
  (`exercise_4_9_d_a`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Exercise 4: standard errors -/

/-- Hayashi, Analytical Exercise 4(a), p. 312: under Assumptions 4.1–4.6 with consistent `δ̂ₘ`,
`(S_xz'Ŝ⁻¹S_xz)⁻¹` with `Ŝ` of (4.3.2) is consistent for `Avar(δ̂(Ŝ⁻¹))` (4.3.3). -/
theorem exercise_4_4_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) :
    PlimMat P (fun n ω => ((meSxz x z n ω)ᵀ * (meShat y z x δhat n ω)⁻¹ * meSxz x z n ω)⁻¹)
      ((meSigmaXZ P x z)ᵀ * (meSmat P y z x δ)⁻¹ * meSigmaXZ P x z)⁻¹ :=
  (eq_4_3_4 h h4 h5 (prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq
    hδ)).2

/-- Hayashi, Analytical Exercise 4(b), p. 312: the estimate (∗)
`(S_xz,m'Ŵₘₘ S_xz,m)⁻¹` with `Ŵₘₘ = Ŝₘₘ⁻¹` (the `(m, m)` block of (4.3.2)) is consistent for
`Avar(δ̃ₘ) = (Σ_xz,m'Sₘₘ⁻¹Σ_xz,m)⁻¹`, the asymptotic variance of efficient single-equation GMM. -/
theorem exercise_4_4_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (h46 : Assumption46 P z x) {δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    (hδ : ∀ m, TendstoInMeasure P (δhat m) atTop (fun _ => δ m)) (m : ι) :
    PlimMat P (fun n ω => ((sxz (x m) (z m) n ω)ᵀ * (partBlock (meShat y z x δhat n ω) m m)⁻¹ *
        sxz (x m) (z m) n ω)⁻¹)
      ((sigmaXZ P (x m) (z m))ᵀ * (partBlock (meSmat P y z x δ) m m)⁻¹ *
        sigmaXZ P (x m) (z m))⁻¹ := by
  have hS := prop_4_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic h46 h5.g_sq hδ
  have hSm : PlimMat P (fun n ω => partBlock (meShat y z x δhat n ω) m m)
      (partBlock (meSmat P y z x δ) m m) := fun a b => hS ⟨m, a⟩ ⟨m, b⟩
  have hA := gset_plim_sxz (me_eq_gmmAssumptions h h4 m)
  have hpd := me_partBlock_posDef (me_smat_posDef h5) m
  have hAt : PlimMat P (fun n ω => (sxz (x m) (z m) n ω)ᵀ) (sigmaXZ P (x m) (z m))ᵀ :=
    fun i j => hA j i
  have hprod := cmt_plimMat_mul (cmt_plimMat_mul hAt (cmt_plimMat_inv hSm hpd.det_pos.ne')) hA
  exact cmt_plimMat_inv hprod (gasy_QW_posDef hpd.inv (h4 m)).det_pos.ne'

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 4(c), p. 312: with block-diagonal `S_xz` and `Ŵ`, the `(m, m)`
block of (∗∗) `(S_xz'ŴS_xz)⁻¹S_xz'ŴŜŴS_xz(S_xz'ŴS_xz)⁻¹` is
`(S_xz,m'ŴₘₘS_xz,m)⁻¹S_xz,m'ŴₘₘŜₘₘŴₘₘS_xz,m(S_xz,m'ŴₘₘS_xz,m)⁻¹`; with `Ŵₘₘ = Ŝₘₘ⁻¹` it is (∗). -/
theorem exercise_4_4_c (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (Wm : (m : ι) → Matrix (kk m) (kk m) ℝ) (S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (hQ : ∀ m, ((A m)ᵀ * Wm m * A m).det ≠ 0) (m : ι) :
    partBlock (sandwich (blockDiagonal' A) (blockDiagonal' Wm) S) m m =
      sandwich (A m) (Wm m) (partBlock S m m) := by
  have hT : (blockDiagonal' A)ᵀ = blockDiagonal' fun m => (A m)ᵀ := blockDiagonal'_transpose A
  have hQb : (blockDiagonal' A)ᵀ * blockDiagonal' Wm * blockDiagonal' A =
      blockDiagonal' fun m => (A m)ᵀ * Wm m * A m := by
    rw [hT, blockDiagonal'_mul, blockDiagonal'_mul]
  rw [sandwich, hQb, part_blockDiagonal_inv _ hQ, hT]
  have e : blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹) *
      (blockDiagonal' (fun m => (A m)ᵀ) * blockDiagonal' Wm * S * blockDiagonal' Wm *
        blockDiagonal' A) * blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹) =
      blockDiagonal' (fun m => ((A m)ᵀ * Wm m * A m)⁻¹ * (A m)ᵀ * Wm m) * S *
        blockDiagonal' (fun m => Wm m * A m * ((A m)ᵀ * Wm m * A m)⁻¹) := by
    simp only [blockDiagonal'_mul, Matrix.mul_assoc]
  rw [e, part_block_diag_mul_diag, sandwich]
  simp only [Matrix.mul_assoc]

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 4(d), p. 312: if the same residuals give `Ŵₘₘ = Ŝₘₘ⁻¹` and `Ŝ`
(positive definite), then for every coefficient the multiple-equation standard error
`√([(S_xz'Ŝ⁻¹S_xz)⁻¹]ⱼⱼ/n)` is no larger than the equation-by-equation one `√((∗)ⱼⱼ/n)`. The
result is algebraic, so it holds whether or not the model is correctly specified (Exercise
4(e)), and for any positive definite `Ŝ` such as FIVE's (Exercise 4(f), `exercise_4_4_f`). -/
theorem exercise_4_4_d [∀ m, DecidableEq (kk m)] (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (hA : ∀ m, (A m).rank = Fintype.card (ll m)) {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hS : S.PosDef) (m : ι) (j : ll m) (n : ℕ) :
    ((blockDiagonal' A)ᵀ * S⁻¹ * blockDiagonal' A)⁻¹ ⟨m, j⟩ ⟨m, j⟩ ≤
      ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j ∧
    √(((blockDiagonal' A)ᵀ * S⁻¹ * blockDiagonal' A)⁻¹ ⟨m, j⟩ ⟨m, j⟩ / n) ≤
      √(((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j / n) := by
  have hpd : ∀ m, (partBlock S m m).PosDef := me_partBlock_posDef hS
  have hQpd : ∀ m, ((A m)ᵀ * (partBlock S m m)⁻¹ * A m).PosDef :=
    fun m => gasy_QW_posDef (hpd m).inv (hA m)
  have hQ : ∀ m, ((A m)ᵀ * (partBlock S m m)⁻¹ * A m).det ≠ 0 := fun m => (hQpd m).det_pos.ne'
  have hrank : (blockDiagonal' A).rank = Fintype.card (Σ m, ll m) := (me_rank_iff A).2 hA
  have hWt : (blockDiagonal' fun m => (partBlock S m m)⁻¹)ᵀ =
      blockDiagonal' fun m => (partBlock S m m)⁻¹ := by
    rw [blockDiagonal'_transpose]
    congr 1
    funext m
    rw [Matrix.transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial,
      (hpd m).isHermitian.eq]
  have hQb : (blockDiagonal' A)ᵀ * (blockDiagonal' fun m => (partBlock S m m)⁻¹) *
      blockDiagonal' A = blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m := by
    rw [blockDiagonal'_transpose, blockDiagonal'_mul, blockDiagonal'_mul]
  have hQd : ((blockDiagonal' A)ᵀ * (blockDiagonal' fun m => (partBlock S m m)⁻¹) *
      blockDiagonal' A).det ≠ 0 := by
    rw [hQb]
    have hinv := part_blockDiagonal_inv _ hQ
    have hone : (blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m) *
        (blockDiagonal' fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ = 1 := by
      rw [hinv, ← blockDiagonal'_mul]
      have : (fun m => (A m)ᵀ * (partBlock S m m)⁻¹ * A m *
          ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹) = 1 := by
        funext m
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hQ m))
      rw [this, blockDiagonal'_one]
    exact (Matrix.isUnit_det_of_right_inverse hone).ne_zero
  have hpsd := (prop_3_5 _ hrank hS).1 _ hWt hQd
  have hdiag := hpsd.diag_nonneg (i := ⟨m, j⟩)
  have hblock : sandwich (blockDiagonal' A) (blockDiagonal' fun m => (partBlock S m m)⁻¹) S
      ⟨m, j⟩ ⟨m, j⟩ = ((A m)ᵀ * (partBlock S m m)⁻¹ * A m)⁻¹ j j := by
    have e := congrFun (congrFun (exercise_4_4_c A _ S hQ m) j) j
    simp only [partBlock] at e
    rw [e, gEff_sandwich_inv _ (hpd m).det_pos.ne' (hQ m)]
  rw [Matrix.sub_apply, hblock, sub_nonneg] at hdiag
  exact ⟨hdiag, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdiag (Nat.cast_nonneg n))⟩

omit [∀ m, DecidableEq (kk m)] [∀ m, DecidableEq (ll m)] in
omit mΩ [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] in
/-- Hayashi, Analytical Exercise 4(f), p. 313: for FIVE the `(m, m)` block of `Ŝ` (4.5.3) is
`σ̂ₘₘS_xx,m`, whose inverse is the 2SLS weight (up to the scalar `σ̂ₘₘ`), so (a)–(d) apply to FIVE
and equation-by-equation 2SLS. -/
theorem exercise_4_4_f (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (δhat : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)) (n : ℕ) (ω : Ω) (m : ι) :
    partBlock (fiveShat y z x δhat n ω) m m = meSigmaHat y z δhat n ω m m • sxx (x m) n ω := by
  ext a b
  simp only [partBlock, fiveShat, homoS, meSxx, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    setup_sxx_apply]

/-! ### Exercise 5: identification with cross-equation restrictions -/

/-- Hayashi, Analytical Exercise 5(a), p. 313: the `LW69` equation in isolation has `K = 2`
instruments `(1, MED)` and `L = 3` regressors `(1, S69, IQ)`, so the order condition fails:
no `2 × 3` matrix `E(xᵢzᵢ')` has full column rank. -/
theorem exercise_4_5_a (A : Matrix (Fin 2) (Fin 3) ℝ) : A.rank ≠ Fintype.card (Fin 3) := by
  have h := Matrix.rank_le_card_height A
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- The `4 × 3` matrix of cross moments of Exercise 5(b): rows `E(1·(1, S69, IQ))`,
`E(MED·(1, S69, IQ))`, `E(1·(1, S80, IQ))`, `E(MED·(1, S80, IQ))`. -/
def exM5 (iq med s69 s80 ms69 ms80 miq : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, s69, iq; med, ms69, miq; 1, s80, iq; med, ms80, miq]

/-- Hayashi, Analytical Exercise 5(b), p. 313: the four orthogonality conditions are the linear
system `E(gᵢ) = σ_xy − Σ_xzβ` with `Σ_xz = exM5` (4 equations in the 3 unknowns), and the rank
condition is `rank Σ_xz = 3`. It can hold although neither equation is identified alone (here
`E(S69) = 0`, `E(S80) = 1`, `E(IQ) = E(MED) = 0`, `E(MED·S69) = E(MED·S80) = 0`,
`E(MED·IQ) = 1`). -/
theorem exercise_4_5_b : (exM5 0 0 0 1 0 0 1).rank = Fintype.card (Fin 3) := by
  rw [loewner_rank_eq_card_iff_injective]
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  have h2 := congrFun huv 2
  simp [exM5, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- Hayashi, Analytical Exercise 5(c), p. 313: if `IQ` and `MED` are uncorrelated,
`E(MED·IQ) = E(MED)E(IQ)`, the `IQ` column of `Σ_xz` is `E(IQ)` times the constant column, so the
rank condition fails and the system is not identified. -/
theorem exercise_4_5_c (iq med s69 s80 ms69 ms80 miq : ℝ) (hcov : miq = med * iq) :
    (exM5 iq med s69 s80 ms69 ms80 miq).rank ≠ Fintype.card (Fin 3) := by
  rw [Ne, loewner_rank_eq_card_iff_injective]
  intro hinj
  have h : exM5 iq med s69 s80 ms69 ms80 miq *ᵥ ![iq, 0, -1] =
      exM5 iq med s69 s80 ms69 ms80 miq *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    fin_cases i <;> simp [exM5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcov]
  have := congrFun (hinj h) 2
  simp at this

/-! ### Exercise 9: an omitted regressor in SUR -/


variable {n : ℕ}

/-- Hayashi, Analytical Exercise 9, p. 314: `X̄ = [x₁ 0; 0 x₂]` (`2n × 2`). -/
def exXbar (x₁ x₂ : Fin n → ℝ) : Matrix (Σ _ : Fin 2, Fin n) (Fin 2) ℝ :=
  Matrix.of fun p j => if p.1 = j then ![x₁, x₂] p.1 p.2 else 0

/-- Hayashi, Analytical Exercise 9, p. 315: `d = (0', x₃')'`. -/
def exD9 (x₃ : Fin n → ℝ) : (Σ _ : Fin 2, Fin n) → ℝ := fun p => if p.1 = 1 then x₃ p.2 else 0

/-- Hayashi, Analytical Exercise 9(a), p. 315: the system `yᵢ₁ = β₁xᵢ₁ + εᵢ₁`,
`yᵢ₂ = β₂xᵢ₂ + β₃xᵢ₃ + εᵢ₂` is `y = X̄β + β₃d + ε`. -/
theorem exercise_4_9_a (x₁ x₂ x₃ e₁ e₂ : Fin n → ℝ) (β : Fin 2 → ℝ) (β₃ : ℝ) :
    (fun p : Σ _ : Fin 2, Fin n => ![fun i => β 0 * x₁ i + e₁ i,
        fun i => β 1 * x₂ i + β₃ * x₃ i + e₂ i] p.1 p.2) =
      exXbar x₁ x₂ *ᵥ β + β₃ • exD9 x₃ + fun p => ![e₁, e₂] p.1 p.2 := by
  funext ⟨m, i⟩
  fin_cases m <;> simp [exXbar, exD9, Matrix.mulVec, dotProduct] <;> ring

/-- Hayashi, Analytical Exercise 9(b), p. 315: with `Σ` known, SUR omitting `xᵢ₃` is GLS on
`y = X̄β + error` with `Var = Σ ⊗ Iₙ`: `β̂_SUR = [X̄'(Σ⁻¹ ⊗ Iₙ)X̄]⁻¹X̄'(Σ⁻¹ ⊗ Iₙ)y`. -/
theorem exercise_4_9_b (x₁ x₂ : Fin n → ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sg.det ≠ 0)
    (y : (Σ _ : Fin 2, Fin n) → ℝ) :
    glsCoef (exXbar x₁ x₂) (kronS Sg 1) y =
      ((exXbar x₁ x₂)ᵀ * kronS Sg⁻¹ 1 * exXbar x₁ x₂)⁻¹ *ᵥ
        (((exXbar x₁ x₂)ᵀ * kronS Sg⁻¹ 1) *ᵥ y) := by
  rw [glsCoef, kronS_inv hS (by simp), inv_one]

/-- Hayashi, Analytical Exercise 9(c), p. 315: `β̂_SUR = β + β₃a + b` with `a = Gd`, `b = Gε`,
`G = [X̄'(Σ⁻¹ ⊗ Iₙ)X̄]⁻¹X̄'(Σ⁻¹ ⊗ Iₙ)`, and in moment form `X̄'(Σ⁻¹ ⊗ Iₙ)X̄ = [σᵐʰΣᵢxᵢₘxᵢₕ]`,
`X̄'(Σ⁻¹ ⊗ Iₙ)d = (σ¹²Σᵢxᵢ₁xᵢ₃, σ²²Σᵢxᵢ₂xᵢ₃)` (the factors `1/n` of the book cancel). -/
theorem exercise_4_9_c (x₁ x₂ x₃ : Fin n → ℝ) (Sg : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ((exXbar x₁ x₂)ᵀ * (kronS Sg 1)⁻¹ * exXbar x₁ x₂).det ≠ 0) (β : Fin 2 → ℝ) (β₃ : ℝ)
    (e : (Σ _ : Fin 2, Fin n) → ℝ) :
    glsCoef (exXbar x₁ x₂) (kronS Sg 1) (exXbar x₁ x₂ *ᵥ β + β₃ • exD9 x₃ + e) =
      β + β₃ • glsCoef (exXbar x₁ x₂) (kronS Sg 1) (exD9 x₃) +
        glsCoef (exXbar x₁ x₂) (kronS Sg 1) e ∧
    (exXbar x₁ x₂)ᵀ * exKron Sg⁻¹ 1 * exXbar x₁ x₂ =
      Matrix.of (fun j l => Sg⁻¹ j l * ∑ i, ![x₁, x₂] j i * ![x₁, x₂] l i) ∧
    ((exXbar x₁ x₂)ᵀ * exKron Sg⁻¹ 1) *ᵥ exD9 x₃ =
      ![Sg⁻¹ 0 1 * ∑ i, x₁ i * x₃ i, Sg⁻¹ 1 1 * ∑ i, x₂ i * x₃ i] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [glsCoef, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mulVec]
  · ext j l
    fin_cases j <;> fin_cases l <;>
      simp [exXbar, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply,
        Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  · funext j
    fin_cases j <;>
      simp [exXbar, exD9, exKron, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sigma,
        Matrix.one_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]


/-- Hayashi, Analytical Exercise 9(d), p. 315: `plim b = 0`: if the moment matrix
`Qₙ = [σᵐʰ(1/n)Σᵢxᵢₘxᵢₕ] →p Q` (nonsingular) and `vₙ = X̄'(Σ⁻¹ ⊗ Iₙ)ε/n →p 0` (the SUR
orthogonality conditions), then `b = Qₙ⁻¹vₙ →p 0`. -/
theorem exercise_4_9_d_b {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    {Q : ℕ → Ω → Matrix k k ℝ} {Q₀ : Matrix k k ℝ} (hQ : PlimMat P Q Q₀) (hQ₀ : Q₀.det ≠ 0)
    {v : ℕ → Ω → Matrix k Unit ℝ} (hv : PlimMat P v 0) :
    PlimMat P (fun n ω => (Q n ω)⁻¹ * v n ω) 0 := by
  have h := cmt_plimMat_mulVec (cmt_plimMat_inv hQ hQ₀) hv
  rwa [Matrix.mul_zero] at h

/-- Hayashi, Analytical Exercise 9(d), p. 315 ("Is plim a = 0? No"): with `E(xᵢ₁xᵢ₂) =
E(xᵢ₂xᵢ₃) = 0`, `plim a = Q⁻¹c` has first entry `σ¹²E(xᵢ₁xᵢ₃)/(σ¹¹E(xᵢ₁²))`, nonzero whenever
`σ¹² ≠ 0` and `E(xᵢ₁xᵢ₃) ≠ 0`: omitting `xᵢ₃` from the second equation makes SUR inconsistent for
`β₁`. -/
theorem exercise_4_9_d_a (s11 s12 s22 q11 q22 q13 : ℝ) (h11 : s11 ≠ 0) (h22 : s22 ≠ 0)
    (hq1 : q11 ≠ 0) (hq2 : q22 ≠ 0) :
    ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 =
      s12 * q13 / (s11 * q11) ∧
    (s12 ≠ 0 → q13 ≠ 0 →
      ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 ≠ 0) := by
  have e : ((Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ *ᵥ ![s12 * q13, 0]) 0 =
      s12 * q13 / (s11 * q11) := by
    have hinv : (Matrix.diagonal ![s11 * q11, s22 * q22])⁻¹ =
        Matrix.diagonal ![(s11 * q11)⁻¹, (s22 * q22)⁻¹] := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> field_simp
    rw [hinv]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_mul_inv]
    ring
  refine ⟨e, fun h1 h2 => ?_⟩
  rw [e]
  exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h11 hq1)

/-! ### Exercise 3: the GLS interpretation of SUR and random effects -/

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(a), p. 310: the strengthened orthogonality condition
`E(εᵢₘ | zᵢ) = 0` implies `E(zᵢₖεᵢₘ) = 0` for every `zᵢₖ` measurable with respect to the
conditioning σ-field (and `zᵢₖεᵢₘ` integrable); an i.i.d. sequence is ergodic stationary
(`erg_randomSample`). -/
theorem exercise_4_3_a {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {z e : Ω → ℝ} (hz : StronglyMeasurable[m] z) (he : Integrable e P)
    (hze : Integrable (z * e) P) (hce : P[e | m] =ᵐ[P] 0) : ∫ ω, z ω * e ω ∂P = 0 := by
  have h1 : ∫ ω, (z * e) ω ∂P = ∫ ω, (P[z * e | m]) ω ∂P := (integral_condExp hm).symm
  have h2 : P[z * e | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hz hze he, hce] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  rw [show (fun ω => z ω * e ω) = z * e from rfl, h1, integral_congr_ae h2]
  simp

omit [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(c)(i), p. 311: for fixed `Z` the error variance `Σ ⊗ Iₙ` is
positive definite when `Σ` is (the GLS assumption (1.6.1) with `σ² = 1`, `V = Σ ⊗ Iₙ`), and `Z`
has full column rank when each `Zₘ` does (Assumption 1.3). -/
theorem exercise_4_3_c_i [DecidableEq ι] {n : ℕ} {Sg : Matrix ι ι ℝ} (hS : Sg.PosDef)
    (Zm : (m : ι) → Matrix (Fin n) (ll m) ℝ) (hZ : ∀ m, ((Zm m)ᵀ * Zm m).det ≠ 0) :
    (kronS Sg (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      ((blockDiagonal' Zm)ᵀ * blockDiagonal' Zm).det ≠ 0 := by
  refine ⟨kronS_posDef hS Matrix.PosDef.one, ?_⟩
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
  have hone : (blockDiagonal' fun m => (Zm m)ᵀ * Zm m) *
      (blockDiagonal' fun m => ((Zm m)ᵀ * Zm m)⁻¹) = 1 := by
    rw [← blockDiagonal'_mul]
    have : (fun m => (Zm m)ᵀ * Zm m * ((Zm m)ᵀ * Zm m)⁻¹) = 1 := by
      funext m
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hZ m))
    rw [this, blockDiagonal'_one]
  exact (Matrix.isUnit_det_of_right_inverse hone).ne_zero

omit [Fintype ι] in
/-- Hayashi, Analytical Exercise 3(c)(ii), p. 311 (and 3(d)(ii)): with `Σ` known, the SUR (and
random-effects) formula `[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ⁻¹ ⊗ Iₙ)y` of Exercise 2(b) (2(d)) is Chapter 1's
GLS estimator with `V = Σ ⊗ Iₙ`, for any stacked `Z`. -/
theorem exercise_4_3_c_ii [Fintype ι] {nn q : Type*} [Fintype nn] [DecidableEq nn] [Fintype q]
    [DecidableEq q] (Z : Matrix (Σ _ : ι, nn) q ℝ) (Sg : Matrix ι ι ℝ) (hS : Sg.det ≠ 0)
    (yv : (Σ _ : ι, nn) → ℝ) :
    glsCoef Z (kronS Sg 1) yv = (Zᵀ * kronS Sg⁻¹ 1 * Z)⁻¹ *ᵥ ((Zᵀ * kronS Sg⁻¹ 1) *ᵥ yv) := by
  rw [glsCoef, kronS_inv hS (by simp), inv_one]

omit [Fintype ι] in
/-- Hayashi, Analytical Exercise 3(c)(iii)–(iv), p. 311 (and 3(d)(iii)): treating `Z` as fixed
with `E(ε) = 0` and `Var(ε) = Σ ⊗ Iₙ` (Chapter 1's `ErrorMoments`), GLS is unbiased and
`Var(δ̂) = [Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` (Proposition 1.7(a), (b)). -/
theorem exercise_4_3_c_iii [Fintype ι] {nn q : Type*} [Fintype nn] [DecidableEq nn]
    [Fintype q] [DecidableEq q] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Matrix (Σ _ : ι, nn) q ℝ) {Sg : Matrix ι ι ℝ} (hS : Sg.det ≠ 0)
    (hZ : (Zᵀ * kronS Sg⁻¹ 1 * Z).det ≠ 0) (δ : q → ℝ) {ε : Ω → (Σ _ : ι, nn) → ℝ}
    (hε : ErrorMoments (Σ _ : ι, nn) P ε 1 (kronS Sg 1)) :
    meanVec P (fun ω => glsCoef Z (kronS Sg 1) (Z *ᵥ δ + ε ω)) = δ ∧
      varMat P (fun ω => glsCoef Z (kronS Sg 1) (Z *ᵥ δ + ε ω)) =
        (Zᵀ * kronS Sg⁻¹ 1 * Z)⁻¹ := by
  have hinv : (kronS Sg (1 : Matrix nn nn ℝ))⁻¹ = kronS Sg⁻¹ 1 := by
    rw [kronS_inv hS (by simp), inv_one]
  have hXV : (Zᵀ * (kronS Sg 1)⁻¹ * Z).det ≠ 0 := by rwa [hinv]
  refine ⟨prop_1_7_a Z hXV δ (fun i => (hε.memLp i).integrable one_le_two) hε.mean_zero, ?_⟩
  rw [prop_1_7_b Z hXV δ hε, one_smul, hinv]

/-- The error law `N(0, I)` satisfies `ErrorMoments` with `V = Σ ⊗ Iₙ` for `Σ = I₂`, `n = 2`: an
instance of the hypothesis of `exercise_4_3_c_iii`. -/
theorem exercise_4_3_instance :
    ErrorMoments (Σ _ : Fin 2, Fin 2)
      (multivariateGaussian 0
        ((1 : ℝ) ^ 2 • (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)))
      (fun ω => WithLp.ofLp ω) 1 (kronS (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
  have h := cr_errorMoments (n := Σ _ : Fin 2, Fin 2) one_pos HasLaw.id
  rwa [kronS_one, show ((1 : ℝ) ^ 2) = 1 by norm_num] at *

omit mΩ in
/-- Hayashi, Analytical Exercise 3(c)(iv), p. 311: `n·Var(δ̂_SUR | Z) = n[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` is the
inverse of the matrix with `(m, h)` block `σᵐʰS_{zₘzₕ}` (the hint: `Zₘ'Zₕ = Σᵢzᵢₘzᵢₕ'`). -/
theorem exercise_4_3_c_iv {n : ℕ} (hn : n ≠ 0) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (A : Matrix ι ι ℝ) (ω : Ω) :
    (n : ℝ) • ((exZ z n ω)ᵀ * kronS A 1 * exZ z n ω)⁻¹ =
      (Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2)⁻¹ := by
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have key : (exZ z n ω)ᵀ * kronS A 1 * exZ z n ω =
      (n : ℝ) • Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2 := by
    ext ⟨m, a⟩ ⟨h, b⟩
    rw [Matrix.mul_assoc, ex_kronS_eq, exZ, ex_kron_blockDiag, blockDiagonal'_transpose]
    simp only [Matrix.one_mul]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single m (fun j _ hj => Finset.sum_eq_zero fun i _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]) (by simp)]
    simp only [blockDiagonal'_apply_eq, Matrix.transpose_apply]
    have e := congrFun (congrFun (ex_XtZ (z m) (z h) n ω) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [mul_left_comm, ← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, homo_inv_smul hc, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit [∀ m, DecidableEq (kk m)] in
/-- Hayashi, Analytical Exercise 3(c)(iv), p. 311: under Assumptions 4.1–4.3 with
`E(zᵢₘzᵢₕ')` finite, `plim n·Var(δ̂_SUR | Z) = [σᵐʰE(zᵢₘzᵢₕ')]⁻¹`, which is `Avar(δ̂_SUR)`
((4.5.15) with (4.5.16′), `eq_4_5_16'`). -/
theorem exercise_4_3_c_iv' {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ)
    (hzz : ∀ p q : Σ m, ll m, Integrable (fun ω => z p.1 0 ω p.2 * z q.1 0 ω q.2) P)
    (A : Matrix ι ι ℝ)
    (hA : (Matrix.of fun p q : Σ m, ll m =>
      A p.1 q.1 * ∫ ω, z p.1 0 ω p.2 * z q.1 0 ω q.2 ∂P).det ≠ 0) :
    PlimMat P (fun n ω => (Matrix.of fun p q : Σ m, ll m =>
        A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2)⁻¹)
      (Matrix.of fun p q : Σ m, ll m => A p.1 q.1 * ∫ ω, z p.1 0 ω p.2 * z q.1 0 ω q.2 ∂P)⁻¹ := by
  refine cmt_plimMat_inv (fun p q => ?_) hA
  have hc : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => A p.1 q.1) atTop (fun _ => A p.1 q.1) :=
    fun ε hε => by simp [not_le.2 hε]
  have hzm : Measurable fun w : (m : ι) → ℝ × EuclideanSpace ℝ (ll m) ×
      EuclideanSpace ℝ (kk m) => (w p.1).2.1 p.2 * (w q.1).2.1 q.2 :=
    ((covstat_measurable_coord p.2).comp ((measurable_pi_apply p.1).snd.fst)).mul
      ((covstat_measurable_coord q.2).comp ((measurable_pi_apply q.1).snd.fst))
  have hz := me_ergmean h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hzm (hzz p q)
  have e : (fun (n : ℕ) ω => (Matrix.of fun p q : Σ m, ll m =>
      A p.1 q.1 * sxz (z p.1) (z q.1) n ω p.2 q.2) p q) = fun (n : ℕ) ω => A p.1 q.1 *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z p.1 t ω p.2 * z q.1 t ω q.2) := by
    funext n ω
    rw [Matrix.of_apply, gset_sxz_apply]
  rw [e]
  exact cmt_plim_mul hc hz

omit mΩ [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 3(d)(iv), p. 312: for random effects, `n·Var(δ̂_RE | Z) =
n[Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹ = (∑ₘ∑ₕ σᵐʰS_{zₘzₕ})⁻¹` (the hint), whose limit is `Avar(δ̂_RE)` (4.6.9). -/
theorem exercise_4_3_d_iv {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ} (hn : n ≠ 0)
    (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (A : Matrix ι ι ℝ) (ω : Ω) :
    (n : ℝ) • ((exZc z n ω)ᵀ * exKron A 1 * exZc z n ω)⁻¹ =
      (∑ m, ∑ h, A m h • sxz (z m) (z h) n ω)⁻¹ := by
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have key : (exZc z n ω)ᵀ * exKron A 1 * exZc z n ω =
      (n : ℝ) • ∑ m, ∑ h, A m h • sxz (z m) (z h) n ω := by
    rw [ex_Zc_quad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ex_XtZ, smul_comm]
  rw [key, homo_inv_smul hc, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Hayashi.MultipleEquationGMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercise 3(b): SUR with an i.i.d. sample

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, Analytical Exercise 3(b), pp. 310–311.

The SUR model is specialised by `E(εᵢₘ | zᵢ₁, …, zᵢₘ) = 0` and by the i.i.d. sampling of
`{yᵢ₁, …, yᵢₘ, zᵢ₁, …, zᵢₘ}`; with conditional homoskedasticity (Assumption 4.7 with
`xᵢ` the union of the `zᵢₘ`), `E(εᵢₘεᵢₕ | zᵢ) = σₘₕ`. The exercise asks for
`E(ε | Z) = 0` and `E(εε' | Z) = Σ ⊗ Iₙ` for the stacked `Mn`-vector `ε` (rows ordered by
equation, then observation, as in Analytical Exercise 1). Conditioning on `Z` is conditioning on
`σ(z₁, …, zₙ)`, and only the independence of the observations is used. The proof is F3's
conditional independence lemma (`cei_sample_errors_vec`); the `(m, h)` block of the conclusion
is `σₘₕIₙ` in the form of the chapter's `kronS Σ 1` (`exercise_4_3_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- **Hayashi, Analytical Exercise 3(b)** (p. 311): in the SUR model with independent
observations `Dᵢ = (yᵢ₁, …, yᵢₘ, zᵢ)`, `zᵢ` a function of `Dᵢ`, errors `εᵢₘ` functions of `Dᵢ`
with `E(εᵢₘ | zᵢ) = 0` and `E(εᵢₘεᵢₕ | zᵢ) = σₘₕ`, the stacked error satisfies
`E(ε | Z) = 0` and `E(εε' | Z) = Σ ⊗ Iₙ`: entry `((m, i), (h, j))` is `σₘₕ` if `i = j` and `0`
otherwise. -/
theorem exercise_4_3_b {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {D : Fin n → Ω → γ} {z : Fin n → Ω → β} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D P) (hzD : ∀ i, mβ.comap (z i) ≤ mγ.comap (D i))
    {ε : ι → Fin n → Ω → ℝ} (hε : ∀ m i, StronglyMeasurable[mγ.comap (D i)] (ε m i))
    (hεi : ∀ m i, Integrable (ε m i) P) (hε2 : ∀ m h i, Integrable (ε m i * ε h i) P)
    (Sg : Matrix ι ι ℝ) (hmean : ∀ m i, P[ε m i | mβ.comap (z i)] =ᵐ[P] 0)
    (hhom : ∀ m h i, P[ε m i * ε h i | mβ.comap (z i)] =ᵐ[P] fun _ => Sg m h) :
    (∀ p : Σ _ : ι, Fin n, P[ε p.1 p.2 | ⨆ i, mβ.comap (z i)] =ᵐ[P] 0) ∧
    ∀ p q : Σ _ : ι, Fin n, P[ε p.1 p.2 * ε q.1 q.2 | ⨆ i, mβ.comap (z i)] =ᵐ[P]
      fun _ => kronS Sg 1 p q := by
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors_vec (ε := fun i m => ε m i) hD hind hzD
    (fun i m => hε m i) (fun i m => hεi m i) (fun i m h => hε2 m h i) (fun i m => hmean m i)
  refine ⟨fun p => h1 p.2 p.1, ?_⟩
  rintro ⟨m, i⟩ ⟨h, j⟩
  by_cases hij : i = j
  · subst hij
    refine ((h3 i m h).trans (hhom m h i)).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [kronS]
  · refine (h2 i j m h hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [kronS, Matrix.one_apply_ne hij]

end Hayashi.MultipleEquationGMM

set_option linter.style.longLine false
#print axioms Hayashi.MultipleEquationGMM.LinGMM
#print axioms Hayashi.MultipleEquationGMM.LinGMM.mk
#print axioms Hayashi.MultipleEquationGMM.LinGMM.meas_A
#print axioms Hayashi.MultipleEquationGMM.LinGMM.meas_g
#print axioms Hayashi.MultipleEquationGMM.LinGMM.sampling
#print axioms Hayashi.MultipleEquationGMM.LinGMM.plim_A
#print axioms Hayashi.MultipleEquationGMM.LinGMM.plim_g
#print axioms Hayashi.MultipleEquationGMM.LinGMM.clt
#print axioms Hayashi.MultipleEquationGMM.LinGMM.S_posDef
#print axioms Hayashi.MultipleEquationGMM.LinGMM.rank
#print axioms Hayashi.MultipleEquationGMM.lgmmEst
#print axioms Hayashi.MultipleEquationGMM.lgmmJ
#print axioms Hayashi.MultipleEquationGMM.lgmmN
#print axioms Hayashi.MultipleEquationGMM.lgmm_measurable_b
#print axioms Hayashi.MultipleEquationGMM.lgmm_measurable_est
#print axioms Hayashi.MultipleEquationGMM.lgmm_measurable_transpose
#print axioms Hayashi.MultipleEquationGMM.lgmm_measurable_sandwich
#print axioms Hayashi.MultipleEquationGMM.lgmm_measurable_effAvar
#print axioms Hayashi.MultipleEquationGMM.lgmm_consistent
#print axioms Hayashi.MultipleEquationGMM.lgmm_normal
#print axioms Hayashi.MultipleEquationGMM.lgmm_avar
#print axioms Hayashi.MultipleEquationGMM.lgmm_equiv
#print axioms Hayashi.MultipleEquationGMM.lgmm_t
#print axioms Hayashi.MultipleEquationGMM.lgmm_wald
#print axioms Hayashi.MultipleEquationGMM.lgmm_wald_nl
#print axioms Hayashi.MultipleEquationGMM.lgmm_S_transpose
#print axioms Hayashi.MultipleEquationGMM.lgmm_G_posDef
#print axioms Hayashi.MultipleEquationGMM.lgmm_eff
#print axioms Hayashi.MultipleEquationGMM.lgmm_eff_avar
#print axioms Hayashi.MultipleEquationGMM.lgmm_eff_t
#print axioms Hayashi.MultipleEquationGMM.lgmm_eff_wald
#print axioms Hayashi.MultipleEquationGMM.lgmm_J_eq
#print axioms Hayashi.MultipleEquationGMM.lgmm_J_approx
#print axioms Hayashi.MultipleEquationGMM.lgmm_jtest_two
#print axioms Hayashi.MultipleEquationGMM.lgmm_jtest
#print axioms Hayashi.MultipleEquationGMM.lgmm_sub
#print axioms Hayashi.MultipleEquationGMM.lgmmC
#print axioms Hayashi.MultipleEquationGMM.lgmm_ctest
#print axioms Hayashi.MultipleEquationGMM.lgmmLR
#print axioms Hayashi.MultipleEquationGMM.lgmm_lr_eq_wald
#print axioms Hayashi.MultipleEquationGMM.lgmm_lr_sub_wald
#print axioms Hayashi.MultipleEquationGMM.lgmm_lr
#print axioms Hayashi.MultipleEquationGMM.lgmm_bias
#print axioms Hayashi.MultipleEquationGMM.meW
#print axioms Hayashi.MultipleEquationGMM.meGmap
#print axioms Hayashi.MultipleEquationGMM.meG
#print axioms Hayashi.MultipleEquationGMM.meStack
#print axioms Hayashi.MultipleEquationGMM.meSigmaXY
#print axioms Hayashi.MultipleEquationGMM.meSigmaXZ
#print axioms Hayashi.MultipleEquationGMM.meSmat
#print axioms Hayashi.MultipleEquationGMM.meSxy
#print axioms Hayashi.MultipleEquationGMM.meSxz
#print axioms Hayashi.MultipleEquationGMM.meGbar
#print axioms Hayashi.MultipleEquationGMM.meEst
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.mk
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.meas_y
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.meas_z
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.meas_x
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.stationary
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.ergodic
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.xz_int
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.g_int
#print axioms Hayashi.MultipleEquationGMM.MEAssumptions.orthogonality
#print axioms Hayashi.MultipleEquationGMM.Assumption44
#print axioms Hayashi.MultipleEquationGMM.Assumption45
#print axioms Hayashi.MultipleEquationGMM.Assumption45.mk
#print axioms Hayashi.MultipleEquationGMM.Assumption45.mds
#print axioms Hayashi.MultipleEquationGMM.Assumption45.g_sq
#print axioms Hayashi.MultipleEquationGMM.Assumption45.S_nonsing
#print axioms Hayashi.MultipleEquationGMM.Assumption46
#print axioms Hayashi.MultipleEquationGMM.Assumption47
#print axioms Hayashi.MultipleEquationGMM.me_G_apply
#print axioms Hayashi.MultipleEquationGMM.me_gbar_apply
#print axioms Hayashi.MultipleEquationGMM.me_blockDiag_mulVecE
#print axioms Hayashi.MultipleEquationGMM.me_sxz_mulVecE
#print axioms Hayashi.MultipleEquationGMM.eq_4_1_8
#print axioms Hayashi.MultipleEquationGMM.me_blockDiag_injective_iff
#print axioms Hayashi.MultipleEquationGMM.me_rank_iff
#print axioms Hayashi.MultipleEquationGMM.me_sigma_eq
#print axioms Hayashi.MultipleEquationGMM.eq_4_1_10
#print axioms Hayashi.MultipleEquationGMM.eq_4_1_11
#print axioms Hayashi.MultipleEquationGMM.eq_4_2_2
#print axioms Hayashi.MultipleEquationGMM.eq_4_2_5
#print axioms Hayashi.MultipleEquationGMM.eq_4_2_4
#print axioms Hayashi.MultipleEquationGMM.eq_4_2_6
#print axioms Hayashi.MultipleEquationGMM.me_measurable_W
#print axioms Hayashi.MultipleEquationGMM.me_measurable_Gmap
#print axioms Hayashi.MultipleEquationGMM.me_measurable_G
#print axioms Hayashi.MultipleEquationGMM.me_erg_eq
#print axioms Hayashi.MultipleEquationGMM.me_erg_G
#print axioms Hayashi.MultipleEquationGMM.me_integral_G
#print axioms Hayashi.MultipleEquationGMM.me_plim_sxz
#print axioms Hayashi.MultipleEquationGMM.me_plim_gbar
#print axioms Hayashi.MultipleEquationGMM.me_clt
#print axioms Hayashi.MultipleEquationGMM.me_smat_posDef
#print axioms Hayashi.MultipleEquationGMM.me_measurable_gbar
#print axioms Hayashi.MultipleEquationGMM.me_measurable_sxz
#print axioms Hayashi.MultipleEquationGMM.me_linGMM
#print axioms Hayashi.MultipleEquationGMM.me_eq_gmmAssumptions
#print axioms Hayashi.MultipleEquationGMM.ccSigmaXZ
#print axioms Hayashi.MultipleEquationGMM.ccSxz
#print axioms Hayashi.MultipleEquationGMM.ccEst
#print axioms Hayashi.MultipleEquationGMM.Assumption44'
#print axioms Hayashi.MultipleEquationGMM.cc_eq_4_6_3
#print axioms Hayashi.MultipleEquationGMM.cc_eq_4_6_5
#print axioms Hayashi.MultipleEquationGMM.cc_plim_sxz
#print axioms Hayashi.MultipleEquationGMM.cc_linGMM
#print axioms Hayashi.MultipleEquationGMM.mgmm_consistent
#print axioms Hayashi.MultipleEquationGMM.mgmm_normal
#print axioms Hayashi.MultipleEquationGMM.mgmm_avar
#print axioms Hayashi.MultipleEquationGMM.mgmm_t
#print axioms Hayashi.MultipleEquationGMM.mgmm_wald
#print axioms Hayashi.MultipleEquationGMM.mgmm_wald_nl
#print axioms Hayashi.MultipleEquationGMM.mgmm_prop_3_5
#print axioms Hayashi.MultipleEquationGMM.eq_4_3_3
#print axioms Hayashi.MultipleEquationGMM.eq_4_3_4
#print axioms Hayashi.MultipleEquationGMM.mgmm_df
#print axioms Hayashi.MultipleEquationGMM.mgmm_jtest
#print axioms Hayashi.MultipleEquationGMM.mgmm_ctest
#print axioms Hayashi.MultipleEquationGMM.mgmm_lr
#print axioms Hayashi.MultipleEquationGMM.me_sum_swap
#print axioms Hayashi.MultipleEquationGMM.me_resid_algebra
#print axioms Hayashi.MultipleEquationGMM.me_ergmean
#print axioms Hayashi.MultipleEquationGMM.me_inner_eq_sum
#print axioms Hayashi.MultipleEquationGMM.me_resid_cross
#print axioms Hayashi.MultipleEquationGMM.prop_4_1
#print axioms Hayashi.MultipleEquationGMM.meShat
#print axioms Hayashi.MultipleEquationGMM.prop_4_2
#print axioms Hayashi.MultipleEquationGMM.me_measurable_Shat
#print axioms Hayashi.MultipleEquationGMM.mgmm_two_step
#print axioms Hayashi.MultipleEquationGMM.meBlock
#print axioms Hayashi.MultipleEquationGMM.meEbe
#print axioms Hayashi.MultipleEquationGMM.me_M_blockDiag
#print axioms Hayashi.MultipleEquationGMM.me_gmmCoef_blockDiag
#print axioms Hayashi.MultipleEquationGMM.eq_4_4_1
#print axioms Hayashi.MultipleEquationGMM.review_4_4_1
#print axioms Hayashi.MultipleEquationGMM.me_blockDiag_det_ne_zero
#print axioms Hayashi.MultipleEquationGMM.prop_4_3_a
#print axioms Hayashi.MultipleEquationGMM.me_plim_blockDiag
#print axioms Hayashi.MultipleEquationGMM.me_partBlock_posDef
#print axioms Hayashi.MultipleEquationGMM.eq_4_4_3
#print axioms Hayashi.MultipleEquationGMM.eq_4_4_4_equiv
#print axioms Hayashi.MultipleEquationGMM.me_prob_block_singular
#print axioms Hayashi.MultipleEquationGMM.prop_4_3_b
#print axioms Hayashi.MultipleEquationGMM.me_plim_gbar_mean
#print axioms Hayashi.MultipleEquationGMM.eq_4_4_4
#print axioms Hayashi.MultipleEquationGMM.eq_4_4_4_ebe
#print axioms Hayashi.MultipleEquationGMM.meSigma
#print axioms Hayashi.MultipleEquationGMM.meSigmaHat
#print axioms Hayashi.MultipleEquationGMM.meSxx
#print axioms Hayashi.MultipleEquationGMM.meSigmaXX
#print axioms Hayashi.MultipleEquationGMM.homoS
#print axioms Hayashi.MultipleEquationGMM.fiveShat
#print axioms Hayashi.MultipleEquationGMM.fiveEst
#print axioms Hayashi.MultipleEquationGMM.homo_sigma_eq
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_1
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_2
#print axioms Hayashi.MultipleEquationGMM.homo_diag_pos
#print axioms Hayashi.MultipleEquationGMM.homo_sigma_pos
#print axioms Hayashi.MultipleEquationGMM.homo_x_memLp
#print axioms Hayashi.MultipleEquationGMM.homo_xx_integrable
#print axioms Hayashi.MultipleEquationGMM.homo_sigmaXX_posDef
#print axioms Hayashi.MultipleEquationGMM.homo_err_memLp
#print axioms Hayashi.MultipleEquationGMM.prop_4_4_a
#print axioms Hayashi.MultipleEquationGMM.five_measurable_Shat
#print axioms Hayashi.MultipleEquationGMM.prop_4_4_b
#print axioms Hayashi.MultipleEquationGMM.prop_4_4_c
#print axioms Hayashi.MultipleEquationGMM.prop_4_4_d
#print axioms Hayashi.MultipleEquationGMM.five_tsls_consistent
#print axioms Hayashi.MultipleEquationGMM.kronS
#print axioms Hayashi.MultipleEquationGMM.kronS_reindex
#print axioms Hayashi.MultipleEquationGMM.kronS_mul
#print axioms Hayashi.MultipleEquationGMM.kronS_one
#print axioms Hayashi.MultipleEquationGMM.kronS_inv
#print axioms Hayashi.MultipleEquationGMM.kronS_det
#print axioms Hayashi.MultipleEquationGMM.kronS_partBlock
#print axioms Hayashi.MultipleEquationGMM.kronS_one_left
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_8
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_9
#print axioms Hayashi.MultipleEquationGMM.tsls_nonsingular
#print axioms Hayashi.MultipleEquationGMM.tslsShat
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_10
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_11
#print axioms Hayashi.MultipleEquationGMM.tslsAhat
#print axioms Hayashi.MultipleEquationGMM.tslsChat
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_12
#print axioms Hayashi.MultipleEquationGMM.tslsA
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_15
#print axioms Hayashi.MultipleEquationGMM.tslsEst
#print axioms Hayashi.MultipleEquationGMM.tslsFirst
#print axioms Hayashi.MultipleEquationGMM.five_eq_tslsShat
#print axioms Hayashi.MultipleEquationGMM.tsls_eq_five
#print axioms Hayashi.MultipleEquationGMM.prop_4_5_a
#print axioms Hayashi.MultipleEquationGMM.prop_4_5_b
#print axioms Hayashi.MultipleEquationGMM.prop_4_5_c
#print axioms Hayashi.MultipleEquationGMM.prop_4_5_df
#print axioms Hayashi.MultipleEquationGMM.sur_sxz_lin
#print axioms Hayashi.MultipleEquationGMM.sur_sxx_transpose
#print axioms Hayashi.MultipleEquationGMM.sur_mulVecE_one
#print axioms Hayashi.MultipleEquationGMM.sur_sxz
#print axioms Hayashi.MultipleEquationGMM.sur_sxy
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_13'
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_14'
#print axioms Hayashi.MultipleEquationGMM.sur_sigmaXZ_lin
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_16'
#print axioms Hayashi.MultipleEquationGMM.sur_tsls_ols
#print axioms Hayashi.MultipleEquationGMM.sur_z_memLp
#print axioms Hayashi.MultipleEquationGMM.surZ
#print axioms Hayashi.MultipleEquationGMM.surFirst
#print axioms Hayashi.MultipleEquationGMM.surEst
#print axioms Hayashi.MultipleEquationGMM.sur_measurable_first
#print axioms Hayashi.MultipleEquationGMM.sur_ols_consistent
#print axioms Hayashi.MultipleEquationGMM.sur_eq_five
#print axioms Hayashi.MultipleEquationGMM.prop_4_6_a
#print axioms Hayashi.MultipleEquationGMM.prop_4_6_avar
#print axioms Hayashi.MultipleEquationGMM.prop_4_6_b
#print axioms Hayashi.MultipleEquationGMM.prop_4_6_c
#print axioms Hayashi.MultipleEquationGMM.review_4_5_7
#print axioms Hayashi.MultipleEquationGMM.review_4_5_5
#print axioms Hayashi.MultipleEquationGMM.mvr_ols
#print axioms Hayashi.MultipleEquationGMM.review_4_5_10
#print axioms Hayashi.MultipleEquationGMM.mvr_avar_alg
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_22
#print axioms Hayashi.MultipleEquationGMM.eq_4_5_23
#print axioms Hayashi.MultipleEquationGMM.sur_unrelated_iff
#print axioms Hayashi.MultipleEquationGMM.footnote_8
#print axioms Hayashi.MultipleEquationGMM.cc_44_of_44
#print axioms Hayashi.MultipleEquationGMM.ccRows
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_6
#print axioms Hayashi.MultipleEquationGMM.kronS_posDef
#print axioms Hayashi.MultipleEquationGMM.cc_kron_quad
#print axioms Hayashi.MultipleEquationGMM.cc_kron_vec
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_7
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_8
#print axioms Hayashi.MultipleEquationGMM.reEst
#print axioms Hayashi.MultipleEquationGMM.reEst_eq
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_9
#print axioms Hayashi.MultipleEquationGMM.cc_plim_sxx
#print axioms Hayashi.MultipleEquationGMM.cc_plim_kronS
#print axioms Hayashi.MultipleEquationGMM.cc_measurable_kronS
#print axioms Hayashi.MultipleEquationGMM.prop_4_7_a
#print axioms Hayashi.MultipleEquationGMM.prop_4_7_b
#print axioms Hayashi.MultipleEquationGMM.prop_4_7_c
#print axioms Hayashi.MultipleEquationGMM.pooledEst
#print axioms Hayashi.MultipleEquationGMM.pooledGMM
#print axioms Hayashi.MultipleEquationGMM.pooled_rows
#print axioms Hayashi.MultipleEquationGMM.pooled_szz
#print axioms Hayashi.MultipleEquationGMM.pooled_sxx_z
#print axioms Hayashi.MultipleEquationGMM.pooled_sum_one
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_11
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_11_pooled
#print axioms Hayashi.MultipleEquationGMM.pooledF
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_12
#print axioms Hayashi.MultipleEquationGMM.pooled_F_moments
#print axioms Hayashi.MultipleEquationGMM.exercise_4_11
#print axioms Hayashi.MultipleEquationGMM.kronS_transpose
#print axioms Hayashi.MultipleEquationGMM.pooled_sandwich_alg
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_13
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_14
#print axioms Hayashi.MultipleEquationGMM.review_4_6_7_b
#print axioms Hayashi.MultipleEquationGMM.ccZ
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_1'
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_16b
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_16a
#print axioms Hayashi.MultipleEquationGMM.me_triple_swap
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_18
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_17
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_8'
#print axioms Hayashi.MultipleEquationGMM.ccEZCZ
#print axioms Hayashi.MultipleEquationGMM.cc_EZCZ
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_9'
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_10'
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_11'
#print axioms Hayashi.MultipleEquationGMM.eq_4_6_13'
#print axioms Hayashi.MultipleEquationGMM.review_4_6_4
#print axioms Hayashi.MultipleEquationGMM.review_4_6_1_a
#print axioms Hayashi.MultipleEquationGMM.review_4_6_1_b
#print axioms Hayashi.MultipleEquationGMM.ccEmbed
#print axioms Hayashi.MultipleEquationGMM.review_4_6_5_a
#print axioms Hayashi.MultipleEquationGMM.review_4_6_5_c
#print axioms Hayashi.MultipleEquationGMM.review_4_6_5_c'
#print axioms Hayashi.MultipleEquationGMM.review_4_6_5_b
#print axioms Hayashi.MultipleEquationGMM.review_4_6_6
#print axioms Hayashi.MultipleEquationGMM.review_4_6_7_a
#print axioms Hayashi.MultipleEquationGMM.translog
#print axioms Hayashi.MultipleEquationGMM.footnote_9
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_3
#print axioms Hayashi.MultipleEquationGMM.translog_line
#print axioms Hayashi.MultipleEquationGMM.factor_poly2_deriv
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_6
#print axioms Hayashi.MultipleEquationGMM.translogShare
#print axioms Hayashi.MultipleEquationGMM.review_4_7_1
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_5
#print axioms Hayashi.MultipleEquationGMM.translog_update
#print axioms Hayashi.MultipleEquationGMM.translogC
#print axioms Hayashi.MultipleEquationGMM.translog_dC
#print axioms Hayashi.MultipleEquationGMM.factor_update_eq
#print axioms Hayashi.MultipleEquationGMM.translogShare_update
#print axioms Hayashi.MultipleEquationGMM.translogDC
#print axioms Hayashi.MultipleEquationGMM.factor_log_update
#print axioms Hayashi.MultipleEquationGMM.translog_d2C_ne
#print axioms Hayashi.MultipleEquationGMM.translog_d2C_eq
#print axioms Hayashi.MultipleEquationGMM.translogEta
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_9
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_9_cobbDouglas
#print axioms Hayashi.MultipleEquationGMM.footnote_11
#print axioms Hayashi.MultipleEquationGMM.footnote_12_eta
#print axioms Hayashi.MultipleEquationGMM.factor_shares_nsd
#print axioms Hayashi.MultipleEquationGMM.footnote_12
#print axioms Hayashi.MultipleEquationGMM.translog_shift
#print axioms Hayashi.MultipleEquationGMM.review_4_7_2
#print axioms Hayashi.MultipleEquationGMM.review_4_7_3
#print axioms Hayashi.MultipleEquationGMM.factor_seven_free
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_15
#print axioms Hayashi.MultipleEquationGMM.factor_errors_sum_zero
#print axioms Hayashi.MultipleEquationGMM.factor_sigma_singular
#print axioms Hayashi.MultipleEquationGMM.eq_4_7_17
#print axioms Hayashi.MultipleEquationGMM.factor_monotonicity_violated
#print axioms Hayashi.MultipleEquationGMM.factor_monotonicity_cobbDouglas
#print axioms Hayashi.MultipleEquationGMM.review_4_7_4
#print axioms Hayashi.MultipleEquationGMM.minst_indep_xi_zeta
#print axioms Hayashi.MultipleEquationGMM.minst_condExp_const
#print axioms Hayashi.MultipleEquationGMM.minst_condExp_eps_zeta
#print axioms Hayashi.MultipleEquationGMM.minstY
#print axioms Hayashi.MultipleEquationGMM.minstZ
#print axioms Hayashi.MultipleEquationGMM.minstX
#print axioms Hayashi.MultipleEquationGMM.minstW
#print axioms Hayashi.MultipleEquationGMM.minst_measurable_W
#print axioms Hayashi.MultipleEquationGMM.minst_meas
#print axioms Hayashi.MultipleEquationGMM.minst_erg
#print axioms Hayashi.MultipleEquationGMM.minst_err
#print axioms Hayashi.MultipleEquationGMM.minst_g
#print axioms Hayashi.MultipleEquationGMM.minst_xz
#print axioms Hayashi.MultipleEquationGMM.minst_smat
#print axioms Hayashi.MultipleEquationGMM.minst_sigma_le
#print axioms Hayashi.MultipleEquationGMM.minst_xi_le
#print axioms Hayashi.MultipleEquationGMM.minst_all
#print axioms Hayashi.MultipleEquationGMM.minst_endogenous
#print axioms Hayashi.MultipleEquationGMM.minst_linGMM
#print axioms Hayashi.MultipleEquationGMM.minst_KL
#print axioms Hayashi.MultipleEquationGMM.minstD
#print axioms Hayashi.MultipleEquationGMM.minst_surZ
#print axioms Hayashi.MultipleEquationGMM.minst_sur
#print axioms Hayashi.MultipleEquationGMM.exKron
#print axioms Hayashi.MultipleEquationGMM.ex_kronS_eq
#print axioms Hayashi.MultipleEquationGMM.ex_kron_mul
#print axioms Hayashi.MultipleEquationGMM.ex_kron_transpose
#print axioms Hayashi.MultipleEquationGMM.ex_kron_smul
#print axioms Hayashi.MultipleEquationGMM.ex_kron_mulVec
#print axioms Hayashi.MultipleEquationGMM.ex_kron_blockDiag
#print axioms Hayashi.MultipleEquationGMM.ex_one_kron_blockDiag
#print axioms Hayashi.MultipleEquationGMM.ex_blockDiag_const
#print axioms Hayashi.MultipleEquationGMM.ex_kron_sandwich
#print axioms Hayashi.MultipleEquationGMM.exZ
#print axioms Hayashi.MultipleEquationGMM.exY
#print axioms Hayashi.MultipleEquationGMM.ex_XtZ
#print axioms Hayashi.MultipleEquationGMM.ex_sxz_eq
#print axioms Hayashi.MultipleEquationGMM.ex_sxx_eq
#print axioms Hayashi.MultipleEquationGMM.ex_sxy_eq
#print axioms Hayashi.MultipleEquationGMM.ex_meSxz
#print axioms Hayashi.MultipleEquationGMM.ex_meSxy
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_b
#print axioms Hayashi.MultipleEquationGMM.ex_core
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_c
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_avar
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_A
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_chat
#print axioms Hayashi.MultipleEquationGMM.exercise_4_1_J
#print axioms Hayashi.MultipleEquationGMM.ex_dataX_surZ
#print axioms Hayashi.MultipleEquationGMM.ex_kron_P
#print axioms Hayashi.MultipleEquationGMM.ex_kron_P_left
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_c
#print axioms Hayashi.MultipleEquationGMM.exZc
#print axioms Hayashi.MultipleEquationGMM.ex_Zc_quad
#print axioms Hayashi.MultipleEquationGMM.ex_Zc_vec
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_d
#print axioms Hayashi.MultipleEquationGMM.ex_Zc_one
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_e
#print axioms Hayashi.MultipleEquationGMM.exReorder
#print axioms Hayashi.MultipleEquationGMM.exercise_4_2_f
#print axioms Hayashi.MultipleEquationGMM.exercise_4_7_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_7_a'
#print axioms Hayashi.MultipleEquationGMM.exB7
#print axioms Hayashi.MultipleEquationGMM.exL7
#print axioms Hayashi.MultipleEquationGMM.ex_L7_injective
#print axioms Hayashi.MultipleEquationGMM.exercise_4_7_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_10_sigma
#print axioms Hayashi.MultipleEquationGMM.exercise_4_10_A
#print axioms Hayashi.MultipleEquationGMM.exercise_4_10_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_10_b
#print axioms Hayashi.MultipleEquationGMM.review_4_5_1_a
#print axioms Hayashi.MultipleEquationGMM.review_4_5_1_a'
#print axioms Hayashi.MultipleEquationGMM.review_4_5_1_b
#print axioms Hayashi.MultipleEquationGMM.review_homoS_transpose
#print axioms Hayashi.MultipleEquationGMM.review_4_5_2
#print axioms Hayashi.MultipleEquationGMM.review_4_5_3
#print axioms Hayashi.MultipleEquationGMM.review_4_5_4
#print axioms Hayashi.MultipleEquationGMM.review_sur_formula
#print axioms Hayashi.MultipleEquationGMM.review_4_5_6
#print axioms Hayashi.MultipleEquationGMM.review_4_5_8_a
#print axioms Hayashi.MultipleEquationGMM.review_4_5_9_b
#print axioms Hayashi.MultipleEquationGMM.rqA9
#print axioms Hayashi.MultipleEquationGMM.review_4_5_9_c
#print axioms Hayashi.MultipleEquationGMM.review_4_6_2_a
#print axioms Hayashi.MultipleEquationGMM.review_4_6_2_b
#print axioms Hayashi.MultipleEquationGMM.rq_inv_diag
#print axioms Hayashi.MultipleEquationGMM.rq_inv_sigma
#print axioms Hayashi.MultipleEquationGMM.review_4_6_3
#print axioms Hayashi.MultipleEquationGMM.exercise_4_4_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_4_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_4_c
#print axioms Hayashi.MultipleEquationGMM.exercise_4_4_d
#print axioms Hayashi.MultipleEquationGMM.exercise_4_4_f
#print axioms Hayashi.MultipleEquationGMM.exercise_4_5_a
#print axioms Hayashi.MultipleEquationGMM.exM5
#print axioms Hayashi.MultipleEquationGMM.exercise_4_5_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_5_c
#print axioms Hayashi.MultipleEquationGMM.exXbar
#print axioms Hayashi.MultipleEquationGMM.exD9
#print axioms Hayashi.MultipleEquationGMM.exercise_4_9_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_9_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_9_c
#print axioms Hayashi.MultipleEquationGMM.exercise_4_9_d_b
#print axioms Hayashi.MultipleEquationGMM.exercise_4_9_d_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_a
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_c_i
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_c_ii
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_c_iii
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_instance
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_c_iv
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_c_iv'
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_d_iv
#print axioms Hayashi.MultipleEquationGMM.exercise_4_3_b
