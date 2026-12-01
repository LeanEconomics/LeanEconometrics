/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.LRTest
import HAYSingleEquationGMM.CTest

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
