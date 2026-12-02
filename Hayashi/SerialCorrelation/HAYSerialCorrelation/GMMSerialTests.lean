/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.GMMSerial
import HAYSingleEquationGMM.Testing
import HAYSingleEquationGMM.CTest

/-!
# Serial correlation in GMM: the `t` and Wald statistics

Hayashi, *Econometrics* (2000), §6.6, p. 407, fourth bullet: with `Ŝ` consistent for the
long-run variance `S = Σ Γ_j` (6.6.1), "the expressions for the `t`, `W`, `J`, `C` and `LR`
statistics of Sections 3.5–3.7 remain valid". Under Assumptions 3.1–3.4 and Assumption 3.5′
(Gordin's condition for `g_t`, nonsingular `S`), the robust `t`-ratio is asymptotically
`N(0, 1)` (`prop_6_6_t`) and the Wald statistic for linear restrictions is asymptotically
`χ²(#r)` (`prop_6_6_wald`), and the `C` statistic is asymptotically `χ²(K − K₁)`
(`gmms_C_of_clt`, `prop_6_6_C`; Chapter 3's proof with the CLT in place of Assumption 3.5).
The `t` and Wald results are Chapter 3's general versions `gtest_t`, `gtest_wald` applied to the
asymptotic normality `prop_6_6_normal`. The `J` statistic is `prop_6_6_J`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, p. 407 (Proposition 3.3(a) under Assumption 3.5′): with Gordin's condition for
`g_t`, nonsingular `S = Σ Γ_j`, `Ŵ →p W` and `Ŝ →p S`, the robust `t`-ratio for
`H₀ : δ_j = δ̄_j` is asymptotically `N(0, 1)`. -/
theorem prop_6_6_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution
      (tStat (gmmEst y z x What) (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j
        (δ j)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨-, hs, -⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpd := (gmms_lrv_posSemidef hGm hst hL fun a b =>
    (hs a b).of_abs).posDef_iff_det_ne_zero.2 hSd
  exact gtest_t (gtest_sandwich_posDef _ hWt hQ hpd)
    (prop_6_6_normal h hG hGm hst herg hL hb hc hWm hW hWt hQ) (prop_3_1_c h hW hQ hS)
    (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) j

/-- Hayashi, p. 407 (Proposition 3.3(b) under Assumption 3.5′): with Gordin's condition for
`g_t`, nonsingular `S = Σ Γ_j`, `Ŵ →p W`, `Ŝ →p S`, and `H₀ : Rδ = r` with `R` of full row
rank, the Wald statistic is asymptotically `χ²(#r)`. -/
theorem prop_6_6_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  obtain ⟨-, hs, -⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpd := (gmms_lrv_posSemidef hGm hst hL fun a b =>
    (hs a b).of_abs).posDef_iff_det_ne_zero.2 hSd
  exact gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
    (gtest_sandwich_posDef _ hWt hQ hpd)
    (prop_6_6_normal h hG hGm hst herg hL hb hc hWm hW hWt hQ) (prop_3_1_c h hW hQ hS)
    (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) R hR r h0

/-- Hayashi, p. 407 (Proposition 3.7 with a general `S`): under Assumptions 3.1–3.4, if
`√n ḡ →d N(0, S)` with `S` positive definite, then for a subset `x_{t1} = F'x_t` of the
instruments (`F` of full column rank `K₁ < K`, rank condition for the subset) and consistent
estimators `Ŝ` of `S` and `Ŝ₁₁` of `F'SF`, `C = J − J₁ →d χ²(K − K₁)`. The proof is Chapter 3's,
with the CLT and `S` in place of Assumption 3.5. -/
theorem gmms_C_of_clt {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSpd : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * S * F))
    (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  set Sg := sigmaXZ P x z
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  -- the sub-model with instruments `F'xᵢ`
  have h₁ := review_3_3_8 h F.transpose h1
  have hFt : F.transpose.rank = Fintype.card k₁ := by rw [Matrix.rank_transpose, hF]
  have hS₁pd : (F.transpose * S * F).PosDef := (theorem_A_4_1 S F).2 hSpd hF
  have hSig1 : sigmaXZ P (xTrans F.transpose x) z = F.transpose * Sg := trans_sigmaXZ _ h.xz_int
  have hG₁ := (gasy_QW_posDef hS₁pd.inv (hSig1 ▸ h₁.rank)).det_pos.ne'
  rw [← hSig1] at hG₁
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h hSpd.det_pos.ne' hG hS hS hSm hSm
  obtain ⟨happ₁, hN₁, hNm₁, hJm₁⟩ := jtest_J_approx h₁ hS₁pd.det_pos.ne' hG₁ hS11 hS11 hS11m
    hS11m
  rw [hSig1] at hN₁
  -- the combined quadratic form
  set Nh : ℕ → Ω → Matrix k k ℝ := fun n ω =>
    nHat x z Shat Shat n ω - F * nHat (xTrans F.transpose x) z S11 S11 n ω * F.transpose
  have hNh : PlimMat P Nh ((bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹ -
      F * ((bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹).transpose *
        (F.transpose * S * F)⁻¹ * bMat (F.transpose * Sg) (F.transpose * S * F)⁻¹) *
        F.transpose) := fun i j => by
    have := gasy_plim_sub (hN i j) ((cmt_plimMat_mul (cmt_plimMat_mul
      (gasy_plimMat_const (P := P) F) hN₁) (gasy_plimMat_const (P := P) F.transpose)) i j)
    exact this
  have hNhm : ∀ n, Measurable (Nh n) := fun n =>
    Measurable.of_eval_matrix _ fun i j => (hNm n).eval_matrix.sub
      (setup_measurable_matMul (setup_measurable_matMul measurable_const (hNm₁ n))
        measurable_const).eval_matrix
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (Nh n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNhm n).prodMk hv)))).aemeasurable
  have hq := slutsky_quadForm hclt hNh hqm
  -- the limit law
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C hSpd
  have hS1d : (F.transpose * S * F).det ≠ 0 := hS₁pd.det_pos.ne'
  obtain ⟨C₁, hC₁, hCC₁⟩ := gEff_exists_C hS₁pd
  have hAA : ((C₀ * Sg).transpose * (C₀ * Sg)).det ≠ 0 := by
    have e : (C₀ * Sg).transpose * (C₀ * Sg) = Sg.transpose * S⁻¹ * Sg := by
      rw [Matrix.transpose_mul, ← hCC]; simp only [Matrix.mul_assoc]
    rwa [e]
  have hAA₁ : ((C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg))).det ≠ 0 := by
    have e : (C₁ * (F.transpose * Sg)).transpose * (C₁ * (F.transpose * Sg)) =
        (F.transpose * Sg).transpose * (F.transpose * S * F)⁻¹ * (F.transpose * Sg) := by
      rw [Matrix.transpose_mul, ← hCC₁]; simp only [Matrix.mul_assoc]
    rw [e, ← hSig1]
    exact hG₁
  obtain ⟨-, -, -, -, hMDt, hMDi, hrk, -⟩ :=
    ctest_algebra hSpd.det_pos.ne' hC₀ hCC hC₁ hS1d hCC₁ Sg hAA hAA₁
  have hrk' : (annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank =
      Fintype.card k - Fintype.card k₁ := by
    have : ((annMat (C₀ * Sg) - dMat C₀ F C₁ (annMat (C₁ * (F.transpose * Sg)))).rank : ℝ) =
        ((Fintype.card k - Fintype.card k₁ : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hK.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law hSpd hC₀ hCC hMDt hMDi (by rw [hrk']; omega)
  rw [← ctest_N_eq hC₀ hCC hCC₁ Sg hAA hAA₁, hrk'] at hlaw
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw hq hlaw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_
    fun n => ((hJm n).sub (hJm₁ n)).aemeasurable
  have h3 := gasy_plim_sub (β := 0) (γ := 0) happ happ₁
  rw [sub_self] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e : √(n : ℝ) • mulVecE F.transpose (gbarG y z x δ n ω) =
      mulVecE F.transpose (√(n : ℝ) • gbarG y z x δ n ω) := (ols_mulVecE_smul _ _ _).symm
  have e2 : ∀ (N₁ : Matrix k₁ k₁ ℝ) (u : EuclideanSpace ℝ k),
      inner ℝ (mulVecE F.transpose u) (mulVecE N₁ (mulVecE F.transpose u)) =
        inner ℝ u (mulVecE (F * N₁ * F.transpose) u) := fun N₁ u => by
    rw [slutsky_inner_mulVecE, Matrix.transpose_transpose, an_mulVecE_mulVecE,
      an_mulVecE_mulVecE, Matrix.mul_assoc]
  simp only [Pi.sub_apply, cStat, Nh, trans_gbar, slutsky_mulVecE_sub, inner_sub_right]
  rw [e, e2]
  ring


/-- Hayashi, p. 407 (Proposition 3.7 under Assumption 3.5′): with Gordin's condition for `g_t`
and nonsingular `S = Σ Γ_j`, `C = J − J₁ →d χ²(K − K₁)` for consistent `Ŝ` and `Ŝ₁₁`. -/
theorem prop_6_6_C {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card k₁))]
    (hK : Fintype.card k₁ < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    (F : Matrix k k₁ ℝ) (hF : F.rank = Fintype.card k₁)
    (h1 : (F.transpose * sigmaXZ P x z).rank = Fintype.card l)
    {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) {S11 : ℕ → Ω → Matrix k₁ k₁ ℝ}
    (hS11 : PlimMat P S11 (F.transpose * (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b) *
      F)) (hS11m : ∀ n, Measurable (S11 n)) :
    TendstoInDistribution (cStat y z x F Shat S11) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card k₁)) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpsd := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_C_of_clt hK h (hpsd.posDef_iff_det_ne_zero.2 hSd) hclt' F hF h1 hS hSm hS11 hS11m

end Hayashi.SerialCorrelation
