/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.JTest
import HAYSingleEquationGMM.Efficiency
import EMFErgodicStationary.VectorGordin
import EMFErgodicStationary.VectorLinear

/-!
# Serial correlation in GMM: Chapter 3 carries over

Hayashi, *Econometrics* (2000), §6.6, pp. 406–407. Assumption 3.5′ replaces the m.d.s.
Assumption 3.5 by Gordin's condition on `g_t = x_tε_t` (with nonsingular long-run variance);
then, by the multivariate Gordin CLT (F5 `eq_6_5_8`), `√n ḡ →d N(0, S)` with
`S = Σ_{j=−∞}^{∞} Γ_j` (6.6.1), and "all the results developed in Sections 3.5–3.7 carry over,
provided that `S` is now given by (6.6.1)". The Chapter 3 proofs use Assumption 3.5 only through
the CLT `√nḡ →d N(0, S)` and the positive (semi)definiteness of `S`; they are restated here with
that CLT as the hypothesis:

* asymptotic normality of `δ̂(Ŵ)` with `Avar = (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹` (`gmms_normal_of_clt`,
  Proposition 3.1(b)) and Hansen's `J →d χ²(K − L)` (`gmms_J_of_clt`, Proposition 3.6 /
  Review Question 3.6.1);
* under Assumption 3.5′, `S = Σ Γ_j` is positive semidefinite (`gmms_lrv_posSemidef`, the limit
  of `Var(√n ḡ)`, F5 `vlin_prop_6_8_b`), and the two results hold with this `S`
  (`prop_6_6_normal`, `prop_6_6_J`).
* Consistency (Proposition 3.1(a)), consistency of `Avar(δ̂)^` given a consistent `Ŝ`
  (Proposition 3.1(c)) and the efficiency bound (Proposition 3.5) do not involve Assumption 3.5;
  they apply verbatim (`Hayashi.SingleEquationGMM.prop_3_1_a`, `prop_3_1_c`, `prop_3_5`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, p. 407 (Proposition 3.1(b) with a general `S`): under Assumptions 3.1–3.4, if
`√n ḡ →d N(0, S)` for a positive semidefinite `S` and `Ŵ →p W` (symmetric, `Σ_xz'WΣ_xz`
nonsingular), then `√n(δ̂(Ŵ) − δ) →d N(0, (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹)`. -/
theorem gmms_normal_of_clt {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hS : S.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W S)) := by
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

/-- Hayashi, p. 407 (Proposition 3.6 / Review Question 3.6.1 with a general `S`): under
Assumptions 3.1–3.4 with `K > L`, if `√n ḡ →d N(0, S)` with `S` positive definite and `S̃, Ŝ`
are consistent (measurable) estimators of `S`, then `J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem gmms_J_of_clt [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSpd : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h hSpd.det_pos.ne' hG hSt hS hSm hStm
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Stil Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNm n).prodMk hv)))).aemeasurable
  have h1 := slutsky_quadForm hclt hN hqm
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 (jtest_law hSpd h.rank hKL)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 happ fun n => (hJm n).aemeasurable

omit [DecidableEq k] in
/-- Hayashi, (6.6.1), p. 407: the long-run covariance matrix `S = Σ_j Γ_j` of a strictly
stationary process with finite second moments and summable autocovariances is positive
semidefinite (the limit of `Var(√n ȳ)`, F5 `vlin_prop_6_8_b`). -/
theorem gmms_lrv_posSemidef {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℤ → Ω → EuclideanSpace ℝ k} (hg : ∀ t, Measurable (g t))
    (hst : IsStrictlyStationary P g) (hL : MemLp (g 0) 2 P)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P g j a b) :
    (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b).PosSemidef := by
  have hcv := covstat_vec_of_stationary hg hst hL
  set Y : ℕ → k → Ω → ℝ := fun n a ω => √(n : ℝ) * sampleMean (fun t : ℕ => g t) n ω a
  have hT := vlin_prop_6_8_b hcv hs
  have hYm : ∀ n a, MemLp (Y n a) 2 P := fun n a => by
    have h1 : MemLp (fun ω => ∑ t ∈ Finset.range n, g t ω) 2 P :=
      memLp_finsetSum _ fun t _ => hcv.1 t
    have hm : MemLp (sampleMean (fun t : ℕ => g t) n) 2 P := h1.const_smul ((n : ℝ)⁻¹)
    exact (lln_memLp_two_coord hm a).const_mul _
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [transpose_apply, of_apply]
    refine tendsto_nhds_unique (hT b a) ?_
    refine (hT a b).congr fun n => ?_
    exact covariance_comm _ _
  · have hlim : Tendsto (fun n => ∑ a, ∑ b, star v a * v b * cov[Y n a, Y n b; P]) atTop
        (𝓝 (∑ a, ∑ b, star v a * v b * ∑' j : ℤ, autocovMat P g j a b)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        tendsto_const_nhds.mul (hT a b)
    have hval : (star v ⬝ᵥ (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b) *ᵥ v) =
        ∑ a, ∑ b, star v a * v b * ∑' j : ℤ, autocovMat P g j a b := by
      simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hval]
    refine ge_of_tendsto' hlim fun n => ?_
    have hcov : cov[fun ω => ∑ a, star v a * Y n a ω, fun ω => ∑ b, v b * Y n b ω; P] =
        ∑ a, ∑ b, star v a * v b * cov[Y n a, Y n b; P] := by
      rw [covariance_fun_sum_fun_sum' (X := fun a ω => star v a * Y n a ω)
        (Y := fun b ω => v b * Y n b ω) (fun a _ => (hYm n a).const_mul _)
        (fun b _ => (hYm n b).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
        covariance_comm]
      ring
    rw [← hcov]
    have hstar : (fun ω => ∑ a, star v a * Y n a ω) = fun ω => ∑ b, v b * Y n b ω := by
      funext ω
      simp
    rw [hstar, covariance_self]
    · exact variance_nonneg _ _
    · exact (memLp_finsetSum _ fun b _ => (hYm n b).const_mul _).aestronglyMeasurable
        |>.aemeasurable

omit [DecidableEq k] in
/-- Hayashi, **Assumption 3.5′** and p. 407: under Assumptions 3.1–3.4 and Gordin's condition
for `g_t = x_tε_t` (stated for a strictly stationary ergodic extension `G` of `g` to `t ∈ ℤ`),
the GMM estimator is asymptotically normal with `S = Σ_{j=−∞}^{∞} Γ_j` (6.6.1) in place of
Chapter 3's `E(g_tg_t')`: `√n(δ̂(Ŵ) − δ) →d N(0, (Σ'WΣ)⁻¹Σ'WSWΣ(Σ'WΣ)⁻¹)`. -/
theorem prop_6_6_normal {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x What n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W
        (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))) := by
  classical
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hS := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_normal_of_clt h hS hclt' hWm hW hWt hQ

/-- Hayashi, p. 407 (Proposition 3.6 under Assumption 3.5′): with Gordin's condition for `g_t`,
nonsingular long-run variance `S = Σ Γ_j` and consistent estimators `S̃, Ŝ` of it,
`J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem prop_6_6_J [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {G : ℤ → Ω → EuclideanSpace ℝ k}
    (hG : ∀ t : ℕ, G t = gmmG y z x δ t) (hGm : ∀ t, Measurable (G t))
    (hst : IsStrictlyStationary P G) (herg : IsErgodicProc P G) (hL : MemLp (G 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => G 0 ω a | gordinInfo G (-j)] ω -
      P[fun ω => G 0 ω a | gordinInfo G (-j - 1)] ω) ^ 2 ∂P))
    (hSd : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b).det ≠ 0)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ}
    (hSt : PlimMat P Stil (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hS : PlimMat P Shat (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b))
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hGm hst herg hL hb hc
  have hpsd := gmms_lrv_posSemidef hGm hst hL fun a b => (hs a b).of_abs
  have hpd := hpsd.posDef_iff_det_ne_zero.2 hSd
  have hgG : (fun t : ℕ => G t) = gmmG y z x δ := funext hG
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gbarG y z x δ n ω) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P G j a b)) := by
    simpa only [gbarG, hgG] using hclt
  exact gmms_J_of_clt hKL h hpd hclt' hSt hS hSm hStm

end Hayashi.SerialCorrelation
