/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Linear
import HANInstrumentalVariables.Asymptotics

/-!
# Distribution of the linear GMM estimator and the Wald test (Hansen §§13.7, 13.14)

Hansen, *Econometrics* (2022), §13.7, pp. 418, and §13.14, p. 423. Setting: Hansen's
Assumption 12.2 (`Hansen.InstrumentalVariables.Assumption122`) for the i.i.d. sequence
`(Yᵢ, Xᵢ, Zᵢ)`; the GMM estimator with a (possibly random) weight `Ŵ` is Hayashi's
`gmmEst y X Z Ŵ = (S_ZX'ŴS_ZX)⁻¹S_ZX'Ŵs_ZY` (in sample-moment form, which equals (13.6) by
`glin_moment_form`), `Q = E[ZX'] = sigmaXZ P Z X`, `Ω = E[ZZ'e²] = smatG P y X Z β`.

Proposal decision 1: these are corollaries of Hayashi's ergodic stationary Propositions 3.1 and
3.3 (`Hayashi.SingleEquationGMM.prop_3_1_a`, `prop_3_1_b`, `prop_3_1_c`, `gtest_wald_nl`), through
Hansen Chapter 12's bridges `asy_gmmAssumptions` and `asy_assumption35` (i.i.d. data are ergodic
stationary, F5's `erg_randomSample`).

* **Theorem 13.3** (`theorem_13_3`): `β̂_gmm →p β` and `√n(β̂_gmm − β) →d N(0, V_β)` with the
  sandwich (13.7) `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` (`eq_13_7`), for any `Ŵ →p W > 0` (the remark
  after the theorem); the fixed-`W` case (`gdist_fixed_weight`); `V_β > 0` (`gdist_vbeta_posDef`).
* (13.10), §13.12: `V̂_β = (Q̂'ŴQ̂)⁻¹(Q̂'ŴΩ̂ŴQ̂)(Q̂'ŴQ̂)⁻¹ →p V_β` for any `Ω̂ →p Ω` (`eq_13_10`).
* **Theorem 13.8** (`theorem_13_8`): the Wald statistic `W = n(θ̂ − θ₀)'V̂_θ⁻¹(θ̂ − θ₀)`,
  `θ̂ = r(β̂_gmm)`, `V̂_θ = R̂'V̂_βR̂`, under Hansen's Assumption 7.3 and `H₀`: `W →d χ²_q` and the
  test "reject if `W > c`" with `α = 1 − G_q(c)` has asymptotic size `α` (Exercise 13.5).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares Hansen.InstrumentalVariables
open Hansen.HypothesisTesting

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, (13.7), p. 418: `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` (Hayashi's `sandwich`). -/
theorem eq_13_7 (Q : Matrix l k ℝ) (W Om : Matrix l l ℝ) :
    sandwich Q W Om = (Qᵀ * W * Q)⁻¹ * (Qᵀ * W * Om * W * Q) * (Qᵀ * W * Q)⁻¹ :=
  rfl

omit [Fintype l] in
/-- A positive definite weight matrix is symmetric. -/
theorem gdist_transpose_eq {W : Matrix l l ℝ} (hW : W.PosDef) : W.transpose = W := by
  have := hW.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq k] in
/-- Under Assumption 12.1 and `W > 0`, `Q'WQ > 0`. -/
theorem gdist_QWQ_posDef (h : Assumption121 P y X Z β) {W : Matrix l l ℝ} (hW : W.PosDef) :
    ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X).PosDef :=
  gasy_QW_posDef hW h.rank

/-- Hansen, p. 418: under Assumption 12.2 and `W > 0`, `V_β > 0`. -/
theorem gdist_vbeta_posDef (h : Assumption122 P y X Z β) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich (sigmaXZ P Z X) W (smatG P y X Z β)).PosDef :=
  gtest_sandwich_posDef _ (gdist_transpose_eq hW) (gdist_QWQ_posDef h.base hW).det_pos.ne'
    h.omega_posDef

/-- Hansen, **Theorem 13.3** (p. 418), with the remark after it: under Assumption 12.2, for a
measurable weight matrix `Ŵ →p W > 0`, `β̂_gmm →p β` and `√n(β̂_gmm − β) →d N(0, V_β)` with
`V_β` of (13.7). (Hayashi's Propositions 3.1(a)–(b), via `asy_gmmAssumptions`,
`asy_assumption35`.) -/
theorem theorem_13_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) :
    TendstoInMeasure P (gmmEst y X Z What) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z What n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P Z X) W (smatG P y X Z β))) := by
  classical
  have hG := asy_gmmAssumptions h.base
  have h5 := asy_assumption35 h
  have hQ := (gdist_QWQ_posDef h.base hWpd).det_pos.ne'
  exact ⟨prop_3_1_a hG hW hQ, prop_3_1_b hG h5 hWm hW (gdist_transpose_eq hWpd) hQ⟩

/-- Hansen, Theorem 13.3 as printed, with a fixed (non-random) weight matrix `W > 0`. -/
theorem gdist_fixed_weight [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {W : Matrix l l ℝ} (hWpd : W.PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z (fun _ _ => W) n ω - β))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P Z X) W
        (smatG P y X Z β))) :=
  (theorem_13_3 h (fun _ => measurable_const) (gasy_plimMat_const W) hWpd).2

/-- Hansen, (13.10), p. 422: for any `Ŵ →p W > 0` and `Ω̂ →p Ω`, the covariance matrix
estimator `V̂_β = (Q̂'ŴQ̂)⁻¹(Q̂'ŴΩ̂ŴQ̂)(Q̂'ŴQ̂)⁻¹`, `Q̂ = n⁻¹Σ ZᵢXᵢ'`, is consistent for `V_β`
(Hayashi's Proposition 3.1(c)). -/
theorem eq_13_10 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} {W : Matrix l l ℝ} (hW : PlimMat P What W) (hWpd : W.PosDef)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β)) :
    PlimMat P (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P Z X) W (smatG P y X Z β)) := by
  classical
  exact prop_3_1_c (asy_gmmAssumptions h.base) hW (gdist_QWQ_posDef h.base hWpd).det_pos.ne' hS

/-- Hansen, **Theorem 13.8** (p. 423) and Exercise 13.5: under Assumption 12.2, Assumption 7.3
(for `r` with derivative formula `R(·)'`) and `H₀ : r(β) = θ₀`, with `Ŵ →p W > 0` and
`Ω̂ →p Ω` (both measurable), the Wald statistic
`W = n(r(β̂) − θ₀)'(R̂'V̂_βR̂)⁻¹(r(β̂) − θ₀)` with `V̂_β` of (13.10) satisfies `W →d χ²_q`;
`P[W > c] → 1 − G_q(c)` for every `c`, and with `c` the `1 − α` quantile the test has asymptotic
size `α`. (Hayashi's `gtest_wald_nl`; Hansen Chapter 9's `ttest_chiSq_tail`, `ttest_chiSq_cv`.) -/
theorem theorem_13_8 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n)) {q : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf β) {θ0 : EuclideanSpace ℝ q} (h0 : r β = θ0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
        (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
        (chiSq (Fintype.card q)) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
        (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω)) n ω}) atTop
          (𝓝 (1 - cdf (chiSq (Fintype.card q)) c))) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
          (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω)) n ω}) atTop (𝓝 α) := by
  classical
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card q := Fintype.card_pos
  obtain ⟨hcons, hclt⟩ := theorem_13_3 h hWm hW hWpd
  have hGs : HasFDerivAt (fun b => r b - θ0) G β := hG.sub_const θ0
  have hWald := gtest_wald_nl (gset_measurable_gmmEst hy hX hZ hWm) hcons
    (gdist_vbeta_posDef h hWpd) hclt (eq_13_10 h hW hWpd hS)
    (gtest_measurable_sandwich hZ hX hWm hSm) (h3.meas.sub measurable_const) hGs h3.measR
    h3.cont hGR h3.rank (by
      change r β - θ0 = 0
      rw [h0, sub_self])
  refine ⟨hWald, ttest_chiSq_tail hm hWald, ?_⟩
  have h1 := ttest_chiSq_tail hm hWald (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

end Hansen.GMM
