/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Weight
import HAYSingleEquationGMM.LRTest
import HANRestrictedEstimation.Nonlinear

/-!
# Restricted GMM, constrained and multivariate regression (Hansen §§13.15–13.18)

Hansen, *Econometrics* (2022), §§13.15–13.18, pp. 424–427. Notation as in `HANGMM.Asymptotics`;
Hansen's restriction `R'β = c` has `R` a `k × q` matrix (Hayashi writes `Rδ = r`, `R` = Hansen's
`R'`). With `Q̂ = n⁻¹Σ ZᵢXᵢ'` and `Ĥ = Q̂'ŴQ̂`, the GMM criterion is
`J(β) = J(β̂) + n(β̂ − β)'Ĥ(β̂ − β)` (Hayashi's `galg_jStat_decomp`), so restricted GMM is
minimum distance (Hansen Chapter 8, `Hansen.RestrictedEstimation`) with weight `Ĥ` around
`β̂_gmm`. Hansen's data-form `X'ZWZ'X` is `n²Q̂'ŴQ̂`; minimum distance is invariant to this scale.

* (13.16), Exercise 13.6: the constrained estimator `β̂_cgmm = β̂ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹(R'β̂ − c)`
  (Chapter 8's `mdE β̂ Ĥ R c`; Hayashi's `rCoef`, `grest_rCoef_eq`) satisfies the constraint and
  minimises `J` over `R'β = c` (`exercise_13_6`).
* (13.17): `√n(β̂_cgmm − β) = (Iₖ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹R')√n(β̂_gmm − β)` (`eq_13_17`).
* **Theorem 13.9** (`theorem_13_9`, Exercise 13.8): `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with
  (13.18) `V_cgmm = V_β(Q'WQ)` (Chapter 8's `mdV`; `eq_13_18` writes it out).
* (13.19), Exercise 13.7: with `Ŵ = Ω̂⁻¹`, `β̂_cgmm = β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`,
  `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (`eq_13_19`); **Theorem 13.10** (`theorem_13_10`, Exercise 13.9): the limit
  is `N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)` (13.20); (13.21)–(13.22): the plug-in estimator with
  `Ω̃` from the constrained residuals is consistent (`eq_13_21`).
* **Theorem 13.11** (`theorem_13_11`): the nonlinearly constrained estimator (13.23), any
  measurable minimiser of `J` over `r(β) = 0`, under Assumption 8.3 and a positive semidefinite
  weight: `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with (13.18) at `R = ∂r(β)'/∂β` (Hansen Chapter 8's
  `theorem_8_10`); with `Ŵ = Ω̂⁻¹` it is (13.20) (`theorem_13_11_efficient`).
* §13.17 (`grest_constrained_regression`): with `Z = X` the GMM estimator is OLS and the efficient
  constrained GMM estimator is efficient minimum distance (weight `V̂_β⁻¹`, `V̂_β = Q̂⁻¹Ω̂Q̂'⁻¹`).
* §13.18, (13.24)–(13.26): multivariate regression is just identified, so unrestricted GMM is
  least squares for every weight (`grest_mvreg_ols`); with `W = (X̄'X̄)⁻¹` the restricted
  estimator is constrained least squares (`grest_mvreg_one_step`). The cross-reference "(13.15)"
  on p. 427 should be (13.16) (corrections).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.ExtremumEstimators
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hansen.InstrumentalVariables
open Hansen.RestrictedEstimation Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l] [Fintype q]
  [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-! ### The algebra of restricted GMM -/

omit [DecidableEq l] in
/-- Hansen, (13.16): Hayashi's restricted GMM estimator `rCoef` (with Hayashi's `R` = Hansen's
`R'`) is the minimum distance estimator with weight `Ĥ = A'WA` around `β̂ = gmmCoef A W b`. -/
theorem grest_rCoef_eq (A : Matrix l k ℝ) (W : Matrix l l ℝ) (b : EuclideanSpace ℝ l)
    (R : Matrix k q ℝ) (c : q → ℝ) :
    rCoef A W b Rᵀ (toLp 2 c) = mdE (gmmCoef A W b) (Aᵀ * W * A) R c := by
  ext a
  simp [rCoef, mdE, mdCoef, mulVecE, Matrix.mulVec_sub, Matrix.mul_assoc]

omit [DecidableEq l] in
/-- Hansen, (13.16) and Exercise 13.6: for `W ≥ 0`, `Ĥ = A'WA` nonsingular and `R'Ĥ⁻¹R`
nonsingular, the constrained GMM estimator `β̂_cgmm = mdE β̂ Ĥ R c` satisfies `R'β̂_cgmm = c` and
minimises `J(β) = c'(b − Aβ)'W(b − Aβ)` (any `c' ≥ 0`, e.g. `n`) subject to `R'β = c`.
(Hayashi's Analytical Exercise 8(a), `exercise_3_8_a`.) -/
theorem exercise_13_6 {cJ : ℝ} (hcJ : 0 ≤ cJ) (A : Matrix l k ℝ) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (b : EuclideanSpace ℝ l) (R : Matrix k q ℝ) (c : q → ℝ)
    (hQ : (Aᵀ * W * A).det ≠ 0) (hH : (Rᵀ * (Aᵀ * W * A)⁻¹ * R).det ≠ 0) :
    Rᵀ *ᵥ ofLp (mdE (gmmCoef A W b) (Aᵀ * W * A) R c) = c ∧
      ∀ d : EuclideanSpace ℝ k, Rᵀ *ᵥ ofLp d = c →
        jStat cJ A W b (mdE (gmmCoef A W b) (Aᵀ * W * A) R c) ≤ jStat cJ A W b d := by
  have hH' : (Rᵀ * (Aᵀ * W * A)⁻¹ * Rᵀᵀ).det ≠ 0 := by rwa [Matrix.transpose_transpose]
  obtain ⟨h1, -, h3⟩ := exercise_3_8_a cJ hcJ A hW b Rᵀ (toLp 2 c) hQ hH'
  rw [grest_rCoef_eq] at h1 h3
  refine ⟨?_, fun d hd => h3 d ?_⟩
  · have := congrArg ofLp h1
    simpa [mulVecE] using this
  · ext i
    simpa [mulVecE] using congrFun hd i

omit [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, (13.17), p. 424: if `R'β = c`, then
`√n(β̂_cgmm − β) = (Iₖ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹R')√n(β̂_gmm − β)` (Chapter 8's `asy_mdE_sqrt`). -/
theorem eq_13_17 [Fintype q] [DecidableEq q] (nn : ℝ) (bh β : EuclideanSpace ℝ k)
    (H : Matrix k k ℝ) (R : Matrix k q ℝ) {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) :
    nn • (mdE bh H R c - β) = mulVecE (1 - H⁻¹ * R * (Rᵀ * H⁻¹ * R)⁻¹ * Rᵀ) (nn • (bh - β)) :=
  asy_mdE_sqrt nn bh β H R hβ

omit [DecidableEq l] in
/-- Hansen, (13.18), p. 424, written out: Chapter 8's `V_β(W)` at `W = Q'WQ` is
`V_β − (Q'WQ)⁻¹R(R'(Q'WQ)⁻¹R)⁻¹R'V_β − V_βR(R'(Q'WQ)⁻¹R)⁻¹R'(Q'WQ)⁻¹ +
(Q'WQ)⁻¹R(R'(Q'WQ)⁻¹R)⁻¹R'V_βR(R'(Q'WQ)⁻¹R)⁻¹R'(Q'WQ)⁻¹`. -/
theorem eq_13_18 (V : Matrix k k ℝ) (Q : Matrix l k ℝ) (W : Matrix l l ℝ) (R : Matrix k q ℝ) :
    mdV V (Qᵀ * W * Q) R = V - (Qᵀ * W * Q)⁻¹ * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * V -
      V * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * (Qᵀ * W * Q)⁻¹ +
      (Qᵀ * W * Q)⁻¹ * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * V * R *
        (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * (Qᵀ * W * Q)⁻¹ :=
  rfl

omit [Fintype l] [DecidableEq l] in
/-- Hansen, (13.19) and Exercise 13.7: with `Ĥ = Q̂'Ω̂⁻¹Q̂` nonsingular and `V̂_β = Ĥ⁻¹`, the
constrained estimator is `β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`, the efficient minimum distance formula
(8.25). -/
theorem eq_13_19 (bh : EuclideanSpace ℝ k) {H : Matrix k k ℝ} (hH : H.det ≠ 0)
    (R : Matrix k q ℝ) (c : q → ℝ) :
    mdE bh H R c = toLp 2 (ofLp bh - (H⁻¹ * R * (Rᵀ * H⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ ofLp bh - c)) := by
  have hHi : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.2 hH).ringInverse.ne_zero
  have e : H = H⁻¹⁻¹ := (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hH)).symm
  conv_lhs => rw [e]
  exact eq_8_25 bh hHi R c

/-! ### Theorems 13.9 and 13.10 -/

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [Fintype q] [DecidableEq q] [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.1, for `Ŵ →p W > 0` (measurable), `Ĥ = Q̂'ŴQ̂` satisfies Chapter 8's
Assumption 8.2 with limit `Q'WQ`. -/
theorem grest_assumption82 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) :
    Assumption82 P (fun n ω => (sxz Z X n ω).transpose * What n ω * sxz Z X n ω)
      ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X) := by
  classical
  obtain ⟨-, hX, hZ⟩ := asy_meas h.sample
  refine ⟨gasy_plim_Q (gset_plim_sxz (asy_gmmAssumptions h)) hW, gdist_QWQ_posDef h hWpd,
    fun n => ?_⟩
  have hA := gset_measurable_sxz hZ hX n
  have hAt : Measurable fun ω => (sxz Z X n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA

omit [DecidableEq l] in
/-- Hansen, **Theorem 13.9** (p. 424) and Exercise 13.8: under Assumption 12.2 and the linear
restriction `R'β = c` with `R` of rank `q` (Chapter 8's Assumption 8.1; Hansen cites Assumption
8.3, which a linear `r` of rank `q` satisfies), for `Ŵ →p W > 0` the constrained GMM estimator
(13.16) has `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with (13.18) `V_cgmm = V_β(Q'WQ)`. -/
theorem theorem_13_9 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z What n ω)
        ((sxz Z X n ω).transpose * What n ω * sxz Z X n ω) R c - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (sandwich (sigmaXZ P Z X) W (smatG P y X Z β))
        ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X) R)) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  exact md_asymptotic (gdist_vbeta_posDef h hWpd).posSemidef (theorem_13_3 h hWm hW hWpd).2
    (fun n => (gset_measurable_gmmEst hy hX hZ hWm n).aemeasurable)
    (grest_assumption82 h.base hWm hW hWpd) h81

omit [Fintype q] [DecidableEq q] in
/-- `Q'Ω⁻¹Q = V_β⁻¹` for `V_β = (Q'Ω⁻¹Q)⁻¹`. -/
theorem grest_inv_inv {H : Matrix k k ℝ} (hH : H.det ≠ 0) : H = (H⁻¹)⁻¹ :=
  (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hH)).symm

/-- Hansen, **Theorem 13.10** (p. 425) and Exercise 13.9: under Assumption 12.2, `R'β = c`
(rank `q`) and `Ω̂ →p Ω` (measurable), the efficient constrained GMM estimator (13.19)
(`Ŵ = Ω̂⁻¹`) has `√n(β̂_cgmm − β) →d N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)` (13.20) with
`V_β = (Q'Ω⁻¹Q)⁻¹` (Chapter 8's `emdV`; `mdV V V⁻¹ R = emdV V R` is `exercise_8_14`). -/
theorem theorem_13_10 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hSm : ∀ n, Measurable (Shat n))
    (hS : PlimMat P Shat (smatG P y X Z β)) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z
        (fun n ω => (Shat n ω)⁻¹) n ω)
        ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω) R c - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ *
        sigmaXZ P Z X)⁻¹ R)) := by
  have hOi := h.omega_posDef.inv
  have hG := gdist_QWQ_posDef h.base hOi
  have hWp : PlimMat P (fun n ω => (Shat n ω)⁻¹) (smatG P y X Z β)⁻¹ :=
    cmt_plimMat_inv hS h.omega_posDef.det_pos.ne'
  have h9 := theorem_13_9 h (fun n => setup_measurable_inv.comp (hSm n)) hWp hOi h81
  have hV := hG.inv
  have hRV : (Rᵀ * ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ *
      sigmaXZ P Z X)⁻¹ * R).det ≠ 0 := (md_RWR_posDef hV h81.rank).det_pos.ne'
  rw [geff_sandwich_inv _ h.omega_posDef.det_pos.ne' hG.det_pos.ne',
    grest_inv_inv hG.det_pos.ne', ← grest_inv_inv hG.det_pos.ne'] at h9
  have e := exercise_8_14 hV.det_pos.ne' R hRV
  rw [← grest_inv_inv hG.det_pos.ne'] at e
  rwa [e] at h9

/-- Hansen, (13.21)–(13.22), p. 425: with `Ω̃` from the residuals of any consistent (e.g. the
constrained) estimator `β̃` (uncentred (13.22) or centred), `Ṽ_β = (Q̂'Ω̃⁻¹Q̂)⁻¹ →p V_β` and
`V̂_cgmm = Ṽ_β − Ṽ_βR(R'Ṽ_βR)⁻¹R'Ṽ_β →p V_cgmm` of (13.20). -/
theorem eq_13_21 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β))
    {R : Matrix k q ℝ} (hR : R.rank = Fintype.card q) :
    PlimMat P (fun n ω => emdV ((sxz Z X n ω).transpose * (sHatG y X Z βt n ω)⁻¹ *
        sxz Z X n ω)⁻¹ R)
      (emdV ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ R) := by
  have hV := (gdist_QWQ_posDef h.base h.omega_posDef.inv).inv
  exact eq_8_35 (eq_13_11 h (gwt_omega_plim h hβ).1) R (md_RWR_posDef hV hR).det_pos.ne'

/-! ### Theorem 13.11: nonlinear restrictions -/

omit [Fintype l] [DecidableEq l] [DecidableEq k] [Fintype k] in
/-- Transfer of a limit law for random vectors: if `U →d ν`, `V = U` on events `Gₙ` with
`P[Gₙᶜ] → 0`, then `V →d ν`. -/
theorem grest_tendsto_of_eqOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] {ν : Measure E}
    [IsProbabilityMeasure ν]
    {U V : ℕ → Ω → E} (hU : TendstoInDistribution U atTop id (fun _ => P) ν) (G : ℕ → Set Ω)
    (hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0)) (heq : ∀ n, ∀ ω ∈ G n, V n ω = U n ω)
    (hV : ∀ n, AEMeasurable (V n) P) : TendstoInDistribution V atTop id (fun _ => P) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub V id hU ?_ hV
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  intro hωG
  change ε ≤ dist ((V - U) n ω) ((0 : ℕ → Ω → E) n ω) at hω
  simp [heq n ω hωG] at hω
  linarith

variable {p r : ℕ} {Yp : ℕ → Ω → ℝ} {Xp : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
  {Zp : ℕ → Ω → EuclideanSpace ℝ l} {βp : EuclideanSpace ℝ (Fin p)}

omit [MeasurableSpace Ω] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- The GMM criterion is Hayashi's `jStat` at the sample moments. -/
theorem grest_gmmJ_eq (What : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ (Fin p)) :
    gmmJ Yp Xp Zp What n ω d = jStat n (sxz Zp Xp n ω) (What n ω) (sxy Yp Zp n ω) d := by
  simp only [gmmJ, jStat, eq_3_4_2]

omit [DecidableEq l] in
/-- Hansen, **Theorem 13.11** (p. 426): under Assumption 12.2 and Assumption 8.3 for `r` (with
derivatives `Dr`, `R = ∂r(β)'/∂β`), for a measurable weight `Ŵ →p W > 0` that is positive
semidefinite in every sample, every measurable minimiser `β̂_cgmm` of the GMM criterion `J`
subject to `r(β) = 0` (13.23) has `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with `V_cgmm` of (13.18).
(Hansen Chapter 8's `theorem_8_10` applied to `β̂ = β̂_gmm` and `Ĥ = Q̂'ŴQ̂`, since
`J(β) = J(β̂) + n(β̂ − β)'Ĥ(β̂ − β)` when `Ĥ` is nonsingular, an event of probability tending to
one.) -/
theorem theorem_13_11 [NeZero p] [IsProbabilityMeasure P] (h : Assumption122 P Yp Xp Zp βp)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) (hWpsd : ∀ n ω, (What n ω).PosSemidef)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp βp)) {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hβtm : ∀ n, Measurable (βt n))
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      gmmJ Yp Xp Zp What n ω (βt n ω) ≤ gmmJ Yp Xp Zp What n ω θ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - βp)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (sandwich (sigmaXZ P Zp Xp) W (smatG P Yp Xp Zp βp))
        ((sigmaXZ P Zp Xp).transpose * W * sigmaXZ P Zp Xp) (gm_jacobian (Dr (ofLp βp)))ᵀ)) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have h82 := grest_assumption82 h.base hWm hW hWpd
  set H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => (sxz Zp Xp n ω).transpose * What n ω * sxz Zp Xp n ω with hHdef
  have hHm : ∀ n, Measurable (H n) := h82.meas
  -- the good events
  set Gd : ℕ → Set Ω := fun n => {ω | (H n ω).det ≠ 0} with hGd
  have hGm : ∀ n, MeasurableSet (Gd n) := fun n =>
    ((continuous_id.matrix_det).measurable.comp (hHm n)) (measurableSet_singleton 0).compl
  have hGc : Tendsto (fun n => P (Gd n)ᶜ) atTop (𝓝 0) := by
    have := review_3_4_5 (gset_plim_sxz (asy_gmmAssumptions h.base)) hW
      (gdist_QWQ_posDef h.base hWpd).det_pos.ne'
    refine this.congr fun n => ?_
    congr 1
    ext ω
    simp [hGd, H]
  -- the modified unrestricted estimator
  set bh : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => if (H n ω).det ≠ 0 then gmmEst Yp Xp Zp What n ω else βt n ω with hbh
  have hbm : ∀ n, Measurable (bh n) := fun n =>
    Measurable.ite (hGm n) (gset_measurable_gmmEst hy hX hZ hWm n) (hβtm n)
  have hclt := grest_tendsto_of_eqOn (V := fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - βp))
    (theorem_13_3 h hWm hW hWpd).2 Gd hGc
    (fun n ω hω => by
      have hω' : (H n ω).det ≠ 0 := hω
      simp [hbh, hω'])
    (fun n => (((hbm n).sub measurable_const).const_smul (√(n : ℝ))).aemeasurable)
  have hHs : ∀ n ω, (H n ω)ᵀ = H n ω := fun n ω => by
    have := (hWpsd n ω).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    simp only [hHdef, Matrix.transpose_mul, Matrix.transpose_transpose, this, Matrix.mul_assoc]
  have hHpsd : ∀ n ω, (H n ω).PosSemidef := fun n ω => by
    have := (hWpsd n ω).conjTranspose_mul_mul_same (sxz Zp Xp n ω)
    simpa [hHdef, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  refine theorem_8_10 (gdist_vbeta_posDef h hWpd).posSemidef hclt
    (fun n => (hbm n).aemeasurable) h82 hHs h83 (fun n => (hβtm n).aemeasurable)
    fun n ω => ⟨(hmin n ω).1, fun θ hθ => ?_⟩
  by_cases hg : (H n ω).det ≠ 0
  · -- on the good event the criterion is `J(β̂) + n(β̂ − θ)'Ĥ(β̂ − θ)`
    have hb : bh n ω = gmmEst Yp Xp Zp What n ω := by simp [hbh, hg]
    have hn : (n : ℝ) ≠ 0 := by
      rintro hn0
      have hn0' : n = 0 := by exact_mod_cast hn0
      subst hn0'
      apply hg
      simp [hHdef, sxz, sampleMeanMat]
    have hn' : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
    have hWs : (What n ω).transpose = What n ω := by
      have := (hWpsd n ω).isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hJ := (hmin n ω).2 θ hθ
    rw [grest_gmmJ_eq, grest_gmmJ_eq, galg_jStat_decomp _ _ _ hWs hg,
      galg_jStat_decomp _ _ _ hWs hg (d := θ)] at hJ
    have e1 := (mul_le_mul_iff_of_pos_left hn').1 ((add_le_add_iff_left _).1 hJ)
    rw [galg_inner_eq, galg_inner_eq] at e1
    rw [hb]
    exact e1
  · -- off the good event `β̂ := β̃`, so the left side is zero
    have hb : bh n ω = βt n ω := by simp [hbh, hg]
    rw [hb, sub_self]
    simpa using (hHpsd n ω).dotProduct_mulVec_nonneg (ofLp (βt n ω - θ))

/-- Hansen, Theorem 13.11 with `Ŵ = Ω̂⁻¹` (p. 426): `V_cgmm` is (13.20) with
`R = ∂r(β)'/∂β`. -/
theorem theorem_13_11_efficient [NeZero p] [IsProbabilityMeasure P]
    (h : Assumption122 P Yp Xp Zp βp) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hSm : ∀ n, Measurable (Shat n)) (hS : PlimMat P Shat (smatG P Yp Xp Zp βp))
    (hSpsd : ∀ n ω, (Shat n ω).PosSemidef)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp βp)) {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hβtm : ∀ n, Measurable (βt n))
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      gmmJ Yp Xp Zp (fun n ω => (Shat n ω)⁻¹) n ω (βt n ω) ≤
        gmmJ Yp Xp Zp (fun n ω => (Shat n ω)⁻¹) n ω θ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - βp)) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV ((sigmaXZ P Zp Xp).transpose * (smatG P Yp Xp Zp βp)⁻¹ *
        sigmaXZ P Zp Xp)⁻¹ (gm_jacobian (Dr (ofLp βp)))ᵀ)) := by
  have hOi := h.omega_posDef.inv
  have hG := gdist_QWQ_posDef h.base hOi
  have hV := hG.inv
  have hR : (gm_jacobian (Dr (ofLp βp)))ᵀ.rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_transpose, Fintype.card_fin]
    exact h83.rank
  have hRV := (md_RWR_posDef hV hR).det_pos.ne'
  have h11 := theorem_13_11 h (fun n => setup_measurable_inv.comp (hSm n))
    (cmt_plimMat_inv hS h.omega_posDef.det_pos.ne') hOi (fun n ω => (hSpsd n ω).inv) h83 hβtm
    hmin
  rw [geff_sandwich_inv _ h.omega_posDef.det_pos.ne' hG.det_pos.ne',
    grest_inv_inv hG.det_pos.ne', ← grest_inv_inv hG.det_pos.ne'] at h11
  have e := exercise_8_14 hV.det_pos.ne' _ hRV
  rw [← grest_inv_inv hG.det_pos.ne'] at e
  rwa [e] at h11

/-! ### §§13.17–13.18: constrained and multivariate regression -/

omit [Fintype l] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, §13.17, p. 426: in the projection model (`Z = X`, just identified) the GMM estimator is
least squares for every nonsingular `W`, and the efficient constrained GMM estimator, whose weight
is `Ĥ = Q̂'Ω̂⁻¹Q̂ = V̂_β⁻¹` with `V̂_β = Q̂⁻¹Ω̂Q̂'⁻¹`, is efficient minimum distance. -/
theorem grest_constrained_regression {m : Type*} [Fintype m] (X : Matrix m k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {W : Matrix k k ℝ} (hW : W.det ≠ 0) (Y : m → ℝ)
    {Qh Om : Matrix k k ℝ} (hQh : Qh.det ≠ 0) (hOm : Om.det ≠ 0) :
    gmmData X X W Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧
      Qhᵀ * Om⁻¹ * Qh = (Qh⁻¹ * Om * Qhᵀ⁻¹)⁻¹ := by
  refine ⟨glin_just X X hX hW Y, ?_⟩
  have hQu : IsUnit Qh.det := isUnit_iff_ne_zero.2 hQh
  have hQt : IsUnit Qhᵀ.det := by rwa [Matrix.det_transpose]
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hQt,
    Matrix.nonsing_inv_nonsing_inv _ hQu, Matrix.mul_assoc]

omit [Fintype l] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, (13.24)–(13.25), p. 426: the multivariate regression moment conditions
`E[X̄'(Y − X̄β)] = 0` are just identified (`k` moments, `k` parameters), so for every nonsingular
weight `W` the GMM estimator solves `X̄'(Y − X̄β̂) = 0` and equals multivariate least squares
`(X̄'X̄)⁻¹X̄'Y` (here `X̄` is the stacked `nm × k` regressor matrix). -/
theorem grest_mvreg_ols {m : Type*} [Fintype m] (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    {W : Matrix k k ℝ} (hW : W.det ≠ 0) (Y : m → ℝ) :
    gmmData X X W Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧ Xᵀ *ᵥ (Y - X *ᵥ gmmData X X W Y) = 0 := by
  have h := glin_just X X hX hW Y
  refine ⟨h, ?_⟩
  rw [h]
  exact (mme_ols X hX Y _).2 rfl

omit [Fintype l] [DecidableEq l] in
/-- Hansen, (13.26), p. 427: in multivariate regression the restricted GMM estimator is
`β̂_ols − (X̄'X̄WX̄'X̄)⁻¹R(R'(X̄'X̄WX̄'X̄)⁻¹R)⁻¹(R'β̂_ols − c)`, which depends on `W`; with the
one-step weight `W = (X̄'X̄)⁻¹` it is constrained least squares
`β̂_ols − (X̄'X̄)⁻¹R(R'(X̄'X̄)⁻¹R)⁻¹(R'β̂_ols − c)`. -/
theorem grest_mvreg_one_step {m : Type*} [Fintype m] (X : Matrix m k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (b : k → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    mdCoef b ((Xᵀ * X)ᵀ * (Xᵀ * X)⁻¹ * (Xᵀ * X)) R c = mdCoef b (Xᵀ * X) R c := by
  have hu : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.2 hX
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

end Hansen.GMM
