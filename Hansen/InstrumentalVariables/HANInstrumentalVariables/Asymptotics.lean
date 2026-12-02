/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Homoskedasticity
import HAYSingleEquationGMM.EstimatingS
import HAYSingleEquationGMM.Testing
import HANAsymptoticLeastSquares.Functions
import HANHypothesisTesting.TTests
import HANInstrumentalVariables.Identification

/-!
# Asymptotic theory of 2SLS (Hansen §§12.15–12.21)

Hansen, *Econometrics* (2022), §§12.15–12.21, pp. 351–359: Assumptions 12.1–12.2 and
Theorems 12.1–12.6.

Setting: the i.i.d. sequence `(Yᵢ, Xᵢ, Zᵢ)` (in Hayashi's order `(yᵢ, zᵢ, xᵢ)`: Hansen's regressors
`X` are Hayashi's `z`, Hansen's instruments `Z` are Hayashi's `x`). The 2SLS estimator is
Hayashi's `tsls y X Z = (S_zx'S_zz⁻¹S_zx)⁻¹S_zx'S_zz⁻¹s_zy` (Hansen's (12.29) in moment form),
`Q_ZX = E[ZX'] = sigmaXZ P Z X`, `Q_ZZ = E[ZZ'] = sigmaXX P Z`, `Ω = E[ZZ'e²] = smatG`.

Proposal decision 1: Hansen's i.i.d. theorems are corollaries of Hayashi's ergodic stationary
Propositions 3.1–3.4 and 3.9 (`Hayashi.SingleEquationGMM`). The bridge: under Assumption 12.1
the data are ergodic stationary (F5 `erg_randomSample`) and satisfy Hayashi's Assumptions 3.1–3.4
(`asy_gmmAssumptions`); under Assumption 12.2 the products `Zᵢeᵢ` are an i.i.d. mean-zero (hence
m.d.s., Hayashi's `inst_mdsVec_of_iid`) sequence with finite second moments and `Ω > 0`, which is
Hayashi's Assumption 3.5 (`asy_assumption35`), and the fourth moments give Assumption 3.6
(`asy_assumption36`).

* **Theorem 12.1** (`theorem_12_1`), **Theorem 12.2** (`theorem_12_2`), with the homoskedastic
  simplification `V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` (`asy_homoskedastic`);
* **Theorem 12.3** (`theorem_12_3`): `V̂_β →p V_β` and `V̂⁰_β →p V⁰_β`, the latter without
  homoskedasticity (`V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹E[e²]`);
* **Theorems 12.4–12.6** (`theorem_12_4`, `theorem_12_5`, `theorem_12_6`): consistency,
  asymptotic normality and the Wald test for `θ = r(β)` under Hansen's Assumption 7.3
  (`Hansen.AsymptoticLeastSquares.Assumption73`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares
open Hansen.HypothesisTesting
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Assumptions 12.1 and 12.2 -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 12.1** (p. 351): (1) `(Yᵢ, Xᵢ, Zᵢ)` i.i.d.; (2) `E Y² < ∞`;
(3) `E‖X‖² < ∞`; (4) `E‖Z‖² < ∞`; (5) `E[ZZ'] > 0`; (6) `rank E[ZX'] = k`; (7) `E[Ze] = 0`,
`e = Y − X'β`. -/
structure Assumption121 : Prop where
  /-- 12.1.1: a random sample. -/
  sample : RandomSample P (fun t ω => (y t ω, X t ω, Z t ω))
  /-- 12.1.2: `E Y² < ∞`. -/
  y_sq : MemLp (y 0) 2 P
  /-- 12.1.3: `E‖X‖² < ∞`. -/
  x_sq : MemLp (X 0) 2 P
  /-- 12.1.4: `E‖Z‖² < ∞`. -/
  z_sq : MemLp (Z 0) 2 P
  /-- 12.1.5: `E[ZZ'] > 0`. -/
  posDef : (sigmaXX P Z).PosDef
  /-- 12.1.6: `rank E[ZX'] = k`. -/
  rank : (sigmaXZ P Z X).rank = Fintype.card k
  /-- 12.1.7: `E[Ze] = 0`. -/
  orth : ∀ a, ∫ ω, Z 0 ω a * olsErr y X β 0 ω ∂P = 0

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 12.2** (p. 353): Assumption 12.1 and (1) `E Y⁴ < ∞`;
(2) `E‖X‖⁴ < ∞`; (3) `E‖Z‖⁴ < ∞`; (4) `Ω = E[ZZ'e²] > 0`. -/
structure Assumption122 : Prop where
  /-- Assumption 12.1. -/
  base : Assumption121 P y X Z β
  /-- 12.2.1: `E Y⁴ < ∞`. -/
  y_four : MemLp (y 0) 4 P
  /-- 12.2.2: `E‖X‖⁴ < ∞`. -/
  x_four : MemLp (X 0) 4 P
  /-- 12.2.3: `E‖Z‖⁴ < ∞`. -/
  z_four : MemLp (Z 0) 4 P
  /-- 12.2.4: `Ω = E[ZZ'e²] > 0`. -/
  omega_posDef : (smatG P y X Z β).PosDef

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- The variables of a random sample `(Yᵢ, Xᵢ, Zᵢ)` are measurable. -/
theorem asy_meas (hS : RandomSample P (fun t ω => (y t ω, X t ω, Z t ω))) :
    (∀ t, Measurable (y t)) ∧ (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Z t)) :=
  ⟨fun t => measurable_fst.comp (hS.measurable t),
    fun t => measurable_fst.comp (measurable_snd.comp (hS.measurable t)),
    fun t => measurable_snd.comp (measurable_snd.comp (hS.measurable t))⟩

omit [DecidableEq k] [DecidableEq l] in
/-- The structural error `e = Y − X'β` is square integrable under Assumption 12.1. -/
theorem asy_err_memLp (h : Assumption121 P y X Z β) : MemLp (olsErr y X β 0) 2 P :=
  setup_err_memLp h.y_sq h.x_sq β

omit [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.1, Hayashi's Assumptions 3.1–3.4 hold (i.i.d. data are ergodic
stationary, F5's `erg_randomSample`; `E[Zᵢeᵢ] = 0` for every `i` by identical distribution). -/
theorem asy_gmmAssumptions [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) :
    GMMAssumptions P y X Z β := by
  obtain ⟨hy, hx, hz⟩ := asy_meas h.sample
  obtain ⟨hst, herg⟩ := erg_randomSample h.sample
  refine ⟨hy, hx, hz, hst, herg, fun a b =>
    (setup_coord_memLp h.z_sq a).integrable_mul (setup_coord_memLp h.x_sq b),
    memLp_one_iff_integrable.1 ((asy_err_memLp h).smul h.z_sq), fun t a => ?_, h.rank⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k × EuclideanSpace ℝ l =>
      w.2.2 a * (w.1 - inner ℝ w.2.1 β) :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp measurable_snd)).mul
      (measurable_fst.sub (((continuous_fst.comp continuous_snd).inner
        continuous_const).measurable))
  have h1 := ((h.sample.identDistrib t).comp hf).integral_eq
  simp only [Function.comp_def] at h1
  simp only [olsErr]
  rw [h1]
  exact h.orth a

omit [DecidableEq k] [DecidableEq l] in
/-- `e ∈ L⁴` under Assumption 12.2 (Minkowski, Hansen p. 354). -/
theorem asy_err_memLp_four (h : Assumption122 P y X Z β) : MemLp (olsErr y X β 0) 4 P := by
  have hb : MemLp (fun ω => inner ℝ (X 0 ω) β) 4 P := by
    have h1 := memLp_finsetSum' (μ := P) (p := 4) Finset.univ
      (f := fun a ω => β a * X 0 ω a) fun a _ => (setup_coord_memLp h.x_four a).const_mul _
    convert h1 using 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
  exact h.y_four.sub hb

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, p. 354: `E‖Ze‖² ≤ (E‖Z‖⁴)^{1/2}(E e⁴)^{1/2} < ∞` (Cauchy–Schwarz). -/
theorem asy_g_memLp_two (h : Assumption122 P y X Z β) : MemLp (gmmG y X Z β 0) 2 P := by
  have := setup_holder_four
  exact (asy_err_memLp_four h).smul h.z_four

omit [DecidableEq k] in
/-- Under Assumption 12.2, Hayashi's Assumption 3.5: `Zᵢeᵢ` is i.i.d. with mean zero, hence an
m.d.s. (Hayashi's `inst_mdsVec_of_iid`), with finite second moments and `Ω` nonsingular. -/
theorem asy_assumption35 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    Assumption35 P y X Z β := by
  have hg : RandomSample P (gmmG y X Z β) := h.base.sample.comp (gset_measurable_gmap β)
  refine ⟨⟨_, inst_mdsVec_of_iid hg
    (memLp_one_iff_integrable.1 ((asy_err_memLp h.base).smul h.base.z_sq)) fun a => ?_⟩,
    asy_g_memLp_two h, h.omega_posDef.det_pos.ne'⟩
  simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
  rw [← h.base.orth a]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.2, Hayashi's Assumption 3.6: `E[(ZₐX_b)²] < ∞`. -/
theorem asy_assumption36 (h : Assumption122 P y X Z β) : Assumption36 P X Z := fun a b => by
  have := setup_holder_four
  exact (setup_coord_memLp h.z_four a).mul (setup_coord_memLp h.x_four b)

omit [DecidableEq k] in
/-- `Q_XZQ_ZZ⁻¹Q_ZX` is positive definite under Assumption 12.1 (Hayashi `gasy_QW_posDef`). -/
theorem asy_Q_posDef (h : Assumption121 P y X Z β) :
    ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X).PosDef :=
  gasy_QW_posDef h.posDef.inv h.rank

/-! ### Theorems 12.1–12.3 -/

/-- Hansen, **Theorem 12.1** (Consistency of 2SLS, p. 352): under Assumption 12.1,
`β̂_2sls →p β` (Hayashi's Proposition 3.9(a), `prop_3_9_a`). -/
theorem theorem_12_1 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) :
    TendstoInMeasure P (tsls y X Z) atTop (fun _ => β) :=
  (prop_3_9_a (asy_gmmAssumptions h) h.z_sq h.posDef.det_pos.ne').1

/-- Hansen, **Theorem 12.2** (p. 353): under Assumption 12.2,
`√n(β̂_2sls − β) →d N(0, V_β)` with
`V_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹(Q_XZQ_ZZ⁻¹ΩQ_ZZ⁻¹Q_ZX)(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹` (Hayashi's `sandwich`
with `W = Q_ZZ⁻¹`; Proposition 3.9(a)). -/
theorem theorem_12_2 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β))) :=
  (prop_3_9_a (asy_gmmAssumptions h.base) h.base.z_sq h.base.posDef.det_pos.ne').2
    (asy_assumption35 h)

/-- Hansen, p. 353: `V_β` written out,
`(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹(Q_XZQ_ZZ⁻¹ΩQ_ZZ⁻¹Q_ZX)(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹`, `Q_XZ = Q_ZX'`. -/
theorem asy_vbeta_eq (Qzx : Matrix l k ℝ) (Qzz Om : Matrix l l ℝ) :
    sandwich Qzx Qzz⁻¹ Om = (Qzxᵀ * Qzz⁻¹ * Qzx)⁻¹ * (Qzxᵀ * Qzz⁻¹ * Om * Qzz⁻¹ * Qzx) *
      (Qzxᵀ * Qzz⁻¹ * Qzx)⁻¹ := rfl

/-- Hansen, p. 353: under conditional homoskedasticity `E[e² | Z] = σ²`, `Ω = Q_ZZσ²` and
`V_β = V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` (Hayashi's (3.8.1) and Proposition 3.9(a), with
`prop_3_9_a_efficient`: 2SLS is then efficient GMM). -/
theorem asy_homoskedastic [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    smatG P y X Z β = σ2 • sigmaXX P Z ∧
      sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
        σ2 • ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹ :=
  ⟨eq_3_8_1 ((asy_meas h.base.sample).2.2 0) (asy_g_memLp_two h) h37,
    (prop_3_9_a_efficient (asy_gmmAssumptions h.base) (asy_assumption35 h) h37 h.base.z_sq).2⟩

/-- Hansen, (12.40), p. 355: the heteroskedasticity-robust covariance matrix estimator
`V̂_β = (Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹(Q̂_XZQ̂_ZZ⁻¹Ω̂Q̂_ZZ⁻¹Q̂_ZX)(Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹`,
`Ω̂ = n⁻¹ Σ ZᵢZᵢ'êᵢ²`, `êᵢ = Yᵢ − Xᵢ'β̂_2sls`. -/
noncomputable def vHatTsls (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  sandwich (sxz Z X n ω) (sxx Z n ω)⁻¹ (sHatG y X Z (tsls y X Z) n ω)

/-- `V̂_β` is measurable. -/
theorem asy_measurable_vHat (h : Assumption121 P y X Z β) (n : ℕ) :
    Measurable (vHatTsls y X Z n) := by
  obtain ⟨hy, hx, hz⟩ := asy_meas h.sample
  exact gtest_measurable_sandwich hz hx (fun n => setup_measurable_inv.comp
    (setup_measurable_sxx hz n)) (fun n => gestS_measurable hy hx hz
      (fun n => (homo3_measurable hy hx hz n).1) n) n

/-- Hansen, **Theorem 12.3** (p. 355): under Assumption 12.2, `V̂_β →p V_β` (Hayashi's
Propositions 3.4 and 3.1(c)) and `V̂⁰_β = σ̂²(Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹ →p V⁰_β =
(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹E[e²]` (Hayashi's Proposition 3.2 and the CMT; no homoskedasticity is
needed for this convergence). -/
theorem theorem_12_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    PlimMat P (vHatTsls y X Z) (sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β)) ∧
      PlimMat P (avarTsls y X Z) ((∫ ω, olsErr y X β 0 ω ^ 2 ∂P) •
        ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have hg := asy_gmmAssumptions h.base
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hdet := h.base.posDef.det_pos.ne'
  have hb := theorem_12_1 h.base
  have hW : PlimMat P (fun n ω => (sxx Z n ω)⁻¹) (sigmaXX P Z)⁻¹ :=
    cmt_plimMat_inv (homo3_plim_sxx hg h.base.z_sq) hdet
  have hQ := (asy_Q_posDef h.base).det_pos.ne'
  refine ⟨?_, ?_⟩
  · have hS := prop_3_4 hy hx hz hg.stationary hg.ergodic (asy_assumption36 h)
      (asy_g_memLp_two h) hb
    exact prop_3_1_c hg hW hQ hS
  · have hs := prop_3_2 hy hx hz hg.stationary hg.ergodic h.base.x_sq (asy_err_memLp h.base) hb
    have hA := gset_plim_sxz hg
    have hM : PlimMat P (fun n ω => ((sxz Z X n ω).transpose * (sxx Z n ω)⁻¹ * sxz Z X n ω)⁻¹)
        ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹ :=
      cmt_plimMat_inv (cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hA) hW) hA) hQ
    intro i j
    exact cmt_plim_mul hs (hM i j)

/-! ### Functions of parameters and tests (Theorems 12.4–12.6) -/

/-- Hansen, **Theorem 12.4** (p. 358): under Assumption 12.1, for `r` continuous at `β`,
`θ̂_2sls = r(β̂_2sls) →p θ = r(β)` (Theorem 12.1 and the continuous mapping theorem; Hansen
states it under Assumption 7.3, which includes this continuity). -/
theorem theorem_12_4 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) {F : Type*}
    [PseudoMetricSpace F] {r : EuclideanSpace ℝ k → F} (hr : ContinuousAt r β) :
    TendstoInMeasure P (fun n ω => r (tsls y X Z n ω)) atTop (fun _ => r β) := by
  have hb := theorem_12_1 h
  exact theorem_6_6 (Z := tsls y X Z) (c := β) hb hr

/-- Hansen, **Theorem 12.5** (p. 358): under Assumptions 12.2 and 7.3,
`√n(θ̂_2sls − θ) →d N(0, V_θ)`, `V_θ = R'V_βR` (the delta method, F4 `theorem_6_8_gaussian`), and
`V̂_θ = R̂'V̂_βR̂ →p V_θ`. -/
theorem theorem_12_5 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {q : Type*}
    [Fintype q] [DecidableEq q] {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (h3 : Assumption73 r Rf β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (r (tsls y X Z n ω) - r β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (Rf β *
          sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) * (Rf β).transpose)) ∧
      PlimMat P (fun n ω => Rf (tsls y X Z n ω) * vHatTsls y X Z n ω *
          (Rf (tsls y X Z n ω)).transpose)
        (Rf β * sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) *
          (Rf β).transpose) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hsym : ((sigmaXX P Z)⁻¹).transpose = (sigmaXX P Z)⁻¹ := by
    rw [transpose_nonsing_inv, show (sigmaXX P Z).transpose = sigmaXX P Z from
      h.base.posDef.isHermitian]
  have hV := gtest_sandwich_posDef (sigmaXZ P Z X) hsym (asy_Q_posDef h.base).det_pos.ne'
    h.omega_posDef
  refine ⟨theorem_6_8_gaussian hV.posSemidef (theorem_12_2 h) hG hGR
    fun n => (h3.meas.comp (homo3_measurable hy hx hz n).1).aemeasurable, ?_⟩
  have hb := theorem_12_1 h.base
  have hR : PlimMat P (fun n ω => Rf (tsls y X Z n ω)) (Rf β) := fun i j =>
    theorem_6_6 (Z := tsls y X Z) (c := β) hb (h3.cont i j)
  have hRt : PlimMat P (fun n ω => (Rf (tsls y X Z n ω)).transpose) (Rf β).transpose :=
    fun i j => hR j i
  exact cmt_plimMat_mul (cmt_plimMat_mul hR (theorem_12_3 h).1) hRt

/-- Hansen, **Theorem 12.6** (p. 359): under Assumptions 12.2, 7.3 and `H₀ : θ = θ₀`, the Wald
statistic `W = n(θ̂ − θ₀)'(R̂'V̂_βR̂)⁻¹(θ̂ − θ₀) →d χ²_q`, `P[W > c] → 1 − G_q(c)`, and with
`c` the `1 − α` quantile of `χ²_q` the test has asymptotic size `α` (Hayashi's nonlinear Wald
theorem `gtest_wald_nl`; Hansen Ch 9's `ttest_chiSq_tail`, `ttest_chiSq_cv`). -/
theorem theorem_12_6 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {q : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf β) {θ0 : EuclideanSpace ℝ q} (h0 : r β = θ0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldNLin (fun b => r b - θ0) Rf (tsls y X Z) (vHatTsls y X Z))
        atTop id (fun _ => P) (chiSq (Fintype.card q)) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < waldNLin (fun b => r b - θ0) Rf (tsls y X Z)
        (vHatTsls y X Z) n ω}) atTop (𝓝 (1 - cdf (chiSq (Fintype.card q)) c))) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldNLin (fun b => r b - θ0) Rf (tsls y X Z) (vHatTsls y X Z) n ω}) atTop (𝓝 α) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hsym : ((sigmaXX P Z)⁻¹).transpose = (sigmaXX P Z)⁻¹ := by
    rw [transpose_nonsing_inv, show (sigmaXX P Z).transpose = sigmaXX P Z from
      h.base.posDef.isHermitian]
  have hV := gtest_sandwich_posDef (sigmaXZ P Z X) hsym (asy_Q_posDef h.base).det_pos.ne'
    h.omega_posDef
  have hGs : HasFDerivAt (fun b => r b - θ0) G β := hG.sub_const θ0
  have hW := gtest_wald_nl (fun n => (homo3_measurable hy hx hz n).1) (theorem_12_1 h.base) hV
    (theorem_12_2 h) (theorem_12_3 h).1 (asy_measurable_vHat h.base)
    (h3.meas.sub measurable_const) hGs h3.measR h3.cont hGR h3.rank (by
      change r β - θ0 = 0
      rw [h0, sub_self])
  refine ⟨hW, ttest_chiSq_tail hm hW, ?_⟩
  have h1 := ttest_chiSq_tail hm hW (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

end Hansen.InstrumentalVariables
