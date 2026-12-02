/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Criterion
import HANHypothesisTesting.TTests
import HANRestrictedEstimation.Nonlinear
import HAYLargeSampleTheory.ExercisesB

/-!
# Asymptotic null distributions of the criterion-based statistics

Hansen, *Econometrics* (2022), §§9.12–9.15, pp. 232–236: **Theorem 9.4** (`theorem_9_4`),
**Theorem 9.5** (`theorem_9_5`), the limit part of **Theorem 9.6** (`theorem_9_6_asymptotic`)
and **Theorem 9.7** (`theorem_9_7`), for linear hypotheses `H₀ : R'β = θ₀`.

Method: by the algebra of `Criterion` the efficient minimum distance statistic `J*`, the
homoskedastic statistic `J⁰` and the Hausman statistic `H` coincide with the corresponding Wald
statistic whenever the estimated covariance matrices are nonsingular; that event has probability
tending to one (the limits are positive definite), so the statistics inherit the `χ²_q` limit of
Theorems 9.2–9.3 (`crit_tendsto_of_eqOn`, a Slutsky step).

Not formalised: the nonlinear-hypothesis cases of Theorems 9.4, 9.5 and 9.7. Hansen's proof
(p. 233) uses the expansion (8.54) `√n(β̂ − β̃) = Ŵ⁻¹R̂(R*'Ŵ⁻¹R̂)⁻¹R*'√n(β̂ − β)` jointly with
`√n(β̂ − β)`; Hansen Ch 8 proves Theorem 8.10 (the marginal limit of `√n(β̃ − β)`) but this joint
expansion only inside that proof.

Assumptions: as in Hansen Ch 8 (Theorems 8.9 and (8.37)) the asymptotic covariance `V_β` is taken
positive definite, and the covariance estimator `V̂_β` is any consistent, measurable, symmetric one
(HC0–HC3 qualify).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares Hansen.RestrictedEstimation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-! ### Tools -/

/-- Transfer of a limit law: if `W →d ν`, `J = W` on events `Gₙ` and `P[Gₙᶜ] → 0`, then
`J →d ν`. -/
theorem crit_tendsto_of_eqOn [IsProbabilityMeasure P] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {W J : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop id (fun _ => P) ν) (G : ℕ → Set Ω)
    (hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0)) (heq : ∀ n, ∀ ω ∈ G n, J n ω = W n ω)
    (hJ : ∀ n, AEMeasurable (J n) P) : TendstoInDistribution J atTop id (fun _ => P) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub J id hW ?_ hJ
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  intro hωG
  change ε ≤ dist ((J - W) n ω) ((0 : ℕ → Ω → ℝ) n ω) at hω
  simp [heq n ω hωG] at hω
  linarith

/-- If `Aₙ →p A₀` with `det A₀ ≠ 0` then `P[det Aₙ = 0] → 0`. -/
theorem crit_prob_det_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (h0 : A₀.det ≠ 0) :
    Tendsto (fun n => P {ω | (A n ω).det = 0}) atTop (𝓝 0) :=
  nl_prob_eq_zero (nl_plim_det hA) h0

/-- `P[Eₙ ∪ Fₙ] → 0` when `P[Eₙ] → 0` and `P[Fₙ] → 0`. -/
theorem crit_prob_union {E F : ℕ → Set Ω}
    (hE : Tendsto (fun n => P (E n)) atTop (𝓝 0)) (hF : Tendsto (fun n => P (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => P (E n ∪ F n)) atTop (𝓝 0) := by
  have h := hE.add hF
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_union_le _ _

/-- A constant random matrix converges in probability to itself. -/
theorem crit_plim_const {ι κ : Type*} (A : Matrix ι κ ℝ) :
    PlimMat P (fun _ _ => A) A := fun _ _ =>
  modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [DecidableEq q] in
/-- `⟨u, v⟩ = u ⬝ᵥ v` on `EuclideanSpace`. -/
theorem crit_inner_toLp (u v : q → ℝ) :
    inner ℝ (toLp 2 u : EuclideanSpace ℝ q) (toLp 2 v) = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Measurability of `ω ↦ A(ω)v(ω)`. -/
theorem crit_measurable_mulVec {A : Ω → Matrix q k ℝ} {v : Ω → k → ℝ}
    (hA : Measurable A) (hv : Measurable v) : Measurable fun ω => A ω *ᵥ v ω :=
  measurable_pi_iff.mpr fun i => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => hA.eval_matrix.mul (measurable_pi_apply j |>.comp hv)

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Measurability of `ω ↦ u(ω) ⬝ᵥ v(ω)`. -/
theorem crit_measurable_dot {u v : Ω → k → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun ω => u ω ⬝ᵥ v ω := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply j |>.comp hu).mul (measurable_pi_apply j |>.comp hv)

/-- The minimum distance statistic with a measurable weight is measurable. -/
theorem crit_measurable_mdJ {b : Ω → k → ℝ} (hb : Measurable b)
    {W : Ω → Matrix k k ℝ} (hW : Measurable W) (R : Matrix k q ℝ) (c : q → ℝ) (nn : ℝ) :
    Measurable fun ω => mdJ nn (b ω) (W ω) (mdCoef (b ω) (W ω) R c) := by
  have hM : Measurable fun ω => (W ω)⁻¹ * R * (Rᵀ * (W ω)⁻¹ * R)⁻¹ :=
    (asy_measurable_mdM R).comp hW
  have hd : Measurable fun ω => Rᵀ *ᵥ b ω - c :=
    (crit_measurable_mulVec measurable_const hb).sub measurable_const
  have hx : Measurable fun ω => b ω - mdCoef (b ω) (W ω) R c := by
    simp only [mdCoef, sub_sub_cancel]
    exact crit_measurable_mulVec hM hd
  simp only [mdJ]
  exact measurable_const.mul (crit_measurable_dot hx (crit_measurable_mulVec hW hx))

omit mΩ in
/-- The Wald statistic of a linear hypothesis, in plain vector form. -/
theorem crit_wald_linear_eq (R : Matrix k q ℝ) (c : q → ℝ)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    waldTheta (mulVecE Rᵀ) (fun _ => Rᵀ) y x Vhat (toLp 2 c) n ω =
      (n : ℝ) * ((Rᵀ *ᵥ ofLp (olsB y x n ω) - c) ⬝ᵥ
        ((Rᵀ * Vhat n ω * R)⁻¹ *ᵥ (Rᵀ *ᵥ ofLp (olsB y x n ω) - c))) := by
  rw [ttest_wald_linear, transpose_transpose]
  congr 1
  rw [← crit_inner_toLp]
  rfl

/-! ### Theorem 9.4 -/

/-- Hansen, **Theorem 9.4** (p. 233), for linear hypotheses: under Assumptions 7.2 and 8.1
(`R'β = θ₀`, `R` of rank `q`, which is Assumption 7.3 for `r(β) = R'β`), with `V_β > 0` and a
consistent, measurable, symmetric `V̂_β`, the efficient minimum distance statistic
`J* = n(β̂ − β̃_emd)'V̂_β⁻¹(β̂ − β̃_emd)` satisfies `J* →d χ²_q`. -/
theorem theorem_9_4 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    (hV0 : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) {Vhat : ℕ → Ω → Matrix k k ℝ}
    (hV : PlimMat P Vhat (avar P y x (projCoef P y x))) (hVm : ∀ n, Measurable (Vhat n))
    (hVs : ∀ n ω, (Vhat n ω)ᵀ = Vhat n ω) :
    TendstoInDistribution (fun (n : ℕ) ω => mdJ (n : ℝ) (ofLp (olsB y x n ω)) (Vhat n ω)⁻¹
      (mdCoef (ofLp (olsB y x n ω)) (Vhat n ω)⁻¹ R c)) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  set V := avar P y x (projCoef P y x)
  have hA := setup_olsAssumptions h.toAssumption71
  have hRt : Rᵀ.rank = Fintype.card q := by rw [rank_transpose, h81.rank]
  have h3 := func_linear_assumption73 Rᵀ hRt (projCoef P y x)
  have hRVR : (Rᵀ * V * R).PosDef := md_RWR_posDef hV0 h81.rank
  have h4 : ((fun _ => Rᵀ) (projCoef P y x) * V * ((fun _ => Rᵀ) (projCoef P y x))ᵀ).PosDef := by
    simp only [transpose_transpose]
    exact hRVR
  have hθ : mulVecE Rᵀ (projCoef P y x) = toLp 2 c := by
    rw [← h81.constraint]
    rfl
  have hW := theorem_7_13 h h3 h4 hV hVm
  rw [hθ] at hW
  set G : ℕ → Set Ω := fun n => {ω | (Vhat n ω).det ≠ 0 ∧ (Rᵀ * Vhat n ω * R).det ≠ 0}
  have hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0) := by
    have h1 := crit_prob_det_zero hV hV0.det_pos.ne'
    have h2 := crit_prob_det_zero (A := fun n ω => Rᵀ * Vhat n ω * R)
      (cmt_plimMat_mul (cmt_plimMat_mul (crit_plim_const Rᵀ) hV) (crit_plim_const R))
      hRVR.det_pos.ne'
    refine (crit_prob_union h1 h2).congr fun n => ?_
    congr 1
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_not]
  refine crit_tendsto_of_eqOn hW G hG (fun n ω hω => ?_) fun n => ?_
  · rw [crit_wald_linear_eq, crit_jStar_eq_wald _ _ (hVs n ω) hω.1 R hω.2 c]
  · exact (crit_measurable_mdJ ((WithLp.measurable_ofLp 2 _).comp
      (setup_measurable_olsB hA.meas_y hA.meas_x n))
      (setup_measurable_inv.comp (hVm n)) R c _).aemeasurable

/-! ### Theorem 9.5 -/

/-- Hansen, **Theorem 9.5** (p. 234), for linear hypotheses: under Assumptions 7.2 and 8.1 and
`E[e² | X] = σ² > 0`, the homoskedastic minimum distance statistic
`J⁰ = J⁰(β̃_cls)`, with criterion `J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)/s²` (Ŵ = Q̂_XX/s²), satisfies
`J⁰ →d χ²_q`. -/
theorem theorem_9_5 [Nonempty k] [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω => mdJ (n : ℝ) (ofLp (olsB y x n ω))
      ((olsS2L y x n ω)⁻¹ • sxx x n ω)
      (mdCoef (ofLp (olsB y x n ω)) ((olsS2L y x n ω)⁻¹ • sxx x n ω) R c)) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  obtain ⟨hav, -⟩ := inf_homo_posDef h h27 (Rt := (1 : Matrix k k ℝ)) Matrix.rank_one
  have hV0 : (avar P y x (projCoef P y x)).PosDef := by
    rw [hav]
    exact h.posDef.inv.smul h27.1
  have hE := (homo_integral_sq (hA.meas_x 0) h27).2
  set Vh : ℕ → Ω → Matrix k k ℝ := fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹
  have hV : PlimMat P Vh (avar P y x (projCoef P y x)) := by
    have h1 := theorem_7_5 h.toAssumption71
    rw [hE] at h1
    rw [hav]
    exact h1
  have hVm : ∀ n, Measurable (Vh n) := fun n =>
    (homo_measurable_s2 hA.meas_y hA.meas_x n).smul
      (setup_measurable_inv.comp (setup_measurable_sxx hA.meas_x n))
  have hVs : ∀ n ω, (Vh n ω)ᵀ = Vh n ω := fun n ω => by
    simp only [Vh, transpose_smul, transpose_nonsing_inv, exb_sxx_transpose]
  have hJ := theorem_9_4 h hV0 h81 hV hVm hVs
  set G : ℕ → Set Ω := fun n => {ω | olsS2L y x n ω ≠ 0 ∧ (sxx x n ω).det ≠ 0}
  have hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0) := by
    have hs : TendstoInMeasure P (olsS2L y x) atTop (fun _ => σ2) := by
      have h1 := (theorem_7_4 h.toAssumption71).2
      rwa [hE] at h1
    have h1 := nl_prob_eq_zero hs h27.1.ne'
    have h2 := crit_prob_det_zero (setup_plim_sxx hA) h.posDef.det_pos.ne'
    refine (crit_prob_union h1 h2).congr fun n => ?_
    congr 1
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_not]
  refine crit_tendsto_of_eqOn hJ G hG (fun n ω hω => ?_) fun n => ?_
  · have hw : (olsS2L y x n ω)⁻¹ • sxx x n ω = (Vh n ω)⁻¹ := by
      simp only [Vh]
      rw [ttest_inv_smul hω.1, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hω.2)]
    rw [hw]
  · exact (crit_measurable_mdJ ((WithLp.measurable_ofLp 2 _).comp
      (setup_measurable_olsB hA.meas_y hA.meas_x n))
      ((homo_measurable_s2 hA.meas_y hA.meas_x n).inv.smul (setup_measurable_sxx hA.meas_x n))
      R c _).aemeasurable

/-! ### Theorem 9.6 -/

/-- Hansen, **Theorem 9.6** (p. 235), limit part: under Assumption 7.2, `E[e² | X] = σ² > 0` and
a linear `H₀ : R'β = θ₀` (Assumption 7.3 for `r(β) = R'β`), the F statistic `F = W⁰/q`
satisfies `F →d χ²_q/q`. (`F = W⁰/q` is the algebraic `theorem_9_6`.) -/
theorem theorem_9_6_asymptotic [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) :
    TendstoInDistribution (fun n ω => waldTheta r Rf y x
        (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹) (r (projCoef P y x)) n ω /
          Fintype.card q) atTop (fun z => z / Fintype.card q) (fun _ => P)
      (chiSq (Fintype.card q)) :=
  (theorem_7_14 h h3 h27).continuous_comp (continuous_id.div_const _)

/-! ### Theorem 9.7 -/

/-- Hansen, **Theorem 9.7** (p. 236), for linear hypotheses: under Assumptions 7.2 and 8.1, with
`V_β > 0` and a consistent, measurable, symmetric `V̂_β`, the Hausman statistic
`H = n(β̂ − β̃_emd)'R(R'V̂_βR)⁻¹R'(β̂ − β̃_emd)` satisfies `H →d χ²_q`. (By
`crit_hausman_eq_wald`, `H` is also the statistic with any generalised inverse of
`avar(β̂ − β̃_emd)`, in particular the Moore–Penrose inverse.) -/
theorem theorem_9_7 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    (hV0 : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) {Vhat : ℕ → Ω → Matrix k k ℝ}
    (hV : PlimMat P Vhat (avar P y x (projCoef P y x))) (hVm : ∀ n, Measurable (Vhat n))
    (hVs : ∀ n ω, (Vhat n ω)ᵀ = Vhat n ω) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) *
      ((ofLp (olsB y x n ω) - mdCoef (ofLp (olsB y x n ω)) (Vhat n ω)⁻¹ R c) ⬝ᵥ
        ((R * (Rᵀ * Vhat n ω * R)⁻¹ * Rᵀ) *ᵥ
          (ofLp (olsB y x n ω) - mdCoef (ofLp (olsB y x n ω)) (Vhat n ω)⁻¹ R c)))) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hRVR : (Rᵀ * avar P y x (projCoef P y x) * R).PosDef := md_RWR_posDef hV0 h81.rank
  have hJ := theorem_9_4 h hV0 h81 hV hVm hVs
  set G : ℕ → Set Ω := fun n => {ω | (Vhat n ω).det ≠ 0 ∧ (Rᵀ * Vhat n ω * R).det ≠ 0}
  have hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0) := by
    have h1 := crit_prob_det_zero hV hV0.det_pos.ne'
    have h2 := crit_prob_det_zero (A := fun n ω => Rᵀ * Vhat n ω * R)
      (cmt_plimMat_mul (cmt_plimMat_mul (crit_plim_const Rᵀ) hV) (crit_plim_const R))
      hRVR.det_pos.ne'
    refine (crit_prob_union h1 h2).congr fun n => ?_
    congr 1
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_not]
  refine crit_tendsto_of_eqOn hJ G hG (fun n ω hω => ?_) fun n => ?_
  · obtain ⟨-, h2⟩ := crit_hausman_eq_wald (n : ℝ) (ofLp (olsB y x n ω)) (hVs n ω) hω.1 R hω.2 c
      (mp_hausman_reflexive (Vhat n ω) R hω.2).1
    rw [h2, crit_jStar_eq_wald _ _ (hVs n ω) hω.1 R hω.2 c]
  · have hb : Measurable fun ω => ofLp (olsB y x n ω) :=
      (WithLp.measurable_ofLp 2 _).comp (setup_measurable_olsB hA.meas_y hA.meas_x n)
    have hW : Measurable fun ω => (Vhat n ω)⁻¹ := setup_measurable_inv.comp (hVm n)
    have hM : Measurable fun ω => ((Vhat n ω)⁻¹)⁻¹ * R * (Rᵀ * ((Vhat n ω)⁻¹)⁻¹ * R)⁻¹ :=
      (asy_measurable_mdM R).comp hW
    have hd : Measurable fun ω => Rᵀ *ᵥ ofLp (olsB y x n ω) - c :=
      (crit_measurable_mulVec measurable_const hb).sub measurable_const
    have hx : Measurable fun ω =>
        ofLp (olsB y x n ω) - mdCoef (ofLp (olsB y x n ω)) (Vhat n ω)⁻¹ R c := by
      simp only [mdCoef, sub_sub_cancel]
      exact crit_measurable_mulVec hM hd
    have hG' : Measurable fun ω => R * (Rᵀ * Vhat n ω * R)⁻¹ * Rᵀ :=
      setup_measurable_matMul (setup_measurable_matMul measurable_const
        (setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
          measurable_const (hVm n)) measurable_const))) measurable_const
    exact (measurable_const.mul (crit_measurable_dot hx
      (crit_measurable_mulVec hG' hx))).aemeasurable

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorems 9.4 and 9.7**: the heteroskedastic design of Hansen Ch 7 (`X = Z`,
`Y = ZU`) with `R = 1`, `θ₀ = 0` and the (constant, consistent, symmetric) estimator
`V̂_β = V_β` satisfies every hypothesis. -/
theorem crit_instance_9_4 :
    Assumption72 insthP insthY insthX ∧
      (avar insthP insthY insthX (projCoef insthP insthY insthX)).PosDef ∧
      Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef insthP insthY insthX) 0 ∧
      PlimMat insthP (fun _ _ => avar insthP insthY insthX (projCoef insthP insthY insthX))
        (avar insthP insthY insthX (projCoef insthP insthY insthX)) ∧
      (avar insthP insthY insthX (projCoef insthP insthY insthX))ᵀ =
        avar insthP insthY insthX (projCoef insthP insthY insthX) := by
  obtain ⟨h72, -, h74⟩ := insth_assumption74
  have hpd : (avar insthP insthY insthX (projCoef insthP insthY insthX)).PosDef := by
    simpa using h74
  refine ⟨h72, hpd, ⟨Matrix.rank_one, ?_⟩, crit_plim_const _,
    (loewner_isHermitian_iff _).mp hpd.isHermitian⟩
  rw [insth_projCoef]
  simp

/-- **Non-vacuity of Theorem 9.5**: Hayashi Ch 2's regression of i.i.d. `N(0, 1)` observations on
a constant, with `R = 1` and `θ₀ = 0`. -/
theorem crit_instance_9_5 :
    Assumption72 instP instY instX ∧
      Assumption27 instP instY instX (projCoef instP instY instX) 1 ∧
      Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef instP instY instX) 0 := by
  obtain ⟨h72, h27, -⟩ := insto_homoskedastic
  refine ⟨h72, h27, Matrix.rank_one, ?_⟩
  rw [insto_projCoef]
  simp

end Hansen.HypothesisTesting
