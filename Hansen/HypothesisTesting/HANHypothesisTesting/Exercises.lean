/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.LocalPower
import HANHypothesisTesting.Inversion
import HANHypothesisTesting.Score
import HANAsymptoticLeastSquares.ExercisesB

/-!
# Exercises of Chapter 9

Hansen, *Econometrics* (2022), §9.24, Exercises 9.1–9.29, pp. 250–256: the analytic parts.

Proved: Exercise 9.1 (Theil's `R̄²` rises iff `|T| > 1`), 9.2 (two-sample Wald test, given the
joint limit of the stacked estimators), 9.3–9.4 (asymptotic size of the two-tailed-region tests),
9.5 (`R = [I, −I]'`), 9.7 = 9.22 (`θ = 40β₁ + 1600β₂`), 9.8 (reparametrisation), 9.10
((b) delta method for `σ̂`, (d) the two t-tests can disagree), 9.14 (interval and test inversion),
9.15 and 9.23 (Monte Carlo standard errors), 9.16 (a)–(b), 9.17 (the joint exclusion test),
9.19 (one degree of freedom; `W = 0.34` exceeds the 1% quantile of `χ²₁`), 9.20 (`F = 0.84`;
the reported `R²` values are inconsistent), 9.21 (the ratio hypothesis as `β₁β₄ − β₂β₃ = 0`) and
9.24(a) (invariance to the intercept). The remaining parts are discussion, simulation or empirical
(listed in the source map).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hayashi.FiniteSampleOLS Hansen.AsymptoticLeastSquares
open Hansen.RestrictedEstimation Econometrics.ErgodicStationary

/-! ### Exercise 9.1 -/

/-- Theil's adjusted `R̄² = 1 − (SSE/(n − K))/(TSS/(n − 1))`. -/
noncomputable def adjR2 (sse tss nn K : ℝ) : ℝ := 1 - (sse / (nn - K)) / (tss / (nn - 1))

/-- The algebra of Hansen, Exercise 9.1: with `m = n − K − 1 > 0` residual degrees of freedom in
the long regression, `SSE_L > 0`, `TSS > 0` and `SSE_S − SSE_L = T²·SSE_L/m` (`T` the t-ratio of
the added regressor), the adjusted `R̄²` of the long regression exceeds that of the short one iff
`T² > 1`. -/
theorem ex_adjR2_iff {sseL sseS tss nn K T : ℝ} (hm : 0 < nn - K - 1) (hL : 0 < sseL)
    (htss : 0 < tss) (hn : 1 < nn) (hS : sseS - sseL = T ^ 2 * (sseL / (nn - K - 1))) :
    adjR2 sseS tss nn K < adjR2 sseL tss nn (K + 1) ↔ 1 < T ^ 2 := by
  have hD : 0 < tss / (nn - 1) := div_pos htss (by linarith)
  have hm' : 0 < nn - K := by linarith
  simp only [adjR2]
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right hD, show nn - (K + 1) = nn - K - 1 by ring,
    div_lt_div_iff₀ hm hm']
  have hS' : sseS = sseL + T ^ 2 * (sseL / (nn - K - 1)) := by linarith
  rw [hS']
  constructor
  · intro h
    have : sseL * (nn - K) < sseL * (nn - K - 1) + T ^ 2 * sseL := by
      have e : (sseL + T ^ 2 * (sseL / (nn - K - 1))) * (nn - K - 1) =
          sseL * (nn - K - 1) + T ^ 2 * sseL := by field_simp
      linarith
    nlinarith
  · intro h
    have e : (sseL + T ^ 2 * (sseL / (nn - K - 1))) * (nn - K - 1) =
        sseL * (nn - K - 1) + T ^ 2 * sseL := by field_simp
    nlinarith

/-- Hansen, **Exercise 9.1** (p. 250): adding regressor `j` to `X`, Theil's adjusted `R̄²` increases
iff `|T_j| > 1`, where `T_j = β̂ⱼ/s(β̂ⱼ)`, `s(β̂ⱼ)² = s²[(X'X)⁻¹]ⱼⱼ` (homoskedastic formula) and the
short regression is least squares under `βⱼ = 0` (the constrained estimator `β̃_cls`, which is
least squares without regressor `j`, Hansen Ch 8 `eq_8_13`). -/
theorem exercise_9_1 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).PosDef) (y : n → ℝ) (j : k) {tss : ℝ} (htss : 0 < tss)
    (hm : 0 < (Fintype.card n : ℝ) - Fintype.card k) (hL : 0 < ssr X y (olsCoef X y)) :
    adjR2 (ssr X y (clsCoef X y (Matrix.of fun i (_ : Fin 1) => if i = j then (1 : ℝ) else 0) 0))
        tss (Fintype.card n) ((Fintype.card k : ℝ) - 1) <
      adjR2 (ssr X y (olsCoef X y)) tss (Fintype.card n) (Fintype.card k) ↔
      1 < |olsCoef X y j / √(critS2 X y * (Xᵀ * X)⁻¹ j j)| := by
  set R : Matrix k (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) => if i = j then (1 : ℝ) else 0
  have hdet : (Xᵀ * X).det ≠ 0 := hX.det_pos.ne'
  have hRrank : R.rank = Fintype.card (Fin 1) := by
    have hRR : Rᵀ * R = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp [R, Matrix.mul_apply]
    have h1 : (Rᵀ * R).rank ≤ R.rank := Matrix.rank_mul_le_right _ _
    have h2 : R.rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width R
    rw [hRR, Matrix.rank_one] at h1
    exact le_antisymm h2 h1
  have hdiff := crit_ssr_diff X hdet y R hRrank 0
  have hRb : Rᵀ *ᵥ olsCoef X y - 0 = fun _ => olsCoef X y j := by
    funext i
    simp [R, mulVec, dotProduct]
  have hRMR : Rᵀ * (Xᵀ * X)⁻¹ * R = Matrix.of fun _ _ => (Xᵀ * X)⁻¹ j j := by
    ext i i'
    simp [R, Matrix.mul_apply]
  have hpos : 0 < (Xᵀ * X)⁻¹ j j := hX.inv.diag_pos
  have hS : critS2 X y = ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - Fintype.card k) := rfl
  have hspos : 0 < critS2 X y := by rw [hS]; exact div_pos hL hm
  have hdiff' : ssr X y (clsCoef X y R 0) - ssr X y (olsCoef X y) =
      (olsCoef X y j / √(critS2 X y * (Xᵀ * X)⁻¹ j j)) ^ 2 *
        (ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - Fintype.card k)) := by
    rw [hdiff, hRb, hRMR]
    have hinv : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (Xᵀ * X)⁻¹ j j)⁻¹ =
        Matrix.of fun _ _ => ((Xᵀ * X)⁻¹ j j)⁻¹ := by
      rw [Matrix.inv_eq_left_inv]
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply, hpos.ne']
    rw [hinv, div_pow, Real.sq_sqrt (mul_nonneg hspos.le hpos.le), ← hS]
    simp [mulVec, dotProduct]
    field_simp
  have hm' : 0 < (Fintype.card n : ℝ) - ((Fintype.card k : ℝ) - 1) - 1 := by linarith
  have hd2 : ssr X y (clsCoef X y R 0) - ssr X y (olsCoef X y) =
      (olsCoef X y j / √(critS2 X y * (Xᵀ * X)⁻¹ j j)) ^ 2 *
        (ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - ((Fintype.card k : ℝ) - 1) - 1)) := by
    rw [show (Fintype.card n : ℝ) - ((Fintype.card k : ℝ) - 1) - 1 =
      (Fintype.card n : ℝ) - Fintype.card k by ring]
    exact hdiff'
  have hk1 : (1 : ℝ) ≤ Fintype.card k := by
    have : 0 < Fintype.card k := Fintype.card_pos_iff.2 ⟨j⟩
    exact_mod_cast this
  have key := ex_adjR2_iff (K := (Fintype.card k : ℝ) - 1) hm' hL htss (by linarith) hd2
  rw [sub_add_cancel] at key
  rw [key, ← sq_abs, one_lt_sq_iff_one_lt_abs, abs_abs]

/-! ### Rank of restriction matrices -/

/-- A `q × k` restriction matrix with `RR'` nonsingular has rank `q`. -/
theorem ex_rank_of_det {q k : Type*} [Fintype q] [DecidableEq q] [Fintype k]
    (Rt : Matrix q k ℝ) (h : (Rt * Rtᵀ).det ≠ 0) : Rt.rank = Fintype.card q := by
  have h1 : (Rt * Rtᵀ).rank = Fintype.card q :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have h2 : (Rt * Rtᵀ).rank ≤ Rt.rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm (Matrix.rank_le_card_height Rt) (h1 ▸ h2)

/-! ### Exercises 9.3 and 9.4 -/

/-- If `T →d ξ` and `ξ` has no atoms at `c₁ ≤ c₂`, then
`P[T < c₁ or T > c₂] → P[ξ < c₁] + P[ξ > c₂]`. -/
theorem ex_two_tail {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℕ → Ω → ℝ}
    {ξ : Ω' → ℝ} (hT : TendstoInDistribution T atTop ξ (fun _ => P) P')
    (hTm : ∀ n, Measurable (T n)) {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) (h1 : P' (ξ ⁻¹' {c₁}) = 0)
    (h2 : P' (ξ ⁻¹' {c₂}) = 0) :
    Tendsto (fun n => P.real {ω | T n ω < c₁ ∨ c₂ < T n ω}) atTop
      (𝓝 (P'.real {ω | ξ ω < c₁} + P'.real {ω | c₂ < ξ ω})) := by
  have hA := inv_tendsto_lt hT h1
  have hneg := hT.continuous_comp continuous_neg
  have h2' : P' ((fun ω => -ξ ω) ⁻¹' {-c₂}) = 0 := by
    have : (fun ω => -ξ ω) ⁻¹' {-c₂} = ξ ⁻¹' {c₂} := by ext; simp
    rw [this]
    exact h2
  have hB := inv_tendsto_lt hneg h2'
  have hsplit : ∀ n, P.real {ω | T n ω < c₁ ∨ c₂ < T n ω} =
      P.real {ω | T n ω < c₁} + P.real {ω | -T n ω < -c₂} := fun n => by
    have hs : {ω | T n ω < c₁ ∨ c₂ < T n ω} = {ω | T n ω < c₁} ∪ {ω | -T n ω < -c₂} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, neg_lt_neg_iff]
    have hmeas : MeasurableSet {ω | -T n ω < -c₂} :=
      measurableSet_lt (hTm n).neg measurable_const
    have hdisj : Disjoint {ω | T n ω < c₁} {ω | -T n ω < -c₂} := by
      rw [Set.disjoint_left]
      intro ω h h'
      simp only [Set.mem_ofPred_eq, neg_lt_neg_iff] at h h'
      linarith
    rw [hs]
    exact measureReal_union hdisj hmeas
  have hlim : P'.real {ω | c₂ < ξ ω} = P'.real {ω | -ξ ω < -c₂} := by
    congr 1; ext ω; simp
  simp_rw [hsplit, hlim]
  exact hA.add hB

/-- Hansen, **Exercise 9.3** (a) (p. 250): under the conditions of Theorem 9.1, the test
"reject if `|T(θ₀)| < c₁` or `|T(θ₀)| > c₂`" (`0 < c₁ ≤ c₂`) has asymptotic rejection
probability `P[|Z| < c₁] + P[|Z| > c₂] = (2Φ(c₁) − 1) + 2(1 − Φ(c₂))`; with `c₁`, `c₂` the
`α/2` and `1 − α/2` quantiles of `|Z|` this is `α/2 + α/2 = α`. -/
theorem exercise_9_3 {Ω : Type*} [MeasurableSpace Ω] {k q : Type*} [Fintype k] [DecidableEq k]
    [Fintype q] {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h12 : c₁ ≤ c₂) :
    Tendsto (fun n => P.real {ω | |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω| < c₁ ∨
      c₂ < |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω|}) atTop
      (𝓝 ((2 * normCDF c₁ - 1) + 2 * (1 - normCDF c₂))) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  have hT := (theorem_7_11 h h3 h4 hV hVm j).2
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hatom : ∀ c : ℝ, 0 < c → gaussianReal 0 1 ((fun z : ℝ => |z|) ⁻¹' {c}) = 0 := by
    intro c hc
    have hs : (fun z : ℝ => |z|) ⁻¹' {c} ⊆ {c, -c} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_eq hc.le |>.1 hz with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    refine le_antisymm ((measure_mono hs).trans ?_) zero_le
    rw [Set.insert_eq]
    refine (measure_union_le _ _).trans ?_
    rw [measure_singleton, measure_singleton, add_zero]
  have h1 := ex_two_tail hT (fun n => continuous_abs.measurable.comp
    (inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j _ n)) h12 (hatom c₁ hc₁)
    (hatom c₂ (by linarith))
  have e1 : (gaussianReal 0 1).real {z : ℝ | |z| < c₁} = 2 * normCDF c₁ - 1 := by
    have hu : {z : ℝ | |z| ≤ c₁} = {z : ℝ | |z| < c₁} ∪ (fun z : ℝ => |z|) ⁻¹' {c₁} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    have hdj : Disjoint {z : ℝ | |z| < c₁} ((fun z : ℝ => |z|) ⁻¹' {c₁}) := by
      rw [Set.disjoint_left]
      intro z h h'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] at h h'
      linarith
    have hU := measureReal_union (μ := gaussianReal 0 1) hdj
      ((measurableSet_singleton c₁).preimage continuous_abs.measurable)
    rw [← hu, eq_7_34 hc₁.le, measureReal_def (s := (fun z : ℝ => |z|) ⁻¹' {c₁}),
      hatom c₁ hc₁, ENNReal.toReal_zero, add_zero] at hU
    exact hU.symm
  have e2 : (gaussianReal 0 1).real {z : ℝ | c₂ < |z|} = 2 * (1 - normCDF c₂) :=
    basic_abs_normal_tail (by linarith)
  rw [e1, e2] at h1
  exact h1

/-- Hansen, **Exercise 9.4** (a) (p. 251): if `W →d χ²_q`, the test "reject if `W < c₁` or
`W > c₂`" (`c₁ ≤ c₂`) has asymptotic rejection probability `G_q(c₁) + 1 − G_q(c₂)`; with `c₁`, `c₂`
the `α/2` and `1 − α/2` quantiles of `χ²_q` this is `α`. -/
theorem exercise_9_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) [IsProbabilityMeasure (chiSq m)] {W : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop id (fun _ => P) (chiSq m)) (hWm : ∀ n, Measurable (W n))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | W n ω < quantile (cdf (chiSq m)) (α / 2) ∨
      quantile (cdf (chiSq m)) (1 - α / 2) < W n ω}) atTop (𝓝 α) := by
  have hq1 := cv_chiSq_quantile hm (τ := α / 2) (by linarith) (by linarith)
  have hq2 := cv_chiSq_quantile hm (τ := 1 - α / 2) (by linarith) (by linarith)
  have h12 : quantile (cdf (chiSq m)) (α / 2) ≤ quantile (cdf (chiSq m)) (1 - α / 2) :=
    quantile_mono (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (by linarith) (by linarith)
      (by linarith)
  have h1 := ex_two_tail hW hWm h12 (by simpa using chisq_singleton m _)
    (by simpa using chisq_singleton m _)
  have e1 : (chiSq m).real {z : ℝ | id z < quantile (cdf (chiSq m)) (α / 2)} = α / 2 := by
    rw [show {z : ℝ | id z < quantile (cdf (chiSq m)) (α / 2)} =
      Set.Iio (quantile (cdf (chiSq m)) (α / 2)) from rfl,
      quantile_measureReal_Iio _ (chisq_singleton m), hq1.1]
  have e2 : (chiSq m).real {z : ℝ | quantile (cdf (chiSq m)) (1 - α / 2) < id z} = α / 2 := by
    rw [show {z : ℝ | quantile (cdf (chiSq m)) (1 - α / 2) < id z} =
      (Set.Iic (quantile (cdf (chiSq m)) (1 - α / 2)))ᶜ by ext; simp,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hq2.1]
    ring
  rw [e1, e2, add_halves] at h1
  exact h1

/-! ### Exercises 9.5, 9.7, 9.17, 9.21: restriction matrices -/

/-- Hansen, **Exercise 9.5** (p. 251): `H₀ : β₁ = β₂` (both `q × 1`) is the linear restriction
`R'β = 0` with `R = [I, −I]'` (`diffR`), of rank `q`, so the Wald test of Theorem 9.2 with
`χ²_q` critical values applies. -/
theorem exercise_9_5 {q : Type*} [Fintype q] [DecidableEq q] (β₁ β₂ : q → ℝ) :
    (diffR q).rank = Fintype.card q ∧ (diffR q)ᵀ *ᵥ Sum.elim β₁ β₂ = β₁ - β₂ := by
  constructor
  · rw [← Matrix.rank_transpose]
    refine ex_rank_of_det _ ?_
    have h : (diffR q)ᵀ * (diffR q)ᵀᵀ = (2 : ℝ) • (1 : Matrix q q ℝ) := by
      rw [Matrix.transpose_transpose]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [diffR, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        norm_num
      · simp [diffR, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hab,
          Ne.symm hab]
    rw [h, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ two_ne_zero
  · funext i
    simp [diffR, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]

/-- Hansen, **Exercises 9.7 and 9.22** (pp. 251, 254): in `Y = Xβ₁ + X²β₂ + e`, the expected wage
of a 40-year-old is `θ = 40β₁ + 1600β₂ = R'β` with `R = (40, 1600)'` of rank one, so
`H₀ : θ = 20` is tested by the t-statistic of Theorem 9.1. -/
theorem exercise_9_7 (β : Fin 2 → ℝ) :
    (!![(40 : ℝ), 1600]).rank = 1 ∧ (!![(40 : ℝ), 1600] *ᵥ β) 0 = 40 * β 0 + 40 ^ 2 * β 1 := by
  constructor
  · have := ex_rank_of_det (!![(40 : ℝ), 1600]) (by
      rw [Matrix.det_fin_one, Matrix.mul_apply]
      simp [Fin.sum_univ_two]
      norm_num)
    simpa using this
  · norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- Hansen, **Exercise 9.17** (p. 253): in
`Y = α + β₁X₁ + β₂X₂ + β₃X₁² + β₄X₂² + β₅X₁X₂ + e` "can `X₂` be excluded?" is
`H₀ : β₂ = β₄ = β₅ = 0`, three linear restrictions with a selector `R` of rank `3`; the Wald
statistic is `χ²₃` under `H₀` (Theorem 9.2). -/
theorem exercise_9_17 (β : Fin 6 → ℝ) :
    (!![(0 : ℝ), 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]).rank = 3 ∧
      !![(0 : ℝ), 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] *ᵥ β = ![β 2, β 4, β 5] := by
  set Rt : Matrix (Fin 3) (Fin 6) ℝ :=
    !![(0 : ℝ), 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] with hRt
  have hRR : Rt * Rtᵀ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Rt, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · exact ex_rank_of_det Rt (by rw [hRR, Matrix.det_one]; exact one_ne_zero)
  · funext i
    fin_cases i <;> simp [Rt, mulVec, dotProduct, Fin.sum_univ_succ]

/-- Hansen, **Exercise 9.21** (p. 254): for `β₂, β₄ ≠ 0`, `H₀ : β₁/β₂ = β₃/β₄` is the
polynomial restriction `r(β) = β₁β₄ − β₂β₃ = 0` (no division, cf. §9.17), whose gradient
`(β₄, −β₃, −β₂, β₁)` has rank one at every `β ≠ 0`, so a Wald or minimum distance test of
`r(β) = 0` with `χ²₁` critical values applies. -/
theorem exercise_9_21 (β : Fin 4 → ℝ) :
    (β 1 ≠ 0 → β 3 ≠ 0 → (β 0 / β 1 = β 2 / β 3 ↔ β 0 * β 3 - β 1 * β 2 = 0)) ∧
      (β ≠ 0 → (!![β 3, -β 2, -β 1, β 0]).rank = 1) := by
  constructor
  · intro h1 h3
    rw [div_eq_div_iff h1 h3, sub_eq_zero, mul_comm (β 2)]
  · intro hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    have hi2 : 0 < β i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    have hpos : 0 < β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 + β 3 ^ 2 := by
      fin_cases i <;> simp at hi2 <;> nlinarith [sq_nonneg (β 0), sq_nonneg (β 1),
        sq_nonneg (β 2), sq_nonneg (β 3)]
    have := ex_rank_of_det (!![β 3, -β 2, -β 1, β 0]) (by
      rw [Matrix.det_fin_one, Matrix.mul_apply]
      simp [Fin.sum_univ_succ]
      nlinarith)
    simpa using this

/-! ### Exercises 9.15, 9.19, 9.20, 9.23: numerical answers -/

/-- Hansen, **Exercise 9.15** (p. 252): with `B = 100` replications the Monte Carlo standard error
of an estimated size near `0.05` is `√(0.05·0.95/100)`, and `0.07 − 0.05` is within `1.96`
standard errors (no evidence of over-rejection); with `B = 1000` it is not (the test
over-rejects). -/
theorem exercise_9_15 :
    (0.07 - 0.05 : ℝ) ^ 2 < 1.96 ^ 2 * (0.05 * 0.95 / 100) ∧
      1.96 ^ 2 * (0.05 * 0.95 / 1000) < (0.07 - 0.05 : ℝ) ^ 2 := by
  norm_num

/-- Hansen, **Exercise 9.23** (p. 254): with `B = 200`, `p̂ = 0.070` is within `1.96` Monte Carlo
standard errors `√(0.05·0.95/200)` of `0.05`, so the conclusion "oversized" is not supported
(incomplete: more replications are needed). -/
theorem exercise_9_23 : (0.070 - 0.05 : ℝ) ^ 2 < 1.96 ^ 2 * (0.05 * 0.95 / 200) := by
  norm_num

/-- Hansen, **Exercise 9.20** (p. 253): from the two sums of squared errors, `F =
((106 − 100)/3)/(100/(50 − 8)) = 0.84` (valid as an exact `F_{3,42}` statistic under
homoskedastic normal errors, asymptotically `χ²₃/3` under homoskedasticity, Theorem 9.6); the
reported `R² = 0.20` and `R² = 0.26` are mutually inconsistent with these SSEs (they imply total
sums of squares `132.5` and `135.1…` for the same `Y`). -/
theorem exercise_9_20 :
    ((106 - 100) / 3 : ℝ) / (100 / (50 - 8)) = 0.84 ∧
      ¬ ∃ tss : ℝ, (106 : ℝ) = (1 - 0.20) * tss ∧ (100 : ℝ) = (1 - 0.26) * tss := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨tss, h1, h2⟩
  have : tss = 132.5 := by linarith
  rw [this] at h2
  norm_num at h2

/-- Hansen, **Exercise 9.19** (p. 253): `H₀ : β₂ = 0` is one restriction, so `W →d χ²₁`; the
statistic `W = 0.34` is **not** below the 1% quantile of `χ²₁`: `P[χ²₁ ≤ 0.34] > 0.01`, so
`q_{0.01}(χ²₁) ≤ 0.34` (and small values never lead to rejection, the rejection region being
`W > c`). -/
theorem exercise_9_19 :
    0.01 < cdf (chiSq 1) 0.34 ∧ quantile (cdf (chiSq 1)) 0.01 ≤ 0.34 := by
  have := chisq_isProbabilityMeasure (k := 1) one_pos
  -- `P[χ²₁ ≤ 0.34] = P[Z² ≤ 0.34] ≥ P[|Z| ≤ 1/2] = 2Φ(1/2) − 1`
  have hlaw := chisq_sq_gaussian
  have h1 : cdf (chiSq 1) 0.34 = (gaussianReal 0 1).real {z : ℝ | z ^ 2 ≤ 0.34} := by
    rw [cdf_eq_real]
    exact (hlaw.measureReal_eq (p := fun w => w ≤ (0.34 : ℝ)) measurableSet_Iic).symm
  have h2 : 2 * normCDF (1 / 2) - 1 ≤ (gaussianReal 0 1).real {z : ℝ | z ^ 2 ≤ 0.34} := by
    rw [← eq_7_34 (by norm_num)]
    refine measureReal_mono fun z hz => ?_
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have := sq_abs z
    nlinarith [abs_nonneg z]
  -- `Φ(1/2) − 1/2 = ∫₀^{1/2} φ ≥ φ(1/2)/2 > 0`
  have h3 : normCDF (1 / 2) - normCDF 0 = ∫ t in (0 : ℝ)..1 / 2, normPDF t :=
    ncdf_sub_eq_intervalIntegral 0 (1 / 2)
  have h4 : (1 / 2 - 0) * normPDF (1 / 2) ≤ ∫ t in (0 : ℝ)..1 / 2, normPDF t := by
    have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_const (μ := volume)) (ncdf_continuous_pdf.intervalIntegrable 0 (1 / 2))
      (f := fun _ => normPDF (1 / 2)) (g := normPDF) fun t ht => by
        rw [ncdf_pdf_eq, ncdf_pdf_eq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [ht.1, ht.2]
    simpa using this
  have h5 : 0.29 < normPDF (1 / 2) := by
    rw [ncdf_pdf_eq]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hs : √(2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have he : 7 / 8 ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) := by
      have := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2) / 2)
      norm_num at this ⊢
      linarith
    have hinv : 1 / 3 < (√(2 * Real.pi))⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ (Real.sqrt_pos.2 (by positivity)) hs
    nlinarith
  have hcdf : 0.01 < cdf (chiSq 1) 0.34 := by
    rw [h1]
    have := ncdf_zero
    linarith
  refine ⟨hcdf, ?_⟩
  exact (quantile_le_iff (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (by norm_num)
    (by norm_num) 0.34).2 hcdf.le

/-! ### Exercise 9.8 -/

/-- OLS is equivariant to a nonsingular reparametrisation of the regressors:
`β̂(XA) = A⁻¹β̂(X)`. -/
theorem ex_ols_reparam {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (A : Matrix k k ℝ) (hA : A.det ≠ 0) (y : n → ℝ) :
    olsCoef (X * A) y = A⁻¹ *ᵥ olsCoef X y := by
  have hAt : (Aᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  have e : (X * A)ᵀ * (X * A) = Aᵀ * (Xᵀ * X) * A := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [olsCoef, olsCoef, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Aᵀ)⁻¹, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hAt), Matrix.one_mul]

/-- Hansen, **Exercise 9.8** (p. 251): with `X₁`, `X₂` of the same dimension, regressing `Y` on
`(X₁, X₂ − X₁)` gives `γ̂₂ = β̂₂` (and `γ̂₁ = β̂₁ + β̂₂`): the paper's test of `γ₂ = 0` is the test
of `β₂ = 0`. -/
theorem exercise_9_8 {n q : Type*} [Fintype n] [Fintype q] [DecidableEq q] (X₁ X₂ : Matrix n q ℝ)
    (y : n → ℝ) (i : q) :
    olsCoef (fromCols X₁ (X₂ - X₁)) y (Sum.inr i) = olsCoef (fromCols X₁ X₂) y (Sum.inr i) ∧
      olsCoef (fromCols X₁ (X₂ - X₁)) y (Sum.inl i) =
        olsCoef (fromCols X₁ X₂) y (Sum.inl i) + olsCoef (fromCols X₁ X₂) y (Sum.inr i) := by
  set A : Matrix (q ⊕ q) (q ⊕ q) ℝ := fromBlocks 1 (-1) 0 1
  set B : Matrix (q ⊕ q) (q ⊕ q) ℝ := fromBlocks 1 1 0 1
  have hBA : B * A = 1 := by
    simp only [A, B, fromBlocks_multiply]
    simp [← fromBlocks_one]
  have hAinv : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have hA : A.det ≠ 0 := by
    have := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  have hZ : fromCols X₁ (X₂ - X₁) = fromCols X₁ X₂ * A := by
    simp only [A]
    rw [fromCols_mul_fromBlocks]
    simp [sub_eq_add_neg, add_comm]
  rw [hZ, ex_ols_reparam _ A hA y, hAinv]
  constructor
  · simp [B, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
  · simp [B, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]

/-! ### Exercise 9.10 -/

/-- Hansen, **Exercise 9.10** (b) (p. 251): from Exercise 7.8, `√n(σ̂² − σ²) →d N(0, V)` with
`V = E e⁴ − σ⁴`, the delta method with `g(u) = √u` (derivative `1/(2σ)` at `σ² > 0`) gives
`√n(σ̂ − σ) →d N(0, V/(4σ²))` (the variance is `(1/(2σ))²V`, `ex_var_sqrt`). -/
theorem exercise_9_10_b {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
    {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} [IsProbabilityMeasure P]
    (h : Assumption72 P y x) (hσ : 0 < ∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (√(sigma2Hat y x n ω) -
        √(∫ ω', olsErr y x (projCoef P y x) 0 ω' ^ 2 ∂P))) atTop id (fun _ => P)
      (gaussianReal 0 (NNReal.mk ((2 * √(∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P))⁻¹ ^ 2)
        (sq_nonneg _) *
        (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 4 ∂P -
          (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) ^ 2).toNNReal)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hg : HasDerivAt Real.sqrt (2 * √(∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P))⁻¹
      (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) := by
    have := Real.hasDerivAt_sqrt hσ.ne'
    simpa [one_div] using this
  have hm : ∀ n, AEMeasurable (fun ω => √(sigma2Hat y x n ω)) P := fun n => by
    have hb := setup_measurable_olsB hA.meas_y hA.meas_x n
    have : Measurable fun ω => sigma2Hat y x n ω :=
      measurable_const.mul (Finset.measurable_sum _ fun t _ =>
        ((hA.meas_y t).sub (continuous_inner.measurable.comp ((hA.meas_x t).prodMk hb))).pow_const
          2)
    exact (Real.continuous_sqrt.measurable.comp this).aemeasurable
  exact delta_method_real (exercise_7_8 h) hg hm

/-- The variance of Exercise 9.10(b): `(1/(2σ))²V = V/(4σ²)`. -/
theorem ex_var_sqrt {s2 : ℝ} (hs : 0 < s2) (V : ℝ) : (2 * √s2)⁻¹ ^ 2 * V = V / (4 * s2) := by
  rw [inv_pow, mul_pow, Real.sq_sqrt hs.le]
  ring

/-- Hansen, **Exercise 9.10** (c)–(d) (p. 251): with `a = √n/√V̂` and `s = σ̂ > 0`, the t-statistic
for `σ² = 1` is `T_a = a(s² − 1)` and that for `σ = 1` (standard error `√(V̂/(4σ̂²))/√n`) is
`T_c = 2as(s − 1) = T_a·2s/(s + 1)`: the null hypotheses are the same, the tests differ, and they
can contradict each other (`a = 1.4`, `s = 1.5`: `T_a = 1.75 < 1.96 < 2.1 = T_c`). -/
theorem exercise_9_10_d {a s : ℝ} (hs : 0 < s) :
    2 * a * s * (s - 1) = a * (s ^ 2 - 1) * (2 * s / (s + 1)) ∧
      (7 / 5 : ℝ) * ((3 / 2) ^ 2 - 1) < 1.96 ∧
        (1.96 : ℝ) < 2 * (7 / 5) * (3 / 2) * (3 / 2 - 1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp
  ring

/-! ### Exercise 9.14 -/

/-- Hansen, **Exercise 9.14** (p. 252): (a) the interval is `Ĉ = [θ̂ − z·s(θ̂), θ̂ + z·s(θ̂)]`
(`ciTheta`, with `θ̂ = R'β̂`, `s(θ̂) = √(R'V̂_β̂R)`); (b) "reject `H₀ : θ = θ₀` if `θ₀ ∉ Ĉ`" has
asymptotic size `α` (with `z = Φ⁻¹(1 − α/2)`, `= 1.96` for `α = 5%` up to rounding). -/
theorem exercise_9_14 {Ω : Type*} [MeasurableSpace Ω] {k q : Type*} [Fintype k] [DecidableEq k]
    [Fintype q] {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | r (projCoef P y x) j ∉
      ciTheta r Rf y x Vhat j (quantile (cdf (gaussianReal 0 1)) (1 - α / 2)) n ω}) atTop
      (𝓝 α) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  have h1 := inf_ci_coverage_alpha h h3 h4 hV hVm j hα0 hα1
  set c := quantile (cdf (gaussianReal 0 1)) (1 - α / 2)
  have hmeas : ∀ n, MeasurableSet {ω | r (projCoef P y x) j ∈ ciTheta r Rf y x Vhat j c n ω} :=
    fun n => by
      have hθ : Measurable fun ω => r (olsB y x n ω) j :=
        (covstat_measurable_coord j).comp (h3.meas.comp (setup_measurable_olsB hA.meas_y
          hA.meas_x n))
      have hse : Measurable fun ω => seTheta Rf y x Vhat j n ω :=
        Real.continuous_sqrt.measurable.comp (measurable_const.mul
          (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n).eval_matrix)
      have : {ω | r (projCoef P y x) j ∈ ciTheta r Rf y x Vhat j c n ω} =
          {ω | r (olsB y x n ω) j - c * seTheta Rf y x Vhat j n ω ≤ r (projCoef P y x) j} ∩
            {ω | r (projCoef P y x) j ≤ r (olsB y x n ω) j + c * seTheta Rf y x Vhat j n ω} := by
        ext ω; simp [ciTheta]
      rw [this]
      exact (measurableSet_le (hθ.sub (measurable_const.mul hse)) measurable_const).inter
        (measurableSet_le measurable_const (hθ.add (measurable_const.mul hse)))
  have h2 := h1.const_sub 1
  rw [sub_sub_cancel] at h2
  refine h2.congr fun n => ?_
  rw [← probReal_compl_eq_one_sub (hmeas n)]
  rfl

/-! ### Exercise 9.16 -/

/-- Hansen, **Exercise 9.16** (a)–(b) (p. 252): with `e₁ᵢ`, `e₂ᵢ` observed (an i.i.d. sample of
pairs with finite fourth moments), `θ̂ = n⁻¹Σ(e₁ᵢ² − e₂ᵢ²)` estimates `θ = σ₁² − σ₂²` and
`√n(θ̂ − θ) →d N(0, var(e₁² − e₂²))`. -/
theorem exercise_9_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e₁ e₂ : ℕ → Ω → ℝ} (hS : RandomSample P (fun t ω => (e₁ t ω, e₂ t ω)))
    (h₁ : MemLp (e₁ 0) 4 P) (h₂ : MemLp (e₂ 0) 4 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (e₁ t ω ^ 2 - e₂ t ω ^ 2) -
          (∫ ω', e₁ 0 ω' ^ 2 ∂P - ∫ ω', e₂ 0 ω' ^ 2 ∂P))) atTop id (fun _ => P)
      (gaussianReal 0 Var[fun ω => e₁ 0 ω ^ 2 - e₂ 0 ω ^ 2; P].toNNReal) := by
  have := setup_holder_four
  have hW : RandomSample P (fun t ω => e₁ t ω ^ 2 - e₂ t ω ^ 2) :=
    hS.comp (f := fun w : ℝ × ℝ => w.1 ^ 2 - w.2 ^ 2) (Continuous.measurable (by fun_prop))
  have hsq₁ : MemLp (fun ω => e₁ 0 ω ^ 2) 2 P := by
    have h : MemLp (fun ω => e₁ 0 ω * e₁ 0 ω) 2 P := h₁.mul h₁
    convert h using 1
    funext ω
    simp [sq]
  have hsq₂ : MemLp (fun ω => e₂ 0 ω ^ 2) 2 P := by
    have h : MemLp (fun ω => e₂ 0 ω * e₂ 0 ω) 2 P := h₂.mul h₂
    convert h using 1
    funext ω
    simp [sq]
  have h1 := exb_scalar_clt hW (hsq₁.sub hsq₂)
  have hint : ∫ ω, (e₁ 0 ω ^ 2 - e₂ 0 ω ^ 2) ∂P = ∫ ω, e₁ 0 ω ^ 2 ∂P - ∫ ω, e₂ 0 ω ^ 2 ∂P :=
    integral_sub (hsq₁.integrable one_le_two) (hsq₂.integrable one_le_two)
  rw [hint] at h1
  exact h1

/-! ### Exercise 9.24 -/

/-- Hansen, **Exercise 9.24** (a) (p. 254): shifting `Y` by `X'd` (e.g. changing the intercept
`α` when `X` contains a constant, `d = α·e₁`) shifts `β̂` by `d` and leaves every residual unchanged
(when `Q̂_XX` is nonsingular); so the slope `β̂`, its heteroskedasticity-robust standard error
(a function of the residuals and regressors) and hence `T_β`, `θ̂ = exp(β̂)`, `T_θ` do not depend
on `α`. -/
theorem exercise_9_24_a {Ω : Type*} {k : Type*} [Fintype k] [DecidableEq k]
    (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (d : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x n ω).det ≠ 0) :
    olsB (fun t ω => y t ω + inner ℝ (x t ω) d) x n ω = olsB y x n ω + d ∧
      ∀ t, (y t ω + inner ℝ (x t ω) d) -
          inner ℝ (x t ω) (olsB (fun t ω => y t ω + inner ℝ (x t ω) d) x n ω) =
        y t ω - inner ℝ (x t ω) (olsB y x n ω) := by
  have h := lp_olsB_shift (y := y) (x := x) 0 (fun _ => d) n ω hdet
  have hy : yLocal y x 0 (fun _ => d) n = fun t ω => y t ω + inner ℝ (x t ω) d := by
    funext t ω'
    simp [yLocal]
  rw [hy, sub_zero] at h
  have hb : olsB (fun t ω => y t ω + inner ℝ (x t ω) d) x n ω = olsB y x n ω + d := by
    rw [← h]
    abel
  refine ⟨hb, fun t => ?_⟩
  rw [hb, inner_add_right]
  ring

end Hansen.HypothesisTesting
