/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Basic
import EMFSamplingDistributions.CriticalValues

/-!
# t-tests and Wald tests

Hansen, *Econometrics* (2022), §§9.4, 9.9–9.10, pp. 224–232.

Proved: **Theorem 9.1** (asymptotic size of the absolute t-test, `theorem_9_1`, and its
`α`-form `theorem_9_1_alpha`), the one-sided t-test (p. 224, `ttest_one_sided`), the alternative
forms of the Wald statistic (9.6) (`ttest_wald_scaled`, `ttest_wald_linear`), **Theorem 9.2**
(`theorem_9_2`), the homoskedastic Wald statistic (9.7) (`eq_9_7`) and **Theorem 9.3**
(`theorem_9_3`). `W = T²` for `q = 1` is Hansen Ch 7's `inf_wald_eq_tsq`.

Correction: Theorem 9.1 lists Assumptions 7.2 and 7.3 only; Theorem 7.11, on which it rests,
also needs Assumption 7.4 (`V_θ > 0`). The corrected theorem assumes it, and
`theorem_9_1_printed_false` shows that the printed conclusion fails without it: in the regression
of `Y = 0` on a constant (Assumptions 7.2 and 7.3 hold, `V_θ = 0`) the t-statistic is identically
`0` and never rejects.

The statistics are those of Hansen Ch 7 (`tStat`, `waldTheta`, with any consistent measurable
covariance estimator `V̂_β`, e.g. HC0–HC3 by Theorems 7.6–7.7).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-! ### Theorem 9.1 -/

omit [DecidableEq q] in
/-- Hansen, **Theorem 9.1** (p. 224), corrected: under Assumptions 7.2, 7.3, **7.4** and
`H₀ : θ = θ₀` (here `θ₀ = r(β)ⱼ`), for any consistent measurable `V̂_β`,
`T(θ₀) →d Z ~ N(0, 1)`, and for every `c > 0`, `P[|T(θ₀)| > c] → 2(1 − Φ(c))`; for `c` with
`α = 2(1 − Φ(c))` the test "reject `H₀` if `|T(θ₀)| > c`" has asymptotic size `α`. -/
theorem theorem_9_1 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {c α : ℝ} (hc : 0 < c)
    (hα : α = 2 * (1 - normCDF c)) :
    TendstoInDistribution (tStat r Rf y x Vhat j (r (projCoef P y x) j)) atTop id (fun _ => P)
        (gaussianReal 0 1) ∧
      Tendsto (fun n => P.real {ω | c < |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω|})
        atTop (𝓝 α) := by
  obtain ⟨hT, hA⟩ := theorem_7_11 h h3 h4 hV hVm j
  refine ⟨hT, ?_⟩
  have h1 := basic_asymptotic_size hA (inf_continuousAt_abs_cdf hc)
  rw [eq_7_34 hc.le] at h1
  rw [hα]
  convert h1 using 2
  ring

omit [DecidableEq q] in
/-- Hansen, Theorem 9.1 (p. 224) with `c = Φ⁻¹(1 − α/2)`: `P[|T(θ₀)| > c] → α`. -/
theorem theorem_9_1_alpha [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | quantile (cdf (gaussianReal 0 1)) (1 - α / 2) <
      |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω|}) atTop (𝓝 α) := by
  obtain ⟨hc, he⟩ := basic_two_sided_cv hα0 hα1
  exact (theorem_9_1 h h3 h4 hV hVm j hc he.symm).2

omit [DecidableEq q] in
/-- Hansen, p. 224 (one-sided t-tests): under the conditions of Theorem 9.1, for every `c`,
`P[T(θ₀) > c] → 1 − Φ(c)`; with `c = Φ⁻¹(1 − α)` the test of `θ = θ₀` against `θ > θ₀`
rejecting for `T > c` has asymptotic size `α` (and symmetrically `P[T < −c] → α`). -/
theorem ttest_one_sided [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | quantile (cdf (gaussianReal 0 1)) (1 - α) <
      tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω}) atTop (𝓝 α) := by
  have hT := (theorem_7_11 h h3 h4 hV hVm j).1
  set c := quantile (cdf (gaussianReal 0 1)) (1 - α)
  have hcdf : (fun v => (gaussianReal 0 1).real {z : ℝ | id z ≤ v}) = normCDF := funext fun v => by
    rw [normCDF, cdf_eq_real]
    rfl
  have h1 := basic_asymptotic_size hT (c := c) (by rw [hcdf]; exact ncdf_continuous.continuousAt)
  rw [congrFun hcdf c, basic_one_sided_cv hα0 hα1] at h1
  exact h1

/-! ### Theorem 9.1 without Assumption 7.4 -/

/-- The degenerate regression `Y = 0` on a constant (Hayashi Ch 2's constant-regressor design):
`Y = X'β + e` with `β = 0` and `e = 0`. -/
def ttY : ℕ → (ℕ → ℝ) → ℝ := fun _ _ => 0

/-- The degenerate design satisfies Assumption 7.2. -/
theorem ttest_degenerate_assumption72 : Assumption72 instP ttY instX := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hxc : Measurable fun _ : ℝ =>
      ((0 : ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := measurable_const
  refine ⟨hS.comp (f := fun _ : ℝ =>
      ((0 : ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) hxc,
    memLp_const _, memLp_const _, ?_⟩
  have hsxx : sigmaXX instP instX = 1 := by
    ext a b
    simp [sigmaXX, inst_x_apply, Matrix.one_apply, Fin.fin_one_eq_zero a,
      Fin.fin_one_eq_zero b]
  rw [hsxx]
  exact Matrix.PosDef.one

/-- In the degenerate design `β = 0` and `V_β = 0`. -/
theorem ttest_degenerate_avar :
    projCoef instP ttY instX = 0 ∧ avar instP ttY instX (projCoef instP ttY instX) = 0 := by
  have hq : qXY instP ttY instX = 0 := by
    ext a
    simp [qXY, ttY]
  have hβ : projCoef instP ttY instX = 0 := by
    rw [projCoef, hq]
    ext a
    simp [mulVecE]
  refine ⟨hβ, ?_⟩
  have hS : smat instP ttY instX 0 = 0 := by
    ext a b
    simp [smat, olsG, olsErr, ttY]
  rw [hβ, avar, hS, Matrix.mul_zero, Matrix.zero_mul]

/-- Hansen, **Theorem 9.1** (p. 224) **as printed** (Assumptions 7.2 and 7.3 only) is false:
in the degenerate design, with `r(β) = β`, the consistent estimator `V̂_β = 0 = V_β` and any
`c > 0`, `P[|T(θ₀)| > c] = 0` does not converge to `2(1 − Φ(c)) > 0`. -/
theorem theorem_9_1_printed_false :
    ¬ ∀ (y : ℕ → (ℕ → ℝ) → ℝ) (Vhat : ℕ → (ℕ → ℝ) → Matrix (Fin 1) (Fin 1) ℝ),
      Assumption72 instP y instX →
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef instP y instX) →
      PlimMat instP Vhat (avar instP y instX (projCoef instP y instX)) →
      (∀ n, Measurable (Vhat n)) → ∀ c : ℝ, 0 < c →
      Tendsto (fun n => instP.real {ω | c < |tStat (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ => 1) y instX Vhat 0
        (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef instP y instX) 0) n ω|}) atTop
        (𝓝 (2 * (1 - normCDF c))) := by
  intro hall
  obtain ⟨hβ, hav⟩ := ttest_degenerate_avar
  have hV : PlimMat instP (fun _ _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (avar instP ttY instX (projCoef instP ttY instX)) := by
    rw [hav]
    intro i j
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h := hall ttY (fun _ _ => 0) ttest_degenerate_assumption72
    (func_linear_assumption73 1 Matrix.rank_one _) hV (fun _ => measurable_const) 1 one_pos
  have hzero : ∀ n, instP.real {ω | (1 : ℝ) < |tStat (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => 1) ttY instX (fun _ _ => 0) 0
      (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef instP ttY instX) 0) n ω|} = 0 :=
      fun n => by
    have hs : {ω | (1 : ℝ) < |tStat (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1) ttY
        instX (fun _ _ => 0) 0 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (projCoef instP ttY instX) 0) n ω|} = ∅ := by
      ext ω
      simp [tStat, seTheta, vTheta]
    rw [hs, measureReal_empty]
  simp_rw [hzero] at h
  have hlim := tendsto_nhds_unique tendsto_const_nhds h
  have := ncdf_lt_one 1
  linarith

/-! ### Wald statistics -/

/-- `(cA)⁻¹ = c⁻¹A⁻¹` for `c ≠ 0` (both sides vanish when `A` is singular). -/
theorem ttest_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_smul' A (Units.mk0 c hc) h
  · have h' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      exact fun h2 => h h2.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

/-- Hansen, p. 230: with `V̂_θ̂ = n⁻¹V̂_θ` the Wald statistic (9.6) is
`W = (θ̂ − θ₀)'V̂_θ̂⁻¹(θ̂ − θ₀) = n(θ̂ − θ₀)'V̂_θ⁻¹(θ̂ − θ₀)` (for `n ≥ 1`). -/
theorem ttest_wald_scaled (d : EuclideanSpace ℝ q) (V : Matrix q q ℝ) {n : ℕ} (hn : 0 < n) :
    inner ℝ d (mulVecE ((n : ℝ)⁻¹ • V)⁻¹ d) = (n : ℝ) * inner ℝ d (mulVecE V⁻¹ d) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ttest_inv_smul (inv_ne_zero hn'), inv_inv]
  simp [mulVecE, Matrix.smul_mulVec, real_inner_smul_right]

omit mΩ [DecidableEq q] in
/-- Hansen, p. 230: for a linear hypothesis `r(β) = R'β` the Wald statistic is
`W = n(R'β̂ − θ₀)'(R'V̂_βR)⁻¹(R'β̂ − θ₀)` (here `Rt = R'`). -/
theorem ttest_wald_linear [DecidableEq q] (Rt : Matrix q k ℝ) (Vhat : ℕ → Ω → Matrix k k ℝ)
    (θ₀ : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) :
    waldTheta (mulVecE Rt) (fun _ => Rt) y x Vhat θ₀ n ω =
      (n : ℝ) * inner ℝ (mulVecE Rt (olsB y x n ω) - θ₀)
        (mulVecE (Rt * Vhat n ω * Rt.transpose)⁻¹ (mulVecE Rt (olsB y x n ω) - θ₀)) :=
  rfl

/-- The `χ²_q` tail at the quantile: `1 − G_q(q_{1−α}) = α`. -/
theorem ttest_chiSq_cv {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - cdf (chiSq m) (quantile (cdf (chiSq m)) (1 - α)) = α := by
  rw [(cv_chiSq_quantile hm (by linarith : (0 : ℝ) < 1 - α) (by linarith)).1]
  ring

/-- `P[W > c] → 1 − G_q(c)` from `W →d χ²_q` (the distribution function of `χ²_q` is
continuous). -/
theorem ttest_chiSq_tail [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    [IsProbabilityMeasure (chiSq m)] {W : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop id (fun _ => P) (chiSq m)) (c : ℝ) :
    Tendsto (fun n => P.real {ω | c < W n ω}) atTop (𝓝 (1 - cdf (chiSq m) c)) := by
  have hcdf : (fun v => (chiSq m).real {z : ℝ | id z ≤ v}) = cdf (chiSq m) := funext fun v => by
    rw [cdf_eq_real]
    rfl
  have h1 := basic_asymptotic_size hW (c := c)
    (by rw [hcdf]; exact (cv_chiSq_continuous hm).continuousAt)
  rwa [congrFun hcdf c] at h1

/-- Hansen, **Theorem 9.2** (p. 230): under Assumptions 7.2, 7.3, 7.4 and `H₀ : θ = θ₀ ∈ ℝ^q`
(`θ₀ = r(β)`), for any consistent measurable `V̂_β`, `W →d χ²_q`, and for every `c`,
`P[W > c] → 1 − G_q(c)`; with `c = q_{1−α}(χ²_q)` the test "reject if `W > c`" has asymptotic
size `α`. -/
theorem theorem_9_2 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldTheta r Rf y x Vhat (r (projCoef P y x))) atTop id (fun _ => P)
        (chiSq (Fintype.card q)) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < waldTheta r Rf y x Vhat (r (projCoef P y x)) n ω})
        atTop (𝓝 (1 - cdf (chiSq (Fintype.card q)) c))) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldTheta r Rf y x Vhat (r (projCoef P y x)) n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hW := theorem_7_13 h h3 h4 hV hVm
  refine ⟨hW, ttest_chiSq_tail hm hW, ?_⟩
  have h1 := ttest_chiSq_tail hm hW (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-- Hansen, (9.7), p. 231: with `X'X = nQ̂_XX`, the homoskedastic Wald statistic
`n(R'β̂ − θ₀)'(R'Q̂_XX⁻¹Rs²)⁻¹(R'β̂ − θ₀)` equals
`(R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/s²` (for `n ≥ 1`, `s² ≠ 0`, `Q̂_XX` nonsingular). -/
theorem eq_9_7 (Rt : Matrix q k ℝ) (Q : Matrix k k ℝ) (hQ : Q.det ≠ 0) (d : EuclideanSpace ℝ q)
    {n : ℕ} (hn : 0 < n) {s2 : ℝ} (hs2 : s2 ≠ 0) :
    (n : ℝ) * inner ℝ d (mulVecE (Rt * (s2 • Q⁻¹) * Rt.transpose)⁻¹ d) =
      inner ℝ d (mulVecE (Rt * ((n : ℝ) • Q)⁻¹ * Rt.transpose)⁻¹ d) / s2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have e1 : ((n : ℝ) • Q)⁻¹ = (n : ℝ)⁻¹ • Q⁻¹ := ttest_inv_smul hn' Q
  have e2 : Rt * (s2 • Q⁻¹) * Rt.transpose = (s2 * n) • (Rt * ((n : ℝ) • Q)⁻¹ * Rt.transpose) := by
    rw [e1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_assoc, mul_inv_cancel₀ hn', mul_one]
  rw [e2, ttest_inv_smul (mul_ne_zero hs2 hn')]
  simp only [mulVecE, Matrix.smul_mulVec]
  field_simp
  simp [WithLp.toLp_smul, real_inner_smul_right]
  field_simp

/-- Hansen, **Theorem 9.3** (p. 232): under Assumptions 7.2 and 7.3, `E[e² | X] = σ² > 0` and
`H₀ : θ = θ₀`, the homoskedastic Wald statistic satisfies `W⁰ →d χ²_q`, and
`P[W⁰ > c] → α` for `c = q_{1−α}(χ²_q)`. -/
theorem theorem_9_3 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldTheta r Rf y x (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
        (r (projCoef P y x))) atTop id (fun _ => P) (chiSq (Fintype.card q)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldTheta r Rf y x (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
          (r (projCoef P y x)) n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hW := theorem_7_14 h h3 h27
  refine ⟨hW, ?_⟩
  have h1 := ttest_chiSq_tail hm hW (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

end Hansen.HypothesisTesting
