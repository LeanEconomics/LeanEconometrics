/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Functions
import HANAsymptoticLeastSquares.Instance
import HAYLargeSampleTheory.Testing
import EMFSamplingDistributions.NormalCdf
import EMFSamplingDistributions.CriticalValues
import EMFAsymptotics.CDF

/-!
# Standard errors, t-statistics, confidence intervals and Wald statistics

Hansen, *Econometrics* (2022), §§7.11–7.18, pp. 177–186.

Defined: the asymptotic standard error `s(θ̂ⱼ) = √(n⁻¹[V̂_θ]ⱼⱼ)` (`seTheta`, §7.11 and (7.30)), the
t-statistic (7.33) (`tStat`), the interval (7.35) (`ciTheta`) and the Wald statistic (7.37)
(`waldTheta`); **Assumption 7.4** is the hypothesis `(R'V_βR).PosDef`.

Proved: **Theorem 7.11** (`theorem_7_11`), (7.34) `P[|Z| ≤ u] = 2Φ(u) − 1` (`eq_7_34`),
**Theorem 7.12** (coverage `→ 2Φ(c) − 1`, and `→ 1 − α` for `c = Φ⁻¹(1 − α/2)`:
`theorem_7_12`, `inf_ci_coverage_alpha`), the forecast-error variance (7.36) (`eq_7_36`),
`W = T²` for `q = 1` (`inf_wald_eq_tsq`), **Theorem 7.13** (`theorem_7_13`), **Theorem 7.14**
(homoskedastic Wald (7.38), `theorem_7_14`), and the asymptotic coverage of the confidence
ellipse of §7.18 (`inf_region_coverage`). Non-vacuity: the heteroskedastic design of `Instance`
satisfies Assumptions 7.2–7.4 for `r(β) = β` (`inst_assumption74`), and the homoskedastic
design satisfies the hypotheses of Theorem 7.14 (`insto_homoskedastic`).

Reduction: the t-ratio is Hayashi's scalar Slutsky step `test_div_sqrt` and the Wald limit his
`test_wald_core` (F4's `lemma_2_4_d` with F3's `χ²` law of `Z'V⁻¹Z`); the convergence of
coverage probabilities is F4's cdf characterisation of `→d` (`cdf_tendstoInDistribution_iff`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-- Hansen, §7.11 (p. 177) and (7.30): the asymptotic standard error of `θ̂ⱼ`,
`s(θ̂ⱼ) = √([V̂_θ̂]ⱼⱼ) = √(n⁻¹[R̂'V̂_βR̂]ⱼⱼ)`. -/
noncomputable def seTheta (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (n : ℕ) (ω : Ω) :
    ℝ :=
  √((n : ℝ)⁻¹ * vTheta Rf y x Vhat n ω j j)

/-- Hansen, (7.33), p. 179: the t-statistic `T(θ) = (θ̂ⱼ − θ)/s(θ̂ⱼ)` for the `j`-th component of
`θ = r(β)`. -/
noncomputable def tStat (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (r (olsB y x n ω) j - θ) / seTheta Rf y x Vhat j n ω

/-- Hansen, (7.35), p. 180: the interval `Ĉ = [θ̂ⱼ − c·s(θ̂ⱼ), θ̂ⱼ + c·s(θ̂ⱼ)]`. -/
noncomputable def ciTheta (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (r (olsB y x n ω) j - c * seTheta Rf y x Vhat j n ω)
    (r (olsB y x n ω) j + c * seTheta Rf y x Vhat j n ω)

/-- Hansen, (7.37), p. 184: the Wald statistic `W(θ) = n(θ̂ − θ)'V̂_θ⁻¹(θ̂ − θ)`. -/
noncomputable def waldTheta (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (θ : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (r (olsB y x n ω) - θ)
    (mulVecE (vTheta Rf y x Vhat n ω)⁻¹ (r (olsB y x n ω) - θ))

/-! ### Measurability -/

omit [Fintype q] [DecidableEq q] in
/-- `V̂_θ` is measurable. -/
theorem inf_measurable_vTheta {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (hRf : Measurable Rf) (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hVm : ∀ n, Measurable (Vhat n)) (n : ℕ) :
    Measurable (vTheta Rf y x Vhat n) := by
  have hR : Measurable fun ω => Rf (olsB y x n ω) := hRf.comp (setup_measurable_olsB hy hx n)
  have hRt : Measurable fun ω => (Rf (olsB y x n ω)).transpose :=
    Measurable.of_eval_matrix _ fun i j => hR.eval_matrix
  exact setup_measurable_matMul (setup_measurable_matMul hR (hVm n)) hRt

omit [Fintype q] [DecidableEq q] in
/-- The t-statistic is measurable. -/
theorem inf_measurable_tStat [Finite q] {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (hr : Measurable r) (hRf : Measurable Rf)
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hVm : ∀ n, Measurable (Vhat n)) (j : q) (θ : ℝ) (n : ℕ) :
    Measurable (tStat r Rf y x Vhat j θ n) := by
  have h1 : Measurable fun ω => r (olsB y x n ω) j :=
    (covstat_measurable_coord j).comp (hr.comp (setup_measurable_olsB hy hx n))
  have h2 : Measurable fun ω => vTheta Rf y x Vhat n ω j j :=
    (inf_measurable_vTheta hRf hy hx hVm n).eval_matrix
  exact (h1.sub measurable_const).div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul h2))

/-! ### The t-statistic -/

/-- A coordinate of an asymptotically normal vector: if `√n Wₙ →d N(0, V)` then
`√n Wₙⱼ →d N(0, V_jj)`. -/
theorem inf_coord_clt [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ q}
    {V : Matrix q q ℝ} (hV : V.PosSemidef)
    (hW : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • W n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 V)) (j : q) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * W n ω j) atTop id (fun _ => P)
      (gaussianReal 0 (V j j).toNNReal) := by
  have h1 := hW.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- `a/√(n⁻¹D) = √n·a/√D` for `n ≥ 1`. -/
theorem inf_div_sqrt_eq (a D : ℝ) {n : ℕ} (hn : 0 < n) :
    a / √((n : ℝ)⁻¹ * D) = √(n : ℝ) * a / √D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_mul (inv_nonneg.2 hn'.le), Real.sqrt_inv]
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  by_cases hD : √D = 0
  · simp [hD]
  · field_simp

omit [DecidableEq q] in
/-- Hansen, **Theorem 7.11** (p. 180): under Assumptions 7.2, 7.3 and 7.4
(`V_θ = R'V_βR > 0`), for any consistent measurable `V̂_β` (Theorems 7.6–7.7),
`T(θ) →d Z ~ N(0, 1)` and `|T(θ)| →d |Z|`. -/
theorem theorem_7_11 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) :
    TendstoInDistribution (tStat r Rf y x Vhat j (r (projCoef P y x) j)) atTop id (fun _ => P)
        (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω => |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω|)
        atTop (fun z : ℝ => |z|) (fun _ => P) (gaussianReal 0 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  have hc := inf_coord_clt (W := fun n ω => r (olsB y x n ω) - r (projCoef P y x))
    h4.posSemidef (theorem_7_9 h h3) j
  have hD := theorem_7_10 h.toAssumption71 h3.cont hV j j
  have hDm : ∀ n, Measurable fun ω => vTheta Rf y x Vhat n ω j j := fun n =>
    (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n).eval_matrix
  have h1 := test_div_sqrt h4.diag_pos hc hD hDm
  have hT : TendstoInDistribution (tStat r Rf y x Vhat j (r (projCoef P y x) j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
    refine setup_tendstoInDistribution_congr h1 1 (fun n hn ω => ?_) fun n =>
      (inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j _ n).aemeasurable
    simp only [tStat, seTheta, PiLp.sub_apply]
    rw [inf_div_sqrt_eq _ _ hn]
  exact ⟨hT, hT.continuous_comp continuous_abs⟩

/-- Hansen, (7.34), p. 180: for `Z ~ N(0, 1)` and `u ≥ 0`, `P[|Z| ≤ u] = 2Φ(u) − 1`. -/
theorem eq_7_34 {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {z : ℝ | |z| ≤ u} = 2 * normCDF u - 1 := by
  have hset : {z : ℝ | |z| ≤ u} = Set.Icc (-u) u := by
    ext z
    simp [abs_le]
  have h1 : (gaussianReal 0 1).real (Set.Icc (-u) u) =
      (gaussianReal 0 1).real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic (-u)) := by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
    have hd : Set.Ioc (-u) u = Set.Iic u \ Set.Iic (-u) := by
      ext z
      simp [and_comm]
    rw [measureReal_congr (Ioc_ae_eq_Icc (μ := gaussianReal 0 1)).symm, hd,
      measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
  rw [hset, h1, ← cdf_eq_real, ← cdf_eq_real, ← normCDF, ← normCDF, ncdf_neg]
  ring

/-- The map `v ↦ P[|Z| ≤ v]` is continuous at every `c > 0`. -/
theorem inf_continuousAt_abs_cdf {c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun v => (gaussianReal 0 1).real {z : ℝ | |z| ≤ v}) c := by
  have h1 : ContinuousAt (fun v => 2 * normCDF v - 1) c :=
    ((ncdf_continuous.const_mul 2).sub continuous_const).continuousAt
  refine h1.congr ?_
  filter_upwards [eventually_gt_nhds hc] with v hv
  exact (eq_7_34 hv.le).symm

/-- On `s(θ̂ⱼ) > 0`, `θ ∈ Ĉ` iff `|T(θ)| ≤ c` (p. 180). -/
theorem inf_mem_ci_iff {θhat se θ c : ℝ} (hs : 0 < se) :
    θ ∈ Set.Icc (θhat - c * se) (θhat + c * se) ↔ |(θhat - θ) / se| ≤ c := by
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- If `Dₙ →p v > 0` then `P[Dₙ ≤ 0] → 0`. -/
theorem inf_prob_nonpos {D : ℕ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hD : TendstoInMeasure P D atTop (fun _ => v)) :
    Tendsto (fun n => P {ω | D n ω ≤ 0}) atTop (𝓝 0) := by
  have h1 := (tendstoInMeasure_iff_dist.1 hD) v hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  change D n ω ≤ 0 at hω
  change v ≤ dist (D n ω) v
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
  linarith

omit [DecidableEq q] in
/-- Hansen, **Theorem 7.12** (p. 181): under Assumptions 7.2–7.4, for the interval (7.35) with
any `c > 0`, `P[θⱼ ∈ Ĉ] → P[|Z| ≤ c] = 2Φ(c) − 1`. -/
theorem theorem_7_12 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => P.real {ω | r (projCoef P y x) j ∈ ciTheta r Rf y x Vhat j c n ω}) atTop
      (𝓝 (2 * normCDF c - 1)) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set θ := r (projCoef P y x) j
  set T := tStat r Rf y x Vhat j θ
  have hTm := inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j θ
  have hT := (theorem_7_11 h h3 h4 hV hVm j).2
  have hB := (cdf_tendstoInDistribution_iff
    (fun n => (continuous_abs.measurable.comp (hTm n)).aemeasurable)
    continuous_abs.measurable.aemeasurable).1 hT c (inf_continuousAt_abs_cdf hc)
  rw [eq_7_34 hc.le] at hB
  -- the event `s(θ̂ⱼ) = 0` has vanishing probability
  set E : ℕ → Set Ω := fun n => {ω | vTheta Rf y x Vhat n ω j j ≤ 0}
  have hE : Tendsto (fun n => P.real (E n)) atTop (𝓝 0) := by
    have h1 := inf_prob_nonpos h4.diag_pos (theorem_7_10 h.toAssumption71 h3.cont hV j j)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [measureReal_def]
    exact h2
  have hsub : ∀ n, 0 < n → ∀ ω, ω ∉ E n →
      (θ ∈ ciTheta r Rf y x Vhat j c n ω ↔ |T n ω| ≤ c) := fun n hn ω hω => by
    have hD : 0 < vTheta Rf y x Vhat n ω j j := not_le.1 hω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact inf_mem_ci_iff (Real.sqrt_pos.2 (mul_pos (inv_pos.2 hn') hD))
  have hup : ∀ᶠ n in atTop, P.real {ω | θ ∈ ciTheta r Rf y x Vhat j c n ω} ≤
      P.real {ω | |T n ω| ≤ c} + P.real (E n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hsub n hn ω hωE).1 hω)
  have hlo : ∀ᶠ n in atTop, P.real {ω | |T n ω| ≤ c} - P.real (E n) ≤
      P.real {ω | θ ∈ ciTheta r Rf y x Vhat j c n ω} := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_le_iff_le_add]
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hsub n hn ω hωE).2 hω)
  have hL1 := hB.sub hE
  have hL2 := hB.add hE
  rw [sub_zero] at hL1
  rw [add_zero] at hL2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1 hL2 hlo hup

omit [DecidableEq q] in
/-- Hansen, Theorem 7.12 (p. 181) with `c = Φ⁻¹(1 − α/2)`: `P[θⱼ ∈ Ĉ] → 1 − α`. (With the
rounded `c = 1.96` the limit is `2Φ(1.96) − 1`, not exactly `0.95`; corrections 4.) -/
theorem inf_ci_coverage_alpha [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | r (projCoef P y x) j ∈
      ciTheta r Rf y x Vhat j (quantile (cdf (gaussianReal 0 1)) (1 - α / 2)) n ω}) atTop
      (𝓝 (1 - α)) := by
  classical
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hsymm : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  obtain ⟨hc, h2, -⟩ := quantile_two_sided (gaussianReal 0 1) (fun z => measure_singleton z)
    hsymm hα0 hα1
  have h1 := theorem_7_12 h h3 h4 hV hVm j hc
  have he : 2 * normCDF (quantile (cdf (gaussianReal 0 1)) (1 - α / 2)) - 1 = 1 - α := by
    rw [← eq_7_34 hc.le]
    have hs : {z : ℝ | |z| ≤ quantile (cdf (gaussianReal 0 1)) (1 - α / 2)} =
        {z : ℝ | quantile (cdf (gaussianReal 0 1)) (1 - α / 2) < |z|}ᶜ := by
      ext z
      simp
    rw [hs, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
      continuous_abs.measurable), h2]
  rwa [he] at h1

/-! ### Forecast intervals -/

/-- Hansen, (7.36), p. 184: if the out-of-sample error `e` is independent of the in-sample
`Z = x'(β̂ − β)` and `E e = 0`, the forecast error `e − Z` has
`E[(e − Z)²] = E e² + E Z²` (`= σ²(x) + x'V_β̂x` conditionally on `X_{n+1} = x`). -/
theorem eq_7_36 [IsProbabilityMeasure P] {e Z : Ω → ℝ} (he : MemLp e 2 P) (hZ : MemLp Z 2 P)
    (hind : IndepFun e Z P) (he0 : ∫ ω, e ω ∂P = 0) :
    ∫ ω, (e ω - Z ω) ^ 2 ∂P = ∫ ω, e ω ^ 2 ∂P + ∫ ω, Z ω ^ 2 ∂P := by
  have hcross : ∫ ω, e ω * Z ω ∂P = 0 := by
    have h1 := hind.integral_mul_eq_mul_integral he.aestronglyMeasurable hZ.aestronglyMeasurable
    simp only [Pi.mul_apply] at h1
    rw [h1, he0, zero_mul]
  have hi1 : Integrable (fun ω => e ω ^ 2) P := he.integrable_sq
  have hi2 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  have hi3 : Integrable (fun ω => e ω * Z ω) P := he.integrable_mul hZ
  have hexp : (fun ω => (e ω - Z ω) ^ 2) =
      fun ω => e ω ^ 2 - 2 * (e ω * Z ω) + Z ω ^ 2 := funext fun ω => by ring
  rw [hexp, integral_add (f := fun ω => e ω ^ 2 - 2 * (e ω * Z ω)) (g := fun ω => Z ω ^ 2)
    (hi1.sub (hi3.const_mul 2)) hi2,
    integral_sub (f := fun ω => e ω ^ 2) (g := fun ω => 2 * (e ω * Z ω)) hi1 (hi3.const_mul 2),
    integral_const_mul, hcross]
  ring

/-! ### Wald statistics -/

/-- Hansen, p. 184: for `q = 1`, `W(θ) = n(θ̂ − θ)V̂_θ⁻¹(θ̂ − θ) = T(θ)²` (for `V̂_θ ≥ 0`). -/
theorem inf_wald_eq_tsq (a D : ℝ) (n : ℕ) (hD : 0 ≤ D) :
    (n : ℝ) * (a * (D⁻¹ * a)) = (a / √((n : ℝ)⁻¹ * D)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) hD),
    div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Hansen, **Theorem 7.13** (p. 184): under Assumptions 7.2, 7.3 and 7.4, for any consistent
measurable `V̂_β`, `W(θ) →d χ²_q`. (`χ²_q` is a probability law by F3's
`chisq_isProbabilityMeasure`.) -/
theorem theorem_7_13 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) :
    TendstoInDistribution (waldTheta r Rf y x Vhat (r (projCoef P y x))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hc := theorem_7_9 h h3
  have hQn := theorem_7_10 h.toAssumption71 h3.cont hV
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x)))
        (mulVecE (vTheta Rf y x Vhat n ω)⁻¹
          (√(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x))))) P := fun n => by
    have h0 : Measurable fun ω => r (olsB y x n ω) - r (projCoef P y x) :=
      (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
    have hv : Measurable fun ω => √(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x)) :=
      h0.const_smul (√(n : ℝ))
    have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core h4 hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, waldTheta]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq q] in
/-- Under `E[e² | X] = σ² > 0`, `R'V_βR = R'Q_XX⁻¹Rσ²` is positive definite when `R` has
rank `q` (no separate Assumption 7.4 is needed). -/
theorem inf_homo_posDef [IsProbabilityMeasure P] (h : Assumption72 P y x) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) {Rt : Matrix q k ℝ}
    (hR : Rt.rank = Fintype.card q) :
    avar P y x (projCoef P y x) = σ2 • (sigmaXX P x)⁻¹ ∧
      (Rt * avar P y x (projCoef P y x) * Rt.transpose).PosDef := by
  have hav := eq_2_6_5 (h.toAssumption71.meas_x 0) (setup_g_memLp_two h _) h27
  refine ⟨hav, ?_⟩
  have hB : (σ2 • (sigmaXX P x)⁻¹).PosDef := h.posDef.inv.smul h27.1
  have h1 := (theorem_A_4_1 (σ2 • (sigmaXX P x)⁻¹) Rt.transpose).2 hB
    (by rw [Matrix.rank_transpose, hR])
  rw [Matrix.transpose_transpose] at h1
  rw [hav]
  exact h1

/-- Hansen, (7.38) and **Theorem 7.14** (p. 185): under Assumptions 7.2 and 7.3 and
`E[e² | X] = σ² > 0`, the homoskedastic Wald statistic `W⁰(θ)` (with
`V̂⁰_θ = R̂'Q̂_XX⁻¹R̂s²`) satisfies `W⁰(θ) →d χ²_q`. -/
theorem theorem_7_14 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) :
    TendstoInDistribution (waldTheta r Rf y x (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      (r (projCoef P y x))) atTop id (fun _ => P) (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  obtain ⟨hav, h4⟩ := inf_homo_posDef h h27 h3.rank
  have hE := (homo_integral_sq (hA.meas_x 0) h27).2
  have hV : PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      (avar P y x (projCoef P y x)) := by
    have h1 := theorem_7_5 h.toAssumption71
    rw [hE] at h1
    rw [hav]
    exact h1
  have hVm : ∀ n, Measurable fun ω => olsS2L y x n ω • (sxx x n ω)⁻¹ := fun n =>
    (homo_measurable_s2 hA.meas_y hA.meas_x n).smul
      (setup_measurable_inv.comp (setup_measurable_sxx hA.meas_x n))
  exact theorem_7_13 h h3 h4 hV hVm

/-- Hansen, §7.18 (p. 185): the confidence ellipse `Ĉ = {θ : W(θ) ≤ c_{1−α}}`, `c_{1−α}` the
`1 − α` quantile of `χ²_q`, has asymptotic coverage `P[θ ∈ Ĉ] → 1 − α`. -/
theorem inf_region_coverage [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | waldTheta r Rf y x Vhat (r (projCoef P y x)) n ω ≤
      quantile (cdf (chiSq (Fintype.card q))) (1 - α)}) atTop (𝓝 (1 - α)) := by
  have hk : 0 < Fintype.card q := Fintype.card_pos
  have hA := setup_olsAssumptions h.toAssumption71
  have hW := theorem_7_13 h h3 h4 hV hVm
  have hWm : ∀ n, AEMeasurable (waldTheta r Rf y x Vhat (r (projCoef P y x)) n) P := fun n =>
    hW.forall_aemeasurable n
  have hcdf : (fun v => (chiSq (Fintype.card q)).real {z | id z ≤ v}) =
      cdf (chiSq (Fintype.card q)) := funext fun v => by
    rw [cdf_eq_real]
    rfl
  have h1 := (cdf_tendstoInDistribution_iff hWm aemeasurable_id).1 hW
    (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
    (by rw [hcdf]; exact (cv_chiSq_continuous hk).continuousAt)
  have h2 := (cv_chiSq_quantile hk (by linarith : (0 : ℝ) < 1 - α) (by linarith)).1
  rw [show (chiSq (Fintype.card q)).real {z | id z ≤ quantile (cdf (chiSq (Fintype.card q)))
    (1 - α)} = cdf (chiSq (Fintype.card q)) (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
    from congrFun hcdf _, h2] at h1
  exact h1

/-! ### Non-vacuity -/

/-- **Non-vacuity of Assumptions 7.2–7.4**: in the heteroskedastic design (`X = Z`, `Y = ZU`),
`r(β) = β` (with `R = I`) satisfies Assumption 7.3 and `V_θ = V_β = Ω > 0` (Assumption 7.4). -/
theorem insth_assumption74 :
    Assumption72 insthP insthY insthX ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef insthP insthY insthX) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * avar insthP insthY insthX (projCoef insthP insthY insthX) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose).PosDef := by
  refine ⟨insth_assumption72, func_linear_assumption73 1 Matrix.rank_one _, ?_⟩
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, avar, insth_sigmaXX, inv_one,
    Matrix.one_mul, Matrix.mul_one, insth_projCoef]
  exact insth_omega_pos

/-- The projection coefficient of Hayashi's constant-regressor design is `β = 0`. -/
theorem insto_projCoef : projCoef instP instY instX = 0 := by
  have hq : qXY instP instY instX = 0 := by
    ext a
    simp [qXY, inst_x_apply, instY, inst_integral_coord]
  rw [projCoef, hq]
  ext a
  simp [mulVecE]

/-- **Non-vacuity of Theorem 7.14**: Hayashi Ch 2's regression of i.i.d. `N(0, 1)` observations on
a constant satisfies Assumption 7.2 and `E[e² | X] = σ² = 1 > 0`, and `r(β) = β` satisfies
Assumption 7.3. -/
theorem insto_homoskedastic :
    Assumption72 instP instY instX ∧
      Assumption27 instP instY instX (projCoef instP instY instX) 1 ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef instP instY instX) := by
  rw [insto_projCoef]
  exact ⟨insto_assumption72, inst_assumptions.2.2.2, func_linear_assumption73 1 Matrix.rank_one _⟩

end Hansen.AsymptoticLeastSquares
