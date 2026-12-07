import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import EMFAsymptotics.CDF
import EMFSamplingDistributions.Quantile
import EMFSamplingDistributions.NormalCdf
import HANAsymptoticLeastSquares.Inference
import EMFSamplingDistributions.CriticalValues
import HANRestrictedEstimation.MinimumDistance
import EMFMatrixAlgebra.MoorePenrose
import HANRestrictedEstimation.Nonlinear
import HAYLargeSampleTheory.ExercisesB
import HANNormalRegression.Likelihood
import Mathlib.MeasureTheory.Measure.Real
import EMFSamplingDistributions.Noncentral
import EMFSamplingDistributions.GaussianQuadratic
import Mathlib.MeasureTheory.Constructions.Pi
import HANAsymptoticLeastSquares.ExercisesB
import HANRestrictedEstimation.IndependentSamples
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hypotheses, size, power and p-values

Hansen, *Econometrics* (2022), §§9.1–9.7, pp. 221–228.

Defined: the null and alternative sets of Definitions 9.1–9.2 (`nullSet`, `altSet`), the
rejection probability `P[T > c]` (`rejProb`, the size (9.4) under `H₀` and the power `π(θ)` of
§9.5 under `H₁`), the uniform size (`uniformSize`) and the asymptotic p-value `p = 1 − G(T)` of
§9.7 (`pValue`).

Proved: the null and alternative partition the parameter space; power is one minus the Type II
error probability and the size–power trade-off (both decrease in `c`); the uniform size bounds
every size; the asymptotic size `lim P[T > c] = 1 − G(c)` whenever `T →d ξ` and `G` is
continuous at `c` (`basic_asymptotic_size`); for the absolute t-statistic `1 − G(c) =
2(1 − Φ(c))` and the critical value `c = Φ⁻¹(1 − α/2)` gives asymptotic size exactly `α`; the
one-sided critical value `Φ(c) = 1 − α`; the randomised test "reject if `U < α`" has size and power
`α`; the p-value is decreasing in `T`, rejection at level `α` is `p < α`, and `p →d U[0, 1]`
under `H₀` (`basic_pValue_tendsto_uniform`, from F3's probability integral transform).

Departure: the uniformity of the p-value needs only a continuous null distribution `G`; the
book also assumes `G` strictly increasing (p. 227), which is used here only for the equivalence
"`T > c` iff `p < α`". The printed `2(1 − Φ(1.96)) = 0.05` (p. 224) is a rounding (as in Hansen
Ch 7, corrections 4); the exact critical value is the quantile `Φ⁻¹(0.975)`.
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.SamplingDistributions
open Hansen.AsymptoticLeastSquares

/-! ### Definitions 9.1–9.2 -/

/-- Hansen, **Definition 9.1** (p. 221): the null hypothesis `H₀ : β ∈ B₀` with
`B₀ = {β ∈ B : r(β) = θ₀}`. -/
def nullSet {β Θ : Type*} (B : Set β) (r : β → Θ) (θ₀ : Θ) : Set β :=
  {b | b ∈ B ∧ r b = θ₀}

/-- Hansen, **Definition 9.2** (p. 221): the alternative hypothesis `H₁ : β ∈ B, β ∉ B₀`. -/
def altSet {β Θ : Type*} (B : Set β) (r : β → Θ) (θ₀ : Θ) : Set β :=
  {b | b ∈ B ∧ b ∉ nullSet B r θ₀}

/-- Hansen, p. 222: `H₁` is the set `{β ∈ B : r(β) ≠ θ₀}`; `H₀` and `H₁` are disjoint and
together exhaust the parameter space `B`. -/
theorem basic_null_alt {β Θ : Type*} (B : Set β) (r : β → Θ) (θ₀ : Θ) :
    altSet B r θ₀ = {b | b ∈ B ∧ r b ≠ θ₀} ∧ Disjoint (nullSet B r θ₀) (altSet B r θ₀) ∧
      nullSet B r θ₀ ∪ altSet B r θ₀ = B := by
  refine ⟨?_, ?_, ?_⟩
  · ext b
    simp [altSet, nullSet]
    tauto
  · rw [Set.disjoint_left]
    intro b hb hb'
    exact hb'.2 hb
  · ext b
    simp only [nullSet, altSet, Set.mem_union, Set.mem_ofPred_eq]
    tauto

/-! ### Size and power -/

/-- Hansen, (9.4), p. 223, and §9.5, p. 225: the rejection probability `P[T > c]` of the test
"reject `H₀` if `T > c`"; the size when `H₀` is true, the power `π(θ)` when `H₁` is true. -/
noncomputable def rejProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℝ) (c : ℝ) :
    ℝ :=
  P.real {ω | c < T ω}

/-- Hansen, p. 223: the uniform size, the supremum of the size `P[T > c]` over a family of data
distributions satisfying `H₀`. -/
noncomputable def uniformSize {Ω ι : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω)
    (T : Ω → ℝ) (c : ℝ) : ℝ :=
  ⨆ i, rejProb (P i) T c

/-- Hansen, p. 223: the uniform size bounds the size under every null distribution. -/
theorem basic_le_uniformSize {Ω ι : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (T : Ω → ℝ) (c : ℝ) (i : ι) :
    rejProb (P i) T c ≤ uniformSize P T c :=
  le_ciSup (f := fun i => rejProb (P i) T c) ⟨1, by
    rintro _ ⟨j, rfl⟩
    exact measureReal_le_one⟩ i

/-- Hansen, §9.5, p. 225: the power `P[T > c]` equals one minus the probability `P[T ≤ c]` of
a Type II error. -/
theorem basic_power_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → ℝ} (hT : Measurable T) (c : ℝ) :
    rejProb P T c = 1 - P.real {ω | T ω ≤ c} := by
  have hs : {ω | c < T ω} = {ω | T ω ≤ c}ᶜ := by
    ext ω
    simp
  rw [rejProb, hs, probReal_compl_eq_one_sub (measurableSet_le hT measurable_const)]

/-- Hansen, §9.5, p. 225 (the size–power trade-off): increasing the critical value `c` decreases
the rejection probability, hence decreases both the size and the power. -/
theorem basic_rejProb_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (T : Ω → ℝ) : Antitone (rejProb P T) := by
  intro c c' hcc'
  exact measureReal_mono fun ω (hω : c' < T ω) => (lt_of_le_of_lt hcc' hω : c < T ω)

/-- The uniform law on `[0, 1]` puts mass `α` on `(−∞, α)` for `α ∈ [0, 1]`. -/
theorem basic_uniform_Iio {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio α) = α := by
  have hs : Set.Iio α ∩ Set.Icc 0 1 = Set.Ico 0 α := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [measureReal_restrict_apply measurableSet_Iio, hs, Real.volume_real_Ico_of_le hα0]
  ring

/-- Hansen, §9.5, p. 225: the randomised test "reject `H₀` if `U < α`" with `U ~ U[0, 1]` has
rejection probability exactly `α` under every data distribution: its size and its power are both
`α` (trivial power). -/
theorem basic_randomized_test {Ω ι : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω)
    {U : Ω → ℝ} (hU : ∀ i, HasLaw U (volume.restrict (Set.Icc 0 1)) (P i)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ι) :
    (P i).real {ω | U ω < α} = α := by
  rw [(hU i).measureReal_eq (p := fun u => u < α) measurableSet_Iio]
  exact basic_uniform_Iio hα0 hα1

/-! ### Asymptotic size -/

/-- Hansen, (9.5), p. 223, and p. 224 (asymptotic size): if `T →d ξ` and the distribution
function `G` of `ξ` is continuous at `c`, then `P[T > c] → P[ξ > c] = 1 − G(c)`. -/
theorem basic_asymptotic_size {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℕ → Ω → ℝ} {ξ : Ω' → ℝ} (hT : TendstoInDistribution T atTop ξ (fun _ => P) P')
    {c : ℝ} (hc : ContinuousAt (fun v => P'.real {ω | ξ ω ≤ v}) c) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 (1 - P'.real {ω | ξ ω ≤ c})) := by
  have h1 := (cdf_tendstoInDistribution_iff hT.forall_aemeasurable hT.aemeasurable_limit).1 hT
    c hc
  have he : ∀ n, P.real {ω | c < T n ω} = 1 - P.real {ω | T n ω ≤ c} := fun n => by
    have hs : {ω | c < T n ω} = {ω | T n ω ≤ c}ᶜ := by
      ext ω
      simp
    rw [hs, ← probReal_compl_eq_one_sub₀]
    exact nullMeasurableSet_le (hT.forall_aemeasurable n) aemeasurable_const
  simp_rw [he]
  exact h1.const_sub 1

/-- Hansen, (7.34) and p. 224: for `Z ~ N(0, 1)` and `c ≥ 0`, `P[|Z| > c] = 2(1 − Φ(c))`, the
asymptotic size of the test "reject if `|T| > c`". -/
theorem basic_abs_normal_tail {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {z : ℝ | c < |z|} = 2 * (1 - normCDF c) := by
  have hs : {z : ℝ | c < |z|} = {z : ℝ | |z| ≤ c}ᶜ := by
    ext z
    simp
  rw [hs, probReal_compl_eq_one_sub (measurableSet_le continuous_abs.measurable
    measurable_const), eq_7_34 hc]
  ring

/-- Hansen, p. 224: the critical value `c = Φ⁻¹(1 − α/2)` is positive and solves
`2(1 − Φ(c)) = α`, so the asymptotic size of the absolute t-test is exactly `α`. -/
theorem basic_two_sided_cv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < quantile (cdf (gaussianReal 0 1)) (1 - α / 2) ∧
      2 * (1 - normCDF (quantile (cdf (gaussianReal 0 1)) (1 - α / 2))) = α := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hsymm : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  obtain ⟨hc, h2, -⟩ := quantile_two_sided (gaussianReal 0 1) (fun z => measure_singleton z)
    hsymm hα0 hα1
  refine ⟨hc, ?_⟩
  rw [← basic_abs_normal_tail hc.le]
  exact h2

/-- Hansen, p. 224: the one-sided critical value `c = Φ⁻¹(1 − α)` solves `1 − Φ(c) = α`
(the test of `θ = θ₀` against `θ > θ₀` rejecting for `T > c`). -/
theorem basic_one_sided_cv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - normCDF (quantile (cdf (gaussianReal 0 1)) (1 - α)) = α := by
  change 1 - cdf (gaussianReal 0 1) (quantile (cdf (gaussianReal 0 1)) (1 - α)) = α
  rw [cdf_quantile_eq (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) ncdf_continuous (by linarith)
    (by linarith)]
  ring

/-! ### p-values -/

/-- Hansen, §9.7, p. 227: the asymptotic p-value `p = 1 − G(T)`. -/
def pValue (G : ℝ → ℝ) (T : ℝ) : ℝ := 1 - G T

/-- Hansen, p. 227: since `G` is increasing, the p-value is a decreasing function of `T`. -/
theorem basic_pValue_antitone {G : ℝ → ℝ} (hG : Monotone G) : Antitone (pValue G) :=
  fun _ _ h => sub_le_sub_left (hG h) 1

/-- Hansen, p. 227 and steps 5–6 on p. 228: with a continuous null distribution function `G`,
the critical value `c = q_{1−α}(G)` (so `1 − G(c) = α`) and `G` strictly increasing above `c`,
the decision "reject if `T > c`" is the decision "reject if `p < α`". -/
theorem basic_reject_iff_pValue {G : StieltjesFunction ℝ} (h0 : Tendsto G atBot (𝓝 0))
    (h1 : Tendsto G atTop (𝓝 1)) (hc : Continuous G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict : ∀ x, quantile G (1 - α) < x → G (quantile G (1 - α)) < G x) (T : ℝ) :
    quantile G (1 - α) < T ↔ pValue G T < α := by
  have hGc := cdf_quantile_eq h0 h1 hc (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)
  rw [pValue]
  constructor
  · intro h
    have := hstrict T h
    rw [hGc] at this
    linarith
  · intro h
    by_contra hle
    have := G.mono (not_lt.1 hle)
    rw [hGc] at this
    linarith

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem basic_uniform_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- `u ↦ 1 − u` preserves the uniform law on `[0, 1]`. -/
theorem basic_one_sub_uniform :
    MeasurePreserving (fun u : ℝ => 1 - u) (volume.restrict (Set.Icc 0 1))
      (volume.restrict (Set.Icc 0 1)) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  have hpre : (fun u : ℝ => 1 - u) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [hpre] at h

/-- Hansen, p. 227: if `T` has a null distribution `μ` without atoms, the p-value
`1 − G(T)` (`G` the distribution function of `μ`) is exactly uniform on `[0, 1]`. -/
theorem basic_pValue_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hT : HasLaw T μ P) (hμ : ∀ x, μ {x} = 0) :
    HasLaw (fun ω => pValue (cdf μ) (T ω)) (volume.restrict (Set.Icc 0 1)) P :=
  basic_one_sub_uniform.comp_hasLaw (quantile_pit hT hμ)

/-- Hansen, p. 227: under `H₀`, if `T →d ξ` and the law `μ` of `ξ` has no atoms, the asymptotic
p-value satisfies `p = 1 − G(T) →d U[0, 1]`. -/
theorem basic_pValue_tendsto_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1))]
    {T : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : TendstoInDistribution T atTop id (fun _ => P) μ) (hμ : ∀ x, μ {x} = 0) :
    TendstoInDistribution (fun n ω => pValue (cdf μ) (T n ω)) atTop id (fun _ => P)
      (volume.restrict (Set.Icc 0 1)) := by
  have hcont : Continuous (pValue (cdf μ)) :=
    continuous_const.sub (quantile_cdf_continuous μ hμ)
  have h1 := hT.continuous_comp hcont
  exact slutsky_tendstoInDistribution_id_of_hasLaw h1
    (basic_pValue_uniform (P := μ) (T := id) HasLaw.id hμ)

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Criterion-based statistics: minimum distance, F and Hausman (algebra)

Hansen, *Econometrics* (2022), §§9.11–9.15, pp. 232–236.

Proved (finite-sample algebra, for linear hypotheses `H₀ : R'β = θ₀` with `R` of rank `q`):
* §9.11: the criterion statistic `J = J(β̃) − J(β̂) ≥ 0` for nested minimisation
  (`crit_J_nonneg`), and `J(β̂) = 0` for the minimum distance criterion (`eq_9_9`);
* §9.12: for any symmetric nonsingular weight `Ŵ`, the minimum distance statistic is
  `J = n(R'β̂ − θ₀)'(R'Ŵ⁻¹R)⁻¹(R'β̂ − θ₀)` (`crit_mdJ_eq`); with `Ŵ = V̂_β⁻¹` the efficient
  statistic is the Wald statistic, `J* = W` (`crit_jStar_eq_wald`);
* §9.13: `SSE(β) = nσ̂² + s²J⁰(β)` (`crit_ssr_decomp`), so `β̃_cls` minimises `J⁰` over
  `R'β = θ₀` (`eq_9_11`), and
  `J⁰ = W⁰` (`crit_jZero_eq_waldHom`), with `W⁰` the homoskedastic Wald statistic (9.7);
* §9.14: the two forms (9.12)–(9.13) of the F statistic (`eq_9_12_13`), `F = J⁰/q`
  (`crit_fStat_eq_jZero`), and the algebraic part of **Theorem 9.6**, `F = W⁰/q`
  (`theorem_9_6`); `SSE(β̃_cls) − SSE(β̂) = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)`
  (`crit_ssr_diff`);
* §9.15: for every generalised inverse `A⁻` of `A = V̂R(R'V̂R)⁻¹R'V̂` (in particular the
  Moore–Penrose inverse), `β̂ − β̃_emd` lies in the column space of `A` and
  `H = n(β̂ − β̃_emd)'A⁻(β̂ − β̃_emd) = n(β̂ − β̃_emd)'R(R'V̂R)⁻¹R'(β̂ − β̃_emd) = W`
  (`crit_hausman_eq_wald`).

Correction (§9.15, p. 236): the printed step `(V̂R(R'V̂R)⁻¹R'V̂)⁻ = R(R'V̂R)⁻¹R'` with `⁻` the
Moore–Penrose inverse is false (F1 `mp_hausman_printed_false`); `R(R'V̂R)⁻¹R'` is only a reflexive
generalised inverse (F1 `mp_hausman_reflexive`). The Hausman statistic itself is right, because
the quadratic form is the same for every generalised inverse on the column space (F1
`mp_quadForm_invariant`), which is how `crit_hausman_eq_wald` is proved.

Conventions are those of Hansen Ch 8: `R` is `k × q`, vectors are `k → ℝ`, `X` is the `n × k`
data matrix, `mdJ`, `mdCoef`, `clsCoef` and Hayashi's `ssr`, `olsCoef`.
-/

namespace Hansen.HypothesisTesting

open Matrix
open Hansen.RestrictedEstimation Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-! ### §9.11 Criterion-based tests -/

omit [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hansen, §9.11, p. 232: if `β̂` minimises `J` over `B` and `β̃ ∈ B₀ ⊂ B`, then
`J = J(β̃) − J(β̂) ≥ 0`. -/
theorem crit_J_nonneg {β : Type*} (J : β → ℝ) {B B₀ : Set β} (hB : B₀ ⊆ B) {bhat btil : β}
    (hmin : ∀ b ∈ B, J bhat ≤ J b) (hbtil : btil ∈ B₀) : 0 ≤ J btil - J bhat :=
  sub_nonneg.2 (hmin btil (hB hbtil))

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hansen, (9.9), p. 232: the minimum distance criterion vanishes at `β̂`, `J(β̂) = 0`, so the
minimum distance statistic is `J = J(β̃_md)`. -/
theorem eq_9_9 (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) : mdJ nn b W b = 0 := by
  simp [mdJ]

/-! ### §9.12 The minimum distance statistic for linear hypotheses -/

omit [DecidableEq k] in
/-- The core identity: with `G = R'AR` nonsingular and `u = RG⁻¹d`, `u'Au = d'G⁻¹d`. -/
theorem crit_quad_core (A : Matrix k k ℝ) (R : Matrix k q ℝ) (hG : (Rᵀ * A * R).det ≠ 0)
    (d : q → ℝ) :
    (R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d)) ⬝ᵥ (A *ᵥ (R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d))) =
      d ⬝ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ d) := by
  set M := (Rᵀ * A * R)⁻¹
  have hGM : (Rᵀ * A * R) * M = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)
  have h1 : (R *ᵥ (M *ᵥ d)) ⬝ᵥ (A *ᵥ (R *ᵥ (M *ᵥ d))) =
      (M *ᵥ d) ⬝ᵥ ((Rᵀ * A * R) *ᵥ (M *ᵥ d)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [h1, mulVec_mulVec, hGM, one_mulVec, dotProduct_comm]

omit [DecidableEq k] [DecidableEq q] in
/-- `(A *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u)` for symmetric `A`. -/
theorem crit_dot_symm {A : Matrix k k ℝ} (hA : Aᵀ = A) (u : k → ℝ) :
    (A *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- Hansen, §9.12, p. 232: for a linear hypothesis `R'β = θ₀` and a symmetric nonsingular weight
`Ŵ` with `R'Ŵ⁻¹R` nonsingular, the minimum distance statistic is
`J = J(β̃_md) = n(R'β̂ − θ₀)'(R'Ŵ⁻¹R)⁻¹(R'β̂ − θ₀)`. -/
theorem crit_mdJ_eq (nn : ℝ) (b : k → ℝ) {W : Matrix k k ℝ} (hWt : Wᵀ = W) (hW : W.det ≠ 0)
    (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ) :
    mdJ nn b W (mdCoef b W R c) =
      nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  set d := Rᵀ *ᵥ b - c
  set M := (Rᵀ * W⁻¹ * R)⁻¹
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hWi : (W⁻¹)ᵀ = W⁻¹ := by rw [transpose_nonsing_inv, hWt]
  have hx : b - mdCoef b W R c = W⁻¹ *ᵥ (R *ᵥ (M *ᵥ d)) := by
    rw [mdCoef, sub_sub_cancel, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hWW : W *ᵥ (W⁻¹ *ᵥ (R *ᵥ (M *ᵥ d))) = R *ᵥ (M *ᵥ d) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hWu, one_mulVec]
  rw [mdJ, hx, hWW, crit_dot_symm hWi, crit_quad_core W⁻¹ R hRW d]

/-- Hansen, §9.12, p. 233: with the efficient weight `Ŵ = V̂_β⁻¹` (`V̂_β` symmetric, nonsingular,
`R'V̂_βR` nonsingular), the efficient minimum distance statistic equals the Wald statistic:
`J* = n(β̂ − β̃_emd)'V̂_β⁻¹(β̂ − β̃_emd) = n(R'β̂ − θ₀)'(R'V̂_βR)⁻¹(R'β̂ − θ₀) = W`. -/
theorem crit_jStar_eq_wald (nn : ℝ) (b : k → ℝ) {V : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hV : V.det ≠ 0) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) (c : q → ℝ) :
    mdJ nn b V⁻¹ (mdCoef b V⁻¹ R c) =
      nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hV)
  have hVit : (V⁻¹)ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hdet : V⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det V (isUnit_iff_ne_zero.2 hV)).ne_zero
  have h := crit_mdJ_eq nn b hVit hdet R (by rwa [hVi]) c
  rwa [hVi] at h

/-! ### §§9.13–9.14 Homoskedastic minimum distance and F statistics -/

/-- Hansen, p. 234: the bias-corrected error variance `s² = SSE(β̂)/(n − k)`. -/
noncomputable def critS2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - Fintype.card k)

/-- Hansen, (9.7), p. 231: the homoskedastic Wald statistic
`W⁰ = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/s²`. -/
noncomputable def waldHom (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) / critS2 X y

/-- Hansen, §9.13, p. 233: the homoskedastic minimum distance criterion
`J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)/s²`, `Q̂_XX = n⁻¹X'X`. -/
noncomputable def jZeroFn (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : ℝ :=
  mdJ (Fintype.card n) (olsCoef X y) ((critS2 X y)⁻¹ • ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))) β

/-- Hansen, p. 234: the statistic `J⁰ = J⁰(β̃_cls)`. -/
noncomputable def jZero (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  jZeroFn X y (clsCoef X y R c)

/-- Hansen, (9.13), p. 234: the F statistic `F = (SSE(β̃_cls) − SSE(β̂_ols))/(qs²)`. -/
noncomputable def fStat (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  (ssr X y (clsCoef X y R c) - ssr X y (olsCoef X y)) / (Fintype.card q * critS2 X y)

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Scaling the weight scales the criterion: `J(β; aŴ) = aJ(β; Ŵ)`. -/
theorem crit_mdJ_smul (nn a : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (β : k → ℝ) :
    mdJ nn b (a • W) β = a * mdJ nn b W β := by
  simp only [mdJ, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- `β̃_cls` is the minimum distance estimator with weight `X'X`. -/
theorem crit_cls_eq_md (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    clsCoef X y R c = mdCoef (olsCoef X y) (Xᵀ * X) R c := by
  rw [eq_8_8, mdCoef]

/-- Hansen, p. 234 (with (8.21)): for `X'X` nonsingular and `R` of rank `q`,
`SSE(β̃_cls) − SSE(β̂) = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)`. -/
theorem crit_ssr_diff (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) :
    ssr X y (clsCoef X y R c) - ssr X y (olsCoef X y) =
      (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) := by
  have hXt : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hRW : (Rᵀ * (Xᵀ * X)⁻¹ * R).det ≠ 0 := cls_det_ne_zero X hX R hR
  have h1 := (eq_1_2_1 X hX y (clsCoef X y R c)).1
  have h2 := crit_mdJ_eq 1 (olsCoef X y) hXt hX R hRW c
  rw [← crit_cls_eq_md, mdJ, one_mul] at h2
  rw [h1, h2]
  ring

/-- Hansen, (8.21), p. 234: `SSE(β) = nσ̂² + s²J⁰(β)` for every `β` (`nσ̂² = SSE(β̂)`). -/
theorem crit_ssr_decomp [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hs : critS2 X y ≠ 0) (β : k → ℝ) :
    ssr X y β = ssr X y (olsCoef X y) + critS2 X y * jZeroFn X y β := by
  have h := eq_8_21 X hX y β
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [jZeroFn, crit_mdJ_smul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, h]
  rw [olsResid, ssr]
  field_simp

/-- Hansen, (9.11), p. 234: by (8.21) the minimisers of `SSE(β)` and `J⁰(β)` coincide, so the
constrained least squares estimator `β̃_cls` minimises `J⁰` over `R'β = θ₀` (for `s² > 0`). -/
theorem eq_9_11 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) (hs : 0 < critS2 X y) :
    Rᵀ *ᵥ clsCoef X y R c = c ∧
      ∀ β, Rᵀ *ᵥ β = c → jZeroFn X y (clsCoef X y R c) ≤ jZeroFn X y β := by
  obtain ⟨⟨hc, hmin⟩, -⟩ := eq_8_3 X hX R hR y c
  refine ⟨hc, fun β hβ => ?_⟩
  have h1 := hmin β hβ
  rw [crit_ssr_decomp X hX y hs.ne', crit_ssr_decomp X hX y hs.ne' β] at h1
  exact le_of_mul_le_mul_left (by linarith) hs

/-- Hansen, §9.13, p. 234: for linear hypotheses the homoskedastic minimum distance statistic is
the homoskedastic Wald statistic, `J⁰ = W⁰`. -/
theorem crit_jZero_eq_waldHom [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ)
    (hs : critS2 X y ≠ 0) :
    jZero X y R c = waldHom X y R c := by
  have h := crit_ssr_decomp X hX y hs (clsCoef X y R c)
  rw [waldHom, ← crit_ssr_diff X hX y R hR c, jZero, h]
  field_simp
  ring

/-- Hansen, (9.12)–(9.13), p. 234: with `σ̃² = SSE(β̃_cls)/n` and `σ̂² = SSE(β̂)/n`,
`F = ((σ̃² − σ̂²)/q)/(σ̂²/(n − k)) = (SSE(β̃_cls) − SSE(β̂))/(qs²)`. -/
theorem eq_9_12_13 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    ((ssr X y (clsCoef X y R c) / Fintype.card n - ssr X y (olsCoef X y) / Fintype.card n) /
        Fintype.card q) /
      (ssr X y (olsCoef X y) / Fintype.card n / ((Fintype.card n : ℝ) - Fintype.card k)) =
      fStat X y R c := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [fStat, critS2, ← sub_div, div_right_comm _ (Fintype.card n : ℝ),
    div_right_comm (ssr X y (olsCoef X y)) (Fintype.card n : ℝ),
    div_div_div_cancel_right₀ hn, div_div]

/-- Hansen, p. 234: `F = J⁰/q`, the homoskedastic minimum distance statistic divided by the
number of restrictions (from (8.21)). -/
theorem crit_fStat_eq_jZero [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) (hs : critS2 X y ≠ 0) :
    fStat X y R c = jZero X y R c / Fintype.card q := by
  have h := crit_ssr_decomp X hX y hs (clsCoef X y R c)
  rw [fStat, jZero, h]
  field_simp
  ring

/-- Hansen, **Theorem 9.6** (p. 235), algebraic part: for linear hypotheses `R'β = θ₀` the F
statistic equals the homoskedastic Wald statistic divided by `q`, `F = W⁰/q`. -/
theorem theorem_9_6 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) (hs : critS2 X y ≠ 0) :
    fStat X y R c = waldHom X y R c / Fintype.card q := by
  rw [crit_fStat_eq_jZero X hX y R c hs, crit_jZero_eq_waldHom X hX y R hR c hs]

/-! ### §9.15 The Hausman statistic -/

omit [DecidableEq k] [DecidableEq q] in
/-- Hansen, §9.15, p. 236: `β̂ − β̃_emd = V̂R(R'V̂R)⁻¹(R'β̂ − θ₀)` lies in the column space of
`A = V̂R(R'V̂R)⁻¹R'V̂`. -/
theorem crit_hausman_range [DecidableEq q] {V : Matrix k k ℝ} (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) (d : q → ℝ) :
    (V * R * (Rᵀ * V * R)⁻¹) *ᵥ d =
      (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ (R *ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ d)) := by
  have hM : (Rᵀ * V * R) * (Rᵀ * V * R)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hRV)
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  calc V * R * (Rᵀ * V * R)⁻¹ = V * R * (Rᵀ * V * R)⁻¹ * ((Rᵀ * V * R) * (Rᵀ * V * R)⁻¹) := by
        rw [hM, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Hansen, §9.15, pp. 235–236 (with the correction of p. 236): for symmetric nonsingular `V̂`
with `R'V̂R` nonsingular, `β̃_emd = β̂ − V̂R(R'V̂R)⁻¹(R'β̂ − θ₀)`, and **every** generalised
inverse `G` of `A = V̂R(R'V̂R)⁻¹R'V̂` (in particular its Moore–Penrose inverse) gives the same
Hausman statistic, `H = n(β̂ − β̃_emd)'G(β̂ − β̃_emd) = n(β̂ − β̃_emd)'R(R'V̂R)⁻¹R'(β̂ − β̃_emd)
= n(R'β̂ − θ₀)'(R'V̂R)⁻¹(R'β̂ − θ₀) = W`. -/
theorem crit_hausman_eq_wald (nn : ℝ) (b : k → ℝ) {V : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hV : V.det ≠ 0) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) (c : q → ℝ)
    {G : Matrix k k ℝ} (hG : IsGenInverse (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) G) :
    nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ (G *ᵥ (b - mdCoef b V⁻¹ R c))) =
        nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ ((R * (Rᵀ * V * R)⁻¹ * Rᵀ) *ᵥ
          (b - mdCoef b V⁻¹ R c))) ∧
      nn * ((b - mdCoef b V⁻¹ R c) ⬝ᵥ (G *ᵥ (b - mdCoef b V⁻¹ R c))) =
        nn * ((Rᵀ *ᵥ b - c) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))) := by
  set d := Rᵀ *ᵥ b - c
  set M := (Rᵀ * V * R)⁻¹
  set A := V * R * M * Rᵀ * V
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have hx : b - mdCoef b V⁻¹ R c = (V * R * M) *ᵥ d :=
    (eq_8_37_alg hVt hV R hRV b c).1
  have hAt : Aᵀ = A := by
    have hMt : Mᵀ = M := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVt,
        ← Matrix.mul_assoc]
    simp only [A, transpose_mul, hVt, hMt, transpose_transpose, Matrix.mul_assoc]
  have hrange : ∃ z, b - mdCoef b V⁻¹ R c = A *ᵥ z :=
    ⟨R *ᵥ (M *ᵥ d), by rw [hx]; exact crit_hausman_range R hRV d⟩
  have hinv := mp_quadForm_invariant hAt hG (mp_hausman_reflexive V R hRV).1 _ hrange
  have hW : (b - mdCoef b V⁻¹ R c) ⬝ᵥ ((R * M * Rᵀ) *ᵥ (b - mdCoef b V⁻¹ R c)) =
      d ⬝ᵥ (M *ᵥ d) := by
    have hRx : Rᵀ *ᵥ (b - mdCoef b V⁻¹ R c) = d := by
      rw [hx, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hRV), one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRx]
  refine ⟨by rw [hinv], by rw [hinv, hW]⟩

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Score tests in the normal regression model

Hansen, *Econometrics* (2022), §9.16, pp. 236–237.

For the normal regression log-likelihood `ℓₙ(β, σ²)` (Hayashi's `logLik`, Hansen (5.2)) and the
linear hypothesis `R'β = θ₀`:
* the constrained maximum likelihood estimator of `β` is constrained least squares, for every
  `σ² > 0` (`score_cls_mle`);
* the derivative and Hessian of `ℓₙ` in `β` at `(β̃, σ̃²)` are `X'ẽ/σ̃²` and `−X'X/σ̃²`
  (`score_gradient`, `score_hessian`, as directional derivatives);
* `X'ẽ = X'X(β̂ − β̃) = R[R'(X'X)⁻¹R]⁻¹(R'β̂ − θ₀)` (`score_Xte`);
* the score statistic `S = (∂ℓ/∂β)'(−∂²ℓ/∂β∂β')⁻¹(∂ℓ/∂β)` equals
  `(R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/σ̃²` (`score_eq`), and
  `S = n(σ̃² − σ̂²)/σ̃² = n(1 − σ̂²/σ̃²) = n(1 − 1/(1 + qF/(n − k)))` (`score_eq_F`), a strictly
  increasing function of `F` (`score_strictMono`), so the score test and the F test coincide.

The Wald-type statistic with a restricted-residual covariance estimator (p. 237) is a definition
and is not restated.
-/

namespace Hansen.HypothesisTesting

open Matrix
open Hansen.RestrictedEstimation Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hansen, p. 237: the restricted estimator `σ̃² = n⁻¹Σẽᵢ²`, `ẽ = Y − Xβ̃_cls`. -/
noncomputable def sigmaTilde2 (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    ℝ :=
  ssr X y (clsCoef X y R c) / Fintype.card n

/-- Hansen, p. 236: the score statistic
`S = (∂ℓₙ/∂β)'(−∂²ℓₙ/∂β∂β')⁻¹(∂ℓₙ/∂β)` at `(β̃, σ̃²)`, with gradient `X'ẽ/σ̃²` and negative
Hessian `X'X/σ̃²`. -/
noncomputable def scoreStat (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  ((sigmaTilde2 X y R c)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c))) ⬝ᵥ
    (((sigmaTilde2 X y R c)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ
      ((sigmaTilde2 X y R c)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c))))

/-- Hansen, p. 237: under a linear hypothesis the constrained maximum likelihood estimator of `β`
is constrained least squares: for every `σ² > 0`, `ℓₙ(β, σ²) ≤ ℓₙ(β̃_cls, σ²)` whenever
`R'β = θ₀`. -/
theorem score_cls_mle (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (β : k → ℝ) (hβ : Rᵀ *ᵥ β = c) :
    logLik X y β γ ≤ logLik X y (clsCoef X y R c) γ := by
  have h := (eq_8_3 X hX R hR y c).1.2 β hβ
  simp only [logLik]
  have : ssr X y (clsCoef X y R c) / (2 * γ) ≤ ssr X y β / (2 * γ) :=
    div_le_div_of_nonneg_right h (by linarith)
  linarith

omit [DecidableEq k] in
/-- Hansen, p. 237: the derivative of `ℓₙ(β, σ²)` in `β` is `X'(Y − Xβ)/σ²` (as the directional
derivative in every direction `d`; Hayashi (1.5.13a)). -/
theorem score_gradient (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (β + t • d) γ)
      ((γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d) 0 := by
  rw [smul_dotProduct, smul_eq_mul]
  exact eq_1_5_13a X y β d γ

omit [DecidableEq k] in
/-- Hansen, p. 237: the Hessian of `ℓₙ(β, σ²)` in `β` is `−X'X/σ²`: the derivative of the
directional derivative `t ↦ (X'(Y − X(β + td))/σ²)'d` is `−d'X'Xd/σ²`. -/
theorem score_hessian (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ (β + t • d)))) ⬝ᵥ d)
      (-((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d)) t₀ := by
  have hform : (fun t : ℝ => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ (β + t • d)))) ⬝ᵥ d) =
      fun t => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d - t * ((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d) := by
    funext t
    simp only [mulVec_add, mulVec_smul, sub_add_eq_sub_sub, mulVec_sub, smul_sub, sub_dotProduct,
      smul_mulVec, ← mulVec_mulVec, smul_dotProduct, smul_eq_mul]
    ring
  rw [hform]
  have h := ((hasDerivAt_id t₀).mul_const ((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d)).const_sub
    ((γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d)
  simpa using h

/-- Hansen, p. 237: `X'ẽ = X'X(β̂ − β̃) = R[R'(X'X)⁻¹R]⁻¹(R'β̂ − θ₀)`. -/
theorem score_Xte (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) = (Xᵀ * X) *ᵥ (olsCoef X y - clsCoef X y R c) ∧
      Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) =
        R *ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) := by
  have h1 : Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) = (Xᵀ * X) *ᵥ (olsCoef X y - clsCoef X y R c) := by
    rw [mulVec_sub, mulVec_sub, (eq_1_2_3 X hX y).1, mulVec_mulVec]
  refine ⟨h1, ?_⟩
  rw [h1, eq_8_8, sub_sub_cancel, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul, ← mulVec_mulVec]

/-- Hansen, p. 237: the score statistic of a linear hypothesis in the normal regression model is
the homoskedastic Wald statistic with `s²` replaced by `σ̃²`:
`S = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/σ̃²`. -/
theorem score_eq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (c : q → ℝ) (hσ : sigmaTilde2 X y R c ≠ 0) :
    scoreStat X y R c =
      (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) /
        sigmaTilde2 X y R c := by
  set γ := sigmaTilde2 X y R c
  set d := Rᵀ *ᵥ olsCoef X y - c
  have hRW : (Rᵀ * (Xᵀ * X)⁻¹ * R).det ≠ 0 := cls_det_ne_zero X hX R hR
  have hinv : (γ⁻¹ • (Xᵀ * X))⁻¹ = γ • (Xᵀ * X)⁻¹ := by
    rw [ttest_inv_smul (inv_ne_zero hσ), inv_inv]
  rw [scoreStat, (score_Xte X hX y R c).2, hinv]
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [crit_quad_core _ R hRW d, show sigmaTilde2 X y R c = γ from rfl]
  field_simp

/-- Hansen, p. 237: `S = n(σ̃² − σ̂²)/σ̃² = n(1 − σ̂²/σ̃²) = n(1 − 1/(1 + qF/(n − k)))`, with `F`
the F statistic (9.13). -/
theorem score_eq_F [Nonempty n] [Nonempty q] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ)
    (hnk : (Fintype.card n : ℝ) - Fintype.card k ≠ 0) (hs : ssr X y (olsCoef X y) ≠ 0)
    (hσ : sigmaTilde2 X y R c ≠ 0) :
    scoreStat X y R c = Fintype.card n *
        (sigmaTilde2 X y R c - ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c ∧
      scoreStat X y R c = Fintype.card n *
        (1 - (ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c) ∧
      scoreStat X y R c = Fintype.card n *
        (1 - 1 / (1 + Fintype.card q / ((Fintype.card n : ℝ) - Fintype.card k) *
          fStat X y R c)) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hdiff := crit_ssr_diff X hX y R hR c
  have hS := score_eq X hX y R hR c hσ
  rw [← hdiff] at hS
  have hσ' : ssr X y (clsCoef X y R c) ≠ 0 := by
    intro h0
    apply hσ
    rw [sigmaTilde2, h0, zero_div]
  have h1 : scoreStat X y R c = Fintype.card n *
      (sigmaTilde2 X y R c - ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c := by
    rw [hS, sigmaTilde2]
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    field_simp
  · have e : 1 + Fintype.card q / ((Fintype.card n : ℝ) - Fintype.card k) * fStat X y R c =
        ssr X y (clsCoef X y R c) / ssr X y (olsCoef X y) := by
      rw [fStat, critS2]
      field_simp
      ring
    rw [e, hS, sigmaTilde2, one_div_div]
    field_simp

/-- Hansen, p. 237: `F ↦ n(1 − 1/(1 + qF/(n − k)))` is strictly increasing on `F ≥ 0` (for
`n > k`, `q ≥ 1`), so "reject for large `S`" and "reject for large `F`" are the same test. -/
theorem score_strictMono {nn qq nk : ℝ} (hn : 0 < nn) (hq : 0 < qq) (hnk : 0 < nk) :
    StrictMonoOn (fun F : ℝ => nn * (1 - 1 / (1 + qq / nk * F))) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ hF₂ h12
  simp only [Set.mem_Ici] at hF₁ hF₂
  have ha : 0 < qq / nk := div_pos hq hnk
  have h1 : 0 < 1 + qq / nk * F₁ := by positivity
  have h2 : 1 + qq / nk * F₁ < 1 + qq / nk * F₂ := by
    have := mul_lt_mul_of_pos_left h12 ha
    linarith
  have h3 : 1 / (1 + qq / nk * F₂) < 1 / (1 + qq / nk * F₁) := one_div_lt_one_div_of_lt h1 h2
  simp only
  nlinarith

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems with tests of nonlinear hypotheses

Hansen, *Econometrics* (2022), §9.17, pp. 238–241 (Lafontaine–White and Gregory–Veall).

Proved:
* the Wald statistic for `H₀(s) : βˢ = 1` (`r(β) = βˢ`, `R = sβ^{s−1}`, `V̂ = σ̂²`) is
  `W_s = n(β̂ˢ − 1)²/(σ̂²s²β̂^{2s−2})` (`nonlin_wald_s`);
* it depends on `s` although the hypothesis does not (for odd `s`): with `n/σ̂² = 10` and
  `β̂ = 0.8` (Figure 9.2), `W₁ = 0.4` is insignificant at the 5% level (`3.84`) while
  `W₁₀ > 3.84` is significant (`nonlin_fig_9_2`);
* the minimum distance statistic is invariant to the formulation (for odd `s`):
  `min_{βˢ = 1} n(β̂ − β)²/σ̂² = n(β̂ − 1)²/σ̂² = W₁` (`nonlin_md_odd`);
* Gregory–Veall: the t-statistics `T₁` (for `θ = β₁/β₂`) and `T₂` (for `β₁ − θ₀β₂ = 0`) differ
  (`nonlin_gregory_veall`); the minimum distance statistic for the linear form is `T₂²`
  (`nonlin_md_eq_T2_sq`).

Corrections:
* p. 238: "`H₀ : β = 1` is equivalent to `H₀(s) : βˢ = 1` for any positive integer `s`" is false
  for even `s` (`β = −1`): `nonlin_equiv_printed_false`; it holds for odd `s`
  (`nonlin_pow_eq_one_odd`), and for even `s` the hypothesis is `β = ±1`
  (`nonlin_pow_eq_one_even`), so the minimum distance statistic is then
  `n·min((β̂ − 1)², (β̂ + 1)²)/σ̂²` (`nonlin_md_even`), not `W₁`.
* p. 238: "in each case there are values of `s` for which the test statistic is significant"
  fails for `β̂ = 1.6`: `W_s ≤ 3.6 < 3.84` for every `s ≥ 1` (`nonlin_fig_9_2_printed_false`).
* p. 241: the minimum distance statistic "equals `|T₂|`" — it equals `T₂²`
  (`nonlin_md_eq_T2_sq`, `nonlin_md_abs_printed_false`); the tests coincide, the statistics do
  not. (Also on p. 241: "`W` with `r = 1`" should read `s = 1`.)

The Monte Carlo Tables 9.2–9.3 are not formalised.
-/

namespace Hansen.HypothesisTesting

open Matrix

/-! ### Lafontaine and White (1986) -/

/-- Hansen, p. 238, corrected: for odd `s`, `βˢ = 1` iff `β = 1`. -/
theorem nonlin_pow_eq_one_odd {s : ℕ} (hs : Odd s) (β : ℝ) : β ^ s = 1 ↔ β = 1 := by
  constructor
  · intro h
    have := hs.strictMono_pow (R := ℝ)
    exact this.injective (by simpa using h)
  · rintro rfl
    exact one_pow s

/-- Hansen, p. 238, corrected: for even `s ≥ 2`, `βˢ = 1` iff `β = ±1`. -/
theorem nonlin_pow_eq_one_even {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) (β : ℝ) :
    β ^ s = 1 ↔ β = 1 ∨ β = -1 := by
  rw [← hs.pow_abs, pow_eq_one_iff_of_nonneg (abs_nonneg β) hs0, abs_eq zero_le_one]

/-- Hansen, p. 238, **as printed**: "`H₀ : β = 1` is equivalent to `H₀(s) : βˢ = 1` for any
positive integer `s`" is false (`s = 2`, `β = −1`). -/
theorem nonlin_equiv_printed_false : ¬ ∀ s : ℕ, 0 < s → ∀ β : ℝ, (β ^ s = 1 ↔ β = 1) := by
  intro h
  have := (h 2 (by norm_num) (-1)).1 (by norm_num)
  norm_num at this

/-- Hansen, p. 238: the Wald statistic for `H₀(s)` with `r(β) = βˢ`, `R = sβ^{s−1}` and
`V̂_β = σ̂²` is `W_s = n(β̂ˢ − 1)(Rσ̂²R)⁻¹(β̂ˢ − 1) = n(β̂ˢ − 1)²/(σ̂²s²β̂^{2s−2})`. -/
theorem nonlin_wald_s (nn b v : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    nn * ((b ^ s - 1) * (((s : ℝ) * b ^ (s - 1) * v * ((s : ℝ) * b ^ (s - 1)))⁻¹ *
      (b ^ s - 1))) = nn * (b ^ s - 1) ^ 2 / (v * (s : ℝ) ^ 2 * b ^ (2 * s - 2)) := by
  have h2 : 2 * s - 2 = (s - 1) + (s - 1) := by omega
  rw [h2, pow_add]
  rw [div_eq_mul_inv]
  ring

/-- `W_s` as a function of `a = n/σ̂²`, `β̂` and `s` (Figure 9.2). -/
noncomputable def waldS (a b : ℝ) (s : ℕ) : ℝ :=
  a * (b ^ s - 1) ^ 2 / ((s : ℝ) ^ 2 * b ^ (2 * s - 2))

/-- Hansen, p. 238 and Figure 9.2: with `n/σ̂² = 10` and `β̂ = 0.8`, `W₁ = 0.4 < 3.84` (not
significant at the asymptotic 5% level) but `W₁₀ > 3.84` (significant): the Wald test of the
same hypothesis (`s` odd or not, `β̂ > 0`) reaches opposite decisions. -/
theorem nonlin_fig_9_2 : waldS 10 (4 / 5) 1 = 2 / 5 ∧ waldS 10 (4 / 5) 1 < 3.84 ∧
    3.84 < waldS 10 (4 / 5) 10 := by
  refine ⟨by norm_num [waldS], by norm_num [waldS], by norm_num [waldS]⟩

/-- `b^s − 1 ≤ s·b^{s−1}(b − 1)` for `b ≥ 1` (a geometric sum bound). -/
theorem nonlin_pow_sub_one_le {b : ℝ} (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) :
    b ^ s - 1 ≤ s * b ^ (s - 1) * (b - 1) := by
  have hg := geom_sum_mul b s
  have hle : ∑ i ∈ Finset.range s, b ^ i ≤ s * b ^ (s - 1) := by
    have h1 : ∀ i ∈ Finset.range s, b ^ i ≤ b ^ (s - 1) := fun i hi =>
      pow_le_pow_right₀ hb (by simp at hi; omega)
    calc ∑ i ∈ Finset.range s, b ^ i ≤ ∑ _i ∈ Finset.range s, b ^ (s - 1) :=
          Finset.sum_le_sum h1
      _ = s * b ^ (s - 1) := by simp
  rw [← hg]
  exact mul_le_mul_of_nonneg_right hle (by linarith)

/-- Hansen, p. 238, **as printed**: "in each case there are values of `s` for which the test
statistic is significant relative to asymptotic critical values" fails for `β̂ = 1.6` (with
`n/σ̂² = 10`): `W_s ≤ 3.6 < 3.84` for every `s ≥ 1`. -/
theorem nonlin_fig_9_2_printed_false (s : ℕ) (hs : 1 ≤ s) :
    waldS 10 (8 / 5) s ≤ 18 / 5 ∧ waldS 10 (8 / 5) s < 3.84 := by
  have hb : (1 : ℝ) ≤ 8 / 5 := by norm_num
  have h1 := nonlin_pow_sub_one_le hb hs
  have h0 : 0 ≤ (8 / 5 : ℝ) ^ s - 1 := by
    have := one_le_pow₀ (n := s) hb
    linarith
  have hpos : 0 < (s : ℝ) * (8 / 5 : ℝ) ^ (s - 1) := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    positivity
  have h2 : 2 * s - 2 = (s - 1) + (s - 1) := by omega
  have hsq : ((8 / 5 : ℝ) ^ s - 1) ^ 2 ≤ ((s : ℝ) * (8 / 5 : ℝ) ^ (s - 1)) ^ 2 * (3 / 5) ^ 2 := by
    have : (8 / 5 : ℝ) ^ s - 1 ≤ (s : ℝ) * (8 / 5 : ℝ) ^ (s - 1) * (3 / 5) := by
      have := h1
      norm_num at this ⊢
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 this 2
  have hden : (s : ℝ) ^ 2 * (8 / 5 : ℝ) ^ (2 * s - 2) = ((s : ℝ) * (8 / 5 : ℝ) ^ (s - 1)) ^ 2 := by
    rw [h2, pow_add]
    ring
  have hW : waldS 10 (8 / 5) s ≤ 18 / 5 := by
    rw [waldS, hden, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hW, by linarith⟩

/-- Hansen, p. 241 (minimum distance invariance, odd `s`): the restricted set `{β : βˢ = 1}` is
`{1}`, so the minimum distance statistic `min_{βˢ=1} a(β̂ − β)²` (`a = n/σ̂²`) is `a(β̂ − 1)² = W₁`
whatever the (odd) `s`. -/
theorem nonlin_md_odd {s : ℕ} (hs : Odd s) (a b : ℝ) :
    IsLeast ((fun β => a * (b - β) ^ 2) '' {β : ℝ | β ^ s = 1}) (a * (b - 1) ^ 2) := by
  have hset : {β : ℝ | β ^ s = 1} = {1} := by
    ext β
    simp [nonlin_pow_eq_one_odd hs]
  rw [hset, Set.image_singleton]
  exact isLeast_singleton

/-- Hansen, p. 241, corrected for even `s`: the restricted set is `{1, −1}`, and the minimum
distance statistic is `a·min((β̂ − 1)², (β̂ + 1)²)` (`a ≥ 0`), which differs from `W₁ = a(β̂ − 1)²`
when `β̂ < 0` and `a > 0`. -/
theorem nonlin_md_even {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsLeast ((fun β => a * (b - β) ^ 2) '' {β : ℝ | β ^ s = 1})
      (a * min ((b - 1) ^ 2) ((b + 1) ^ 2)) := by
  have hset : {β : ℝ | β ^ s = 1} = {1, -1} := by
    ext β
    simp [nonlin_pow_eq_one_even hs hs0]
  rw [hset, Set.image_pair]
  constructor
  · rcases min_choice ((b - 1) ^ 2) ((b + 1) ^ 2) with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h, show b - -1 = b + 1 by ring]
      exact Or.inr rfl
  · rintro z (rfl | rfl)
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    · rw [show b - -1 = b + 1 by ring]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ha

/-! ### Gregory and Veall (1985) -/

/-- Hansen, p. 240: `T₁ = (β̂₁/β̂₂ − θ₀)/s(θ̂)` with `s(θ̂) = √(R̂₁'V̂R̂₁)`,
`R̂₁ = (0, 1/β̂₂, −β̂₁/β̂₂²)'`. -/
noncomputable def gvT1 (b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (θ₀ : ℝ) : ℝ :=
  (b 1 / b 2 - θ₀) / √(![0, 1 / b 2, -b 1 / b 2 ^ 2] ⬝ᵥ (V *ᵥ ![0, 1 / b 2, -b 1 / b 2 ^ 2]))

/-- Hansen, p. 240: `T₂ = (β̂₁ − θ₀β̂₂)/√(R₂'V̂R₂)` with `R₂ = (0, 1, −θ₀)'`. -/
noncomputable def gvT2 (b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (θ₀ : ℝ) : ℝ :=
  (b 1 - θ₀ * b 2) / √(![0, 1, -θ₀] ⬝ᵥ (V *ᵥ ![0, 1, -θ₀]))

/-- Hansen, p. 240: `T₁` and `T₂` test the same hypothesis but are different statistics: with
`β̂ = (0, 2, 1)`, `V̂ = I` and `θ₀ = 1`, `T₁ = 1/√5` and `T₂ = 1/√2`. -/
theorem nonlin_gregory_veall :
    gvT1 ![0, 2, 1] 1 1 = 1 / √5 ∧ gvT2 ![0, 2, 1] 1 1 = 1 / √2 ∧
      gvT1 ![0, 2, 1] 1 1 ≠ gvT2 ![0, 2, 1] 1 1 := by
  have h1 : gvT1 ![0, 2, 1] 1 1 = 1 / √5 := by
    simp [gvT1, dotProduct, Fin.sum_univ_three]
    norm_num
  have h2 : gvT2 ![0, 2, 1] 1 1 = 1 / √2 := by
    simp [gvT2, dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrArg (fun z => 1 / z) h
  simp at this

/-- Hansen, p. 241, corrected: for the scalar linear hypothesis `β₁ − θ₀β₂ = 0` the (efficient)
minimum distance statistic `n·d(R₂'V̂R₂)⁻¹d` (`d = β̂₁ − θ₀β̂₂`, Theorem 9.4's `J* = W`) equals
`T₂²` with `T₂ = d/√(n⁻¹R₂'V̂R₂)` (Hansen Ch 7's `inf_wald_eq_tsq`). -/
theorem nonlin_md_eq_T2_sq (d D : ℝ) (n : ℕ) (hD : 0 ≤ D) :
    (n : ℝ) * (d * (D⁻¹ * d)) = (d / √((n : ℝ)⁻¹ * D)) ^ 2 :=
  Hansen.AsymptoticLeastSquares.inf_wald_eq_tsq d D n hD

/-- Hansen, p. 241, **as printed**: "the minimum distance statistic `J` equals `|T₂|`" is false:
with `n = 1`, `d = 2`, `R₂'V̂R₂ = 1`, `J = T₂² = 4` but `|T₂| = 2`. -/
theorem nonlin_md_abs_printed_false :
    ¬ ∀ (d D : ℝ) (n : ℕ), 0 < D →
      (n : ℝ) * (d * (D⁻¹ * d)) = |d / √((n : ℝ)⁻¹ * D)| := by
  intro h
  have := h 2 1 1 one_pos
  norm_num at this

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Confidence intervals by test inversion and Bonferroni corrections

Hansen, *Econometrics* (2022), §§9.19–9.20, pp. 243–245.

Proved:
* §9.19 (test inversion): for any test statistic `T(θ)` and critical value `c`, the confidence
  set `Ĉ = {θ : T(θ) ≤ c}` has coverage `P[θ ∈ Ĉ] = P[Accept | θ] = 1 − P[Type I error]`
  (`inv_coverage`), and asymptotic coverage `1 − α` whenever the test has asymptotic size `α`
  (`inv_coverage_tendsto`); (9.16) the interval `θ̂ ± c·s(θ̂)` is `{θ : |T(θ)| ≤ c}` (Hansen Ch 7
  `inf_mem_ci_iff`); for `β₂ ≠ 0`, `θ = β₁/β₂` iff `β₁ − θβ₂ = 0` (`inv_ratio_linear`).
* §9.20 (Bonferroni): `{min_j p_j < α} = ⋃_j {p_j < α}` (`bonf_min_lt_iff`), Boole's inequality
  `P[min_j p_j < α] ≤ Σ_j P[p_j < α]` (`bonf_le_sum`); if each `P[p_j < α] → α` the bound tends
  to `kα` (`bonf_asymptotic`), and with the corrected level `α/k` it tends to `α`
  (`bonf_corrected`); asymptotically uniform p-values satisfy `P[p_j < u] → u`
  (`bonf_uniform_lt`); the numerical illustration (`bonf_examples`).

Printed slip (p. 245): Boole's inequality is written `P[⋃ⱼ Aⱼ] ≤ Σⱼ P[A_k]` (index `k` for `j`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### §9.19 Test inversion -/

/-- Hansen, §9.19, p. 243: for a test "accept if `T(θ) ≤ c`", the confidence set
`Ĉ = {θ : T(θ) ≤ c}` covers `θ` exactly when the test accepts, so
`P[θ ∈ Ĉ] = P[Accept | θ] = 1 − P[T(θ) > c]`. -/
theorem inv_coverage {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Θ → Ω → ℝ) (hT : ∀ θ, Measurable (T θ)) (c : ℝ) (θ : Θ) :
    P.real {ω | θ ∈ {θ' | T θ' ω ≤ c}} = P.real {ω | T θ ω ≤ c} ∧
      P.real {ω | T θ ω ≤ c} = 1 - rejProb P (T θ) c := by
  refine ⟨rfl, ?_⟩
  rw [basic_power_eq P (hT θ) c]
  ring

/-- Hansen, §9.19, p. 243: inverting a test of asymptotic size `α` gives a confidence set of
asymptotic coverage `1 − α`. -/
theorem inv_coverage_tendsto {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Θ → ℕ → Ω → ℝ) (hT : ∀ θ n, Measurable (T θ n)) (c : ℝ)
    (θ : Θ) {α : ℝ} (hα : Tendsto (fun n => rejProb P (T θ n) c) atTop (𝓝 α)) :
    Tendsto (fun n => P.real {ω | θ ∈ {θ' | T θ' n ω ≤ c}}) atTop (𝓝 (1 - α)) := by
  have h : ∀ n, P.real {ω | θ ∈ {θ' | T θ' n ω ≤ c}} = 1 - rejProb P (T θ n) c := fun n => by
    rw [basic_power_eq P (hT θ n) c]
    simp only [Set.mem_ofPred_eq]
    ring
  simp_rw [h]
  exact hα.const_sub 1

/-- Hansen, p. 244: for `β₂ ≠ 0` the nonlinear hypothesis `θ = β₁/β₂` is the linear restriction
`β₁ − θβ₂ = 0`. -/
theorem inv_ratio_linear {β₁ β₂ θ : ℝ} (h₂ : β₂ ≠ 0) : θ = β₁ / β₂ ↔ β₁ - θ * β₂ = 0 := by
  rw [eq_div_iff h₂, sub_eq_zero, eq_comm]

/-! ### §9.20 Bonferroni -/

/-- Hansen, p. 244: one of `k` tests is "significant" iff the smallest p-value is below `α`:
`{min_j p_j < α} = ⋃_j {p_j < α}`. -/
theorem bonf_min_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (α : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty p < α ↔ ∃ j, p j < α := by
  rw [Finset.inf'_lt_iff]
  simp

/-- Hansen, p. 245 (Boole's inequality): `P[min_j p_j < α] ≤ Σ_j P[p_j < α]`. -/
theorem bonf_le_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → Ω → ℝ) (α : ℝ) :
    P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j ω) < α} ≤
      ∑ j, P.real {ω | p j ω < α} := by
  have hset : {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j ω) < α} =
      ⋃ j, {ω | p j ω < α} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact bonf_min_lt_iff (fun j => p j ω) α
  rw [hset]
  exact measureReal_iUnion_fintype_le _

/-- Hansen, p. 245: if each test has `P[p_j < α] → α`, the familywise rejection probability
`P[min_j p_j < α]` is bounded by `Σ_j P[p_j < α] → kα`. -/
theorem bonf_asymptotic {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → ℕ → Ω → ℝ) {α : ℝ}
    (hp : ∀ j, Tendsto (fun n => P.real {ω | p j n ω < α}) atTop (𝓝 α)) :
    (∀ n, P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j n ω) < α} ≤
      ∑ j, P.real {ω | p j n ω < α}) ∧
      Tendsto (fun n => ∑ j, P.real {ω | p j n ω < α}) atTop (𝓝 (Fintype.card ι * α)) := by
  refine ⟨fun n => bonf_le_sum P (fun j => p j n) α, ?_⟩
  have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hp j
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Hansen, p. 245: with the Bonferroni level `α/k` (if each `P[p_j < α/k] → α/k`), the
familywise rejection probability is bounded by `Σ_j P[p_j < α/k] → α`. -/
theorem bonf_corrected {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → ℕ → Ω → ℝ) {α : ℝ}
    (hp : ∀ j, Tendsto (fun n => P.real {ω | p j n ω < α / Fintype.card ι}) atTop
      (𝓝 (α / Fintype.card ι))) :
    (∀ n, P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j n ω) <
        α / Fintype.card ι} ≤ ∑ j, P.real {ω | p j n ω < α / Fintype.card ι}) ∧
      Tendsto (fun n => ∑ j, P.real {ω | p j n ω < α / Fintype.card ι}) atTop (𝓝 α) := by
  obtain ⟨h1, h2⟩ := bonf_asymptotic P p hp
  refine ⟨h1, ?_⟩
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rwa [mul_div_cancel₀ α hk] at h2

/-- Portmanteau for lower half-lines: if `X →d Z` and `Z` has no atom at `u`, then
`P[X < u] → P[Z < u]`. -/
theorem inv_tendsto_lt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    {Z : Ω' → ℝ} (h : TendstoInDistribution X atTop Z (fun _ => P) P') {u : ℝ}
    (hu : P' (Z ⁻¹' {u}) = 0) :
    Tendsto (fun n => P.real {ω | X n ω < u}) atTop (𝓝 (P'.real {ω | Z ω < u})) := by
  have hfr : (P'.map Z) (frontier (Set.Iio u)) = 0 := by
    rw [frontier_Iio, Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (measurableSet_singleton u)]
    exact hu
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Iio u) hfr
  simp only [ProbabilityMeasure.coe_mk] at h1
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Iio] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iio]
  rfl

/-- Hansen, p. 244: an asymptotically uniform p-value (`p →d U[0, 1]`, Basic's
`basic_pValue_tendsto_uniform`) has `P[p < u] → u` for every `u ∈ [0, 1]`, which is the property
`lim P[p_j < α] = α` assumed in §9.20. -/
theorem bonf_uniform_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1))] {p : ℕ → Ω → ℝ}
    (hp : TendstoInDistribution p atTop id (fun _ => P) (volume.restrict (Set.Icc 0 1)))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun n => P.real {ω | p n ω < u}) atTop (𝓝 u) := by
  have hatom : (volume.restrict (Set.Icc (0 : ℝ) 1)) (id ⁻¹' {u}) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  have h := inv_tendsto_lt hp hatom
  rwa [show (volume.restrict (Set.Icc (0 : ℝ) 1)).real {ω | id ω < u} =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio u) from rfl,
    basic_uniform_Iio hu0 hu1] at h

/-- Hansen, p. 245: the numerical illustration — individual p-values `0.04` and `0.15` give the
Bonferroni familywise p-value `2 × 0.04 = 0.08 > 0.05` (no rejection; `0.04 > 0.05/2`), while
`0.01` and `0.15` give `0.02 < 0.05` (rejection). -/
theorem bonf_examples : (2 : ℝ) * 0.04 = 0.08 ∧ (0.05 : ℝ) < 0.08 ∧ (0.05 : ℝ) / 2 < 0.04 ∧
    (2 : ℝ) * 0.01 = 0.02 ∧ (0.02 : ℝ) < 0.05 := by
  norm_num

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Power and test consistency

Hansen, *Econometrics* (2022), §9.21, pp. 245–246.

Proved:
* the exact power of the one-sided z-test: for `Y₁, …, Yₙ` i.i.d. `N(θ, σ²)` (`σ` known) and
  `T = √nȲ/σ`, `P[T > c] = 1 − Φ(c − √nθ/σ)` (`power_z_test`); it is increasing in `θ` and (for
  `θ > 0`) in `n`, decreasing in `σ` and in `c` (`power_z_mono`), and tends to one as `n → ∞` for
  every `θ > 0` (`power_z_consistent`);
* **Definition 9.3** (consistency against fixed alternatives, `ConsistentAgainst`) and
  **Definition 9.4** (`T →p ∞`, `TendstoInProbAtTop`; `T →p −∞`, `TendstoInProbAtBot`), with the
  sufficient condition "`T →p ∞` ⇒ the test `T > c` is consistent" (`power_consistent_of_atTop`);
* `T = √nYₙ` with `Yₙ →p δ` diverges: `|T| →p ∞` if `δ ≠ 0`, `T →p ±∞` if `δ ≷ 0`
  (`power_sqrt_abs_atTop`, `power_sqrt_atTop`, `power_sqrt_atBot`), and `nQₙ →p ∞` if
  `Qₙ →p a > 0` (`power_mul_atTop`);
* **Theorem 9.8** (`theorem_9_8`) and **Theorem 9.9** (`theorem_9_9`).

Printed slip (p. 245): the power function is "monotonically increasing in `µ`"; the parameter is
`θ`.
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

/-! ### The one-sided z-test -/

/-- Hansen, §9.21, p. 245: if `Y = (Y₁, …, Yₙ)` has `Y − θ𝟙 ~ N(0, σ²Iₙ)` (i.i.d. `N(θ, σ²)`
observations) with `σ > 0` known, the test of `H₀ : θ = 0` rejecting for
`T = T(0) = √nȲ/σ > c` has power `P[T > c] = 1 − Φ(c − √nθ/σ)` (since
`T = T(θ) + √nθ/σ` with `T(θ) ~ N(0, 1)`). -/
theorem power_z_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {Y : Ω → EuclideanSpace ℝ (Fin n)} {θ σ : ℝ} (hσ : 0 < σ)
    (hY : HasLaw (fun ω => Y ω - θ • toLp 2 (fun _ => (1 : ℝ)))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P) (c : ℝ) :
    P.real {ω | c < √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ} =
      1 - normCDF (c - √(n : ℝ) * θ / σ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := √(n : ℝ) with hs
  have hsn : 0 < s := Real.sqrt_pos.2 hn'
  have hn2 : (n : ℝ) = s * s := (Real.mul_self_sqrt hn'.le).symm
  set w : EuclideanSpace ℝ (Fin n) := toLp 2 (fun _ => (σ * s)⁻¹)
  have hS : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hvar : (ofLp w ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp w) = 1 := by
    have hsum : (ofLp w ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp w) =
        (n : ℝ) * ((σ * s)⁻¹ * (σ ^ 2 * (σ * s)⁻¹)) := by
      simp [w, dotProduct, smul_mulVec, Finset.sum_const]
    rw [hsum, hn2]
    field_simp
  have hZ : HasLaw (fun ω => inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w)
      (gaussianReal 0 1) P := by
    have h1 := (test_inner_gaussian hS w).comp hY
    rw [hvar, Real.toNNReal_one] at h1
    exact h1
  have hT : ∀ ω, s * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ =
      inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w + s * θ / σ := fun ω => by
    have hin : inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w =
        (σ * s)⁻¹ * (∑ i, Y ω i) - (σ * s)⁻¹ * ((n : ℝ) * θ) := by
      simp only [w, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, mul_one]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_const, mul_sub]
    rw [hin, hn2]
    field_simp
    ring
  have hset : {ω | c < s * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ} =
      {ω | ¬ (inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w ≤ c - s * θ / σ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_le, hT]
    constructor <;> intro h <;> linarith
  rw [hset, hZ.measureReal_eq (p := fun z => ¬ z ≤ c - s * θ / σ)
    (measurableSet_le measurable_id measurable_const).compl]
  rw [show {z : ℝ | ¬ z ≤ c - s * θ / σ} = (Set.Iic (c - s * θ / σ))ᶜ by
    ext z; simp, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  rfl

/-- Hansen, p. 245: the power function `π = 1 − Φ(c − √nθ/σ)` of the one-sided z-test. -/
noncomputable def zPower (θ : ℝ) (n : ℕ) (σ c : ℝ) : ℝ := 1 - normCDF (c - √(n : ℝ) * θ / σ)

/-- Hansen, p. 245: the power of the one-sided z-test is strictly increasing in `θ` (`n ≥ 1`,
`σ > 0`), increasing in `n` and decreasing in `σ` for `θ ≥ 0`, and strictly decreasing in `c`.
(The book says "increasing in `µ`"; the parameter is `θ`.) -/
theorem power_z_mono {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun θ => zPower θ n σ 0 + 0) ∧
      (∀ θ c, 0 ≤ θ → ∀ m, n ≤ m → zPower θ n σ c ≤ zPower θ m σ c) ∧
      (∀ θ c, 0 ≤ θ → ∀ σ', σ ≤ σ' → zPower θ n σ' c ≤ zPower θ n σ c) ∧
      (∀ θ, StrictAnti fun c => zPower θ n σ c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂ h
    simp only [zPower, add_zero]
    have : 0 - √(n : ℝ) * θ₂ / σ < 0 - √(n : ℝ) * θ₁ / σ := by
      have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hsn) hσ
      linarith
    have := ncdf_strictMono this
    linarith
  · intro θ c hθ m hm
    simp only [zPower]
    have hsm : √(n : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have : c - √(m : ℝ) * θ / σ ≤ c - √(n : ℝ) * θ / σ := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsm hθ) hσ.le
      linarith
    have := ncdf_strictMono.monotone this
    linarith
  · intro θ c hθ σ' hσ'
    simp only [zPower]
    have : c - √(n : ℝ) * θ / σ ≤ c - √(n : ℝ) * θ / σ' := by
      have := div_le_div_of_nonneg_left (mul_nonneg hsn.le hθ) hσ hσ'
      linarith
    have := ncdf_strictMono.monotone this
    linarith
  · intro θ c₁ c₂ h
    simp only [zPower]
    have := ncdf_strictMono (show c₁ - √(n : ℝ) * θ / σ < c₂ - √(n : ℝ) * θ / σ by linarith)
    linarith

/-- Hansen, p. 245: for any `c` and `θ > 0` the power of the one-sided z-test tends to one as
`n → ∞` (test consistency). -/
theorem power_z_consistent {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (c : ℝ) :
    Tendsto (fun n : ℕ => zPower θ n σ c) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => c - √(n : ℝ) * θ / σ) atTop atBot := by
    have h2 : Tendsto (fun n : ℕ => √(n : ℝ) * θ / σ) atTop atTop := by
      have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (div_pos hθ hσ)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp h2) |>.congr
      fun n => by simp only [Function.comp_apply]; ring
  have h3 := (ncdf_tendsto_atBot.comp h1).const_sub 1
  simpa [zPower] using h3

/-! ### Definitions 9.3 and 9.4 -/

/-- Hansen, **Definition 9.3** (p. 245): a sequence of tests with rejection regions `Sₙ` is
consistent against fixed alternatives `Θ₁` if `P_θ[Reject H₀] → 1` for every `θ ∈ Θ₁`. -/
def ConsistentAgainst {Ω Θ : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (reject : ℕ → Set Ω) (Θ₁ : Set Θ) : Prop :=
  ∀ θ ∈ Θ₁, Tendsto (fun n => (P θ).real (reject n)) atTop (𝓝 1)

/-- Hansen, **Definition 9.4** (p. 246): `T →p ∞` if `P[T ≤ M] → 0` for every `M < ∞`. -/
def TendstoInProbAtTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ) :
    Prop :=
  ∀ M : ℝ, Tendsto (fun n => P.real {ω | T n ω ≤ M}) atTop (𝓝 0)

/-- Hansen, **Definition 9.4** (p. 246): `T →p −∞` if `P[T ≥ −M] → 0` for every `M < ∞`. -/
def TendstoInProbAtBot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ) :
    Prop :=
  ∀ M : ℝ, Tendsto (fun n => P.real {ω | -M ≤ T n ω}) atTop (𝓝 0)

/-- Hansen, p. 245: if `T →p ∞` then the test "reject if `T > c`" has rejection probability
tending to one, for every `c`. -/
theorem power_consistent_of_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : TendstoInProbAtTop P T) (c : ℝ) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 1) := by
  have h := (hT c).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [← basic_power_eq P (hTm n) c]
  rfl

/-- Hansen, p. 245: the one-sided z-test is consistent against every `θ > 0`
(Definition 9.3 for the family of i.i.d. `N(θ, σ²)` samples). -/
theorem power_z_consistentAgainst {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ)
    (hY : ∀ θ n, 0 < n → HasLaw (fun ω => Y n ω - θ • toLp 2 (fun _ => (1 : ℝ)))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P θ)) (c : ℝ) :
    ConsistentAgainst P (fun (n : ℕ) => {ω | c < √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, Y n ω i) / σ})
      (Set.Ioi 0) := by
  intro θ hθ
  refine (power_z_consistent hθ hσ c).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [power_z_test hn hσ (hY θ n hn) c]
  rfl

/-! ### Divergence of t- and Wald statistics -/

/-- Hansen, p. 246: if `Yₙ →p δ ≠ 0` then `|√nYₙ| →p ∞`. -/
theorem power_sqrt_abs_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : δ ≠ 0) : TendstoInProbAtTop P (fun n ω => |√(n : ℝ) * Y n ω|) := by
  intro M
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (|δ| / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, M < √(n : ℝ) * (|δ| / 2) := by
    have ht : Tendsto (fun n : ℕ => √(n : ℝ) * (|δ| / 2)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    exact eventually_atTop.1 (ht.eventually_gt_atTop M)
  have h0 : Tendsto (fun (n : ℕ) => P {ω | |√(n : ℝ) * Y n ω| ≤ M}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measure_mono fun ω hω => ?_
    change |√(n : ℝ) * Y n ω| ≤ M at hω
    change |δ| / 2 ≤ dist (Y n ω) δ
    by_contra hlt
    rw [not_le, Real.dist_eq] at hlt
    have h1 : |δ| / 2 < |Y n ω| := by
      have := abs_sub_abs_le_abs_sub δ (Y n ω)
      rw [abs_sub_comm] at this
      linarith
    have h2 := hN n hn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  exact this.congr fun n => rfl

/-- Hansen, p. 246: if `Yₙ →p δ > 0` then `√nYₙ →p ∞`. -/
theorem power_sqrt_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : 0 < δ) : TendstoInProbAtTop P (fun n ω => √(n : ℝ) * Y n ω) := by
  intro M
  have h := power_sqrt_abs_atTop hY hδ.ne' (|M|)
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (δ / 2) (by positivity)
  -- `√nYₙ ≤ M` forces either `|√nYₙ| ≤ |M|` or `Yₙ < 0`, which is far from `δ`
  have hle : ∀ n : ℕ, P.real {ω | √(n : ℝ) * Y n ω ≤ M} ≤
      P.real {ω | |√(n : ℝ) * Y n ω| ≤ |M|} + P.real {ω | δ / 2 ≤ dist (Y n ω) δ} := fun n => by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    change √(n : ℝ) * Y n ω ≤ M at hω
    by_cases hneg : 0 ≤ Y n ω
    · left
      change |√(n : ℝ) * Y n ω| ≤ |M|
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hneg)]
      exact hω.trans (le_abs_self M)
    · right
      change δ / 2 ≤ dist (Y n ω) δ
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [not_le.1 hneg])]
      linarith [not_le.1 hneg]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hY2
  have h4 := h.add h3
  simp only [ENNReal.toReal_zero, add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => measureReal_nonneg)
    hle
  simpa [measureReal_def] using h4

/-- Hansen, p. 246: if `Yₙ →p δ < 0` then `√nYₙ →p −∞`. -/
theorem power_sqrt_atBot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : δ < 0) : TendstoInProbAtBot P (fun n ω => √(n : ℝ) * Y n ω) := by
  have hY' : TendstoInMeasure P (fun n ω => -Y n ω) atTop (fun _ => -δ) := by
    rw [tendstoInMeasure_iff_dist] at hY ⊢
    intro ε hε
    refine (hY ε hε).congr fun n => ?_
    simp only [dist_neg_neg]
  have h := power_sqrt_atTop hY' (by linarith)
  intro M
  refine (h M).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mul_neg]
  constructor <;> intro h' <;> linarith

/-- Hansen, p. 246: if `Qₙ →p a > 0` then `nQₙ →p ∞`. -/
theorem power_mul_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Q : ℕ → Ω → ℝ} {a : ℝ} (hQ : TendstoInMeasure P Q atTop (fun _ => a))
    (ha : 0 < a) : TendstoInProbAtTop P (fun n ω => (n : ℝ) * Q n ω) := by
  intro M
  rw [tendstoInMeasure_iff_dist] at hQ
  have hQ2 := hQ (a / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, M < (n : ℝ) * (a / 2) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * (a / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact eventually_atTop.1 (ht.eventually_gt_atTop M)
  have h0 : Tendsto (fun (n : ℕ) => P {ω | (n : ℝ) * Q n ω ≤ M}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measure_mono fun ω hω => ?_
    change (n : ℝ) * Q n ω ≤ M at hω
    change a / 2 ≤ dist (Q n ω) a
    by_contra hlt
    rw [not_le, Real.dist_eq, abs_lt] at hlt
    have h2 := hN n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  exact this.congr fun n => rfl

/-! ### Theorems 9.8 and 9.9 -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

omit [DecidableEq q] in
/-- Hansen, **Theorem 9.8** (p. 246): under Assumptions 7.2, 7.3 and 7.4, if `θ = r(β)ⱼ ≠ θ₀`
then `|T(θ₀)| →p ∞`, and for every `c` the test "reject `H₀` if `|T| > c`" has rejection
probability tending to one (it is consistent against fixed alternatives). -/
theorem theorem_9_8 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {θ₀ : ℝ} (hne : r (projCoef P y x) j ≠ θ₀) :
    TendstoInProbAtTop P (fun n ω => |tStat r Rf y x Vhat j θ₀ n ω|) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < |tStat r Rf y x Vhat j θ₀ n ω|}) atTop (𝓝 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set v := (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
    (Rf (projCoef P y x)).transpose) j j
  have hv : 0 < v := h4.diag_pos
  obtain ⟨G, hG, -⟩ := h3.deriv
  have hθv : TendstoInMeasure P (fun n ω => r (olsB y x n ω)) atTop
      (fun _ => r (projCoef P y x)) :=
    theorem_7_8 (F := EuclideanSpace ℝ q) h.toAssumption71 hG.continuousAt
  have hθ : TendstoInMeasure P (fun n ω => r (olsB y x n ω) j) atTop
      (fun _ => r (projCoef P y x) j) :=
    modes_tendstoInMeasure_euclidean_iff.1 hθv j
  have hD := theorem_7_10 h.toAssumption71 h3.cont hV j j
  have hY : TendstoInMeasure P (fun n ω => (r (olsB y x n ω) j - θ₀) /
      √(vTheta Rf y x Vhat n ω j j)) atTop (fun _ => (r (projCoef P y x) j - θ₀) / √v) :=
    theorem_6_6_pair hθ hD (g := fun p : ℝ × ℝ => (p.1 - θ₀) / √p.2)
      ((continuous_fst.sub continuous_const).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_ne_zero'.2 hv))
  have hδ : (r (projCoef P y x) j - θ₀) / √v ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hdiv := power_sqrt_abs_atTop hY hδ
  have heq : ∀ n, 0 < n → ∀ ω, |tStat r Rf y x Vhat j θ₀ n ω| =
      |√(n : ℝ) * ((r (olsB y x n ω) j - θ₀) / √(vTheta Rf y x Vhat n ω j j))| := by
    intro n hn ω
    rw [tStat, seTheta, inf_div_sqrt_eq _ _ hn, mul_div_assoc]
  have hT : TendstoInProbAtTop P (fun n ω => |tStat r Rf y x Vhat j θ₀ n ω|) := by
    intro M
    refine (hdiv M).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, heq n hn ω]
  refine ⟨hT, fun c => power_consistent_of_atTop (fun n => ?_) hT c⟩
  exact continuous_abs.measurable.comp
    (inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j θ₀ n)

/-- Hansen, **Theorem 9.9** (p. 246): under Assumptions 7.2, 7.3 and 7.4, if `θ = r(β) ≠ θ₀`
then `W →p ∞`, and for every `c` the test "reject `H₀` if `W > c`" has rejection probability
tending to one (it is consistent against fixed alternatives). -/
theorem theorem_9_9 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) {θ₀ : EuclideanSpace ℝ q}
    (hne : r (projCoef P y x) ≠ θ₀) :
    TendstoInProbAtTop P (waldTheta r Rf y x Vhat θ₀) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < waldTheta r Rf y x Vhat θ₀ n ω}) atTop (𝓝 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set Vθ := Rf (projCoef P y x) * avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose
  set d := r (projCoef P y x) - θ₀
  obtain ⟨G, hG, -⟩ := h3.deriv
  have hθ : TendstoInMeasure P (fun n ω => r (olsB y x n ω) - θ₀) atTop (fun _ => d) :=
    theorem_6_6 (theorem_7_8 (F := EuclideanSpace ℝ q) h.toAssumption71 hG.continuousAt)
      (g := fun z => z - θ₀) (continuous_id.sub continuous_const).continuousAt
  have hθm : ∀ n, AEMeasurable (fun ω => r (olsB y x n ω) - θ₀) P := fun n =>
    ((h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub
      measurable_const).aemeasurable
  have hθd := (lemma_2_2_c (P' := P) hθm).2 hθ
  have hVθ := theorem_7_10 h.toAssumption71 h3.cont hV
  have hVi := cmt_plimMat_inv hVθ h4.det_pos.ne'
  have hm : ∀ n, AEMeasurable (fun ω => inner ℝ (r (olsB y x n ω) - θ₀)
      (mulVecE (vTheta Rf y x Vhat n ω)⁻¹ (r (olsB y x n ω) - θ₀))) P := fun n => by
    have hv : Measurable fun ω => r (olsB y x n ω) - θ₀ :=
      (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
    have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hQd := slutsky_quadForm hθd hVi hm
  have hQ := (lemma_2_2_c (P' := P) hm).1 hQd
  have ha : 0 < inner ℝ d (mulVecE Vθ⁻¹ d) := by
    have hpd := h4.inv
    have hd : ofLp d ≠ 0 := by
      intro h0
      apply hne
      ext i
      have := congrFun h0 i
      simpa [d, sub_eq_zero] using this
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 hd
    rw [real_inner_comm]
    simpa [mulVecE, PiLp.inner_apply, dotProduct, mul_comm, Matrix.star_eq_conjTranspose] using
      this
  have hW := power_mul_atTop hQ ha
  have hWT : TendstoInProbAtTop P (waldTheta r Rf y x Vhat θ₀) := fun M => (hW M).congr
    fun n => rfl
  refine ⟨hWT, fun c => power_consistent_of_atTop (fun n => ?_) hWT c⟩
  have hv : Measurable fun ω => r (olsB y x n ω) - θ₀ :=
    (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
  have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
    setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
  exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
    (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv))))

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic local power

Hansen, *Econometrics* (2022), §§9.22–9.23, pp. 246–250.

The local alternatives (9.17)/(9.19) are formalised as a sequence of data-generating processes:
for a sample `(Yᵢ, Xᵢ)` satisfying Assumption 7.2 with projection coefficient `β` and error
`e = Y − X'β`, the `n`-th sample is `Yᵢ⁽ⁿ⁾ = Xᵢ'βₙ + eᵢ` (`yLocal`), with `√n(βₙ − β) → b`. Then
`θₙ = r(βₙ)` satisfies `√n(θₙ − θ₀) → h = R'b`, and Hansen's exact form
`θₙ = θ₀ + n^{−1/2}h` forces this `h` (`lp_local_h`).

Proved:
* the OLS estimator on the `n`-th sample satisfies `β̂ₙ − βₙ = β̂ − β` whenever `Q̂_XX` is
  nonsingular (`lp_olsB_shift`), so `√n(β̂ₙ − β) →d N(b, V_β)` (`lp_clt`) and
  `√n(θ̂ − θ₀) →d N(h, V_θ)` (`lp_delta`, p. 247 and p. 249);
* **Theorem 9.10** (`theorem_9_10`): `T(θ₀) →d Z + δ`, `δ = h/√V_θ`, `P[T > c] → Φ(δ − c)` and
  `P[|T| > c] → Φ(δ − c) + Φ(−δ − c)`; (9.18); the local power functions are increasing in `δ`
  and in `|δ|` (`lp_power_mono`, `lp_two_sided_mono`), equal `α` at `δ = 0` and `1/2` exactly at
  `δ = c` (`lp_half_power`);
* **Theorem 9.11** (`theorem_9_11`), (9.20): `W →d Z_h'V_θ⁻¹Z_h ~ χ²_q(λ)`, `λ = h'V_θ⁻¹h`, and
  `P[W > c] → P[χ²_q(λ) > c]`, using that `χ²_q(λ)` has no atoms (`lp_ncChiSq_singleton`, new
  here); the power function is increasing in `λ` (F3 `nc_power_mono`) and equals `α` at `λ = 0`
  (F3 `nc_zero`).

Corrections: Theorem 9.10 writes `θₙ = r(βₙ) = r₀ + n^{−1/2}h`; `r₀` should be `θ₀` (as in
(9.17)). Figure 9.3(a) labels the second curve `α = 0.1`; the text and the curve (50% power at
`δ = 2.33`, `π(1) = 9%`) are for `α = 0.01`, and p. 248 has "26% for `α = 0.0`" for `α = 0.05`
(figure and text, not formalised). The numerical values `26%`, `9%`, `1.65`, `2.33`, `3.85`, `4.96`,
`5.77` are rounded quantiles (not formalised; `δ = c` at 50% power is `lp_half_power`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

/-! ### `χ²_q(λ)` has no atoms -/

/-- The noncentral chi-squared law `χ²ₖ(λ)` (`k ≥ 1`) has no atoms (new here; needed for the
convergence of rejection probabilities in Theorem 9.11). -/
theorem lp_ncChiSq_singleton {k : ℕ} (hk : 0 < k) (lam c : ℝ) : ncChiSq k lam {c} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  set s := ncShift (m + 1) lam
  set f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z => ‖z + s‖ ^ 2
  have hf : Measurable f := by fun_prop
  rw [ncChiSq, Measure.map_apply hf (measurableSet_singleton c), ← map_pi_eq_stdGaussian,
    Measure.map_apply (WithLp.measurable_toLp 2 _) (hf (measurableSet_singleton c))]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  set g : ℝ × (Fin m → ℝ) → ℝ := fun p => (p.1 + s 0) ^ 2 + ∑ j, (p.2 j + s j.succ) ^ 2
  have hg : Measurable g := by fun_prop
  have hset : toLp 2 ⁻¹' (f ⁻¹' {c}) = e ⁻¹' (g ⁻¹' {c}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, g, e,
      EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, Fin.sum_univ_succ]
    rfl
  rw [hset, (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1)
    0).measure_preimage (hg (measurableSet_singleton c)).nullMeasurableSet,
    Measure.prod_apply_symm (hg (measurableSet_singleton c))]
  refine (lintegral_congr fun y => ?_).trans (lintegral_zero)
  -- for fixed `y`, `(a + s₀)² = c − Σ ⋯` has at most two solutions `a`
  set t := c - ∑ j, (y j + s j.succ) ^ 2
  have hsub : (fun a => (a, y)) ⁻¹' (g ⁻¹' {c}) ⊆ {√t - s 0, -√t - s 0} := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at ha
    have h1 : (a + s 0) ^ 2 = t := by simp only [t]; linarith
    have h2 : |a + s 0| = √t := by rw [← Real.sqrt_sq_eq_abs, h1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_eq (Real.sqrt_nonneg t) |>.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  rw [Set.insert_eq]
  refine (measure_union_le _ _).trans ?_
  rw [measure_singleton, measure_singleton, add_zero]

/-! ### The local data-generating process -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-- Hansen, (9.17) and (9.19), pp. 246–249: the `n`-th sample under the local alternative,
`Yᵢ⁽ⁿ⁾ = Xᵢ'βₙ + eᵢ` with `eᵢ = Yᵢ − Xᵢ'β` the projection error of the base sample. -/
noncomputable def yLocal (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) : ℕ → Ω → ℝ :=
  fun t ω => y t ω + inner ℝ (x t ω) (βn n - β)

omit mΩ [DecidableEq k] in
/-- The error of the `n`-th local sample at `βₙ` is the error `e` of the base sample at `β`. -/
theorem lp_yLocal_err (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) :
    olsErr (yLocal y x β βn n) x (βn n) = olsErr y x β := by
  funext t ω
  simp only [olsErr, yLocal, inner_sub_right]
  ring

omit mΩ in
/-- On the `n`-th local sample, `β̂ₙ − βₙ = β̂ − β` whenever `Q̂_XX` is nonsingular. -/
theorem lp_olsB_shift (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x n ω).det ≠ 0) :
    olsB (yLocal y x β βn n) x n ω - βn n = olsB y x n ω - β := by
  have hG : olsG (yLocal y x β βn n) x (βn n) = olsG y x β := by
    funext t ω'
    simp only [olsG, lp_yLocal_err]
  have hg : gbar (yLocal y x β βn n) x (βn n) n ω = gbar y x β n ω := by
    simp only [gbar, hG]
  have hI : (sxx x n ω)⁻¹ * sxx x n ω - 1 = 0 := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), sub_self]
  rw [setup_b_sub_beta, setup_b_sub_beta, hg, hI]
  simp [mulVecE]

omit [DecidableEq k] in
/-- The local samples are measurable. -/
theorem lp_measurable_yLocal (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (β : EuclideanSpace ℝ k) (βn : ℕ → EuclideanSpace ℝ k) (n t : ℕ) :
    Measurable (yLocal y x β βn n t) :=
  (hy t).add (continuous_inner.measurable.comp ((hx t).prodMk measurable_const))

/-- Hansen, p. 247 (and Hansen Ch 8, (8.42)): under the local alternatives with
`√n(βₙ − β) → b`, `√n(β̂ₙ − β) →d N(0, V_β) + b`. -/
theorem lp_clt [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (yLocal y x (projCoef P y x) βn n) x n ω - projCoef P y x)) atTop
      (fun z => z + b) (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have h1 := lemma_2_4_a (theorem_7_3 h)
    (modes_tendstoInMeasure_of_tendsto_const (P := P) hb) fun _ => aemeasurable_const
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hdet := crit_prob_det_zero (setup_plim_sxx hA) h.posDef.det_pos.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdet (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    by_contra hne
    have hsh := lp_olsB_shift (y := y) β βn n ω hne
    change ε ≤ dist _ _ at hω
    have : olsB (yLocal y x β βn n) x n ω - β = (olsB y x n ω - β) + (βn n - β) := by
      rw [← hsh]
      abel
    simp only [Pi.sub_apply, Pi.zero_apply, this, smul_add] at hω
    have h0 : √(n : ℝ) • (olsB y x n ω - β) + √(n : ℝ) • (βn n - β) -
        (√(n : ℝ) • (olsB y x n ω - projCoef P y x) + √(n : ℝ) • (βn n - β)) = 0 := sub_self _
    rw [h0, dist_self] at hω
    linarith
  · exact (((setup_measurable_olsB (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
      hA.meas_x n).sub measurable_const).const_smul (√(n : ℝ))).aemeasurable

/-- Under the local alternatives, `β̂ₙ →p β`. -/
theorem lp_plim_olsB [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInMeasure P (fun n ω => olsB (yLocal y x (projCoef P y x) βn n) x n ω) atTop
      (fun _ => projCoef P y x) :=
  stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution (lp_clt h hb)

omit [DecidableEq q] in
/-- Hansen, p. 247 and p. 249: under the local alternatives,
`√n(θ̂ − θ₀) →d R'(Z + b)`, `Z ~ N(0, V_β)`, i.e. `N(h, V_θ)` with `h = R'b`. -/
theorem lp_delta [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {βn : ℕ → EuclideanSpace ℝ k}
    {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (r (olsB (yLocal y x (projCoef P y x) βn n) x n ω) - r (projCoef P y x))) atTop
      (fun z => mulVecE (Rf (projCoef P y x)) (z + b)) (fun _ => P)
      (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hA := setup_olsAssumptions h.toAssumption71
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have h1 := theorem_6_8 (lp_clt h hb) hG fun n => (h3.meas.comp (setup_measurable_olsB
    (lp_measurable_yLocal hA.meas_y hA.meas_x _ βn n) hA.meas_x n)).aemeasurable
  exact h1.congr (fun n => Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun z => hGR _)

omit [Fintype q] [DecidableEq q] in
/-- Under the local alternatives, `V̂_θ = R̂'V̂_βR̂ →p V_θ` for any `V̂_β →p V_β`. -/
theorem lp_plim_vTheta [Finite q] [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (hc : ∀ i j, ContinuousAt (fun z => Rf z i j) (projCoef P y x))
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} {V : Matrix k k ℝ} (hV : PlimMat P Vhat V) :
    PlimMat P (fun n ω => vTheta Rf (yLocal y x (projCoef P y x) βn n) x Vhat n ω)
      (Rf (projCoef P y x) * V * (Rf (projCoef P y x)).transpose) := by
  have hb' := lp_plim_olsB h hb
  have hR : PlimMat P (fun n ω => Rf (olsB (yLocal y x (projCoef P y x) βn n) x n ω))
      (Rf (projCoef P y x)) := fun i j => theorem_6_6 hb' (hc i j)
  have hRt : PlimMat P (fun n ω => (Rf (olsB (yLocal y x (projCoef P y x) βn n) x n ω)).transpose)
      (Rf (projCoef P y x)).transpose := fun i j => hR j i
  exact cmt_plimMat_mul (cmt_plimMat_mul hR hV) hRt

omit mΩ [DecidableEq k] [DecidableEq q] in
/-- Hansen, (9.17)/(9.19): if `√n(βₙ − β) → b` and the local alternative has Hansen's exact form
`θₙ = r(βₙ) = θ₀ + n^{−1/2}h` (`θ₀ = r(β)`), then `h = R'b`. -/
theorem lp_local_h {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} {β : EuclideanSpace ℝ k} (h3 : Assumption73 r Rf β)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - β)) atTop (𝓝 b)) {hh : EuclideanSpace ℝ q}
    (hloc : ∀ n : ℕ, 0 < n → r (βn n) = r β + (√(n : ℝ))⁻¹ • hh) :
    hh = mulVecE (Rf β) b := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have hd : Tendsto (fun n : ℕ => βn n - β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ • (√(n : ℝ) • (βn n - β))) atTop
        (𝓝 ((0 : ℝ) • b)) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).smul hb
    rw [zero_smul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hlim := (hG.hasFDerivWithinAt (s := Set.univ)).lim (c := fun n : ℕ => √(n : ℝ)) hd
    (Eventually.of_forall fun _ => Set.mem_univ _) hb
  have hev : ∀ᶠ n : ℕ in atTop, √(n : ℝ) • (r (β + (βn n - β)) - r β) = hh := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [add_sub_cancel, hloc n hn, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)) hlim
  rw [this, hGR]

/-! ### Theorem 9.10 -/

/-- `X/√D →d N(m/√v, 1)` when `X →d N(m, v)` and `D →p v > 0` (Slutsky). -/
theorem lp_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {m v : ℝ} (hv : 0 < v)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal m v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (m / √v) 1) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) v :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hv)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√v)⁻¹) (gaussianReal (m / √v) 1)
      (gaussianReal m v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    have e : (√v)⁻¹ * m = m / √v := by rw [div_eq_inv_mul]
    rw [show (fun z : ℝ => id z * (√v)⁻¹) = (· * (√v)⁻¹) from rfl,
      gaussianReal_map_mul_const, e]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- The distribution function of `N(δ, 1)`: `P[Z + δ ≤ t] = Φ(t − δ)`. -/
theorem lp_cdf_shift (δ t : ℝ) : cdf (gaussianReal δ 1) t = normCDF (t - δ) := by
  have h : gaussianReal δ 1 = (gaussianReal 0 1).map (· + δ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [cdf_eq_real, h, map_measureReal_apply (by fun_prop) measurableSet_Iic, normCDF,
    cdf_eq_real]
  rw [show (· + δ) ⁻¹' Set.Iic t = Set.Iic (t - δ) by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h' <;> linarith]

/-- The local power functions of Theorem 9.10: for `Z ~ N(0, 1)`,
`P[Z + δ > c] = Φ(δ − c)` and, for `c ≥ 0`, `P[|Z + δ| ≤ c] = Φ(c − δ) − Φ(−c − δ)` and
`P[|Z + δ| > c] = Φ(δ − c) + Φ(−δ − c)`. -/
theorem lp_power_formulas (δ c : ℝ) :
    (gaussianReal δ 1).real {z | c < z} = normCDF (δ - c) ∧
      (0 ≤ c → (gaussianReal δ 1).real {z | |z| ≤ c} = normCDF (c - δ) - normCDF (-c - δ)) ∧
      (0 ≤ c → (gaussianReal δ 1).real {z | c < |z|} = normCDF (δ - c) + normCDF (-δ - c)) := by
  have := nullSingletonClass_gaussianReal (μ := δ) (v := 1) one_ne_zero
  have h1 : (gaussianReal δ 1).real {z | c < z} = normCDF (δ - c) := by
    rw [show {z : ℝ | c < z} = (Set.Iic c)ᶜ by ext; simp, probReal_compl_eq_one_sub
      measurableSet_Iic, ← cdf_eq_real, lp_cdf_shift, show δ - c = -(c - δ) by ring, ncdf_neg]
  have h2 : 0 ≤ c →
      (gaussianReal δ 1).real {z | |z| ≤ c} = normCDF (c - δ) - normCDF (-c - δ) := by
    intro hc
    have hs : {z : ℝ | |z| ≤ c} = Set.Icc (-c) c := by ext; simp [abs_le]
    have hd : Set.Ioc (-c) c = Set.Iic c \ Set.Iic (-c) := by ext; simp [and_comm]
    rw [hs, measureReal_congr (Ioc_ae_eq_Icc (μ := gaussianReal δ 1)).symm, hd,
      measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, lp_cdf_shift, lp_cdf_shift]
  refine ⟨h1, h2, fun hc => ?_⟩
  rw [show {z : ℝ | c < |z|} = {z : ℝ | |z| ≤ c}ᶜ by ext; simp,
    probReal_compl_eq_one_sub (measurableSet_le continuous_abs.measurable measurable_const),
    h2 hc, show c - δ = -(δ - c) by ring, ncdf_neg, show -c - δ = -(δ + c) by ring, ncdf_neg,
    show -δ - c = -(δ + c) by ring, ncdf_neg]
  ring

/-- Hansen, p. 248: the one-sided local power `π(δ) = Φ(δ − c)` is strictly increasing in `δ`,
equals the size `α = 1 − Φ(c)` at `δ = 0`, and equals `1/2` exactly at `δ = c` (so 50% power is
reached when `θₙ − θ₀` is `c` standard errors, `c = Φ⁻¹(1 − α)`). -/
theorem lp_half_power (c : ℝ) :
    StrictMono (fun δ => normCDF (δ - c)) ∧ normCDF (0 - c) = 1 - normCDF c ∧
      ∀ δ, (normCDF (δ - c) = 1 / 2 ↔ δ = c) := by
  refine ⟨fun δ₁ δ₂ h => ncdf_strictMono (by linarith), by rw [zero_sub, ncdf_neg], fun δ => ?_⟩
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := ncdf_strictMono (show δ - c < 0 by linarith)
      rw [ncdf_zero] at this
      linarith
    · have := ncdf_strictMono (show 0 < δ - c by linarith)
      rw [ncdf_zero] at this
      linarith
  · rintro rfl
    rw [sub_self, ncdf_zero]

/-- Hansen, p. 249: the two-sided local power `Φ(δ − c) + Φ(−δ − c)` (`c ≥ 0`) is even in `δ`
and increasing in `δ ≥ 0`, hence increasing in `|δ|`. -/
theorem lp_two_sided_mono {c : ℝ} (hc : 0 ≤ c) :
    (∀ δ, normCDF (-δ - c) + normCDF (-(-δ) - c) = normCDF (δ - c) + normCDF (-δ - c)) ∧
      MonotoneOn (fun δ => normCDF (δ - c) + normCDF (-δ - c)) (Set.Ici 0) := by
  refine ⟨fun δ => by rw [neg_neg, add_comm], ?_⟩
  have hd : ∀ δ, HasDerivAt (fun δ => normCDF (δ - c) + normCDF (-δ - c))
      (normPDF (δ - c) - normPDF (-δ - c)) δ := fun δ => by
    have h1 := (ncdf_hasDerivAt (δ - c)).comp δ ((hasDerivAt_id δ).sub_const c)
    have h2 := (ncdf_hasDerivAt (-δ - c)).comp δ ((hasDerivAt_neg δ).sub_const c)
    have h := h1.add h2
    simp only [Function.comp_def, id] at h
    convert h using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun δ _ => (hd δ).continuousAt.continuousWithinAt)
    (fun δ _ => (hd δ).differentiableAt.differentiableWithinAt) fun δ hδ => ?_
  rw [interior_Ici, Set.mem_Ioi] at hδ
  rw [(hd δ).deriv, sub_nonneg, ncdf_pdf_eq, ncdf_pdf_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith

omit [DecidableEq q] in
/-- Hansen, **Theorem 9.10** (p. 249, with `θ₀` for the printed `r₀`): under Assumptions 7.2, 7.3,
7.4 and the local alternatives `√n(βₙ − β) → b` (so `θₙ = θ₀ + n^{−1/2}h + o(n^{−1/2})`,
`h = R'b`; `lp_local_h`), for any consistent measurable `V̂_β`, the t-statistic for the `j`-th
component satisfies `T(θ₀) →d Z + δ ~ N(δ, 1)` with `δ = hⱼ/√V_θ` ((9.18)), and
`P[T(θ₀) > c] → Φ(δ − c)` and `P[|T(θ₀)| > c] → Φ(δ − c) + Φ(−δ − c)` for every `c > 0` (in
particular for `Φ(c) = 1 − α` and `Φ(c) = 1 − α/2`). -/
theorem theorem_9_10 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) :
    TendstoInDistribution (fun n ω => tStat r Rf (yLocal y x (projCoef P y x) βn n) x Vhat j
        (r (projCoef P y x) j) n ω) atTop id (fun _ => P)
        (gaussianReal (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j)) 1) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < tStat r Rf (yLocal y x (projCoef P y x) βn n) x
        Vhat j (r (projCoef P y x) j) n ω}) atTop
        (𝓝 (normCDF (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j) - c)))) ∧
      (∀ c, 0 < c → Tendsto (fun n => P.real {ω | c < |tStat r Rf (yLocal y x (projCoef P y x)
        βn n) x Vhat j (r (projCoef P y x) j) n ω|}) atTop
        (𝓝 (normCDF (mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j) - c) +
          normCDF (-(mulVecE (Rf (projCoef P y x)) b j / √((Rf (projCoef P y x) *
          avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose) j j)) - c)))) := by
  classical
  set β := projCoef P y x
  set R := Rf β
  set V := avar P y x β
  set v := (R * V * R.transpose) j j
  set δ := mulVecE R b j / √v
  have hA := setup_olsAssumptions h.toAssumption71
  have hv : 0 < v := h4.diag_pos
  -- the numerator `√n(θ̂ⱼ − θ₀ⱼ) →d N(hⱼ, v)`
  set t : EuclideanSpace ℝ k := toLp 2 (fun l => R j l)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ k => (mulVecE R (z + b)) j)
      (gaussianReal (mulVecE R b j) v.toNNReal) (multivariateGaussian 0 V) := by
    have h1 := gaussianReal_add_const (test_inner_gaussian (normal_avar_posSemidef h) t)
      (mulVecE R b j)
    have hvt : (ofLp t ⬝ᵥ V *ᵥ ofLp t) = v := by
      simp only [t, v, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hvt, zero_add] at h1
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp [t, mulVecE, Matrix.mulVec_add, PiLp.inner_apply, dotProduct, mulVec]
  have hZ := lp_delta h h3 hb
  have hc := hZ.continuous_comp (g := fun u : EuclideanSpace ℝ q => u j)
    (EuclideanSpace.proj j).continuous
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
      (r (olsB (yLocal y x β βn n) x n ω) j - r β j)) atTop id (fun _ => P)
      (gaussianReal (mulVecE R b j) v.toNNReal) :=
    (slutsky_tendstoInDistribution_id_of_hasLaw hc hlaw).congr
      (fun n => Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rfl) .rfl
  have hD : TendstoInMeasure P (fun n ω => vTheta Rf (yLocal y x β βn n) x Vhat n ω j j) atTop
      (fun _ => v) := lp_plim_vTheta h h3.cont hb hV j j
  have hDm : ∀ n, Measurable fun ω => vTheta Rf (yLocal y x β βn n) x Vhat n ω j j := fun n =>
    (inf_measurable_vTheta h3.measR (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
      hA.meas_x hVm n).eval_matrix
  have h1 := lp_div_sqrt hv hX hD hDm
  have hT : TendstoInDistribution (fun n ω => tStat r Rf (yLocal y x β βn n) x Vhat j (r β j)
      n ω) atTop id (fun _ => P) (gaussianReal δ 1) := by
    refine setup_tendstoInDistribution_congr h1 1 (fun n hn ω => ?_) fun n =>
      (inf_measurable_tStat h3.meas h3.measR (lp_measurable_yLocal hA.meas_y hA.meas_x β βn n)
        hA.meas_x hVm j _ n).aemeasurable
    simp only [tStat, seTheta]
    rw [inf_div_sqrt_eq _ _ hn]
  have hf1 := fun c => (lp_power_formulas δ c).1
  have hf2 := fun c => (lp_power_formulas δ c).2.1
  have hf3 := fun c => (lp_power_formulas δ c).2.2
  refine ⟨hT, fun c => ?_, fun c hc0 => ?_⟩
  · have hcont : ContinuousAt (fun u => (gaussianReal δ 1).real {z : ℝ | id z ≤ u}) c := by
      have he : (fun u => (gaussianReal δ 1).real {z : ℝ | id z ≤ u}) =
          fun u => normCDF (u - δ) := funext fun u => by
        rw [← lp_cdf_shift, cdf_eq_real]
        rfl
      rw [he]
      exact (ncdf_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    have h2 := basic_asymptotic_size hT hcont
    have he : 1 - (gaussianReal δ 1).real {z : ℝ | id z ≤ c} = normCDF (δ - c) := by
      rw [← (hf1 c)]
      have := nullSingletonClass_gaussianReal (μ := δ) (v := 1) one_ne_zero
      rw [show {z : ℝ | c < z} = {z : ℝ | id z ≤ c}ᶜ by ext; simp,
        probReal_compl_eq_one_sub (measurableSet_le measurable_id measurable_const)]
    rwa [he] at h2
  · have hA2 := hT.continuous_comp continuous_abs
    have hcont : ContinuousAt (fun u => (gaussianReal δ 1).real {z : ℝ | |id z| ≤ u}) c := by
      have h3' : ContinuousAt (fun u => normCDF (u - δ) - normCDF (-u - δ)) c :=
        ((ncdf_continuous.comp (continuous_id.sub continuous_const)).sub
          (ncdf_continuous.comp (continuous_neg.sub continuous_const))).continuousAt
      refine h3'.congr ?_
      filter_upwards [eventually_gt_nhds hc0] with u hu
      exact ((hf2 u) hu.le).symm
    have h2 := basic_asymptotic_size hA2 hcont
    have he : 1 - (gaussianReal δ 1).real {z : ℝ | (abs ∘ id) z ≤ c} =
        normCDF (δ - c) + normCDF (-δ - c) := by
      rw [← hf3 c hc0.le, show {z : ℝ | c < |z|} = {z : ℝ | (abs ∘ id) z ≤ c}ᶜ by ext; simp,
        probReal_compl_eq_one_sub (measurableSet_le (continuous_abs.comp continuous_id).measurable
          measurable_const)]
    rw [he] at h2
    exact h2

/-! ### Theorem 9.11 -/

omit [DecidableEq q] in
/-- `⟨u, Mu⟩ = u'Mu`. -/
theorem lp_inner_mulVecE (u : EuclideanSpace ℝ q) (M : Matrix q q ℝ) :
    inner ℝ u (mulVecE M u) = ofLp u ⬝ᵥ (M *ᵥ ofLp u) := by
  simp [mulVecE, PiLp.inner_apply, dotProduct, mul_comm]

/-- Hansen, **Theorem 9.11** (p. 250) and (9.20): under Assumptions 7.2, 7.3, 7.4 and the local
alternatives `√n(βₙ − β) → b` (`h = R'b`, `lp_local_h`), for any consistent measurable `V̂_β`,
`W →d Z_h'V_θ⁻¹Z_h` with `Z_h = R'(Z + b) ~ N(h, V_θ)`, which is `χ²_q(λ)`, `λ = h'V_θ⁻¹h`; and
for every `c`, `P[W > c] → P[χ²_q(λ) > c]` (for `c` with `P[χ²_q > c] = α` this is the local
power `π(λ)`, increasing in `λ` by F3's `nc_power_mono`, equal to `α` at `λ = 0` by `nc_zero`). -/
theorem theorem_9_11 [IsProbabilityMeasure P] [Nonempty q] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {βn : ℕ → EuclideanSpace ℝ k} {b : EuclideanSpace ℝ k}
    (hb : Tendsto (fun n : ℕ => √(n : ℝ) • (βn n - projCoef P y x)) atTop (𝓝 b))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) :
    TendstoInDistribution (fun n ω => waldTheta r Rf (yLocal y x (projCoef P y x) βn n) x Vhat
        (r (projCoef P y x)) n ω) atTop
        (fun z => inner ℝ (mulVecE (Rf (projCoef P y x)) (z + b))
          (mulVecE (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ (mulVecE (Rf (projCoef P y x)) (z + b))))
        (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) ∧
      HasLaw (fun z => inner ℝ (mulVecE (Rf (projCoef P y x)) (z + b))
          (mulVecE (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ (mulVecE (Rf (projCoef P y x)) (z + b))))
        (ncChiSq (Fintype.card q) (ofLp (mulVecE (Rf (projCoef P y x)) b) ⬝ᵥ
          ((Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ *ᵥ ofLp (mulVecE (Rf (projCoef P y x)) b))))
        (multivariateGaussian 0 (avar P y x (projCoef P y x))) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < waldTheta r Rf (yLocal y x (projCoef P y x) βn n) x
        Vhat (r (projCoef P y x)) n ω}) atTop
        (𝓝 ((ncChiSq (Fintype.card q) (ofLp (mulVecE (Rf (projCoef P y x)) b) ⬝ᵥ
          ((Rf (projCoef P y x) * avar P y x (projCoef P y x) *
            (Rf (projCoef P y x)).transpose)⁻¹ *ᵥ ofLp (mulVecE (Rf (projCoef P y x)) b)))).real
          (Set.Ioi c))) := by
  classical
  set β := projCoef P y x
  set R := Rf β
  set V := avar P y x β
  set Vθ := R * V * R.transpose
  set hh := mulVecE R b
  set lam := ofLp hh ⬝ᵥ (Vθ⁻¹ *ᵥ ofLp hh)
  have hA := setup_olsAssumptions h.toAssumption71
  have hZ := lp_delta h h3 hb
  have hVi := cmt_plimMat_inv (lp_plim_vTheta h h3.cont hb hV) h4.det_pos.ne'
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β))
        (mulVecE (vTheta Rf (yLocal y x β βn n) x Vhat n ω)⁻¹
          (√(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β)))) P := fun n => by
    have hy := lp_measurable_yLocal hA.meas_y hA.meas_x β βn n
    have h0 : Measurable fun ω => r (olsB (yLocal y x β βn n) x n ω) - r β :=
      (h3.meas.comp (setup_measurable_olsB hy hA.meas_x n)).sub measurable_const
    have hv : Measurable fun ω => √(n : ℝ) • (r (olsB (yLocal y x β βn n) x n ω) - r β) :=
      h0.const_smul (√(n : ℝ))
    have hQm : Measurable fun ω => (vTheta Rf (yLocal y x β βn n) x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hy hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hQ := slutsky_quadForm hZ hVi hm
  have hW : TendstoInDistribution (fun n ω => waldTheta r Rf (yLocal y x β βn n) x Vhat (r β)
      n ω) atTop (fun z => inner ℝ (mulVecE R (z + b)) (mulVecE Vθ⁻¹ (mulVecE R (z + b))))
      (fun _ => P) (multivariateGaussian 0 V) := by
    refine hQ.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, waldTheta]
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  -- the law of `Z_h = R'(Z + b)` and of the quadratic form
  have hZh : HasLaw (fun z : EuclideanSpace ℝ k => mulVecE R (z + b))
      (multivariateGaussian hh Vθ) (multivariateGaussian 0 V) := by
    have hmap := gq_affine 0 (normal_avar_posSemidef h) hh R
    have hf : (fun z : EuclideanSpace ℝ k => mulVecE R (z + b)) =
        fun z => hh + toLp 2 (R *ᵥ ofLp z) := funext fun z => by
      ext i
      simp [hh, mulVecE, Matrix.mulVec_add, add_comm]
    rw [hf]
    refine ⟨by fun_prop, ?_⟩
    rw [hmap]
    congr 1
    ext i
    simp
  have hlaw0 := nc_quadForm_multivariateGaussian h4 hZh
  have hlaw : HasLaw (fun z => inner ℝ (mulVecE R (z + b)) (mulVecE Vθ⁻¹ (mulVecE R (z + b))))
      (ncChiSq (Fintype.card q) lam) (multivariateGaussian 0 V) :=
    hlaw0.congr (Eventually.of_forall fun z => lp_inner_mulVecE _ _)
  refine ⟨hW, hlaw, fun c => ?_⟩
  have := nc_isProbabilityMeasure (Fintype.card q) lam
  have hcont : Continuous (cdf (ncChiSq (Fintype.card q) lam)) :=
    quantile_cdf_continuous _ (lp_ncChiSq_singleton Fintype.card_pos lam)
  have hcdf : (fun u => (multivariateGaussian 0 V).real {z | inner ℝ (mulVecE R (z + b))
      (mulVecE Vθ⁻¹ (mulVecE R (z + b))) ≤ u}) = cdf (ncChiSq (Fintype.card q) lam) :=
    funext fun u => by
      rw [hlaw.measureReal_eq (p := fun w => w ≤ u) measurableSet_Iic, cdf_eq_real]
      rfl
  have h2 := basic_asymptotic_size hW (c := c) (by rw [hcdf]; exact hcont.continuousAt)
  rw [congrFun hcdf c] at h2
  have he : 1 - cdf (ncChiSq (Fintype.card q) lam) c =
      (ncChiSq (Fintype.card q) lam).real (Set.Ioi c) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  rwa [he] at h2

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorems 9.10–9.11**: in the heteroskedastic design of Hansen Ch 7, with
`r(β) = β`, `βₙ = β + n^{−1/2}b` (so `θₙ = θ₀ + n^{−1/2}b` exactly, (9.17)/(9.19)) and the
consistent estimator `V̂_β = V_β`, every hypothesis holds. -/
theorem lp_instance (b : EuclideanSpace ℝ (Fin 1)) :
    Assumption72 insthP insthY insthX ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef insthP insthY insthX) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * avar insthP insthY insthX (projCoef insthP insthY insthX) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose).PosDef ∧
      Tendsto (fun n : ℕ => √(n : ℝ) • ((projCoef insthP insthY insthX + (√(n : ℝ))⁻¹ • b) -
        projCoef insthP insthY insthX)) atTop (𝓝 b) ∧
      PlimMat insthP (fun _ _ => avar insthP insthY insthX (projCoef insthP insthY insthX))
        (avar insthP insthY insthX (projCoef insthP insthY insthX)) := by
  obtain ⟨h72, h73, h74⟩ := insth_assumption74
  refine ⟨h72, h73, h74, ?_, crit_plim_const _⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul]

end Hansen.HypothesisTesting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 9.2: comparing the coefficients of two independent samples

Hansen, *Econometrics* (2022), §9.24, Exercise 9.2, p. 250.

Two independent samples `(Y₁ᵢ, X₁ᵢ)` and `(Y₂ᵢ, X₂ᵢ)`, each of size `n`, with OLS estimators
`β̂₁` and `β̂₂`.

* (a) `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)`: `exercise_9_2_a` (independent estimators;
  the joint step is F4's `indjoint_sub_gaussian`) and `exercise_9_2_a_ols` (OLS under
  Assumption 7.2 for each sample; independence from HAN8 `indsamp_indepFun_olsB`).
* (b) the Wald statistic `W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁)` (`twoSampleWald`).
* (c) under `H₀ : β₁ = β₂`, `W →d χ²_k`: `exercise_9_2_c` and `exercise_9_2_c_ols` (Hayashi's
  Wald step `test_wald_core`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares Hansen.RestrictedEstimation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω}

/-- Hansen, Exercise 9.2(a), p. 250: if `β̂₁ₙ ⟂ β̂₂ₙ` (independent samples) and
`√n(β̂ⱼ − βⱼ) →d N(0, Vⱼ)`, then `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)`. -/
theorem exercise_9_2_a [IsProbabilityMeasure P] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β₁ β₂ : EuclideanSpace ℝ k} {V₁ V₂ : Matrix k k ℝ} (hV₁ : V₁.PosSemidef)
    (hV₂ : V₂.PosSemidef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β₁)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β₂)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • ((b₂ n ω - b₁ n ω) - (β₂ - β₁))) atTop id
      (fun _ => P) (multivariateGaussian 0 (V₁ + V₂)) := by
  have hφ : ∀ (n : ℕ) (β : EuclideanSpace ℝ k),
      Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - β) := fun _ _ => by fun_prop
  have h := indjoint_sub_gaussian hV₂ hV₁ h₂ h₁ fun n =>
    (hind n).symm.comp (hφ n β₂) (hφ n β₁)
  have he : (fun (n : ℕ) ω => √(n : ℝ) • ((b₂ n ω - b₁ n ω) - (β₂ - β₁))) =
      fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β₂) - √(n : ℝ) • (b₁ n ω - β₁) := by
    funext n ω
    rw [← smul_sub]
    congr 1
    abel
  rw [he, add_comm]
  exact h

/-- Hansen, Exercise 9.2(b), p. 250: the Wald statistic for `H₀ : β₂ = β₁`,
`W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁)`. -/
noncomputable def twoSampleWald (b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k)
    (Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  n * inner ℝ (b₂ n ω - b₁ n ω) (mulVecE (Vh₁ n ω + Vh₂ n ω)⁻¹ (b₂ n ω - b₁ n ω))

/-- Hansen, Exercise 9.2(c), p. 250: under `H₀ : β₁ = β₂ = β`, with independent
`√n`-asymptotically normal `β̂₁`, `β̂₂`, consistent measurable `V̂ⱼ →p Vⱼ` and `V₁ + V₂ > 0`,
the Wald statistic satisfies `W →d χ²_k`. -/
theorem exercise_9_2_c [IsProbabilityMeasure P] [Nonempty k]
    [IsProbabilityMeasure (chiSq (Fintype.card k))] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} {V₁ V₂ : Matrix k k ℝ} (hV₁ : V₁.PosSemidef)
    (hV₂ : V₂.PosSemidef) (hV : (V₁ + V₂).PosDef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) (hbm₁ : ∀ n, Measurable (b₁ n))
    (hbm₂ : ∀ n, Measurable (b₂ n)) {Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ}
    (hVh₁ : PlimMat P Vh₁ V₁) (hVh₂ : PlimMat P Vh₂ V₂) (hVm₁ : ∀ n, Measurable (Vh₁ n))
    (hVm₂ : ∀ n, Measurable (Vh₂ n)) :
    TendstoInDistribution (twoSampleWald b₁ b₂ Vh₁ Vh₂) atTop id (fun _ => P)
      (chiSq (Fintype.card k)) := by
  have hc := exercise_9_2_a hV₁ hV₂ h₁ h₂ hind
  simp only [sub_self, sub_zero] at hc
  have hQn : PlimMat P (fun n ω => Vh₁ n ω + Vh₂ n ω) (V₁ + V₂) := fun i j =>
    cmt_plim_add (hVh₁ i j) (hVh₂ i j)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (b₂ n ω - b₁ n ω))
        (mulVecE (Vh₁ n ω + Vh₂ n ω)⁻¹ (√(n : ℝ) • (b₂ n ω - b₁ n ω)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (b₂ n ω - b₁ n ω) :=
      (measurable_const_smul _).comp ((hbm₂ n).sub (hbm₁ n))
    have hQm : Measurable fun ω => (Vh₁ n ω + Vh₂ n ω)⁻¹ :=
      setup_measurable_inv.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hVm₁ n))).add
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hVm₂ n))))
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hV hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, twoSampleWald]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Hansen, **Exercise 9.2(a)**, p. 250: OLS on two independent samples, each satisfying
Assumption 7.2: `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)` with `Vⱼ = Q_XX,ⱼ⁻¹ΩⱼQ_XX,ⱼ⁻¹`. -/
theorem exercise_9_2_a_ols [IsProbabilityMeasure P] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        ((olsB y₂ x₂ n ω - olsB y₁ x₁ n ω) - (projCoef P y₂ x₂ - projCoef P y₁ x₁))) atTop id
      (fun _ => P) (multivariateGaussian 0
        (avar P y₁ x₁ (projCoef P y₁ x₁) + avar P y₂ x₂ (projCoef P y₂ x₂))) :=
  exercise_9_2_a (normal_avar_posSemidef hA₁) (normal_avar_posSemidef hA₂) (theorem_7_3 hA₁)
    (theorem_7_3 hA₂) (indsamp_indepFun_olsB hind)

/-- Hansen, **Exercise 9.2(b)–(c)**, p. 250: OLS on two independent samples, each satisfying
Assumption 7.2; under `H₀ : β₁ = β₂`, with consistent measurable `V̂ⱼ` and `V₁ + V₂ > 0`, the
Wald statistic `W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁) →d χ²_k`. -/
theorem exercise_9_2_c_ols [IsProbabilityMeasure P] [Nonempty k]
    [IsProbabilityMeasure (chiSq (Fintype.card k))] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P)
    (hH0 : projCoef P y₂ x₂ = projCoef P y₁ x₁)
    (hV : (avar P y₁ x₁ (projCoef P y₁ x₁) + avar P y₂ x₂ (projCoef P y₂ x₂)).PosDef)
    {Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ} (hVh₁ : PlimMat P Vh₁ (avar P y₁ x₁ (projCoef P y₁ x₁)))
    (hVh₂ : PlimMat P Vh₂ (avar P y₂ x₂ (projCoef P y₂ x₂))) (hVm₁ : ∀ n, Measurable (Vh₁ n))
    (hVm₂ : ∀ n, Measurable (Vh₂ n)) :
    TendstoInDistribution (twoSampleWald (olsB y₁ x₁) (olsB y₂ x₂) Vh₁ Vh₂) atTop id
      (fun _ => P) (chiSq (Fintype.card k)) := by
  have h₂ := theorem_7_3 hA₂
  have hp₂ := normal_avar_posSemidef hA₂
  rw [hH0] at h₂ hp₂ hV hVh₂
  have hm₁ := setup_olsAssumptions hA₁.toAssumption71
  have hm₂ := setup_olsAssumptions hA₂.toAssumption71
  exact exercise_9_2_c (normal_avar_posSemidef hA₁) hp₂ hV (theorem_7_3 hA₁) h₂
    (indsamp_indepFun_olsB hind) (fun n => setup_measurable_olsB hm₁.meas_y hm₁.meas_x n)
    (fun n => setup_measurable_olsB hm₂.meas_y hm₂.meas_x n) hVh₁ hVh₂ hVm₁ hVm₂

end Hansen.HypothesisTesting

set_option linter.style.longLine false
#print axioms Hansen.HypothesisTesting.nullSet
#print axioms Hansen.HypothesisTesting.altSet
#print axioms Hansen.HypothesisTesting.basic_null_alt
#print axioms Hansen.HypothesisTesting.rejProb
#print axioms Hansen.HypothesisTesting.uniformSize
#print axioms Hansen.HypothesisTesting.basic_le_uniformSize
#print axioms Hansen.HypothesisTesting.basic_power_eq
#print axioms Hansen.HypothesisTesting.basic_rejProb_antitone
#print axioms Hansen.HypothesisTesting.basic_uniform_Iio
#print axioms Hansen.HypothesisTesting.basic_randomized_test
#print axioms Hansen.HypothesisTesting.basic_asymptotic_size
#print axioms Hansen.HypothesisTesting.basic_abs_normal_tail
#print axioms Hansen.HypothesisTesting.basic_two_sided_cv
#print axioms Hansen.HypothesisTesting.basic_one_sided_cv
#print axioms Hansen.HypothesisTesting.pValue
#print axioms Hansen.HypothesisTesting.basic_pValue_antitone
#print axioms Hansen.HypothesisTesting.basic_reject_iff_pValue
#print axioms Hansen.HypothesisTesting.basic_uniform_isProbabilityMeasure
#print axioms Hansen.HypothesisTesting.basic_one_sub_uniform
#print axioms Hansen.HypothesisTesting.basic_pValue_uniform
#print axioms Hansen.HypothesisTesting.basic_pValue_tendsto_uniform
#print axioms Hansen.HypothesisTesting.theorem_9_1
#print axioms Hansen.HypothesisTesting.theorem_9_1_alpha
#print axioms Hansen.HypothesisTesting.ttest_one_sided
#print axioms Hansen.HypothesisTesting.ttY
#print axioms Hansen.HypothesisTesting.ttest_degenerate_assumption72
#print axioms Hansen.HypothesisTesting.ttest_degenerate_avar
#print axioms Hansen.HypothesisTesting.theorem_9_1_printed_false
#print axioms Hansen.HypothesisTesting.ttest_inv_smul
#print axioms Hansen.HypothesisTesting.ttest_wald_scaled
#print axioms Hansen.HypothesisTesting.ttest_wald_linear
#print axioms Hansen.HypothesisTesting.ttest_chiSq_cv
#print axioms Hansen.HypothesisTesting.ttest_chiSq_tail
#print axioms Hansen.HypothesisTesting.theorem_9_2
#print axioms Hansen.HypothesisTesting.eq_9_7
#print axioms Hansen.HypothesisTesting.theorem_9_3
#print axioms Hansen.HypothesisTesting.crit_J_nonneg
#print axioms Hansen.HypothesisTesting.eq_9_9
#print axioms Hansen.HypothesisTesting.crit_quad_core
#print axioms Hansen.HypothesisTesting.crit_dot_symm
#print axioms Hansen.HypothesisTesting.crit_mdJ_eq
#print axioms Hansen.HypothesisTesting.crit_jStar_eq_wald
#print axioms Hansen.HypothesisTesting.critS2
#print axioms Hansen.HypothesisTesting.waldHom
#print axioms Hansen.HypothesisTesting.jZeroFn
#print axioms Hansen.HypothesisTesting.jZero
#print axioms Hansen.HypothesisTesting.fStat
#print axioms Hansen.HypothesisTesting.crit_mdJ_smul
#print axioms Hansen.HypothesisTesting.crit_cls_eq_md
#print axioms Hansen.HypothesisTesting.crit_ssr_diff
#print axioms Hansen.HypothesisTesting.crit_ssr_decomp
#print axioms Hansen.HypothesisTesting.eq_9_11
#print axioms Hansen.HypothesisTesting.crit_jZero_eq_waldHom
#print axioms Hansen.HypothesisTesting.eq_9_12_13
#print axioms Hansen.HypothesisTesting.crit_fStat_eq_jZero
#print axioms Hansen.HypothesisTesting.theorem_9_6
#print axioms Hansen.HypothesisTesting.crit_hausman_range
#print axioms Hansen.HypothesisTesting.crit_hausman_eq_wald
#print axioms Hansen.HypothesisTesting.crit_tendsto_of_eqOn
#print axioms Hansen.HypothesisTesting.crit_prob_det_zero
#print axioms Hansen.HypothesisTesting.crit_prob_union
#print axioms Hansen.HypothesisTesting.crit_plim_const
#print axioms Hansen.HypothesisTesting.crit_inner_toLp
#print axioms Hansen.HypothesisTesting.crit_measurable_mulVec
#print axioms Hansen.HypothesisTesting.crit_measurable_dot
#print axioms Hansen.HypothesisTesting.crit_measurable_mdJ
#print axioms Hansen.HypothesisTesting.crit_wald_linear_eq
#print axioms Hansen.HypothesisTesting.theorem_9_4
#print axioms Hansen.HypothesisTesting.theorem_9_5
#print axioms Hansen.HypothesisTesting.theorem_9_6_asymptotic
#print axioms Hansen.HypothesisTesting.theorem_9_7
#print axioms Hansen.HypothesisTesting.crit_instance_9_4
#print axioms Hansen.HypothesisTesting.crit_instance_9_5
#print axioms Hansen.HypothesisTesting.sigmaTilde2
#print axioms Hansen.HypothesisTesting.scoreStat
#print axioms Hansen.HypothesisTesting.score_cls_mle
#print axioms Hansen.HypothesisTesting.score_gradient
#print axioms Hansen.HypothesisTesting.score_hessian
#print axioms Hansen.HypothesisTesting.score_Xte
#print axioms Hansen.HypothesisTesting.score_eq
#print axioms Hansen.HypothesisTesting.score_eq_F
#print axioms Hansen.HypothesisTesting.score_strictMono
#print axioms Hansen.HypothesisTesting.nonlin_pow_eq_one_odd
#print axioms Hansen.HypothesisTesting.nonlin_pow_eq_one_even
#print axioms Hansen.HypothesisTesting.nonlin_equiv_printed_false
#print axioms Hansen.HypothesisTesting.nonlin_wald_s
#print axioms Hansen.HypothesisTesting.waldS
#print axioms Hansen.HypothesisTesting.nonlin_fig_9_2
#print axioms Hansen.HypothesisTesting.nonlin_pow_sub_one_le
#print axioms Hansen.HypothesisTesting.nonlin_fig_9_2_printed_false
#print axioms Hansen.HypothesisTesting.nonlin_md_odd
#print axioms Hansen.HypothesisTesting.nonlin_md_even
#print axioms Hansen.HypothesisTesting.gvT1
#print axioms Hansen.HypothesisTesting.gvT2
#print axioms Hansen.HypothesisTesting.nonlin_gregory_veall
#print axioms Hansen.HypothesisTesting.nonlin_md_eq_T2_sq
#print axioms Hansen.HypothesisTesting.nonlin_md_abs_printed_false
#print axioms Hansen.HypothesisTesting.inv_coverage
#print axioms Hansen.HypothesisTesting.inv_coverage_tendsto
#print axioms Hansen.HypothesisTesting.inv_ratio_linear
#print axioms Hansen.HypothesisTesting.bonf_min_lt_iff
#print axioms Hansen.HypothesisTesting.bonf_le_sum
#print axioms Hansen.HypothesisTesting.bonf_asymptotic
#print axioms Hansen.HypothesisTesting.bonf_corrected
#print axioms Hansen.HypothesisTesting.inv_tendsto_lt
#print axioms Hansen.HypothesisTesting.bonf_uniform_lt
#print axioms Hansen.HypothesisTesting.bonf_examples
#print axioms Hansen.HypothesisTesting.power_z_test
#print axioms Hansen.HypothesisTesting.zPower
#print axioms Hansen.HypothesisTesting.power_z_mono
#print axioms Hansen.HypothesisTesting.power_z_consistent
#print axioms Hansen.HypothesisTesting.ConsistentAgainst
#print axioms Hansen.HypothesisTesting.TendstoInProbAtTop
#print axioms Hansen.HypothesisTesting.TendstoInProbAtBot
#print axioms Hansen.HypothesisTesting.power_consistent_of_atTop
#print axioms Hansen.HypothesisTesting.power_z_consistentAgainst
#print axioms Hansen.HypothesisTesting.power_sqrt_abs_atTop
#print axioms Hansen.HypothesisTesting.power_sqrt_atTop
#print axioms Hansen.HypothesisTesting.power_sqrt_atBot
#print axioms Hansen.HypothesisTesting.power_mul_atTop
#print axioms Hansen.HypothesisTesting.theorem_9_8
#print axioms Hansen.HypothesisTesting.theorem_9_9
#print axioms Hansen.HypothesisTesting.lp_ncChiSq_singleton
#print axioms Hansen.HypothesisTesting.yLocal
#print axioms Hansen.HypothesisTesting.lp_yLocal_err
#print axioms Hansen.HypothesisTesting.lp_olsB_shift
#print axioms Hansen.HypothesisTesting.lp_measurable_yLocal
#print axioms Hansen.HypothesisTesting.lp_clt
#print axioms Hansen.HypothesisTesting.lp_plim_olsB
#print axioms Hansen.HypothesisTesting.lp_delta
#print axioms Hansen.HypothesisTesting.lp_plim_vTheta
#print axioms Hansen.HypothesisTesting.lp_local_h
#print axioms Hansen.HypothesisTesting.lp_div_sqrt
#print axioms Hansen.HypothesisTesting.lp_cdf_shift
#print axioms Hansen.HypothesisTesting.lp_power_formulas
#print axioms Hansen.HypothesisTesting.lp_half_power
#print axioms Hansen.HypothesisTesting.lp_two_sided_mono
#print axioms Hansen.HypothesisTesting.theorem_9_10
#print axioms Hansen.HypothesisTesting.lp_inner_mulVecE
#print axioms Hansen.HypothesisTesting.theorem_9_11
#print axioms Hansen.HypothesisTesting.lp_instance
#print axioms Hansen.HypothesisTesting.adjR2
#print axioms Hansen.HypothesisTesting.ex_adjR2_iff
#print axioms Hansen.HypothesisTesting.exercise_9_1
#print axioms Hansen.HypothesisTesting.ex_rank_of_det
#print axioms Hansen.HypothesisTesting.ex_two_tail
#print axioms Hansen.HypothesisTesting.exercise_9_3
#print axioms Hansen.HypothesisTesting.exercise_9_4
#print axioms Hansen.HypothesisTesting.exercise_9_5
#print axioms Hansen.HypothesisTesting.exercise_9_7
#print axioms Hansen.HypothesisTesting.exercise_9_17
#print axioms Hansen.HypothesisTesting.exercise_9_21
#print axioms Hansen.HypothesisTesting.exercise_9_15
#print axioms Hansen.HypothesisTesting.exercise_9_23
#print axioms Hansen.HypothesisTesting.exercise_9_20
#print axioms Hansen.HypothesisTesting.exercise_9_19
#print axioms Hansen.HypothesisTesting.ex_ols_reparam
#print axioms Hansen.HypothesisTesting.exercise_9_8
#print axioms Hansen.HypothesisTesting.exercise_9_10_b
#print axioms Hansen.HypothesisTesting.ex_var_sqrt
#print axioms Hansen.HypothesisTesting.exercise_9_10_d
#print axioms Hansen.HypothesisTesting.exercise_9_14
#print axioms Hansen.HypothesisTesting.exercise_9_16
#print axioms Hansen.HypothesisTesting.exercise_9_24_a
#print axioms Hansen.HypothesisTesting.exercise_9_2_a
#print axioms Hansen.HypothesisTesting.twoSampleWald
#print axioms Hansen.HypothesisTesting.exercise_9_2_c
#print axioms Hansen.HypothesisTesting.exercise_9_2_a_ols
#print axioms Hansen.HypothesisTesting.exercise_9_2_c_ols
