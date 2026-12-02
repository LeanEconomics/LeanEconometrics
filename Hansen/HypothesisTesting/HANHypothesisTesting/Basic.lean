/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import EMFAsymptotics.CDF
import EMFSamplingDistributions.Quantile
import EMFSamplingDistributions.NormalCdf
import HANAsymptoticLeastSquares.Inference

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
