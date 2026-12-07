import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import StructuralEstimation.GMProbability
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import EMFMatrixAlgebra.Rayleigh
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Algebra.Module.Cardinality
import LimitTheorems.MartingaleArrayCLT
import Mathlib.MeasureTheory.Group.Convolution
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Random samples (Hansen §1.5, p. 5; Hayashi §2.1, p. 95)

The one notion of an i.i.d. sample used by every later project of the library. A random sample
is an infinite sequence `X : ℕ → Ω → E` of measurable random elements on one probability space
which are mutually independent (`iIndepFun`) and identically distributed (`IdentDistrib` with
`X 0`). This is exactly the hypothesis shape of Mathlib's strong law (`strong_law_ae`) and
central limit theorem; a sample of size `n` is the prefix `X 0, …, X (n - 1)`, so Hansen's
indices `i = 1, …, n` are shifted by one.

* `IsSampleFrom`: Hansen's Definition 1.1 (identically distributed with law `F`).
* `RandomSample`: Hansen's Definition 1.2 (mutually independent and identically distributed),
  with `RandomSample.isSampleFrom` and the pairwise independence used by the strong law.
* `RandomSample.comp`: measurable functions of a random sample form a random sample (used for
  `h(Yᵢ)` in Hansen Theorem 6.2 and for the products `XᵢXᵢ'` of sample second moments).
* `randomSample_coord`: non-vacuity: for every probability law `μ` the coordinate process on
  the infinite product `Measure.infinitePi (fun _ ↦ μ)` is a random sample from `μ`, so every
  law (Gaussian, bounded, …) has a random sample.
* `sampleMean`: the sample mean `n⁻¹ ∑_{i<n} Xᵢ` in a real normed space.
-/

universe u

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Finset

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- **Definition 1.1** (Hansen, p. 5). The variables `Xᵢ` are a *sample from the distribution
`F`* if they are identically distributed with distribution `F`. -/
def IsSampleFrom (P : Measure Ω) (X : ℕ → Ω → E) (F : Measure E) : Prop :=
  ∀ i, HasLaw (X i) F P

/-- **Definition 1.2** (Hansen, p. 5; Hayashi, p. 95, "i.i.d."). The variables `Xᵢ` are a
*random sample* if they are measurable, mutually independent and identically distributed. -/
structure RandomSample (P : Measure Ω) (X : ℕ → Ω → E) : Prop where
  /-- Each observation is a measurable random element. -/
  measurable : ∀ i, Measurable (X i)
  /-- The observations are mutually independent. -/
  indep : iIndepFun X P
  /-- The observations are identically distributed. -/
  identDistrib : ∀ i, IdentDistrib (X i) (X 0) P P

/-- Hansen, Definition 1.2, p. 5: a random sample is a sample from the law of its first
observation (Definition 1.1). -/
theorem RandomSample.isSampleFrom {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) :
    IsSampleFrom P X (P.map (X 0)) := fun i =>
  ⟨(hX.measurable i).aemeasurable, (hX.identDistrib i).map_eq⟩

/-- Hansen, Definition 1.2, p. 5: the observations of a random sample are pairwise independent
(the hypothesis of Mathlib's strong law). -/
theorem RandomSample.pairwise_indep {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) :
    Pairwise (fun i j => X i ⟂ᵢ[P] X j) := fun _ _ hij => hX.indep.indepFun hij

/-- Hansen, §6.3, p. 157: measurable transformations `h(Xᵢ)` of a random sample form a random
sample. -/
theorem RandomSample.comp {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) {f : E → F}
    (hf : Measurable f) : RandomSample P (fun i ω => f (X i ω)) where
  measurable i := hf.comp (hX.measurable i)
  indep := hX.indep.comp (fun _ => f) fun _ => hf
  identDistrib i := (hX.identDistrib i).comp hf

/-- Hansen, Definition 1.2, p. 5: every observation of a random sample has the law of the
first. -/
theorem RandomSample.map_eq {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) (i : ℕ) :
    P.map (X i) = P.map (X 0) :=
  (hX.identDistrib i).map_eq

/-- Hansen, Definitions 1.1–1.2, p. 5 (non-vacuity): for any probability law `μ`, the coordinate
process `ω ↦ ω i` on the infinite product `∏ μ` is a random sample from `μ`. -/
theorem randomSample_coord (μ : Measure E) [IsProbabilityMeasure μ] :
    RandomSample (Measure.infinitePi fun _ : ℕ => μ) (fun i ω => ω i) ∧
      IsSampleFrom (Measure.infinitePi fun _ : ℕ => μ) (fun i ω => ω i) μ := by
  have hlaw : ∀ i, HasLaw (fun ω : ℕ → E => ω i) μ (Measure.infinitePi fun _ : ℕ => μ) :=
    fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  refine ⟨⟨fun i => measurable_pi_apply i, ?_, fun i => ?_⟩, hlaw⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (x : E) => x)
      fun _ => measurable_id
  · exact ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩

/-- Hansen, Definition 1.2, p. 5: every probability law has a random sample. -/
theorem randomSample_exists {G : Type u} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → G),
      IsProbabilityMeasure P ∧ RandomSample P X ∧ IsSampleFrom P X μ :=
  ⟨ℕ → G, inferInstance, Measure.infinitePi fun _ : ℕ => μ, fun i ω => ω i, inferInstance,
    randomSample_coord μ⟩

/-- Hansen, §6.3, p. 157: the sample mean `n⁻¹ ∑_{i<n} Xᵢ` (the observations `X 0, …, X (n-1)`
are Hansen's `Y₁, …, Yₙ`). -/
noncomputable def sampleMean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (X : ℕ → Ω → G) (n : ℕ) (ω : Ω) : G :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω

/-- Hansen, §6.3, p. 157: the sample mean of a random sample is a measurable random element. -/
theorem randomSample_measurable_sampleMean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {X : ℕ → Ω → G}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (sampleMean X n) :=
  (Finset.measurable_fun_sum _ fun i _ => hX i).const_smul _

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Modes of convergence (Hansen §6.2, p. 156; Hayashi §2.1, pp. 89–92, 95–97)

Convergence in probability is Mathlib's `TendstoInMeasure` and convergence in distribution is
`TendstoInDistribution` (weak convergence of the laws). This module connects them to the books'
definitions and proves the relations among the modes, for random vectors in
`EuclideanSpace ℝ ι` and random matrices in `Matrix ι κ ℝ`.

* Hansen Definition 6.1 (`P[‖Zₙ − Z‖ ≤ δ] → 1`) and Hayashi (2.1.1) (`P(|zₙ − α| > ε) → 0`):
  `modes_tendstoInMeasure_iff_prob_le`, `modes_tendstoInMeasure_iff_gt`; (2.1.5a)
  `modes_tendstoInMeasure_iff_sub`.
* Vectors and matrices converge in probability iff every coordinate does (Hansen p. 156,
  Hayashi (2.1.2)): `modes_tendstoInMeasure_pi_iff`, `modes_tendstoInMeasure_euclidean_iff`,
  `modes_tendstoInMeasure_matrix_iff`; likewise almost surely: `modes_ae_tendsto_euclidean_iff`.
* Lipschitz images preserve convergence in probability: `modes_tendstoInMeasure_comp_lipschitz`.
* Hayashi Lemma 2.2: (a) mean square ⇒ probability (`lemma_2_2_a`, and Lʳ ⇒ probability,
  `modes_tendstoInMeasure_of_eLpNorm`), (b) almost surely ⇒ probability (`lemma_2_2_b`), (c) in
  distribution to a constant ⇔ in probability (`lemma_2_2_c`); probability ⇒ distribution
  (`modes_tendstoInDistribution_of_tendstoInMeasure`).
* Hayashi Review Question 2.1.1 (`modes_tendstoInMeasure_of_tendsto_const`) and 2.1.2: mean-square
  convergence of a vector is `E‖zₙ − z‖² → 0` (`modes_tendstoMS_iff_norm_sq`) and convergence in
  probability is `P(‖zₙ − α‖² > ε) → 0` (`modes_tendstoInMeasure_iff_norm_sq_gt`).
* Hayashi's Chebychev weak law (p. 95) and Analytical Exercise 2: `E zₙ → μ` and `Var zₙ → 0`
  give mean-square convergence (`modes_mean_sq_eq_variance_add`, `modes_chebychev_wlln`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Hayashi, (2.1.1), p. 89: convergence in probability with the strict inequality
`P(dist(zₙ, z) > ε) → 0` for every `ε > 0`. -/
theorem modes_tendstoInMeasure_iff_gt {E : Type*} [PseudoMetricSpace E] {P : Measure Ω}
    {Z : ℕ → Ω → E} {Z' : Ω → E} :
    TendstoInMeasure P Z atTop Z' ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P {ω | ε < dist (Z n ω) (Z' ω)}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω (hω : ε < dist (Z n ω) (Z' ω)) =>
        (le_of_lt hω : ε ≤ dist (Z n ω) (Z' ω))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by positivity))
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    exact lt_of_lt_of_le (by linarith) (show ε ≤ dist (Z n ω) (Z' ω) from hω)

/-- **Definition 6.1** (Hansen, p. 156). For measurable random elements of a second countable
metric space, `Zₙ →p Z` iff `P[dist(Zₙ, Z) ≤ δ] → 1` for every `δ > 0`. -/
theorem modes_tendstoInMeasure_iff_prob_le {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {Z' : Ω → E} (hZ : ∀ n, AEMeasurable (Z n) P) (hZ' : AEMeasurable Z' P) :
    TendstoInMeasure P Z atTop Z' ↔
      ∀ δ, 0 < δ → Tendsto (fun n => P {ω | dist (Z n ω) (Z' ω) ≤ δ}) atTop (𝓝 1) := by
  have hm : ∀ n δ, NullMeasurableSet {ω | δ < dist (Z n ω) (Z' ω)} P := fun n δ =>
    ((hZ n).prodMk hZ').nullMeasurable (measurableSet_lt measurable_const measurable_dist)
  have hc : ∀ n δ, P {ω | dist (Z n ω) (Z' ω) ≤ δ} = 1 - P {ω | δ < dist (Z n ω) (Z' ω)} := by
    intro n δ
    rw [← prob_compl_eq_one_sub₀ (hm n δ)]
    congr 1
    ext ω
    simp
  rw [modes_tendstoInMeasure_iff_gt]
  refine ⟨fun h δ hδ => ?_, fun h ε hε => ?_⟩
  · simp_rw [hc]
    simpa using (ENNReal.Tendsto.sub tendsto_const_nhds (h δ hδ) (Or.inl ENNReal.one_ne_top))
  · have h1 := ENNReal.Tendsto.sub tendsto_const_nhds (h ε hε) (Or.inl ENNReal.one_ne_top)
    simp_rw [hc] at h1
    have he : ∀ n, 1 - (1 - P {ω | ε < dist (Z n ω) (Z' ω)}) = P {ω | ε < dist (Z n ω) (Z' ω)} :=
      fun n => ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    simpa only [he, tsub_self] using h1

/-- Hayashi, (2.1.5a), p. 90: `zₙ →p z` is the same as `zₙ − z →p 0`. -/
theorem modes_tendstoInMeasure_iff_sub {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω}
    {Z : ℕ → Ω → E} {Z' : Ω → E} :
    TendstoInMeasure P Z atTop Z' ↔ TendstoInMeasure P (fun n ω => Z n ω - Z' ω) atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero]

/-- Lipschitz images preserve convergence in probability. -/
theorem modes_tendstoInMeasure_comp_lipschitz {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F]
    {P : Measure Ω} {Z : ℕ → Ω → E} {Z' : Ω → E} {f : E → F} {K : NNReal}
    (hf : LipschitzWith K f) (h : TendstoInMeasure P Z atTop Z') :
    TendstoInMeasure P (fun n ω => f (Z n ω)) atTop (fun ω => f (Z' ω)) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  have hK : (0 : ℝ) < K + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / (K + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  have h1 : dist (f (Z n ω)) (f (Z' ω)) ≤ K * dist (Z n ω) (Z' ω) := hf.dist_le_mul _ _
  have h2 : (K : ℝ) * dist (Z n ω) (Z' ω) ≤ (K + 1) * dist (Z n ω) (Z' ω) :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  change ε / (K + 1) ≤ dist (Z n ω) (Z' ω)
  rw [div_le_iff₀ hK, mul_comm]
  exact le_trans (show ε ≤ dist (f (Z n ω)) (f (Z' ω)) from hω) (h1.trans h2)

/-- Hansen, p. 156, and Hayashi, (2.1.2), p. 89: a random element of a finite product converges
in probability iff every coordinate does (the limit may be random). -/
theorem modes_tendstoInMeasure_pi_iff {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, PseudoMetricSpace (β i)] {P : Measure Ω} {Z : ℕ → Ω → ∀ i, β i} {Z' : Ω → ∀ i, β i} :
    TendstoInMeasure P Z atTop Z' ↔
      ∀ i, TendstoInMeasure P (fun n ω => Z n ω i) atTop (fun ω => Z' ω i) := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => le_trans hω (dist_le_pi_dist _ _ i)
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hi := fun i => tendstoInMeasure_iff_dist.1 (h i) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ i, P {ω | ε ≤ dist (Z n ω i) (Z' ω i)}) ?_ (fun _ => zero_le)
      fun n => ?_
    · simpa using tendsto_finsetSum Finset.univ fun i _ => hi i
    · refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
      simp only [Set.mem_iUnion]
      by_contra hn
      push Not at hn
      exact absurd (show ε ≤ dist (Z n ω) (Z' ω) from hω)
        (not_le.2 ((dist_pi_lt_iff hε).2 fun i => not_le.1 (hn i)))

/-- Hansen, p. 156, and Hayashi, (2.1.2), p. 89: a random vector of `ℝ^ι` (Euclidean norm)
converges in probability iff each element converges in probability to its limit. -/
theorem modes_tendstoInMeasure_euclidean_iff {ι : Type*} [Fintype ι] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι} :
    TendstoInMeasure P Z atTop Z' ↔
      ∀ i, TendstoInMeasure P (fun n ω => Z n ω i) atTop (fun ω => Z' ω i) := by
  rw [← modes_tendstoInMeasure_pi_iff (β := fun _ : ι => ℝ)]
  refine ⟨fun h => modes_tendstoInMeasure_comp_lipschitz (PiLp.lipschitzWith_ofLp 2 _) h,
    fun h => ?_⟩
  have := modes_tendstoInMeasure_comp_lipschitz
    ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.lipschitzWith) h
  simpa using this

/-- Hayashi, p. 89: a random matrix converges in probability iff each element does ("viewing a
matrix as a vector whose elements have been rearranged"); the matrix is viewed in the product
(max-entry) metric of `ι → κ → ℝ`. -/
theorem modes_tendstoInMeasure_matrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A' : Ω → Matrix ι κ ℝ} :
    TendstoInMeasure P (fun n ω => (Matrix.of.symm (A n ω) : ι → κ → ℝ)) atTop
        (fun ω => Matrix.of.symm (A' ω)) ↔
      ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun ω => A' ω i j) := by
  rw [modes_tendstoInMeasure_pi_iff]
  refine forall_congr' fun i => ?_
  rw [modes_tendstoInMeasure_pi_iff]
  rfl

/-- Hayashi, p. 89: almost sure convergence of a random vector is element-by-element. -/
theorem modes_ae_tendsto_euclidean_iff {ι : Type*} [Finite ι] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι} :
    (∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω))) ↔
      ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω i) atTop (𝓝 (Z' ω i)) := by
  have := Fintype.ofFinite ι
  rw [← ae_all_iff]
  refine Filter.eventually_congr (Eventually.of_forall fun ω => ?_)
  rw [← tendsto_pi_nhds]
  constructor
  · intro h
    exact ((PiLp.continuous_ofLp 2 _).tendsto _).comp h
  · intro h
    have := ((EuclideanSpace.equiv ι ℝ).symm.continuous.tendsto _).comp h
    simpa [Function.comp_def] using this

/-- Hayashi, **Lemma 2.2 (b)** (p. 92): almost sure convergence implies convergence in
probability. -/
theorem lemma_2_2_b {E : Type*} [MetricSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → E} {Z' : Ω → E} (hZ : ∀ n, AEStronglyMeasurable (Z n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω))) :
    TendstoInMeasure P Z atTop Z' :=
  tendstoInMeasure_of_tendsto_ae hZ h

/-- Hayashi, Lemma 2.2, and Hansen, §6.2: convergence in `Lʳ` (`E‖Zₙ − Z‖ʳ → 0`, `r > 0`)
implies convergence in probability. -/
theorem modes_tendstoInMeasure_of_eLpNorm {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    {Z : ℕ → Ω → E} {Z' : Ω → E} {r : ℝ≥0∞} (hr : r ≠ 0)
    (h : Tendsto (fun n => eLpNorm (Z n - Z') r P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop Z' :=
  tendstoInMeasure_of_tendsto_eLpNorm hr h

/-- Hayashi, **Lemma 2.2 (a)** (p. 91): convergence in mean square (`E‖zₙ − z‖² → 0`, with the
squared distances integrable) implies convergence in probability. -/
theorem lemma_2_2_a {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → E} {Z' : Ω → E} (hint : ∀ n, Integrable (fun ω => ‖Z n ω - Z' ω‖ ^ 2) P)
    (h : Tendsto (fun n => ∫ ω, ‖Z n ω - Z' ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop Z' := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => (∫ ω, ‖Z n ω - Z' ω‖ ^ 2 ∂P) / ε ^ 2) (by simpa using h.div_const (ε ^ 2))
    (fun _ => measureReal_nonneg) fun n => ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (hint n) (ε ^ 2)
  rw [le_div_iff₀ hε2, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) hε2.le) hm
  exact pow_le_pow_left₀ hε.le hω 2

/-- Hayashi, (2.1.4), p. 90: mean-square convergence of a random vector, element by element:
`E[(zₙₖ − zₖ)²] → 0` for every `k`. -/
def TendstoMS {ι : Type*} (P : Measure Ω) (Z : ℕ → Ω → EuclideanSpace ℝ ι)
    (Z' : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ k, Tendsto (fun n => ∫ ω, (Z n ω k - Z' ω k) ^ 2 ∂P) atTop (𝓝 0)

/-- `E‖zₙ − z‖² = ∑ₖ E[(zₙₖ − zₖ)²]` for square-integrable differences. -/
theorem modes_integral_norm_sq_euclidean {ι : Type*} [Fintype ι] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : ∀ k, Integrable (fun ω => Y ω k ^ 2) P) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂P = ∑ k, ∫ ω, Y ω k ^ 2 ∂P := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact integral_finsetSum _ fun k _ => hY k

/-- Hayashi, **Review Question 2.1.2** (p. 96), first part: element-by-element mean-square
convergence of a random vector is equivalent to `E[(zₙ − z)'(zₙ − z)] → 0`. -/
theorem modes_tendstoMS_iff_norm_sq {ι : Type*} [Fintype ι] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι}
    (hint : ∀ n k, Integrable (fun ω => (Z n ω k - Z' ω k) ^ 2) P) :
    TendstoMS P Z Z' ↔ Tendsto (fun n => ∫ ω, ‖Z n ω - Z' ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have he : ∀ n, ∫ ω, ‖Z n ω - Z' ω‖ ^ 2 ∂P = ∑ k, ∫ ω, (Z n ω k - Z' ω k) ^ 2 ∂P := by
    intro n
    rw [modes_integral_norm_sq_euclidean (Y := fun ω => Z n ω - Z' ω)
      fun k => by simpa using hint n k]
    simp
  simp_rw [he]
  refine ⟨fun h => by simpa using tendsto_finsetSum Finset.univ fun k _ => h k, fun h k => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => integral_nonneg fun ω => sq_nonneg _) fun n => ?_
  exact Finset.single_le_sum (f := fun k => ∫ ω, (Z n ω k - Z' ω k) ^ 2 ∂P)
    (fun k _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ k)

/-- Hayashi, **Review Question 2.1.2** (p. 97), second part: `zₙ →p α` iff
`P((zₙ − α)'(zₙ − α) > ε) → 0` for every `ε > 0`. -/
theorem modes_tendstoInMeasure_iff_norm_sq_gt {ι : Type*} [Fintype ι] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ ι} {α : EuclideanSpace ℝ ι} :
    TendstoInMeasure P Z atTop (fun _ => α) ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P {ω | ε < ‖Z n ω - α‖ ^ 2}) atTop (𝓝 0) := by
  rw [modes_tendstoInMeasure_iff_gt]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · refine (h (Real.sqrt ε) (Real.sqrt_pos.2 hε)).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, dist_eq_norm]
    constructor
    · intro h1
      nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
    · intro h1
      rw [← Real.sqrt_sq (norm_nonneg (Z n ω - α))]
      exact Real.sqrt_lt_sqrt hε.le h1
  · refine (h (ε ^ 2) (by positivity)).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, dist_eq_norm]
    exact (pow_lt_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero)

/-- Hayashi, **Review Question 2.1.1** (p. 96): a convergent sequence of real numbers (vectors),
viewed as degenerate random variables, converges in probability to its limit. -/
theorem modes_tendstoInMeasure_of_tendsto_const {E : Type*} [PseudoMetricSpace E] {P : Measure Ω}
    {a : ℕ → E} {α : E} (h : Tendsto a atTop (𝓝 α)) :
    TendstoInMeasure P (fun n _ => a n) atTop (fun _ => α) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Metric.tendsto_atTop.1 h ε hε |> fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, hN⟩]
    with n hn
  refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
  exact absurd (show ε ≤ dist (a n) α from hω) (not_le.2 hn)

/-- Hayashi, p. 90 (and Lemma 2.2): convergence in probability implies convergence in
distribution. -/
theorem modes_tendstoInDistribution_of_tendstoInMeasure {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {Z' : Ω → E} (h : TendstoInMeasure P Z atTop Z')
    (hZ : ∀ n, AEMeasurable (Z n) P) :
    TendstoInDistribution Z atTop Z' (fun _ => P) P :=
  h.tendstoInDistribution hZ

/-- Hayashi, **Lemma 2.2 (c)** (p. 92), forward direction: convergence in distribution to a
constant implies convergence in probability (portmanteau on the closed set
`{x | ε ≤ dist(x, α)}`). The limit may live on any probability space. -/
theorem modes_tendstoInMeasure_of_tendstoInDistribution_const {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → E} {α : E}
    (h : TendstoInDistribution Z atTop (fun _ => α) (fun _ => P) P') :
    TendstoInMeasure P Z atTop (fun _ => α) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set F : Set E := {x | ε ≤ dist x α} with hF
  have hFc : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hFc
  simp only [ProbabilityMeasure.coe_mk] at hport
  have h0 : (P'.map fun _ => α) F = 0 := by
    rw [Measure.map_const, Measure.smul_apply, Measure.dirac_apply' _ hFc.measurableSet]
    simp [hF, Set.indicator, not_le.2 hε]
  rw [h0] at hport
  have hlim : Tendsto (fun n => (P.map (Z n)) F) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le hport
  refine hlim.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hFc.measurableSet]
  rfl

/-- Hayashi, **Lemma 2.2 (c)** (p. 92): if the limit is a constant, convergence in distribution
is the same as convergence in probability (for measurable random elements of a separable
metric space; the constant limit may be placed on any probability space). -/
theorem lemma_2_2_c {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} {α : E} (hZ : ∀ n, AEMeasurable (Z n) P) :
    TendstoInDistribution Z atTop (fun _ => α) (fun _ => P) P' ↔
      TendstoInMeasure P Z atTop (fun _ => α) := by
  refine ⟨modes_tendstoInMeasure_of_tendstoInDistribution_const, fun h => ?_⟩
  have h2 := modes_tendstoInDistribution_of_tendstoInMeasure h hZ
  refine ⟨hZ, aemeasurable_const, ?_⟩
  convert h2.tendsto using 3
  simp [Measure.map_const]

/-- Hayashi, Analytical Exercise 2 (p. 168, the hint): for a square-integrable `z` and a
constant `μ`, `E[(z − μ)²] = Var(z) + (E z − μ)²`. -/
theorem modes_mean_sq_eq_variance_add {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (μ : ℝ) :
    ∫ ω, (Y ω - μ) ^ 2 ∂P = Var[Y; P] + (∫ ω, Y ω ∂P - μ) ^ 2 := by
  have h1 : MemLp (fun ω => Y ω - μ) 2 P := hY.sub (memLp_const μ)
  have h2 := variance_eq_sub h1
  rw [variance_sub_const hY.aestronglyMeasurable] at h2
  have h3 : ∫ ω, (Y ω - μ) ∂P = ∫ ω, Y ω ∂P - μ := by
    rw [integral_sub (hY.integrable one_le_two) (integrable_const μ)]
    simp
  rw [h3] at h2
  simp only [Pi.pow_apply] at h2
  linarith

/-- Hayashi, **Chebychev's weak LLN** (p. 95) and Analytical Exercise 2 (p. 168): if
`E zₙ → μ` and `Var zₙ → 0` then `zₙ →m.s. μ`, hence `zₙ →p μ`. Stated for any sequence of
square-integrable random variables (in particular sample means `z̄ₙ`). -/
theorem modes_chebychev_wlln {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {μ : ℝ}
    (hY : ∀ n, MemLp (Y n) 2 P) (hmean : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 μ))
    (hvar : Tendsto (fun n => Var[Y n; P]) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (Y n ω - μ) ^ 2 ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P Y atTop (fun _ => μ) := by
  have hms : Tendsto (fun n => ∫ ω, (Y n ω - μ) ^ 2 ∂P) atTop (𝓝 0) := by
    simp_rw [fun n => modes_mean_sq_eq_variance_add (hY n) μ]
    have hb : Tendsto (fun n => (∫ ω, Y n ω ∂P - μ) ^ 2) atTop (𝓝 0) := by
      simpa using ((hmean.sub_const μ).pow 2)
    simpa using hvar.add hb
  refine ⟨hms, lemma_2_2_a (fun n => ?_) ?_⟩
  · simpa [Real.norm_eq_abs, sq_abs] using ((hY n).sub (memLp_const μ)).integrable_sq
  · simpa [Real.norm_eq_abs, sq_abs] using hms

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Laws of large numbers (Hansen §6.3, p. 157; Hayashi §2.1, pp. 95–96)

From Mathlib's strong law `strong_law_ae` (Etemadi's proof, for Banach-space-valued
observations with a finite first moment) for the `RandomSample` structure.

* `lln_slln`: Kolmogorov's second strong law (Hayashi p. 95), for random vectors (Hayashi p. 96,
  "element by element") and in any real Banach space: `Ȳₙ → E Y` almost surely.
* `theorem_6_1`: Hansen's weak law (vector, `E‖Y‖ < ∞`): `Ȳₙ →p E Y`.
* `theorem_6_2`: the weak and strong laws for `h(Yᵢ)`, `h` measurable with `E‖h(Y)‖ < ∞`.
* `lln_Lp`: the `Lʳ` law, `E‖Ȳₙ − E Y‖ʳ → 0` when `E‖Y‖ʳ < ∞`, `1 ≤ r < ∞` (Mathlib
  `strong_law_Lp`).
* `IsConsistent`: Hansen Definition 6.3 and Hayashi p. 94 (`θ̂ₙ →p θ`).
* `sampleMeanMat`, `lln_matrix`: matrix sample means `n⁻¹ ∑ M(Xᵢ) → E M(X)` element by element,
  a.s. and in probability; `lln_second_moment`: the sample second-moment matrix
  `n⁻¹ ∑ XᵢXᵢ' → E[XX']` under `E‖X‖² < ∞` (the `Q̂_XX → Q_XX` step of Hansen Thm 7.1 and
  Hayashi Prop 2.1), and `lln_cross_moment` for `n⁻¹ ∑ XᵢYᵢ'`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Hayashi, **Kolmogorov's second strong law of large numbers** (p. 95), for random elements of
any real Banach space (so for random vectors, "element by element", p. 96): if `Yᵢ` is a random
sample with `E‖Y‖ < ∞` then `Ȳₙ → E Y` almost surely. -/
theorem lln_slln {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y)
    (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean Y n ω) atTop (𝓝 (∫ ω, Y 0 ω ∂P)) :=
  strong_law_ae Y hint hY.pairwise_indep hY.identDistrib

omit [CompleteSpace E] in
/-- The sample mean of a random sample is a.e. strongly measurable. -/
theorem lln_aestronglyMeasurable_sampleMean [SecondCountableTopology E] {P : Measure Ω}
    {Y : ℕ → Ω → E} (hY : RandomSample P Y) (n : ℕ) :
    AEStronglyMeasurable (sampleMean Y n) P :=
  (randomSample_measurable_sampleMean hY.measurable n).aestronglyMeasurable

/-- **Theorem 6.1** (Hansen, p. 157), the weak law of large numbers: if `Yᵢ ∈ ℝᵏ` (here: any
separable real Banach space) are i.i.d. with `E‖Y‖ < ∞`, then `Ȳₙ →p E Y`. -/
theorem theorem_6_1 [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    TendstoInMeasure P (sampleMean Y) atTop (fun _ => ∫ ω, Y 0 ω ∂P) :=
  tendstoInMeasure_of_tendsto_ae (lln_aestronglyMeasurable_sampleMean hY) (lln_slln hY hint)

/-- **Theorem 6.2** (Hansen, p. 157): if `Yᵢ` are i.i.d., `h` is measurable and
`E‖h(Y)‖ < ∞`, then `μ̂ = n⁻¹ ∑ h(Yᵢ) →p μ = E h(Y)`, and also almost surely. -/
theorem theorem_6_2 {F : Type*} [MeasurableSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → F}
    (hY : RandomSample P Y) {h : F → G} (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y 0 ω)) P) :
    TendstoInMeasure P (sampleMean fun i ω => h (Y i ω)) atTop
        (fun _ => ∫ ω, h (Y 0 ω) ∂P) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun i ω => h (Y i ω)) n ω) atTop
        (𝓝 (∫ ω, h (Y 0 ω) ∂P)) :=
  ⟨theorem_6_1 (hY.comp hh) hint, lln_slln (hY.comp hh) hint⟩

/-- Hansen, §6.3: the `Lʳ` law of large numbers, `E‖Ȳₙ − E Y‖ʳ → 0` for a random sample with
`E‖Y‖ʳ < ∞`, `1 ≤ r < ∞` (Mathlib `strong_law_Lp`). -/
theorem lln_Lp {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : RandomSample P Y) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞) (hL : MemLp (Y 0) r P) :
    Tendsto (fun n => eLpNorm (fun ω => sampleMean Y n ω - ∫ ω, Y 0 ω ∂P) r P) atTop (𝓝 0) :=
  strong_law_Lp hr hr' Y hL hY.pairwise_indep hY.identDistrib

/-- **Definition 6.3** (Hansen, p. 157; Hayashi, p. 94): an estimator `θ̂ₙ` of `θ` is
*consistent* if `θ̂ₙ →p θ`. -/
def IsConsistent {G : Type*} [PseudoMetricSpace G] (P : Measure Ω) (θhat : ℕ → Ω → G) (θ : G) :
    Prop :=
  TendstoInMeasure P θhat atTop (fun _ => θ)

/-- Hansen, §6.3: the sample mean `n⁻¹ ∑_{i<n} Mᵢ` of a sequence of random matrices. -/
noncomputable def sampleMeanMat {ι κ : Type*} (M : ℕ → Ω → Matrix ι κ ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι κ ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, M i ω

omit [MeasurableSpace Ω] in
/-- The `(j, k)` entry of a matrix sample mean is the sample mean of the `(j, k)` entries. -/
theorem lln_sampleMeanMat_apply {ι κ : Type*} (M : ℕ → Ω → Matrix ι κ ℝ) (n : ℕ) (ω : Ω)
    (j : ι) (k : κ) :
    sampleMeanMat M n ω j k = sampleMean (fun i ω => M i ω j k) n ω := by
  simp [sampleMeanMat, sampleMean, Matrix.sum_apply]

/-- Hansen, Theorem 6.2 for matrices (p. 157): for a random sample `Xᵢ` and a matrix-valued
`M` with measurable integrable entries, `n⁻¹ ∑ M(Xᵢ) → E M(X)` element by element, almost
surely and in probability. -/
theorem lln_matrix {F : Type*} [MeasurableSpace F] {ι κ : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → F} (hX : RandomSample P X) {M : F → Matrix ι κ ℝ}
    (hM : ∀ j k, Measurable fun x => M x j k)
    (hint : ∀ j k, Integrable (fun ω => M (X 0 ω) j k) P) (j : ι) (k : κ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat (fun i ω => M (X i ω)) n ω j k) atTop
        (𝓝 (∫ ω, M (X 0 ω) j k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat (fun i ω => M (X i ω)) n ω j k) atTop
        (fun _ => ∫ ω, M (X 0 ω) j k ∂P) := by
  have h := theorem_6_2 hX (hM j k) (hint j k)
  simp_rw [lln_sampleMeanMat_apply]
  exact ⟨h.2, h.1⟩

/-- The coordinates of a random vector with `E‖X‖² < ∞` are square integrable. -/
theorem lln_memLp_two_coord {ι : Type*} [Fintype ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (j : ι) : MemLp (fun ω => X ω j) 2 P := by
  have hc : LipschitzWith 1 fun x : EuclideanSpace ℝ ι => x j :=
    (LipschitzWith.eval j).comp (PiLp.lipschitzWith_ofLp 2 _) |>.weaken (by simp)
  exact hc.comp_memLp (by simp) hX

/-- Hansen, §7.2 (the step `Q̂_XY →p Q_XY`, Theorem 7.1) and Hayashi, Proposition 2.1: for a
random sample of pairs `(Xᵢ, Yᵢ)` with `E‖X‖² < ∞` and `E‖Y‖² < ∞`, the sample cross-moment
matrix `n⁻¹ ∑ XᵢYᵢ'` converges to `E[XY']` element by element, a.s. and in probability. -/
theorem lln_cross_moment {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ}
    (hW : RandomSample P W) (hX : MemLp (fun ω => (W 0 ω).1) 2 P)
    (hY : MemLp (fun ω => (W 0 ω).2) 2 P) (j : ι) (k : κ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun i ω => Matrix.vecMulVec ((W i ω).1 : ι → ℝ) ((W i ω).2 : κ → ℝ)) n ω j k) atTop
        (𝓝 (∫ ω, (W 0 ω).1 j * (W 0 ω).2 k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun i ω => Matrix.vecMulVec ((W i ω).1 : ι → ℝ) ((W i ω).2 : κ → ℝ)) n ω j k) atTop
        (fun _ => ∫ ω, (W 0 ω).1 j * (W 0 ω).2 k ∂P) := by
  have hM : ∀ j k, Measurable fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      Matrix.vecMulVec (x.1 : ι → ℝ) (x.2 : κ → ℝ) j k := by
    intro j k
    simp only [Matrix.vecMulVec_apply]
    exact ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_fst)).mul ((measurable_pi_apply k).comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_snd))
  have hint : ∀ j k, Integrable (fun ω => Matrix.vecMulVec ((W 0 ω).1 : ι → ℝ)
      ((W 0 ω).2 : κ → ℝ) j k) P := by
    intro j k
    simp only [Matrix.vecMulVec_apply]
    exact (lln_memLp_two_coord hX j).integrable_mul (lln_memLp_two_coord hY k)
  have h := lln_matrix hW hM hint j k
  simpa only [Matrix.vecMulVec_apply] using h

/-- Hansen, §7.2 (`Q̂_XX →p Q_XX`, Theorem 7.1) and Hayashi, Proposition 2.1 (`S_xx → Σ_xx`):
for a random sample `Xᵢ ∈ ℝ^ι` with `E‖X‖² < ∞`, the sample second-moment matrix
`n⁻¹ ∑ XᵢXᵢ'` converges to `E[XX']` element by element, almost surely and in probability. -/
theorem lln_second_moment {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : RandomSample P X) (hL : MemLp (X 0) 2 P)
    (j k : ι) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun i ω => Matrix.vecMulVec (X i ω : ι → ℝ) (X i ω : ι → ℝ)) n ω j k) atTop
        (𝓝 (∫ ω, X 0 ω j * X 0 ω k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun i ω => Matrix.vecMulVec (X i ω : ι → ℝ) (X i ω : ι → ℝ)) n ω j k) atTop
        (fun _ => ∫ ω, X 0 ω j * X 0 ω k ∂P) :=
  lln_cross_moment (W := fun i ω => (X i ω, X i ω))
    (hX.comp (f := fun x => (x, x)) (measurable_id.prodMk measurable_id)) hL hL j k

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The multivariate Lindeberg–Lévy central limit theorem (Hansen §6.4, p. 157; Hayashi §2.1,
pp. 91, 96)

For a random sample `Yᵢ ∈ ℝ^ι` with `E‖Y‖² < ∞`, `√n (Ȳₙ − μ) →d N(0, V)` with
`V = E[(Y − μ)(Y − μ)']`, which may be singular. The proof is Hayashi's (p. 96): the scalar
Lindeberg–Lévy theorem (Mathlib `tendstoInDistribution_inv_sqrt_mul_sum_sub`) for every
projection `λ'Yᵢ`, and the multivariate convergence in distribution theorem (Cramér–Wold, Mathlib
`tendstoInDistribution_iff_tendstoInDistribution_inner`). It is the Euclidean, general-index
form of Miao's `lemma_12_1_1_iid` (StructuralEstimation, for `Fin q`).

* `covMat`, `clt_covMat_quad`, `clt_covMat_posSemidef`: the covariance matrix,
  `λ'Vλ = E[(λ'(Y − μ))²]`,
  and `V ⪰ 0`.
* `clt_multivariate_conv_dist`: Hayashi's multivariate convergence in distribution theorem (p. 91).
* `theorem_6_3`: Hansen Theorem 6.3 (= Hayashi's vector Lindeberg–Lévy CLT, p. 96), with the
  limit `id` on `(ℝ^ι, N(0, V))`; `theorem_6_3_hasLaw`: any limit variable with law `N(0, V)`.
* `clt_tendstoInDistribution_congr_law`: convergence in distribution depends on the limit only
  through its law.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {ι : Type*} [Fintype ι]

/-- Hansen, §6.4, p. 157: the covariance matrix `V = E[(Y − μ)(Y − μ)']` of a random vector,
`μ = E Y` (computed element by element). -/
noncomputable def covMat (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k => ∫ ω, (Y ω j - ∫ ω', Y ω' j ∂P) * (Y ω k - ∫ ω', Y ω' k ∂P) ∂P

/-- The coordinates of the mean of an integrable random vector are the means of its
coordinates. -/
theorem clt_integral_euclidean_apply {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : Integrable Y P) (j : ι) : (∫ ω, Y ω ∂P) j = ∫ ω, Y ω j ∂P := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hY
  simpa using h.symm

/-- Hansen, §6.4, p. 157: `λ'Vλ = E[(λ'(Y − μ))²]` for a square-integrable random vector. -/
theorem clt_covMat_quad {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ ι}
    (hL : MemLp Y 2 P)
    (t : ι → ℝ) :
    t ⬝ᵥ (covMat P Y).mulVec t =
      ∫ ω, (∑ j, t j * (Y ω j - ∫ ω', Y ω' j ∂P)) ^ 2 ∂P := by
  set u : Ω → ι → ℝ := fun ω j => Y ω j - ∫ ω', Y ω' j ∂P with hu
  have hL2 : ∀ j, MemLp (fun ω => u ω j) 2 P := fun j =>
    (lln_memLp_two_coord hL j).sub (memLp_const _)
  have hint : ∀ i j, Integrable (fun ω => u ω i * u ω j) P := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have hsq : (fun ω => (∑ i, t i * u ω i) ^ 2) =
      fun ω => ∑ i, ∑ j, t i * t j * (u ω i * u ω j) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change t ⬝ᵥ (covMat P Y).mulVec t = ∫ ω, (∑ i, t i * u ω i) ^ 2 ∂P
  rw [hsq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, covMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- Hansen, §6.4, p. 157: the covariance matrix of a square-integrable random vector is
positive semidefinite (it may be singular, as Hansen remarks after Theorem 6.3). -/
theorem clt_covMat_posSemidef {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ ι}
    (hL : MemLp Y 2 P) :
    (covMat P Y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [covMat, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  · rw [star_trivial, clt_covMat_quad hL]
    exact integral_nonneg fun ω => sq_nonneg _

/-- Convergence in distribution depends on the limit variable only through its law. -/
theorem clt_tendstoInDistribution_congr_law {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    {ν : Measure E} [IsProbabilityMeasure ν] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → E} (h : TendstoInDistribution X atTop id (fun _ => P) ν) (hZ : HasLaw Z ν P') :
    TendstoInDistribution X atTop Z (fun _ => P) P' := by
  refine ⟨h.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have he : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) = ⟨ν.map id, inferInstance⟩ :=
    Subtype.ext (show P'.map Z = ν.map id by rw [hZ.map_eq, Measure.map_id])
  rw [he]
  exact h.tendsto

/-- Hayashi, **Multivariate Convergence in Distribution Theorem** (p. 91, citing Rao):
`zₙ →d z` iff `λ'zₙ →d λ'z` for every `λ ∈ ℝ^K` (Mathlib's Cramér–Wold theorem). -/
theorem clt_multivariate_conv_dist {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω' → EuclideanSpace ℝ ι}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hZ' : AEMeasurable Z' P') :
    TendstoInDistribution Z atTop Z' (fun _ => P) P' ↔
      ∀ t : EuclideanSpace ℝ ι, TendstoInDistribution (fun n ω => inner ℝ t (Z n ω)) atTop
        (fun ω => inner ℝ t (Z' ω)) (fun _ => P) P' := by
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner hZ' hZ]
  simp_rw [real_inner_comm]

/-- `√n · n⁻¹ = (√n)⁻¹`. -/
theorem clt_sqrt_mul_inv (x : ℝ) : Real.sqrt x * x⁻¹ = (Real.sqrt x)⁻¹ := by
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero'.2 h]
  · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [show x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt h.le], ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- **Theorem 6.3** (Hansen, p. 157), the multivariate Lindeberg–Lévy central limit theorem,
and Hayashi's vector **Lindeberg–Lévy CLT** (p. 96): if `Yᵢ ∈ ℝ^ι` are i.i.d. with
`E‖Y‖² < ∞`, then `√n (Ȳₙ − μ) →d N(0, V)` with `μ = E Y` and `V = E[(Y − μ)(Y − μ)']`; `V`
is only required to be finite (it may be singular). -/
theorem theorem_6_3 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop id
      (fun _ => P) (multivariateGaussian 0 (covMat P (Y 0))) := by
  set S := covMat P (Y 0) with hSdef
  have hS : S.PosSemidef := clt_covMat_posSemidef hL
  have hint0 : Integrable (Y 0) P := hL.integrable one_le_two
  set m : EuclideanSpace ℝ ι := ∫ ω', Y 0 ω' ∂P with hm
  have hmj : ∀ j, m j = ∫ ω', Y 0 ω' j ∂P := fun j => clt_integral_euclidean_apply hint0 j
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - m)) P := fun n =>
    (((randomSample_measurable_sampleMean hY.measurable n).sub_const m).const_smul
      (Real.sqrt (n : ℝ))).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  set f : EuclideanSpace ℝ ι → ℝ := fun y => ∑ j, t j * (y j - m j) with hfdef
  have hfm : Measurable f := by
    refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_
    exact ((measurable_pi_apply j).comp (PiLp.continuous_ofLp 2 _).measurable).sub_const _
  set X : ℕ → Ω → ℝ := fun s ω => f (Y s ω) with hXdef
  have hX0L2 : MemLp (X 0) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun j ω => t j * (Y 0 ω j - m j)) fun j _ =>
        ((lln_memLp_two_coord hL j).sub (memLp_const _)).const_mul _
    convert this using 1
    funext ω
    simp [hXdef, hfdef]
  have hX0mean : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [hXdef, hfdef]
    have hcj : ∀ j, Integrable (fun ω => Y 0 ω j - m j) P := fun j =>
      ((lln_memLp_two_coord hL j).integrable one_le_two).sub (integrable_const _)
    rw [integral_finsetSum _ fun j _ => (hcj j).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub ((lln_memLp_two_coord hL j).integrable one_le_two)
      (integrable_const _), hmj]
    simp
  have hvar : Var[X 0; P] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [variance_of_integral_eq_zero (X := X 0) (hfm.comp (hY.measurable 0)).aemeasurable
      hX0mean, hSdef, clt_covMat_quad hL]
    simp only [hXdef, hfdef, hmj]
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 Var[X 0; P].toNNReal) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
    have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
    have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
      funext z
      rw [innerSL_apply_apply]
    have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
      have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hc
      rw [hfun', ← hc]
    rw [hm0, hv0, ← hvar, hfun] at hL'
    exact hL'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw hX0L2
    (hY.indep.comp (fun _ => f) fun _ => hfm) fun s => (hY.identDistrib s).comp hfm
  rw [hX0mean] at hclt
  have heq : (fun (n : ℕ) ω => inner ℝ (Real.sqrt (n : ℝ) • (sampleMean Y n ω - m)) t) =
      fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * (∑ s ∈ Finset.range n, X s ω - n * 0) := by
    funext n ω
    rw [mul_zero, sub_zero, ← clt_sqrt_mul_inv]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hsm : sampleMean Y n ω - m = (n : ℝ)⁻¹ • ∑ s ∈ Finset.range n, (Y s ω - m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, sampleMean,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [hsm, inner_smul_left, inner_smul_left, sum_inner, mul_assoc]
    simp only [RCLike.conj_to_real, hXdef, hfdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.sub_apply, Finset.mul_sum]
  rw [heq]
  exact hclt

/-- **Theorem 6.3** (Hansen, p. 157) with any limit variable `ξ ~ N(0, V)` on any probability
space: `√n (Ȳₙ − μ) →d ξ`. -/
theorem theorem_6_3_hasLaw [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : Ω' → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (covMat P (Y 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop ξ
      (fun _ => P) P' :=
  clt_tendstoInDistribution_congr_law (theorem_6_3 hY hL) hξ

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Continuous mapping theorems (Hansen §6.5, p. 158; Hayashi §2.1, p. 92)

* `theorem_6_6` (= Hayashi Lemma 2.3(a), `lemma_2_3_a`): if `Zₙ →p c` and `g` is continuous at
  `c` then `g(Zₙ) →p g(c)`; only continuity at the point is assumed. This is Miao's
  `gm_tendstoInMeasure_comp` (StructuralEstimation), restated.
* Hayashi's arithmetic consequences (p. 92): sums, products, quotients
  (`cmt_plim_add`, `cmt_plim_mul`, `cmt_plim_div`).
* Random matrices converge in probability element by element (`PlimMat`); the continuous mapping
  theorem for matrices (`cmt_plimMat_comp`), products (`cmt_plimMat_mul`, `cmt_plimMat_mulVec`) and
  the
  inverse at an invertible limit (`cmt_continuousAt_matrix_inv`, `cmt_plimMat_inv`: Hayashi p. 92,
  "`Yₙ⁻¹ →p Γ⁻¹` provided `Γ` is invertible").
* `theorem_6_7`: Hansen's continuous mapping theorem in distribution, for a measurable `g` whose
  set of discontinuity points `D_g` has `P[Z ∈ D_g] = 0` (portmanteau: `closure(g⁻¹F) ⊆
  g⁻¹F ∪ D_g` for closed `F`); `lemma_2_3_b`: Hayashi Lemma 2.3(b) (continuous `g`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Theorem 6.6** (Hansen, p. 158), the continuous mapping theorem: if `Zₙ →p c` and `g` is
continuous at `c` then `g(Zₙ) →p g(c)` (proved as Miao's `gm_tendstoInMeasure_comp`). -/
theorem theorem_6_6 {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → E} {c : E} (hZ : TendstoInMeasure P Z atTop (fun _ => c)) {g : E → F}
    (hg : ContinuousAt g c) :
    TendstoInMeasure P (fun n ω => g (Z n ω)) atTop (fun _ => g c) :=
  Miao.StructuralEstimation.gm_tendstoInMeasure_comp hZ hg

/-- Hayashi, **Lemma 2.3 (a)** (p. 92): `zₙ →p α` and `a(·)` continuous give
`a(zₙ) →p a(α)`, i.e. `plim a(zₙ) = a(plim zₙ)` (continuity at `α` suffices). -/
theorem lemma_2_3_a {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → E} {α : E} (hZ : TendstoInMeasure P Z atTop (fun _ => α)) {a : E → F}
    (ha : Continuous a) :
    TendstoInMeasure P (fun n ω => a (Z n ω)) atTop (fun _ => a α) :=
  theorem_6_6 hZ ha.continuousAt

/-- Joint convergence in probability of a pair to a constant (Miao's `gm_tendstoInMeasure_prod`,
restated). -/
theorem cmt_plim_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {β : E} {γ : F}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => (X n ω, Y n ω)) atTop (fun _ => (β, γ)) :=
  Miao.StructuralEstimation.gm_tendstoInMeasure_prod hX hY

/-- Hansen, Theorem 6.6 (p. 158) for a pair: if `Xₙ →p β`, `Yₙ →p γ` and `g` is continuous at
`(β, γ)` then `g(Xₙ, Yₙ) →p g(β, γ)`. -/
theorem theorem_6_6_pair {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    [PseudoMetricSpace G] {P : Measure Ω} {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {β : E} {γ : F}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ))
    {g : E × F → G} (hg : ContinuousAt g (β, γ)) :
    TendstoInMeasure P (fun n ω => g (X n ω, Y n ω)) atTop (fun _ => g (β, γ)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have hU : g ⁻¹' Metric.ball (g (β, γ)) ε ∈ 𝓝 β ×ˢ 𝓝 γ := by
    rw [← nhds_prod_eq]
    exact hg (Metric.ball_mem_nhds _ hε)
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 hU
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.1 ht₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.1 ht₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | δ₁ ≤ dist (X n ω) β} + P {ω | δ₂ ≤ dist (Y n ω) γ})
    (by simpa using (hX δ₁ hδ₁).add (hY δ₂ hδ₂)) (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
  have hmem : (X n ω, Y n ω) ∈ t₁ ×ˢ t₂ :=
    ⟨hb₁ (Metric.mem_ball.2 hn.1), hb₂ (Metric.mem_ball.2 hn.2)⟩
  have := Metric.mem_ball.1 (hsub hmem)
  exact absurd (show ε ≤ dist (g (X n ω, Y n ω)) (g (β, γ)) from hω) (not_le.2 this)

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ` give
`xₙ + yₙ →p β + γ`. -/
theorem cmt_plim_add {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω} {X Y : ℕ → Ω → E}
    {β γ : E} (hX : TendstoInMeasure P X atTop (fun _ => β))
    (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun _ => β + γ) :=
  have h := theorem_6_6_pair (g := fun p : E × E => p.1 + p.2) hX hY
    (continuous_fst.add continuous_snd).continuousAt
  h

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ` give `xₙyₙ →p βγ`
(real scalars). -/
theorem cmt_plim_mul {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {β γ : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω * Y n ω) atTop (fun _ => β * γ) :=
  have h := theorem_6_6_pair (g := fun p : ℝ × ℝ => p.1 * p.2) hX hY
    (continuous_fst.mul continuous_snd).continuousAt
  h

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ`, `γ ≠ 0` give
`xₙ/yₙ →p β/γ`. -/
theorem cmt_plim_div {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {β γ : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ))
    (hγ : γ ≠ 0) :
    TendstoInMeasure P (fun n ω => X n ω / Y n ω) atTop (fun _ => β / γ) :=
  have h := theorem_6_6_pair (g := fun p : ℝ × ℝ => p.1 / p.2) hX hY
    (continuousAt_fst.div continuousAt_snd hγ)
  h

/-- Hayashi, p. 89: a sequence of random matrices converges in probability to a constant
matrix if every element does. -/
def PlimMat {ι κ : Type*} (P : Measure Ω) (A : ℕ → Ω → Matrix ι κ ℝ) (A₀ : Matrix ι κ ℝ) :
    Prop :=
  ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun _ => A₀ i j)

/-- `PlimMat` is convergence in probability in the product metric of `ι → κ → ℝ`. -/
theorem cmt_plimMat_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} :
    PlimMat P A A₀ ↔ TendstoInMeasure P (fun n ω => (Matrix.of.symm (A n ω) : ι → κ → ℝ))
      atTop (fun _ => Matrix.of.symm A₀) :=
  (modes_tendstoInMeasure_matrix_iff (A' := fun _ => A₀)).symm

/-- Hayashi, Lemma 2.3(a) for random matrices (p. 92): if `Aₙ →p A₀` and `g` is continuous at
`A₀` then `g(Aₙ) →p g(A₀)`. -/
theorem cmt_plimMat_comp {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    {P : Measure Ω} {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    {g : Matrix ι κ ℝ → Matrix ι' κ' ℝ} (hg : ContinuousAt g A₀) :
    PlimMat P (fun n ω => g (A n ω)) (g A₀) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite κ'
  rw [cmt_plimMat_iff] at hA ⊢
  exact theorem_6_6 (g := fun v : ι → κ → ℝ => Matrix.of.symm (g (Matrix.of v))) hA hg

/-- Hayashi, Lemma 2.3(a) for two random matrices jointly (p. 92): if `Aₙ →p A₀`, `Bₙ →p B₀`
and `g` is continuous at `(A₀, B₀)` then `g(Aₙ, Bₙ) →p g(A₀, B₀)`. -/
theorem cmt_plimMat_comp₂ {ι κ ι' κ' ι'' κ'' : Type*} [Finite ι] [Finite κ] [Finite ι']
    [Finite κ'] [Finite ι''] [Finite κ''] {P : Measure Ω} {A : ℕ → Ω → Matrix ι κ ℝ}
    {A₀ : Matrix ι κ ℝ} {B : ℕ → Ω → Matrix ι' κ' ℝ} {B₀ : Matrix ι' κ' ℝ}
    (hA : PlimMat P A A₀) (hB : PlimMat P B B₀)
    {g : Matrix ι κ ℝ × Matrix ι' κ' ℝ → Matrix ι'' κ'' ℝ} (hg : ContinuousAt g (A₀, B₀)) :
    PlimMat P (fun n ω => g (A n ω, B n ω)) (g (A₀, B₀)) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite κ'
  have := Fintype.ofFinite ι''
  have := Fintype.ofFinite κ''
  have hA' : TendstoInMeasure P (fun n ω => (Matrix.of.symm (A n ω) : ι → κ → ℝ)) atTop
      (fun _ => Matrix.of.symm A₀) := cmt_plimMat_iff.1 hA
  have hB' : TendstoInMeasure P (fun n ω => (Matrix.of.symm (B n ω) : ι' → κ' → ℝ)) atTop
      (fun _ => Matrix.of.symm B₀) := cmt_plimMat_iff.1 hB
  have hg' : ContinuousAt (fun p : (ι → κ → ℝ) × (ι' → κ' → ℝ) =>
      (Matrix.of.symm (g (Matrix.of p.1, Matrix.of p.2)) : ι'' → κ'' → ℝ))
      (Matrix.of.symm A₀, Matrix.of.symm B₀) := hg
  exact cmt_plimMat_iff.2 (theorem_6_6_pair hA' hB' hg')

/-- Hayashi, p. 92 (Lemma 2.3(a)): `Aₙ →p A`, `Bₙ →p B` give `AₙBₙ →p AB`. -/
theorem cmt_plimMat_mul {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} {B : ℕ → Ω → Matrix κ μ ℝ}
    {B₀ : Matrix κ μ ℝ} (hA : PlimMat P A A₀) (hB : PlimMat P B B₀) :
    PlimMat P (fun n ω => A n ω * B n ω) (A₀ * B₀) := by
  have h := cmt_plimMat_comp₂ hA hB (g := fun p => p.1 * p.2)
    (continuous_fst.matrix_mul continuous_snd).continuousAt
  exact h

/-- Hayashi, p. 92 (Lemma 2.3(a)): `Aₙ →p A`, `xₙ →p x` give `Aₙxₙ →p Ax` (the vectors as
one-column matrices). -/
theorem cmt_plimMat_mulVec {ι κ : Type*} [Finite ι] [Fintype κ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} {x : ℕ → Ω → Matrix κ Unit ℝ}
    {x₀ : Matrix κ Unit ℝ} (hA : PlimMat P A A₀) (hx : PlimMat P x x₀) :
    PlimMat P (fun n ω => A n ω * x n ω) (A₀ * x₀) :=
  cmt_plimMat_mul hA hx

/-- Matrix inversion is continuous at an invertible matrix (`A⁻¹ = (det A)⁻¹ adj A`), for any
finite index type (the `Fin k` case is Miao's `gm_continuousAt_inv`). -/
theorem cmt_continuousAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : N.det ≠ 0) :
    ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) N := by
  have h : (fun A : Matrix ι ι ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuousAt_inv₀ hN).comp (continuous_id.matrix_det).continuousAt).smul
    (continuous_id.matrix_adjugate).continuousAt

/-- Hayashi, p. 92: `Yₙ →p Γ` with `Γ` invertible gives `Yₙ⁻¹ →p Γ⁻¹` (the plim of the
inverses is the inverse of the plim; used for `S_xx⁻¹` and `Q̂_XX⁻¹`). -/
theorem cmt_plimMat_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {Y : ℕ → Ω → Matrix ι ι ℝ} {Γ : Matrix ι ι ℝ} (hY : PlimMat P Y Γ) (hΓ : Γ.det ≠ 0) :
    PlimMat P (fun n ω => (Y n ω)⁻¹) Γ⁻¹ :=
  cmt_plimMat_comp hY (cmt_continuousAt_matrix_inv hΓ)

/-- Hayashi, **Lemma 2.3 (b)** (p. 92): `zₙ →d z` and `a(·)` continuous give `a(zₙ) →d a(z)`
(Mathlib `TendstoInDistribution.continuous_comp`). -/
theorem lemma_2_3_b {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    {a : E → F} (ha : Continuous a) :
    TendstoInDistribution (fun n ω => a (Z n ω)) atTop (fun ω => a (Z' ω)) (fun _ => P) P' :=
  h.continuous_comp ha

/-- A point of the closure of `g⁻¹F` (`F` closed) at which `g` is continuous lies in `g⁻¹F`. -/
theorem cmt_closure_preimage_subset {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : E → F} {S : Set F} (hS : IsClosed S) :
    closure (g ⁻¹' S) ⊆ g ⁻¹' S ∪ {x | ¬ContinuousAt g x} := by
  intro x hx
  by_cases hc : ContinuousAt g x
  · left
    exact hS.closure_subset (closure_mono (Set.image_preimage_subset g S)
      (hc.continuousWithinAt.mem_closure_image hx))
  · exact Or.inr hc

/-- **Theorem 6.7** (Hansen, p. 158), the continuous mapping theorem in distribution: if
`Zₙ →d Z` and `g` is measurable with set of discontinuity points `D_g` such that
`P[Z ∈ D_g] = 0`, then `g(Zₙ) →d g(Z)`. -/
theorem theorem_6_7 {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → E}
    {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') {g : E → F}
    (hg : Measurable g) (hD : P' (Z' ⁻¹' {x | ¬ContinuousAt g x}) = 0) :
    TendstoInDistribution (fun n ω => g (Z n ω)) atTop (fun ω => g (Z' ω)) (fun _ => P) P' := by
  refine ⟨fun n => hg.comp_aemeasurable (h.forall_aemeasurable n),
    hg.comp_aemeasurable h.aemeasurable_limit, ?_⟩
  refine tendsto_of_forall_isClosed_limsup_le' fun S hS => ?_
  simp only [ProbabilityMeasure.coe_mk]
  have hcl : IsClosed (closure (g ⁻¹' S)) := isClosed_closure
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hcl
  simp only [ProbabilityMeasure.coe_mk] at hport
  have hle : ∀ n, (P.map fun ω => g (Z n ω)) S ≤ (P.map (Z n)) (closure (g ⁻¹' S)) := by
    intro n
    have hm : AEMeasurable (fun ω => g (Z n ω)) P := hg.comp_aemeasurable (h.forall_aemeasurable n)
    rw [Measure.map_apply_of_aemeasurable hm hS.measurableSet,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)
      hcl.measurableSet]
    exact measure_mono fun ω hω => subset_closure hω
  calc limsup (fun n => (P.map fun ω => g (Z n ω)) S) atTop
      ≤ limsup (fun n => (P.map (Z n)) (closure (g ⁻¹' S))) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ ≤ (P'.map Z') (closure (g ⁻¹' S)) := hport
    _ = P' (Z' ⁻¹' closure (g ⁻¹' S)) :=
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit hcl.measurableSet
    _ ≤ P' (Z' ⁻¹' (g ⁻¹' S) ∪ Z' ⁻¹' {x | ¬ContinuousAt g x}) :=
        measure_mono fun ω hω => cmt_closure_preimage_subset hS hω
    _ ≤ P' (Z' ⁻¹' (g ⁻¹' S)) + P' (Z' ⁻¹' {x | ¬ContinuousAt g x}) := measure_union_le _ _
    _ = (P'.map fun ω => g (Z' ω)) S := by
        have hm : AEMeasurable (fun ω => g (Z' ω)) P' := hg.comp_aemeasurable h.aemeasurable_limit
        rw [hD, add_zero, Measure.map_apply_of_aemeasurable hm hS.measurableSet]
        rfl

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stochastic order symbols (Hansen §6.7, p. 160; Hayashi §2.1, pp. 93, 97)

For random elements `Zₙ` of a real normed space and constants `aₙ`:

* `IsOpOne` (`Zₙ = O_p(1)`, bounded in probability, i.e. tight): for every `ε > 0` there is `M`
  with `P[‖Zₙ‖ > M] ≤ ε` eventually; `stochorder_isOpOne_iff_limsup` is Hansen's form
  `limsup P[‖Zₙ‖ > M_ε] ≤ ε`. `IsOp Z a` (`O_p(aₙ)`) and `Isop Z a` (`o_p(aₙ)`) rescale by
  `aₙ⁻¹`; `stochorder_isop_one_iff` (`o_p(1)` is `Zₙ →p 0`).
* The algebra (Hansen p. 160): `stochorder_isop_add`, `stochorder_isOpOne_add`,
  `stochorder_isOpOne_add_isop`, `stochorder_isop_mul`,
  `stochorder_isop_mul_isOpOne` (`o_p(1)O_p(1) = o_p(1)`), `stochorder_isOpOne_mul`, and
  `stochorder_isOpOne_of_isop`
  (`o_p(1) ⇒ O_p(1)`); also scalar–vector products (`stochorder_isop_smul_isOpOne`) and the
  domination
  principle `stochorder_isop_of_norm_le_mul` behind them.
* `stochorder_isop_of_isOp`: `Zₙ = O_p(aₙ)` and `aₙ/bₙ → 0` give `Zₙ = o_p(bₙ)` (Hansen p. 160).
* `stochorder_isOpOne_of_tendstoInDistribution`: convergence in distribution implies `O_p(1)`
  (tightness, from the portmanteau theorem via Miao's `gm_tight_of_tendstoInDistribution`).
* `theorem_6_11`, `theorem_6_11_o`: Hansen Theorem 6.11 (moment bounds, Markov's inequality).
* `stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`: Hayashi Review Question 2.1.4,
  `√n(θ̂ₙ − θ) →d` anything implies `θ̂ₙ →p θ`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {E : Type*} [NormedAddCommGroup E]

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(1)` ("big oh-P-one", bounded in probability): for every
`ε > 0` there is a constant `M` with `P[‖Zₙ‖ > M] ≤ ε` for all large `n`. -/
def IsOpOne (P : Measure Ω) (Z : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M < ‖Z n ω‖} ≤ ε

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(aₙ)` if `aₙ⁻¹ Zₙ = O_p(1)`. -/
def IsOp [NormedSpace ℝ E] (P : Measure Ω) (Z : ℕ → Ω → E) (a : ℕ → ℝ) : Prop :=
  IsOpOne P fun n ω => (a n)⁻¹ • Z n ω

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(aₙ)` if `aₙ⁻¹ Zₙ →p 0`. -/
def Isop [NormedSpace ℝ E] (P : Measure Ω) (Z : ℕ → Ω → E) (a : ℕ → ℝ) : Prop :=
  TendstoInMeasure P (fun n ω => (a n)⁻¹ • Z n ω) atTop 0

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(1)` means `Zₙ →p 0`. -/
theorem stochorder_isop_one_iff [NormedSpace ℝ E] {P : Measure Ω} {Z : ℕ → Ω → E} :
    Isop P Z (fun _ => 1) ↔ TendstoInMeasure P Z atTop 0 := by
  simp [Isop]

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(1)` in the book's form: for every `ε > 0` there is
`M_ε < ∞` with `limsup_n P[‖Zₙ‖ > M_ε] ≤ ε`. -/
theorem stochorder_isOpOne_iff_limsup {P : Measure Ω} {Z : ℕ → Ω → E} :
    IsOpOne P Z ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ,
      limsup (fun n => P {ω | M < ‖Z n ω‖}) atTop ≤ ε := by
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, limsup_le_of_le (by isBoundedDefault) hM⟩
  · rcases eq_or_ne ε ∞ with rfl | hεt
    · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
    obtain ⟨M, hM⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨M, (eventually_lt_of_limsup_lt (hM.trans_lt (ENNReal.half_lt_self hε.ne' hεt))).mono
      fun n hn => hn.le⟩

/-- Enlarging the bound: `O_p(1)` with a nonnegative (in fact arbitrarily large) bound. -/
theorem IsOpOne.exists_pos {P : Measure Ω} {Z : ℕ → Ω → E} (h : IsOpOne P Z) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {ω | M < ‖Z n ω‖} ≤ ε := by
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), hM.mono fun n hn => ?_⟩
  exact (measure_mono fun ω (hω : max M 1 < ‖Z n ω‖) =>
    (lt_of_le_of_lt (le_max_left M 1) hω : M < ‖Z n ω‖)).trans hn

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(1)` implies `Zₙ = O_p(1)`. -/
theorem stochorder_isOpOne_of_isop {P : Measure Ω} {Z : ℕ → Ω → E}
    (h : TendstoInMeasure P Z atTop 0) : IsOpOne P Z := by
  intro ε hε
  rw [tendstoInMeasure_iff_norm] at h
  refine ⟨1, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h 1 one_pos)) ε hε] with n hn
  refine le_trans (measure_mono fun ω (hω : 1 < ‖Z n ω‖) => ?_) hn
  simpa using hω.le

/-- Hansen, §6.7, p. 160: `o_p(1) + o_p(1) = o_p(1)`. -/
theorem stochorder_isop_add {P : Measure Ω} {X Y : ℕ → Ω → E} (hX : TendstoInMeasure P X atTop 0)
    (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop 0 := by
  have h := cmt_plim_add (β := (0 : E)) (γ := 0) hX hY
  rw [add_zero] at h
  exact h

/-- Hansen, §6.7, p. 160: `O_p(1) + O_p(1) = O_p(1)`. -/
theorem stochorder_isOpOne_add {P : Measure Ω} {X Y : ℕ → Ω → E} (hX : IsOpOne P X) (hY : IsOpOne P
    Y) :
    IsOpOne P (fun n ω => X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂
  calc P {ω | M₁ + M₂ < ‖X n ω + Y n ω‖}
      ≤ P ({ω | M₁ < ‖X n ω‖} ∪ {ω | M₂ < ‖Y n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
        exact absurd (show M₁ + M₂ < ‖X n ω + Y n ω‖ from hω)
          (not_lt.2 ((norm_add_le _ _).trans (add_le_add hn.1 hn.2)))
    _ ≤ P {ω | M₁ < ‖X n ω‖} + P {ω | M₂ < ‖Y n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := ENNReal.add_halves ε

/-- Hansen, §6.7, p. 160: `o_p(1) + O_p(1) = O_p(1)`. -/
theorem stochorder_isOpOne_add_isop {P : Measure Ω} {X Y : ℕ → Ω → E}
    (hX : TendstoInMeasure P X atTop 0) (hY : IsOpOne P Y) :
    IsOpOne P (fun n ω => X n ω + Y n ω) :=
  stochorder_isOpOne_add (stochorder_isOpOne_of_isop hX) hY

/-- The domination principle behind the product rules: if `‖Wₙ‖ ≤ |uₙ| · vₙ` with
`uₙ = o_p(1)` and `vₙ = O_p(1)` (real), then `Wₙ = o_p(1)`. -/
theorem stochorder_isop_of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F] {P : Measure Ω}
    {W : ℕ → Ω → F} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u atTop 0) (hv : IsOpOne P v)
    (hle : ∀ n ω, ‖W n ω‖ ≤ |u n ω| * |v n ω|) : TendstoInMeasure P W atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hu ⊢
  simp only [Pi.zero_apply, sub_zero] at hu ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM, hev⟩ := hv.exists_pos (ENNReal.half_pos hη.ne')
  have hu' := (ENNReal.tendsto_nhds_zero.1 (hu (ε / M) (by positivity))) (η / 2)
    (ENNReal.half_pos hη.ne')
  filter_upwards [hev, hu'] with n h₁ h₂
  calc P {ω | ε ≤ ‖W n ω‖}
      ≤ P ({ω | M < ‖v n ω‖} ∪ {ω | ε / M ≤ ‖u n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le,
          Real.norm_eq_abs] at hn hω
        have hlt : |u n ω| * |v n ω| < ε := by
          rcases eq_or_lt_of_le (abs_nonneg (v n ω)) with h0 | h0
          · rw [← h0, mul_zero]
            exact hε
          · calc |u n ω| * |v n ω| < ε / M * |v n ω| := mul_lt_mul_of_pos_right hn.2 h0
              _ ≤ ε / M * M := mul_le_mul_of_nonneg_left hn.1 (by positivity)
              _ = ε := div_mul_cancel₀ _ hM.ne'
        exact absurd ((hle n ω).trans_lt hlt) (not_lt.2 hω)
    _ ≤ P {ω | M < ‖v n ω‖} + P {ω | ε / M ≤ ‖u n ω‖} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add h₁ h₂
    _ = η := ENNReal.add_halves η

/-- Hansen, §6.7, p. 160: `o_p(1) O_p(1) = o_p(1)`, for a real `o_p(1)` factor times a vector
`O_p(1)` factor. -/
theorem stochorder_isop_smul_isOpOne [NormedSpace ℝ E] {P : Measure Ω} {u : ℕ → Ω → ℝ} {Y : ℕ → Ω →
    E}
    (hu : TendstoInMeasure P u atTop 0) (hY : IsOpOne P Y) :
    TendstoInMeasure P (fun n ω => u n ω • Y n ω) atTop 0 :=
  stochorder_isop_of_norm_le_mul (v := fun n ω => ‖Y n ω‖) hu
    (fun ε hε => (hY ε hε).imp fun M hM => by simpa using hM)
    fun n ω => by rw [norm_smul, Real.norm_eq_abs, abs_norm]

/-- Hansen, §6.7, p. 160: `o_p(1) O_p(1) = o_p(1)` (real factors). -/
theorem stochorder_isop_mul_isOpOne {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u
    atTop 0)
    (hv : IsOpOne P v) : TendstoInMeasure P (fun n ω => u n ω * v n ω) atTop 0 :=
  stochorder_isop_of_norm_le_mul hu hv fun n ω => by rw [Real.norm_eq_abs, abs_mul]

/-- Hansen, §6.7, p. 160: `o_p(1) o_p(1) = o_p(1)`. -/
theorem stochorder_isop_mul {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u atTop 0)
    (hv : TendstoInMeasure P v atTop 0) :
    TendstoInMeasure P (fun n ω => u n ω * v n ω) atTop 0 :=
  stochorder_isop_mul_isOpOne hu (stochorder_isOpOne_of_isop hv)

/-- Hansen, §6.7, p. 160: `O_p(1) O_p(1) = O_p(1)` (a real factor times a vector factor). -/
theorem stochorder_isOpOne_smul [NormedSpace ℝ E] {P : Measure Ω} {u : ℕ → Ω → ℝ} {Y : ℕ → Ω → E}
    (hu : IsOpOne P u)
    (hY : IsOpOne P Y) : IsOpOne P (fun n ω => u n ω • Y n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, h₁⟩ := hu.exists_pos (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, h₂⟩ := hY.exists_pos (ENNReal.half_pos hε.ne')
  refine ⟨M₁ * M₂, ?_⟩
  filter_upwards [h₁, h₂] with n h₁ h₂
  calc P {ω | M₁ * M₂ < ‖u n ω • Y n ω‖}
      ≤ P ({ω | M₁ < ‖u n ω‖} ∪ {ω | M₂ < ‖Y n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
        rw [Set.mem_ofPred_eq, norm_smul] at hω
        exact absurd hω (not_lt.2 (mul_le_mul hn.1 hn.2 (norm_nonneg _) hM₁.le))
    _ ≤ P {ω | M₁ < ‖u n ω‖} + P {ω | M₂ < ‖Y n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := ENNReal.add_halves ε

/-- Hansen, §6.7, p. 160: `O_p(1) O_p(1) = O_p(1)` (real factors). -/
theorem stochorder_isOpOne_mul {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : IsOpOne P u) (hv : IsOpOne P
    v) :
    IsOpOne P (fun n ω => u n ω * v n ω) :=
  stochorder_isOpOne_smul hu hv

/-- Hansen, §6.7, p. 160: if `Zₙ = O_p(aₙ)` (with `aₙ ≠ 0`) and `aₙ/bₙ → 0`, then
`Zₙ = o_p(bₙ)`. -/
theorem stochorder_isop_of_isOp [NormedSpace ℝ E] {P : Measure Ω} {Z : ℕ → Ω → E} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hZ : IsOp P Z a) (hab : Tendsto (fun n => a n / b n) atTop (𝓝 0)) : Isop P Z b := by
  have hc : TendstoInMeasure P (fun n (_ : Ω) => a n / b n) atTop 0 := by
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) hab
  have h := stochorder_isop_smul_isOpOne hc hZ
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  change (a n / b n) • (a n)⁻¹ • Z n ω = (b n)⁻¹ • Z n ω
  rw [smul_smul, div_eq_mul_inv, mul_comm (a n), mul_assoc, mul_inv_cancel₀ (ha n), mul_one]

/-- Hansen, §6.7, p. 160, and Hayashi, p. 97: a sequence converging in distribution is bounded
in probability, `Zₙ →d Z ⇒ Zₙ = O_p(1)` (tightness, Miao's
`gm_tight_of_tendstoInDistribution`). -/
theorem stochorder_isOpOne_of_tendstoInDistribution [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') :
    IsOpOne P Z := by
  intro ε hε
  have hn := h.continuous_comp (g := fun x : E => ‖x‖) continuous_norm
  obtain ⟨R, -, hR⟩ := Miao.StructuralEstimation.gm_tight_of_tendstoInDistribution hn hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω (hω : R < ‖Z n ω‖) => ?_) hn.le⟩
  change R ≤ |‖Z n ω‖|
  rw [abs_norm]
  exact hω.le

/-- Hayashi, **Review Question 2.1.4** (p. 97): if `√n (θ̂ₙ − θ) →d z` (any limit, e.g.
`N(0, σ²)`) then `θ̂ₙ →p θ`, since `θ̂ₙ − θ = n^{-1/2} · √n(θ̂ₙ − θ) = o(1) O_p(1)`. -/
theorem stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution [NormedSpace ℝ E]
    [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θhat : ℕ → Ω → E} {θ : E} {Z' : Ω' → E}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ)) atTop Z'
      (fun _ => P) P') :
    TendstoInMeasure P θhat atTop (fun _ => θ) := by
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt n)⁻¹) atTop 0 := by
    have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop))
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) h1
  have h2 := stochorder_isop_smul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution h)
  rw [modes_tendstoInMeasure_iff_sub]
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hn)).ne'
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- The event in Theorem 6.11: `M ≤ ‖aₙ^{-1/δ} Zₙ‖` implies `M^δ aₙ ≤ ‖Zₙ‖^δ`. -/
theorem stochorder_rpow_le [NormedSpace ℝ E] {M a δ : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hδ : 0 < δ) {z : E} (h : M ≤ ‖(a ^ (1 / δ))⁻¹ • z‖) : M ^ δ * a ≤ ‖z‖ ^ δ := by
  have hap : 0 < a ^ (1 / δ) := Real.rpow_pos_of_pos ha _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hap.le, inv_mul_eq_div, le_div_iff₀ hap] at h
  have h2 := Real.rpow_le_rpow (mul_nonneg hM hap.le) h hδ.le
  rwa [Real.mul_rpow hM hap.le, ← Real.rpow_mul ha.le, one_div_mul_cancel hδ.ne',
    Real.rpow_one] at h2

/-- Markov's inequality in the form used for Theorem 6.11. -/
theorem stochorder_markov [NormedSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E}
    {M a δ : ℝ} (hM : 0 < M) (ha : 0 < a) (hδ : 0 < δ)
    (hint : Integrable (fun ω => ‖Z ω‖ ^ δ) P) :
    P.real {ω | M ≤ ‖(a ^ (1 / δ))⁻¹ • Z ω‖} ≤ (∫ ω, ‖Z ω‖ ^ δ ∂P) / (M ^ δ * a) := by
  have hc : 0 < M ^ δ * a := mul_pos (Real.rpow_pos_of_pos hM _) ha
  rw [le_div_iff₀ hc, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
    stochorder_rpow_le hM.le ha hδ hω) hc.le) ?_
  exact mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _) hint _

/-- **Theorem 6.11** (Hansen, p. 160), first part: if `E‖Zₙ‖^δ = O(aₙ)` for some `δ > 0`
(`aₙ > 0`) then `Zₙ = O_p(aₙ^{1/δ})`. -/
theorem theorem_6_11 [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n, 0 < a n)
    (hint : ∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) P)
    (hO : ∃ C, ∀ᶠ n in atTop, ∫ ω, ‖Z n ω‖ ^ δ ∂P ≤ C * a n) :
    IsOp P Z (fun n => a n ^ (1 / δ)) := by
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨C, hC⟩ := hO
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M := (C' / ε.toReal) ^ (1 / δ) with hMdef
  have hMpos : 0 < M := Real.rpow_pos_of_pos (div_pos hC'pos hεr) _
  have hMδ : M ^ δ = C' / ε.toReal := by
    rw [hMdef, ← Real.rpow_mul (div_pos hC'pos hεr).le, one_div_mul_cancel hδ.ne',
      Real.rpow_one]
  refine ⟨M, hC.mono fun n hn => ?_⟩
  have h1 := stochorder_markov (Z := Z n) hMpos (ha n) hδ (hint n)
  have h2 : (∫ ω, ‖Z n ω‖ ^ δ ∂P) / (M ^ δ * a n) ≤ ε.toReal := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hMpos _) (ha n)), hMδ]
    calc ∫ ω, ‖Z n ω‖ ^ δ ∂P ≤ C * a n := hn
      _ ≤ C' * a n := mul_le_mul_of_nonneg_right (le_max_left _ _) (ha n).le
      _ = ε.toReal * (C' / ε.toReal * a n) := by field_simp
  have h3 : P.real {ω | M < ‖(a n ^ (1 / δ))⁻¹ • Z n ω‖} ≤ ε.toReal :=
    (measureReal_mono fun ω (hω : M < _) => (le_of_lt hω : M ≤ _)).trans (h1.trans h2)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_iff_le_toReal hεt).2 h3

/-- **Theorem 6.11** (Hansen, p. 160), second part: if `E‖Zₙ‖^δ = o(aₙ)` for some `δ > 0`
(`aₙ > 0`) then `Zₙ = o_p(aₙ^{1/δ})`. -/
theorem theorem_6_11_o [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n, 0 < a n)
    (hint : ∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) P)
    (ho : Tendsto (fun n => (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n) atTop (𝓝 0)) :
    Isop P Z (fun n => a n ^ (1 / δ)) := by
  rw [Isop, tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero]
  have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n / ε ^ δ) (by simpa using ho.div_const (ε ^ δ))
    (fun _ => measureReal_nonneg) fun n => ?_
  refine (stochorder_markov (Z := Z n) hε (ha n) hδ (hint n)).trans (le_of_eq ?_)
  change _ = (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n / ε ^ δ
  rw [div_div, mul_comm]

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Slutsky's theorem with random matrices (Hayashi Lemma 2.4, pp. 92–93; Hansen §§6.5, 7.3)

Random vectors live in `EuclideanSpace ℝ ι`; a random matrix `Aₙ` acts on them through
`mulVecE A x = Ax`; `Aₙ →p A` is element-by-element convergence (`PlimMat`). No measurability of
the random matrices is assumed, only of the products whose laws are taken.

* `lemma_2_4_a`, `eq_2_1_7`: `xₙ →d x`, `yₙ →p α` give `xₙ + yₙ →d x + α` (Mathlib's
  Slutsky theorem `add_of_tendstoInMeasure_const`; also Hansen's `Zₙ + aₙ →d Z + a`).
* `lemma_2_4_b`, `eq_2_1_8`: `xₙ →d x`, `yₙ →p 0` give `yₙ'xₙ →p 0`; replacing `yₙ` by its
  plim does not change the limit of `yₙ'xₙ`.
* `slutsky_isop_mulVecE`: `Dₙ →p 0` and `xₙ →d x` give `Dₙxₙ →p 0` (`o_p(1) O_p(1)` for matrices).
* `lemma_2_4_c` (proved from (a) and (b) as Hayashi's Review Question 2.1.3 asks):
  `Aₙ →p A`, `xₙ →d x` give `Aₙxₙ →d Ax`; with `x ~ N(0, Σ)` the limit is `N(0, AΣA')`
  (`lemma_2_4_c_gaussian`, via `slutsky_map_multivariateGaussian_mulVecE`, the general-index form of
  Miao's `gm_map_multivariateGaussian`).
* `slutsky_quadForm`: the Wald step `Zₙ'WₙZₙ →d Z'WZ` for `Wₙ →p W`; `lemma_2_4_d`:
  `xₙ'Aₙ⁻¹xₙ →d x'A⁻¹x` for `Aₙ →p A` nonsingular.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The action `x ↦ Ax` of a matrix on Euclidean vectors. -/
def mulVecE (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

omit [Fintype ι] in
/-- The coordinates of `Ax`. -/
theorem slutsky_mulVecE_apply (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    mulVecE A x i = ∑ j, A i j * x j := rfl

omit [Fintype ι] in
/-- `x ↦ Ax` is continuous. -/
theorem slutsky_continuous_mulVecE (A : Matrix ι κ ℝ) : Continuous (mulVecE A) :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))

omit [Fintype ι] in
/-- `(A − B)x = Ax − Bx`. -/
theorem slutsky_mulVecE_sub (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE (A - B) x = mulVecE A x - mulVecE B x := by
  simp [mulVecE, Matrix.sub_mulVec]

/-- The Euclidean norm is at most the `ℓ¹` norm. -/
theorem slutsky_norm_le_sum_abs_euclidean (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((∑ i, ‖x i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, |x i| := by
        rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)]
        simp [Real.norm_eq_abs]

/-- `‖Ax‖ ≤ (∑ᵢⱼ |Aᵢⱼ|) ‖x‖`. -/
theorem slutsky_norm_mulVecE_le (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖mulVecE A x‖ ≤ (∑ i, ∑ j, |A i j|) * ‖x‖ := by
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slutsky_mulVecE_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

/-- A finite sum of real `o_p(1)` terms is `o_p(1)`. -/
theorem slutsky_isop_finset_sum {α : Type*} (s : Finset α) {P : Measure Ω} {u : α → ℕ → Ω → ℝ}
    (hu : ∀ a ∈ s, TendstoInMeasure P (u a) atTop 0) :
    TendstoInMeasure P (fun n ω => ∑ a ∈ s, u a n ω) atTop 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ => (0 : ℝ))
        tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact stochorder_isop_add (hu a (Finset.mem_insert_self a s))
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

/-- Element-by-element `Dₙ →p 0` and `xₙ →d x` give `Dₙxₙ →p 0` (`o_p(1) O_p(1) = o_p(1)` for a
random matrix times a random vector; no measurability of `Dₙ` needed). -/
theorem slutsky_isop_mulVecE {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {D : ℕ → Ω → Matrix ι κ ℝ}
    (hD : PlimMat P D 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (X n ω)) atTop 0 := by
  have hu : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |D n ω i j|) atTop 0 :=
    slutsky_isop_finset_sum _ fun i _ => slutsky_isop_finset_sum _ fun j _ => by
      have h := tendstoInMeasure_iff_norm.1 (hD i j)
      rw [tendstoInMeasure_iff_norm]
      simpa [Real.norm_eq_abs] using h
  refine stochorder_isop_of_norm_le_mul (v := fun n ω => ‖X n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hX) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => ?_
  rw [abs_norm, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact slutsky_norm_mulVecE_le _ _

/-- Hayashi, **Lemma 2.4 (a)** (p. 92; Slutsky): `xₙ →d x`, `yₙ →p α` give
`xₙ + yₙ →d x + α`; also Hansen's `Zₙ + aₙ →d Z + a`. -/
theorem lemma_2_4_a {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E} {X' : Ω' → E} {α : E}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => α)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun ω => X' ω + α) (fun _ => P) P' :=
  hX.add_of_tendstoInMeasure_const hY hYm

/-- Hayashi, (2.1.7), p. 93: `xₙ →d x`, `yₙ →p 0` give `xₙ + yₙ →d x` (asymptotic
equivalence). -/
theorem eq_2_1_7 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E} {X' : Ω' → E}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => 0)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop X' (fun _ => P) P' := by
  have h := lemma_2_4_a hX hY hYm
  simpa using h

/-- Hayashi, **Lemma 2.4 (b)** (p. 92): `xₙ →d x` and `yₙ →p 0` give `yₙ'xₙ →p 0`. -/
theorem lemma_2_4_b {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => inner ℝ (Y n ω) (X n ω)) atTop 0 := by
  have hu : TendstoInMeasure P (fun n ω => ‖Y n ω‖) atTop 0 := by
    have h := tendstoInMeasure_iff_norm.1 hY
    rw [tendstoInMeasure_iff_norm]
    simpa using h
  refine stochorder_isop_of_norm_le_mul (v := fun n ω => ‖X n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hX) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => ?_
  rw [abs_norm, abs_norm]
  exact norm_inner_le_norm _ _

/-- Hayashi, (2.1.8), p. 93: `xₙ →d x` and `yₙ →p α` give `yₙ'xₙ − α'xₙ →p 0`, i.e.
`yₙ'xₙ ~a α'xₙ`. -/
theorem eq_2_1_8 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    {α : EuclideanSpace ℝ ι} (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => α)) :
    TendstoInMeasure P (fun n ω => inner ℝ (Y n ω) (X n ω) - inner ℝ α (X n ω)) atTop 0 := by
  have h := lemma_2_4_b hX (modes_tendstoInMeasure_iff_sub.1 hY)
  simpa [inner_sub_left] using h

omit [Fintype ι] in
/-- Hayashi, **Lemma 2.4 (c)** (p. 92), proved from parts (a) and (b) as in **Review Question
2.1.3** (p. 97): `xₙ →d x` and `Aₙ →p A` give `Aₙxₙ →d Ax`
(`Aₙxₙ = (Aₙ − A)xₙ + Axₙ`). -/
theorem lemma_2_4_c [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {A : ℕ → Ω → Matrix ι κ ℝ}
    {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    (hm : ∀ n, AEMeasurable (fun ω => mulVecE (A n ω) (X n ω)) P) :
    TendstoInDistribution (fun n ω => mulVecE (A n ω) (X n ω)) atTop
      (fun ω => mulVecE A₀ (X' ω)) (fun _ => P) P' := by
  have := Fintype.ofFinite ι
  have h1 := hX.continuous_comp (slutsky_continuous_mulVecE A₀)
  have hD : PlimMat P (fun n ω => A n ω - A₀) 0 := fun i j => by
    have h := modes_tendstoInMeasure_iff_sub.1 (hA i j)
    exact h
  have h2 := slutsky_isop_mulVecE hX hD
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [slutsky_mulVecE_sub]

/-- `⟪Mz, t⟫ = ⟪z, M't⟫`. -/
theorem slutsky_inner_mulVecE (M : Matrix ι κ ℝ) (z : EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    inner ℝ (mulVecE M z) t = inner ℝ z (mulVecE M.transpose t) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Hansen, Theorem 6.8 (6.5) and Hayashi, Lemma 2.4(c) (p. 92): linear images of normal vectors,
`Z ~ N(0, S) ⇒ MZ ~ N(0, MSM')`, for any finite index types (the `Fin` case is Miao's
`gm_map_multivariateGaussian`). -/
theorem slutsky_map_multivariateGaussian_mulVecE [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (mulVecE M) =
      multivariateGaussian 0 (M * S * M.transpose) := by
  have hS' : (M * S * M.transpose).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Measurable (mulVecE M) := (slutsky_continuous_mulVecE M).measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [slutsky_inner_mulVecE]
  rw [← charFun_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  have key : (M.transpose.mulVec t.ofLp) ⬝ᵥ S.mulVec (M.transpose.mulVec t.ofLp) =
      t.ofLp ⬝ᵥ (M * S * M.transpose).mulVec t.ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp M,
      ← Matrix.mulVec_transpose]
  simp only [mulVecE, WithLp.ofLp_toLp, key, inner_zero_right]

/-- A limit in distribution may be replaced by the identity on its law. -/
theorem slutsky_tendstoInDistribution_id_of_hasLaw {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hZ : HasLaw Z ν P') : TendstoInDistribution X atTop id (fun _ => P) ν := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have he : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨P'.map Z, inferInstance⟩ :=
    Subtype.ext (show ν.map id = P'.map Z by rw [hZ.map_eq, Measure.map_id])
  rw [he]
  exact h.tendsto

/-- Hayashi, **Lemma 2.4 (c)** (p. 92), the normal case: if `xₙ →d x ~ N(0, Σ)` and `Aₙ →p A`
then `Aₙxₙ →d N(0, AΣA')` (Hayashi states `Σ = I`). -/
theorem lemma_2_4_c_gaussian [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef)
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S))
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    (hm : ∀ n, AEMeasurable (fun ω => mulVecE (A n ω) (X n ω)) P) :
    TendstoInDistribution (fun n ω => mulVecE (A n ω) (X n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (A₀ * S * A₀.transpose)) := by
  have h := lemma_2_4_c hX hA hm
  exact slutsky_tendstoInDistribution_id_of_hasLaw h
    ⟨(slutsky_continuous_mulVecE A₀).aemeasurable, slutsky_map_multivariateGaussian_mulVecE A₀ hS⟩

/-- Hansen, §7.16 (the Wald statistic step) and Hayashi, Lemma 2.4(d): if `Zₙ →d Z` and
`Wₙ →p W` then `Zₙ'WₙZₙ →d Z'WZ`. -/
theorem slutsky_quadForm {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω' → EuclideanSpace ℝ ι}
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P') {W : ℕ → Ω → Matrix ι ι ℝ}
    {W₀ : Matrix ι ι ℝ} (hW : PlimMat P W W₀)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (Z n ω) (mulVecE (W n ω) (Z n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (Z n ω) (mulVecE (W n ω) (Z n ω))) atTop
      (fun ω => inner ℝ (Z' ω) (mulVecE W₀ (Z' ω))) (fun _ => P) P' := by
  have h1 := hZ.continuous_comp (g := fun z => inner ℝ z (mulVecE W₀ z))
    (continuous_id.inner (slutsky_continuous_mulVecE W₀))
  have hD : PlimMat P (fun n ω => W n ω - W₀) 0 := fun i j => by
    have h := modes_tendstoInMeasure_iff_sub.1 (hW i j)
    exact h
  have h2 := slutsky_isop_mulVecE hZ hD
  have hu : TendstoInMeasure P (fun n ω => ‖mulVecE (W n ω - W₀) (Z n ω)‖) atTop 0 := by
    have h := tendstoInMeasure_iff_norm.1 h2
    rw [tendstoInMeasure_iff_norm]
    simpa using h
  have h3 := stochorder_isop_of_norm_le_mul (W := fun n ω => inner ℝ (Z n ω) (mulVecE (W n ω - W₀)
      (Z n ω)))
    (v := fun n ω => ‖Z n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hZ) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => by
      rw [abs_norm, abs_norm, mul_comm]
      exact norm_inner_le_norm _ _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hm
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [slutsky_mulVecE_sub, inner_sub_right]

/-- Hayashi, **Lemma 2.4 (d)** (p. 93): `xₙ →d x` and `Aₙ →p A` with `A` nonsingular give
`xₙ'Aₙ⁻¹xₙ →d x'A⁻¹x`. -/
theorem lemma_2_4_d [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {A : ℕ → Ω → Matrix ι ι ℝ}
    {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (X n ω) (mulVecE (A n ω)⁻¹ (X n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (X n ω) (mulVecE (A n ω)⁻¹ (X n ω))) atTop
      (fun ω => inner ℝ (X' ω) (mulVecE A₀⁻¹ (X' ω))) (fun _ => P) P' :=
  slutsky_quadForm hX (cmt_plimMat_inv hA hA₀) hm

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The delta method and the smooth function model (Hansen §§6.5–6.6, pp. 159; Hayashi
Lemma 2.5, pp. 93–94)

* `theorem_6_8`: if `√n(μ̂ₙ − μ) →d ξ` and `g` is (Fréchet) differentiable **at** `μ` with
  derivative `G'`, then `√n(g(μ̂ₙ) − g(μ)) →d G'ξ`. Hansen assumes `g` continuously
  differentiable near `μ`, Hayashi continuous first derivatives; differentiability at the point
  suffices. The proof replaces the mean value theorem by the definition of the derivative: the
  remainder `r(x) = g(x) − g(μ) − G'(x − μ)` satisfies `‖r(x)‖ ≤ ψ(x)‖x − μ‖` with
  `ψ(x) → 0 = ψ(μ)`, so `√n r(μ̂ₙ) = o_p(1) O_p(1)`.
* `theorem_6_8_gaussian`: Hansen (6.5), `ξ ~ N(0, V) ⇒ √n(g(μ̂ₙ) − g(μ)) →d N(0, G'VG)`.
* `lemma_2_5`: Hayashi's statement (continuously differentiable `a`), and
  `lemma_2_5_mvt_false`: the vector mean value theorem used in Hayashi's proof is false for
  `r > 1` (`a(t) = (cos t, sin t)` on `[0, 2π]`), see `docs/corrections.md`.
* `delta_method_real`: the scalar delta method with a normal limit (for Hayashi Review
  Question 2.1.5).
* `theorem_6_9`, `theorem_6_10`: the smooth function model `θ̂ = g(n⁻¹ ∑ h(Yᵢ))`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The remainder bound behind the delta method: `‖r‖ ≤ (‖x − μ‖⁻¹ ‖r‖) ‖x − μ‖` whenever
`r = 0` at `x = μ`. -/
theorem delta_remainder_le {x μ : E} {r : F} (hr : x = μ → r = 0) :
    ‖r‖ ≤ (‖x - μ‖⁻¹ * ‖r‖) * ‖x - μ‖ := by
  rcases eq_or_ne x μ with h | h
  · simp [hr h]
  · have hn : ‖x - μ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- **Theorem 6.8** (Hansen, p. 159), the delta method (6.4), and Hayashi **Lemma 2.5**
(p. 93): if `√n(μ̂ₙ − μ) →d ξ` and `g` is differentiable at `μ` with derivative `G'`, then
`√n(g(μ̂ₙ) − g(μ)) →d G'ξ`. Only differentiability at `μ` is assumed (Hansen: continuously
differentiable in a neighbourhood). -/
theorem theorem_6_8 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {μhat : ℕ → Ω → E} {μ : E} {ξ : Ω' → E}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (μhat n ω - μ)) atTop ξ
      (fun _ => P) P')
    {g : E → F} {G : E →L[ℝ] F} (hg : HasFDerivAt g G μ)
    (hm : ∀ n, AEMeasurable (fun ω => g (μhat n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ)) atTop
      (fun ω => G (ξ ω)) (fun _ => P) P' := by
  have hcons : TendstoInMeasure P μhat atTop (fun _ => μ) :=
    stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution h
  set ψ : E → ℝ := fun x => ‖x - μ‖⁻¹ * ‖g x - g μ - G (x - μ)‖ with hψ
  have hψc : ContinuousAt ψ μ := by
    have h0 : ψ μ = 0 := by simp [hψ]
    rw [ContinuousAt, h0]
    exact hasFDerivAt_iff_tendsto.1 hg
  have hu : TendstoInMeasure P (fun n ω => ψ (μhat n ω)) atTop 0 := by
    have h1 := theorem_6_6 hcons hψc
    have h0 : ψ μ = 0 := by simp [hψ]
    rw [h0] at h1
    exact h1
  have hv : IsOpOne P (fun (n : ℕ) ω => ‖Real.sqrt n • (μhat n ω - μ)‖) := fun ε hε =>
    ((stochorder_isOpOne_of_tendstoInDistribution h) ε hε).imp fun M hM => by simpa using hM
  have hR := stochorder_isop_of_norm_le_mul
    (W := fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ - G (μhat n ω - μ))) hu hv
    fun n ω => by
      rw [abs_norm, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hle := delta_remainder_le (x := μhat n ω) (μ := μ)
        (r := g (μhat n ω) - g μ - G (μhat n ω - μ)) fun hx => by simp [hx]
      calc Real.sqrt n * ‖g (μhat n ω) - g μ - G (μhat n ω - μ)‖
          ≤ Real.sqrt n * ((‖μhat n ω - μ‖⁻¹ * ‖g (μhat n ω) - g μ - G (μhat n ω - μ)‖) *
            ‖μhat n ω - μ‖) := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
        _ ≤ |ψ (μhat n ω)| * (Real.sqrt n * ‖μhat n ω - μ‖) := by
            rw [abs_of_nonneg (by positivity)]
            exact le_of_eq (by ring)
  have hlin := h.continuous_comp G.continuous
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlin ?_ fun n =>
    ((hm n).sub aemeasurable_const).const_smul _
  refine hR.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, Function.comp_apply, map_sub, map_smul, smul_sub]

/-- **Theorem 6.8** (Hansen, p. 159), (6.5): if `√n(μ̂ₙ − μ) →d N(0, V)` and `g` is
differentiable at `μ` with derivative the matrix `G'` (`Gt` here), then
`√n(g(μ̂ₙ) − g(μ)) →d N(0, G'VG)`; Hayashi, Lemma 2.5 "in particular" (p. 94). -/
theorem theorem_6_8_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μhat : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef)
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (μhat n ω - μ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} (hg : HasFDerivAt g G μ)
    {Gt : Matrix κ ι ℝ} (hG : ∀ x, G x = mulVecE Gt x)
    (hm : ∀ n, AEMeasurable (fun ω => g (μhat n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (Gt * V * Gt.transpose)) := by
  have h1 := theorem_6_8 h hg hm
  have hGe : (fun z => G (id z)) = mulVecE Gt := funext fun z => hG z
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨G.continuous.aemeasurable, ?_⟩
  rw [hGe]
  exact slutsky_map_multivariateGaussian_mulVecE Gt hV

/-- Hayashi, **Lemma 2.5** (the "delta method", pp. 93–94), as stated: `xₙ →p β`,
`√n(xₙ − β) →d z`, and `a` with continuous first derivatives give
`√n(a(xₙ) − a(β)) →d A(β)z`, `A(β) = ∂a(β)/∂β'`. (The hypothesis `xₙ →p β` is implied by the
second one, Review Question 2.1.4.) -/
theorem lemma_2_5 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {x : ℕ → Ω → E} {β : E} {z : Ω' → E}
    (_hx : TendstoInMeasure P x atTop (fun _ => β))
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (x n ω - β)) atTop z
      (fun _ => P) P')
    (hxm : ∀ n, AEMeasurable (x n) P) {a : E → F} (ha : ContDiff ℝ 1 a) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a (x n ω) - a β)) atTop
      (fun ω => fderiv ℝ a β (z ω)) (fun _ => P) P' :=
  theorem_6_8 h ((ha.differentiable one_ne_zero) β).hasFDerivAt fun n =>
    ha.continuous.measurable.comp_aemeasurable (hxm n)

/-- Hayashi, proof of **Lemma 2.5** (p. 94): the vector mean value theorem invoked there ("there
exists `yₙ` between `xₙ` and `β` with `a(xₙ) − a(β) = A(yₙ)(xₙ − β)`") is false for vector-valued
`a`: for `a(t) = (cos t, sin t)`, with derivative `A(t) = (−sin t, cos t)`, no `y` at all
satisfies `a(2π) − a(0) = A(y)(2π − 0)`. (The lemma itself is true: `lemma_2_5`.) -/
theorem lemma_2_5_mvt_false :
    (∀ y : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t)) (-Real.sin y, Real.cos y) y) ∧
      ¬ ∃ y : ℝ, (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) - (Real.cos 0, Real.sin 0) =
        (2 * Real.pi - 0) • (-Real.sin y, Real.cos y) := by
  refine ⟨fun y => (Real.hasDerivAt_cos y).prodMk (Real.hasDerivAt_sin y), ?_⟩
  rintro ⟨y, hy⟩
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, sub_self,
    sub_zero, Prod.smul_mk, smul_eq_mul] at hy
  rw [Prod.ext_iff] at hy
  simp only [Prod.fst_zero, Prod.snd_zero] at hy
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hs : Real.sin y = 0 := by
    have := hy.1.symm
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hpi
  have hc : Real.cos y = 0 := by
    have := hy.2.symm
    rw [mul_eq_zero] at this
    exact this.resolve_left hpi
  have h1 := Real.sin_sq_add_cos_sq y
  rw [hs, hc] at h1
  norm_num at h1

/-- The scalar delta method with a normal limit (Hansen (6.5) and Hayashi Lemma 2.5 for `K = r =
1`): if `√n(xₙ − μ) →d N(0, v)` and `g` has derivative `d` at `μ`, then
`√n(g(xₙ) − g(μ)) →d N(0, d²v)` (e.g. Hayashi Review Question 2.1.5 with `g = 1/·`). -/
theorem delta_method_real {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    {v : NNReal}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (X n ω - μ)) atTop id
      (fun _ => P) (gaussianReal 0 v))
    {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d μ) (hm : ∀ n, AEMeasurable (fun ω => g (X n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (g (X n ω) - g μ)) atTop id
      (fun _ => P) (gaussianReal 0 (NNReal.mk (d ^ 2) (sq_nonneg d) * v)) := by
  have h1 := theorem_6_8 (μhat := X) (μ := μ) h hg.hasFDerivAt hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨by fun_prop, ?_⟩
  have he : (fun ω : ℝ => (ContinuousLinearMap.toSpanSingleton ℝ d) (id ω)) =
      (· * d) := by
    funext x
    simp
  rw [he, gaussianReal_map_mul_const, mul_zero]

/-- **Theorem 6.9** (Hansen, p. 159), the smooth function model, consistency: if `Yᵢ` are
i.i.d., `E‖h(Y)‖ < ∞` and `g` is continuous at `μ = E h(Y)`, then
`θ̂ = g(n⁻¹ ∑ h(Yᵢ)) →p θ = g(μ)`. -/
theorem theorem_6_9 {T G H : Type*} [MeasurableSpace T] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [PseudoMetricSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → G} (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y 0 ω)) P) {g : G → H}
    (hg : ContinuousAt g (∫ ω, h (Y 0 ω) ∂P)) :
    TendstoInMeasure P (fun n ω => g (sampleMean (fun i ω => h (Y i ω)) n ω)) atTop
      (fun _ => g (∫ ω, h (Y 0 ω) ∂P)) :=
  theorem_6_6 (theorem_6_2 hY hh hint).1 hg

/-- **Theorem 6.10** (Hansen, p. 159), the smooth function model, asymptotic normality: if `Yᵢ`
are i.i.d., `E‖h(Y)‖² < ∞`, and `g` is (measurable and) differentiable at `μ = E h(Y)` with
derivative the matrix `G'` (`Gt`), then `√n(θ̂ − θ) →d N(0, G'VG)`,
`V = E[(h(Y) − μ)(h(Y) − μ)']`. Hansen assumes `G(u)` continuous near `μ`; differentiability at
`μ` suffices. -/
theorem theorem_6_10 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → EuclideanSpace ℝ ι} (hh : Measurable h)
    (hL : MemLp (fun ω => h (Y 0 ω)) 2 P) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hgm : Measurable g) {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    (hg : HasFDerivAt g G (∫ ω, h (Y 0 ω) ∂P)) {Gt : Matrix κ ι ℝ}
    (hG : ∀ x, G x = mulVecE Gt x) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
        (g (sampleMean (fun i ω => h (Y i ω)) n ω) - g (∫ ω, h (Y 0 ω) ∂P))) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Gt * covMat P (fun ω => h (Y 0 ω)) * Gt.transpose)) := by
  classical
  have hY' := hY.comp hh
  have hclt := theorem_6_3 hY' hL
  exact theorem_6_8_gaussian (clt_covMat_posSemidef hL) hclt hg hG fun n =>
    hgm.comp_aemeasurable (randomSample_measurable_sampleMean hY'.measurable n).aemeasurable

/-- Hayashi, p. 95: a consistent estimator `θ̂ₙ` of `θ` is *asymptotically normal*
(`√n`-consistent, CAN) with asymptotic variance `Avar(θ̂ₙ) = Σ` if `√n(θ̂ₙ − θ) →d N(0, Σ)`. -/
def IsAsymptoticallyNormal {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (θhat : ℕ → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (Vavar : Matrix ι ι ℝ) : Prop :=
  IsConsistent P θhat θ ∧ TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ))
    atTop id (fun _ => P) (multivariateGaussian 0 Vavar)

/-- Hayashi, p. 95 and Review Question 2.1.4: `√n(θ̂ₙ − θ) →d N(0, Σ)` already makes `θ̂ₙ`
consistent, hence CAN. -/
theorem delta_isAsymptoticallyNormal_of_tendstoInDistribution {ι : Type*} [Fintype ι] [DecidableEq
    ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} {Vavar : Matrix ι ι ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 Vavar)) :
    IsAsymptoticallyNormal P θhat θ Vavar :=
  ⟨stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution h, h⟩

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Convergence of moments and uniform integrability (Hansen §6.8, p. 161; Hayashi Lemma 2.1,
p. 91, and Analytical Exercise 1, p. 168)

* `moments_lintegral_norm_le_liminf`, `theorem_6_12`: if `Zₙ →d Z` then `E‖Z‖ ≤ liminf E‖Zₙ‖`; in
  particular `E‖Zₙ‖ ≤ C` gives `E‖Z‖ ≤ C` (truncation `min(‖z‖, k)` and monotone convergence).
* `AsympUI`: Hansen Definition 6.4, `lim_{M→∞} limsup_n E[‖Zₙ‖ 1{‖Zₙ‖ > M}] = 0`.
* `theorem_6_13`: `E‖Zₙ‖^{1+δ} ≤ C < ∞` for all `n` implies asymptotic uniform integrability.
* `theorem_6_14_real`, `theorem_6_14`: `Zₙ →d Z` and `Zₙ` asymptotically uniformly integrable
  give `E Zₙ → E Z` (real variables, and random vectors element by element).
* `lemma_2_1`: Hayashi's Lemma 2.1 corrected — if `zₙ →d z`, `zₙˢ` is asymptotically uniformly
  integrable and `E zₙˢ → αₛ`, then `αₛ = E zˢ`; `lemma_2_1_printed_false`: without uniform
  integrability the printed lemma fails (`zₙ = n` with probability `1/n`, else `0`).
* `moments_exercise_2_1`: Hayashi's Analytical Exercise 1 (`zₙ = n²` with probability `1/n`):
  `plim zₙ = 0` but `E zₙ = n → ∞`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The truncated norm `min(‖x‖, k)` as a bounded continuous function. -/
theorem moments_exists_trunc (k : ℝ≥0) :
    ∃ f : E →ᵇ ℝ≥0, ∀ x, (f x : ℝ≥0∞) = min ‖x‖ₑ (k : ℝ≥0∞) := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => min ‖x‖₊ k, by fun_prop⟩ k
    fun x y => ?_, fun x => ?_⟩
  · simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
    have h1 : ((min ‖x‖₊ k : ℝ≥0) : ℝ) ≤ k := by exact_mod_cast min_le_right _ _
    have h2 : ((min ‖y‖₊ k : ℝ≥0) : ℝ) ≤ k := by exact_mod_cast min_le_right _ _
    rw [abs_le]
    constructor <;> linarith [NNReal.coe_nonneg (min ‖x‖₊ k), NNReal.coe_nonneg (min ‖y‖₊ k)]
  · simp [ENNReal.coe_min, enorm]

/-- Fatou's lemma for convergence in distribution: if `Zₙ →d Z` then
`E‖Z‖ ≤ liminf E‖Zₙ‖` (in `[0, ∞]`). -/
theorem moments_lintegral_norm_le_liminf {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → E} {Z' : Ω' → E}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') :
    ∫⁻ ω, ‖Z' ω‖ₑ ∂P' ≤ liminf (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ∂P) atTop := by
  have hk : ∀ k : ℕ, ∫⁻ ω, min ‖Z' ω‖ₑ (k : ℝ≥0∞) ∂P' ≤
      liminf (fun n => ∫⁻ ω, ‖Z n ω‖ₑ ∂P) atTop := by
    intro k
    obtain ⟨f, hf₀⟩ := moments_exists_trunc (E := E) (k : ℝ≥0)
    have hf : ∀ x, (f x : ℝ≥0∞) = min ‖x‖ₑ (k : ℝ≥0∞) := fun x => by
      rw [hf₀]
      simp
    have ht := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h.tendsto) f
    simp only [ProbabilityMeasure.coe_mk] at ht
    rw [lintegral_map' (by fun_prop) h.aemeasurable_limit] at ht
    have ht' : Tendsto (fun n => ∫⁻ ω, (f (Z n ω) : ℝ≥0∞) ∂P) atTop
        (𝓝 (∫⁻ ω, (f (Z' ω) : ℝ≥0∞) ∂P')) := by
      refine ht.congr fun n => ?_
      rw [lintegral_map' (by fun_prop) (h.forall_aemeasurable n)]
    simp only [hf] at ht'
    rw [← ht'.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    exact lintegral_mono fun ω => min_le_left _ _
  have hsup : ∫⁻ ω, ‖Z' ω‖ₑ ∂P' = ⨆ k : ℕ, ∫⁻ ω, min ‖Z' ω‖ₑ (k : ℝ≥0∞) ∂P' := by
    rw [← lintegral_iSup' (fun k => h.aemeasurable_limit.enorm.min aemeasurable_const)
      (Eventually.of_forall fun ω k l hkl => min_le_min le_rfl (by exact_mod_cast hkl))]
    refine lintegral_congr fun ω => le_antisymm ?_ (iSup_le fun k => min_le_left _ _)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖Z' ω‖
    refine le_iSup_of_le k (le_min le_rfl ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk.le
  rw [hsup]
  exact iSup_le hk

/-- **Theorem 6.12** (Hansen, p. 161): if `Zₙ →d Z` and `E‖Zₙ‖ ≤ C` then `E‖Z‖ ≤ C`. -/
theorem theorem_6_12 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → E} {Z' : Ω' → E}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') {C : ℝ≥0∞}
    (hC : ∀ n, ∫⁻ ω, ‖Z n ω‖ₑ ∂P ≤ C) : ∫⁻ ω, ‖Z' ω‖ₑ ∂P' ≤ C :=
  (moments_lintegral_norm_le_liminf h).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall hC))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Definition 6.4** (Hansen, p. 161): `Zₙ` is *uniformly integrable as `n → ∞`* if
`lim_{M→∞} limsup_{n→∞} E[‖Zₙ‖ 1{‖Zₙ‖ > M}] = 0`. -/
def AsympUI (P : Measure Ω) (Z : ℕ → Ω → E) : Prop :=
  Tendsto (fun M : ℝ => limsup (fun n => ∫⁻ ω, {ω | M < ‖Z n ω‖}.indicator
    (fun ω => ‖Z n ω‖ₑ) ω ∂P) atTop) atTop (𝓝 0)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound behind Theorem 6.13: `‖z‖ 1{‖z‖ > M} ≤ ‖z‖^{1+δ} / M^δ`. -/
theorem moments_indicator_le {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (z : E) :
    {x : E | M < ‖x‖}.indicator (fun x => ‖x‖ₑ) z ≤
      ENNReal.ofReal (‖z‖ ^ (1 + δ)) * (ENNReal.ofReal (M ^ δ))⁻¹ := by
  by_cases hz : M < ‖z‖
  · rw [Set.indicator_of_mem (show z ∈ {x : E | M < ‖x‖} from hz), ← ofReal_norm,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hM δ),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz0 : 0 < ‖z‖ := hM.trans hz
    rw [Real.rpow_add hz0, Real.rpow_one, mul_assoc]
    have h1 : 1 ≤ ‖z‖ ^ δ * (M ^ δ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hM δ)]
      exact Real.rpow_le_rpow hM.le hz.le hδ.le
    nlinarith
  · rw [Set.indicator_of_notMem (show z ∉ {x : E | M < ‖x‖} from hz)]
    exact zero_le

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Theorem 6.13** (Hansen, p. 161): if `E‖Zₙ‖^{1+δ} ≤ C < ∞` for all `n` and some `δ > 0`,
then `Zₙ` is uniformly integrable as `n → ∞`. -/
theorem theorem_6_13 {P : Measure Ω} {Z : ℕ → Ω → E} {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0∞}
    (hCt : C ≠ ∞) (hC : ∀ n, ∫⁻ ω, ENNReal.ofReal (‖Z n ω‖ ^ (1 + δ)) ∂P ≤ C) :
    AsympUI P Z := by
  have hlim : Tendsto (fun M : ℝ => C * (ENNReal.ofReal (M ^ δ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ δ)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hδ)
    have h3 := tendsto_inv_iff.2 h1
    rw [ENNReal.inv_top] at h3
    have h2 := ENNReal.Tendsto.const_mul h3 (Or.inr hCt)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  calc ∫⁻ ω, {ω | M < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (‖Z n ω‖ ^ (1 + δ)) * (ENNReal.ofReal (M ^ δ))⁻¹ ∂P := by
        refine lintegral_mono fun ω => ?_
        have := moments_indicator_le (E := E) hM hδ (Z n ω)
        simpa [Set.indicator] using this
    _ = (∫⁻ ω, ENNReal.ofReal (‖Z n ω‖ ^ (1 + δ)) ∂P) * (ENNReal.ofReal (M ^ δ))⁻¹ :=
        lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity))
    _ ≤ C * (ENNReal.ofReal (M ^ δ))⁻¹ := mul_le_mul_left (hC n) _

omit [MeasurableSpace E] [BorelSpace E] in
/-- Asymptotic uniform integrability bounds the first moments eventually:
`E‖Zₙ‖ ≤ M + 1 < ∞` for all large `n`. -/
theorem AsympUI.eventually_lintegral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} (hUI : AsympUI P Z) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ᶠ n in atTop, ∫⁻ ω, ‖Z n ω‖ₑ ∂P ≤ B := by
  obtain ⟨M, hM1, hM0⟩ :=
    ((hUI.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨ENNReal.ofReal M + 1, by finiteness, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hM1] with n hn
  calc ∫⁻ ω, ‖Z n ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal M + {ω | M < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : M < ‖Z n ω‖
        · rw [Set.indicator_of_mem (show ω ∈ {ω | M < ‖Z n ω‖} from hω)]
          exact le_add_self
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < ‖Z n ω‖} from hω), add_zero,
            ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (not_lt.1 hω)
    _ = ENNReal.ofReal M + ∫⁻ ω, {ω | M < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal M + 1 := add_le_add le_rfl hn.le

/-- Under convergence in distribution and asymptotic uniform integrability, the limit is
integrable and so are the `Zₙ` for large `n`. -/
theorem AsympUI.integrable [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → E} {Z' : Ω' → E}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') (hUI : AsympUI P Z) :
    Integrable Z' P' ∧ ∀ᶠ n in atTop, Integrable (Z n) P := by
  obtain ⟨B, hB, hev⟩ := hUI.eventually_lintegral_le
  refine ⟨⟨h.aemeasurable_limit.aestronglyMeasurable, ?_⟩, hev.mono fun n hn =>
    ⟨(h.forall_aemeasurable n).aestronglyMeasurable, lt_of_le_of_lt hn hB.lt_top⟩⟩
  exact lt_of_le_of_lt ((moments_lintegral_norm_le_liminf h).trans
    (liminf_le_of_frequently_le' hev.frequently)) hB.lt_top

/-- The clamp `max(−M, min(x, M))` and its error: `|x − clamp(x)| ≤ |x| 1{|x| > M}`. -/
theorem moments_clamp_err {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    ‖x - max (-M) (min x M)‖ₑ ≤ {y : ℝ | M < ‖y‖}.indicator (fun y => ‖y‖ₑ) x := by
  by_cases hx : M < ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | M < ‖y‖} from hx)]
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs] at hx ⊢
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      rw [min_eq_right hx.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg h0]
      linarith
    · rw [abs_of_neg h0] at hx
      rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_neg h0,
        abs_of_nonpos (by linarith)]
      linarith
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | M < ‖y‖} from hx)]
    simp only [Real.norm_eq_abs, not_lt, abs_le] at hx
    rw [min_eq_left hx.2, max_eq_right hx.1, sub_self, enorm_zero]

/-- The clamp as a bounded continuous function. -/
theorem moments_exists_clamp (M : ℝ) (hM : 0 ≤ M) :
    ∃ f : ℝ →ᵇ ℝ, ∀ x, f x = max (-M) (min x M) := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => max (-M) (min x M), by fun_prop⟩
    (2 * M) fun x y => ?_, fun x => rfl⟩
  simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
  constructor <;>
  · have := le_max_left (-M) (min x M)
    have := le_max_left (-M) (min y M)
    have := max_le (by linarith : -M ≤ M) (min_le_right x M)
    have := max_le (by linarith : -M ≤ M) (min_le_right y M)
    linarith

/-- **Theorem 6.14** (Hansen, p. 161) for real random variables: if `Zₙ →d Z` and `Zₙ` is
uniformly integrable as `n → ∞`, then `Z` is integrable and `E Zₙ → E Z`. -/
theorem theorem_6_14_real {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ}
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') (hUI : AsympUI P Z) :
    Integrable Z' P' ∧ Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Z' ω ∂P')) := by
  obtain ⟨hZ'i, hZi⟩ := AsympUI.integrable h hUI
  refine ⟨hZ'i, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hMη, hM0⟩ := ((hUI.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη0))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  set Tl : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ ω, {ω | M < ‖Z n ω‖}.indicator (fun ω => ‖Z n ω‖ₑ) ω ∂P with hTl
  obtain ⟨φ, hφ⟩ := moments_exists_clamp M hM0
  have hφc := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).1 h φ
  have hφP : ∀ n, Integrable (fun ω => φ (Z n ω)) P := fun n =>
    (φ.integrable (P.map (Z n))).comp_aemeasurable (h.forall_aemeasurable n)
  have hφP' : Integrable (fun ω => φ (Z' ω)) P' :=
    (φ.integrable (P'.map Z')).comp_aemeasurable h.aemeasurable_limit
  -- the error of the clamp for `Zₙ`
  have herr : ∀ n, Integrable (Z n) P → Tl n ≠ ∞ →
      ‖∫ ω, Z n ω ∂P - ∫ ω, φ (Z n ω) ∂P‖ ≤ (Tl n).toReal := by
    intro n hn hfin
    rw [← integral_sub hn (hφP n)]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hfin ?_)
    refine lintegral_mono fun ω => ?_
    rw [ofReal_norm, hφ]
    exact moments_clamp_err hM0 (Z n ω)
  -- the error of the clamp for the limit, by Fatou for convergence in distribution
  have hW := h.continuous_comp (g := fun x => x - φ x) (continuous_id.sub φ.continuous)
  have hJ : ∫⁻ ω, ‖Z' ω - φ (Z' ω)‖ₑ ∂P' < ENNReal.ofReal η := by
    refine lt_of_le_of_lt (moments_lintegral_norm_le_liminf hW) (lt_of_le_of_lt ?_ hMη)
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans liminf_le_limsup
    refine lintegral_mono fun ω => ?_
    simp only [Function.comp_apply]
    rw [hφ]
    exact moments_clamp_err hM0 (Z n ω)
  have herr' : ‖∫ ω, φ (Z' ω) ∂P' - ∫ ω, Z' ω ∂P'‖ < η := by
    rw [norm_sub_rev, ← integral_sub hZ'i hφP']
    refine lt_of_le_of_lt (norm_integral_le_lintegral_norm _) ?_
    simp_rw [ofReal_norm]
    exact ENNReal.toReal_lt_of_lt_ofReal hJ
  have hev : ∀ᶠ n in atTop, Tl n < ENNReal.ofReal η ∧ Integrable (Z n) P ∧
      dist (∫ ω, φ (Z n ω) ∂P) (∫ ω, φ (Z' ω) ∂P') < η :=
    (eventually_lt_of_limsup_lt hMη).and (hZi.and (Metric.tendsto_nhds.1 hφc η hη0))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have h1' : (Tl n).toReal < η := ENNReal.toReal_lt_of_lt_ofReal h1
  have e1 := herr n h2 (ne_top_of_lt h1)
  rw [dist_eq_norm] at h3 ⊢
  calc ‖∫ ω, Z n ω ∂P - ∫ ω, Z' ω ∂P'‖
      = ‖(∫ ω, Z n ω ∂P - ∫ ω, φ (Z n ω) ∂P) + (∫ ω, φ (Z n ω) ∂P - ∫ ω, φ (Z' ω) ∂P') +
          (∫ ω, φ (Z' ω) ∂P' - ∫ ω, Z' ω ∂P')‖ := by ring_nf
    _ ≤ ‖∫ ω, Z n ω ∂P - ∫ ω, φ (Z n ω) ∂P‖ + ‖∫ ω, φ (Z n ω) ∂P - ∫ ω, φ (Z' ω) ∂P'‖ +
          ‖∫ ω, φ (Z' ω) ∂P' - ∫ ω, Z' ω ∂P'‖ := norm_add₃_le
    _ < η + η + η := by linarith
    _ = ε := by rw [hη]; ring

/-- **Theorem 6.14** (Hansen, p. 161): if the random vectors `Zₙ →d Z` and `Zₙ` is uniformly
integrable as `n → ∞`, then `Z` is integrable and `E Zₙ → E Z`. -/
theorem theorem_6_14 {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → EuclideanSpace ℝ ι}
    {Z' : Ω' → EuclideanSpace ℝ ι} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hUI : AsympUI P Z) :
    Integrable Z' P' ∧ Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Z' ω ∂P')) := by
  obtain ⟨hZ'i, hZi⟩ := AsympUI.integrable h hUI
  refine ⟨hZ'i, ?_⟩
  have hcoord : ∀ i, Tendsto (fun n => ∫ ω, Z n ω i ∂P) atTop (𝓝 (∫ ω, Z' ω i ∂P')) := by
    intro i
    have hi := h.continuous_comp (g := fun x : EuclideanSpace ℝ ι => x i)
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
    refine (theorem_6_14_real hi ?_).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUI
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun M => ?_)
    refine limsup_le_limsup (Eventually.of_forall fun n => lintegral_mono fun ω => ?_)
    have hle : ‖Z n ω i‖ ≤ ‖Z n ω‖ := PiLp.norm_apply_le (Z n ω) i
    by_cases hω : M < ‖Z n ω i‖
    · simp only [Function.comp_apply]
      rw [Set.indicator_of_mem (show ω ∈ {ω | M < ‖Z n ω i‖} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | M < ‖Z n ω‖} from hω.trans_le hle)]
      exact enorm_le_iff_norm_le.2 hle
    · simp only [Function.comp_apply]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | M < ‖Z n ω i‖} from hω)]
      exact zero_le
  have hpi : Tendsto (fun n => WithLp.ofLp (∫ ω, Z n ω ∂P)) atTop
      (𝓝 (WithLp.ofLp (∫ ω, Z' ω ∂P'))) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [show WithLp.ofLp (∫ ω, Z' ω ∂P') i = ∫ ω, Z' ω i ∂P' from
      clt_integral_euclidean_apply hZ'i i]
    refine (hcoord i).congr' ?_
    filter_upwards [hZi] with n hn
    exact (clt_integral_euclidean_apply hn i).symm
  have := ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).tendsto _).comp hpi
  simpa [Function.comp_def] using this

/-- Hayashi, **Lemma 2.1** (p. 91), corrected: if `zₙ →d z`, `zₙˢ` is uniformly integrable as
`n → ∞` (e.g. `sup E|zₙ|^{s+δ} < ∞`, Hansen Theorem 6.13) and the `s`-th moments
`αₛₙ = E zₙˢ → αₛ`, then `αₛ` is the `s`-th moment of `z` (Hansen Theorem 6.14). As printed,
without uniform integrability, the lemma is false (`lemma_2_1_printed_false`). -/
theorem lemma_2_1 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ} {Z' : Ω' → ℝ} (s : ℕ)
    (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hUI : AsympUI P fun n ω => Z n ω ^ s) {α : ℝ}
    (hα : Tendsto (fun n => ∫ ω, Z n ω ^ s ∂P) atTop (𝓝 α)) :
    Integrable (fun ω => Z' ω ^ s) P' ∧ α = ∫ ω, Z' ω ^ s ∂P' := by
  have hs := h.continuous_comp (g := fun x : ℝ => x ^ s) (continuous_pow s)
  obtain ⟨hi, ht⟩ := theorem_6_14_real hs hUI
  exact ⟨hi, tendsto_nhds_unique hα ht⟩

/-- The cut point `1/n` of the unit interval (`0` for `n = 0`). -/
noncomputable def moments_cut (n : ℕ) : I :=
  ⟨(n : ℝ)⁻¹, inv_nonneg.2 (Nat.cast_nonneg n), Nat.cast_inv_le_one n⟩

/-- On `([0, 1], Lebesgue)`, `zₙ = nᵏ` on `[0, 1/n]` and `0` otherwise, i.e. `zₙ = nᵏ` with
probability `1/n` (Hayashi's examples: `k = 1` for Lemma 2.1, `k = 2` for Analytical
Exercise 1). -/
noncomputable def moments_cex (k n : ℕ) (ω : I) : ℝ :=
  (Set.Iic (moments_cut n)).indicator (fun _ => (n : ℝ) ^ k) ω

/-- `E zₙ = nᵏ · (1/n)`. -/
theorem moments_cex_integral (k n : ℕ) :
    ∫ ω, moments_cex k n ω = (n : ℝ) ^ k * (n : ℝ)⁻¹ := by
  have hc : ((moments_cut n : I) : ℝ) = (n : ℝ)⁻¹ := rfl
  rw [show (fun ω => moments_cex k n ω) = (Set.Iic (moments_cut n)).indicator
    (fun _ => (n : ℝ) ^ k) from rfl, integral_indicator_const _ measurableSet_Iic,
    measureReal_def, unitInterval.volume_Iic, hc, ENNReal.toReal_ofReal (inv_nonneg.2
    (Nat.cast_nonneg n)), smul_eq_mul, mul_comm]

/-- `zₙ →p 0` (the probability of the nonzero value `1/n` tends to zero). -/
theorem moments_cex_tendstoInMeasure (k : ℕ) :
    TendstoInMeasure volume (moments_cex k) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  calc volume {ω | ε ≤ dist (moments_cex k n ω) ((0 : I → ℝ) ω)}
      ≤ volume (Set.Iic (moments_cut n)) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        have h0 : moments_cex k n ω = 0 := Set.indicator_of_notMem hn _
        simp only [Set.mem_ofPred_eq, h0, Pi.zero_apply, dist_self] at hω
        linarith
    _ = ENNReal.ofReal (n : ℝ)⁻¹ := unitInterval.volume_Iic _

/-- `zₙ →d 0`. -/
theorem moments_cex_tendstoInDistribution (k : ℕ) :
    TendstoInDistribution (moments_cex k) atTop (fun _ => (0 : ℝ))
      (fun _ => (volume : Measure I)) (volume : Measure I) :=
  modes_tendstoInDistribution_of_tendstoInMeasure (moments_cex_tendstoInMeasure k) fun _ =>
    (measurable_const.indicator measurableSet_Iic).aemeasurable

/-- Hayashi, **Lemma 2.1** (p. 91) is false as printed: for `zₙ = n` with probability `1/n`
(else `0`), `zₙ →d z = 0` and the first moments `α₁ₙ = E zₙ → α₁ = 1` (finite), but `α₁ = 1` is
not the first moment `E z = 0` of the limit. The sequence is not uniformly integrable, which
is the hypothesis `lemma_2_1` adds. -/
theorem lemma_2_1_printed_false :
    TendstoInDistribution (moments_cex 1) atTop (fun _ => (0 : ℝ))
      (fun _ => (volume : Measure I)) (volume : Measure I) ∧
      Tendsto (fun n => ∫ ω, moments_cex 1 n ω ^ 1) atTop (𝓝 1) ∧
      ∫ _ω : I, (0 : ℝ) ^ 1 ≠ 1 ∧ ¬ AsympUI volume (fun n ω => moments_cex 1 n ω ^ 1) := by
  have ht : Tendsto (fun n => ∫ ω, moments_cex 1 n ω ^ 1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    simp only [pow_one]
    rw [moments_cex_integral, pow_one, mul_inv_cancel₀ hn']
  refine ⟨moments_cex_tendstoInDistribution 1, ht, by simp, fun hUI => ?_⟩
  have := (lemma_2_1 1 (moments_cex_tendstoInDistribution 1) hUI ht).2
  simp at this

/-- Hayashi, **Analytical Exercise 1** of Chapter 2 (p. 168, from Amemiya's Example 3.4.2):
for `zₙ = n²` with probability `1/n` (else `0`), `plim zₙ = 0` but `E zₙ = n → ∞`. -/
theorem moments_exercise_2_1 :
    TendstoInMeasure volume (moments_cex 2) atTop 0 ∧
      (∀ n, ∫ ω, moments_cex 2 n ω = n) ∧
      Tendsto (fun n => ∫ ω, moments_cex 2 n ω) atTop atTop := by
  have he : ∀ n, ∫ ω, moments_cex 2 n ω = n := by
    intro n
    rw [moments_cex_integral]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  refine ⟨moments_cex_tendstoInMeasure 2, he, ?_⟩
  simp_rw [he]
  exact tendsto_natCast_atTop_atTop

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lindeberg–Feller central limit theorem for triangular arrays (Hansen §6.4, p. 158;
Hayashi Appendix 2.A, p. 165)

Row `n` of a triangular array is a finite family `Xₙₖ` (`k` in a finite type `ιₙ`, e.g.
`Fin rₙ`) of independent, square-integrable, mean-zero real random variables under a probability
measure `Pₙ`. If the row variances `Σₖ E Xₙₖ²` converge to `v` and the **Lindeberg condition**
`Σₖ E[Xₙₖ² 1{|Xₙₖ| ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Xₙₖ →d N(0, v)`.

The proof is the classical characteristic-function argument (no martingale theory: the
martingale-array CLT of `LimitTheorems` needs one filtration across all rows and almost sure
hypotheses, which an array of independent rows does not supply).

* `lindeberg_norm_exp_remainder_le`: `|e^{iy} − 1 − iy + y²/2| ≤ 4|y|³` and `≤ 4y²`.
* `lindeberg_norm_prod_sub_prod_le`: `|Π aₖ − Π bₖ| ≤ Σ |aₖ − bₖ|` for `|aₖ|, |bₖ| ≤ 1`.
* `lindeberg_norm_charFun_sub_le`: for mean zero and variance `σ²`,
  `|φ(t) − (1 − t²σ²/2)| ≤ 4(|t|³ ε σ² + t² E[X² 1{|X| ≥ ε}])`.
* `lindeberg_variance_le`: `σ² ≤ ε² + E[X² 1{|X| ≥ ε}]` (so the Lindeberg condition makes the
  largest variance in a row negligible).
* `lindeberg_clt`: the Lindeberg–Feller theorem (any limit variance `v ≥ 0`, rows of any finite
  size, a different probability measure for each row).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second-order Taylor remainder of `e^{iy}`: `|e^{iy} − (1 + iy − y²/2)| ≤ 4|y|³` and
`≤ 4y²` for every real `y`. -/
theorem lindeberg_norm_exp_remainder_le (y : ℝ) :
    ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * |y| ^ 3 ∧
      ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * y ^ 2 := by
  have hnorm : ‖(y : ℂ) * I‖ = |y| := by simp
  rcases le_or_gt |y| 1 with hy | hy
  · have hb := Complex.exp_bound (x := (y : ℂ) * I) (by rw [hnorm]; exact hy) (n := 3)
      (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, ((y : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + y * I - ((y ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add, mul_pow,
        I_sq]
      push_cast
      ring
    rw [hsum, hnorm] at hb
    have h3 : |y| ^ 3 * (((3 : ℕ).succ : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) ≤
        |y| ^ 3 := by
      have : (((3 : ℕ).succ : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) ≤ 1 := by
        norm_num [Nat.factorial]
      exact mul_le_of_le_one_right (by positivity) this
    have hab : |y| ^ 3 ≤ y ^ 2 := by
      rw [← sq_abs y, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hy
    have h0 : 0 ≤ |y| ^ 3 := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h1 : ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * y ^ 2 := by
      have hy2 : 1 ≤ y ^ 2 := by
        rw [← sq_abs]; nlinarith
      have hya : |y| ≤ y ^ 2 := by
        rw [← sq_abs]; nlinarith
      calc ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖
          ≤ ‖Complex.exp (y * I)‖ + ‖(1 : ℂ)‖ + ‖(y : ℂ) * I‖ + ‖((y ^ 2 / 2 : ℝ) : ℂ)‖ := by
            have e : Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ)) =
                Complex.exp (y * I) - 1 - y * I + ((y ^ 2 / 2 : ℝ) : ℂ) := by ring
            rw [e]
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
            exact norm_sub_le _ _
        _ = 1 + 1 + |y| + y ^ 2 / 2 := by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one, hnorm, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)]
        _ ≤ 4 * y ^ 2 := by nlinarith
    refine ⟨h1.trans ?_, h1⟩
    have : y ^ 2 ≤ |y| ^ 3 := by
      rw [← sq_abs y, pow_succ]
      exact le_mul_of_one_le_right (by positivity) hy.le
    linarith

/-- `|Π aₖ − Π bₖ| ≤ Σ |aₖ − bₖ|` for complex numbers with `|aₖ|, |bₖ| ≤ 1`. -/
theorem lindeberg_norm_prod_sub_prod_le {κ : Type*} (s : Finset κ) (a b : κ → ℂ)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hA : ‖∏ k ∈ s, a k‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => ha k
    have e : a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k =
        (a j - b j) * ∏ k ∈ s, a k + b j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) := by ring
    rw [e]
    calc ‖(a j - b j) * ∏ k ∈ s, a k + b j * (∏ k ∈ s, a k - ∏ k ∈ s, b k)‖
        ≤ ‖a j - b j‖ * 1 + 1 * ∑ k ∈ s, ‖a k - b k‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; gcongr
          · rw [norm_mul]; gcongr; exact hb j
      _ = _ := by ring

/-- For `0 ≤ u ≤ 1`, `|(1 − u) − e^{−u}| ≤ u²`. -/
theorem lindeberg_abs_one_sub_sub_exp_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(1 - u) - Real.exp (-u)| ≤ u ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
  rw [abs_sub_comm, show Real.exp (-u) - (1 - u) = Real.exp (-u) - 1 - -u by ring]
  simpa using h

/-- The pointwise Lindeberg split: `|e^{ity} − 1 − ity + t²y²/2| ≤ 4(|t|³ ε y² + t² y² 1{|y| ≥ ε})`
for `ε > 0`. -/
theorem lindeberg_remainder_le_split (t y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖Complex.exp ((t * y : ℝ) * I) - (1 + (t * y : ℝ) * I - ((t * y) ^ 2 / 2 : ℝ))‖ ≤
      4 * (|t| ^ 3 * ε * y ^ 2 + t ^ 2 * {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) y) := by
  obtain ⟨h3, h2⟩ := lindeberg_norm_exp_remainder_le (t * y)
  have hA : 0 ≤ |t| ^ 3 * ε * y ^ 2 := by positivity
  by_cases hy : ε ≤ |y|
  · rw [Set.indicator_of_mem (show y ∈ {x : ℝ | ε ≤ |x|} from hy)]
    calc _ ≤ 4 * (t * y) ^ 2 := h2
      _ ≤ _ := by nlinarith
  · rw [Set.indicator_of_notMem (show y ∉ {x : ℝ | ε ≤ |x|} from hy), mul_zero, add_zero]
    refine h3.trans ?_
    have hy' : |y| ≤ ε := (not_le.1 hy).le
    rw [abs_mul, mul_pow, ← sq_abs y, show |y| ^ 3 = |y| * |y| ^ 2 by ring]
    have : |t| ^ 3 * (|y| * |y| ^ 2) ≤ |t| ^ 3 * (ε * |y| ^ 2) := by
      gcongr
    nlinarith

/-- Hansen, §6.4, p. 158 (the Taylor step of the Lindeberg CLT): for a square-integrable `X` with
mean zero and variance `σ² = E X²`, and any `ε > 0`,
`|φ_X(t) − (1 − t²σ²/2)| ≤ 4(|t|³ ε σ² + t² E[X² 1{|X| ≥ ε}])`. -/
theorem lindeberg_norm_charFun_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL2 : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ‖charFun (P.map X) t - ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ)‖ ≤
      4 * (|t| ^ 3 * ε * ∫ ω, X ω ^ 2 ∂P +
        t ^ 2 * ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω) ∂P) := by
  have hint1 : Integrable X P := hL2.integrable one_le_two
  have hint2 : Integrable (fun ω => X ω ^ 2) P := hL2.integrable_sq
  have hS : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint3 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) P := by
    have : (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) =
        (X ⁻¹' {x : ℝ | ε ≤ |x|}).indicator (fun ω => X ω ^ 2) := by
      funext ω; simp [Set.indicator]
    rw [this]
    exact hint2.indicator (hX hS)
  have hcont : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
  have hcf : charFun (P.map X) t = ∫ ω, Complex.exp ((t * X ω : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map hX.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext ω
    push_cast
    ring_nf
  set pol : Ω → ℂ := fun ω => 1 + (t * X ω : ℝ) * I - ((t * X ω) ^ 2 / 2 : ℝ) with hpol
  have hpolint : Integrable pol P := by
    refine ((integrable_const (1 : ℂ)).add ?_).sub ?_
    · exact ((hint1.const_mul t).ofReal (𝕜 := ℂ)).mul_const I
    · exact (((hint2.const_mul (t ^ 2 / 2)).congr (ae_of_all _ fun ω =>
        show t ^ 2 / 2 * X ω ^ 2 = (t * X ω) ^ 2 / 2 by ring)).ofReal (𝕜 := ℂ))
  have hpolval : ∫ ω, pol ω ∂P = ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ) := by
    have i1 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) * I) P :=
      ((hint1.const_mul t).ofReal (𝕜 := ℂ)).mul_const I
    have i2 : Integrable (fun ω => (((t * X ω) ^ 2 / 2 : ℝ) : ℂ)) P :=
      (((hint2.const_mul (t ^ 2 / 2)).congr (ae_of_all _ fun ω =>
        show t ^ 2 / 2 * X ω ^ 2 = (t * X ω) ^ 2 / 2 by ring)).ofReal (𝕜 := ℂ))
    have i01 : Integrable (fun ω => 1 + ((t * X ω : ℝ) : ℂ) * I) P :=
      (integrable_const _).add i1
    simp only [hpol]
    rw [integral_sub i01 i2, integral_add (integrable_const _) i1,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_const,
      integral_const_mul]
    have e2 : ∫ ω, (t * X ω) ^ 2 / 2 ∂P = t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
      rw [integral_div, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    rw [h0, e2]
    simp
  have hexpint : Integrable (fun ω => Complex.exp ((t * X ω : ℝ) * I)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Complex.continuous_exp.comp ((continuous_ofReal.comp continuous_id).mul
        continuous_const)).comp_aestronglyMeasurable
        ((measurable_const.mul hX).aemeasurable.aestronglyMeasurable)
    · rw [Complex.norm_exp_ofReal_mul_I]
  rw [hcf, ← hpolval, ← integral_sub hexpint hpolint]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbint : Integrable (fun ω => 4 * (|t| ^ 3 * ε * X ω ^ 2 +
      t ^ 2 * {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω))) P :=
    ((hint2.const_mul _).add (hint3.const_mul _)).const_mul 4
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hbint
    (ae_of_all _ fun ω => lindeberg_remainder_le_split t (X ω) hε)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hint2.const_mul _) (hint3.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Hansen, §6.4, p. 158: under the Lindeberg truncation, a variance is at most
`ε² + E[X² 1{|X| ≥ ε}]`. -/
theorem lindeberg_variance_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL2 : MemLp X 2 P) (ε : ℝ) :
    ∫ ω, X ω ^ 2 ∂P ≤ ε ^ 2 + ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω) ∂P := by
  have hint2 : Integrable (fun ω => X ω ^ 2) P := hL2.integrable_sq
  have hS : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint3 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) P := by
    have : (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) =
        (X ⁻¹' {x : ℝ | ε ≤ |x|}).indicator (fun ω => X ω ^ 2) := by
      funext ω; simp [Set.indicator]
    rw [this]
    exact hint2.indicator (hX hS)
  calc ∫ ω, X ω ^ 2 ∂P
      ≤ ∫ ω, (ε ^ 2 + {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) ∂P := by
        refine integral_mono hint2 ((integrable_const _).add hint3) fun ω => ?_
        by_cases hy : ε ≤ |X ω|
        · rw [Set.indicator_of_mem (show X ω ∈ {x : ℝ | ε ≤ |x|} from hy)]
          nlinarith [sq_nonneg ε]
        · rw [Set.indicator_of_notMem (show X ω ∉ {x : ℝ | ε ≤ |x|} from hy), add_zero]
          rw [← sq_abs (X ω)]
          have h1 : |X ω| < ε := not_le.1 hy
          nlinarith [abs_nonneg (X ω)]
    _ = _ := by
        rw [integral_add (integrable_const _) hint3, integral_const]
        simp

/-- The deterministic core of the Lindeberg–Feller theorem: if `‖aₖ‖ ≤ 1`, `σₖ² ≥ 0`,
`‖aₖ − (1 − t²σₖ²/2)‖ ≤ 4(|t|³ ε σₖ² + t² ℓₖ)` and `σₖ² ≤ ε² + ℓ`,
`Σ ℓₖ = ℓ`, `t²(ε² + ℓ)/2 ≤ 1`, then
`|Π aₖ − e^{−t² Σσₖ²/2}| ≤ 4(|t|³ ε Σσₖ² + t² ℓ) + t²(ε² + ℓ)/2 · t² Σσₖ²/2`. -/
theorem lindeberg_prod_bound {κ : Type*} [Fintype κ] (a : κ → ℂ) (σ2 ℓ : κ → ℝ) (t ε : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hσ0 : ∀ k, 0 ≤ σ2 k)
    (hak : ∀ k, ‖a k - ((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ)‖ ≤ 4 * (|t| ^ 3 * ε * σ2 k + t ^ 2 * ℓ k))
    (hσℓ : ∀ k, σ2 k ≤ ε ^ 2 + ∑ j, ℓ j) (hm : t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 ≤ 1) :
    ‖∏ k, a k - ((Real.exp (-(t ^ 2 * (∑ k, σ2 k) / 2)) : ℝ) : ℂ)‖ ≤
      4 * (|t| ^ 3 * ε * ∑ k, σ2 k + t ^ 2 * ∑ k, ℓ k) +
        t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 * (t ^ 2 * (∑ k, σ2 k) / 2) := by
  set m := t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 with hmdef
  set b : κ → ℂ := fun k => ((Real.exp (-(t ^ 2 * σ2 k / 2)) : ℝ) : ℂ) with hb
  have hu0 : ∀ k, 0 ≤ t ^ 2 * σ2 k / 2 := fun k => by have := hσ0 k; positivity
  have hum : ∀ k, t ^ 2 * σ2 k / 2 ≤ m := fun k => by
    rw [hmdef]
    have := hσℓ k
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    have := mul_le_mul_of_nonneg_left this ht
    linarith
  have hbn : ∀ k, ‖b k‖ ≤ 1 := fun k => by
    simp only [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [hu0 k])
  have hprod : ∏ k, b k = ((Real.exp (-(t ^ 2 * (∑ k, σ2 k) / 2)) : ℝ) : ℂ) := by
    simp only [hb]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  rw [← hprod]
  have hcb : ∀ k, ‖((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ) - b k‖ ≤ m * (t ^ 2 * σ2 k / 2) := fun k => by
    simp only [hb]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (lindeberg_abs_one_sub_sub_exp_le (hu0 k) ((hum k).trans hm)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hum k) (hu0 k)
  calc ‖∏ k, a k - ∏ k, b k‖ ≤ ∑ k, ‖a k - b k‖ :=
        lindeberg_norm_prod_sub_prod_le _ a b ha hbn
    _ ≤ ∑ k, (4 * (|t| ^ 3 * ε * σ2 k + t ^ 2 * ℓ k) + m * (t ^ 2 * σ2 k / 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ‖a k - b k‖ ≤ ‖a k - ((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ)‖ +
              ‖((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ) - b k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := add_le_add (hak k) (hcb k)
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- **The Lindeberg–Feller central limit theorem** (Hansen, Theorem 6.4, p. 158, scalar case;
Hayashi, Appendix 2.A, p. 165). Let row `n` of a triangular array be independent real random
variables `Xₙₖ`, `k ∈ ιₙ` (a finite type), under a probability measure `Pₙ`, measurable, square
integrable, with `E Xₙₖ = 0`. If `Σₖ E Xₙₖ² → v` and the Lindeberg condition
`Σₖ E[Xₙₖ² 1{|Xₙₖ| ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Xₙₖ →d N(0, v)`. -/
theorem lindeberg_clt {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {P : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n k, Measurable (X n k)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n k, MemLp (X n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, X n k ω ∂(P n) = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∑ k, ∫ ω, X n k ω ^ 2 ∂(P n)) atTop (𝓝 v))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
      (X n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, X n k ω) atTop id P (gaussianReal 0 v.toNNReal) := by
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n =>
    Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Finset.measurable_sum _ fun k _ => hX n k).aemeasurable) aemeasurable_id
    fun t => ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have htarget : Complex.exp (t * ((0 : ℝ) : ℂ) * I - ((v.toNNReal : ℝ) : ℂ) * t ^ 2 / 2) =
      ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ hv0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [htarget]
  set s : ℕ → ℝ := fun n => ∑ k, ∫ ω, X n k ω ^ 2 ∂(P n) with hsdef
  set L : ℝ → ℕ → ℝ := fun ε n => ∑ k, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
      (X n k ω) ∂(P n) with hLdef
  have hprod : ∀ n, charFun ((P n).map fun ω => ∑ k, X n k ω) t =
      ∏ k, charFun ((P n).map (X n k)) t := fun n => by
    rw [(hind n).charFun_map_fun_sum_eq_prod (fun k => (hX n k).aemeasurable),
      Finset.prod_apply]
  simp_rw [hprod]
  -- the bound for one row
  have hrow : ∀ n {ε : ℝ}, 0 < ε → t ^ 2 * (ε ^ 2 + L ε n) / 2 ≤ 1 →
      ‖∏ k, charFun ((P n).map (X n k)) t - ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)‖ ≤
        4 * (|t| ^ 3 * ε * s n + t ^ 2 * L ε n) +
          t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) := by
    intro n ε hε hm
    exact lindeberg_prod_bound (fun k => charFun ((P n).map (X n k)) t)
      (fun k => ∫ ω, X n k ω ^ 2 ∂(P n))
      (fun k => ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X n k ω) ∂(P n)) t ε
      (fun k => norm_charFun_le_one _) (fun k => integral_nonneg fun ω => sq_nonneg _)
      (fun k => lindeberg_norm_charFun_sub_le (hX n k) (hL2 n k) (h0 n k) t hε)
      (fun k => (lindeberg_variance_le (hX n k) (hL2 n k) ε).trans (add_le_add le_rfl
        (Finset.single_le_sum (f := fun j => ∫ ω, {x : ℝ | ε ≤ |x|}.indicator
          (fun x => x ^ 2) (X n j ω) ∂(P n)) (fun j _ => integral_nonneg fun ω =>
            Set.indicator_nonneg (fun x _ => sq_nonneg x) _) (Finset.mem_univ k)))) hm
  -- the Gaussian factor converges
  have hgauss : Tendsto (fun n => ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine (Real.continuous_exp.tendsto _).comp ?_
    exact (((hv.const_mul (t ^ 2)).div_const 2).neg)
  rw [Metric.tendsto_atTop]
  intro η hη
  set B := v + 1 with hB
  set K1 := 4 * |t| ^ 3 * B + t ^ 4 * B / 4 + 1 with hK1
  set K2 := 4 * t ^ 2 + t ^ 4 * B / 4 + 1 with hK2
  have hB0 : 0 < B := by linarith
  have hK1p : 0 < K1 := by positivity
  have hK2p : 0 < K2 := by positivity
  set ε := min (min 1 (1 / (t ^ 2 + 1))) (η / (4 * K1)) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεt : ε ≤ 1 / (t ^ 2 + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε ≤ η / (4 * K1) := min_le_right _ _
  set δ := min (1 / (t ^ 2 + 1)) (η / (4 * K2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hev1 : ∀ᶠ n in atTop, s n ≤ B := (hv.eventually (gt_mem_nhds (by linarith))).mono
    fun n h => h.le
  have hev2 : ∀ᶠ n in atTop, L ε n < δ := (hlin ε hε0).eventually (gt_mem_nhds hδ0)
  have hev3 : ∀ᶠ n in atTop, dist ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)
      ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ) < η / 4 :=
    (Metric.tendsto_nhds.1 hgauss) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsB, hLδ, hG⟩ := hN n hn
  have hs0 : 0 ≤ s n := Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  have hL0 : 0 ≤ L ε n := Finset.sum_nonneg fun k _ =>
    integral_nonneg fun ω => Set.indicator_nonneg (fun x _ => sq_nonneg x) _
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have htε : t ^ 2 * ε ≤ 1 := by
    have h1 : t ^ 2 * ε ≤ t ^ 2 * (1 / (t ^ 2 + 1)) := mul_le_mul_of_nonneg_left hεt ht2
    have h2 : t ^ 2 * (1 / (t ^ 2 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have htL : t ^ 2 * L ε n ≤ 1 := by
    have h1 : t ^ 2 * L ε n ≤ t ^ 2 * (1 / (t ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (hLδ.le.trans (min_le_left _ _)) ht2
    have h2 : t ^ 2 * (1 / (t ^ 2 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have hm : t ^ 2 * (ε ^ 2 + L ε n) / 2 ≤ 1 := by nlinarith
  have hbound := hrow n hε0 hm
  rw [dist_eq_norm]
  have htri := norm_sub_le_norm_sub_add_norm_sub (∏ k, charFun ((P n).map (X n k)) t)
    ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ) ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ)
  rw [dist_eq_norm] at hG
  -- the explicit bound is below `η / 4 + η / 4`
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have hpart1 : 4 * (|t| ^ 3 * ε * s n + t ^ 2 * L ε n) +
      t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) ≤ ε * K1 + L ε n * K2 := by
    have e1 : |t| ^ 3 * ε * s n ≤ |t| ^ 3 * ε * B := by
      have := mul_nonneg ht3 hε0.le
      exact mul_le_mul_of_nonneg_left hsB this
    have e2 : t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) ≤
        t ^ 4 * B / 4 * (ε + L ε n) := by
      have hsq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      have : t ^ 2 * (ε ^ 2 + L ε n) * (t ^ 2 * s n) ≤ t ^ 2 * (ε + L ε n) * (t ^ 2 * B) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left hsB ht2) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) ht2
      rw [hsq]
      nlinarith
    rw [hK1, hK2]
    nlinarith
  have hpart2 : ε * K1 + L ε n * K2 < η / 4 + η / 4 := by
    have a1 : ε * K1 ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_right hεη hK1p.le
      rw [div_mul_eq_mul_div, mul_comm 4 K1, ← div_div, mul_div_assoc, div_self hK1p.ne',
        mul_one] at this
      linarith
    have a2 : L ε n * K2 < η / 4 := by
      have hlt : L ε n < η / (4 * K2) := lt_of_lt_of_le hLδ (min_le_right _ _)
      have := mul_lt_mul_of_pos_right hlt hK2p
      rw [div_mul_eq_mul_div, mul_comm 4 K2, ← div_div, mul_div_assoc, div_self hK2p.ne',
        mul_one] at this
      linarith
    linarith
  linarith

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The multivariate Lindeberg–Feller CLT (Hansen §6.4, p. 158)

Rows `Yₙₖ ∈ ℝ^κ` (`k ∈ ιₙ`, a finite type) of independent, square-integrable, mean-zero random
vectors under probability measures `Pₙ`. The multivariate theorems follow from the scalar
`lindeberg_clt` applied to every projection `⟪Yₙₖ, t⟫` (`|⟪y, t⟫| ≤ ‖t‖ ‖y‖` carries the
Lindeberg condition over), and the characteristic-function form of Cramér–Wold
(`charFun_map_eq_charFun_map_inner_one`), which allows a different measure for each row.

* `lindv_integral_inner_sq`: `E⟪Y, t⟫² = t'Vt` for mean-zero `Y` with `V = covMat`.
* `lindeberg_clt_vector_quad`: if `Σₖ E⟪Yₙₖ, t⟫² → t'Vt` for every `t` (with `V ⪰ 0`) and
  `Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)`.
* `lindeberg_clt_vector`: the same with the hypothesis `Σₖ Vₙₖ → V` on the covariance matrices
  (the limit is automatically positive semidefinite, `lindv_posSemidef_of_tendsto`).
* `lindv_lindeberg_of_lyapunov`, `lyapunov_clt_vector`: Lyapunov's condition
  `Σₖ E‖Yₙₖ‖^{2+δ} → 0` implies Lindeberg's (`lindv_indicator_le_rpow`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ]

/-- `⟪y, t⟫ = Σⱼ tⱼ yⱼ` on Euclidean space. -/
theorem lindv_inner_eq_sum (y t : EuclideanSpace ℝ κ) : inner ℝ y t = ∑ j, t j * y j := by
  simp [PiLp.inner_apply]

/-- Hansen, §6.4, p. 158: for a square-integrable mean-zero random vector,
`E⟪Y, t⟫² = t'Vt` with `V = E[YY']` (`covMat`). -/
theorem lindv_integral_inner_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ κ} (hL2 : MemLp Y 2 P) (h0 : ∫ ω, Y ω ∂P = 0)
    (t : EuclideanSpace ℝ κ) :
    ∫ ω, inner ℝ (Y ω) t ^ 2 ∂P = t.ofLp ⬝ᵥ (covMat P Y).mulVec t.ofLp := by
  rw [clt_covMat_quad hL2]
  have hm : ∀ j, ∫ ω', Y ω' j ∂P = 0 := fun j => by
    rw [← clt_integral_euclidean_apply (hL2.integrable one_le_two), h0]
    rfl
  simp only [hm, sub_zero, lindv_inner_eq_sum]

/-- `|⟪y, t⟫| ≤ c ‖y‖` for `‖t‖ ≤ c` carries the Lindeberg truncation over to projections:
`⟪y, t⟫² 1{|⟪y, t⟫| ≥ ε} ≤ c² ‖y‖² 1{‖y‖ ≥ ε/c}`. -/
theorem lindv_indicator_inner_le (y t : EuclideanSpace ℝ κ) {c ε : ℝ} (hc : 0 < c)
    (htc : ‖t‖ ≤ c) :
    {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (inner ℝ y t) ≤
      c ^ 2 * {z : EuclideanSpace ℝ κ | ε / c ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) y := by
  have hle : |inner ℝ y t| ≤ c * ‖y‖ := by
    refine (abs_real_inner_le_norm y t).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right htc (norm_nonneg _)
  by_cases hy : ε ≤ |inner ℝ y t|
  · rw [Set.indicator_of_mem (show inner ℝ y t ∈ {x : ℝ | ε ≤ |x|} from hy)]
    have hmem : y ∈ {z : EuclideanSpace ℝ κ | ε / c ≤ ‖z‖} := by
      change ε / c ≤ ‖y‖
      rw [div_le_iff₀ hc, mul_comm]
      exact hy.trans hle
    rw [Set.indicator_of_mem hmem, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · rw [Set.indicator_of_notMem (show inner ℝ y t ∉ {x : ℝ | ε ≤ |x|} from hy)]
    exact mul_nonneg (sq_nonneg c) (Set.indicator_nonneg (fun z _ => sq_nonneg _) _)

/-- The vector Lindeberg integrand is integrable. -/
theorem lindv_integrable_indicator {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ κ}
    (hY : Measurable Y) (hL2 : MemLp Y 2 P) (ε : ℝ) :
    Integrable (fun ω => {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2)
      (Y ω)) P := by
  have hS : MeasurableSet {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have : (fun ω => {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) (Y ω)) =
      (Y ⁻¹' {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}).indicator (fun ω => ‖Y ω‖ ^ 2) := by
    funext ω; simp [Set.indicator]
  rw [this]
  exact hL2.norm.integrable_sq.indicator (hY hS)

/-- **The multivariate Lindeberg–Feller CLT** (Hansen, §6.4, p. 158), quadratic-form version:
for rows of independent, square-integrable, mean-zero random vectors `Yₙₖ ∈ ℝ^κ`, if
`Σₖ E⟪Yₙₖ, t⟫² → t'Vt` for every `t` with `V ⪰ 0`, and the Lindeberg condition
`Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)`. -/
theorem lindeberg_clt_vector_quad [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : V.PosSemidef)
    (hvar : ∀ t : EuclideanSpace ℝ κ, Tendsto (fun n => ∑ k, ∫ ω, inner ℝ (Y n k ω) t ^ 2 ∂(P n))
      atTop (𝓝 (t.ofLp ⬝ᵥ V.mulVec t.ofLp)))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) := by
  have hm : ∀ n, AEMeasurable (fun ω => ∑ k, Y n k ω) (P n) := fun n =>
    (Finset.measurable_sum _ fun k _ => hY n k).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hm aemeasurable_id fun t => ?_
  rw [Measure.map_id, charFun_multivariateGaussian hV]
  set c : ℝ := ‖t‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  -- the scalar array of projections
  have hinm : Measurable fun y : EuclideanSpace ℝ κ => inner ℝ y t :=
    (continuous_id.inner continuous_const).measurable
  have hs := lindeberg_clt (P := P) (X := fun n k ω => inner ℝ (Y n k ω) t)
    (fun n k => hinm.comp (hY n k))
    (fun n => (hind n).comp (fun _ y => inner ℝ y t) fun _ => hinm)
    (fun n k => (hL2 n k).inner_const t)
    (fun n k => by
      have h := integral_inner (𝕜 := ℝ) ((hL2 n k).integrable one_le_two) t
      simp only [h0 n k, inner_zero_right] at h
      simpa only [real_inner_comm] using h)
    (hvar t) (fun ε hε => ?_)
  · have hc1 := hs.tendsto_charFun 1
    rw [Measure.map_id, charFun_gaussianReal] at hc1
    have heq : ∀ n, charFun ((P n).map fun ω => ∑ k, Y n k ω) t =
        charFun ((P n).map fun ω => ∑ k, inner ℝ (Y n k ω) t) 1 := fun n => by
      rw [charFun_map_eq_charFun_map_inner_one (hm n)]
      simp_rw [sum_inner]
    simp_rw [heq]
    have hv0 : 0 ≤ t.ofLp ⬝ᵥ V.mulVec t.ofLp := by
      have := hV.dotProduct_mulVec_nonneg t.ofLp
      simpa using this
    convert hc1 using 2
    rw [Real.coe_toNNReal _ hv0]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.ofReal_one]
    ring_nf
  · -- the Lindeberg condition for the projections
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((hlin (ε / c) (div_pos hε hc0)).const_mul (c ^ 2)).trans (by rw [mul_zero]))
      (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun x _ => sq_nonneg x) _) fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← integral_const_mul]
    have hint1 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (inner ℝ (Y n k ω) t)) (P n) := by
      refine ((lindv_integrable_indicator (hY n k) (hL2 n k) (ε / c)).const_mul (c ^ 2)).mono'
        ?_ (ae_of_all _ fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp (hinm.comp (hY n k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
        exact lindv_indicator_inner_le _ _ hc0 (by linarith)
    exact integral_mono hint1
      ((lindv_integrable_indicator (hY n k) (hL2 n k) (ε / c)).const_mul (c ^ 2))
      fun ω => lindv_indicator_inner_le _ _ hc0 (by linarith)

omit [Fintype κ] in
/-- A limit of positive semidefinite matrices is positive semidefinite. -/
theorem lindv_posSemidef_of_tendsto [Finite κ] {M : ℕ → Matrix κ κ ℝ} {V : Matrix κ κ ℝ}
    (hM : ∀ n, (M n).PosSemidef) (h : Tendsto M atTop (𝓝 V)) : V.PosSemidef := by
  have := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have hij : Tendsto (fun n => M n i j) atTop (𝓝 (V i j)) :=
      ((continuous_id.matrix_elem i j).tendsto V).comp h
    have hji : Tendsto (fun n => M n j i) atTop (𝓝 (V j i)) :=
      ((continuous_id.matrix_elem j i).tendsto V).comp h
    rw [star_trivial]
    refine tendsto_nhds_unique hji (hij.congr fun n => ?_)
    have := (hM n).isHermitian.apply i j
    rw [star_trivial] at this
    exact this.symm
  · have hc : Continuous fun A : Matrix κ κ ℝ => star t ⬝ᵥ A.mulVec t :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto' ((hc.tendsto V).comp h) fun n => (hM n).dotProduct_mulVec_nonneg t

/-- Hansen, §6.4, p. 158: the row variance of the projections is the quadratic form of the row
covariance matrix, `Σₖ E⟪Yₙₖ, t⟫² = t'(Σₖ Vₙₖ)t`. -/
theorem lindv_sum_integral_inner_sq {ι : Type*} [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → EuclideanSpace ℝ κ} (hL2 : ∀ k, MemLp (Y k) 2 P)
    (h0 : ∀ k, ∫ ω, Y k ω ∂P = 0) (t : EuclideanSpace ℝ κ) :
    ∑ k, ∫ ω, inner ℝ (Y k ω) t ^ 2 ∂P = t.ofLp ⬝ᵥ (∑ k, covMat P (Y k)).mulVec t.ofLp := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => lindv_integral_inner_sq (hL2 k) (h0 k) t

/-- **The multivariate Lindeberg–Feller CLT** (Hansen, Theorem 6.4, p. 158, with an unnormalised
limit): for rows of independent, square-integrable, mean-zero random vectors `Yₙₖ ∈ ℝ^κ` with
covariance matrices `Vₙₖ = E[YₙₖYₙₖ']`, if `Σₖ Vₙₖ → V` and the Lindeberg condition
`Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)` (`V` may be
singular). -/
theorem lindeberg_clt_vector [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun n => ∑ k, covMat (P n) (Y n k)) atTop (𝓝 V))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) := by
  have hpsd : V.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact Matrix.posSemidef_sum _ fun k _ => clt_covMat_posSemidef (hL2 n k)) hV
  refine lindeberg_clt_vector_quad hY hind hL2 h0 hpsd (fun t => ?_) hlin
  have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact ((hc.tendsto V).comp hV).congr fun n =>
    (lindv_sum_integral_inner_sq (hL2 n) (h0 n) t).symm

/-- Lyapunov's bound: `‖z‖² 1{‖z‖ ≥ ε} ≤ ‖z‖^{2+δ} / ε^δ` for `ε > 0`, `δ ≥ 0`. -/
theorem lindv_indicator_le_rpow (z : EuclideanSpace ℝ κ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) z ≤
      (ε ^ δ)⁻¹ * ‖z‖ ^ (2 + δ) := by
  by_cases hz : ε ≤ ‖z‖
  · rw [Set.indicator_of_mem (show z ∈ {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖} from hz)]
    have hz0 : 0 < ‖z‖ := hε.trans_le hz
    have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
    rw [Real.rpow_add hz0, Real.rpow_two, inv_mul_eq_div, le_div_iff₀ hεδ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hz hδ) (sq_nonneg _)
  · rw [Set.indicator_of_notMem (show z ∉ {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖} from hz)]
    exact mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg hε.le δ))
      (Real.rpow_nonneg (norm_nonneg _) _)

/-- Hansen, §6.4, p. 158 (the step from (6.3) to (6.2)): **Lyapunov's condition**
`Σₖ E‖Yₙₖ‖^{2+δ} → 0` for some `δ > 0` implies the Lindeberg condition. -/
theorem lindv_lindeberg_of_lyapunov {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) {δ : ℝ} (hδ : 0 < δ)
    (hint : ∀ n k, Integrable (fun ω => ‖Y n k ω‖ ^ (2 + δ)) (P n))
    (hlyap : Tendsto (fun n => ∑ k, ∫ ω, ‖Y n k ω‖ ^ (2 + δ) ∂(P n)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hlyap.const_mul (ε ^ δ)⁻¹).trans (by rw [mul_zero]))
    (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
      Set.indicator_nonneg (fun z _ => sq_nonneg _) _) fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← integral_const_mul]
  exact integral_mono (lindv_integrable_indicator (hY n k) (hL2 n k) ε)
    ((hint n k).const_mul _) fun ω => lindv_indicator_le_rpow _ hε hδ.le

/-- **The Lyapunov CLT** (vector form): rows of independent, mean-zero random vectors with
`Σₖ Vₙₖ → V` and `Σₖ E‖Yₙₖ‖^{2+δ} → 0` for some `δ > 0` satisfy `Σₖ Yₙₖ →d N(0, V)`. -/
theorem lyapunov_clt_vector [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun n => ∑ k, covMat (P n) (Y n k)) atTop (𝓝 V))
    {δ : ℝ} (hδ : 0 < δ) (hint : ∀ n k, Integrable (fun ω => ‖Y n k ω‖ ^ (2 + δ)) (P n))
    (hlyap : Tendsto (fun n => ∑ k, ∫ ω, ‖Y n k ω‖ ^ (2 + δ) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) :=
  lindeberg_clt_vector hY hind hL2 h0 hV (lindv_lindeberg_of_lyapunov hY hL2 hδ hint hlyap)

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hansen's heterogeneous central limit theorems (Hansen §6.4, p. 158)

* `theorem_6_4`: Hansen's **multivariate Lindeberg CLT** in the book's normalisation. For rows of
  independent mean-zero random vectors `Yₙᵢ ∈ ℝ^k` with `Vₙ = Σᵢ E[YₙᵢYₙᵢ']` positive definite,
  `νₙ² = λ_min(Vₙ)` and the Lindeberg condition (6.2)
  `νₙ⁻² Σᵢ E[‖Yₙᵢ‖² 1{‖Yₙᵢ‖² ≥ ενₙ²}] → 0`, `Vₙ^{−1/2} Σᵢ Yₙᵢ →d N(0, I_k)`. The square root is
  the symmetric `psdSqrt` of `EMFMatrixAlgebra` (Hansen §A.13) and `λ_min` is the smallest
  eigenvalue (`lambdaMin`), which bounds the quadratic form from below (Hansen §A.15,
  `extrema_quad_bounds`), so that `νₙ² ‖Vₙ^{−1/2}y‖² ≤ ‖y‖²` (`hclt_lambdaMin_mul_norm_sq_le`).
* `theorem_6_5`: Hansen's heterogeneous CLT: `n⁻¹ Σᵢ Vₙᵢ → V` and
  `sup_{n,i} E‖Yₙᵢ‖^{2+δ} < ∞` give `√n Ȳₙ →d N(0, V)` (Lyapunov's condition, via
  `lyapunov_clt_vector`); `V > 0` is not needed.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix Econometrics.MatrixAlgebra
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Hansen, Theorem 6.4, p. 158: `λ_min(A)`, the smallest eigenvalue of a symmetric matrix. -/
noncomputable def lambdaMin {A : Matrix κ κ ℝ} (hA : A.IsHermitian) : ℝ :=
  ⨅ i, hA.eigenvalues i

omit [DecidableEq κ] in
/-- The squared Euclidean norm is the dot product `y'y`. -/
theorem hclt_norm_sq_eq_dotProduct (y : EuclideanSpace ℝ κ) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Hansen, Theorem 6.4, p. 158: for `V > 0`, `νₙ² = λ_min(V) > 0`. -/
theorem hclt_lambdaMin_pos [Nonempty κ] {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    0 < lambdaMin hA.isHermitian := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hA.isHermitian.eigenvalues)
  rw [lambdaMin, ← hi]
  exact hA.eigenvalues_pos i

/-- Hansen, §A.15, p. 969: `λ_min(A) x'x ≤ x'Ax`. -/
theorem hclt_lambdaMin_le {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (x : κ → ℝ) :
    lambdaMin hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x :=
  (extrema_quad_bounds hA x _ (⨆ i, hA.eigenvalues i)
    (fun i => ciInf_le (Set.finite_range _).bddBelow i)
    (fun i => le_ciSup (Set.finite_range _).bddAbove i)).1

/-- For `V > 0` with symmetric square root `R = V^{1/2}` and `A = V^{−1/2} = R⁻¹`:
`R' = R`, `RR = V`, `RA = AR = I`, `A' = A` and `AVA' = I`. -/
theorem hclt_invSqrt_props {V : Matrix κ κ ℝ} (hV : V.PosDef) :
    (psdSqrt hV.isHermitian)⁻¹ᵀ = (psdSqrt hV.isHermitian)⁻¹ ∧
      psdSqrt hV.isHermitian * (psdSqrt hV.isHermitian)⁻¹ = 1 ∧
      (psdSqrt hV.isHermitian)⁻¹ * V * ((psdSqrt hV.isHermitian)⁻¹)ᵀ = 1 := by
  set R := psdSqrt hV.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = V := loewner_sqrt_mul_self hV.posSemidef
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 (loewner_sqrt_det_ne_zero hV)
  have hAt : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  refine ⟨hAt, mul_nonsing_inv R hu, ?_⟩
  rw [hAt, ← hRR, ← Matrix.mul_assoc, nonsing_inv_mul R hu, Matrix.one_mul,
    mul_nonsing_inv R hu]

/-- Hansen, Theorem 6.4, p. 158 (the normalisation step): for `V > 0` and `z = V^{−1/2}y`,
`λ_min(V) ‖z‖² ≤ ‖y‖²`. -/
theorem hclt_lambdaMin_mul_norm_sq_le {V : Matrix κ κ ℝ} (hV : V.PosDef)
    (y : EuclideanSpace ℝ κ) :
    lambdaMin hV.isHermitian * ‖mulVecE (psdSqrt hV.isHermitian)⁻¹ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set R := psdSqrt hV.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = V := loewner_sqrt_mul_self hV.posSemidef
  have hRA := (hclt_invSqrt_props hV).2.1
  set z := R⁻¹.mulVec y.ofLp with hz
  have hy : y.ofLp = R.mulVec z := by rw [hz, Matrix.mulVec_mulVec, hRA, Matrix.one_mulVec]
  have hzz : (mulVecE R⁻¹ y).ofLp = z := rfl
  have hsym : ∀ x, x ᵥ* R = R *ᵥ x := fun x => by
    conv_lhs => rw [← hRt]
    exact Matrix.vecMul_transpose R x
  have key : y.ofLp ⬝ᵥ y.ofLp = z ⬝ᵥ V.mulVec z := by
    rw [hy, Matrix.dotProduct_mulVec (R *ᵥ z) R z, hsym, Matrix.mulVec_mulVec, hRR,
      dotProduct_comm]
  rw [hclt_norm_sq_eq_dotProduct, hclt_norm_sq_eq_dotProduct, hzz, key]
  exact hclt_lambdaMin_le hV.isHermitian z

omit [DecidableEq κ] in
/-- `A Σᵢ yᵢ = Σᵢ Ayᵢ`. -/
theorem hclt_mulVecE_sum {ι : Type*} (s : Finset ι) (A : Matrix κ κ ℝ)
    (y : ι → EuclideanSpace ℝ κ) : mulVecE A (∑ i ∈ s, y i) = ∑ i ∈ s, mulVecE A (y i) := by
  ext j
  simp only [slutsky_mulVecE_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
/-- A linear image of a mean-zero random vector has mean zero. -/
theorem hclt_integral_mulVecE_eq_zero {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ κ}
    (hY : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) (A : Matrix κ κ ℝ) :
    ∫ ω, mulVecE A (Y ω) ∂P = 0 := by
  classical
  have hL : ∀ x, mulVecE A x = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x :=
    fun x => rfl
  simp_rw [hL]
  rw [ContinuousLinearMap.integral_comp_comm _ hY, h0, map_zero]

/-- **Theorem 6.4** (Hansen, p. 158), the multivariate Lindeberg CLT. Suppose that for all `n`
the `Yₙᵢ ∈ ℝ^k` (`i ∈ ιₙ`, a finite type) are independent, square integrable, with
`E Yₙᵢ = 0`, variance matrices `Vₙᵢ = E[YₙᵢYₙᵢ']` and `Vₙ = Σᵢ Vₙᵢ`. Suppose
`νₙ² = λ_min(Vₙ) > 0` (`Vₙ` positive definite) and, for all `ε > 0`, (6.2):
`νₙ⁻² Σᵢ E[‖Yₙᵢ‖² 1{‖Yₙᵢ‖² ≥ ενₙ²}] → 0`. Then `Vₙ^{−1/2} Σᵢ Yₙᵢ →d N(0, I_k)`. Each row may
have its own probability measure `Pₙ`. -/
theorem theorem_6_4 [Nonempty κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    (hV : ∀ n, (∑ k, covMat (P n) (Y n k)).PosDef)
    (h62 : ∀ ε > 0, Tendsto (fun n => (lambdaMin (hV n).isHermitian)⁻¹ *
      ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε * lambdaMin (hV n).isHermitian ≤ ‖z‖ ^ 2}.indicator
        (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (∑ k, Y n k ω))
      atTop id P (multivariateGaussian 0 1) := by
  set A : ℕ → Matrix κ κ ℝ := fun n => (psdSqrt (hV n).isHermitian)⁻¹ with hA
  set W : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ := fun n k ω => mulVecE (A n) (Y n k ω)
    with hW
  have hfun : (fun n ω => mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (∑ k, Y n k ω)) =
      fun n ω => ∑ k, W n k ω := by
    funext n ω
    exact hclt_mulVecE_sum _ _ _
  rw [hfun]
  have hWm : ∀ n k, Measurable (W n k) := fun n k =>
    (slutsky_continuous_mulVecE (A n)).measurable.comp (hY n k)
  have hWL2 : ∀ n k, MemLp (W n k) 2 (P n) := fun n k =>
    (hL2 n k).of_le_mul (hWm n k).aestronglyMeasurable
      (ae_of_all _ fun ω => slutsky_norm_mulVecE_le (A n) (Y n k ω))
  refine lindeberg_clt_vector_quad hWm
    (fun n => (hind n).comp _ fun _ => (slutsky_continuous_mulVecE (A n)).measurable) hWL2
    (fun n k => hclt_integral_mulVecE_eq_zero ((hL2 n k).integrable one_le_two) (h0 n k) (A n))
    Matrix.PosSemidef.one (fun t => ?_) (fun ε hε => ?_)
  · -- the variance is exactly the identity
    refine tendsto_const_nhds.congr fun n => ?_
    obtain ⟨hAt, -, hAVA⟩ := hclt_invSqrt_props (hV n)
    have e1 : ∀ k ω, inner ℝ (W n k ω) t = inner ℝ (Y n k ω) (mulVecE (A n)ᵀ t) := fun k ω =>
      slutsky_inner_mulVecE _ _ _
    simp_rw [e1]
    rw [lindv_sum_integral_inner_sq (hL2 n) (h0 n)]
    have key : ((A n)ᵀ.mulVec t.ofLp) ⬝ᵥ (∑ k, covMat (P n) (Y n k)).mulVec
        ((A n)ᵀ.mulVec t.ofLp) =
        t.ofLp ⬝ᵥ (A n * (∑ k, covMat (P n) (Y n k)) * (A n)ᵀ).mulVec t.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp (A n),
        ← Matrix.mulVec_transpose]
    simp only [mulVecE, WithLp.ofLp_toLp]
    rw [key, hAVA]
  · -- the Lindeberg condition from (6.2)
    have hlim := h62 (ε ^ 2) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg _) _) fun n => ?_
    set ν := lambdaMin (hV n).isHermitian with hν
    have hν0 : 0 < ν := hclt_lambdaMin_pos (hV n)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← integral_const_mul]
    have hS : MeasurableSet {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2} :=
      measurableSet_le measurable_const (continuous_norm.pow 2).measurable
    have hint : Integrable (fun ω => {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator
        (fun z => ‖z‖ ^ 2) (Y n k ω)) (P n) := by
      have : (fun ω => {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator
          (fun z => ‖z‖ ^ 2) (Y n k ω)) = (Y n k ⁻¹' {z : EuclideanSpace ℝ κ |
            ε ^ 2 * ν ≤ ‖z‖ ^ 2}).indicator (fun ω => ‖Y n k ω‖ ^ 2) := by
        funext ω; simp [Set.indicator]
      rw [this]
      exact (hL2 n k).norm.integrable_sq.indicator (hY n k hS)
    refine integral_mono (lindv_integrable_indicator (hWm n k) (hWL2 n k) ε)
      (hint.const_mul _) fun ω => ?_
    have hb := hclt_lambdaMin_mul_norm_sq_le (hV n) (Y n k ω)
    change {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2)
        (mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)) ≤ ν⁻¹ *
      {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) (Y n k ω)
    by_cases hw : ε ≤ ‖mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)‖
    · have hmem : Y n k ω ∈ {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2} := by
        change ε ^ 2 * ν ≤ ‖Y n k ω‖ ^ 2
        have : ε ^ 2 ≤ ‖mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)‖ ^ 2 :=
          pow_le_pow_left₀ hε.le hw 2
        nlinarith
      rw [Set.indicator_of_mem (show mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω) ∈
        {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} from hw), Set.indicator_of_mem hmem,
        inv_mul_eq_div, le_div_iff₀ hν0, mul_comm]
      exact hb
    · rw [Set.indicator_of_notMem (show mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω) ∉
        {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} from hw)]
      exact mul_nonneg (inv_nonneg.2 hν0.le) (Set.indicator_nonneg (fun z _ => sq_nonneg _) _)

omit [DecidableEq κ] in
/-- Lyapunov's sum for the scaled rows of Theorem 6.5: if `E‖Yₙᵢ‖^{2+δ} ≤ C`, then
`Σ_{i<n} E‖n^{−1/2}Yₙᵢ‖^{2+δ} ≤ C n^{−δ/2}` for `n ≥ 1`. -/
theorem hclt_lyapunov_sum_le {P : Measure Ω} {Y : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ}
    {δ C : ℝ} (hC : ∀ n i, ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i, ∫ ω, ‖(Real.sqrt n)⁻¹ • Y n i ω‖ ^ (2 + δ) ∂P ≤ C * ((Real.sqrt n)⁻¹ ^ δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (Real.sqrt n)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hn0)
  have hpow : c ^ (2 + δ) * n = c ^ δ := by
    rw [Real.rpow_add hc0, Real.rpow_two, hc, inv_pow, Real.sq_sqrt hn0.le, mul_comm,
      ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  have e : ∀ i ω, ‖c • Y n i ω‖ ^ (2 + δ) = c ^ (2 + δ) * ‖Y n i ω‖ ^ (2 + δ) := fun i ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, Real.mul_rpow hc0.le (norm_nonneg _)]
  simp_rw [e, integral_const_mul]
  calc ∑ i : Fin n, c ^ (2 + δ) * ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P
      ≤ ∑ i : Fin n, c ^ (2 + δ) * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC n i)
          (Real.rpow_nonneg hc0.le _)
    _ = C * (c ^ (2 + δ) * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = C * c ^ δ := by rw [hpow]

/-- **Theorem 6.5** (Hansen, p. 158). Suppose `Yₙᵢ ∈ ℝ^k`, `i = 1, …, n`, are independent (for
each `n`) but not necessarily identically distributed, with `E Yₙᵢ = 0` and variance matrices
`Vₙᵢ = E[YₙᵢYₙᵢ']`. Suppose `n⁻¹ Σᵢ Vₙᵢ → V` and, for some `δ > 0`, (6.3)
`sup_{n,i} E‖Yₙᵢ‖^{2+δ} < ∞`. Then `√n Ȳ →d N(0, V)`. Hansen assumes `V > 0`; any limit `V`
works (it is automatically positive semidefinite). -/
theorem theorem_6_5 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (hL2 : ∀ n i, MemLp (Y n i) 2 P) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P = 0) {V : Matrix κ κ ℝ}
    (hV : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i, covMat P (Y n i)) atTop (𝓝 V))
    {δ C : ℝ} (hδ : 0 < δ) (hint : ∀ n i, Integrable (fun ω => ‖Y n i ω‖ ^ (2 + δ)) P)
    (hC : ∀ n i, ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P ≤ C) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i, Y n i ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 V) := by
  set X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ := fun n i ω => (Real.sqrt n)⁻¹ • Y n i ω
    with hX
  have hfun : (fun (n : ℕ) ω => Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i, Y n i ω)) =
      fun n ω => ∑ i, X n i ω := by
    funext n ω
    rw [smul_smul, clt_sqrt_mul_inv, Finset.smul_sum]
  rw [hfun]
  have hXm : ∀ n i, Measurable (X n i) := fun n i =>
    (hY n i).const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hXL2 : ∀ n i, MemLp (X n i) 2 P := fun n i =>
    (hL2 n i).const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hpsd : V.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact (Matrix.posSemidef_sum _ fun k _ => clt_covMat_posSemidef (hL2 n k)).smul
      (inv_nonneg.2 (Nat.cast_nonneg n))) hV
  refine lindeberg_clt_vector_quad (P := fun _ => P) hXm
    (fun n => (hind n).comp _ fun _ => measurable_const_smul _) hXL2
    (fun n i => by rw [integral_smul, h0 n i, smul_zero]) hpsd (fun t => ?_)
    (lindv_lindeberg_of_lyapunov (P := fun _ => P) hXm hXL2 hδ
      (fun n i => ?_) ?_)
  · have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ((hc.tendsto V).comp hV).congr fun n => ?_
    simp only [Function.comp_apply, hX, real_inner_smul_left, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
    rw [← Finset.mul_sum, lindv_sum_integral_inner_sq (hL2 n) (h0 n), Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  · have e : (fun ω => ‖X n i ω‖ ^ (2 + δ)) =
        fun ω => (Real.sqrt n)⁻¹ ^ (2 + δ) * ‖Y n i ω‖ ^ (2 + δ) := by
      funext ω
      rw [hX, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        Real.mul_rpow (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg _)]
    rw [e]
    exact (hint n i).const_mul _
  · have hlim : Tendsto (fun n : ℕ => C * ((Real.sqrt n)⁻¹ ^ δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (h1.rpow_const (p := δ) (Or.inr hδ.le))
      rw [Real.zero_rpow hδ.ne'] at h2
      simpa using h2.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Real.rpow_nonneg (norm_nonneg _) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hclt_lyapunov_sum_le hC hn

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A uniform stochastic bound on the largest observation (Hansen §6.8, p. 161)

* `maxNorm Y n ω = max_{1≤i≤n} ‖Yᵢ‖` (observations `Y 0, …, Y (n − 1)`; `0` for `n = 0`).
* `theorem_6_15`: Hansen's Theorem 6.15, (6.6): if `‖Yᵢ‖^r` is uniformly integrable as
  `i → ∞` (Hansen Definition 6.4, `AsympUI`), then `n^{−1/r} max_{i≤n} ‖Yᵢ‖ →p 0`. No independence
  is needed, and the asymptotic notion of uniform integrability suffices: finitely many early
  observations need not even have `r` moments. The proof is the union bound and Markov's
  inequality on `{‖Yᵢ‖^r > εʳn/2}`.
* `maxbound_asympUI_of_identDistrib`: identically distributed `Yᵢ` with `E‖Y‖^r < ∞` have
  `‖Yᵢ‖^r` uniformly integrable (dominated convergence).
* `theorem_6_15_randomSample`, `maxbound_isop`: the use pattern after (6.6): for a random sample
  with `E‖Y‖^r < ∞`, `max_{i≤n} ‖Yᵢ‖ = o_p(n^{1/r})`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E]

/-- Hansen, (6.6), p. 161: `max_{1≤i≤n} ‖Yᵢ‖`, the largest norm among the first `n`
observations `Y 0, …, Y (n − 1)` (`0` when `n = 0`). -/
noncomputable def maxNorm (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  ((Finset.range n).sup fun i => ‖Y i ω‖₊ : ℝ≥0)

omit [MeasurableSpace Ω] in
/-- Every observation is bounded by the maximum. -/
theorem maxbound_norm_le_maxNorm (Y : ℕ → Ω → E) {n i : ℕ} (hi : i < n) (ω : Ω) :
    ‖Y i ω‖ ≤ maxNorm Y n ω := by
  have h := Finset.le_sup (f := fun i => ‖Y i ω‖₊) (Finset.mem_range.2 hi)
  exact_mod_cast h

omit [MeasurableSpace Ω] in
/-- If a positive `x` is at most the maximum, some observation has norm at least `x`. -/
theorem maxbound_exists_le_of_le (Y : ℕ → Ω → E) {n : ℕ} {ω : Ω} {x : ℝ} (hx : 0 < x)
    (h : x ≤ maxNorm Y n ω) : ∃ i < n, x ≤ ‖Y i ω‖ := by
  by_contra hne
  push Not at hne
  have hlt : (Finset.range n).sup (fun i => ‖Y i ω‖₊) < x.toNNReal := by
    refine (Finset.sup_lt_iff (by simpa using hx)).2 fun i hi => ?_
    have := hne i (Finset.mem_range.1 hi)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx.le]
    exact this
  have h2 : maxNorm Y n ω < x := by
    have := (NNReal.coe_lt_coe.2 hlt)
    rwa [Real.coe_toNNReal _ hx.le] at this
  linarith

/-- Markov's inequality in the form used with Definition 6.4: for `M > 0`,
`P[‖Z‖ > M] ≤ E[‖Z‖ 1{‖Z‖ > M}] / M`. -/
theorem maxbound_measure_lt_le {P : Measure Ω} {Z : Ω → ℝ} (hZ : Measurable Z) {M : ℝ}
    (hM : 0 < M) :
    P {ω | M < ‖Z ω‖} ≤
      (∫⁻ ω, {ω | M < ‖Z ω‖}.indicator (fun ω => ‖Z ω‖ₑ) ω ∂P) / ENNReal.ofReal M := by
  have hS : MeasurableSet {ω | M < ‖Z ω‖} := measurableSet_lt measurable_const hZ.norm
  have hmeas : AEMeasurable (fun ω => {ω | M < ‖Z ω‖}.indicator (fun ω => ‖Z ω‖ₑ) ω) P :=
    (hZ.enorm.indicator hS).aemeasurable
  have hmk := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal M)
  have hsub : {ω | M < ‖Z ω‖} ⊆
      {ω | ENNReal.ofReal M ≤ {ω | M < ‖Z ω‖}.indicator (fun ω => ‖Z ω‖ₑ) ω} := by
    intro ω hω
    change ENNReal.ofReal M ≤ {ω | M < ‖Z ω‖}.indicator (fun ω => ‖Z ω‖ₑ) ω
    rw [Set.indicator_of_mem hω, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hM)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hmk

/-- Each fixed real random variable has `P[‖Z‖ > M] → 0` as `M → ∞`. -/
theorem maxbound_tendsto_measure_lt {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) : Tendsto (fun M : ℝ => P {ω | M < ‖Z ω‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℝ => {ω | M < ‖Z ω‖})
    (fun M => (measurableSet_lt measurable_const hZ.norm).nullMeasurableSet)
    (fun M M' hMM' ω hω => lt_of_le_of_lt hMM' hω) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ M : ℝ, {ω | M < ‖Z ω‖}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨‖Z ω‖, fun h => lt_irrefl ‖Z ω‖ h⟩
  rw [he, measure_empty] at h
  exact h

/-- **Theorem 6.15** (Hansen, p. 161), (6.6): if `‖Yᵢ‖^r` is uniformly integrable as `i → ∞`
(Definition 6.4) for some `r > 0`, then `n^{−1/r} max_{1≤i≤n} ‖Yᵢ‖ →p 0`. -/
theorem theorem_6_15 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : ∀ i, Measurable fun ω => ‖Y i ω‖) {r : ℝ} (hr : 0 < r)
    (hUI : AsympUI P (fun i ω => ‖Y i ω‖ ^ r)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r⁻¹) * maxNorm Y n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set a := ε ^ r with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hε r
  set Z : ℕ → Ω → ℝ := fun i ω => ‖Y i ω‖ ^ r with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => (hY i).pow_const r
  set g : ℕ → ℝ → ℝ≥0∞ := fun i M => ∫⁻ ω, {ω | M < ‖Z i ω‖}.indicator (fun ω => ‖Z i ω‖ₑ) ω ∂P
    with hg
  -- the event is covered by a union over the first `n` observations
  have hcover : ∀ n : ℕ, 1 ≤ n → {ω | ε ≤ dist ((n : ℝ) ^ (-r⁻¹) * maxNorm Y n ω) 0} ⊆
      ⋃ i ∈ Finset.range n, {ω | a * n / 2 < ‖Z i ω‖} := by
    intro n hn ω hω
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmax0 : 0 ≤ maxNorm Y n ω := NNReal.coe_nonneg _
    change ε ≤ dist _ 0 at hω
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn0.le _) hmax0)] at hω
    have hpow : (n : ℝ) ^ (-r⁻¹) * (n : ℝ) ^ r⁻¹ = 1 := by
      rw [Real.rpow_neg hn0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn0 _).ne']
    have hle : ε * (n : ℝ) ^ r⁻¹ ≤ maxNorm Y n ω := by
      calc ε * (n : ℝ) ^ r⁻¹ ≤ (n : ℝ) ^ (-r⁻¹) * maxNorm Y n ω * (n : ℝ) ^ r⁻¹ :=
            mul_le_mul_of_nonneg_right hω (Real.rpow_nonneg hn0.le _)
        _ = maxNorm Y n ω := by rw [mul_comm _ (maxNorm Y n ω), mul_assoc, hpow, mul_one]
    obtain ⟨i, hi, hiY⟩ := maxbound_exists_le_of_le Y
      (mul_pos hε (Real.rpow_pos_of_pos hn0 _)) hle
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨i, hi, ?_⟩
    have h1 : a * n ≤ Z i ω := by
      have := Real.rpow_le_rpow (by positivity) hiY hr.le
      rwa [Real.mul_rpow hε.le (Real.rpow_nonneg hn0.le _),
        Real.rpow_inv_rpow hn0.le hr.ne'] at this
    change a * n / 2 < ‖Z i ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have : a * n / 2 < a * n := by have := mul_pos ha hn0; linarith
    exact lt_of_lt_of_le this h1
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  obtain ⟨δ, hδ0', hδpos, hδη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.1 hδpos
  -- uniform integrability: a threshold `M₀` and an index `N₀`
  obtain ⟨M₀, hM₀, hM₀1⟩ := ((hUI.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (show 0 < a * δ / 4 by positivity)))).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hM₀)
  -- the early observations
  have hearly : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N₀, P {ω | a * n / 2 < ‖Z i ω‖})
      atTop (𝓝 0) := by
    have hMn : Tendsto (fun n : ℕ => a * n / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_div_const two_pos
    have := tendsto_finsetSum (Finset.range N₀) fun i _ =>
      (maxbound_tendsto_measure_lt (P := P) (hZm i)).comp hMn
    simpa using this
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.1 hearly)
    (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, 2 * M₀ / a ≤ N₂ := exists_nat_ge _
  refine ⟨max (max N₀ N₁) (max N₂ 1), fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set Mn := a * n / 2 with hMn
  have hMn0 : 0 < Mn := by positivity
  have hMnM₀ : M₀ ≤ Mn := by
    have h1 : 2 * M₀ / a ≤ n := le_trans hN₂ (by exact_mod_cast hnN₂)
    rw [div_le_iff₀ ha] at h1
    rw [hMn]
    linarith
  -- the late observations
  have hlate : ∀ i ∈ Finset.Ico N₀ n, P {ω | Mn < ‖Z i ω‖} ≤
      ENNReal.ofReal (a * δ / 4) / ENNReal.ofReal Mn := by
    intro i hi
    refine (maxbound_measure_lt_le (hZm i) hMn0).trans (ENNReal.div_le_div_right ?_ _)
    have hgi : g i M₀ < ENNReal.ofReal (a * δ / 4) := hN₀ i (Finset.mem_Ico.1 hi).1
    refine le_trans ?_ hgi.le
    refine lintegral_mono fun ω => Set.indicator_le_indicator_of_subset ?_
      (fun ω => zero_le) ω
    intro ω hω
    exact lt_of_le_of_lt hMnM₀ hω
  calc P {ω | ε ≤ dist ((n : ℝ) ^ (-r⁻¹) * maxNorm Y n ω) 0}
      ≤ P (⋃ i ∈ Finset.range n, {ω | Mn < ‖Z i ω‖}) := measure_mono (hcover n hn1)
    _ ≤ ∑ i ∈ Finset.range n, P {ω | Mn < ‖Z i ω‖} := measure_biUnion_finset_le _ _
    _ = ∑ i ∈ Finset.range N₀, P {ω | Mn < ‖Z i ω‖} +
          ∑ i ∈ Finset.Ico N₀ n, P {ω | Mn < ‖Z i ω‖} :=
        (Finset.sum_range_add_sum_Ico _ hnN₀).symm
    _ ≤ ENNReal.ofReal (δ / 2) + ∑ i ∈ Finset.Ico N₀ n,
          ENNReal.ofReal (a * δ / 4) / ENNReal.ofReal Mn :=
        add_le_add (hN₁ n hnN₁) (Finset.sum_le_sum hlate)
    _ ≤ ENNReal.ofReal (δ / 2) + n * (ENNReal.ofReal (a * δ / 4) / ENNReal.ofReal Mn) := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        gcongr
        exact_mod_cast Nat.sub_le n N₀
    _ = ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hMn0,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        rw [hMn]
        field_simp
        ring
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ η := hδη.le

/-- Hansen, §6.8, p. 161: identically distributed `Yᵢ` with `E‖Y‖^r < ∞` have `‖Yᵢ‖^r`
uniformly integrable as `i → ∞` (dominated convergence). -/
theorem maxbound_asympUI_of_identDistrib {P : Measure Ω} {Y : ℕ → Ω → E}
    (hid : ∀ i, IdentDistrib (fun ω => ‖Y i ω‖) (fun ω => ‖Y 0 ω‖) P P) {r : ℝ}
    (hint : Integrable (fun ω => ‖Y 0 ω‖ ^ r) P) :
    AsympUI P (fun i ω => ‖Y i ω‖ ^ r) := by
  set φ : ℝ → ℝ → ℝ≥0∞ := fun M x => {y : ℝ | M < ‖y ^ r‖}.indicator (fun y => ‖y ^ r‖ₑ) x
    with hφ
  have hφm : ∀ M, Measurable (φ M) := fun M =>
    ((measurable_id.pow_const r).enorm).indicator
      (measurableSet_lt measurable_const (measurable_id.pow_const r).norm)
  have hg : ∀ M i, ∫⁻ ω, {ω | M < ‖‖Y i ω‖ ^ r‖}.indicator (fun ω => ‖‖Y i ω‖ ^ r‖ₑ) ω ∂P =
      ∫⁻ ω, φ M ‖Y 0 ω‖ ∂P := by
    intro M i
    exact ((hid i).comp (hφm M)).lintegral_eq
  unfold AsympUI
  simp_rw [hg, limsup_const]
  have hlim := tendsto_lintegral_filter_of_dominated_convergence' (μ := P) (l := atTop)
    (F := fun M ω => φ M ‖Y 0 ω‖) (f := fun _ => 0) (fun ω => ‖‖Y 0 ω‖ ^ r‖ₑ)
    (Eventually.of_forall fun M => (hφm M).comp_aemeasurable (hid 0).aemeasurable_fst)
    (Eventually.of_forall fun M => ae_of_all _ fun ω =>
      Set.indicator_le_self _ _ _) hint.2.ne
    (ae_of_all _ fun ω => tendsto_const_nhds.congr' ((eventually_ge_atTop
      ‖‖Y 0 ω‖ ^ r‖).mono fun M hM => (Set.indicator_of_notMem
      (show ‖Y 0 ω‖ ∉ {y : ℝ | M < ‖y ^ r‖} from not_lt.2 hM) _).symm))
  simpa using hlim

/-- **Theorem 6.15** (Hansen, p. 161) for a random sample: if `E‖Y‖^r < ∞` for some `r > 0`,
then `n^{−1/r} max_{1≤i≤n} ‖Yᵢ‖ →p 0`. -/
theorem theorem_6_15_randomSample [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω => ‖Y 0 ω‖ ^ r) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r⁻¹) * maxNorm Y n ω) atTop 0 :=
  theorem_6_15 (fun i => (hY.measurable i).norm) hr
    (maxbound_asympUI_of_identDistrib (fun i => (hY.identDistrib i).comp measurable_norm) hint)

/-- Hansen, p. 161, after (6.6) (the use pattern): if `Y` has `r` finite moments, the largest
observation diverges more slowly than `n^{1/r}`: `max_{1≤i≤n} ‖Yᵢ‖ = o_p(n^{1/r})`. -/
theorem maxbound_isop [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω => ‖Y 0 ω‖ ^ r) P) :
    Isop P (maxNorm Y) (fun n => (n : ℝ) ^ r⁻¹) := by
  have h := theorem_6_15_randomSample hY hr hint
  unfold Isop
  refine h.congr_left fun n => ae_of_all _ fun ω => ?_
  simp only [smul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Convergence in distribution through distribution functions (Hansen Definition 6.2, p. 156;
Hayashi §2.1, p. 90)

Both books define `Zₙ →d Z` by `Fₙ(u) = P[Zₙ ≤ u] → F(u) = P[Z ≤ u]` at every continuity point
`u` of `F`. The library uses Mathlib's `TendstoInDistribution` (weak convergence of the laws).
This module proves that the two agree for real random variables.

* `cdf_measure_singleton_eq_zero`: `F` is continuous at `u` only if `P[Z = u] = 0`.
* `cdf_tendsto_of_tendsto` (⇒, along any filter): weak convergence gives `Fₙ(u) → F(u)` at
  continuity points (portmanteau: the frontier of `(−∞, u]` is `{u}`).
* `cdf_isTight_of_tendsto`: convergence of the cdfs at continuity points makes the laws tight.
* `cdf_tendsto_iff` (⇐): by Prokhorov's theorem every ultrafilter limit `μ'` of the laws exists;
  its cdf agrees with `F` at the common continuity points, a set with countable complement, hence
  dense, and right continuity gives equality everywhere, so `μ' = μ`.
* `cdf_tendstoInDistribution_iff`: Hansen's Definition 6.2 for real random variables is
  equivalent to `TendstoInDistribution`.
* `cdf_tendsto_of_tendsto_euclidean`, `cdf_tendsto_of_tendstoInDistribution_euclidean`: for
  random vectors, weak convergence implies convergence of the multivariate cdf
  `F(u) = P[Z ≤ u]` (coordinatewise) at its continuity points. The converse for vectors is not
  formalised.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- Hansen, Definition 6.2, p. 156: a point of continuity of the cdf carries no mass. -/
theorem cdf_measure_singleton_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (hx : ContinuousAt (cdf μ) x) : μ {x} = 0 := by
  have hl : Function.leftLim (cdf μ) x = cdf μ x :=
    leftLim_eq_of_tendsto (hx.tendsto.mono_left nhdsWithin_le_nhds)
  conv_lhs => rw [← measure_cdf μ]
  rw [StieltjesFunction.measure_singleton, hl, sub_self, ENNReal.ofReal_zero]

/-- Hansen, Definition 6.2, p. 156 (weak convergence ⇒ cdf convergence): if probability
measures `μᵢ → μ` weakly along any filter, then `Fᵢ(x) → F(x)` at every continuity point `x` of
`F`. -/
theorem cdf_tendsto_of_tendsto {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs L (𝓝 μ)) {x : ℝ}
    (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun i => cdf (μs i : Measure ℝ) x) L (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hfr : (μ : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    exact cdf_measure_singleton_eq_zero hx
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfr
  simp_rw [cdf_eq_real, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1

/-- The continuity points of a cdf are dense (its discontinuities are countable). -/
theorem cdf_dense_continuousAt (μ : Measure ℝ) : Dense {x | ContinuousAt (cdf μ) x} := by
  have := (monotone_cdf μ).countable_not_continuousAt.dense_compl ℝ
  convert this using 1
  ext x
  simp

/-- Convergence of the cdfs at the continuity points of the limit cdf makes the laws tight. -/
theorem cdf_isTight_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n => cdf (μs n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x))) :
    IsTightMeasureSet (𝓧 := ℝ) {(μs n : Measure ℝ) | n} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, -, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 hδpos
  set F := cdf (μ : Measure ℝ) with hF
  have hD := cdf_dense_continuousAt (μ : Measure ℝ)
  obtain ⟨B, hB⟩ := eventually_atTop.1
    ((tendsto_cdf_atTop (μ := (μ : Measure ℝ))).eventually (lt_mem_nhds
      (show 1 - δ / 4 < 1 by linarith)))
  obtain ⟨A, hA⟩ := eventually_atBot.1
    ((tendsto_cdf_atBot (μ := (μ : Measure ℝ))).eventually (gt_mem_nhds
      (show (0 : ℝ) < δ / 4 by linarith)))
  obtain ⟨b, hbD, hb⟩ := hD.exists_between (show B < B + 1 by linarith)
  obtain ⟨a, haD, ha⟩ := hD.exists_between (show A - 1 < A by linarith)
  have hFa : F a < δ / 4 := hA a (le_of_lt ha.2)
  have hFb : 1 - δ / 4 < F b := hB b (le_of_lt hb.1)
  have hNa : ∀ᶠ n in atTop, cdf (μs n : Measure ℝ) a < δ / 2 :=
    (h a haD).eventually (gt_mem_nhds (by linarith))
  have hNb : ∀ᶠ n in atTop, 1 - δ / 2 < cdf (μs n : Measure ℝ) b :=
    (h b hbD).eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hNa.and hNb)
  have hK : ∀ n, ∃ K : Set ℝ, IsCompact K ∧ (μs n : Measure ℝ) Kᶜ ≤ ENNReal.ofReal δ := by
    intro n
    obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μs n : Measure ℝ))) _ hδpos
    exact ⟨K, hK, hKm _ rfl⟩
  choose K hKc hKm using hK
  refine ⟨Set.Icc a b ∪ ⋃ n ∈ Finset.range N, K n,
    isCompact_Icc.union ((Finset.range N).isCompact_biUnion fun n _ => hKc n), ?_⟩
  rintro _ ⟨n, rfl⟩
  refine le_trans ?_ hδε.le
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono (Set.compl_subset_compl.2 (Set.subset_union_of_subset_right ?_ _))).trans
      (hKm n)
    exact Set.subset_iUnion₂ (s := fun n (_ : n ∈ Finset.range N) => K n) n
      (Finset.mem_range.2 hn)
  · obtain ⟨h1, h2⟩ := hN n hn
    have hsub : (Set.Icc a b ∪ ⋃ n ∈ Finset.range N, K n)ᶜ ⊆ Set.Iic a ∪ (Set.Iic b)ᶜ := by
      intro x hx
      simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
        not_and_or, not_le] at hx
      rcases hx.1 with h | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inr (by simpa using h)
    calc (μs n : Measure ℝ) (Set.Icc a b ∪ ⋃ n ∈ Finset.range N, K n)ᶜ
        ≤ (μs n : Measure ℝ) (Set.Iic a ∪ (Set.Iic b)ᶜ) := measure_mono hsub
      _ ≤ (μs n : Measure ℝ) (Set.Iic a) + (μs n : Measure ℝ) (Set.Iic b)ᶜ :=
          measure_union_le _ _
      _ = ENNReal.ofReal (cdf (μs n : Measure ℝ) a) +
            ENNReal.ofReal (1 - cdf (μs n : Measure ℝ) b) := by
          rw [prob_compl_eq_one_sub measurableSet_Iic, ENNReal.ofReal_sub _ (cdf_nonneg _ _),
            ENNReal.ofReal_one, ofReal_cdf, ofReal_cdf]
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal h1.le) (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-- Hansen, Definition 6.2, p. 156: for real probability measures, weak convergence `μₙ → μ`
holds if and only if `Fₙ(x) → F(x)` at every continuity point `x` of `F`. -/
theorem cdf_tendsto_iff {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n => cdf (μs n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) := by
  refine ⟨fun h x hx => cdf_tendsto_of_tendsto h hx, fun h => ?_⟩
  have h_tight := cdf_isTight_of_tendsto h
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have h_compact : IsCompact (closure {μs n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨μ', -, hμ' : Tendsto _ _ _⟩ := h_compact.ultrafilter_le_nhds (U.map μs)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices hμμ : μ' = μ by rw [← hμμ]; exact hμ'
  refine ProbabilityMeasure.toMeasure_injective
    (Measure.eq_of_cdf (μ' : Measure ℝ) (μ : Measure ℝ) ?_)
  set G := cdf (μ' : Measure ℝ) with hG
  set F := cdf (μ : Measure ℝ) with hF
  set D := {x | ContinuousAt G x ∧ ContinuousAt F x} with hDdef
  have hD : Dense D := by
    have hc := (monotone_cdf (μ' : Measure ℝ)).countable_not_continuousAt.union
      (monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt
    have := hc.dense_compl ℝ
    convert this using 1
    ext x
    simp [hDdef, hG, hF]
  have heqD : ∀ x ∈ D, G x = F x := fun x hx =>
    tendsto_nhds_unique (cdf_tendsto_of_tendsto hμ' hx.1) ((h x hx.2).mono_left hU)
  ext x
  have hne : (𝓝[>] x ⊓ 𝓟 D).NeBot := by
    rw [inf_principal_neBot_iff]
    intro s hs
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
    obtain ⟨z, hzD, hz⟩ := hD.exists_between (show x < u from hu)
    exact ⟨z, hsub hz, hzD⟩
  have hGl : Tendsto G (𝓝[>] x ⊓ 𝓟 D) (𝓝 (G x)) :=
    (((G.right_continuous x).tendsto).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).mono_left inf_le_left
  have hFl : Tendsto F (𝓝[>] x ⊓ 𝓟 D) (𝓝 (F x)) :=
    (((F.right_continuous x).tendsto).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).mono_left inf_le_left
  have hEq : (fun z => G z) =ᶠ[𝓝[>] x ⊓ 𝓟 D] fun z => F z :=
    eventually_inf_principal.2 (Eventually.of_forall fun z hz => heqD z hz)
  exact tendsto_nhds_unique hGl (hFl.congr' hEq.symm)

/-- The cdf of the law of a random variable: `F(u) = P[Z ≤ u]`. -/
theorem cdf_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (u : ℝ) :
    cdf (P.map Z) u = P.real {ω | Z ω ≤ u} := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hZ measurableSet_Iic,
    measureReal_def]
  rfl

/-- **Definition 6.2** (Hansen, p. 156; Hayashi, p. 90) for real random variables: with
`Fₙ(u) = P[Zₙ ≤ u]` and `F(u) = P[Z ≤ u]`, `Fₙ(u) → F(u)` at every continuity point `u` of `F`
if and only if `Zₙ →d Z` in Mathlib's sense (weak convergence of the laws). Each `Zₙ` may live on
its own probability measure `Pₙ`. -/
theorem cdf_tendstoInDistribution_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      ∀ u, ContinuousAt (fun v => P'.real {ω | Z ω ≤ v}) u →
        Tendsto (fun n => (P n).real {ω | X n ω ≤ u}) atTop (𝓝 (P'.real {ω | Z ω ≤ u})) := by
  have hF : (fun v => P'.real {ω | Z ω ≤ v}) = cdf (P'.map Z) := funext fun v =>
    (cdf_map_eq hZ v).symm
  have hFn : ∀ n, (fun v => (P n).real {ω | X n ω ≤ v}) = cdf ((P n).map (X n)) := fun n =>
    funext fun v => (cdf_map_eq (hX n) v).symm
  constructor
  · intro h u hu
    rw [hF] at hu
    have := cdf_tendsto_of_tendsto h.tendsto hu
    simp only [ProbabilityMeasure.coe_mk] at this
    rw [← cdf_map_eq hZ]
    simp_rw [← cdf_map_eq (hX _)]
    exact this
  · intro h
    refine ⟨hX, hZ, cdf_tendsto_iff.2 fun u hu => ?_⟩
    simp only [ProbabilityMeasure.coe_mk] at hu ⊢
    have := h u (by rw [hF]; exact hu)
    rw [← cdf_map_eq hZ] at this
    simp_rw [← cdf_map_eq (hX _)] at this
    exact this

/-- Hansen, Definition 6.2, p. 156, for random vectors (weak convergence ⇒ cdf convergence): if
probability measures `μᵢ → μ` weakly on `ℝᵏ` along any filter and the multivariate cdf
`F(v) = μ{z : z ≤ v}` (coordinatewise) is continuous at `u`, then `Fᵢ(u) → F(u)`. Continuity of
`F` at `u` makes the boundary of the orthant `{z ≤ u}` null: `F(u − h1) ↑ μ{z < u}` as `h ↓ 0`. -/
theorem cdf_tendsto_of_tendsto_euclidean {κ : Type*} [Finite κ] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ κ)} {μ : ProbabilityMeasure (EuclideanSpace ℝ κ)}
    (h : Tendsto μs L (𝓝 μ)) {u : EuclideanSpace ℝ κ}
    (hu : ContinuousAt (fun v : EuclideanSpace ℝ κ =>
      (μ : Measure (EuclideanSpace ℝ κ)).real {z | ∀ j, z j ≤ v j}) u) :
    Tendsto (fun i => (μs i : Measure (EuclideanSpace ℝ κ)).real {z | ∀ j, z j ≤ u j}) L
      (𝓝 ((μ : Measure (EuclideanSpace ℝ κ)).real {z | ∀ j, z j ≤ u j})) := by
  have := Fintype.ofFinite κ
  set ν : Measure (EuclideanSpace ℝ κ) := ↑μ with hν
  set S : Set (EuclideanSpace ℝ κ) := {z | ∀ j, z j ≤ u j} with hS
  set T : Set (EuclideanSpace ℝ κ) := {z | ∀ j, z j < u j} with hT
  have hcoord : ∀ j, Continuous fun z : EuclideanSpace ℝ κ => z j := fun j =>
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hSc : IsClosed S := by
    simp only [hS, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (hcoord j) continuous_const
  have hTo : IsOpen T := by
    simp only [hT, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hcoord j) continuous_const
  have hTS : T ⊆ S := fun z hz j => (hz j).le
  -- the orthants below `u − (m + 1)⁻¹ 1` increase to `T`
  set w : ℕ → EuclideanSpace ℝ κ := fun m =>
    u - (1 / ((m : ℝ) + 1)) • WithLp.toLp 2 (fun _ : κ => (1 : ℝ)) with hw
  set Sm : ℕ → Set (EuclideanSpace ℝ κ) := fun m => {z | ∀ j, z j ≤ w m j} with hSm
  have hwj : ∀ m j, w m j = u j - 1 / ((m : ℝ) + 1) := fun m j => by simp [hw]
  have hmono : Monotone Sm := by
    intro m m' hmm' z hz j
    have h1 := hz j
    rw [hwj] at h1 ⊢
    have : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 1)
    linarith
  have hunion : (⋃ m, Sm m) = T := by
    ext z
    simp only [hSm, hT, Set.mem_iUnion, Set.mem_ofPred_eq, hwj]
    constructor
    · rintro ⟨m, hm⟩ j
      have := hm j
      have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro hz
      have hfin : ∀ j, ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ u j - z j := fun j => by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hz j))
        exact ⟨m, hm.le⟩
      choose M hM using hfin
      refine ⟨Finset.univ.sup M, fun j => ?_⟩
      have hle : 1 / (((Finset.univ.sup M : ℕ) : ℝ) + 1) ≤ 1 / ((M j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 1)
      linarith [hM j]
  have h1 : Tendsto (fun m => ν (Sm m)) atTop (𝓝 (ν T)) := by
    have := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rwa [hunion] at this
  have hwlim : Tendsto w atTop (𝓝 u) := by
    have hc : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := u)).sub (hc.smul_const (WithLp.toLp 2 fun _ : κ => (1 : ℝ)))
    rw [zero_smul, sub_zero] at this
    exact this
  have h2 : Tendsto (fun m => ν.real (Sm m)) atTop (𝓝 (ν.real S)) := hu.tendsto.comp hwlim
  have h3 : Tendsto (fun m => ν.real (Sm m)) atTop (𝓝 (ν.real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have hTSeq : ν T = ν S := by
    have := tendsto_nhds_unique h3 h2
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  have hfr : ν (frontier S) = 0 := by
    have hsub : frontier S ⊆ S \ T := by
      rw [frontier, hSc.closure_eq]
      exact Set.sdiff_subset_sdiff_right (hTo.subset_interior_iff.2 hTS)
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    rw [measure_sdiff hTS hTo.measurableSet.nullMeasurableSet (measure_ne_top _ _), hTSeq,
      tsub_self]
  have h4 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfr
  simp_rw [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h4

/-- **Definition 6.2** (Hansen, p. 156) for random vectors, one direction: if `Zₙ →d Z` in `ℝᵏ`
then `Fₙ(u) = P[Zₙ ≤ u] → F(u) = P[Z ≤ u]` at every continuity point `u` of `F`. -/
theorem cdf_tendsto_of_tendstoInDistribution_euclidean {κ : Type*} [Finite κ]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ κ} {Z : Ω' → EuclideanSpace ℝ κ}
    (h : TendstoInDistribution X atTop Z P P') {u : EuclideanSpace ℝ κ}
    (hu : ContinuousAt (fun v : EuclideanSpace ℝ κ => P'.real {ω | ∀ j, Z ω j ≤ v j}) u) :
    Tendsto (fun n => (P n).real {ω | ∀ j, X n ω j ≤ u j}) atTop
      (𝓝 (P'.real {ω | ∀ j, Z ω j ≤ u j})) := by
  have := Fintype.ofFinite κ
  have hcoord : ∀ j, Continuous fun z : EuclideanSpace ℝ κ => z j := fun j =>
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hmeas : ∀ v : EuclideanSpace ℝ κ, MeasurableSet {z : EuclideanSpace ℝ κ | ∀ j, z j ≤ v j} :=
    fun v => by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (hcoord j).measurable measurable_const
  have hmapZ : ∀ v : EuclideanSpace ℝ κ,
      (P'.map Z).real {z | ∀ j, z j ≤ v j} = P'.real {ω | ∀ j, Z ω j ≤ v j} := fun v => by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable h.aemeasurable_limit (hmeas v),
      measureReal_def]
    rfl
  have hmapX : ∀ n (v : EuclideanSpace ℝ κ),
      ((P n).map (X n)).real {z | ∀ j, z j ≤ v j} = (P n).real {ω | ∀ j, X n ω j ≤ v j} :=
    fun n v => by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hmeas v),
        measureReal_def]
      rfl
  have hu' : ContinuousAt (fun v : EuclideanSpace ℝ κ =>
      (P'.map Z).real {z | ∀ j, z j ≤ v j}) u := by
    have e : (fun v : EuclideanSpace ℝ κ => (P'.map Z).real {z | ∀ j, z j ≤ v j}) =
        fun v => P'.real {ω | ∀ j, Z ω j ≤ v j} := funext hmapZ
    rw [e]
    exact hu
  have := cdf_tendsto_of_tendsto_euclidean h.tendsto hu'
  simp only [ProbabilityMeasure.coe_mk] at this
  rw [hmapZ] at this
  exact this.congr fun n => hmapX n u

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Weighted sums of i.i.d. errors: asymptotics with fixed regressors (Hayashi Appendix 2.A,
p. 165, and §2.12, pp. 160–162)

With nonrandom regressors, `√n ḡ = n^{−1/2} Σᵢ xᵢεᵢ` is a sum of independent but not identically
distributed vectors (`Var(gᵢ) = σ²xᵢxᵢ'` varies with `i`), so the Lindeberg–Lévy CLT does not
apply; Hayashi invokes the Lindeberg–Feller CLT under "an assumption called the Lindeberg
condition". The general tool is a CLT for weighted sums of i.i.d. errors:

* `fixreg_weighted_clt`: for a random sample `εᵢ` with `E ε = 0`, `E ε² = σ²` and nonrandom
  weights `cₙᵢ ∈ ℝ^k` (`i < n`) with `Σᵢ cₙᵢcₙᵢ' → Q` and `max_{i<n} ‖cₙᵢ‖ → 0`,
  `Σᵢ cₙᵢεᵢ →d N(0, σ²Q)`. The Lindeberg condition is *proved*: it reduces to
  `E[ε² 1{|ε| ≥ K}] → 0` (dominated convergence, `fixreg_tail_tendsto`).
* `fixreg_sqrt_n_gbar` (Hayashi, Proposition 2.A.1, its CLT step): under Assumptions 2.A.1
  (`S_xx → Σ_xx`) and 2.A.2 (`εᵢ` i.i.d., mean `0`, variance `σ²`),
  `√n ḡ →d N(0, σ²Σ_xx)`. The Lindeberg condition Hayashi adds is implied by the two
  assumptions: `S_xx` converging forces `max_{i<n} ‖xᵢ‖²/n → 0` (`fixreg_max_norm_le`, from
  LimitTheorems' `eventually_le_mul_of_tendsto_average`).
* The time regression (§2.12): `eq_2_12_9` (`Qₙ` in closed form), `eq_2_12_10` (`Qₙ → Q`),
  `eq_2_12_11` (`vₙ →d N(0, σ²Q)`, assuming only `E ε² < ∞`; Hayashi also assumes `E ε⁴ < ∞`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ]

/-- `t'(cc')t = ⟪c, t⟫²`. -/
theorem fixreg_quad_vecMulVec (c t : EuclideanSpace ℝ κ) :
    t.ofLp ⬝ᵥ (vecMulVec c.ofLp c.ofLp).mulVec t.ofLp = inner ℝ c t ^ 2 := by
  rw [vecMulVec_mulVec, lindv_inner_eq_sum]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct, Pi.smul_apply]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (t j) (c j)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal of `cc'` sums to `‖c‖²`. -/
theorem fixreg_sum_diag_vecMulVec (c : EuclideanSpace ℝ κ) :
    ∑ j, vecMulVec c.ofLp c.ofLp j j = ‖c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecMulVec, Real.norm_eq_abs, sq]

/-- The tail of a square-integrable variable: `E[ε² 1{|ε| ≥ K}] → 0` as `K → ∞`. -/
theorem fixreg_tail_tendsto {P : Measure Ω} {e : Ω → ℝ} (he : Measurable e) (hL2 : MemLp e 2 P) :
    Tendsto (fun K : ℝ => ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (e ω) ∂P) atTop
      (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun K ω => {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (e ω)) (f := fun _ => 0)
    (fun ω => e ω ^ 2)
    (Eventually.of_forall fun K => (((measurable_id.pow_const 2).indicator
      (measurableSet_le measurable_const continuous_abs.measurable)).comp he).aestronglyMeasurable)
    (Eventually.of_forall fun K => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
      exact Set.indicator_le_self' (fun x _ => sq_nonneg x) _)
    hL2.integrable_sq
    (ae_of_all _ fun ω => tendsto_const_nhds.congr' ((eventually_gt_atTop |e ω|).mono
      fun K hK => (Set.indicator_of_notMem (show e ω ∉ {x : ℝ | K ≤ |x|} from
        not_le.2 hK) _).symm))
  simpa using h

/-- The Lindeberg bound for a weighted error: if `‖c‖ ≤ η/K` then
`‖xc‖² 1{‖xc‖ ≥ η} ≤ ‖c‖² x² 1{|x| ≥ K}`. -/
theorem fixreg_indicator_smul_le (x : ℝ) (c : EuclideanSpace ℝ κ) {η K : ℝ} (hη : 0 < η)
    (hK : 0 < K) (hc : ‖c‖ ≤ η / K) :
    {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) (x • c) ≤
      ‖c‖ ^ 2 * {y : ℝ | K ≤ |y|}.indicator (fun y => y ^ 2) x := by
  by_cases h : η ≤ ‖x • c‖
  · rw [Set.indicator_of_mem (show x • c ∈ {z : EuclideanSpace ℝ κ | η ≤ ‖z‖} from h)]
    rw [norm_smul, Real.norm_eq_abs] at h
    have hc0 : 0 < ‖c‖ := by
      by_contra h0
      have : ‖c‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at h
      linarith
    have hxK : K ≤ |x| := by
      have h1 : η ≤ |x| * (η / K) := h.trans (mul_le_mul_of_nonneg_left hc (abs_nonneg x))
      rw [mul_div_assoc', le_div_iff₀ hK] at h1
      nlinarith
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ |y|} from hxK), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  · rw [Set.indicator_of_notMem (show x • c ∉ {z : EuclideanSpace ℝ κ | η ≤ ‖z‖} from h)]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ => sq_nonneg y) _)

/-- Hayashi, Appendix 2.A, p. 165 (the Lindeberg–Feller step) and §2.12 (2.12.11): **a CLT for
weighted sums of i.i.d. errors.** Let `εᵢ` be a random sample with `E ε = 0` and `E ε² = σ²`,
and `cₙᵢ ∈ ℝ^k` (`i < n`) nonrandom weights with `Σᵢ cₙᵢcₙᵢ' → Q` and `max_{i<n} ‖cₙᵢ‖ → 0`.
Then `Σᵢ cₙᵢεᵢ →d N(0, σ²Q)`. -/
theorem fixreg_weighted_clt [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) {c : (n : ℕ) → Fin n → EuclideanSpace ℝ κ} {Q : Matrix κ κ ℝ}
    (hQ : Tendsto (fun n => ∑ i, vecMulVec (c n i).ofLp (c n i).ofLp) atTop (𝓝 Q))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ‖c n i‖ ≤ δ) :
    TendstoInDistribution (fun n ω => ∑ i : Fin n, ε i ω • c n i) atTop id (fun _ => P)
      (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • Q)) := by
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  have hεL2 : ∀ i, MemLp (ε i) 2 P := fun i => (hε.identDistrib i).symm.memLp_snd hL2
  have hsq : ∀ i, ∫ ω, ε i ω ^ 2 ∂P = σ2 := fun i =>
    ((hε.identDistrib i).comp (measurable_id.pow_const 2)).integral_eq
  have hQpsd : Q.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact Matrix.posSemidef_sum _ fun i _ => by
      simpa using Matrix.posSemidef_vecMulVec_self_star (c n i).ofLp) hQ
  have hYm : ∀ (n : ℕ) (i : Fin n), Measurable fun ω => ε i ω • c n i := fun n i =>
    (hε.measurable i).smul_const _
  have hYL2 : ∀ (n : ℕ) (i : Fin n), MemLp (fun ω => ε i ω • c n i) 2 P := fun n i =>
    (hεL2 i).of_le_mul (hYm n i).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [norm_smul, mul_comm])
  refine lindeberg_clt_vector_quad (P := fun _ => P) (ι := fun n => Fin n)
    (Y := fun n (i : Fin n) ω => ε i ω • c n i) hYm
    (fun n => (hε.indep.precomp Fin.val_injective).comp _ fun i => measurable_id.smul_const _)
    hYL2 (fun n i => by rw [integral_smul_const, (hε.identDistrib i).integral_eq, h0,
      zero_smul]) (hQpsd.smul hσ0) (fun t => ?_) (fun η hη => ?_)
  · -- the variances
    have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have hlim := ((hc.tendsto Q).comp hQ).const_mul σ2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine hlim.congr fun n => ?_
    simp only [Function.comp_apply, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fixreg_quad_vecMulVec]
    simp only [real_inner_smul_left, mul_pow, integral_mul_const, hsq]
  · -- the Lindeberg condition
    set τ := ∑ j, Q j j with hτ
    have hdiag : Tendsto (fun n => ∑ i : Fin n, ‖c n i‖ ^ 2) atTop (𝓝 τ) := by
      have hentry : ∀ j, Tendsto (fun n => (∑ i : Fin n, vecMulVec (c n i).ofLp
          (c n i).ofLp) j j) atTop (𝓝 (Q j j)) := fun j =>
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQ j) j
      have := tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => hentry j
      refine this.congr fun n => ?_
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => fixreg_sum_diag_vecMulVec _
    have htail := fixreg_tail_tendsto (hε.measurable 0) hL2
    rw [Metric.tendsto_atTop]
    intro ζ hζ
    set B := τ + 1 with hB
    have hev1 : ∀ᶠ n in atTop, ∑ i : Fin n, ‖c n i‖ ^ 2 < B :=
      hdiag.eventually (gt_mem_nhds (by linarith))
    obtain ⟨K, hK, hK0⟩ := ((htail.eventually (gt_mem_nhds
      (show (0 : ℝ) < ζ / 2 / B by
        have : 0 < B := by
          have := ge_of_tendsto' hdiag fun n => Finset.sum_nonneg fun i _ => sq_nonneg ‖c n i‖
          linarith
        positivity))).and (eventually_gt_atTop 0)).exists
    have hev2 := hmax (η / K) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hBn, hcn⟩ := hN n hn
    have hB0 : 0 < B := lt_of_le_of_lt (Finset.sum_nonneg fun i _ => sq_nonneg _) hBn
    have hS0 : 0 ≤ ∑ i : Fin n, ∫ ω, {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator
        (fun z => ‖z‖ ^ 2) (ε i ω • c n i) ∂P :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg _) _
    have hT0 : 0 ≤ ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun x _ => sq_nonneg x) _
    have hbound : ∑ i : Fin n, ∫ ω, {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator
        (fun z => ‖z‖ ^ 2) (ε i ω • c n i) ∂P ≤ (∑ i : Fin n, ‖c n i‖ ^ 2) *
          ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hφ : Measurable fun x : ℝ => {y : ℝ | K ≤ |y|}.indicator (fun y => y ^ 2) x :=
        (measurable_id.pow_const 2).indicator
          (measurableSet_le measurable_const continuous_abs.measurable)
      have hid : ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε i ω) ∂P =
          ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P :=
        ((hε.identDistrib i).comp hφ).integral_eq
      have hint : Integrable (fun ω => {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2)
          (ε i ω)) P := by
        refine (hεL2 i).integrable_sq.mono' (hφ.comp (hε.measurable i)).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
        exact Set.indicator_le_self' (fun x _ => sq_nonneg x) _
      rw [← hid, ← integral_const_mul]
      exact integral_mono (lindv_integrable_indicator (hYm n i) (hYL2 n i) η)
        (hint.const_mul _) fun ω => fixreg_indicator_smul_le _ _ hη hK0 (hcn i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS0]
    calc _ ≤ _ := hbound
      _ ≤ B * (ζ / 2 / B) := mul_le_mul hBn.le hK.le hT0 hB0.le
      _ < ζ := by rw [mul_div_cancel₀ _ hB0.ne']; linarith

/-- Hayashi, Appendix 2.A, p. 165: if `S_xx = n⁻¹ Σ_{i<n} xᵢxᵢ'` converges, no single regressor
dominates: for every `δ > 0`, eventually `‖xᵢ‖² ≤ δ n` for all `i ≤ n` (LimitTheorems'
`eventually_le_mul_of_tendsto_average` applied to `‖xᵢ‖²`, whose average is `tr S_xx`). -/
theorem fixreg_max_norm_le {x : ℕ → EuclideanSpace ℝ κ} {Sxx : Matrix κ κ ℝ}
    (hS : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) atTop (𝓝 Sxx)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ‖x i‖ ^ 2 ≤ δ * n := by
  have hentry : ∀ j, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) j j) atTop (𝓝 (Sxx j j)) := fun j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hS j) j
  have havg : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ‖x k‖ ^ 2) / n) atTop
      (𝓝 (∑ j, Sxx j j)) := by
    refine (tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => hentry j).congr fun n => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => fixreg_sum_diag_vecMulVec _
  exact MeynTweedie.LimitTheorems.eventually_le_mul_of_tendsto_average
    (fun k => sq_nonneg ‖x k‖) havg hδ

/-- Hayashi, **Proposition 2.A.1** (p. 165), the central limit step: under Assumption 2.A.1
(nonrandom regressors with `S_xx = n⁻¹ Σ_{i<n} xᵢxᵢ' → Σ_xx`) and Assumption 2.A.2 (`εᵢ` i.i.d.
with `E εᵢ = 0`, `Var εᵢ = σ²`), `√n ḡ →d N(0, σ²Σ_xx)` with `gᵢ = xᵢεᵢ`. No separate
Lindeberg condition is needed: it follows from the two assumptions. -/
theorem fixreg_sqrt_n_gbar [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0)
    {x : ℕ → EuclideanSpace ℝ κ} {Sxx : Matrix κ κ ℝ}
    (hS : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) atTop (𝓝 Sxx)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • sampleMean (fun i ω => ε i ω • x i) n ω)
      atTop id (fun _ => P) (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • Sxx)) := by
  set c : (n : ℕ) → Fin n → EuclideanSpace ℝ κ := fun n i => (Real.sqrt n)⁻¹ • x i with hc
  have hfun : (fun (n : ℕ) ω => Real.sqrt n • sampleMean (fun i ω => ε i ω • x i) n ω) =
      fun n ω => ∑ i : Fin n, ε i ω • c n i := by
    funext n ω
    rw [sampleMean, smul_smul, clt_sqrt_mul_inv, Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (Real.sqrt n)⁻¹ • ε i ω • x i) n]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hfun]
  refine fixreg_weighted_clt hε hL2 h0 (hS.congr fun n => ?_) fun δ hδ => ?_
  · simp only [hc, WithLp.ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range
      (fun i => vecMulVec (x i).ofLp (x i).ofLp) n]
    congr 1
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · filter_upwards [fixreg_max_norm_le hS (show 0 < δ ^ 2 by positivity),
      eventually_gt_atTop 0] with n hn hn0 i
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0'
    simp only [hc, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq]
    rw [inv_mul_le_iff₀ hsq]
    have h1 := hn i i.isLt.le
    have h2 : ‖x i‖ ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn0'.le]
      exact h1
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    linarith [mul_comm δ (Real.sqrt n)]

/-! ### The time regression (Hayashi §2.12) -/

/-- Hayashi, (2.12.6) and (2.12.9), p. 162: the scaled regressor `Υₙ⁻¹xₜ = n^{−1/2}(1, t/n)'` of
the time regression `yₜ = α + δt + εₜ`, for `t = i + 1`, `i < n`. -/
noncomputable def trendWeight (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 ![1, ((i : ℝ) + 1) / n]

/-- Hayashi, p. 161: `Σ_{t=1}^n t = n(n + 1)/2`. -/
theorem fixreg_sum_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hayashi, p. 161: `Σ_{t=1}^n t² = n(n + 1)(2n + 1)/6`. -/
theorem fixreg_sum_succ_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hayashi, (2.12.9), p. 162: `Qₙ = Υₙ⁻¹(Σₜ xₜxₜ')Υₙ⁻¹ = Σₜ (Υₙ⁻¹xₜ)(Υₙ⁻¹xₜ)'` equals
`[[1, (n + 1)/(2n)], [(n + 1)/(2n), (n + 1)(2n + 1)/(6n²)]]` for `n ≥ 1`. -/
theorem eq_2_12_9 {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp =
      !![1, ((n : ℝ) + 1) / (2 * n); ((n : ℝ) + 1) / (2 * n),
        ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)] := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hss : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn0.le]
  simp only [trendWeight, WithLp.ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, hss]
  rw [← Finset.smul_sum]
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp [Fin.isValue]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n) n, ← Finset.sum_div,
      fixreg_sum_succ]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Matrix.cons_val_zero, mul_one, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val']
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n) n, ← Finset.sum_div,
      fixreg_sum_succ]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val']
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n * (((i : ℝ) + 1) / n)) n]
    have e : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / n * (((i : ℝ) + 1) / n) =
        (∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2) / n ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, fixreg_sum_succ_sq]
    field_simp

/-- Hayashi, (2.12.10), p. 162: `Qₙ → Q = [[1, 1/2], [1/2, 1/3]]`. -/
theorem eq_2_12_10 :
    Tendsto (fun n : ℕ => ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp)
      atTop (𝓝 !![1, 1 / 2; 1 / 2, 1 / 3]) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h12 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n)) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add (h0.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h22 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)) atTop
      (𝓝 (1 / 3)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ) / 3)).add (h0.const_mul (1 / 2))).add
      ((h0.pow 2).const_mul (1 / 6))
    rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => !![1, ((n : ℝ) + 1) / (2 * n); ((n : ℝ) + 1) / (2 * n),
      ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)]) atTop (𝓝 !![1, 1 / 2; 1 / 2, 1 / 3]) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    fin_cases a <;> fin_cases b
    · simp
    · simpa using h12
    · simpa using h12
    · simpa using h22
  exact hlim.congr' ((eventually_ge_atTop 1).mono fun n hn => (eq_2_12_9 hn).symm)

/-- Hayashi, (2.12.11), p. 162: in the time regression with `εₜ` independent white noise
(i.i.d., `E εₜ = 0`, `E εₜ² = σ²`), `vₙ = Υₙ⁻¹ Σₜ xₜεₜ = Σₜ n^{−1/2}(1, t/n)'εₜ →d N(0, σ²Q)`,
`Q = [[1, 1/2], [1/2, 1/3]]`. Hayashi (citing Hamilton) also assumes `E εₜ⁴ < ∞`; finite
variance suffices (the Lindeberg–Feller CLT for weighted sums, `fixreg_weighted_clt`). The
observation `εₜ`, `t = 1, …, n`, is `ε (t − 1)`. -/
theorem eq_2_12_11 {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • !![1, 1 / 2; 1 / 2, 1 / 3])) := by
  refine fixreg_weighted_clt hε hL2 h0 eq_2_12_10 fun δ hδ => ?_
  have hs : Tendsto (fun n : ℕ => 2 * (Real.sqrt n)⁻¹) atTop (𝓝 (2 * 0)) :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn i
  refine le_trans ?_ hn.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hle : ((i : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast i.isLt
  have hge : 0 ≤ ((i : ℝ) + 1) / n := by positivity
  rw [trendWeight, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_one, abs_of_nonneg hge]
  linarith

end Econometrics.Asymptotics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Joint convergence in distribution of independent sequences (Hansen Exercises 7.19, 8.18,
9.2; Hayashi §2.1)

If `Xₙ →d μ` and `Yₙ →d ν` in finite-dimensional real inner product spaces and `Xₙ` is
independent of `Yₙ` for every `n`, then `(Xₙ, Yₙ) →d μ ⊗ ν`, the law of an independent coupling
of the two limits. Marginal convergence alone does not give joint convergence; independence
does, because the characteristic function of the pair factors (Mathlib `charFun_prod`), the
factors converge (Lévy's continuity theorem, `TendstoInDistribution.tendsto_charFun`), and the
product of the limits is the characteristic function of `μ ⊗ ν`
(`TendstoInDistribution.of_tendsto_charFun`). This is the step used whenever two estimators are
computed from independent samples (Hansen Exercises 7.19, 8.18(b), 9.2).

* `indjoint_tendstoInDistribution_toLp`: the joint limit in the Hilbert space `WithLp 2 (E × F)`;
  `indjoint_tendstoInDistribution`: the same in `E × F`.
* `indjoint_continuous_comp`: the continuous mapping theorem for the pair;
  `indjoint_add`, `indjoint_sub`: `Xₙ ± Yₙ →d` the law of `X ± Y` for independent `X ~ μ`,
  `Y ~ ν`; `indjoint_add_conv`: `Xₙ + Yₙ →d μ ∗ ν`.
* The Gaussian case: `indjoint_conv_multivariateGaussian` (`N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)`),
  `indjoint_map_neg_multivariateGaussian` (`−Z ~ N(0, S)` for `Z ~ N(0, S)`),
  `indjoint_add_gaussian`, `indjoint_sub_gaussian`: `Xₙ ± Yₙ →d N(0, S₁ + S₂)`, and
  `indjoint_neg_gaussian`.
* Stacking: `indjoint_stack_gaussian`: `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))`, with
  `indjoint_map_stack_multivariateGaussian` and `indjoint_fromBlocks_posSemidef`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Complex WithLp
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- The law of an independent pair: if `X ⟂ Y`, the law of `(X, Y)` (in `WithLp 2 (E × F)`) is
the image of the product of the marginal laws. -/
theorem indjoint_map_toLp_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) :
    P.map (fun ω => toLp 2 (X ω, Y ω)) = ((P.map X).prod (P.map Y)).map (toLp 2) := by
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hXY,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hY)]
  rfl

/-- **Joint convergence of independent sequences** (the step behind Hansen Exercises 7.19,
8.18(b) and 9.2). If `Xₙ →d μ`, `Yₙ →d ν` and `Xₙ ⟂ Yₙ` for every `n`, then
`(Xₙ, Yₙ) →d μ ⊗ ν` in `WithLp 2 (E × F)`. Proof by characteristic functions and Lévy's
continuity theorem. -/
theorem indjoint_tendstoInDistribution_toLp {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => toLp 2 (X n ω, Y n ω)) atTop (toLp 2) (fun _ => P)
      (μ.prod ν) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (prod_continuous_toLp 2 E F).measurable.comp_aemeasurable
      ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n)))
    (by fun_prop) fun t => ?_
  have hlim : charFun ((μ.prod ν).map (toLp 2)) t =
      charFun (μ.map id) (ofLp t).1 * charFun (ν.map id) (ofLp t).2 := by
    rw [Measure.map_id, Measure.map_id]
    exact charFun_prod t
  rw [hlim]
  refine ((hX.tendsto_charFun (ofLp t).1).mul (hY.tendsto_charFun (ofLp t).2)).congr fun n => ?_
  rw [indjoint_map_toLp_eq (hX.forall_aemeasurable n) (hY.forall_aemeasurable n) (hXY n),
    charFun_prod]

/-- **Joint convergence of independent sequences**, in `E × F`: `(Xₙ, Yₙ) →d μ ⊗ ν`. -/
theorem indjoint_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop id (fun _ => P) (μ.prod ν) :=
  (indjoint_tendstoInDistribution_toLp hX hY hXY).continuous_comp (prod_continuous_ofLp 2 E F)

/-- **Continuous mapping for an independent pair**: `g(Xₙ, Yₙ) →d g(X, Y)` with `X ~ μ`,
`Y ~ ν` independent, for continuous `g`. -/
theorem indjoint_continuous_comp {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P)
    {g : E × F → G} (hg : Continuous g) :
    TendstoInDistribution (fun n ω => g (X n ω, Y n ω)) atTop g (fun _ => P) (μ.prod ν) :=
  (indjoint_tendstoInDistribution hX hY hXY).continuous_comp hg

/-- **Sum of independent sequences**: `Xₙ + Yₙ →d X + Y` with `X ~ μ`, `Y ~ ν` independent. -/
theorem indjoint_add {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun p => p.1 + p.2) (fun _ => P)
      (μ.prod ν) :=
  indjoint_continuous_comp hX hY hXY continuous_add

/-- **Difference of independent sequences**: `Xₙ − Yₙ →d X − Y` with `X ~ μ`, `Y ~ ν`
independent. -/
theorem indjoint_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω - Y n ω) atTop (fun p => p.1 - p.2) (fun _ => P)
      (μ.prod ν) :=
  indjoint_continuous_comp hX hY hXY continuous_sub

/-- **Sum of independent sequences**, limit as a law: `Xₙ + Yₙ →d μ ∗ ν` (the convolution). -/
theorem indjoint_add_conv {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop id (fun _ => P) (μ ∗ ν) :=
  slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_add hX hY hXY) ⟨by fun_prop, rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The convolution of centred Gaussians: `N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)` for positive
semidefinite `S₁`, `S₂` (the law of the sum of independent normal vectors). -/
theorem indjoint_conv_multivariateGaussian {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.PosSemidef)
    (h₂ : S₂.PosSemidef) :
    multivariateGaussian 0 S₁ ∗ multivariateGaussian 0 S₂ = multivariateGaussian 0 (S₁ + S₂) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian h₁, charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (h₁.add h₂), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

/-- The centred Gaussian is symmetric: the image of `N(0, S)` under `z ↦ −z` is `N(0, S)`. -/
theorem indjoint_map_neg_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z => -z) = multivariateGaussian 0 S := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hneg : (fun z : EuclideanSpace ℝ ι => -z) = fun z => (-1 : ℝ) • z := by
    funext z; simp
  rw [hneg, charFun_map_smul, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS]
  congr 1
  simp [Matrix.mulVec_neg, dotProduct_neg]

/-- **Negation in the Gaussian limit**: `Xₙ →d N(0, S)` gives `−Xₙ →d N(0, S)`. -/
theorem indjoint_neg_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun n ω => -X n ω) atTop id (fun _ => P) (multivariateGaussian 0 S) :=
  slutsky_tendstoInDistribution_id_of_hasLaw (hX.continuous_comp continuous_neg)
    ⟨by fun_prop, by
      rw [Function.comp_id]
      exact indjoint_map_neg_multivariateGaussian hS⟩

/-- **Sum of independent asymptotically normal sequences**: `Xₙ →d N(0, S₁)`, `Yₙ →d N(0, S₂)`,
`Xₙ ⟂ Yₙ` give `Xₙ + Yₙ →d N(0, S₁ + S₂)`. -/
theorem indjoint_add_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {X Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (S₁ + S₂)) := by
  refine slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_add_conv hX hY hXY)
    ⟨aemeasurable_id, ?_⟩
  rw [Measure.map_id]
  exact indjoint_conv_multivariateGaussian h₁ h₂

/-- **Difference of independent asymptotically normal sequences**: `Xₙ →d N(0, S₁)`,
`Yₙ →d N(0, S₂)`, `Xₙ ⟂ Yₙ` give `Xₙ − Yₙ →d N(0, S₁ + S₂)` (Hansen Exercises 7.19, 9.2). -/
theorem indjoint_sub_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {X Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω - Y n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (S₁ + S₂)) := by
  have hY' := indjoint_neg_gaussian h₂ hY
  have hind : ∀ n, IndepFun (X n) (fun ω => -Y n ω) P := fun n =>
    (hXY n).comp measurable_id measurable_neg
  simpa only [sub_eq_add_neg] using indjoint_add_gaussian h₁ h₂ hX hY' hind

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The block-diagonal covariance `diag(S₁, S₂)` of two positive semidefinite blocks is positive
semidefinite. -/
theorem indjoint_fromBlocks_posSemidef [Finite ι] [Finite κ] {S₁ : Matrix ι ι ℝ}
    {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
  · exact Matrix.IsHermitian.fromBlocks h₁.1 (by simp) h₂.1
  · rw [Matrix.fromBlocks_mulVec, ← Sum.elim_comp_inl_inr v]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [show star (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) =
        Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) by
      funext i; rcases i with i | i <;> rfl, sumElim_dotProduct_sumElim]
    exact add_nonneg (h₁.dotProduct_mulVec_nonneg _) (h₂.dotProduct_mulVec_nonneg _)

/-- The law of the stacked vector `(Z₁', Z₂')'` for independent `Z₁ ~ N(0, S₁)`, `Z₂ ~ N(0, S₂)`
is `N(0, diag(S₁, S₂))`. -/
theorem indjoint_map_stack_multivariateGaussian {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
          toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2))) =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hg : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set t₁ : EuclideanSpace ℝ ι := toLp 2 fun i => ofLp t (Sum.inl i)
  set t₂ : EuclideanSpace ℝ κ := toLp 2 fun i => ofLp t (Sum.inr i)
  have hinner : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      inner ℝ (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) t =
        inner ℝ p.1 t₁ + inner ℝ p.2 t₂ := fun p => by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, t₁, t₂, Sum.elim_inl, Sum.elim_inr]
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)]
  simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun z : EuclideanSpace ℝ ι => Complex.exp (inner ℝ z t₁ * I))
      (fun z : EuclideanSpace ℝ κ => Complex.exp (inner ℝ z t₂ * I)),
    ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian h₁,
    charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (indjoint_fromBlocks_posSemidef h₁ h₂), ← Complex.exp_add]
  congr 1
  have ht : ofLp t = Sum.elim (ofLp t₁) (ofLp t₂) := by
    funext i; rcases i with i | i <;> rfl
  rw [ht, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  push_cast
  ring

/-- **Stacking independent asymptotically normal vectors**: `Xₙ →d N(0, S₁)`, `Yₙ →d N(0, S₂)`
and `Xₙ ⟂ Yₙ` give `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))` (Hansen Exercise 8.18(b)). -/
theorem indjoint_stack_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ : Matrix ι ι ℝ}
    {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y : ℕ → Ω → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution
      (fun n ω => (toLp 2 (Sum.elim (ofLp (X n ω)) (ofLp (Y n ω))) : EuclideanSpace ℝ (ι ⊕ κ)))
      atTop id (fun _ => P) (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
  have hg : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  exact slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_continuous_comp hX hY hXY hg)
    ⟨hg.aemeasurable, indjoint_map_stack_multivariateGaussian h₁ h₂⟩

end Econometrics.Asymptotics

set_option linter.style.longLine false
#print axioms Econometrics.Asymptotics.IsSampleFrom
#print axioms Econometrics.Asymptotics.RandomSample
#print axioms Econometrics.Asymptotics.RandomSample.mk
#print axioms Econometrics.Asymptotics.RandomSample.measurable
#print axioms Econometrics.Asymptotics.RandomSample.indep
#print axioms Econometrics.Asymptotics.RandomSample.identDistrib
#print axioms Econometrics.Asymptotics.RandomSample.isSampleFrom
#print axioms Econometrics.Asymptotics.RandomSample.pairwise_indep
#print axioms Econometrics.Asymptotics.RandomSample.comp
#print axioms Econometrics.Asymptotics.RandomSample.map_eq
#print axioms Econometrics.Asymptotics.randomSample_coord
#print axioms Econometrics.Asymptotics.randomSample_exists
#print axioms Econometrics.Asymptotics.sampleMean
#print axioms Econometrics.Asymptotics.randomSample_measurable_sampleMean
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_iff_gt
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_iff_prob_le
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_iff_sub
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_comp_lipschitz
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_pi_iff
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_euclidean_iff
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_matrix_iff
#print axioms Econometrics.Asymptotics.modes_ae_tendsto_euclidean_iff
#print axioms Econometrics.Asymptotics.lemma_2_2_b
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_of_eLpNorm
#print axioms Econometrics.Asymptotics.lemma_2_2_a
#print axioms Econometrics.Asymptotics.TendstoMS
#print axioms Econometrics.Asymptotics.modes_integral_norm_sq_euclidean
#print axioms Econometrics.Asymptotics.modes_tendstoMS_iff_norm_sq
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_iff_norm_sq_gt
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_of_tendsto_const
#print axioms Econometrics.Asymptotics.modes_tendstoInDistribution_of_tendstoInMeasure
#print axioms Econometrics.Asymptotics.modes_tendstoInMeasure_of_tendstoInDistribution_const
#print axioms Econometrics.Asymptotics.lemma_2_2_c
#print axioms Econometrics.Asymptotics.modes_mean_sq_eq_variance_add
#print axioms Econometrics.Asymptotics.modes_chebychev_wlln
#print axioms Econometrics.Asymptotics.lln_slln
#print axioms Econometrics.Asymptotics.lln_aestronglyMeasurable_sampleMean
#print axioms Econometrics.Asymptotics.theorem_6_1
#print axioms Econometrics.Asymptotics.theorem_6_2
#print axioms Econometrics.Asymptotics.lln_Lp
#print axioms Econometrics.Asymptotics.IsConsistent
#print axioms Econometrics.Asymptotics.sampleMeanMat
#print axioms Econometrics.Asymptotics.lln_sampleMeanMat_apply
#print axioms Econometrics.Asymptotics.lln_matrix
#print axioms Econometrics.Asymptotics.lln_memLp_two_coord
#print axioms Econometrics.Asymptotics.lln_cross_moment
#print axioms Econometrics.Asymptotics.lln_second_moment
#print axioms Econometrics.Asymptotics.covMat
#print axioms Econometrics.Asymptotics.clt_integral_euclidean_apply
#print axioms Econometrics.Asymptotics.clt_covMat_quad
#print axioms Econometrics.Asymptotics.clt_covMat_posSemidef
#print axioms Econometrics.Asymptotics.clt_tendstoInDistribution_congr_law
#print axioms Econometrics.Asymptotics.clt_multivariate_conv_dist
#print axioms Econometrics.Asymptotics.clt_sqrt_mul_inv
#print axioms Econometrics.Asymptotics.theorem_6_3
#print axioms Econometrics.Asymptotics.theorem_6_3_hasLaw
#print axioms Econometrics.Asymptotics.theorem_6_6
#print axioms Econometrics.Asymptotics.lemma_2_3_a
#print axioms Econometrics.Asymptotics.cmt_plim_prod
#print axioms Econometrics.Asymptotics.theorem_6_6_pair
#print axioms Econometrics.Asymptotics.cmt_plim_add
#print axioms Econometrics.Asymptotics.cmt_plim_mul
#print axioms Econometrics.Asymptotics.cmt_plim_div
#print axioms Econometrics.Asymptotics.PlimMat
#print axioms Econometrics.Asymptotics.cmt_plimMat_iff
#print axioms Econometrics.Asymptotics.cmt_plimMat_comp
#print axioms Econometrics.Asymptotics.cmt_plimMat_comp₂
#print axioms Econometrics.Asymptotics.cmt_plimMat_mul
#print axioms Econometrics.Asymptotics.cmt_plimMat_mulVec
#print axioms Econometrics.Asymptotics.cmt_continuousAt_matrix_inv
#print axioms Econometrics.Asymptotics.cmt_plimMat_inv
#print axioms Econometrics.Asymptotics.lemma_2_3_b
#print axioms Econometrics.Asymptotics.cmt_closure_preimage_subset
#print axioms Econometrics.Asymptotics.theorem_6_7
#print axioms Econometrics.Asymptotics.IsOpOne
#print axioms Econometrics.Asymptotics.IsOp
#print axioms Econometrics.Asymptotics.Isop
#print axioms Econometrics.Asymptotics.stochorder_isop_one_iff
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_iff_limsup
#print axioms Econometrics.Asymptotics.IsOpOne.exists_pos
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_of_isop
#print axioms Econometrics.Asymptotics.stochorder_isop_add
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_add
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_add_isop
#print axioms Econometrics.Asymptotics.stochorder_isop_of_norm_le_mul
#print axioms Econometrics.Asymptotics.stochorder_isop_smul_isOpOne
#print axioms Econometrics.Asymptotics.stochorder_isop_mul_isOpOne
#print axioms Econometrics.Asymptotics.stochorder_isop_mul
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_smul
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_mul
#print axioms Econometrics.Asymptotics.stochorder_isop_of_isOp
#print axioms Econometrics.Asymptotics.stochorder_isOpOne_of_tendstoInDistribution
#print axioms Econometrics.Asymptotics.stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution
#print axioms Econometrics.Asymptotics.stochorder_rpow_le
#print axioms Econometrics.Asymptotics.stochorder_markov
#print axioms Econometrics.Asymptotics.theorem_6_11
#print axioms Econometrics.Asymptotics.theorem_6_11_o
#print axioms Econometrics.Asymptotics.mulVecE
#print axioms Econometrics.Asymptotics.slutsky_mulVecE_apply
#print axioms Econometrics.Asymptotics.slutsky_continuous_mulVecE
#print axioms Econometrics.Asymptotics.slutsky_mulVecE_sub
#print axioms Econometrics.Asymptotics.slutsky_norm_le_sum_abs_euclidean
#print axioms Econometrics.Asymptotics.slutsky_norm_mulVecE_le
#print axioms Econometrics.Asymptotics.slutsky_isop_finset_sum
#print axioms Econometrics.Asymptotics.slutsky_isop_mulVecE
#print axioms Econometrics.Asymptotics.lemma_2_4_a
#print axioms Econometrics.Asymptotics.eq_2_1_7
#print axioms Econometrics.Asymptotics.lemma_2_4_b
#print axioms Econometrics.Asymptotics.eq_2_1_8
#print axioms Econometrics.Asymptotics.lemma_2_4_c
#print axioms Econometrics.Asymptotics.slutsky_inner_mulVecE
#print axioms Econometrics.Asymptotics.slutsky_map_multivariateGaussian_mulVecE
#print axioms Econometrics.Asymptotics.slutsky_tendstoInDistribution_id_of_hasLaw
#print axioms Econometrics.Asymptotics.lemma_2_4_c_gaussian
#print axioms Econometrics.Asymptotics.slutsky_quadForm
#print axioms Econometrics.Asymptotics.lemma_2_4_d
#print axioms Econometrics.Asymptotics.delta_remainder_le
#print axioms Econometrics.Asymptotics.theorem_6_8
#print axioms Econometrics.Asymptotics.theorem_6_8_gaussian
#print axioms Econometrics.Asymptotics.lemma_2_5
#print axioms Econometrics.Asymptotics.lemma_2_5_mvt_false
#print axioms Econometrics.Asymptotics.delta_method_real
#print axioms Econometrics.Asymptotics.theorem_6_9
#print axioms Econometrics.Asymptotics.theorem_6_10
#print axioms Econometrics.Asymptotics.IsAsymptoticallyNormal
#print axioms Econometrics.Asymptotics.delta_isAsymptoticallyNormal_of_tendstoInDistribution
#print axioms Econometrics.Asymptotics.moments_exists_trunc
#print axioms Econometrics.Asymptotics.moments_lintegral_norm_le_liminf
#print axioms Econometrics.Asymptotics.theorem_6_12
#print axioms Econometrics.Asymptotics.AsympUI
#print axioms Econometrics.Asymptotics.moments_indicator_le
#print axioms Econometrics.Asymptotics.theorem_6_13
#print axioms Econometrics.Asymptotics.AsympUI.eventually_lintegral_le
#print axioms Econometrics.Asymptotics.AsympUI.integrable
#print axioms Econometrics.Asymptotics.moments_clamp_err
#print axioms Econometrics.Asymptotics.moments_exists_clamp
#print axioms Econometrics.Asymptotics.theorem_6_14_real
#print axioms Econometrics.Asymptotics.theorem_6_14
#print axioms Econometrics.Asymptotics.lemma_2_1
#print axioms Econometrics.Asymptotics.moments_cut
#print axioms Econometrics.Asymptotics.moments_cex
#print axioms Econometrics.Asymptotics.moments_cex_integral
#print axioms Econometrics.Asymptotics.moments_cex_tendstoInMeasure
#print axioms Econometrics.Asymptotics.moments_cex_tendstoInDistribution
#print axioms Econometrics.Asymptotics.lemma_2_1_printed_false
#print axioms Econometrics.Asymptotics.moments_exercise_2_1
#print axioms Econometrics.Asymptotics.lindeberg_norm_exp_remainder_le
#print axioms Econometrics.Asymptotics.lindeberg_norm_prod_sub_prod_le
#print axioms Econometrics.Asymptotics.lindeberg_abs_one_sub_sub_exp_le
#print axioms Econometrics.Asymptotics.lindeberg_remainder_le_split
#print axioms Econometrics.Asymptotics.lindeberg_norm_charFun_sub_le
#print axioms Econometrics.Asymptotics.lindeberg_variance_le
#print axioms Econometrics.Asymptotics.lindeberg_prod_bound
#print axioms Econometrics.Asymptotics.lindeberg_clt
#print axioms Econometrics.Asymptotics.lindv_inner_eq_sum
#print axioms Econometrics.Asymptotics.lindv_integral_inner_sq
#print axioms Econometrics.Asymptotics.lindv_indicator_inner_le
#print axioms Econometrics.Asymptotics.lindv_integrable_indicator
#print axioms Econometrics.Asymptotics.lindeberg_clt_vector_quad
#print axioms Econometrics.Asymptotics.lindv_posSemidef_of_tendsto
#print axioms Econometrics.Asymptotics.lindv_sum_integral_inner_sq
#print axioms Econometrics.Asymptotics.lindeberg_clt_vector
#print axioms Econometrics.Asymptotics.lindv_indicator_le_rpow
#print axioms Econometrics.Asymptotics.lindv_lindeberg_of_lyapunov
#print axioms Econometrics.Asymptotics.lyapunov_clt_vector
#print axioms Econometrics.Asymptotics.lambdaMin
#print axioms Econometrics.Asymptotics.hclt_norm_sq_eq_dotProduct
#print axioms Econometrics.Asymptotics.hclt_lambdaMin_pos
#print axioms Econometrics.Asymptotics.hclt_lambdaMin_le
#print axioms Econometrics.Asymptotics.hclt_invSqrt_props
#print axioms Econometrics.Asymptotics.hclt_lambdaMin_mul_norm_sq_le
#print axioms Econometrics.Asymptotics.hclt_mulVecE_sum
#print axioms Econometrics.Asymptotics.hclt_integral_mulVecE_eq_zero
#print axioms Econometrics.Asymptotics.theorem_6_4
#print axioms Econometrics.Asymptotics.hclt_lyapunov_sum_le
#print axioms Econometrics.Asymptotics.theorem_6_5
#print axioms Econometrics.Asymptotics.maxNorm
#print axioms Econometrics.Asymptotics.maxbound_norm_le_maxNorm
#print axioms Econometrics.Asymptotics.maxbound_exists_le_of_le
#print axioms Econometrics.Asymptotics.maxbound_measure_lt_le
#print axioms Econometrics.Asymptotics.maxbound_tendsto_measure_lt
#print axioms Econometrics.Asymptotics.theorem_6_15
#print axioms Econometrics.Asymptotics.maxbound_asympUI_of_identDistrib
#print axioms Econometrics.Asymptotics.theorem_6_15_randomSample
#print axioms Econometrics.Asymptotics.maxbound_isop
#print axioms Econometrics.Asymptotics.cdf_measure_singleton_eq_zero
#print axioms Econometrics.Asymptotics.cdf_tendsto_of_tendsto
#print axioms Econometrics.Asymptotics.cdf_dense_continuousAt
#print axioms Econometrics.Asymptotics.cdf_isTight_of_tendsto
#print axioms Econometrics.Asymptotics.cdf_tendsto_iff
#print axioms Econometrics.Asymptotics.cdf_map_eq
#print axioms Econometrics.Asymptotics.cdf_tendstoInDistribution_iff
#print axioms Econometrics.Asymptotics.cdf_tendsto_of_tendsto_euclidean
#print axioms Econometrics.Asymptotics.cdf_tendsto_of_tendstoInDistribution_euclidean
#print axioms Econometrics.Asymptotics.fixreg_quad_vecMulVec
#print axioms Econometrics.Asymptotics.fixreg_sum_diag_vecMulVec
#print axioms Econometrics.Asymptotics.fixreg_tail_tendsto
#print axioms Econometrics.Asymptotics.fixreg_indicator_smul_le
#print axioms Econometrics.Asymptotics.fixreg_weighted_clt
#print axioms Econometrics.Asymptotics.fixreg_max_norm_le
#print axioms Econometrics.Asymptotics.fixreg_sqrt_n_gbar
#print axioms Econometrics.Asymptotics.trendWeight
#print axioms Econometrics.Asymptotics.fixreg_sum_succ
#print axioms Econometrics.Asymptotics.fixreg_sum_succ_sq
#print axioms Econometrics.Asymptotics.eq_2_12_9
#print axioms Econometrics.Asymptotics.eq_2_12_10
#print axioms Econometrics.Asymptotics.eq_2_12_11
#print axioms Econometrics.Asymptotics.indjoint_map_toLp_eq
#print axioms Econometrics.Asymptotics.indjoint_tendstoInDistribution_toLp
#print axioms Econometrics.Asymptotics.indjoint_tendstoInDistribution
#print axioms Econometrics.Asymptotics.indjoint_continuous_comp
#print axioms Econometrics.Asymptotics.indjoint_add
#print axioms Econometrics.Asymptotics.indjoint_sub
#print axioms Econometrics.Asymptotics.indjoint_add_conv
#print axioms Econometrics.Asymptotics.indjoint_conv_multivariateGaussian
#print axioms Econometrics.Asymptotics.indjoint_map_neg_multivariateGaussian
#print axioms Econometrics.Asymptotics.indjoint_neg_gaussian
#print axioms Econometrics.Asymptotics.indjoint_add_gaussian
#print axioms Econometrics.Asymptotics.indjoint_sub_gaussian
#print axioms Econometrics.Asymptotics.indjoint_fromBlocks_posSemidef
#print axioms Econometrics.Asymptotics.indjoint_map_stack_multivariateGaussian
#print axioms Econometrics.Asymptotics.indjoint_stack_gaussian
