/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.RandomSample
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Moments.Variance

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
