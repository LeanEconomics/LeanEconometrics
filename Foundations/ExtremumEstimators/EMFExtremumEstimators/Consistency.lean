/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.MeasurableArgmax
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import StructuralEstimation.GMConsistency
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Consistency under uniform convergence (Hayashi §7.2, pp. 456–457; Hansen §22.4, pp. 762–764)

The first consistency theorem for extremum estimators.

* `UnifTendstoInProb P Q Q₀ Θ` (Hayashi (7.2.1)–(7.2.2), Hansen **Definition 22.1**):
  `sup_{θ∈Θ} d(Qₙ(θ), Q₀(θ)) →p 0`, stated as `P{∃ θ ∈ Θ, ε ≤ d(Qₙ(θ), Q₀(θ))} → 0` for every
  `ε > 0` with Mathlib's outer measure, so no measurability of the supremum is needed. When the
  suprema are finite it is convergence in probability of the supremum (`unif_iff_sup`); for
  vector functions it is uniform convergence of each element (`unif_vec_iff`, Hayashi p. 457).
* Well-separated extrema (Hansen Theorem 22.1, condition 2): `IsWellSeparatedMax`,
  `IsWellSeparatedMin`; on a compact `Θ` a unique extremum of a continuous function is well
  separated (`wellSeparatedMax_of_compact`).
* `unif_continuousOn_limit`: a uniform-in-probability limit of continuous random functions is
  continuous (so Hayashi's Proposition 7.1 needs no continuity of `Q₀`).
* `theorem_22_1_step1` (Hansen's proof, p. 768): `S(θ̂) →p S(θ₀)`, from
  `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup_Θ |Sₙ − S|`; `theorem_22_1` (**Theorem 22.1**, p. 764): `θ̂ →p θ₀`
  under uniform convergence and a well-separated minimum; `theorem_22_1_max` for maximisers.
* `prop_7_1` (**Proposition 7.1**, Hayashi p. 457): with `Θ` compact, `Qₙ(θ)` continuous in `θ`
  and measurable in the data, `Q₀` uniquely maximised at `θ₀` and `Qₙ → Q₀` uniformly in
  probability, a measurable extremum estimator exists (Lemma 7.1) and every extremum estimator is
  consistent. The book cites Amemiya (1985, Theorem 4.1.1); `prop_7_1_min` is Hansen's
  orientation.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω T F : Type*} [MeasurableSpace Ω] [MetricSpace T] [PseudoMetricSpace F]

/-! ### Uniform convergence in probability -/

/-- Hayashi, (7.2.1)–(7.2.2), p. 457, and Hansen, **Definition 22.1** (p. 763): `Qₙ(·)`
converges *uniformly in probability* to the nonrandom `Q₀(·)` over `Θ`:
`sup_{θ∈Θ} d(Qₙ(θ), Q₀(θ)) →p 0`, in the form
`P{∃ θ ∈ Θ, ε ≤ d(Qₙ(θ), Q₀(θ))} → 0` for every `ε > 0` (outer measure). -/
def UnifTendstoInProb (P : Measure Ω) (Q : ℕ → Ω → T → F) (Q₀ : T → F) (Θ : Set T) : Prop :=
  ∀ ε > 0, Tendsto (fun n => P {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)}) atTop (𝓝 0)

omit [MetricSpace T] in
/-- Uniform convergence of almost every path gives uniform convergence in probability, when
the bad events are contained in measurable ones `M n ε` with the same property. -/
theorem unif_of_subset_measurable {P : Measure Ω} [IsFiniteMeasure P]
    {Q : ℕ → Ω → T → F} {Q₀ : T → F} {Θ : Set T} {M : ℝ → ℕ → Set Ω}
    (hM : ∀ ε n, MeasurableSet (M ε n))
    (hsub : ∀ ε > 0, ∀ n, {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)} ⊆ M ε n)
    (hae : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ M ε n) : UnifTendstoInProb P Q Q₀ Θ := by
  intro ε hε
  have h := Miao.StructuralEstimation.gm_tendsto_measure_of_ae_eventually (hM ε) (hae ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono (hsub ε hε n)

omit [MetricSpace T] in
/-- Hayashi, (7.2.1), p. 457: when every `θ ↦ |Qₙ(θ) − Q₀(θ)|` is bounded on the nonempty `Θ`,
uniform convergence in probability is convergence in probability of
`sup_{θ∈Θ} |Qₙ(θ) − Q₀(θ)|` to `0`. -/
theorem unif_iff_sup {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    (hne : Θ.Nonempty) (hbdd : ∀ n ω, BddAbove ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) :
    UnifTendstoInProb P Q Q₀ Θ ↔
      TendstoInMeasure P (fun n ω => sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) atTop
        (fun _ => 0) := by
  have hsub1 : ∀ ε n, {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)} ⊆
      {ω | ε ≤ dist (sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) 0} := by
    rintro ε n ω ⟨θ, hθ, h⟩
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at h ⊢
    refine h.trans ((le_csSup (hbdd n ω) ⟨θ, hθ, rfl⟩).trans (le_abs_self _))
  have hsub2 : ∀ ε > 0, ∀ n, {ω | ε ≤ dist (sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) 0} ⊆
      {ω | ∃ θ ∈ Θ, ε / 2 ≤ dist (Q n ω θ) (Q₀ θ)} := by
    intro ε hε n ω h
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at h ⊢
    have hnn : 0 ≤ sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ) := by
      obtain ⟨θ, hθ⟩ := hne
      exact (abs_nonneg _).trans (le_csSup (hbdd n ω) ⟨θ, hθ, rfl⟩)
    rw [abs_of_nonneg hnn] at h
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _)
      (show ε / 2 < sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ) by linarith)
    exact ⟨θ, hθ, hlt.le⟩
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ => zero_le) fun n => measure_mono (hsub2 ε hε n)
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono (hsub1 ε n)

omit [MetricSpace T] in
/-- Hayashi, p. 457: a sequence of vector random functions converges uniformly in probability
iff each element does (with the sup norm on `ℝ^q`; Hayashi uses the Euclidean norm, which is
equivalent). -/
theorem unif_vec_iff {P : Measure Ω} {q : ℕ} {h : ℕ → Ω → T → Fin q → ℝ}
    {h₀ : T → Fin q → ℝ} {Θ : Set T} :
    UnifTendstoInProb P h h₀ Θ ↔
      ∀ i, UnifTendstoInProb P (fun n ω θ => h n ω θ i) (fun θ => h₀ θ i) Θ := by
  constructor
  · intro H i ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨θ, hθ, hle⟩ =>
        ⟨θ, hθ, hle.trans (dist_le_pi_dist _ _ i)⟩
  · intro H ε hε
    have hsum := tendsto_finsetSum Finset.univ fun i _ => H i ε hε
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
    obtain ⟨θ, hθ, hle⟩ := hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    exact absurd hle (not_le.2 ((dist_pi_lt_iff hε).2 fun i => hcon i θ hθ))

/-- A uniform-in-probability limit of random functions that are continuous on `Θ` for every
data point is continuous on `Θ` (some data point is uniformly close, for every tolerance). -/
theorem unif_continuousOn_limit {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℕ → Ω → T → F} {Q₀ : T → F} {Θ : Set T} (hunif : UnifTendstoInProb P Q Q₀ Θ)
    (hc : ∀ n ω, ContinuousOn (Q n ω) Θ) : ContinuousOn Q₀ Θ := by
  have hex : ∀ m : ℕ, ∃ n ω, ∀ θ ∈ Θ, dist (Q n ω θ) (Q₀ θ) < 1 / ((m : ℝ) + 1) := by
    intro m
    have h := hunif (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
    have hne : {ω | ∃ θ ∈ Θ, 1 / ((m : ℝ) + 1) ≤ dist (Q n ω θ) (Q₀ θ)} ≠ Set.univ := by
      intro he
      rw [he, measure_univ] at hn
      exact lt_irrefl _ hn
    obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
    exact ⟨n, ω, hω⟩
  choose n ω hω using hex
  have hU : TendstoUniformlyOn (fun m => Q (n m) (ω m)) Q₀ atTop Θ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop M] with m hm θ hθ
    rw [dist_comm]
    refine (hω m θ hθ).trans (lt_of_le_of_lt ?_ hM)
    have : (M : ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hU.continuousOn (Eventually.of_forall fun m => hc (n m) (ω m)).frequently

/-! ### Well-separated extrema -/

/-- Hansen, Theorem 22.1, condition 2 (p. 764), maximisation orientation: `θ₀ ∈ Θ` is a
*well-separated* maximiser of `Q₀`: for every `ε > 0` there is `η > 0` with
`Q₀(θ) + η ≤ Q₀(θ₀)` whenever `θ ∈ Θ` and `‖θ − θ₀‖ ≥ ε` (that is,
`sup_{‖θ−θ₀‖≥ε} Q₀(θ) < Q₀(θ₀)`). -/
def IsWellSeparatedMax (Q₀ : T → ℝ) (Θ : Set T) (θ₀ : T) : Prop :=
  θ₀ ∈ Θ ∧ ∀ ε > 0, ∃ η > 0, ∀ θ ∈ Θ, ε ≤ dist θ θ₀ → Q₀ θ + η ≤ Q₀ θ₀

/-- Hansen, Theorem 22.1, condition 2 (p. 764): `θ₀` uniquely minimises `S` in the sense that
`inf_{θ:‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` for all `ε > 0`, stated with an explicit gap `η > 0` (so that
the empty or unbounded cases carry no junk value of `sInf`). -/
def IsWellSeparatedMin (S : T → ℝ) (Θ : Set T) (θ₀ : T) : Prop :=
  θ₀ ∈ Θ ∧ ∀ ε > 0, ∃ η > 0, ∀ θ ∈ Θ, ε ≤ dist θ θ₀ → S θ₀ + η ≤ S θ

omit [MetricSpace T] in
/-- A well-separated minimum of `S` is a well-separated maximum of `−S`. -/
theorem wellSeparatedMin_iff [MetricSpace T] (S : T → ℝ) (Θ : Set T) (θ₀ : T) :
    IsWellSeparatedMin S Θ θ₀ ↔ IsWellSeparatedMax (fun θ => -S θ) Θ θ₀ := by
  unfold IsWellSeparatedMin IsWellSeparatedMax
  refine and_congr_right fun _ => forall₂_congr fun ε _ => exists_congr fun η =>
    and_congr_right fun _ => forall₂_congr fun θ _ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- Hansen, p. 764 (and Theorem 22.3): on a compact `Θ`, a continuous `Q₀` with a unique
maximiser `θ₀ ∈ Θ` has a well-separated maximum. -/
theorem wellSeparatedMax_of_compact {Q₀ : T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ContinuousOn Q₀ Θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀) : IsWellSeparatedMax Q₀ Θ θ₀ := by
  refine ⟨hθ₀, fun ε hε => ?_⟩
  set K := Θ ∩ {θ | ε ≤ dist θ θ₀} with hKdef
  have hK : IsCompact K :=
    hΘ.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun θ hθ hd => ?_⟩
    have hmem : θ ∈ K := ⟨hθ, hd⟩
    rw [hKe] at hmem
    exact absurd hmem (Set.notMem_empty θ)
  · obtain ⟨θm, hθm, hmax⟩ := hK.exists_isMaxOn hKne (hc.mono Set.inter_subset_left)
    have hne : θm ≠ θ₀ := by
      intro he
      have hd : ε ≤ dist θm θ₀ := hθm.2
      rw [he, dist_self] at hd
      linarith
    refine ⟨Q₀ θ₀ - Q₀ θm, sub_pos.2 (huniq θm hθm.1 hne), fun θ hθ hd => ?_⟩
    have := isMaxOn_iff.1 hmax θ ⟨hθ, hd⟩
    linarith

/-- Hansen, p. 764: on a compact `Θ`, a continuous `S` with a unique minimiser `θ₀ ∈ Θ` has a
well-separated minimum. -/
theorem wellSeparatedMin_of_compact {S : T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ContinuousOn S Θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → S θ₀ < S θ) : IsWellSeparatedMin S Θ θ₀ :=
  (wellSeparatedMin_iff S Θ θ₀).2 (wellSeparatedMax_of_compact hΘ hc.neg hθ₀
    fun θ hθ hne => neg_lt_neg (huniq θ hθ hne))

/-! ### Hansen's Theorem 22.1 -/

omit [MetricSpace T] in
/-- Hansen, proof of Theorem 22.1, first step (p. 768): if `θ̂` minimises `Sₙ` over `Θ`, `θ₀ ∈ Θ`
minimises `S` and `Sₙ → S` uniformly in probability, then `S(θ̂) →p S(θ₀)`, because
`0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup_{θ∈Θ} |Sₙ(θ) − S(θ)|`. -/
theorem theorem_22_1_step1 {P : Measure Ω} {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hmin₀ : IsMinOn S₀ Θ θ₀) (hunif : UnifTendstoInProb P S S₀ Θ)
    {θh : ℕ → Ω → T} (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P (fun n ω => S₀ (θh n ω)) atTop (fun _ => S₀ θ₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hunif (ε / 2) (half_pos hε)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  obtain ⟨hmem, hmin⟩ := hθh n ω
  have h1 : S₀ θ₀ ≤ S₀ (θh n ω) := isMinOn_iff.1 hmin₀ _ hmem
  have h2 : S n ω (θh n ω) ≤ S n ω θ₀ := isMinOn_iff.1 hmin θ₀ hθ₀
  rw [abs_of_nonneg (sub_nonneg.2 h1)] at hω
  by_contra hcon
  push Not at hcon
  have a1 := (abs_lt.1 (hcon _ hmem)).1
  have a2 := (abs_lt.1 (hcon _ hθ₀)).2
  linarith

/-- **Theorem 22.1** (Hansen, p. 764). If (1) `Sₙ(θ)` converges in probability to `S(θ)`
uniformly over `θ ∈ Θ`, and (2) `θ₀` uniquely minimises `S(θ)` in the well-separated sense, then
every m-estimator `θ̂ ∈ argmin_Θ Sₙ` satisfies `θ̂ →p θ₀`. The proof is Hansen's (p. 768): by
`theorem_22_1_step1`, `S(θ̂) →p S(θ₀)`, and `‖θ̂ − θ₀‖ ≥ ε` forces `S(θ̂) − S(θ₀) ≥ η`. No
measurability of `θ̂` is needed (outer measure). -/
theorem theorem_22_1 {P : Measure Ω} {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hunif : UnifTendstoInProb P S S₀ Θ) (hsep : IsWellSeparatedMin S₀ Θ θ₀)
    {θh : ℕ → Ω → T} (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hθ₀, hgap⟩ := hsep
  have hmin₀ : IsMinOn S₀ Θ θ₀ := by
    rw [isMinOn_iff]
    intro θ hθ
    by_cases hd : θ = θ₀
    · rw [hd]
    · obtain ⟨η, hη, h⟩ := hgap (dist θ θ₀) (dist_pos.2 hd)
      linarith [h θ hθ le_rfl]
  have h1 := tendstoInMeasure_iff_dist.1 (theorem_22_1_step1 hθ₀ hmin₀ hunif hθh)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨η, hη, hgapε⟩ := hgap ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 η hη)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have := hgapε _ (hθh n ω).1 hω
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Hansen, Theorem 22.1 (p. 764), maximisation orientation (Hayashi's extremum estimators):
uniform convergence in probability and a well-separated maximum give `θ̂ →p θ₀`. -/
theorem theorem_22_1_max {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀)
    {θh : ℕ → Ω → T} (hθh : IsExtremumEstimator Q Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine theorem_22_1 (S := fun n ω θ => -Q n ω θ) (S₀ := fun θ => -Q₀ θ) (Θ := Θ) (θ₀ := θ₀)
    ?_ ?_ ?_
  · intro ε hε
    simpa only [dist_neg_neg] using hunif ε hε
  · rw [wellSeparatedMin_iff]
    simpa only [neg_neg] using hsep
  · rw [isMEstimatorMin_iff]
    simpa only [neg_neg] using hθh

/-- Consistency is a property of the tail: an estimator that is an extremum estimator for all
large `n` is consistent under the conditions of Theorem 22.1. -/
theorem cons_eventually {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀)
    {θh : ℕ → Ω → T} {N : ℕ}
    (hθh : ∀ n ≥ N, ∀ ω, θh n ω ∈ Θ ∧ IsMaxOn (Q n ω) Θ (θh n ω)) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  classical
  set θ' : ℕ → Ω → T := fun n ω => if N ≤ n then θh n ω else θ₀ with hθ'
  have hθ'est : IsExtremumEstimator (fun n ω θ => if N ≤ n then Q n ω θ else 0) Θ θ' := by
    intro n ω
    by_cases hn : N ≤ n
    · simp only [hθ', hn, ↓reduceIte]
      exact hθh n hn ω
    · simp only [hθ', hn, ↓reduceIte]
      exact ⟨hsep.1, isMaxOn_const⟩
  have hunif' : UnifTendstoInProb P (fun n ω θ => if N ≤ n then Q n ω θ else 0) Q₀ Θ := by
    intro ε hε
    refine (tendsto_congr' ?_).1 (hunif ε hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [hn, ↓reduceIte]
  have h := tendstoInMeasure_iff_dist.1 (theorem_22_1_max hunif' hsep hθ'est)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (tendsto_congr' ?_).1 (h ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [hθ', hn, ↓reduceIte]

/-! ### Hayashi's Proposition 7.1 -/

/-- **Proposition 7.1** (consistency with compact parameter space; Hayashi, p. 457). Suppose that
(i) `Θ` is compact, (ii) `Qₙ(θ)` is continuous in `θ` for any data, and (iii) `Qₙ(θ)` is a
measurable function of the data for all `θ ∈ Θ`. If there is a function `Q₀` such that
(a) (identification) `Q₀` is uniquely maximised on `Θ` at `θ₀ ∈ Θ`, and (b) (uniform
convergence) `Qₙ(·)` converges uniformly in probability to `Q₀(·)`, then a measurable extremum
estimator exists (Lemma 7.1) and every extremum estimator satisfies `θ̂ →p θ₀`. The continuity of
`Q₀` is not assumed: it follows from (ii) and (b) (`unif_continuousOn_limit`). -/
theorem prop_7_1 [MeasurableSpace T] [BorelSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hΘ : IsCompact Θ)
    (hc : ∀ n ω, ContinuousOn (Q n ω) Θ) (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => Q n ω θ)
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : UnifTendstoInProb P Q Q₀ Θ) :
    (∃ θh : ℕ → Ω → T, (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator Q Θ θh) ∧
      ∀ θh : ℕ → Ω → T, IsExtremumEstimator Q Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine ⟨?_, fun θh hθh => theorem_22_1_max hunif ?_ hθh⟩
  · have h := fun n => lemma_7_1 hΘ ⟨θ₀, hθ₀⟩ (hc n) (hm n)
    choose θh hmeas hmax using h
    exact ⟨θh, hmeas, hmax⟩
  · exact wellSeparatedMax_of_compact hΘ (unif_continuousOn_limit hunif hc) hθ₀ hid

/-- Hayashi, Proposition 7.1 (p. 457), minimisation orientation (Hansen's m-estimators): with
`Θ` compact, `Sₙ` continuous in `θ` and measurable in the data, `S₀` uniquely minimised at `θ₀`
and `Sₙ → S₀` uniformly in probability, a measurable minimiser exists and every minimiser is
consistent. -/
theorem prop_7_1_min [MeasurableSpace T] [BorelSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hΘ : IsCompact Θ)
    (hc : ∀ n ω, ContinuousOn (S n ω) Θ) (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => S n ω θ)
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → S₀ θ₀ < S₀ θ)
    (hunif : UnifTendstoInProb P S S₀ Θ) :
    (∃ θh : ℕ → Ω → T, (∀ n, Measurable (θh n)) ∧ IsMEstimatorMin S Θ θh) ∧
      ∀ θh : ℕ → Ω → T, IsMEstimatorMin S Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hunif' : UnifTendstoInProb P (fun n ω θ => -S n ω θ) (fun θ => -S₀ θ) Θ := by
    intro ε hε
    simpa only [dist_neg_neg] using hunif ε hε
  obtain ⟨h1, h2⟩ := prop_7_1 (Q := fun n ω θ => -S n ω θ) (Q₀ := fun θ => -S₀ θ) hΘ
    (fun n ω => (hc n ω).neg) (fun n θ hθ => (hm n θ hθ).neg) hθ₀
    (fun θ hθ hne => neg_lt_neg (hid θ hθ hne)) hunif'
  refine ⟨?_, fun θh hθh => h2 θh ((isMEstimatorMin_iff S Θ θh).1 hθh)⟩
  obtain ⟨θh, hmeas, hest⟩ := h1
  exact ⟨θh, hmeas, (isMEstimatorMin_iff S Θ θh).2 hest⟩

end Econometrics.ExtremumEstimators
