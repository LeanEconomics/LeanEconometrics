/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Basic
import StructuralEstimation.GMULLN
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurable maximisers: Lemma 7.1 (Hayashi §7.1, pp. 446–447)

Hayashi's **Lemma 7.1** (existence of extremum estimators), which the book cites to Gouriéroux
and Monfort (1995, Property 24.1): if the parameter space `Θ` is compact, `Qₙ(θ)` is continuous
in `θ` for every data point and measurable in the data for every `θ ∈ Θ`, then a *measurable*
maximiser exists. It is proved here for a compact nonempty `Θ` in any metric space `T` with its
Borel σ-algebra (Hayashi's `Θ ⊆ ℝ^p` is a special case).

The proof is a Kuratowski–Ryll-Nardzewski-type selection built by hand.

* `marg_measurableSet`: for closed `K`, the event "some maximiser of `Q(ω, ·)` over `Θ` lies in
  `K`" is measurable. With `D` countable dense in `Θ` and `C` countable dense in `Θ ∩ K`, it is
  `⋂_{d ∈ D} {Q(ω, d) ≤ sup_{c ∈ C} Q(ω, c)}`, because a continuous function on the compact set
  `Θ ∩ K` attains its maximum there and its supremum is the supremum over `C`.
* With a dense sequence `(d_j)` in `Θ` and radii `R/2^k`, the index `J_{k+1}(ω)` is the least `j`
  such that some maximiser lies within `R/2^{k+1}` of `d_j` and within `R/2^k` of `d_{J_k(ω)}`
  (`margIdx`). Each `J_k` is measurable (`marg_measurable_idx`, by Mathlib's `measurable_find`),
  `d_{J_k(ω)}` is Cauchy and stays within `R/2^k` of the argmax set (`marg_invariant`), so its
  limit is a maximiser, measurable as a pointwise limit of measurable maps (`lemma_7_1`).
* `lemma_7_1_min`: the minimisation orientation (Hansen's m-estimators).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric

variable {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T]

/-- The event that some maximiser of `Q(ω, ·)` over a compact `Θ` lies in a closed set `K` is
measurable, when `Q(ω, ·)` is continuous on `Θ` and `Q(·, θ)` is measurable for `θ ∈ Θ`. -/
theorem marg_measurableSet {Q : Ω → T → ℝ} {Θ K : Set T} (hΘ : IsCompact Θ) (hK : IsClosed K)
    (hc : ∀ ω, ContinuousOn (Q ω) Θ) (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) :
    MeasurableSet {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} := by
  obtain ⟨D, hDΘ, hDc, hΘD⟩ := hΘ.isSeparable.exists_countable_dense_subset
  by_cases hne : (Θ ∩ K).Nonempty
  swap
  · have : {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun θ hθ _ => hne ⟨θ, hθ⟩
    rw [this]
    exact MeasurableSet.empty
  have hΘK : IsCompact (Θ ∩ K) := hΘ.inter_right hK
  obtain ⟨C, hCΘK, hCc, hΘKC⟩ := hΘK.isSeparable.exists_countable_dense_subset
  have hCΘ : C ⊆ Θ := hCΘK.trans Set.inter_subset_left
  have hCne : C.Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact (mem_closure_iff_nhds.1 (hΘKC hθ) Set.univ Filter.univ_mem).imp fun _ h => h.2
  have : Countable ↥C := hCc.to_subtype
  have : Nonempty ↥C := hCne.to_subtype
  have heq : {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} =
      ⋂ d ∈ D, {ω | Q ω d ≤ ⨆ c : ↥C, Q ω c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨θ, hθ, hmax⟩ d hd
      have hbdd : BddAbove (Set.range fun c : ↥C => Q ω c) := by
        refine ⟨Q ω θ, ?_⟩
        rintro _ ⟨c, rfl⟩
        exact hmax c (hCΘ c.2)
      refine (hmax d (hDΘ hd)).trans ?_
      exact Miao.StructuralEstimation.gm_le_of_mem_closure hCΘK
        ((hc ω).mono Set.inter_subset_left) hθ (hΘKC hθ) fun c hc =>
          le_ciSup (f := fun c : ↥C => Q ω c) hbdd ⟨c, hc⟩
    · intro H
      obtain ⟨θs, hθs, hmaxs⟩ := hΘK.exists_isMaxOn hne ((hc ω).mono Set.inter_subset_left)
      have hsup : (⨆ c : ↥C, Q ω c) ≤ Q ω θs :=
        ciSup_le fun c => isMaxOn_iff.1 hmaxs c (hCΘK c.2)
      refine ⟨θs, hθs, fun θ' hθ' => ?_⟩
      exact Miao.StructuralEstimation.gm_le_of_mem_closure hDΘ (hc ω) hθ' (hΘD hθ')
        fun d hd => (H d hd).trans hsup
  rw [heq]
  refine MeasurableSet.biInter hDc fun d hd => measurableSet_le (hm d (hDΘ hd)) ?_
  exact Measurable.iSup fun c => hm c (hCΘ c.2)

/-- The selection condition: some maximiser of `Q(ω, ·)` over `Θ` lies within `R/2^{k+1}` of
`d_j` and within `R/2^k` of `d_i`. -/
def margGood (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω) (i k j : ℕ) : Prop :=
  ∃ θ ∈ Θ ∩ (closedBall (d j) (R / 2 ^ (k + 1)) ∩ closedBall (d i) (R / 2 ^ k)),
    ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ

omit [MeasurableSpace Ω] in
/-- The search predicate is satisfiable: an index satisfying `margGood`, or any index if there
is none. -/
theorem marg_exists (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω) (i k : ℕ) :
    ∃ j, margGood Q Θ d R ω i k j ∨ ¬ ∃ j', margGood Q Θ d R ω i k j' := by
  by_cases h : ∃ j', margGood Q Θ d R ω i k j'
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The next index of the selection: the least `j` with `margGood`. -/
noncomputable def margNext (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω)
    (i k : ℕ) : ℕ :=
  Nat.find (marg_exists Q Θ d R ω i k)

/-- The indices `J_k(ω)` of the selection: `J_0 = 0`, `J_{k+1} = margNext (J_k)`. -/
noncomputable def margIdx (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω => margNext Q Θ d R ω (margIdx Q Θ d R k ω) k

/-- Each selection index `J_k` is a measurable function of the data. -/
theorem marg_measurable_idx {Q : Ω → T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ∀ ω, ContinuousOn (Q ω) Θ) (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) (d : ℕ → T)
    (R : ℝ) (k : ℕ) : Measurable (margIdx Q Θ d R k) := by
  classical
  have hgood : ∀ i k j, MeasurableSet {ω | margGood Q Θ d R ω i k j} := fun i k j =>
    marg_measurableSet hΘ (isClosed_closedBall.inter isClosed_closedBall) hc hm
  have hnext : ∀ i k, Measurable fun ω => margNext Q Θ d R ω i k := by
    intro i k
    have h := measurable_find (p := fun ω j => margGood Q Θ d R ω i k j ∨
      ¬ ∃ j', margGood Q Θ d R ω i k j') (fun ω => marg_exists Q Θ d R ω i k)
      (fun j => by
        convert (hgood i k j).union (MeasurableSet.iUnion fun j' => hgood i k j').compl using 1
        ext ω
        simp)
    convert h using 2 with ω
    unfold margNext
    congr
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_to_countable' fun j => ?_
    have heq : margIdx Q Θ d R (k + 1) ⁻¹' {j} =
        ⋃ i, (margIdx Q Θ d R k ⁻¹' {i}) ∩ {ω | margNext Q Θ d R ω i k = j} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, margIdx]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i =>
      (ih (measurableSet_singleton i)).inter (hnext i k (measurableSet_singleton j))

omit [MeasurableSpace Ω] in
/-- The selection invariant: if `Θ ⊆ closedBall (d 0) R`, `(d_j)` is dense in `Θ` and the argmax
is nonempty, then some maximiser lies within `R/2^k` of `d_{J_k(ω)}`, and
`dist(d_{J_{k+1}}, d_{J_k}) ≤ R/2^{k+1} + R/2^k`. -/
theorem marg_invariant {Q : Ω → T → ℝ} {Θ : Set T} {d : ℕ → T} {R : ℝ} (hR0 : 0 < R)
    (hR : Θ ⊆ closedBall (d 0) R) (hdense : Θ ⊆ closure (Set.range d)) (ω : Ω)
    (hex : ∃ θ ∈ Θ, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) (k : ℕ) :
    (∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧ dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k) ∧
      dist (d (margIdx Q Θ d R (k + 1) ω)) (d (margIdx Q Θ d R k ω)) ≤
        R / 2 ^ (k + 1) + R / 2 ^ k := by
  classical
  have hstep : ∀ k, (∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧
      dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k) →
      margGood Q Θ d R ω (margIdx Q Θ d R k ω) k (margIdx Q Θ d R (k + 1) ω) := by
    intro k ⟨θ, hθ, hmax, hdist⟩
    have hgood : ∃ j, margGood Q Θ d R ω (margIdx Q Θ d R k ω) k j := by
      have hpos : (0 : ℝ) < R / 2 ^ (k + 1) := by positivity
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hdense hθ) _ hpos
      exact ⟨j, θ, ⟨hθ, mem_closedBall.2 hj.le, hdist⟩, hmax⟩
    have hspec := Nat.find_spec (marg_exists Q Θ d R ω (margIdx Q Θ d R k ω) k)
    have hgood' : margGood Q Θ d R ω (margIdx Q Θ d R k ω) k (margIdx Q Θ d R (k + 1) ω) := by
      rcases hspec with h | h
      · exact h
      · exact absurd hgood h
    exact hgood'
  have hinv : ∀ k, ∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧
      dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨θ, hθ, hmax⟩ := hex
      exact ⟨θ, hθ, hmax, by simpa [margIdx] using hR hθ⟩
    | succ k ih =>
      obtain ⟨θ, ⟨hθ, h1, -⟩, hmax⟩ := hstep k ih
      exact ⟨θ, hθ, hmax, mem_closedBall.1 h1⟩
  refine ⟨hinv k, ?_⟩
  obtain ⟨θ, ⟨-, h1, h2⟩, -⟩ := hstep k (hinv k)
  calc dist (d (margIdx Q Θ d R (k + 1) ω)) (d (margIdx Q Θ d R k ω))
      ≤ dist (d (margIdx Q Θ d R (k + 1) ω)) θ + dist θ (d (margIdx Q Θ d R k ω)) :=
        dist_triangle _ _ _
    _ ≤ R / 2 ^ (k + 1) + R / 2 ^ k := by
        rw [dist_comm]
        exact add_le_add (mem_closedBall.1 h1) (mem_closedBall.1 h2)

/-- **Lemma 7.1** (existence of extremum estimators; Hayashi, p. 446). Suppose that (i) the
parameter space `Θ` is compact (and nonempty), (ii) `Q(ω, θ)` is continuous in `θ` on `Θ` for any
data `ω`, and (iii) `Q(ω, θ)` is a measurable function of the data for every `θ ∈ Θ`. Then there
is a measurable function `θ̂` of the data with `θ̂(ω) ∈ Θ` maximising `Q(ω, ·)` over `Θ`. Here `Θ`
is a compact subset of any metric space with its Borel σ-algebra (Hayashi: `Θ ⊆ ℝ^p`); the book
cites Gouriéroux and Monfort (1995, Property 24.1). -/
theorem lemma_7_1 [MeasurableSpace T] [BorelSpace T] {Q : Ω → T → ℝ} {Θ : Set T}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) (hc : ∀ ω, ContinuousOn (Q ω) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) :
    ∃ θh : Ω → T, Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧ IsMaxOn (Q ω) Θ (θh ω) := by
  obtain ⟨D, hDΘ, hDc, hΘD⟩ := hΘ.isSeparable.exists_countable_dense_subset
  have hDne : D.Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact (mem_closure_iff_nhds.1 (hΘD hθ) Set.univ Filter.univ_mem).imp fun _ h => h.2
  obtain ⟨d, rfl⟩ := hDc.exists_eq_range hDne
  obtain ⟨r, hr⟩ := hΘ.isBounded.subset_closedBall (d 0)
  set R := max r 1 with hRdef
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : Θ ⊆ closedBall (d 0) R := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hex : ∀ ω, ∃ θ ∈ Θ, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ := fun ω => by
    obtain ⟨θ, hθ, hmax⟩ := hΘ.exists_isMaxOn hne (hc ω)
    exact ⟨θ, hθ, fun θ' hθ' => isMaxOn_iff.1 hmax θ' hθ'⟩
  set f : ℕ → Ω → T := fun k ω => d (margIdx Q Θ d R k ω) with hf
  have hfΘ : ∀ k ω, f k ω ∈ Θ := fun k ω => hDΘ ⟨_, rfl⟩
  have hcauchy : ∀ ω, CauchySeq fun k => f k ω := by
    intro ω
    refine cauchySeq_of_le_geometric_two (C := 4 * R) fun k => ?_
    have h := (marg_invariant hR0 hR hΘD ω (hex ω) k).2
    have e1 : R / 2 ^ (k + 1) = R / 2 ^ k / 2 := by rw [pow_succ, div_div]
    have e2 : 4 * R / 2 / 2 ^ k = 2 * (R / 2 ^ k) := by ring
    have hp : 0 ≤ R / 2 ^ k := by positivity
    rw [e1] at h
    rw [e2, dist_comm]
    simp only [hf]
    linarith
  have hlim : ∀ ω, ∃ a ∈ Θ, Tendsto (fun k => f k ω) atTop (𝓝 a) := fun ω =>
    cauchySeq_tendsto_of_isComplete hΘ.isComplete (fun k => hfΘ k ω) (hcauchy ω)
  choose θh hθhΘ hθh using hlim
  refine ⟨θh, ?_, fun ω => ⟨hθhΘ ω, ?_⟩⟩
  · exact measurable_of_tendsto_metrizable
      (fun k => measurable_from_nat.comp (marg_measurable_idx hΘ hc hm d R k))
      (tendsto_pi_nhds.2 hθh)
  · rw [isMaxOn_iff]
    intro θ' hθ'
    have hS : IsClosed (Θ ∩ Q ω ⁻¹' Set.Ici (Q ω θ')) :=
      (hc ω).preimage_isClosed_of_isClosed hΘ.isClosed isClosed_Ici
    have hmem : θh ω ∈ closure (Θ ∩ Q ω ⁻¹' Set.Ici (Q ω θ')) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have h1 : Tendsto (fun k : ℕ => R * (1 / 2) ^ k) atTop (𝓝 (R * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul R
      rw [mul_zero] at h1
      obtain ⟨k, hk1, hk2⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
        (Metric.tendsto_nhds.1 (hθh ω) _ (half_pos hε))).exists
      obtain ⟨θ, hθ, hmax, hdist⟩ := (marg_invariant hR0 hR hΘD ω (hex ω) k).1
      refine ⟨θ, ⟨hθ, hmax θ' hθ'⟩, ?_⟩
      have e : R * (1 / 2) ^ k = R / 2 ^ k := by rw [one_div_pow, mul_one_div]
      rw [e] at hk1
      calc dist (θh ω) θ ≤ dist (θh ω) (f k ω) + dist (f k ω) θ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le (by rwa [dist_comm] at hk2) ?_
          rw [dist_comm]
          exact hdist.trans hk1.le
        _ = ε := add_halves ε
    exact (hS.closure_eq ▸ hmem).2

/-- Hayashi, Lemma 7.1 (p. 446), minimisation orientation (Hansen's m-estimators, §22.1): under
the same conditions a measurable minimiser exists. -/
theorem lemma_7_1_min [MeasurableSpace T] [BorelSpace T] {S : Ω → T → ℝ} {Θ : Set T}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) (hc : ∀ ω, ContinuousOn (S ω) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun ω => S ω θ) :
    ∃ θh : Ω → T, Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧ IsMinOn (S ω) Θ (θh ω) := by
  obtain ⟨θh, hmeas, h⟩ := lemma_7_1 (Q := fun ω θ => -S ω θ) hΘ hne (fun ω => (hc ω).neg)
    fun θ hθ => (hm θ hθ).neg
  exact ⟨θh, hmeas, fun ω => ⟨(h ω).1, (ext_isMinOn_iff_neg _ _ _).2 (h ω).2⟩⟩

end Econometrics.ExtremumEstimators
