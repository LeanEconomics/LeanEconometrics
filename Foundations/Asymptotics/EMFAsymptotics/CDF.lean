/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Modes
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Algebra.Module.Cardinality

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
