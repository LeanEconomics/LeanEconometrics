/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Consistency
import EMFErgodicStationary.ErgodicTheorem
import StructuralEstimation.GMULLN

/-!
# Uniform laws of large numbers (Hayashi Lemma 7.2, p. 459; Hansen Theorem 22.2, p. 764)

For an ergodic stationary process `{w_t}`, a compact `Θ ⊆ ℝ^p` (`Fin p → ℝ`), a function
`m(w; θ)` measurable in `w`, continuous in `θ` and dominated by an integrable envelope,
`(1/n) Σ_{t<n} m(w_t; ·) → E m(w_t; ·)` uniformly on `Θ`, almost surely and in probability, and
`θ ↦ E m(w_t; θ)` is continuous.

* `ulln_ae`: the general statement, with continuity in `θ` required only for almost every
  observation (Hansen's "continuous in `θ ∈ Θ` with probability one"). It is derived from Miao's
  `gm_ulln_scalar` (Birkhoff's theorem and a bracketing argument, DynamicProgramming
  `StructuralEstimation`): `m` is modified on a measurable null set `N` of observations (where it
  may be discontinuous) to be continuous everywhere, and by stationarity no `w_t` lies in `N`,
  almost surely. Uniform convergence in probability is obtained through measurable majorants of
  the bad events (countable dense subsets of `Θ`).
* `lemma_7_2` (**Lemma 7.2**, Hayashi; Newey and McFadden 1994, Lemma 2.4): Hayashi's statement,
  continuity for all `w_t`; `lemma_7_2_vec`: the vector version stated right below it, for
  Miao's sample moments `gₙ(θ) = (1/n) Σ g(w_t; θ)` with dominance `E sup_Θ ‖g‖ < ∞` in envelope
  form (sup norm on `ℝ^K`, implied by the Euclidean-norm condition).
* `theorem_22_2` (**Theorem 22.2**, Hansen): the i.i.d. case, a corollary (a random sample is
  ergodic stationary, F5's `erg_randomSample`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Uniform law of large numbers**, ergodic stationary data, continuity almost surely. Let
`{w_t}` be strictly stationary and ergodic, `Θ ⊆ ℝ^p` compact, `m(·; θ)` measurable for
`θ ∈ Θ`, `m(w; ·)` continuous on `Θ` for almost every `w` (under the law of `w_t`), and
`|m(w; θ)| ≤ d(w)` on `Θ` with `E d(w_t) < ∞`. Then almost surely, and in probability,
`sup_{θ∈Θ} |(1/n) Σ_{t<n} m(w_t; θ) − E m(w_t; θ)| → 0`, and `E m(w_t; ·)` is continuous on
`Θ`. -/
theorem ulln_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    (hc : ∀ᵐ w ∂(P.map (X 0)), ContinuousOn (m w) Θ) {d : E → ℝ}
    (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    (∀ᵐ ω ∂P, TendstoUniformlyOn (fun n θ => mObjective m X n ω θ)
      (fun θ => ∫ ω', m (X 0 ω') θ ∂P) atTop Θ) ∧
    UnifTendstoInProb P (mObjective m X) (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ ∧
    ContinuousOn (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ := by
  classical
  -- a measurable null set of observations off which `m(w; ·)` is continuous
  obtain ⟨N, hN0, hNm, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  set m' : E → (Fin p → ℝ) → ℝ := fun w θ => if w ∈ N then 0 else m w θ with hm'
  have hm'c : ∀ w, ContinuousOn (m' w) Θ := by
    intro w
    by_cases hw : w ∈ N
    · simp only [hm', hw, ↓reduceIte]
      exact continuousOn_const
    · simp only [hm', hw, ↓reduceIte]
      by_contra hcon
      exact hw (hN0 hcon)
  have hm'm : ∀ θ ∈ Θ, Measurable fun w => m' w θ := fun θ hθ =>
    Measurable.ite hNm measurable_const (hm θ hθ)
  have hm'dom : ∀ w, ∀ θ ∈ Θ, |m' w θ| ≤ |d w| := by
    intro w θ hθ
    by_cases hw : w ∈ N
    · simp only [hm', hw, ↓reduceIte, abs_zero]
      exact abs_nonneg _
    · simp only [hm', hw, ↓reduceIte]
      exact (hdom w θ hθ).trans (le_abs_self _)
  -- no observation falls in `N`, almost surely
  have hnull : ∀ t, P (X t ⁻¹' N) = 0 := by
    intro t
    have h0 : (P.map (X 0)) N = 0 := hNnull
    rw [← (stat_identDistrib hX hst t).map_eq, Measure.map_apply (hX t) hNm] at h0
    exact h0
  have hgood : ∀ᵐ ω ∂P, ∀ t, X t ω ∉ N := ae_all_iff.2 fun t => by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (hnull t)
    simpa using hω
  have hagree : ∀ ω, (∀ t, X t ω ∉ N) → ∀ n θ, mObjective m' X n ω θ = mObjective m X n ω θ := by
    intro ω hω n θ
    simp only [mObjective, hm']
    congr 1
    exact Finset.sum_congr rfl fun t _ => by simp only [hω t, ↓reduceIte]
  have hint_eq : ∀ θ, ∫ ω', m' (X 0 ω') θ ∂P = ∫ ω', m (X 0 ω') θ ∂P := by
    intro θ
    refine integral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    simp only [hm', hω 0, ↓reduceIte]
  -- Miao's uniform law of large numbers for the modified function
  have hstM : Miao.StructuralEstimation.IsStationary P X :=
    (isStrictlyStationary_iff_isStationary hX).1 hst
  have hergM : Miao.StructuralEstimation.IsErgodicProcess P X :=
    (erg_iff_isErgodicProcess hX hst).1 herg
  have hU := Miao.StructuralEstimation.gm_ulln_scalar hX hstM hergM hΘ hm'm hm'c hdi.abs
    hm'dom
  have hcont' : ContinuousOn (fun θ => ∫ ω', m' (X 0 ω') θ ∂P) Θ := by
    refine continuousOn_of_dominated (bound := fun ω => |d (X 0 ω)|)
      (fun θ hθ => ((hm'm θ hθ).comp (hX 0)).aestronglyMeasurable)
      (fun θ hθ => ae_of_all _ fun ω => ?_) hdi.abs (ae_of_all _ fun ω => hm'c _)
    rw [Real.norm_eq_abs]
    exact hm'dom _ θ hθ
  have hcont : ContinuousOn (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ := by
    simpa only [hint_eq] using hcont'
  have hae : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n θ => mObjective m X n ω θ)
      (fun θ => ∫ ω', m (X 0 ω') θ ∂P) atTop Θ := by
    filter_upwards [hU, hgood] with ω hω hωg
    have e1 : (fun n θ => mObjective m X n ω θ) = fun n θ => mObjective m' X n ω θ := by
      funext n θ
      rw [hagree ω hωg n θ]
    have e2 : (fun θ => ∫ ω', m (X 0 ω') θ ∂P) = fun θ => ∫ ω', m' (X 0 ω') θ ∂P := by
      funext θ
      rw [hint_eq θ]
    rw [e1, e2]
    exact hω
  refine ⟨hae, ?_, hcont⟩
  -- in probability: measurable majorants of the bad events
  obtain ⟨C, hCΘ, hCc, hΘC⟩ := hΘ.isSeparable.exists_countable_dense_subset
  set M : ℝ → ℕ → Set Ω := fun ε n => {ω | ∃ c ∈ C, ε / 2 <
      |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} ∪ ⋃ t, X t ⁻¹' N with hM
  refine unif_of_subset_measurable (M := M) (fun ε n => ?_) (fun ε hε n => ?_) (fun ε hε => ?_)
  · refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun t => hX t hNm)
    have heq : {ω | ∃ c ∈ C, ε / 2 < |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} =
        ⋃ c ∈ C, {ω | ε / 2 < |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [heq]
    refine MeasurableSet.biUnion hCc fun c hc => measurableSet_lt measurable_const ?_
    refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun t _ =>
      (hm'm c (hCΘ hc)).comp (hX t))
  · rintro ω ⟨θ, hθ, hle⟩
    by_cases hω : ∀ t, X t ω ∉ N
    · refine Or.inl ?_
      rw [Real.dist_eq, ← hagree ω hω n θ, ← hint_eq θ] at hle
      set f : (Fin p → ℝ) → ℝ := fun θ => mObjective m' X n ω θ - ∫ ω', m' (X 0 ω') θ ∂P
        with hf
      have hfc : ContinuousOn f Θ := by
        refine ContinuousOn.sub ?_ hcont'
        exact continuousOn_const.mul (continuousOn_finsetSum _ fun t _ => hm'c _)
      have hcl : f θ ∈ closure (f '' C) :=
        ((hfc θ hθ).mono hCΘ).mem_closure_image (hΘC hθ)
      obtain ⟨_, ⟨c, hc, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl (ε / 2) (half_pos hε)
      refine ⟨c, hc, ?_⟩
      rw [Real.dist_eq] at hdist
      have := abs_sub_abs_le_abs_sub (f θ) (f c)
      simp only [hf] at hle this hdist ⊢
      linarith
    · push Not at hω
      obtain ⟨t, ht⟩ := hω
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
  · filter_upwards [hU, hgood] with ω hω hωg
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hω (ε / 2) (half_pos hε)] with n hn
    simp only [hM, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, not_or,
      not_exists, not_and, not_lt]
    refine ⟨fun c hc => ?_, hωg⟩
    have := (hn c (hCΘ hc)).le
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this

/-- **Lemma 7.2** (uniform law of large numbers; Hayashi, p. 459, citing Newey and McFadden 1994,
Lemma 2.4). Let `{w_t}` be ergodic stationary, (i) `Θ` compact, (ii) `m(w_t; θ)` continuous in
`θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t` for all `θ ∈ Θ`, and the dominance
condition `|m(w_t; θ)| ≤ d(w_t)` on `Θ` with `E d(w_t) < ∞`. Then
`(1/n) Σ m(w_t; ·)` converges uniformly in probability to `E m(w_t; ·)` over `Θ`, and
`E m(w_t; θ)` is continuous in `θ`. -/
theorem lemma_7_2 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ w, ContinuousOn (m w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ) {d : E → ℝ}
    (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    UnifTendstoInProb P (mObjective m X) (fun θ => ∫ ω, m (X 0 ω) θ ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, m (X 0 ω) θ ∂P) Θ :=
  let h := ulln_ae hX hst herg hΘ hm (ae_of_all _ hc) hdi hdom
  ⟨h.2.1, h.2.2⟩

/-- Hayashi, p. 459, the vector version of Lemma 7.2: for `g(w_t; θ) ∈ ℝ^K` continuous in `θ` for
all `w_t`, measurable in `w_t`, with the dominance condition `E sup_Θ ‖g(w_t; θ)‖ < ∞` (envelope
form), `E g(w_t; θ)` is continuous and `gₙ(·) = (1/n) Σ g(w_t; ·)` (Miao's `gm_sampleMoment`)
converges uniformly in probability to `E g(w_t; ·)` (Miao's `gm_popMoment`) over `Θ`. -/
theorem lemma_7_2_vec {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hdom : Miao.StructuralEstimation.Assumption_12_1_7 P X g Θ) :
    UnifTendstoInProb P (Miao.StructuralEstimation.gm_sampleMoment X g)
      (Miao.StructuralEstimation.gm_popMoment P X g) Θ ∧
      ContinuousOn (Miao.StructuralEstimation.gm_popMoment P X g) Θ := by
  obtain ⟨D, -, hDi, hD⟩ := hdom
  have hi : ∀ i : Fin K, UnifTendstoInProb P (mObjective (fun w θ => g w θ i) X)
      (fun θ => ∫ ω, g (X 0 ω) θ i ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, g (X 0 ω) θ i ∂P) Θ := fun i =>
    lemma_7_2 hX hst herg hΘ (fun w => continuousOn_pi.1 (hc w) i)
      (fun θ hθ => measurable_pi_iff.1 (hm θ hθ) i) hDi
      (fun w θ hθ => (norm_le_pi_norm (g w θ) i).trans (hD w θ hθ))
  refine ⟨unif_vec_iff.2 fun i => (hi i).1, continuousOn_pi.2 fun i => (hi i).2⟩

/-- **Theorem 22.2** (uniform law of large numbers; Hansen, p. 764, citing *Probability and
Statistics for Economists*, Theorem 18.2). Assume (1) the observations are i.i.d. (a random
sample), (2) `ρ(Y, X, θ)` is continuous in `θ ∈ Θ` with probability one, (3)
`|ρ(Y, X, θ)| ≤ G(Y, X)` with `E G(Y, X) < ∞`, and (4) `Θ` is compact; with `ρ(·; θ)`
measurable. Then `sup_{θ∈Θ} |Sₙ(θ) − S(θ)| →p 0`. A corollary of `ulln_ae`. -/
theorem theorem_22_2 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (ulln_ae hW.measurable hst herg hΘ hm hc hGi hdom).2.1

end Econometrics.ExtremumEstimators
