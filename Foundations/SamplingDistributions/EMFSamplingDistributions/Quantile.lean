/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.CDF
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quantile functions and the probability integral transform

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §24.4, p. 792 (the
quantile), §24.12, p. 804 (the Skorokhod representation), §9 (p-values and critical values), and
Hayashi, *Econometrics* (2000), §1.4, pp. 37–42 (critical values). The quantile function of a
distribution function `F` is the generalised inverse `q_τ(F) = inf {x : F x ≥ τ}` (`quantile`),
stated for any Stieltjes function with limits `0` and `1` (in particular `cdf μ`).

Proved, for `0 < τ < 1`: `F(q_τ) ≥ τ` (`quantile_le_cdf`); the Galois connection
`q_τ ≤ x ↔ τ ≤ F x` (`quantile_le_iff`, `lt_quantile_iff`); monotonicity and left continuity in
`τ` (`quantile_mono`, `quantile_leftContinuous`); `F(q_τ) = τ` for continuous `F`
(`cdf_quantile_eq`) and uniqueness where `F` is strictly increasing (`quantile_eq_of_cdf_eq`).
For laws: no atoms gives a continuous `F` (`quantile_cdf_continuous`); the probability integral
transform `F(X) ~ U[0, 1]` (`quantile_pit`) and its inverse `q_U ~ μ` (`quantile_inverse_pit`);
`F(−u) = 1 − F(u)` for symmetric laws (Hansen, Exercise 5.8; `quantile_cdf_neg`); one- and
two-sided critical values (`quantile_upper_tail`, `quantile_two_sided`).

Correction: Hansen's definition on p. 792 ("the value such that `P(Y ≤ q_τ) = τ`", `τ ∈ [0, 1]`)
need not have a solution or may have many (`quantile_printed_def_false`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- The quantile function (generalised inverse) of a distribution function `F`:
`q_τ(F) = inf {x : F x ≥ τ}` (Hansen, §24.4, p. 792). For `τ ∉ (0, 1)` the infimum is that of an
empty or unbounded set, and the value is Lean's junk value; all results take `0 < τ < 1`. -/
noncomputable def quantile (F : ℝ → ℝ) (τ : ℝ) : ℝ := sInf {x | τ ≤ F x}

variable {F : StieltjesFunction ℝ}

/-- For `τ < 1` some `x` has `F x ≥ τ`. -/
theorem quantile_set_nonempty (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ} (hτ : τ < 1) :
    {x | τ ≤ F x}.Nonempty := by
  obtain ⟨x, hx⟩ := (h1.eventually (Ioi_mem_nhds hτ)).exists
  exact ⟨x, le_of_lt hx⟩

/-- For `τ > 0` the set `{x : F x ≥ τ}` is bounded below. -/
theorem quantile_set_bddBelow (h0 : Tendsto F atBot (𝓝 0)) {τ : ℝ} (hτ : 0 < τ) :
    BddBelow {x | τ ≤ F x} := by
  obtain ⟨b, hb⟩ := (h0.eventually (Iio_mem_nhds hτ)).exists_forall_of_atBot
  refine ⟨b, fun x (hx : τ ≤ F x) ↦ ?_⟩
  by_contra h
  exact absurd (hb x (le_of_lt (not_le.mp h))) (not_lt.mpr hx)

/-- The quantile attains the level: `F(q_τ) ≥ τ`, i.e. `P(X ≤ q_τ) ≥ τ` (right continuity). -/
theorem quantile_le_cdf (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : τ ≤ F (quantile F τ) := by
  set q := quantile F τ
  have hne := quantile_set_nonempty h1 hτ1
  have hbdd := quantile_set_bddBelow h0 hτ0
  have hev : ∀ᶠ x in 𝓝[>] q, τ ≤ F x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : q < x)
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact le_trans hy (F.mono hyx.le)
  have hc : Tendsto F (𝓝[>] q) (𝓝 (F q)) :=
    (F.right_continuous q).mono Set.Ioi_subset_Ici_self
  exact ge_of_tendsto hc hev

/-- **The Galois connection** between the quantile function and the distribution function: for
`0 < τ < 1`, `q_τ ≤ x ↔ τ ≤ F x`. -/
theorem quantile_le_iff (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) : quantile F τ ≤ x ↔ τ ≤ F x :=
  ⟨fun h ↦ (quantile_le_cdf h0 h1 hτ0 hτ1).trans (F.mono h),
    fun h ↦ csInf_le (quantile_set_bddBelow h0 hτ0) h⟩

/-- The strict form of the Galois connection: `x < q_τ ↔ F x < τ`. -/
theorem lt_quantile_iff (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) : x < quantile F τ ↔ F x < τ := by
  rw [← not_le, quantile_le_iff h0 h1 hτ0 hτ1, not_le]

/-- The quantile function is monotone in `τ` on `(0, 1)` (Hansen, p. 793). -/
theorem quantile_mono (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ τ' : ℝ}
    (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') : quantile F τ ≤ quantile F τ' := by
  rw [quantile_le_iff h0 h1 hτ0 (h.trans_lt hτ')]
  exact h.trans (quantile_le_cdf h0 h1 (hτ0.trans_le h) hτ')

/-- The quantile function is left continuous on `(0, 1)`. -/
theorem quantile_leftContinuous (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (quantile F) (𝓝[<] τ) (𝓝 (quantile F τ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hFa : F a < τ := (lt_quantile_iff h0 h1 hτ0 hτ1 a).mp ha
    have hpos : ∀ᶠ τ' in 𝓝[<] τ, max (F a) 0 < τ' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hFa hτ0)) fun _ h ↦ h.1
    filter_upwards [hpos, self_mem_nhdsWithin] with τ' h' (h'' : τ' < τ)
    exact (lt_quantile_iff h0 h1 ((le_max_right _ _).trans_lt h') (h''.trans hτ1) a).mpr
      ((le_max_left _ _).trans_lt h')
  · intro b hb
    have hpos : ∀ᶠ τ' in 𝓝[<] τ, 0 < τ' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hτ0) fun _ h ↦ h.1
    filter_upwards [hpos, self_mem_nhdsWithin] with τ' h' (h'' : τ' < τ)
    exact (quantile_mono h0 h1 h' hτ1 h''.le).trans_lt hb

/-- A continuous distribution function attains every level exactly: `F(q_τ) = τ`
(Hansen, §24.4, p. 792, where `q_τ` is defined by `P(Y ≤ q_τ) = τ`). -/
theorem cdf_quantile_eq (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (hc : Continuous F) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : F (quantile F τ) = τ := by
  refine le_antisymm ?_ (quantile_le_cdf h0 h1 hτ0 hτ1)
  have hev : ∀ᶠ x in 𝓝[<] quantile F τ, F x ≤ τ := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < quantile F τ)
    exact ((lt_quantile_iff h0 h1 hτ0 hτ1 x).mp hx).le
  exact le_of_tendsto ((hc.tendsto _).mono_left nhdsWithin_le_nhds) hev

/-- Uniqueness of the quantile: if `F x = τ` and `F` is strictly smaller to the left of `x`, then
`x = q_τ`. -/
theorem quantile_eq_of_cdf_eq (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    {τ x : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hx : F x = τ) (hstrict : ∀ y < x, F y < F x) :
    quantile F τ = x := by
  refine le_antisymm ((quantile_le_iff h0 h1 hτ0 hτ1 x).mpr hx.ge) ?_
  by_contra h
  have := hstrict _ (not_le.mp h)
  rw [hx] at this
  exact absurd (quantile_le_cdf h0 h1 hτ0 hτ1) (not_le.mpr this)

/-- A law without atoms has a continuous distribution function. -/
theorem quantile_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton a
  rw [measure_cdf, hμ, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) h

/-- Without atoms, `P(X < x) = P(X ≤ x) = F(x)`. -/
theorem quantile_measureReal_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (x : ℝ) : μ.real (Set.Iio x) = cdf μ x := by
  rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' (hμ x))]

/-- The **probability integral transform**: if `X ~ μ` and `μ` has no atoms (its distribution
function `F` is continuous) then `F(X)` is uniform on `[0, 1]` (Hansen, §9.6 p-values and §24.12,
p. 804). -/
theorem quantile_pit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) (hμ : ∀ x, μ {x} = 0) :
    HasLaw (fun ω ↦ cdf μ (X ω)) (volume.restrict (Set.Icc 0 1)) P := by
  set G := cdf μ
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hc := quantile_cdf_continuous μ hμ
  have hG : Measurable G := G.mono.measurable
  have hreal : ∀ u, 0 ≤ u → u < 1 → μ.real (G ⁻¹' Set.Iic u) = u := by
    intro u hu0 hu1
    have hlt : ∀ v, 0 < v → v < 1 → μ.real (G ⁻¹' Set.Iio v) = v := by
      intro v hv0 hv1
      have hset : G ⁻¹' Set.Iio v = Set.Iio (quantile G v) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio]
        exact (lt_quantile_iff h0 h1 hv0 hv1 x).symm
      rw [hset, quantile_measureReal_Iio μ hμ, cdf_quantile_eq h0 h1 hc hv0 hv1]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_) ?_
    · rcases lt_or_ge c 1 with hc1 | hc1
      · have hm : μ.real (G ⁻¹' Set.Iic u) ≤ μ.real (G ⁻¹' Set.Iio c) :=
          measureReal_mono fun x (hx : G x ≤ u) ↦ (hx.trans_lt hc' : G x < c)
        linarith [hlt c (hu0.trans_lt hc') hc1]
      · exact (measureReal_le_one).trans hc1
    · rcases hu0.eq_or_lt with h | h
      · rw [← h]; exact measureReal_nonneg
      · have hm : μ.real (G ⁻¹' Set.Iio u) ≤ μ.real (G ⁻¹' Set.Iic u) :=
          measureReal_mono fun x (hx : G x < u) ↦ (hx.le : G x ≤ u)
        linarith [hlt u h hu1]
  have hmap : μ.map G = volume.restrict (Set.Icc 0 1) := by
    refine Measure.ext_of_Iic _ _ fun u ↦ ?_
    rw [Measure.map_apply hG measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge u 0 with hu | hu
    · have e1 : G ⁻¹' Set.Iic u = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact hu.trans_le (cdf_nonneg μ x)
      have e2 : Set.Iic u ∩ Set.Icc 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro h1 h2; linarith
      rw [e1, e2, measure_empty, measure_empty]
    rcases lt_or_ge u 1 with hu1 | hu1
    · have e2 : Set.Iic u ∩ Set.Icc 0 1 = Set.Icc 0 u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu1.le⟩
      rw [e2, Real.volume_Icc, sub_zero, ← ofReal_measureReal, hreal u hu hu1]
    · have e1 : G ⁻¹' Set.Iic u = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (cdf_le_one μ x).trans hu1
      have e2 : Set.Iic u ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨h2.trans hu1, h1, h2⟩
      rw [e1, e2, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact HasLaw.fun_comp ⟨hG.aemeasurable, hmap⟩ hX

/-- The **inverse probability integral transform** (the Skorokhod representation): if `U` is
uniform on `[0, 1]` then `q_U(F)` has distribution function `F`, i.e. law `μ`, for every
probability law `μ` on `ℝ` (Hansen, §24.12, p. 804: `Y = q_U`). -/
theorem quantile_inverse_pit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc 0 1)) P) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (fun ω ↦ quantile (cdf μ) (U ω)) μ P := by
  set G := cdf μ
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hres : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hmono : MonotoneOn (quantile G) (Set.Ioo 0 1) := fun a ha b hb hab ↦
    quantile_mono h0 h1 ha.1 hb.2 hab
  have hmeas : AEMeasurable (quantile G) (volume.restrict (Set.Icc 0 1)) := by
    rw [hres]; exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
  have hmap : (volume.restrict (Set.Icc 0 1)).map (quantile G) = μ := by
    have : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (quantile G)) := by
      refine ⟨?_⟩
      rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      simp
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic, hres,
      Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf]
    have hset : quantile G ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = Set.Iic (G x) ∩ Set.Ioo 0 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
      constructor
      · rintro ⟨h, hu⟩; exact ⟨(quantile_le_iff h0 h1 hu.1 hu.2 x).mp h, hu⟩
      · rintro ⟨h, hu⟩; exact ⟨(quantile_le_iff h0 h1 hu.1 hu.2 x).mpr h, hu⟩
    rw [hset]
    refine le_antisymm ?_ ?_
    · calc volume (Set.Iic (G x) ∩ Set.Ioo 0 1) ≤ volume (Set.Icc 0 (G x)) :=
            measure_mono fun u hu ↦ ⟨hu.2.1.le, hu.1⟩
        _ = ENNReal.ofReal (G x) := by rw [Real.volume_Icc, sub_zero]
    · calc ENNReal.ofReal (G x) = volume (Set.Ioo 0 (G x)) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume (Set.Iic (G x) ∩ Set.Ioo 0 1) :=
            measure_mono fun u hu ↦ ⟨hu.2.le, hu.1, hu.2.trans_le (cdf_le_one μ x)⟩
  exact HasLaw.fun_comp ⟨hmeas, hmap⟩ hU

/-- Symmetric laws without atoms: `F(−u) = 1 − F(u)` (Hansen, Exercise 5.8, p. 154, for a law
symmetric about zero; Hayashi, p. 39). -/
theorem quantile_cdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x ↦ -x) = μ) (u : ℝ) : cdf μ (-u) = 1 - cdf μ u := by
  rw [cdf_eq_real, ← hsymm, map_measureReal_apply (by fun_prop) measurableSet_Iic, hsymm]
  have hset : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-u) = (Set.Iio u)ᶜ := by
    ext x; simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iio, quantile_measureReal_Iio μ hμ]

/-- **Critical values**: for a law without atoms and `0 < α < 1`, the critical value
`c = q_{1−α}` has upper-tail probability exactly `α`: `P(X > c) = α` (Hansen, §9.4 and Theorem
9.11, p. 250; Hayashi, p. 42 `F_α`). -/
theorem quantile_upper_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real (Set.Ioi (quantile (cdf μ) (1 - α))) = α := by
  have hc := cdf_quantile_eq (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
    (quantile_cdf_continuous μ hμ) (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hc]
  ring

/-- **Two-sided critical values** for a symmetric law without atoms (the `t` test, Hayashi, p. 37
Step 2: `Prob(−t_{α/2} < t < t_{α/2}) = 1 − α`): for `0 < α < 1` the value
`c = q_{1−α/2} > 0` satisfies `P(|X| > c) = α` and `P(−c < X < c) = 1 − α`. -/
theorem quantile_two_sided (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x ↦ -x) = μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < quantile (cdf μ) (1 - α / 2) ∧
      μ.real {x | quantile (cdf μ) (1 - α / 2) < |x|} = α ∧
      μ.real (Set.Ioo (-quantile (cdf μ) (1 - α / 2)) (quantile (cdf μ) (1 - α / 2))) =
        1 - α := by
  set c := quantile (cdf μ) (1 - α / 2)
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hF0 : cdf μ 0 = 1 / 2 := by
    have := quantile_cdf_neg μ hμ hsymm 0
    rw [neg_zero] at this
    linarith
  have hcpos : 0 < c := by
    rw [lt_quantile_iff h0 h1 (by linarith) (by linarith), hF0]
    linarith
  have hupper : μ.real (Set.Ioi c) = α / 2 := by
    have := quantile_upper_tail μ hμ (α := α / 2) (by linarith) (by linarith)
    exact this
  have hFc : cdf μ c = 1 - α / 2 := cdf_quantile_eq h0 h1 (quantile_cdf_continuous μ hμ)
    (by linarith) (by linarith)
  have hlower : μ.real (Set.Iio (-c)) = α / 2 := by
    rw [quantile_measureReal_Iio μ hμ, quantile_cdf_neg μ hμ hsymm, hFc]
    ring
  have hset : {x : ℝ | c < |x|} = Set.Ioi c ∪ Set.Iio (-c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi c) (Set.Iio (-c)) :=
    Set.disjoint_left.mpr fun x (h1 : c < x) (h2 : x < -c) ↦ by linarith
  have htwo : μ.real {x | c < |x|} = α := by
    rw [hset, measureReal_union hdisj measurableSet_Iio, hupper, hlower]
    ring
  refine ⟨hcpos, htwo, ?_⟩
  have hdiff : Set.Iio c \ Set.Iic (-c) = Set.Ioo (-c) c := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, not_le, Set.mem_Ioo]; tauto
  rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iio.mpr (by linarith))
    measurableSet_Iic, quantile_measureReal_Iio μ hμ, ← cdf_eq_real, quantile_cdf_neg μ hμ hsymm,
    hFc]
  ring

/-- **Hansen, §24.4, p. 792, the definition "`q_τ` is the value such that `P(Y ≤ q_τ) = τ`"
(for `τ ∈ [0, 1]`) is not well posed**: for `Y = 0` (the point mass at `0`) no `q` has
`P(Y ≤ q) = 1/2`, and every `q < 0` solves `P(Y ≤ q) = 0`. The generalised inverse `quantile`
is the corrected definition; it solves the equation when `F` is continuous (`cdf_quantile_eq`)
and the solution is unique when `F` is strictly increasing there (`quantile_eq_of_cdf_eq`). -/
theorem quantile_printed_def_false :
    (∀ q : ℝ, cdf (Measure.dirac 0) q ≠ 1 / 2) ∧
      (∀ q : ℝ, q < 0 → cdf (Measure.dirac 0) q = 0) := by
  have h : ∀ q : ℝ, cdf (Measure.dirac (0 : ℝ)) q = if 0 ≤ q then 1 else 0 := by
    intro q
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    split_ifs with hq <;> simp [hq]
  refine ⟨fun q ↦ ?_, fun q hq ↦ ?_⟩
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; simp [not_le.mpr hq]

end Econometrics.SamplingDistributions
