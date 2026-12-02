/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bootstrap continuous mapping, Slutsky and the distribution-function form (Hansen §10.12)

Convergence in bootstrap distribution (`BootTendstoInDistr`, Definition 10.2) asks
`E* f(Z*ₙ) →p E f(Z)` for bounded continuous `f`. This module extends it to bounded measurable
test functions that are continuous almost everywhere under the limit law, which gives the
bootstrap continuous mapping theorem and the distribution-function form of Definition 10.2.

* `pmLower`, `pmUpper`: the Lipschitz lower and upper envelopes (inf- and sup-convolutions)
  `inf_y (h(y) + k·d(x, y))` of a bounded function; they are `k`-Lipschitz and converge to `h`
  at every continuity point of `h`.
* `pm_tendstoInMeasure_of_lipschitz` (the portmanteau step "in probability"): if
  `E* f(W*ₙ) →p ∫ f dν` for every bounded Lipschitz `f`, then the same holds for every bounded
  measurable `h` continuous `ν`-almost everywhere. The proof sandwiches `h` between the two
  envelopes and uses dominated convergence under `ν`.
* **Theorem 10.5** (`theorem_10_5`): `Z*ₙ →d* ν` and `ν(D_g) = 0` imply `g(Z*ₙ) →d* g(Z)`.
  (The book prints the null condition as `P*[Z* ∈ D_g] = 0`; it is a condition on the limit.)
* **Definition 10.2** as printed (`pm_cdf_of_bootTendstoInDistr`): for a real statistic,
  `Z*ₙ →d* ν` in the bounded-continuous form implies `P*[Z*ₙ ≤ x] →p ν(−∞, x]` at every `x`
  with `ν{x} = 0`.
* The bootstrap Slutsky theorem (`pm_slutsky`): if `Z*ₙ →d* ν` and `d(W*ₙ, Z*ₙ) →p* 0` then
  `W*ₙ →d* ν`; and tightness in probability (`pm_tight`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Lipschitz envelopes -/

/-- The Lipschitz lower envelope (inf-convolution) `φₖ(x) = inf_y (h(y) + k·d(x, y))`. -/
noncomputable def pmLower {E : Type*} [PseudoMetricSpace E] (h : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  ⨅ y, (h y + k * dist x y)

/-- The Lipschitz upper envelope `ψₖ(x) = sup_y (h(y) − k·d(x, y))`. -/
noncomputable def pmUpper {E : Type*} [PseudoMetricSpace E] (h : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  -pmLower (fun y => -h y) k x

variable {E : Type*} [PseudoMetricSpace E]

/-- The infimum defining `φₖ` is bounded below when `h` is bounded. -/
theorem pm_bddBelow {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    BddBelow (Set.range fun y => h y + k * dist x y) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := (abs_le.1 (hb y)).1
  have h2 : (0 : ℝ) ≤ k * dist x y := by positivity
  linarith

/-- `φₖ ≤ h`. -/
theorem pm_lower_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    pmLower h k x ≤ h x :=
  (ciInf_le (pm_bddBelow hb k x) x).trans (by simp)

/-- `−M ≤ φₖ`. -/
theorem pm_neg_le_lower {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    -M ≤ pmLower h k x := by
  have : Nonempty E := ⟨x⟩
  refine le_ciInf fun y => ?_
  have h1 := (abs_le.1 (hb y)).1
  have h2 : (0 : ℝ) ≤ k * dist x y := by positivity
  linarith

/-- `|φₖ| ≤ M`. -/
theorem pm_abs_lower_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    |pmLower h k x| ≤ M :=
  abs_le.2 ⟨pm_neg_le_lower hb k x, (pm_lower_le hb k x).trans (abs_le.1 (hb x)).2⟩

/-- `φₖ(x) ≤ φₖ(x') + k·d(x, x')`. -/
theorem pm_lower_le_add {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x x' : E) :
    pmLower h k x ≤ pmLower h k x' + k * dist x x' := by
  have : Nonempty E := ⟨x⟩
  have key : pmLower h k x - k * dist x x' ≤ pmLower h k x' := by
    refine le_ciInf fun y => ?_
    have h1 := ciInf_le (pm_bddBelow hb k x) y
    have h2 : (k : ℝ) * dist x y ≤ k * dist x x' + k * dist x' y := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle x x' y) (Nat.cast_nonneg k)
    change pmLower h k x ≤ h y + k * dist x y at h1
    linarith
  linarith

/-- `φₖ` is `k`-Lipschitz. -/
theorem pm_lower_lipschitz {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (pmLower h k) :=
  LipschitzWith.of_le_add_mul _ fun x x' => by
    have := pm_lower_le_add hb k x x'
    push_cast
    exact this

/-- At a continuity point `x` of `h`, `φₖ(x) → h(x)`. -/
theorem pm_lower_tendsto {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) {x : E}
    (hx : ContinuousAt h x) : Tendsto (fun k : ℕ => pmLower h k x) atTop (𝓝 (h x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun k => (pm_lower_le hb k x).trans_lt ha⟩
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hx ((h x - a) / 2) (by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb x)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * M + 1) / δ)] with k hk
  have : Nonempty E := ⟨x⟩
  have hk' : 2 * M + 1 ≤ k * δ := by rwa [div_le_iff₀ hδ] at hk
  have key : (a + h x) / 2 ≤ pmLower h k x := by
    refine le_ciInf fun y => ?_
    have h0 : (0 : ℝ) ≤ k * dist x y := by positivity
    by_cases hy : dist y x < δ
    · have h1 := hδh hy
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    · have h1 : (k : ℝ) * δ ≤ k * dist x y := by
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hy) (Nat.cast_nonneg k)
      have h2 := (abs_le.1 (hb y)).1
      have h3 := (abs_le.1 (hb x)).2
      linarith
  linarith

/-- `h ≤ ψₖ`. -/
theorem pm_le_upper {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    h x ≤ pmUpper h k x := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  have := pm_lower_le hb' k x
  simp only [pmUpper]
  linarith

/-- `|ψₖ| ≤ M`. -/
theorem pm_abs_upper_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    |pmUpper h k x| ≤ M := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  simp only [pmUpper, abs_neg]
  exact pm_abs_lower_le hb' k x

/-- `ψₖ` is `k`-Lipschitz. -/
theorem pm_upper_lipschitz {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (pmUpper h k) := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  refine LipschitzWith.of_le_add_mul _ fun x x' => ?_
  have := pm_lower_le_add hb' k x' x
  simp only [pmUpper]
  push_cast
  rw [dist_comm] at this
  linarith

/-- At a continuity point `x` of `h`, `ψₖ(x) → h(x)`. -/
theorem pm_upper_tendsto {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) {x : E}
    (hx : ContinuousAt h x) : Tendsto (fun k : ℕ => pmUpper h k x) atTop (𝓝 (h x)) := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  have := (pm_lower_tendsto hb' hx.neg).neg
  simp only [neg_neg] at this
  exact this

/-! ### The portmanteau step in bootstrap probability -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Z*ₙ` satisfies the Lipschitz form of bootstrap convergence: `E* f(Z*ₙ) →p ∫ f dν` for every
bounded Lipschitz `f`. -/
def BootLipConv (P : Measure Ω) (W : ℕ → Ω → BootSpace → E) [MeasurableSpace E]
    (ν : Measure E) : Prop :=
  ∀ (f : E → ℝ) (K : ℝ≥0) (C : ℝ), LipschitzWith K f → (∀ x, |f x| ≤ C) →
    TendstoInMeasure P (fun n ω => ∫ b, f (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, f x ∂ν)

omit [PseudoMetricSpace E] in
/-- A bounded function of a bootstrap statistic is integrable under `P*`. -/
theorem pm_integrable [MeasurableSpace E] {W : BootSpace → E} (hW : Measurable W) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun b => f (W b)) bootMeasure :=
  Integrable.of_bound (hf.comp hW).aestronglyMeasurable C
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hC _)

/-- **The portmanteau step in bootstrap probability.** If `E* f(W*ₙ) →p ∫ f dν` for every
bounded Lipschitz `f`, then `E* h(W*ₙ) →p ∫ h dν` for every bounded measurable `h` which is
continuous `ν`-almost everywhere. -/
theorem pm_tendstoInMeasure_of_lipschitz [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {W : ℕ → Ω → BootSpace → E} (hW : ∀ n ω, Measurable (W n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (hlip : BootLipConv P W ν) {h : E → ℝ}
    (hm : Measurable h) {M : ℝ} (hb : ∀ x, |h x| ≤ M) (hc : ∀ᵐ x ∂ν, ContinuousAt h x) :
    TendstoInMeasure P (fun n ω => ∫ b, h (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, h x ∂ν) := by
  have hlo : Tendsto (fun k : ℕ => ∫ x, pmLower h k x ∂ν) atTop (𝓝 (∫ x, h x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (pm_lower_lipschitz hb k).continuous.aestronglyMeasurable)
      (integrable_const M)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pm_abs_lower_le hb k x)
      (hc.mono fun x hx => pm_lower_tendsto hb hx)
  have hhi : Tendsto (fun k : ℕ => ∫ x, pmUpper h k x ∂ν) atTop (𝓝 (∫ x, h x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (pm_upper_lipschitz hb k).continuous.aestronglyMeasurable)
      (integrable_const M)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pm_abs_upper_le hb k x)
      (hc.mono fun x hx => pm_upper_tendsto hb hx)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨k, hk1, hk2⟩ := ((hlo.eventually (Metric.ball_mem_nhds _ hε3)).and
    (hhi.eventually (Metric.ball_mem_nhds _ hε3))).exists
  simp only [Real.dist_eq, abs_lt] at hk1 hk2
  have h1 := tendstoInMeasure_iff_dist.1 (hlip (pmLower h k) k M (pm_lower_lipschitz hb k)
    (pm_abs_lower_le hb k)) (ε / 3) hε3
  have h2 := tendstoInMeasure_iff_dist.1 (hlip (pmUpper h k) k M (pm_upper_lipschitz hb k)
    (pm_abs_upper_le hb k)) (ε / 3) hε3
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hlo' : ∫ b, pmLower h k (W n ω b) ∂bootMeasure ≤ ∫ b, h (W n ω b) ∂bootMeasure :=
    integral_mono (pm_integrable (hW n ω) (pm_lower_lipschitz hb k).continuous.measurable
      (pm_abs_lower_le hb k)) (pm_integrable (hW n ω) hm hb) fun b => pm_lower_le hb k _
  have hhi' : ∫ b, h (W n ω b) ∂bootMeasure ≤ ∫ b, pmUpper h k (W n ω b) ∂bootMeasure :=
    integral_mono (pm_integrable (hW n ω) hm hb) (pm_integrable (hW n ω)
      (pm_upper_lipschitz hb k).continuous.measurable (pm_abs_upper_le hb k))
      fun b => pm_le_upper hb k _
  by_contra hcon
  rw [not_or, not_le, not_le, abs_lt, abs_lt] at hcon
  rw [le_abs] at hω
  rcases hω with hω | hω <;> linarith [hcon.1.1, hcon.1.2, hcon.2.1, hcon.2.2]

/-- Bounded continuous convergence implies the Lipschitz form. -/
theorem pm_lipConv [MeasurableSpace E] {P : Measure Ω} {W : ℕ → Ω → BootSpace → E}
    {ν : Measure E} (h : BootTendstoInDistr P W ν) : BootLipConv P W ν := by
  intro f K C hf hC
  set F : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ (2 * C) fun x y => by
      change dist (f x) (f y) ≤ 2 * C
      rw [Real.dist_eq]
      have h1 := abs_le.1 (hC x)
      have h2 := abs_le.1 (hC y)
      exact abs_le.2 ⟨by linarith, by linarith⟩ with hF
  have hFf : ∀ x, F x = f x := fun _ => rfl
  have := h F
  simp only [hFf] at this
  exact this

/-- Bootstrap convergence in distribution extends to bounded measurable test functions that are
continuous almost everywhere under the limit law. -/
theorem pm_tendstoInMeasure_ae_continuous [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {W : ℕ → Ω → BootSpace → E} (hW : ∀ n ω, Measurable (W n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (h : BootTendstoInDistr P W ν) {f : E → ℝ}
    (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (hc : ∀ᵐ x ∂ν, ContinuousAt f x) :
    TendstoInMeasure P (fun n ω => ∫ b, f (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, f x ∂ν) :=
  pm_tendstoInMeasure_of_lipschitz hW (pm_lipConv h) hm hb hc

/-- **Theorem 10.5** (Bootstrap continuous mapping theorem; Hansen, p. 273): if `Z*ₙ →d* Z`
(law `ν`) and the set `D_g` of discontinuity points of the measurable map `g` has
`P[Z ∈ D_g] = 0`, then `g(Z*ₙ) →d* g(Z)`. (The book prints the null condition as
`P*[Z* ∈ D_g] = 0`; it concerns the limit; corrections.) -/
theorem theorem_10_5 {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} (hZ : ∀ n ω, Measurable (Z n ω)) {ν : Measure E}
    [IsProbabilityMeasure ν] (h : BootTendstoInDistr P Z ν) {g : E → F} (hg : Measurable g)
    (hD : ν {x | ¬ContinuousAt g x} = 0) :
    BootTendstoInDistr P (fun n ω b => g (Z n ω b)) (ν.map g) := by
  intro f
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  refine pm_tendstoInMeasure_ae_continuous (f := fun x => f (g x)) hZ h
    (f.continuous.measurable.comp hg) (M := ‖f‖)
    (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD] with x hx
  simp only [not_not] at hx
  exact f.continuous.continuousAt.comp hx

/-- The bootstrap continuous mapping theorem for a continuous map (Theorem 10.5 with
`D_g = ∅`; no measurability is needed). -/
theorem pm_continuous_map {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {ν : Measure E} (h : BootTendstoInDistr P Z ν) {g : E → F}
    (hg : Continuous g) : BootTendstoInDistr P (fun n ω b => g (Z n ω b)) (ν.map g) := by
  intro f
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h (f.compContinuous ⟨g, hg⟩)

omit [PseudoMetricSpace E] in
/-- **Definition 10.2** (Hansen, p. 272): for a real bootstrap statistic, convergence in the
bounded-continuous form (`BootTendstoInDistr`) implies the distribution-function form as printed
(`BootTendstoInDistrCdf`): `P*[Z*ₙ ≤ x] →p P[Z ≤ x]` at every continuity point `x` of the limit
distribution function. -/
theorem pm_cdf_of_bootTendstoInDistr {P : Measure Ω} {Z : ℕ → Ω → BootSpace → ℝ}
    (hZ : ∀ n ω, Measurable (Z n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : BootTendstoInDistr P Z ν) : BootTendstoInDistrCdf P Z ν := by
  intro x hx
  have hb : ∀ y, |(Set.Iic x).indicator (1 : ℝ → ℝ) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ Set.Iic x <;> simp [hy]
  have hc : ∀ᵐ y ∂ν, ContinuousAt ((Set.Iic x).indicator (1 : ℝ → ℝ)) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 hy) with hlt | hgt
    · have he : (Set.Iic x).indicator (1 : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        exact Set.indicator_of_mem (Set.mem_Iic.2 (Set.mem_Iio.1 hz).le) _
      exact continuousAt_const.congr he.symm
    · have he : (Set.Iic x).indicator (1 : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        exact Set.indicator_of_notMem (fun h' => (not_le.2 (Set.mem_Ioi.1 hz)) h') (1 : ℝ → ℝ)
      exact continuousAt_const.congr he.symm
  have key := pm_tendstoInMeasure_ae_continuous hZ h
    (measurable_one.indicator measurableSet_Iic) hb hc
  rw [integral_indicator_one measurableSet_Iic] at key
  refine key.congr_left fun n => ae_of_all _ fun ω => ?_
  have he : (fun b => (Set.Iic x).indicator (1 : ℝ → ℝ) (Z n ω b)) =
      (Z n ω ⁻¹' Set.Iic x).indicator 1 := by
    funext b
    by_cases hb' : Z n ω b ≤ x <;> simp [hb']
  simp only [he]
  exact integral_indicator_one ((hZ n ω) measurableSet_Iic)

/-- The bootstrap Slutsky theorem: if `Z*ₙ →d* ν` and `d(W*ₙ, Z*ₙ) →p* 0` then `W*ₙ →d* ν`. -/
theorem pm_slutsky [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {Z W : ℕ → Ω → BootSpace → E} (hZ : ∀ n ω, Measurable (Z n ω))
    (hW : ∀ n ω, Measurable (W n ω)) {ν : Measure E} [IsProbabilityMeasure ν]
    (h : BootTendstoInDistr P Z ν)
    (hd : BootTendstoInProb P (fun n ω b => dist (W n ω b) (Z n ω b)) fun _ => 0) :
    BootTendstoInDistr P W ν := by
  intro f
  refine pm_tendstoInMeasure_of_lipschitz hW ?_ f.continuous.measurable (M := ‖f‖)
    (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
    (ae_of_all _ fun x => f.continuous.continuousAt)
  intro g K C' hg hC'
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set C := |C'| with hCdef
  have hC : ∀ x, |g x| ≤ C := fun x => (hC' x).trans (le_abs_self _)
  have hC0 : 0 ≤ C := abs_nonneg _
  set η : ℝ := ε / (4 * (K + 1)) with hη
  have hK : (0 : ℝ) ≤ K := K.2
  have hη0 : 0 < η := by positivity
  have hA := tendstoInMeasure_iff_dist.1 (pm_lipConv h g K C hg hC) (ε / 2) (by positivity)
  have hB := tendstoInMeasure_iff_dist.1 (hd η hη0) (ε / (8 * (C + 1))) (by positivity)
  have hAB := hA.add hB
  rw [add_zero] at hAB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  set S : Set BootSpace := {b | η < dist (W n ω b) (Z n ω b)} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const ((hW n ω).dist (hZ n ω))
  have hgm : Measurable g := hg.continuous.measurable
  have hiW := pm_integrable (hW n ω) hgm hC
  have hiZ := pm_integrable (hZ n ω) hgm hC
  have hpt : ∀ b, |g (W n ω b) - g (Z n ω b)| ≤ K * η + 2 * C * S.indicator 1 b := fun b => by
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
      have h1 := abs_le.1 (hC (W n ω b))
      have h2 := abs_le.1 (hC (Z n ω b))
      have h3 : (0 : ℝ) ≤ K * η := by positivity
      rw [abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hb, mul_zero, add_zero]
      have h1 := hg.dist_le_mul (W n ω b) (Z n ω b)
      rw [Real.dist_eq] at h1
      simp only [hS, Set.mem_ofPred_eq, not_lt] at hb
      exact h1.trans (mul_le_mul_of_nonneg_left hb hK)
  have hint : ∫ b, (K * η + 2 * C * S.indicator 1 b) ∂bootMeasure =
      K * η + 2 * C * bootMeasure.real S := by
    have hI : Integrable (S.indicator (1 : BootSpace → ℝ)) bootMeasure :=
      (integrable_const (1 : ℝ)).indicator hSm
    rw [integral_add (integrable_const _) (hI.const_mul _),
      integral_const, integral_const_mul, integral_indicator_one hSm]
    simp
  have hdiff : |∫ b, g (W n ω b) ∂bootMeasure - ∫ b, g (Z n ω b) ∂bootMeasure| ≤
      K * η + 2 * C * bootMeasure.real S := by
    rw [← integral_sub hiW hiZ, ← hint]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hiW.sub hiZ).abs ?_ hpt)
    have hI : Integrable (S.indicator (1 : BootSpace → ℝ)) bootMeasure :=
      (integrable_const (1 : ℝ)).indicator hSm
    exact (integrable_const _).add (hI.const_mul _)
  have hKη : (K : ℝ) * η ≤ ε / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero, abs_dist] at hω ⊢
  rw [abs_of_nonneg measureReal_nonneg]
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have hp : 2 * C * bootMeasure.real S ≤ ε / 4 := by
    have h1 : 2 * C * bootMeasure.real S ≤ 2 * (C + 1) * bootMeasure.real S :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have h2 : 2 * (C + 1) * bootMeasure.real S ≤ 2 * (C + 1) * (ε / (8 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hcon.2.le (by positivity)
    have h3 : 2 * (C + 1) * (ε / (8 * (C + 1))) = ε / 4 := by field_simp; ring
    linarith
  have := abs_sub_lt_iff.1 hcon.1
  rw [abs_le] at hdiff
  rw [le_abs] at hω
  rcases hω with hω | hω <;> linarith [hdiff.1, hdiff.2, this.1, this.2]

/-- Tightness in bootstrap probability: if `Z*ₙ →d* ν` then for every `γ > 0` there is `K` with
`P[P*[‖Z*ₙ‖ > K] ≥ γ] → 0`. -/
theorem pm_tight {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {P : Measure Ω} {Z : ℕ → Ω → BootSpace → V} (hZ : ∀ n ω, Measurable (Z n ω))
    {ν : Measure V} [IsProbabilityMeasure ν] (h : BootTendstoInDistr P Z ν) {γ : ℝ}
    (hγ : 0 < γ) : ∃ K : ℝ, 0 ≤ K ∧
      Tendsto (fun n => P {ω | γ ≤ bootMeasure.real {b | K < ‖Z n ω b‖}}) atTop (𝓝 0) := by
  set f : ℕ → V → ℝ := fun j z => min 1 (max 0 (‖z‖ - j)) with hf
  have hf01 : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1 := fun j z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hfb : ∀ j z, |f j z| ≤ 1 := fun j z =>
    abs_le.2 ⟨by linarith [(hf01 j z).1], (hf01 j z).2⟩
  have hflip : ∀ j, LipschitzWith 1 (f j) := fun j => LipschitzWith.of_le_add_mul _ fun z w => by
    have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (‖z‖ - j)) 1 (max 0 (‖w‖ - j))
    have h2 := (abs_max_sub_max_le_max (0 : ℝ) (‖z‖ - j) 0 (‖w‖ - j)).trans
      (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
    have h3 := abs_norm_sub_norm_le z w
    have h1' := h1.trans (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
    rw [sub_sub_sub_cancel_right] at h2
    rw [dist_eq_norm]
    simp only [hf, NNReal.coe_one, one_mul]
    linarith [(abs_le.1 (h1'.trans (h2.trans h3))).2]
  have hdct : Tendsto (fun j : ℕ => ∫ z, f j z ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun j z => f j z)
      (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun j => (hflip j).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun j => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfb j z)
      (ae_of_all _ fun z => tendsto_const_nhds.congr' ?_)
    · simpa using this
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with j hj
    simp only [hf]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  obtain ⟨j, hj⟩ := (hdct.eventually (gt_mem_nhds (half_pos hγ))).exists
  refine ⟨j + 1, by positivity, ?_⟩
  have hA := tendstoInMeasure_iff_dist.1
    (pm_lipConv h (f j) 1 1 (hflip j) (hfb j)) (γ / 2) (half_pos hγ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have hint := pm_integrable (hZ n ω) (hflip j).continuous.measurable (hfb j)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun b => (hf01 j (Z n ω b)).1) hint 1
  rw [one_mul] at hmk
  have hsub : {b | (j : ℝ) + 1 < ‖Z n ω b‖} ⊆ {b | 1 ≤ f j (Z n ω b)} := fun b hb => by
    simp only [Set.mem_ofPred_eq] at hb ⊢
    simp only [hf]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have := measureReal_mono hsub (μ := bootMeasure)
  rw [le_abs]
  left
  linarith

end Hansen.Resampling
