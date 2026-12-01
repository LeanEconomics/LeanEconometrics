/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Moments
import EMFAsymptotics.StochasticOrder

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
