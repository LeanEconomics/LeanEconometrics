/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Slutsky
import Mathlib.MeasureTheory.Constructions.UnitInterval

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
