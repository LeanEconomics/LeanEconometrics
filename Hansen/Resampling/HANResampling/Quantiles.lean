/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Portmanteau
import EMFAsymptotics.CDF
import EMFAsymptotics.Slutsky

/-!
# Asymptotic validity of percentile intervals and bootstrap tests (Hansen §§10.16, 10.19, 10.21)

The bootstrap quantile `q*_α` of a bootstrap statistic is the `α`-quantile of its conditional
law, `q*_α = inf {x : P*[S* ≤ x] ≥ α}` (`bootQuantile`, the ideal bootstrap `B = ∞`).

* `qt_continuous_cdf`, `qt_exists_cdf_eq`: a continuously distributed (atomless) limit has a
  continuous distribution function taking every value in `(0, 1)`.
* `qt_concentration`: if `Z*ₙ →d* ξ` (distribution-function form) then any `α`-quantile `Qₙ` of
  the conditional law of `Z*ₙ` lies, with probability tending to one, between any `a`, `b` with
  `H(a) < α < H(b)` (`H` the cdf of `ξ`): Hansen's "the quantiles of `T*` converge in probability
  to those of `ξ`", in the form that needs no uniqueness of the quantile.
* `qt_two_sided`, `qt_one_sided_gt`: if `Tₙ →d ξ` and `Lₙ`, `Uₙ` concentrate at the levels
  `α_L ≤ α_U` then `P[Lₙ ≤ Tₙ ≤ Uₙ] → α_U − α_L`, and `P[Uₙ < Tₙ] → 1 − α_U`.
* **Theorem 10.13** (`theorem_10_13`): the percentile interval has asymptotic coverage `1 − α`
  when `ξ` is continuously distributed and symmetric.
* **Theorem 10.14** (`theorem_10_14`): the percentile-t interval has asymptotic coverage `1 − α`
  when `ξ` is continuously distributed.
* **Theorem 10.16** (`theorem_10_16`, `theorem_10_16_quantile`): the bootstrap t-test has
  asymptotic size `α`; the bootstrap critical value converges to the `1 − α` quantile of `|ξ|`
  when that quantile is unique (as printed the uniqueness is not stated; corrections).

The sample-side hypotheses are convergence in distribution (Mathlib's `TendstoInDistribution`,
equivalent to Hansen's distribution-function definition by F4 `cdf_tendstoInDistribution_iff`),
the bootstrap-side ones `BootTendstoInDistr` (converted by `pm_cdf_of_bootTendstoInDistr`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics
open scoped ENNReal

/-! ### Continuous limit distributions -/

/-- An atomless law on `ℝ` has a continuous distribution function. -/
theorem qt_continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hm : Monotone (cdf ν) := (cdf ν).mono
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have hs := StieltjesFunction.measure_singleton (cdf ν) x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hs
  exact le_antisymm (hm.leftLim_le le_rfl) hs

/-- A continuous distribution function takes every value in `(0, 1)`. -/
theorem qt_exists_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ x, cdf ν x = t := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
  exact intermediate_value_univ a b (qt_continuous_cdf ν) ⟨ha.le, hb.le⟩

/-- `P[Tₙ ≤ x] → F(x)` for all `x`, with `F` continuous, implies `P[Tₙ < x] → F(x)`. -/
theorem qt_tendsto_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℕ → Ω → ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop (𝓝 (F x))) (x : ℝ) :
    Tendsto (fun n => P.real {ω | T n ω < x}) atTop (𝓝 (F x)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := x)) (F x - c)
      (by linarith)
    have h1 : c < F (x - δ / 2) := by
      have := @hball (x - δ / 2) (by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    filter_upwards [(tendsto_order.1 (hT (x - δ / 2))).1 c h1] with n hn
    refine hn.trans_le (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · filter_upwards [(tendsto_order.1 (hT x)).2 c hc] with n hn
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans_lt hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le

/-- A law `ν` with `ν ∘ (−·)⁻¹ = ν` (symmetric about zero) and no atoms has
`H(−x) = 1 − H(x)`. -/
theorem qt_cdf_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsymm : ν.map (fun x => -x) = ν) (x : ℝ) : cdf ν (-x) = 1 - cdf ν x := by
  rw [cdf_eq_real, cdf_eq_real]
  conv_lhs => rw [← hsymm]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = (Set.Iio x)ᶜ := by
    ext y
    simp
  rw [hpre, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic]

/-! ### Coverage of random intervals -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `P(Sₙ) → 0` in `ℝ≥0∞` implies `P.real(Sₙ) → 0`. -/
theorem qt_real_tendsto_zero {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Set Ω}
    (h : Tendsto (fun n => P (S n)) atTop (𝓝 0)) :
    Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using this

/-- **Two-sided coverage.** If `P[Tₙ ≤ x] → H(x)` for a continuous `H` (the cdf of an atomless
`ν`) and the random endpoints `Lₙ`, `Uₙ` concentrate at the levels `0 < α_L ≤ α_U < 1` (for
`H(a) < α < H(b)`, `P[a ≤ Lₙ ≤ b] → 1`), then `P[Lₙ ≤ Tₙ ≤ Uₙ] → α_U − α_L`. -/
theorem qt_two_sided {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop
      (𝓝 (cdf ν x)))
    {L U : ℕ → Ω → ℝ} {αL αU : ℝ} (hL0 : 0 < αL) (hLU : αL ≤ αU) (hU1 : αU < 1)
    (hL : ∀ a b, cdf ν a < αL → αL < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ L n ω ∧ L n ω ≤ b)}) atTop (𝓝 0))
    (hU : ∀ a b, cdf ν a < αU → αU < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b)}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω}) atTop (𝓝 (αU - αL)) := by
  have hFc := qt_continuous_cdf ν
  have hlt := qt_tendsto_lt hFc hT
  have hmono : Monotone (cdf ν) := (cdf ν).mono
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · set η := min (min ((αU - αL - c) / 4) ((1 - αU) / 2)) (αL / 2) with hη
    have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη1 : η ≤ (αU - αL - c) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (1 - αU) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ αL / 2 := min_le_right _ _
    obtain ⟨bL, hbL⟩ := qt_exists_cdf_eq ν (t := αL + η) (by linarith) (by linarith)
    obtain ⟨aU, haU⟩ := qt_exists_cdf_eq ν (t := αU - η) (by linarith) (by linarith)
    obtain ⟨a', ha'⟩ := qt_exists_cdf_eq ν (t := αL / 2) (by linarith) (by linarith)
    obtain ⟨b', hb'⟩ := qt_exists_cdf_eq ν (t := (αU + 1) / 2) (by linarith) (by linarith)
    have hbadL := qt_real_tendsto_zero (hL a' bL (by linarith) (by linarith))
    have hbadU := qt_real_tendsto_zero (hU aU b' (by linarith) (by linarith))
    have hlim := (((hT aU).sub (hT bL)).sub hbadL).sub hbadU
    rw [haU, hbL, sub_zero, sub_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 c (by linarith)] with n hn
    refine hn.trans_le ?_
    have hsub : {ω | T n ω ≤ aU} ⊆ (({ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω} ∪
        {ω | T n ω ≤ bL}) ∪ {ω | ¬(a' ≤ L n ω ∧ L n ω ≤ bL)}) ∪
        {ω | ¬(aU ≤ U n ω ∧ U n ω ≤ b')} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hl : a' ≤ L n ω ∧ L n ω ≤ bL
      · by_cases hu : aU ≤ U n ω ∧ U n ω ≤ b'
        · by_cases ht : T n ω ≤ bL
          · exact Or.inl (Or.inl (Or.inr ht))
          · exact Or.inl (Or.inl (Or.inl ⟨by linarith [hl.2], by linarith [hu.1]⟩))
        · exact Or.inr hu
      · exact Or.inl (Or.inr hl)
    have := (measureReal_mono hsub (μ := P)).trans ((measureReal_union_le _ _).trans
      (add_le_add_left ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)) _))
    linarith
  · set η := min (min ((c - (αU - αL)) / 4) ((1 - αU) / 2)) (αL / 2) with hη
    have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη1 : η ≤ (c - (αU - αL)) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (1 - αU) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ αL / 2 := min_le_right _ _
    obtain ⟨aL, haL⟩ := qt_exists_cdf_eq ν (t := αL - η) (by linarith) (by linarith)
    obtain ⟨bU, hbU⟩ := qt_exists_cdf_eq ν (t := αU + η) (by linarith) (by linarith)
    obtain ⟨b'', hb''⟩ := qt_exists_cdf_eq ν (t := (αL + 1) / 2) (by linarith) (by linarith)
    obtain ⟨a'', ha''⟩ := qt_exists_cdf_eq ν (t := αU / 2) (by linarith) (by linarith)
    have hab : aL < bU := hmono.reflect_lt (by linarith)
    have hbadL := qt_real_tendsto_zero (hL aL b'' (by linarith) (by linarith))
    have hbadU := qt_real_tendsto_zero (hU a'' bU (by linarith) (by linarith))
    have hlim := (((hT bU).sub (hlt aL)).add hbadL).add hbadU
    rw [haL, hbU, add_zero, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 c (by linarith)] with n hn
    refine lt_of_le_of_lt ?_ hn
    have hsub : {ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω} ⊆
        (({ω | T n ω ≤ bU} \ {ω | T n ω < aL}) ∪ {ω | ¬(aL ≤ L n ω ∧ L n ω ≤ b'')}) ∪
          {ω | ¬(a'' ≤ U n ω ∧ U n ω ≤ bU)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff] at hω ⊢
      by_cases hl : aL ≤ L n ω ∧ L n ω ≤ b''
      · by_cases hu : a'' ≤ U n ω ∧ U n ω ≤ bU
        · exact Or.inl (Or.inl ⟨by linarith [hω.2, hu.2], not_lt.2 (by linarith [hω.1, hl.1])⟩)
        · exact Or.inr hu
      · exact Or.inl (Or.inr hl)
    have hdiff : P.real ({ω | T n ω ≤ bU} \ {ω | T n ω < aL}) =
        P.real {ω | T n ω ≤ bU} - P.real {ω | T n ω < aL} :=
      measureReal_sdiff (fun ω (hω : T n ω < aL) => (hω.trans hab).le)
        (measurableSet_lt (hTm n) measurable_const)
    have := (measureReal_mono hsub (μ := P)).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    linarith

/-- **One-sided rejection probability.** Under the hypotheses of `qt_two_sided` for `Uₙ` at level
`0 < α_U < 1`, `P[Uₙ < Tₙ] → 1 − α_U`. -/
theorem qt_one_sided_gt {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop
      (𝓝 (cdf ν x)))
    {U : ℕ → Ω → ℝ} {αU : ℝ} (hU0 : 0 < αU) (hU1 : αU < 1)
    (hU : ∀ a b, cdf ν a < αU → αU < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b)}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | U n ω < T n ω}) atTop (𝓝 (1 - αU)) := by
  have hgt : ∀ x n, P.real {ω | x < T n ω} = 1 - P.real {ω | T n ω ≤ x} := fun x n => by
    have h := probReal_compl_eq_one_sub (μ := P) (measurableSet_le (hTm n) measurable_const)
      (s := {ω | T n ω ≤ x})
    rw [← h]
    congr 1
    ext ω
    simp
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · set η := min ((1 - αU - c) / 2) ((1 - αU) / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (1 - αU - c) / 2 := min_le_left _ _
    have hη2 : η ≤ (1 - αU) / 2 := min_le_right _ _
    obtain ⟨b, hb⟩ := qt_exists_cdf_eq ν (t := αU + η) (by linarith) (by linarith)
    obtain ⟨a', ha'⟩ := qt_exists_cdf_eq ν (t := αU / 2) (by linarith) (by linarith)
    have hbad := qt_real_tendsto_zero (hU a' b (by linarith) (by linarith))
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hT b)).sub hbad
    rw [hb, sub_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 c (by linarith)] with n hn
    refine hn.trans_le ?_
    rw [← hgt]
    have hsub : {ω | b < T n ω} ⊆ {ω | U n ω < T n ω} ∪ {ω | ¬(a' ≤ U n ω ∧ U n ω ≤ b)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hu : a' ≤ U n ω ∧ U n ω ≤ b
      · exact Or.inl (by linarith [hu.2])
      · exact Or.inr hu
    have := (measureReal_mono hsub (μ := P)).trans (measureReal_union_le _ _)
    linarith
  · set η := min ((c - (1 - αU)) / 2) (αU / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (c - (1 - αU)) / 2 := min_le_left _ _
    have hη2 : η ≤ αU / 2 := min_le_right _ _
    obtain ⟨a, ha⟩ := qt_exists_cdf_eq ν (t := αU - η) (by linarith) (by linarith)
    obtain ⟨b', hb'⟩ := qt_exists_cdf_eq ν (t := (αU + 1) / 2) (by linarith) (by linarith)
    have hbad := qt_real_tendsto_zero (hU a b' (by linarith) (by linarith))
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hT a)).add hbad
    rw [ha, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 c (by linarith)] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [← hgt]
    have hsub : {ω | U n ω < T n ω} ⊆ {ω | a < T n ω} ∪ {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b')} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hu : a ≤ U n ω ∧ U n ω ≤ b'
      · exact Or.inl (by linarith [hu.1])
      · exact Or.inr hu
    have := (measureReal_mono hsub (μ := P)).trans (measureReal_union_le _ _)
    linarith

/-! ### Bootstrap quantiles -/

/-- The `α`-quantile `q*_α = inf {x : P*[S* ≤ x] ≥ α}` of a bootstrap statistic (Hansen,
(10.8), p. 267, with `B = ∞`). -/
noncomputable def bootQuantile (S : BootSpace → ℝ) (α : ℝ) : ℝ :=
  sInf {x | α ≤ bootMeasure.real {b | S b ≤ x}}

/-- The defining property of the bootstrap quantile, `0 < α < 1`: `P*[S* ≤ x] < α` implies
`x ≤ q*_α`, and `P*[S* ≤ x] ≥ α` implies `q*_α ≤ x`. -/
theorem qt_quantile_spec {S : BootSpace → ℝ} (hS : Measurable S) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (x : ℝ) :
    (bootMeasure.real {b | S b ≤ x} < α → x ≤ bootQuantile S α) ∧
      (α ≤ bootMeasure.real {b | S b ≤ x} → bootQuantile S α ≤ x) := by
  have hG : ∀ y, bootMeasure.real {b | S b ≤ y} = cdf (bootMeasure.map S) y := fun y =>
    (cdf_map_eq hS.aemeasurable y).symm
  have hmono : Monotone (cdf (bootMeasure.map S)) := (cdf _).mono
  obtain ⟨y₁, hy₁⟩ := ((tendsto_cdf_atTop (bootMeasure.map S)).eventually
    (lt_mem_nhds h1)).exists
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atBot.1 ((tendsto_cdf_atBot (bootMeasure.map S)).eventually
    (gt_mem_nhds h0))
  have hne : {y | α ≤ bootMeasure.real {b | S b ≤ y}}.Nonempty := ⟨y₁, by
    simp only [Set.mem_ofPred_eq, hG]
    exact hy₁.le⟩
  have hbdd : BddBelow {y | α ≤ bootMeasure.real {b | S b ≤ y}} := ⟨y₀, fun y hy => by
    simp only [Set.mem_ofPred_eq, hG] at hy
    by_contra hc
    exact absurd hy (not_le.2 (hy₀ y (not_le.1 hc).le))⟩
  refine ⟨fun hx => le_csInf hne fun y hy => ?_, fun hx => csInf_le hbdd hx⟩
  simp only [Set.mem_ofPred_eq, hG] at hy hx
  by_contra hc
  exact absurd (hmono (not_le.1 hc).le) (not_le.2 (hx.trans_le hy))

/-- The quantile of an affine image: the `α`-quantile of `c(S* − t)`, `c > 0`, is
`c(q*_α − t)` in the sense of `qt_quantile_spec` (quantile equivariance, p. 278). -/
theorem qt_quantile_affine {S : BootSpace → ℝ} (hS : Measurable S) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {c t : ℝ} (hc : 0 < c) (x : ℝ) :
    (bootMeasure.real {b | c * (S b - t) ≤ x} < α → x ≤ c * (bootQuantile S α - t)) ∧
      (α ≤ bootMeasure.real {b | c * (S b - t) ≤ x} → c * (bootQuantile S α - t) ≤ x) := by
  have hset : {b | c * (S b - t) ≤ x} = {b | S b ≤ t + x / c} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [← le_div_iff₀' hc]
    constructor <;> intro h <;> linarith
  have hspec := qt_quantile_spec hS h0 h1 (t + x / c)
  rw [hset]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hspec.1 h
    rw [← div_le_iff₀' hc]
    linarith
  · have := hspec.2 h
    rw [← le_div_iff₀' hc]
    linarith

/-- **Concentration of bootstrap quantiles.** If `Z*ₙ →d* ξ` in the distribution-function form
and `Qₙ` is an `α`-quantile of the conditional law of `Z*ₙ`, then `P[a ≤ Qₙ ≤ b] → 1` whenever
`H(a) < α < H(b)`. -/
theorem qt_concentration {P : Measure Ω} {Z : ℕ → Ω → BootSpace → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (hZ : BootTendstoInDistrCdf P Z ν)
    {α : ℝ} {Q : ℕ → Ω → ℝ}
    (hQ : ∀ n ω x, (bootMeasure.real {b | Z n ω b ≤ x} < α → x ≤ Q n ω) ∧
      (α ≤ bootMeasure.real {b | Z n ω b ≤ x} → Q n ω ≤ x))
    {a b : ℝ} (ha : cdf ν a < α) (hb : α < cdf ν b) :
    Tendsto (fun n => P {ω | ¬(a ≤ Q n ω ∧ Q n ω ≤ b)}) atTop (𝓝 0) := by
  have h1 := tendstoInMeasure_iff_dist.1 (hZ a (measure_singleton a)) (α - cdf ν a)
    (by linarith)
  have h2 := tendstoInMeasure_iff_dist.1 (hZ b (measure_singleton b)) (cdf ν b - α)
    (by linarith)
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, ← cdf_eq_real] at hω ⊢
  rw [not_and_or, not_le, not_le] at hω
  rcases hω with hω | hω
  · left
    have : α ≤ bootMeasure.real {b | Z n ω b ≤ a} := by
      by_contra hc
      exact absurd ((hQ n ω a).1 (not_le.1 hc)) (not_le.2 hω)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · right
    have : bootMeasure.real {b' | Z n ω b' ≤ b} < α := by
      by_contra hc
      exact absurd ((hQ n ω b).2 (not_lt.1 hc)) (not_le.2 hω)
    rw [abs_of_neg (by linarith)]
    linarith

/-- Convergence in distribution to an atomless law, in the distribution-function form
(F4 `cdf_tendstoInDistribution_iff`). -/
theorem qt_cdf_of_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h : TendstoInDistribution T atTop id (fun _ => P) ν) (x : ℝ) :
    Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf ν x)) := by
  have hiff := (cdf_tendstoInDistribution_iff (P := fun _ => P) (P' := ν) (Z := id)
    (fun n => (hTm n).aemeasurable) aemeasurable_id).1 h x
  have hF : (fun v => ν.real {ω | id ω ≤ v}) = cdf ν := funext fun v => (cdf_eq_real ν v).symm
  rw [hF] at hiff
  have := hiff ((qt_continuous_cdf ν).continuousAt)
  have he : ν.real {ω | id ω ≤ x} = cdf ν x := by
    rw [cdf_eq_real]
    rfl
  rwa [he] at this

/-! ### Theorems 10.13, 10.14 and 10.16 -/

/-- **Theorem 10.13** (Hansen, p. 278): if `aₙ(θ̂ − θ) →d ξ` (10.18) and
`aₙ(θ̂* − θ̂) →d* ξ` (10.19), with `ξ` continuously distributed and symmetric about zero, the
percentile interval `C^pc = [q*_{α/2}, q*_{1−α/2}]` satisfies `P[θ ∈ C^pc] → 1 − α`. (No
uniqueness of the quantiles of `ξ` is needed.) -/
theorem theorem_10_13 {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θhat n)) {θ : ℝ} {θstar : ℕ → Ω → BootSpace → ℝ}
    (hθs : ∀ n ω, Measurable (θstar n ω)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsymm : ν.map (fun x => -x) = ν)
    (h18 : TendstoInDistribution (fun n ω => a n * (θhat n ω - θ)) atTop id (fun _ => P) ν)
    (h19 : BootTendstoInDistr P (fun n ω b => a n * (θstar n ω b - θhat n ω)) ν)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | bootQuantile (θstar n ω) (α / 2) ≤ θ ∧
      θ ≤ bootQuantile (θstar n ω) (1 - α / 2)}) atTop (𝓝 (1 - α)) := by
  have hTm : ∀ n, Measurable fun ω => a n * (θhat n ω - θ) := fun n =>
    ((hθm n).sub_const θ).const_mul (a n)
  have hT := qt_cdf_of_tendstoInDistribution hTm h18
  have hZ := pm_cdf_of_bootTendstoInDistr
    (fun n ω => ((hθs n ω).sub_const _).const_mul _) h19
  set Q : ℝ → ℕ → Ω → ℝ := fun β n ω => a n * (bootQuantile (θstar n ω) β - θhat n ω)
    with hQ
  have hconc : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < β → β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ Q β n ω ∧ Q β n ω ≤ d)}) atTop (𝓝 0) :=
    fun β h0 h1 c d hc hd => qt_concentration hZ
      (fun n ω x => qt_quantile_affine (hθs n ω) h0 h1 (ha n) x) hc hd
  have hneg := qt_cdf_neg ν hsymm
  have hflip : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < 1 - β → 1 - β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q β n ω ∧ -Q β n ω ≤ d)}) atTop (𝓝 0) := by
    intro β h0 h1 c d hc hd
    have := hconc β h0 h1 (-d) (-c) (by rw [hneg]; linarith) (by rw [hneg]; linarith)
    refine this.congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, neg_le, le_neg]
    tauto
  have hL : ∀ c d, cdf ν c < α / 2 → α / 2 < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q (1 - α / 2) n ω ∧ -Q (1 - α / 2) n ω ≤ d)}) atTop
        (𝓝 0) := fun c d hc hd =>
    hflip (1 - α / 2) (by linarith) (by linarith) c d (by linarith) (by linarith)
  have hU : ∀ c d, cdf ν c < 1 - α / 2 → 1 - α / 2 < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q (α / 2) n ω ∧ -Q (α / 2) n ω ≤ d)}) atTop
        (𝓝 0) := fun c d hc hd => hflip (α / 2) (by linarith) (by linarith) c d hc hd
  have h := qt_two_sided hTm hT (L := fun n ω => -Q (1 - α / 2) n ω)
    (U := fun n ω => -Q (α / 2) n ω) (by linarith) (by linarith) (by linarith) hL hU
  rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at h
  refine h.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hQ]
  have key : ∀ u v, a n * u ≤ a n * v ↔ u ≤ v := fun u v => mul_le_mul_iff_right₀ (ha n)
  have e1 : -(a n * (bootQuantile (θstar n ω) (1 - α / 2) - θhat n ω)) ≤
      a n * (θhat n ω - θ) ↔ θ ≤ bootQuantile (θstar n ω) (1 - α / 2) := by
    rw [show -(a n * (bootQuantile (θstar n ω) (1 - α / 2) - θhat n ω)) =
      a n * (θhat n ω - bootQuantile (θstar n ω) (1 - α / 2)) by ring, key]
    constructor <;> intro h <;> linarith
  have e2 : a n * (θhat n ω - θ) ≤ -(a n * (bootQuantile (θstar n ω) (α / 2) - θhat n ω)) ↔
      bootQuantile (θstar n ω) (α / 2) ≤ θ := by
    rw [show -(a n * (bootQuantile (θstar n ω) (α / 2) - θhat n ω)) =
      a n * (θhat n ω - bootQuantile (θstar n ω) (α / 2)) by ring, key]
    constructor <;> intro h <;> linarith
  rw [e1, e2]
  exact and_comm

/-- **Theorem 10.14** (Hansen, p. 285): if `T = (θ̂ − θ)/s(θ̂) →d ξ` (10.30) and the bootstrap
t-ratio `T* →d* ξ` (10.31) with `ξ` continuously distributed, the percentile-t interval
`C^pt = [θ̂ − s(θ̂)q*_{1−α/2}, θ̂ − s(θ̂)q*_{α/2}]` (`q*` the quantiles of `T*`) satisfies
`P[θ ∈ C^pt] → 1 − α`. -/
theorem theorem_10_14 {P : Measure Ω} [IsProbabilityMeasure P] {θhat s : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θhat n)) (hsm : ∀ n, Measurable (s n)) (hs : ∀ n ω, 0 < s n ω)
    {θ : ℝ} {Tstar : ℕ → Ω → BootSpace → ℝ} (hTs : ∀ n ω, Measurable (Tstar n ω))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h30 : TendstoInDistribution (fun n ω => (θhat n ω - θ) / s n ω) atTop id (fun _ => P) ν)
    (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | θhat n ω - s n ω * bootQuantile (Tstar n ω) (1 - α / 2) ≤ θ ∧
      θ ≤ θhat n ω - s n ω * bootQuantile (Tstar n ω) (α / 2)}) atTop (𝓝 (1 - α)) := by
  have hTm : ∀ n, Measurable fun ω => (θhat n ω - θ) / s n ω := fun n =>
    ((hθm n).sub_const θ).div (hsm n)
  have hT := qt_cdf_of_tendstoInDistribution hTm h30
  have hZ := pm_cdf_of_bootTendstoInDistr hTs h31
  have hconc : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < β → β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ bootQuantile (Tstar n ω) β ∧
        bootQuantile (Tstar n ω) β ≤ d)}) atTop (𝓝 0) :=
    fun β h0 h1 c d hc hd => qt_concentration hZ
      (fun n ω x => qt_quantile_spec (hTs n ω) h0 h1 x) hc hd
  have h := qt_two_sided hTm hT (L := fun n ω => bootQuantile (Tstar n ω) (α / 2))
    (U := fun n ω => bootQuantile (Tstar n ω) (1 - α / 2)) (by linarith) (by linarith)
    (by linarith) (hconc (α / 2) (by linarith) (by linarith))
    (hconc (1 - α / 2) (by linarith) (by linarith))
  rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at h
  refine h.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have e1 : bootQuantile (Tstar n ω) (α / 2) ≤ (θhat n ω - θ) / s n ω ↔
      θ ≤ θhat n ω - s n ω * bootQuantile (Tstar n ω) (α / 2) := by
    rw [le_div_iff₀ (hs n ω)]
    constructor <;> intro h <;> linarith
  have e2 : (θhat n ω - θ) / s n ω ≤ bootQuantile (Tstar n ω) (1 - α / 2) ↔
      θhat n ω - s n ω * bootQuantile (Tstar n ω) (1 - α / 2) ≤ θ := by
    rw [div_le_iff₀ (hs n ω)]
    constructor <;> intro h <;> linarith
  rw [e1, e2]
  exact and_comm

/-- The law of `|ξ|` has no atoms when `ξ` has none. -/
theorem qt_nullSingleton_abs (ν : Measure ℝ) [NullSingletonClass ν] :
    NullSingletonClass (ν.map fun x => |x|) := by
  refine ⟨fun x => ?_⟩
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton x)]
  refine measure_mono_null (t := {x} ∪ {-x}) (fun y hy => ?_)
    (measure_union_null (measure_singleton x) (measure_singleton (-x)))
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at hy ⊢
  exact eq_or_eq_neg_of_abs_eq hy

/-- **Theorem 10.16** (Hansen, p. 287), the size statement: if `T →d ξ` (10.30) and
`T* →d* ξ` (10.31) with `ξ` continuously distributed, the bootstrap test "reject if
`|T| > q*_{1−α}`", `q*_{1−α}` the `1 − α` quantile of `|T*|`, has `P[|T| > q*_{1−α}] → α`. -/
theorem theorem_10_16 {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {Tstar : ℕ → Ω → BootSpace → ℝ}
    (hTs : ∀ n ω, Measurable (Tstar n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h30 : TendstoInDistribution T atTop id (fun _ => P) ν)
    (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | bootQuantile (fun b => |Tstar n ω b|) (1 - α) < |T n ω|})
      atTop (𝓝 α) := by
  set ν₁ := ν.map fun x => |x| with hν₁
  have : NullSingletonClass ν₁ := qt_nullSingleton_abs ν
  have hTm' : ∀ n, Measurable fun ω => |T n ω| := fun n => continuous_abs.measurable.comp (hTm n)
  have h30' : TendstoInDistribution (fun n ω => |T n ω|) atTop id (fun _ => P) ν₁ :=
    slutsky_tendstoInDistribution_id_of_hasLaw (h30.continuous_comp continuous_abs)
      ⟨continuous_abs.measurable.aemeasurable, rfl⟩
  have hT := qt_cdf_of_tendstoInDistribution hTm' h30'
  have hZ := pm_cdf_of_bootTendstoInDistr (fun n ω => continuous_abs.measurable.comp (hTs n ω))
    (pm_continuous_map h31 continuous_abs)
  have h := qt_one_sided_gt hTm' hT
    (U := fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α)) (by linarith)
    (by linarith) fun c d hc hd => qt_concentration hZ (fun n ω x =>
      qt_quantile_spec (continuous_abs.measurable.comp (hTs n ω)) (by linarith) (by linarith)
        x) hc hd
  rwa [sub_sub_cancel] at h

/-- **Theorem 10.16** (Hansen, p. 287), the critical value: under the hypotheses of
`theorem_10_16`, if the `1 − α` quantile `q` of `|ξ|` is unique
(`P[|ξ| ≤ q − ε] < 1 − α < P[|ξ| ≤ q + ε]` for all `ε > 0`), then `q*_{1−α} →p q`. (As printed
the uniqueness is not assumed; without it the bootstrap critical value need not converge,
while the size statement `theorem_10_16` still holds.) -/
theorem theorem_10_16_quantile {P : Measure Ω} {Tstar : ℕ → Ω → BootSpace → ℝ}
    (hTs : ∀ n ω, Measurable (Tstar n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {q : ℝ}
    (hq : ∀ ε > 0, ν.real {x | |x| ≤ q - ε} < 1 - α ∧ 1 - α < ν.real {x | |x| ≤ q + ε}) :
    TendstoInMeasure P (fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α)) atTop
      fun _ => q := by
  set ν₁ := ν.map fun x => |x| with hν₁
  have : NullSingletonClass ν₁ := qt_nullSingleton_abs ν
  have hcdf : ∀ y, cdf ν₁ y = ν.real {x | |x| ≤ y} := fun y =>
    cdf_map_eq continuous_abs.measurable.aemeasurable y
  have hZ := pm_cdf_of_bootTendstoInDistr (fun n ω => continuous_abs.measurable.comp (hTs n ω))
    (pm_continuous_map h31 continuous_abs)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hc := qt_concentration hZ (Q := fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α))
    (fun n ω x => qt_quantile_spec (continuous_abs.measurable.comp (hTs n ω)) (by linarith)
      (by linarith) x) (a := q - ε / 2) (b := q + ε / 2)
    (by rw [hcdf]; exact (hq (ε / 2) (half_pos hε)).1)
    (by rw [hcdf]; exact (hq (ε / 2) (half_pos hε)).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  intro hab
  have h1 : |bootQuantile (fun b => |Tstar n ω b|) (1 - α) - q| ≤ ε / 2 :=
    abs_le.2 ⟨by linarith [hab.1], by linarith [hab.2]⟩
  linarith

end Hansen.Resampling
