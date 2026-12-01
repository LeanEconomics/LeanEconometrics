/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Identification in NLS and ML (Hayashi §7.2, pp. 462–465; Analytical Exercise 1, p. 501)

The primitive identification conditions for the two M-estimators of Hayashi §7.2.

**Nonlinear least squares.** If `E(y_t | x_t) = φ(x_t; θ₀)`, then for every measurable `h` with
square-integrable `h(x_t)`, `E[(y − h(x))²] = E[(y − E(y|x))²] + E[(E(y|x) − h(x))²]` (7.2.8)
(`eq_7_2_8`; the cross term vanishes by the pull-out property of `condExp`). Hence (7.2.9)
(`eq_7_2_9`) and, under conditional mean identification (7.2.10), `E m(w_t; θ) =
−E[(y_t − φ(x_t; θ))²]` is uniquely maximised at `θ₀` (`eq_7_2_10`); Review Question 7.2.2:
conditional mean identification is also necessary (`review_7_2_2`).

**Maximum likelihood.** `IsCondDensity P W μx ν f₀`: `f₀(y | x)` is the conditional density
(with respect to `ν`) of `y_t` given `x_t`, whose law is `μx` (the data are pairs `w = (y, x)`),
that is `E g(y_t, x_t) = ∫∫ g(y, x) f₀(y | x) dν(y) dμx(x)` for every measurable `g ≥ 0` (7.2.11).
`IsCondDensity` holds when the joint law is a `compProd` (`isCondDensity_of_map_eq`).

* `kl_integral_log_le`: for a positive random variable `r`, `E log r ≤ E r − 1`, strictly unless
  `r = 1` almost surely (from `log u ≤ u − 1`, equality only at `u = 1`).
* `exercise_7_1_a`, `exercise_7_1_b` (strict Jensen for `log`), `exercise_7_1_c` (`E a(w) = 1`
  for the likelihood ratio `a(w) = f(y|x;θ)/f(y|x;θ₀)`), and the **Kullback–Leibler information
  inequality** (7.2.12) (`eq_7_2_12`, = Analytical Exercise 1(d)): `E log f(y|x;θ) <
  E log f(y|x;θ₀)` if `f(y|x;θ) ≠ f(y|x;θ₀)` with positive probability, and `=` otherwise.
* (7.2.13) conditional density identification gives the identification condition of
  Propositions 7.5–7.6 (`eq_7_2_13`); Review Question 7.2.1: it is also necessary
  (`review_7_2_1`).
* The unconditional inequality (remark on p. 465): `kl_unconditional`.

The book's argument for (7.2.12) is strict Jensen; the proof here uses `log u ≤ u − 1`, which
gives the same inequality directly (Exercise 1(b) is also proved).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The elementary inequality -/

/-- For a positive random variable `r` with `E r`, `E log r` finite: `E log r ≤ E r − 1`, and
the inequality is strict when `P(r ≠ 1) > 0`. -/
theorem kl_integral_log_le {P : Measure Ω} [IsProbabilityMeasure P] {r : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < r ω) (hri : Integrable r P)
    (hli : Integrable (fun ω => Real.log (r ω)) P) :
    ∫ ω, Real.log (r ω) ∂P ≤ ∫ ω, r ω ∂P - 1 ∧
      (P {ω | r ω ≠ 1} ≠ 0 → ∫ ω, Real.log (r ω) ∂P < ∫ ω, r ω ∂P - 1) := by
  set g : Ω → ℝ := fun ω => r ω - 1 - Real.log (r ω) with hg
  have hgi : Integrable g P := (hri.sub (integrable_const 1)).sub hli
  have hnn : 0 ≤ᵐ[P] g := by
    filter_upwards [hpos] with ω h
    simp only [hg, Pi.zero_apply]
    linarith [Real.log_le_sub_one_of_pos h]
  have heq : ∫ ω, g ω ∂P = ∫ ω, r ω ∂P - 1 - ∫ ω, Real.log (r ω) ∂P := by
    have h1 : ∫ ω, g ω ∂P = ∫ ω, (r ω - 1) ∂P - ∫ ω, Real.log (r ω) ∂P :=
      integral_sub (hri.sub (integrable_const 1)) hli
    have h2 : ∫ ω, (r ω - 1) ∂P = ∫ ω, r ω ∂P - 1 := by
      rw [integral_sub hri (integrable_const 1)]
      simp
    rw [h1, h2]
  refine ⟨?_, fun hne => ?_⟩
  · have := integral_nonneg_of_ae hnn
    linarith
  · have hsupp : 0 < P (Function.support g) := by
      have hnull : P {ω | ¬ 0 < r ω} = 0 := ae_iff.1 hpos
      have hsub : {ω | r ω ≠ 1} ⊆ Function.support g ∪ {ω | ¬ 0 < r ω} := by
        intro ω hω
        by_cases h0 : 0 < r ω
        · left
          simp only [Function.mem_support, hg]
          have := Real.log_lt_sub_one_of_pos h0 hω
          linarith
        · exact Or.inr h0
      have := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
      rw [hnull, add_zero] at this
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 hne) this
    have := (integral_pos_iff_support_of_nonneg_ae hnn hgi).2 hsupp
    linarith

/-! ### Conditional densities -/

/-- Hayashi, (7.2.11), p. 463: `f₀(y | x)` is the (true) conditional density, with respect to
`ν`, of `y_t` given `x_t`, where `x_t` has law `μx` and `W = (y_t, x_t)`: for every measurable
`g ≥ 0`, `E g(y_t, x_t) = ∫ ∫ g(y, x) f₀(y | x) dν(y) dμx(x)`. -/
def IsCondDensity {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (P : Measure Ω)
    (W : Ω → Y × X) (μx : Measure X) (ν : Measure Y) (f₀ : Y × X → ℝ) : Prop :=
  ∀ g : Y × X → ℝ≥0∞, Measurable g →
    ∫⁻ ω, g (W ω) ∂P = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) * g (y, x) ∂ν ∂μx

/-- The likelihood ratio `a(w) = f(y | x; θ)/f(y | x; θ₀)` has mean one under the true conditional
density (Hayashi, Analytical Exercise 1(c), p. 501: "the conditional mean of `a(w)` equals 1"),
in `lintegral` form. -/
theorem kl_lintegral_ratio {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} {μx : Measure X} {ν : Measure Y}
    {f₀ f : Y × X → ℝ} (hcond : IsCondDensity P W μx ν f₀) (hf₀m : Measurable f₀)
    (hfm : Measurable f) (hpos₀ : ∀ w, 0 < f₀ w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x)) ∂ν = 1) :
    ∫⁻ ω, ENNReal.ofReal (f (W ω) / f₀ (W ω)) ∂P = 1 := by
  have hμ : μx Set.univ = 1 := by
    have h := hcond (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one, hdens₀, one_mul] at h
    exact h.symm
  have h := hcond (fun w => ENNReal.ofReal (f w / f₀ w))
    (ENNReal.measurable_ofReal.comp (hfm.div hf₀m))
  rw [h]
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) * ENNReal.ofReal (f (y, x) / f₀ (y, x)) ∂ν
      = 1 := by
    intro x
    rw [← hdens x]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (hpos₀ _).le, mul_div_cancel₀ _ (hpos₀ _).ne']
  simp only [hin, lintegral_const, hμ, mul_one]

/-- Hayashi, Analytical Exercise 1(a) (p. 501): `a(w) = f(y | x; θ)/f(y | x; θ₀) ≠ 1` with
positive probability iff `f(y | x; θ) ≠ f(y | x; θ₀)` with positive probability. -/
theorem exercise_7_1_a {Y X : Type*} {W : Ω → Y × X} {P : Measure Ω} {f₀ f : Y × X → ℝ}
    (hpos₀ : ∀ w, 0 < f₀ w) :
    P {ω | f (W ω) / f₀ (W ω) ≠ 1} = P {ω | f (W ω) ≠ f₀ (W ω)} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq, div_eq_one_iff_eq (hpos₀ _).ne']

/-- Hayashi, Analytical Exercise 1(b) (p. 501), the strict Jensen inequality for the strictly
concave `log`: for a positive, nonconstant random variable `a` (`P(a ≠ E a) > 0`) with `E a`
and `E log a` finite, `E log a < log E a`. -/
theorem exercise_7_1_b {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < a ω) (hai : Integrable a P)
    (hli : Integrable (fun ω => Real.log (a ω)) P) (hnc : P {ω | a ω ≠ ∫ ω, a ω ∂P} ≠ 0) :
    ∫ ω, Real.log (a ω) ∂P < Real.log (∫ ω, a ω ∂P) := by
  set c := ∫ ω, a ω ∂P with hc
  have hcpos : 0 < c := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω h => h.le) hai).2 ?_
    have hnull : P {ω | ¬ 0 < a ω} = 0 := ae_iff.1 hpos
    have hsub : (Set.univ : Set Ω) ⊆ Function.support a ∪ {ω | ¬ 0 < a ω} := by
      intro ω _
      by_cases h : 0 < a ω
      · exact Or.inl h.ne'
      · exact Or.inr h
    have := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
    rw [hnull, add_zero, measure_univ] at this
    exact lt_of_lt_of_le one_pos this
  have hr := kl_integral_log_le (r := fun ω => a ω / c)
    (hpos.mono fun ω h => div_pos h hcpos) (hai.div_const c)
    (by
      refine (hli.sub (integrable_const (Real.log c))).congr ?_
      filter_upwards [hpos] with ω h
      simp only [Pi.sub_apply, Real.log_div h.ne' hcpos.ne'])
  have hmean : ∫ ω, a ω / c ∂P = 1 := by
    rw [integral_div, ← hc, div_self hcpos.ne']
  have hne : P {ω | a ω / c ≠ 1} ≠ 0 := by
    have e : {ω | a ω / c ≠ 1} = {ω | a ω ≠ c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, div_eq_one_iff_eq hcpos.ne']
    rw [e]
    exact hnc
  have hlt := hr.2 hne
  rw [hmean, sub_self] at hlt
  have hlog : ∫ ω, Real.log (a ω / c) ∂P = ∫ ω, Real.log (a ω) ∂P - Real.log c := by
    have h1 : ∫ ω, (Real.log (a ω) - Real.log c) ∂P = ∫ ω, Real.log (a ω) ∂P - Real.log c := by
      rw [integral_sub hli (integrable_const _)]
      simp
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with ω h
    simp only [Real.log_div h.ne' hcpos.ne']
  rw [hlog] at hlt
  linarith

/-- Hayashi, Analytical Exercise 1(c) (p. 501): `E a(w) = 1` for the likelihood ratio
`a(w) = f(y | x; θ)/f(y | x; θ₀)` under the true conditional density. -/
theorem exercise_7_1_c {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f₀ f : Y × X → ℝ} (hcond : IsCondDensity P W μx ν f₀)
    (hf₀m : Measurable f₀) (hfm : Measurable f) (hpos₀ : ∀ w, 0 < f₀ w) (hpos : ∀ w, 0 < f w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x)) ∂ν = 1) :
    Integrable (fun ω => f (W ω) / f₀ (W ω)) P ∧ ∫ ω, f (W ω) / f₀ (W ω) ∂P = 1 := by
  have hl := kl_lintegral_ratio hcond hf₀m hfm hpos₀ hdens₀ hdens
  have hnn : 0 ≤ᵐ[P] fun ω => f (W ω) / f₀ (W ω) :=
    ae_of_all _ fun ω => (div_pos (hpos _) (hpos₀ _)).le
  have hmeas : AEStronglyMeasurable (fun ω => f (W ω) / f₀ (W ω)) P :=
    ((hfm.div hf₀m).comp hW).aestronglyMeasurable
  have hint : Integrable (fun ω => f (W ω) / f₀ (W ω)) P :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hl]; exact ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl, ENNReal.toReal_one]

/-- **The Kullback–Leibler information inequality** (Hayashi, (7.2.12), p. 463, and Analytical
Exercise 1(d), p. 501). Let `f(y | x; θ)` be a family of positive conditional densities with
respect to `ν`, `f(y | x; θ₀)` the true conditional density of `y_t` given `x_t`, and let
`E log f(y_t | x_t; θ)` and `E log f(y_t | x_t; θ₀)` be finite. Then
`E log f(y_t | x_t; θ) < E log f(y_t | x_t; θ₀)` if `f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with
positive probability, and `E log f(y_t | x_t; θ) = E log f(y_t | x_t; θ₀)` otherwise. -/
theorem eq_7_2_12 {Y X T : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f : T → Y × X → ℝ} {θ₀ θ : T}
    (hcond : IsCondDensity P W μx ν (f θ₀)) (hf₀m : Measurable (f θ₀)) (hfm : Measurable (f θ))
    (hpos₀ : ∀ w, 0 < f θ₀ w) (hpos : ∀ w, 0 < f θ w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f θ₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f θ (y, x)) ∂ν = 1)
    (hint₀ : Integrable (fun ω => Real.log (f θ₀ (W ω))) P)
    (hint : Integrable (fun ω => Real.log (f θ (W ω))) P) :
    (P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0 →
      ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P) ∧
    (P {ω | f θ (W ω) ≠ f θ₀ (W ω)} = 0 →
      ∫ ω, Real.log (f θ (W ω)) ∂P = ∫ ω, Real.log (f θ₀ (W ω)) ∂P) := by
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · obtain ⟨hri, hmean⟩ := exercise_7_1_c hW hcond hf₀m hfm hpos₀ hpos hdens₀ hdens
    have hli : Integrable (fun ω => Real.log (f θ (W ω) / f θ₀ (W ω))) P :=
      (hint.sub hint₀).congr (ae_of_all _ fun ω => by
        simp only [Pi.sub_apply, Real.log_div (hpos _).ne' (hpos₀ _).ne'])
    have hk := (kl_integral_log_le (ae_of_all _ fun ω => div_pos (hpos _) (hpos₀ _)) hri hli).2
      (by rw [exercise_7_1_a hpos₀]; exact hne)
    rw [hmean, sub_self] at hk
    have e : ∫ ω, Real.log (f θ (W ω) / f θ₀ (W ω)) ∂P =
        ∫ ω, Real.log (f θ (W ω)) ∂P - ∫ ω, Real.log (f θ₀ (W ω)) ∂P := by
      rw [← integral_sub hint hint₀]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        simp only [Real.log_div (hpos _).ne' (hpos₀ _).ne'])
    rw [e] at hk
    linarith
  · refine integral_congr_ae ?_
    have : ∀ᵐ ω ∂P, f θ (W ω) = f θ₀ (W ω) := by
      rw [ae_iff]
      simpa only [Set.mem_ofPred_eq, ne_eq] using h0
    filter_upwards [this] with ω h
    rw [h]

/-- Hayashi, (7.2.13), p. 463 (conditional density identification): if
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with positive probability for all `θ ≠ θ₀` in `Θ`, then
`E log f(y_t | x_t; θ)` is uniquely maximised on `Θ` at `θ₀` (the identification condition (a)
of Propositions 7.5 and 7.6). -/
theorem eq_7_2_13 {Y X T : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f : T → Y × X → ℝ} {Θ : Set T} {θ₀ : T}
    (hcond : IsCondDensity P W μx ν (f θ₀)) (hfm : ∀ θ, Measurable (f θ))
    (hpos : ∀ θ w, 0 < f θ w) (hdens : ∀ θ x, ∫⁻ y, ENNReal.ofReal (f θ (y, x)) ∂ν = 1)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f θ (W ω))) P) (hθ₀ : θ₀ ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P :=
  fun θ hθ hne => (eq_7_2_12 hW hcond (hfm θ₀) (hfm θ) (hpos θ₀) (hpos θ) (hdens θ₀) (hdens θ)
    (hint θ₀ hθ₀) (hint θ hθ)).1 (hid θ hθ hne)

/-- Hayashi, Review Question 7.2.1 (p. 468), necessity of density identification: if
`E log f(y_t | x_t; θ)` is uniquely maximised at `θ₀` on `Θ`, then `f(y_t | x_t; θ) ≠
f(y_t | x_t; θ₀)` with positive probability for every `θ ≠ θ₀` in `Θ` (otherwise
`E log f(·; θ₁) = E log f(·; θ₀)`). The question's text says "conditional mean identification";
its title and hint concern density identification. -/
theorem review_7_2_1 {Y X T : Type*} {P : Measure Ω} {W : Ω → Y × X} {f : T → Y × X → ℝ}
    {Θ : Set T} {θ₀ : T}
    (hmax : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0 := by
  intro θ hθ hne h0
  have hae : ∀ᵐ ω ∂P, f θ (W ω) = f θ₀ (W ω) := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, ne_eq] using h0
  have heq : ∫ ω, Real.log (f θ (W ω)) ∂P = ∫ ω, Real.log (f θ₀ (W ω)) ∂P :=
    integral_congr_ae (hae.mono fun ω h => by simp only [h])
  exact lt_irrefl _ (heq ▸ hmax θ hθ hne)

/-- Hayashi, p. 465 (first remark): the Kullback–Leibler inequality for unconditional densities:
if `f₀` is the density of `w_t` with respect to `ν` and `f` is another positive density, then
`E log f(w_t) < E log f₀(w_t)` when `f(w_t) ≠ f₀(w_t)` with positive probability. -/
theorem kl_unconditional {Y : Type*} [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Y} (hW : Measurable W) {ν : Measure Y} {f₀ f : Y → ℝ}
    (hdensity : ∀ g : Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g (W ω) ∂P = ∫⁻ y, ENNReal.ofReal (f₀ y) * g y ∂ν)
    (hf₀m : Measurable f₀) (hfm : Measurable f) (hpos₀ : ∀ y, 0 < f₀ y) (hpos : ∀ y, 0 < f y)
    (hdens₀ : ∫⁻ y, ENNReal.ofReal (f₀ y) ∂ν = 1) (hdens : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = 1)
    (hint₀ : Integrable (fun ω => Real.log (f₀ (W ω))) P)
    (hint : Integrable (fun ω => Real.log (f (W ω))) P)
    (hne : P {ω | f (W ω) ≠ f₀ (W ω)} ≠ 0) :
    ∫ ω, Real.log (f (W ω)) ∂P < ∫ ω, Real.log (f₀ (W ω)) ∂P := by
  have hcond : IsCondDensity P (fun ω => (W ω, ())) (Measure.dirac ()) ν
      (fun w : Y × Unit => f₀ w.1) := by
    intro g hg
    rw [hdensity (fun y => g (y, ())) (hg.comp (measurable_id.prodMk measurable_const)),
      lintegral_dirac]
  have h := eq_7_2_12 (f := fun b : Bool => fun w : Y × Unit => if b then f₀ w.1 else f w.1)
    (θ₀ := true) (θ := false) (hW.prodMk measurable_const) hcond (hf₀m.comp measurable_fst)
    (hfm.comp measurable_fst) (fun w => hpos₀ _) (fun w => hpos _) (fun _ => hdens₀)
    (fun _ => hdens) hint₀ hint
  exact h.1 hne

/-! ### Nonlinear least squares -/

/-- Hayashi, (7.2.8), p. 462 (= (2.9.4)): if `E(y | x) = m(x)` and `y`, `m(x)`, `h(x)` are square
integrable, then `E[(y − h(x))²] = E[(y − m(x))²] + E[(m(x) − h(x))²]`. -/
theorem eq_7_2_8 {Xs : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {m h : Xs → ℝ} (hm : Measurable m)
    (hh : Measurable h) (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => m (x ω))
    (hy : MemLp y 2 P) (hmL : MemLp (fun ω => m (x ω)) 2 P)
    (hhL : MemLp (fun ω => h (x ω)) 2 P) :
    ∫ ω, (y ω - h (x ω)) ^ 2 ∂P =
      ∫ ω, (y ω - m (x ω)) ^ 2 ∂P + ∫ ω, (m (x ω) - h (x ω)) ^ 2 ∂P := by
  set g : Ω → ℝ := fun ω => m (x ω) - h (x ω) with hg
  have hgL : MemLp g 2 P := hmL.sub hhL
  have hgm : StronglyMeasurable[MeasurableSpace.comap x mX] g :=
    ((hm.sub hh).comp (comap_measurable x)).stronglyMeasurable
  have hle : MeasurableSpace.comap x mX ≤ ‹MeasurableSpace Ω› := hx.comap_le
  have hgy : Integrable (fun ω => g ω * y ω) P := hgL.integrable_mul hy
  have hgm' : Integrable (fun ω => g ω * m (x ω)) P := hgL.integrable_mul hmL
  -- `E[g y] = E[g m(x)]`
  have hcross : ∫ ω, g ω * y ω ∂P = ∫ ω, g ω * m (x ω) ∂P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hgm hgy (hy.integrable one_le_two)
    have h2 : ∫ ω, (P[g * y | MeasurableSpace.comap x mX]) ω ∂P = ∫ ω, (g * y) ω ∂P :=
      integral_condExp hle
    rw [← show ∫ ω, (g * y) ω ∂P = ∫ ω, g ω * y ω ∂P from rfl, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [h1, hcm] with ω h1ω hcmω
    rw [h1ω, Pi.mul_apply, hcmω]
  have hyL : MemLp (fun ω => y ω - m (x ω)) 2 P := hy.sub hmL
  have hi1 : Integrable (fun ω => (y ω - m (x ω)) ^ 2) P := hyL.integrable_sq
  have hi2 : Integrable (fun ω => g ω ^ 2) P := hgL.integrable_sq
  have hi3 : Integrable (fun ω => (y ω - m (x ω)) * g ω) P := by
    have := hgy.sub hgm'
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hexp : (fun ω => (y ω - h (x ω)) ^ 2) =
      fun ω => (y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω) + g ω ^ 2 := by
    funext ω
    simp only [hg]
    ring
  have hzero : ∫ ω, (y ω - m (x ω)) * g ω ∂P = 0 := by
    have e : (fun ω => (y ω - m (x ω)) * g ω) = fun ω => g ω * y ω - g ω * m (x ω) := by
      funext ω
      ring
    rw [e, integral_sub hgy hgm', hcross, sub_self]
  have hA : ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω) + g ω ^ 2) ∂P =
      ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω)) ∂P + ∫ ω, g ω ^ 2 ∂P :=
    integral_add (hi1.add (hi3.const_mul 2)) hi2
  have hB : ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω)) ∂P =
      ∫ ω, (y ω - m (x ω)) ^ 2 ∂P + ∫ ω, 2 * ((y ω - m (x ω)) * g ω) ∂P :=
    integral_add hi1 (hi3.const_mul 2)
  rw [hexp, hA, hB, integral_const_mul, hzero, mul_zero, add_zero]

/-- Hayashi, (7.2.9), p. 463: with `E(y_t | x_t) = φ(x_t; θ₀)`,
`E[(y_t − φ(x_t; θ))²] > E[(y_t − φ(x_t; θ₀))²]` if `φ(x_t; θ) ≠ φ(x_t; θ₀)` with positive
probability, and `=` if `φ(x_t; θ) = φ(x_t; θ₀)` almost surely. -/
theorem eq_7_2_9 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {θ₀ θ : T} (hφ₀ : Measurable fun z => φ z θ₀) (hφ : Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL₀ : MemLp (fun ω => φ (x ω) θ₀) 2 P) (hL : MemLp (fun ω => φ (x ω) θ) 2 P) :
    (P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0 →
      ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P < ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P) ∧
    (P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} = 0 →
      ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P = ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P) := by
  have h8 := eq_7_2_8 hx hφ₀ hφ hcm hy hL₀ hL
  set d : Ω → ℝ := fun ω => (φ (x ω) θ₀ - φ (x ω) θ) ^ 2 with hd
  have hdi : Integrable d P := (hL₀.sub hL).integrable_sq
  have hsupp : Function.support d = {ω | φ (x ω) θ ≠ φ (x ω) θ₀} := by
    ext ω
    simp only [Function.mem_support, hd, ne_eq, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
      Set.mem_ofPred_eq]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have := (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) hdi).2
      (by rw [hsupp]; exact pos_iff_ne_zero.2 hne)
    rw [h8]
    linarith
  · have : ∫ ω, d ω ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      have : d ω ≠ 0 := hω
      rwa [← Function.mem_support, hsupp] at this
    rw [h8]
    simp only [hd] at this
    rw [this, add_zero]

/-- Hayashi, (7.2.10), p. 463 (conditional mean identification): if `E(y_t | x_t) = φ(x_t; θ₀)`
and `φ(x_t; θ) ≠ φ(x_t; θ₀)` with positive probability for all `θ ≠ θ₀` in `Θ`, then
`E m(w_t; θ) = −E[(y_t − φ(x_t; θ))²]` is uniquely maximised on `Θ` at `θ₀`. -/
theorem eq_7_2_10 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {Θ : Set T} {θ₀ : T} (hφm : ∀ θ, Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL : ∀ θ, MemLp (fun ω => φ (x ω) θ) 2 P)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → -∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P < -∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P :=
  fun θ hθ hne => neg_lt_neg ((eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).1
    (hid θ hθ hne))

/-- Hayashi, Review Question 7.2.2 (p. 468): conditional mean identification (7.2.10) is
necessary as well as sufficient for identification in NLS. -/
theorem review_7_2_2 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {Θ : Set T} {θ₀ : T} (hφm : ∀ θ, Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL : ∀ θ, MemLp (fun ω => φ (x ω) θ) 2 P) :
    (∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P < ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P) ↔
      ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0 := by
  constructor
  · intro H θ hθ hne h0
    have := (eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).2 h0
    exact lt_irrefl _ (this ▸ H θ hθ hne)
  · intro H θ hθ hne
    exact (eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).1 (H θ hθ hne)

end Econometrics.ExtremumEstimators
