/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.MEstimators
import EMFExtremumEstimators.Identification
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Consistency of conditional ML (Hayashi §7.2, pp. 463–465)

Propositions 7.3 and 7.4 specialised to the conditional ML estimator
`θ̂ = argmax_Θ (1/n) Σ log f(y_t | x_t; θ)` of an ergodic stationary process `{y_t, x_t}` whose
conditional density is `f(y | x; θ₀)` (`IsCondDensity`), with the identification condition
replaced by conditional density identification through the Kullback–Leibler inequality.

* `prop_7_5` (**Proposition 7.5**, compact parameter space) and `prop_7_6`
  (**Proposition 7.6**, concave log likelihood). As in Hayashi's footnote 8, the densities are
  positive on `Θ`. The log likelihood is derived under the i.i.d. assumption but the data need
  only be ergodic stationary (the "quasi-ML" remark, p. 465).
* `review_7_2_5` (Review Question 7.2.5, quasi-ML): with i.i.d. data and `θ₀ ∉ Θ` allowed, the
  QML estimator converges to the unique maximiser `θ*` of `E log f(y_t | x_t; θ)`.
* Non-vacuity: a Bernoulli model with i.i.d. coin tosses (`mlb_density`, `mlb_law`) satisfies all
  hypotheses of Proposition 7.5 on `Θ = [1/4, 3/4]` (`mlb_prop_7_5`) and of Proposition 7.6 on
  `Θ = (0, 1)` (`mlb_prop_7_6`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.ErgodicStationary Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 7.5** (consistency of conditional ML with compact parameter space; Hayashi,
p. 464). Let `{y_t, x_t}` be ergodic stationary with conditional density `f(y_t | x_t; θ₀)`
(positive on `Θ`, a density for every `θ ∈ Θ`), and let the model be correctly specified,
`θ₀ ∈ Θ`. Suppose (i) `Θ ⊆ ℝ^p` is compact, (ii) `f(y_t | x_t; θ)` is continuous in `θ`,
(iii) measurable in `(y_t, x_t)`, (a) `P[f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)] > 0` for all
`θ ≠ θ₀` in `Θ`, and (b) `E sup_Θ |log f(y_t | x_t; θ)| < ∞` (envelope form). Then a measurable
conditional ML estimator exists and every conditional ML estimator satisfies `θ̂ →p θ₀`. -/
theorem prop_7_5 {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Y × X} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure X}
    {ν : Measure Y} {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : Y × X → (Fin p → ℝ) → ℝ}
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (hcond : IsCondDensity P (W 0) μx ν fun w => f w θ₀)
    (hpos : ∀ w, ∀ θ ∈ Θ, 0 < f w θ)
    (hdens : ∀ θ ∈ Θ, ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x) θ) ∂ν = 1)
    (hΘ : IsCompact Θ) (hc : ∀ w, ContinuousOn (f w) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => f w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f (W 0 ω) θ ≠ f (W 0 ω) θ₀} ≠ 0)
    {d : Y × X → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ w, ∀ θ ∈ Θ, |Real.log (f w θ)| ≤ d w) :
    (∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh) ∧
      ∀ θh : ℕ → Ω → (Fin p → ℝ),
        IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f (W 0 ω) θ)) P := fun θ hθ =>
    Integrable.mono' hdi (((hm θ hθ).log).comp (hW 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hdom _ θ hθ)
  refine prop_7_3 hW hst herg hΘ (fun w => (hc w).log fun θ hθ => (hpos w θ hθ).ne')
    (fun θ hθ => (hm θ hθ).log) hθ₀ (fun θ hθ hne => ?_) hdi hdom
  exact (eq_7_2_12 (f := fun θ w => f w θ) (hW 0) hcond (hm θ₀ hθ₀) (hm θ hθ)
    (fun w => hpos w θ₀ hθ₀) (fun w => hpos w θ hθ) (hdens θ₀ hθ₀) (hdens θ hθ) (hint θ₀ hθ₀)
    (hint θ hθ)).1 (hid θ hθ hne)

/-- **Proposition 7.6** (consistency of conditional ML without compactness; Hayashi, p. 464).
Let `{y_t, x_t}` be ergodic stationary with conditional density `f(y_t | x_t; θ₀)` (positive on
`Θ`, a density for every `θ ∈ Θ`). Suppose (i) `θ₀` is an interior point of a convex
`Θ ⊆ ℝ^p`, (ii) `log f(y_t | x_t; θ)` is concave in `θ`, (iii) measurable in `(y_t, x_t)`,
(a) `P[f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)] > 0` for all `θ ≠ θ₀` in `Θ`, and (b)
`E|log f(y_t | x_t; θ)| < ∞` for all `θ ∈ Θ`. Then the conditional ML estimator exists with
probability approaching one and is consistent (and a measurable version exists). -/
theorem prop_7_6 {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Y × X} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure X}
    {ν : Measure Y} {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : Y × X → (Fin p → ℝ) → ℝ}
    {θ₀ : Fin p → ℝ} (hcond : IsCondDensity P (W 0) μx ν fun w => f w θ₀)
    (hpos : ∀ w, ∀ θ ∈ Θ, 0 < f w θ)
    (hdens : ∀ θ ∈ Θ, ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x) θ) ∂ν = 1)
    (hΘc : Convex ℝ Θ) (hθ₀ : θ₀ ∈ interior Θ)
    (hcv : ∀ w, ConcaveOn ℝ Θ fun θ => Real.log (f w θ))
    (hm : ∀ θ ∈ Θ, Measurable fun w => f w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f (W 0 ω) θ ≠ f (W 0 ω) θ₀} ≠ 0)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f (W 0 ω) θ)) P) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ,
      IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ,
        IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ
        (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hθ₀Θ : θ₀ ∈ Θ := interior_subset hθ₀
  refine prop_7_4 hW hst herg hΘc hθ₀ hcv (fun θ hθ => (hm θ hθ).log) (fun θ hθ hne => ?_) hint
  exact (eq_7_2_12 (f := fun θ w => f w θ) (hW 0) hcond (hm θ₀ hθ₀Θ) (hm θ hθ)
    (fun w => hpos w θ₀ hθ₀Θ) (fun w => hpos w θ hθ) (hdens θ₀ hθ₀Θ) (hdens θ hθ)
    (hint θ₀ hθ₀Θ) (hint θ hθ)).1 (hid θ hθ hne)

/-- Hayashi, Review Question 7.2.5 (quasi-ML, p. 469): with i.i.d. data, a compact `Θ` that need
not contain the true parameter, `log f` continuous in `θ`, measurable, dominated, and a unique
maximiser `θ*` of `E log f(y_t | x_t; θ)` on `Θ`, the QML estimator satisfies `θ̂ →p θ*`
("in Propositions 7.1–7.4, `θ₀` does not need to be the true parameter"). -/
theorem review_7_2_5 {E : Type*} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {f : E → (Fin p → ℝ) → ℝ} (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (fun θ => Real.log (f w θ)) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => Real.log (f w θ)) {θs : Fin p → ℝ} (hθs : θs ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θs →
      ∫ ω, Real.log (f (W 0 ω) θ) ∂P < ∫ ω, Real.log (f (W 0 ω) θs) ∂P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ w, ∀ θ ∈ Θ, |Real.log (f w θ)| ≤ d w) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θs) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (prop_7_3 hW.measurable hst herg hΘ hc hm hθs hid hdi hdom).2 θh hθh

/-! ### Non-vacuity: a Bernoulli model -/

/-- The Bernoulli conditional density `f(y | x; θ) = θ` for `y = 1`, `1 − θ` for `y = 0`
(no regressors: `x ∈ Unit`; `θ ∈ ℝ¹`). -/
noncomputable def mlbDensity (w : Bool × Unit) (θ : Fin 1 → ℝ) : ℝ :=
  if w.1 then θ 0 else 1 - θ 0

/-- The law of one fair coin toss `(y, x)`, `P(y = 1) = P(y = 0) = 1/2`. -/
noncomputable def mlbLaw : Measure (Bool × Unit) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (true, ()) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, ())

/-- The true parameter `θ₀ = 1/2`. -/
noncomputable def mlbθ₀ : Fin 1 → ℝ := fun _ => 1 / 2

/-- The fair-coin law is a probability measure. -/
theorem mlb_isProbabilityMeasure : IsProbabilityMeasure mlbLaw := by
  constructor
  simp only [mlbLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.add_halves]

/-- Every `f(·; θ)` with `θ ∈ [0, 1]` is a probability density with respect to counting
measure. -/
theorem mlb_density {θ : Fin 1 → ℝ} (h0 : 0 ≤ θ 0) (h1 : θ 0 ≤ 1) (x : Unit) :
    ∫⁻ y, ENNReal.ofReal (mlbDensity (y, x) θ) ∂Measure.count = 1 := by
  rw [lintegral_fintype]
  simp only [mlbDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- The coin toss has conditional density `f(y | x; 1/2)` (`IsCondDensity`). -/
theorem mlb_law {P : Measure Ω} {W : Ω → Bool × Unit} (hW : Measurable W)
    (hlaw : P.map W = mlbLaw) :
    IsCondDensity P W (Measure.dirac ()) Measure.count fun w => mlbDensity w mlbθ₀ := by
  intro g hg
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h1]
  rw [← lintegral_map hg hW, hlaw, lintegral_dirac, mlbLaw, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_fintype]
  simp only [mlbDensity, mlbθ₀, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one, smul_eq_mul, h1, h2]

/-- In the Bernoulli model, `f(y | x; θ) ≠ f(y | x; θ₀)` at every data point when `θ ≠ θ₀`. -/
theorem mlb_ne {θ : Fin 1 → ℝ} (hne : θ ≠ mlbθ₀) (w : Bool × Unit) :
    mlbDensity w θ ≠ mlbDensity w mlbθ₀ := by
  have h : θ 0 ≠ 1 / 2 := fun h => hne (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  unfold mlbDensity mlbθ₀
  split_ifs
  · exact h
  · intro e
    exact h (by linarith)

/-- Non-vacuity of Proposition 7.5: i.i.d. fair coin tosses and the Bernoulli likelihood on
the compact `Θ = [1/4, 3/4]` satisfy all its hypotheses, so the ML estimator is consistent. -/
theorem mlb_prop_7_5 :
    ∃ (P : Measure (ℕ → Bool × Unit)) (W : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (mObjective (fun w θ => Real.log (mlbDensity w θ)) W)
          (Set.univ.pi fun _ => Set.Icc (1 / 4) (3 / 4)) θh →
        TendstoInMeasure P θh atTop (fun _ => mlbθ₀) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set W : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, W, inferInstance, hrs, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc (1 / 4) (3 / 4) with hΘ
  have hmem : ∀ θ ∈ Θ, 1 / 4 ≤ θ 0 ∧ θ 0 ≤ 3 / 4 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hposΘ : ∀ w, ∀ θ ∈ Θ, 0 < mlbDensity w θ := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    unfold mlbDensity
    split_ifs <;> linarith
  have hθ₀ : mlbθ₀ ∈ Θ := fun i _ => by
    simp only [mlbθ₀, Set.mem_Icc]
    constructor <;> norm_num
  have hlog : ∀ w, ∀ θ ∈ Θ, |Real.log (mlbDensity w θ)| ≤ Real.log 4 := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    have hb : 1 / 4 ≤ mlbDensity w θ ∧ mlbDensity w θ ≤ 1 := by
      unfold mlbDensity
      split_ifs <;> constructor <;> linarith
    have hp : 0 < mlbDensity w θ := by linarith
    rw [abs_of_nonpos (Real.log_nonpos hp.le hb.2)]
    have := Real.log_le_log (by norm_num) hb.1
    rw [one_div, Real.log_inv] at this
    linarith
  refine (prop_7_5 (μx := Measure.dirac ()) (ν := Measure.count) (fun t => measurable_pi_apply t)
    hst herg hθ₀ (mlb_law (measurable_pi_apply 0) (hsf 0).map_eq) hposΘ
    (fun θ hθ x => mlb_density (by linarith [(hmem θ hθ).1]) (by linarith [(hmem θ hθ).2]) x)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_) (fun θ _ => measurable_of_countable _)
    (fun θ hθ hne => ?_) (integrable_const (Real.log 4)) hlog).2 θh hθh
  · unfold mlbDensity
    split_ifs
    · exact (continuous_apply 0).continuousOn
    · exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · have : {ω | mlbDensity (W 0 ω) θ ≠ mlbDensity (W 0 ω) mlbθ₀} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact mlb_ne hne _
    rw [this, measure_univ]
    exact one_ne_zero

/-- Non-vacuity of Proposition 7.6: i.i.d. fair coin tosses and the Bernoulli likelihood on the
open convex `Θ = (0, 1)` (on which `log f` is concave) satisfy all its hypotheses. -/
theorem mlb_prop_7_6 :
    ∃ (P : Measure (ℕ → Bool × Unit)) (W : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1,
        IsMaxOn (mObjective (fun w θ => Real.log (mlbDensity w θ)) W n ω)
          (Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) θ}) atTop (𝓝 0) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set W : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, W, inferInstance, hrs, ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 1 with hΘ
  have hmem : ∀ θ ∈ Θ, 0 < θ 0 ∧ θ 0 < 1 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hposΘ : ∀ w, ∀ θ ∈ Θ, 0 < mlbDensity w θ := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    unfold mlbDensity
    split_ifs <;> linarith
  have hΘo : IsOpen Θ := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hθ₀ : mlbθ₀ ∈ interior Θ := by
    rw [hΘo.interior_eq]
    intro i _
    simp only [mlbθ₀, Set.mem_Ioo]
    constructor <;> norm_num
  have hΘc : Convex ℝ Θ := convex_pi fun _ _ => convex_Ioo 0 1
  have hcv : ∀ w, ConcaveOn ℝ Θ fun θ => Real.log (mlbDensity w θ) := by
    intro w
    refine ⟨hΘc, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨hx1, hx2⟩ := hmem x hx
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have hlog := strictConcaveOn_log_Ioi.concaveOn
    unfold mlbDensity
    split_ifs
    · have := hlog.2 (Set.mem_Ioi.2 hx1) (Set.mem_Ioi.2 hy1) ha hb hab
      simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using this
    · have := hlog.2 (Set.mem_Ioi.2 (sub_pos.2 hx2)) (Set.mem_Ioi.2 (sub_pos.2 hy2)) ha hb hab
      have e : a * (1 - x 0) + b * (1 - y 0) = 1 - (a * x 0 + b * y 0) := by
        linear_combination hab
      simp only [smul_eq_mul] at this
      rw [e] at this
      simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using this
  have hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (mlbDensity (W 0 ω) θ)) P := by
    intro θ hθ
    refine Integrable.of_bound (C := |Real.log (θ 0)| + |Real.log (1 - θ 0)|)
      ((measurable_of_countable fun w : Bool × Unit => Real.log (mlbDensity w θ)).comp
        (measurable_pi_apply 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    unfold mlbDensity
    split_ifs
    · linarith [abs_nonneg (Real.log (1 - θ 0))]
    · linarith [abs_nonneg (Real.log (θ 0))]
  refine (prop_7_6 (μx := Measure.dirac ()) (ν := Measure.count) (fun t => measurable_pi_apply t)
    hst herg (mlb_law (measurable_pi_apply 0) (hsf 0).map_eq) hposΘ
    (fun θ hθ x => mlb_density (hmem θ hθ).1.le (hmem θ hθ).2.le x) hΘc hθ₀ hcv
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne => ?_) hint).1
  have : {ω | mlbDensity (W 0 ω) θ ≠ mlbDensity (W 0 ω) mlbθ₀} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact mlb_ne hne _
  rw [this, measure_univ]
  exact one_ne_zero

end Econometrics.ExtremumEstimators
