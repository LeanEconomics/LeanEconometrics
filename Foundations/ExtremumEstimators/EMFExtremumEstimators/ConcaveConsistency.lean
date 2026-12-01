/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.ConvexityLemma
import EMFAsymptotics.ContinuousMapping
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Consistency without compactness: Proposition 7.2 (Hayashi §7.2, pp. 458, 461)

Hayashi's **Proposition 7.2**, which the book cites to Newey and McFadden (1994, pp. 2133–2134):
if `θ₀` is an interior point of a convex parameter space `Θ ⊆ ℝ^p`, the random objectives are
concave and converge pointwise in probability to `Q₀`, uniquely maximised at `θ₀`, then the
extremum estimator exists with probability approaching one and is consistent.

* `ccons_det`: the deterministic step. If `f` is concave on `Θ`, the closed ball `B(θ₀, r)` lies
  in the interior of `Θ` and `f < f(θ₀)` on the sphere `‖θ − θ₀‖ = r`, then `f < f(θ₀)` outside
  the ball (concavity along the segment to `θ₀`), and `f` has a global maximiser on `Θ` inside
  the open ball (its maximiser over the ball is a local, hence global, maximiser of a concave
  function).
* `ccons_core`: by the convexity lemma `Qₙ → Q₀` uniformly on the ball, where `Q₀` is concave,
  continuous and has a gap `η` on the sphere; so with probability approaching one a maximiser
  exists and every maximiser lies within `ε` of `θ₀`.
* `prop_7_2` (**Proposition 7.2**): existence with probability approaching one, consistency of any
  estimator that maximises `Qₙ` whenever a maximiser exists, and a *measurable* such estimator
  (Lemma 7.1 on a fixed ball, using condition (iii)). `prop_7_2_min`: Hansen's orientation for
  convex criteria (the route of Hansen's Chapter 24).
* (7.2.5)–(7.2.6) (concavity after reparameterisation, p. 461): `eq_7_2_6` transfers maximisers
  and consistency through a one-to-one `τ` whose inverse is continuous at `λ₀ = τ(θ₀)`.
* Footnote 7 (p. 461) says that a necessary condition for a twice differentiable `h` to be
  concave is that `∂²h/∂x_j²` be non-negative; it is non-positive (`footnote_7`).
  `footnote_7_printed_false`: `h(x) = −x²` is concave with `h'' = −2`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic step of Proposition 7.2: for `f` concave on `Θ`, with
`closedBall θ₀ r ⊆ interior Θ` and `f < f(θ₀)` on the sphere of radius `r`, (1) `f(θ) < f(θ₀)`
for every `θ ∈ Θ` with `‖θ − θ₀‖ ≥ r`, and (2) `f` has a maximiser on `Θ` within `r` of `θ₀`. -/
theorem ccons_det {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ} (hf : ConcaveOn ℝ Θ f)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hK : closedBall θ₀ r ⊆ interior Θ)
    (hsph : ∀ θ, dist θ θ₀ = r → f θ < f θ₀) :
    (∀ θ ∈ Θ, r ≤ dist θ θ₀ → f θ < f θ₀) ∧ ∃ θ ∈ Θ, IsMaxOn f Θ θ ∧ dist θ θ₀ < r := by
  have hθ₀ : θ₀ ∈ Θ := interior_subset (hK (mem_closedBall_self hr.le))
  have hout : ∀ θ ∈ Θ, r ≤ dist θ θ₀ → f θ < f θ₀ := by
    intro θ hθ hd
    have hdpos : 0 < dist θ θ₀ := lt_of_lt_of_le hr hd
    set t := r / dist θ θ₀ with ht
    have ht0 : 0 < t := div_pos hr hdpos
    have ht1 : t ≤ 1 := (div_le_one hdpos).2 hd
    set s := (1 - t) • θ₀ + t • θ with hs
    have hsd : dist s θ₀ = r := by
      rw [dist_eq_norm]
      have e : s - θ₀ = t • (θ - θ₀) := by
        rw [hs, smul_sub, sub_smul, one_smul]
        abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, ht,
        div_mul_cancel₀ _ hdpos.ne']
    have hconc := hf.2 hθ₀ hθ (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : 1 - t + t = 1)
    simp only [smul_eq_mul] at hconc
    have h1 := hsph s hsd
    have h2 : t * f θ < t * f θ₀ := by linarith
    exact lt_of_mul_lt_mul_left h2 ht0.le
  refine ⟨hout, ?_⟩
  have hKc : IsCompact (closedBall θ₀ r) := isCompact_closedBall θ₀ r
  have hcont : ContinuousOn f (closedBall θ₀ r) := hf.continuousOn_interior.mono hK
  obtain ⟨θm, hθm, hmax⟩ := hKc.exists_isMaxOn ⟨θ₀, mem_closedBall_self hr.le⟩ hcont
  have hlt : dist θm θ₀ < r := by
    rcases (mem_closedBall.1 hθm).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hsph θm h
      have h2 := isMaxOn_iff.1 hmax θ₀ (mem_closedBall_self hr.le)
      linarith
  have hθmΘ : θm ∈ Θ := interior_subset (hK hθm)
  refine ⟨θm, hθmΘ, ?_, hlt⟩
  refine IsMaxOn.of_isLocalMaxOn_of_concaveOn hθmΘ ?_ hf
  have hball : ball θ₀ r ∈ 𝓝 θm := isOpen_ball.mem_nhds (mem_ball.2 hlt)
  filter_upwards [nhdsWithin_le_nhds hball] with y hy
  exact isMaxOn_iff.1 hmax y (ball_subset_closedBall hy)

/-- The probabilistic core of Proposition 7.2: for every `ε > 0`, the probability that `Qₙ` has
no maximiser on `Θ`, or has one at distance at least `ε` from `θ₀`, tends to zero. -/
theorem ccons_core {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {Q : ℕ → Ω → (Fin p → ℝ) → ℝ} (hQ : ∀ n ω, ConcaveOn ℝ Θ (Q n ω))
    {Q₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ¬ ((∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) ∧
      ∀ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ → dist θ θ₀ < ε)}) atTop (𝓝 0) := by
  set A := interior Θ with hA
  have hAo : IsOpen A := isOpen_interior
  have hAc : Convex ℝ A := hΘc.interior
  have hQA : ∀ n ω, ConcaveOn ℝ A (Q n ω) := fun n ω => (hQ n ω).subset interior_subset hAc
  have hptA : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ) :=
    fun θ hθ => hpt θ (interior_subset hθ)
  have hQ₀c : ContinuousOn Q₀ A := (cvx_limit_concaveOn hAc hQA hptA).continuousOn hAo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hAo θ₀ hθ₀
  set r := min ε (δ / 2) with hr
  have hrpos : 0 < r := lt_min hε (by positivity)
  have hrε : r ≤ ε := min_le_left _ _
  have hK : closedBall θ₀ r ⊆ A :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hball
  have hKc : IsCompact (closedBall θ₀ r) := isCompact_closedBall θ₀ r
  obtain ⟨-, hsep⟩ := wellSeparatedMax_of_compact hKc (hQ₀c.mono hK)
    (mem_closedBall_self hrpos.le) fun θ hθ hne => hid θ (interior_subset (hK hθ)) hne
  obtain ⟨η, hη, hgap⟩ := hsep r hrpos
  have hunif := convexity_lemma hAo hAc hQA hptA hKc hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hunif (η / 2) (half_pos hη)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hcon
  have hsph : ∀ θ, dist θ θ₀ = r → Q n ω θ < Q n ω θ₀ := by
    intro θ hd
    have hθK : θ ∈ closedBall θ₀ r := mem_closedBall.2 hd.le
    have a1 := (abs_lt.1 (hcon θ hθK)).2
    have a2 := (abs_lt.1 (hcon θ₀ (mem_closedBall_self hrpos.le))).1
    have a3 := hgap θ hθK hd.ge
    linarith
  obtain ⟨hout, θm, hθm, hmax, -⟩ := ccons_det (hQ n ω) hrpos hK hsph
  apply hω
  refine ⟨⟨θm, hθm, hmax⟩, fun θ hθ hmaxθ => ?_⟩
  by_contra hfar
  have h1 := hout θ hθ (hrε.trans (not_lt.1 hfar))
  have h2 := isMaxOn_iff.1 hmaxθ θ₀ (interior_subset hθ₀)
  linarith

/-- **Proposition 7.2** (consistency without compactness; Hayashi, p. 458). Suppose that (i) the
true parameter `θ₀` is an interior point of a convex parameter space `Θ ⊆ ℝ^p`, (ii) `Qₙ(θ)` is
concave over `Θ` for any data, and (iii) `Qₙ(θ)` is measurable in the data for all `θ ∈ Θ`. If
(a) `Q₀` is uniquely maximised on `Θ` at `θ₀` and (b) `Qₙ(θ) →p Q₀(θ)` for all `θ ∈ Θ`, then
as `n → ∞`:
* the extremum estimator exists with probability approaching one (outer measure of the event
  "no maximiser" tends to `0`);
* every `θ̂` that maximises `Qₙ` whenever a maximiser exists satisfies `θ̂ →p θ₀`;
* there is a measurable `θ̂ ∈ Θ`, consistent, that maximises `Qₙ` over `Θ` with probability
  approaching one. -/
theorem prop_7_2 {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {Q : ℕ → Ω → (Fin p → ℝ) → ℝ} (hQ : ∀ n ω, ConcaveOn ℝ Θ (Q n ω))
    (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => Q n ω θ)
    {Q₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (Q n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (Q n ω) Θ (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hcore := fun ε (hε : 0 < ε) => ccons_core hΘc hθ₀ hQ hid hpt hε
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore 1 one_pos)
      (fun _ => zero_le) fun n => measure_mono fun ω hω h => hω h.1
  · intro θh hθh
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω h => ?_
    obtain ⟨hθ, hmax⟩ := hθh n ω h.1
    exact absurd (h.2 _ hθ hmax) (not_lt.2 hω)
  · -- a measurable selection over a fixed ball around `θ₀`
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior θ₀ hθ₀
    set r₀ := δ / 2 with hr₀
    have hr₀pos : 0 < r₀ := by positivity
    have hK₀ : closedBall θ₀ r₀ ⊆ interior Θ :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hK₀Θ : closedBall θ₀ r₀ ⊆ Θ := hK₀.trans interior_subset
    have hsel : ∀ n, ∃ θh : Ω → (Fin p → ℝ), Measurable θh ∧ ∀ ω, θh ω ∈ closedBall θ₀ r₀ ∧
        IsMaxOn (Q n ω) (closedBall θ₀ r₀) (θh ω) := fun n =>
      lemma_7_1 (isCompact_closedBall θ₀ r₀) ⟨θ₀, mem_closedBall_self hr₀pos.le⟩
        (fun ω => (hQ n ω).continuousOn_interior.mono hK₀) fun θ hθ => hm n θ (hK₀Θ hθ)
    choose θh hmeas hθh using hsel
    -- on the good event for a radius `ε' ≤ r₀`, `θ̂` is a global maximiser within `ε'`
    have hgood : ∀ n ω ε', ε' ≤ r₀ → ((∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) ∧
        ∀ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ → dist θ θ₀ < ε') →
        IsMaxOn (Q n ω) Θ (θh n ω) ∧ dist (θh n ω) θ₀ < ε' := by
      intro n ω ε' hε' ⟨⟨θs, hθs, hmaxs⟩, hloc⟩
      have hθsK : θs ∈ closedBall θ₀ r₀ := mem_closedBall.2 ((hloc θs hθs hmaxs).le.trans hε')
      have hmax : IsMaxOn (Q n ω) Θ (θh n ω) := by
        rw [isMaxOn_iff]
        intro θ hθ
        exact (isMaxOn_iff.1 hmaxs θ hθ).trans (isMaxOn_iff.1 (hθh n ω).2 θs hθsK)
      exact ⟨hmax, hloc _ (hK₀Θ (hθh n ω).1) hmax⟩
    refine ⟨θh, hmeas, fun n ω => hK₀Θ (hθh n ω).1, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore r₀ hr₀pos)
        (fun _ => zero_le) fun n => measure_mono fun ω hω h => hω (hgood n ω r₀ le_rfl h).1
    · rw [tendstoInMeasure_iff_dist]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hcore (min ε r₀) (lt_min hε hr₀pos)) (fun _ => zero_le)
        fun n => measure_mono fun ω hω h => ?_
      have h2 := (hgood n ω (min ε r₀) (min_le_right _ _) h).2
      exact absurd (lt_of_lt_of_le h2 (min_le_left _ _)) (not_lt.2 hω)

/-- Hayashi, Proposition 7.2 (p. 458), minimisation orientation for convex criteria (the
convexity-lemma route of Hansen's Chapter 24: quantile regression, binary choice): if `Sₙ` is
convex on the convex `Θ`, `θ₀ ∈ interior Θ` uniquely minimises `S₀` and `Sₙ(θ) →p S₀(θ)` for all
`θ ∈ Θ`, then a minimiser exists with probability approaching one, and every estimator that
minimises `Sₙ` whenever a minimiser exists is consistent. -/
theorem prop_7_2_min {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {S : ℕ → Ω → (Fin p → ℝ) → ℝ} (hS : ∀ n ω, ConvexOn ℝ Θ (S n ω))
    (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => S n ω θ)
    {S₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → S₀ θ₀ < S₀ θ)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => S n ω θ) atTop (fun _ => S₀ θ)) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMinOn (S n ω) Θ θ}) atTop (𝓝 0) ∧
    ∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMinOn (S n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMinOn (S n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hpt' : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => -S n ω θ) atTop (fun _ => -S₀ θ) :=
    fun θ hθ => by
      have := tendstoInMeasure_iff_dist.1 (hpt θ hθ)
      rw [tendstoInMeasure_iff_dist]
      simpa only [dist_neg_neg] using this
  obtain ⟨h1, h2, -⟩ := prop_7_2 (Q := fun n ω θ => -S n ω θ) (Q₀ := fun θ => -S₀ θ) hΘc hθ₀
    (fun n ω => (hS n ω).neg) (fun n θ hθ => (hm n θ hθ).neg)
    (fun θ hθ hne => neg_lt_neg (hid θ hθ hne)) hpt'
  simp only [← ext_isMinOn_iff_neg] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Concavity after reparameterisation -/

/-- Hayashi, (7.2.5)–(7.2.6), p. 461 (concavity after reparameterisation). Let `τ` be one-to-one
on `Θ` with left inverse `τ⁻¹` (`τ⁻¹(τ(θ)) = θ` on `Θ`) continuous at `λ₀ = τ(θ₀)`, and
`Q̃ₙ(λ) = Qₙ(τ⁻¹(λ))`. If `λ̂ ∈ τ(Θ)` maximises `Q̃ₙ` over `τ(Θ)` then `θ̂ = τ⁻¹(λ̂)` maximises
`Qₙ` over `Θ`, and if `λ̂ →p λ₀` then `θ̂ →p θ₀`
(`plim θ̂ = τ⁻¹(plim λ̂) = τ⁻¹(λ₀) = θ₀`). The continuity of `τ⁻¹` and the interiority of `λ₀`,
which Hayashi derives from "continuous one-to-one", are hypotheses here (invariance of domain). -/
theorem eq_7_2_6 {T L : Type*} [MetricSpace T] [MetricSpace L] {P : Measure Ω}
    (Q : ℕ → Ω → T → ℝ) (Θ : Set T) (τ : T → L) (τinv : L → T)
    (hinv : ∀ θ ∈ Θ, τinv (τ θ) = θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hc : ContinuousAt τinv (τ θ₀))
    {lh : ℕ → Ω → L} (hl : TendstoInMeasure P lh atTop (fun _ => τ θ₀)) :
    (∀ n ω, lh n ω ∈ τ '' Θ → IsMaxOn (fun l => Q n ω (τinv l)) (τ '' Θ) (lh n ω) →
      τinv (lh n ω) ∈ Θ ∧ IsMaxOn (Q n ω) Θ (τinv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => τinv (lh n ω)) atTop (fun _ => θ₀) := by
  refine ⟨fun n ω hmem hmax => ?_, ?_⟩
  · obtain ⟨θ', hθ', he⟩ := hmem
    rw [← he, hinv θ' hθ']
    refine ⟨hθ', ?_⟩
    have h := (eq_7_1_17 (Q n ω) (fun l => Q n ω (τinv l)) τ Θ
      (fun θ hθ => by simp only [hinv θ hθ]) hθ').2
    rw [← he] at hmax
    exact h hmax
  · have h := Econometrics.Asymptotics.theorem_6_6 hl hc
    rwa [hinv θ₀ hθ₀] at h

/-! ### Footnote 7 -/

/-- Hayashi, footnote 7, p. 461, as printed: "a necessary condition for a twice differentiable
function `h` to be concave is that `∂²h/(∂x_j)²` be non-negative". False: `h(x) = −x²` is
concave on `ℝ` with second derivative `−2 < 0` everywhere (the correct condition is
non-positive). -/
theorem footnote_7_printed_false :
    ConcaveOn ℝ Set.univ (fun x : ℝ => -x ^ 2) ∧
      ∀ x : ℝ, deriv (deriv fun x : ℝ => -x ^ 2) x < 0 := by
  refine ⟨?_, fun x => ?_⟩
  · have h : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := (even_two.convexOn_pow)
    exact h.neg
  · have h1 : deriv (fun x : ℝ => -x ^ 2) = fun x => -(2 * x) := by
      funext y
      simp
    rw [h1]
    simp

/-- Hayashi, footnote 7, p. 461, corrected: a necessary condition for a twice differentiable
`h(x₁, …, x_p)` to be concave is that each `∂²h/(∂x_j)²` be non-positive (differentiability of
the coordinate restrictions suffices): the restriction `t ↦ h(x + t e_j)` is concave, so its
derivative is antitone and its second derivative is `≤ 0`. -/
theorem footnote_7 {p : ℕ} {h : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ h)
    (x : Fin p → ℝ) (j : Fin p) (hd : Differentiable ℝ fun t : ℝ => h (x + t • Pi.single j 1))
    (s : ℝ) : deriv (deriv fun t : ℝ => h (x + t • Pi.single j 1)) s ≤ 0 := by
  have hg : ConcaveOn ℝ Set.univ fun t : ℝ => h (x + t • Pi.single j 1) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have h1 := hc.2 (Set.mem_univ (x + u • Pi.single j 1)) (Set.mem_univ (x + v • Pi.single j 1))
      ha hb hab
    have e : a • (x + u • Pi.single j (1 : ℝ)) + b • (x + v • Pi.single j 1) =
        x + (a • u + b • v) • Pi.single j 1 := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul]
      rfl
    rw [e] at h1
    exact h1
  have ha : Antitone (deriv fun t : ℝ => h (x + t • Pi.single j 1)) := by
    have := hg.antitoneOn_deriv fun t _ => hd t
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  exact ha.deriv_nonpos

end Econometrics.ExtremumEstimators
