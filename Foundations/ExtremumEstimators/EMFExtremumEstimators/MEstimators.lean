/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.ULLN
import EMFExtremumEstimators.ConcaveConsistency

/-!
# Consistency of M-estimators (Hayashi §7.2, pp. 458–461; Hansen §22.5, p. 765)

The two consistency theorems for extremum estimators specialised to M-estimators
`Qₙ(θ) = (1/n) Σ_{t<n} m(w_t; θ)` (`mObjective`) of an ergodic stationary process.

* `prop_7_3` (**Proposition 7.3**, Hayashi p. 459): compact `Θ`, `m` continuous in `θ` and
  measurable in `w_t`, `E m(w_t; θ)` uniquely maximised at `θ₀`, `E sup_Θ |m| < ∞`: a measurable
  M-estimator exists and every M-estimator is consistent (Lemma 7.2 + Proposition 7.1).
  `mest_envelope_of_sup`: the book's `E[sup_θ |m|] < ∞` gives the envelope form used here.
* `prop_7_4` (**Proposition 7.4**, Hayashi p. 460): `θ₀` interior to a convex `Θ`, `m` concave in
  `θ`, `E|m(w_t; θ)| < ∞` for all `θ ∈ Θ`: the M-estimator exists with probability approaching
  one and is consistent (the ergodic theorem + Proposition 7.2). `mest_concaveOn` is footnote 6
  (a sum of concave functions is concave).
* `prop_7_4_reparam` (p. 461): Proposition 7.4 after a reparameterisation `λ = τ(θ)` with
  continuous inverse at `λ₀ = τ(θ₀)`; `θ̂ = τ⁻¹(λ̂)` is consistent.
* `mest_consistency_min` (Hansen's orientation, ergodic stationary data, continuity of `ρ` in `θ`
  with probability one) and its i.i.d. corollary `theorem_22_3` (**Theorem 22.3**, Hansen
  p. 765): every m-estimator `θ̂ ∈ argmin_Θ Sₙ` is consistent; the continuity of `S(θ) = E ρ` and
  the well-separation of its unique minimiser are derived (dominated convergence, compactness).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- The M-estimator objective is continuous in `θ` on `Θ` when every `m(w; ·)` is. -/
theorem mest_continuousOn {T : Type*} [TopologicalSpace T] {m : E → T → ℝ} {Θ : Set T}
    (hc : ∀ w, ContinuousOn (m w) Θ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ContinuousOn (mObjective m X n ω) Θ :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ => hc _)

/-- The M-estimator objective is a measurable function of the data for each `θ`. -/
theorem mest_measurable {T : Type*} {m : E → T → ℝ} {θ : T} (hm : Measurable fun w => m w θ)
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable fun ω => mObjective m X n ω θ :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => hm.comp (hX t))

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- Hayashi, p. 460 and footnote 6: `Qₙ(θ)` is concave if `m(w_t; θ)` is concave in `θ` (a sum of
concave functions is concave). -/
theorem mest_concaveOn {p : ℕ} {m : E → (Fin p → ℝ) → ℝ} {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hcv : ∀ w, ConcaveOn ℝ Θ (m w)) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ConcaveOn ℝ Θ (mObjective m X n ω) := by
  have hsum : ∀ k, ConcaveOn ℝ Θ (fun θ => ∑ t ∈ Finset.range k, m (X t ω) θ) := by
    intro k
    induction k with
    | zero => simpa using concaveOn_const (0 : ℝ) hΘ
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hcv _)
  have h := (hsum n).smul (inv_nonneg.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  convert h using 1
  funext θ
  simp [mObjective, smul_eq_mul]

omit [MeasurableSpace E] in
/-- Hayashi, p. 459: "we can use `sup_{θ∈Θ} |m(w_t; θ)|` for `d(w_t)`": if the supremum is finite,
measurable and integrable, it is an envelope, so `E[sup_θ |m(w_t; θ)|] < ∞` gives the dominance
condition. -/
theorem mest_envelope_of_sup {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ}
    {m : E → (Fin p → ℝ) → ℝ} {Θ : Set (Fin p → ℝ)}
    (hbdd : ∀ w, BddAbove ((fun θ => |m w θ|) '' Θ))
    (hi : Integrable (fun ω => sSup ((fun θ => |m (X 0 ω) θ|) '' Θ)) P) :
    ∃ d : E → ℝ, Integrable (fun ω => d (X 0 ω)) P ∧ ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w :=
  ⟨fun w => sSup ((fun θ => |m w θ|) '' Θ), hi, fun w _ hθ =>
    le_csSup (hbdd w) (Set.mem_image_of_mem _ hθ)⟩

/-- **Proposition 7.3** (consistency of M-estimators with compact parameter space; Hayashi,
p. 459). Let `{w_t}` be ergodic stationary, (i) `Θ ⊆ ℝ^p` compact, (ii) `m(w_t; θ)` continuous in
`θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t` for all `θ ∈ Θ`, (a) `E m(w_t; θ)`
uniquely maximised on `Θ` at `θ₀ ∈ Θ`, and (b) the dominance condition (envelope form of
`E[sup_Θ |m(w_t; θ)|] < ∞`). Then a measurable M-estimator exists and every M-estimator
satisfies `θ̂ →p θ₀`. -/
theorem prop_7_3 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ w, ContinuousOn (m w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, m (X 0 ω) θ ∂P < ∫ ω, m (X 0 ω) θ₀ ∂P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    (∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective m X) Θ θh) ∧
      ∀ θh : ℕ → Ω → (Fin p → ℝ), IsExtremumEstimator (mObjective m X) Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  prop_7_1 hΘ (mest_continuousOn hc X) (fun n θ hθ => mest_measurable (hm θ hθ) hX n) hθ₀ hid
    (lemma_7_2 hX hst herg hΘ hc hm hdi hdom).1

/-- The ergodic theorem for the M-estimator objective: `Qₙ(θ) →p E m(w_t; θ)` for each `θ` with
`E|m(w_t; θ)| < ∞` (Hayashi, p. 458). -/
theorem mest_pointwise {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {T : Type*} {m : E → T → ℝ} {θ : T} (hm : Measurable fun w => m w θ)
    (hint : Integrable (fun ω => m (X 0 ω) θ) P) :
    TendstoInMeasure P (fun n ω => mObjective m X n ω θ) atTop
      (fun _ => ∫ ω, m (X 0 ω) θ ∂P) := by
  have h := (ergthm_comp hX hst herg hm hint).2
  have e : (fun n ω => mObjective m X n ω θ) = sampleMean (fun t ω => m (X t ω) θ) := by
    funext n ω
    exact mObjective_eq_sampleMean m X n ω θ
  rw [e]
  exact h

/-- **Proposition 7.4** (consistency of M-estimators without compactness; Hayashi, p. 460). Let
`{w_t}` be ergodic stationary, (i) `θ₀` an interior point of a convex `Θ ⊆ ℝ^p`, (ii)
`m(w_t; θ)` concave over `Θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t`, (a)
`E m(w_t; θ)` uniquely maximised on `Θ` at `θ₀`, (b) `E|m(w_t; θ)| < ∞` for all `θ ∈ Θ`. Then
the M-estimator exists with probability approaching one, every estimator that maximises `Qₙ`
whenever a maximiser exists is consistent, and a measurable such estimator exists. -/
theorem prop_7_4 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {m : E → (Fin p → ℝ) → ℝ} (hcv : ∀ w, ConcaveOn ℝ Θ (m w))
    (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, m (X 0 ω) θ ∂P < ∫ ω, m (X 0 ω) θ₀ ∂P)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => m (X 0 ω) θ) P) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMaxOn (mObjective m X n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMaxOn (mObjective m X n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (mObjective m X n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective m X n ω) Θ (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  prop_7_2 hΘc hθ₀ (mest_concaveOn hΘc hcv X) (fun n θ hθ => mest_measurable (hm θ hθ) hX n)
    hid fun θ hθ => mest_pointwise hX hst herg (hm θ hθ) (hint θ hθ)

/-- Hayashi, p. 461 (concavity after reparameterisation): suppose the conditions of
Proposition 7.4 hold for `m̃(w_t; λ) = m(w_t; τ⁻¹(λ))` on a convex `Λ` with `λ₀ = τ(θ₀)` interior,
where `τ⁻¹(τ(θ)) = θ` on `Θ`, `Λ = τ(Θ)` and `τ⁻¹` is continuous at `λ₀`. If `λ̂` maximises
`Q̃ₙ` whenever a maximiser exists, then `θ̂ = τ⁻¹(λ̂)` maximises `Qₙ` over `Θ` whenever `λ̂` is a
maximiser, and `θ̂ →p θ₀` (7.2.6). -/
theorem prop_7_4_reparam {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {T : Type*} [MetricSpace T] {p : ℕ} {Θ : Set T} {m : E → T → ℝ} (τ : T → (Fin p → ℝ))
    (τinv : (Fin p → ℝ) → T) (hinv : ∀ θ ∈ Θ, τinv (τ θ) = θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (hcont : ContinuousAt τinv (τ θ₀)) (hΛc : Convex ℝ (τ '' Θ))
    (hl₀ : τ θ₀ ∈ interior (τ '' Θ))
    (hcv : ∀ w, ConcaveOn ℝ (τ '' Θ) fun l => m w (τinv l))
    (hm : ∀ l ∈ τ '' Θ, Measurable fun w => m w (τinv l))
    (hid : ∀ l ∈ τ '' Θ, l ≠ τ θ₀ →
      ∫ ω, m (X 0 ω) (τinv l) ∂P < ∫ ω, m (X 0 ω) (τinv (τ θ₀)) ∂P)
    (hint : ∀ l ∈ τ '' Θ, Integrable (fun ω => m (X 0 ω) (τinv l)) P)
    {lh : ℕ → Ω → (Fin p → ℝ)}
    (hlh : ∀ n ω, (∃ l ∈ τ '' Θ, IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω)
        (τ '' Θ) l) → lh n ω ∈ τ '' Θ ∧
        IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω) (τ '' Θ) (lh n ω)) :
    (∀ n ω, lh n ω ∈ τ '' Θ →
      IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω) (τ '' Θ) (lh n ω) →
      τinv (lh n ω) ∈ Θ ∧ IsMaxOn (mObjective m X n ω) Θ (τinv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => τinv (lh n ω)) atTop (fun _ => θ₀) := by
  obtain ⟨-, h2, -⟩ := prop_7_4 (m := fun w l => m w (τinv l)) hX hst herg hΛc hl₀ hcv hm hid
    hint
  exact eq_7_2_6 (mObjective m X) Θ τ τinv hinv hθ₀ hcont (h2 lh hlh)

/-- Hansen, Theorems 22.1–22.3 for ergodic stationary data (Hansen notes, p. 765, that the
uniform law extends to time series): let `{w_t}` be ergodic stationary, `ρ(w; θ)` measurable in
`w`, continuous in `θ ∈ Θ` with probability one, `|ρ| ≤ G` with `E G < ∞`, `Θ ⊆ ℝ^p` compact and
`θ₀ ∈ Θ` the unique minimiser of `S(θ) = E ρ(w_t; θ)`. Then every m-estimator
`θ̂ ∈ argmin_Θ Sₙ` satisfies `θ̂ →p θ₀`. -/
theorem mest_consistency_min {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (X 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, ρ (X 0 ω) θ₀ ∂P < ∫ ω, ρ (X 0 ω) θ ∂P)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ X) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨-, hunif, hcont⟩ := ulln_ae hX hst herg hΘ hm hc hGi hdom
  exact theorem_22_1 hunif (wellSeparatedMin_of_compact hΘ hcont hθ₀ hid) hθh

/-- **Theorem 22.3** (Hansen, p. 765). If (1) the observations are i.i.d., (2) `ρ(Y, X, θ)` is
continuous in `θ ∈ Θ` with probability one, (3) `|ρ(Y, X, θ)| ≤ G(Y, X)` with `E G < ∞`, (4) `Θ`
is compact and (5) `θ₀` uniquely minimises `S(θ) = E ρ(Y, X, θ)` (with `ρ(·; θ)` measurable),
then every m-estimator satisfies `θ̂ →p θ₀`. A corollary of `mest_consistency_min`. -/
theorem theorem_22_3 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, ρ (W 0 ω) θ₀ ∂P < ∫ ω, ρ (W 0 ω) θ ∂P)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact mest_consistency_min hW.measurable hst herg hc hGi hdom hΘ hm hθ₀ hid hθh

end Econometrics.ExtremumEstimators
