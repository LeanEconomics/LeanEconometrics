/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Identification
import HANMEstimators.Consistency
import EMFExtremumEstimators.ConcaveConsistency
import EMFAsymptotics.LLN

/-!
# Consistency of quantile regression (Hansen, Theorem 24.3, p. 798, proof pp. 808–809)

Observations `Wᵢ = (Yᵢ, Xᵢ)` form a random sample (F4 `RandomSample`); the m-estimator criterion
`ρ(w, β) = ρ_τ(y − x'β)` (`qrRho`) has sample mean `Mₙ(β; τ)` (`mObjective_qrRho`, = §24.6's
`qrCrit`).

* **Theorem 24.3** (`theorem_24_3`), Hansen's route: Theorem 22.3 (Chapter 22's
  `theorem_22_3`) with a compact parameter space. Its conditions are checked here: continuity of
  `ρ`, the envelope `|ρ_τ(Y − X'β)| ≤ (|τ| + 1)(|Y| + C Σⱼ|Xⱼ|)` on the compact set
  (`qrRho_dominated`), and identification (`beta_tau_unique`).
* **Convexity route** (`theorem_24_3_convex`, F6 `prop_7_2_min`, the convexity lemma): no compact
  parameter space; `Mₙ` is convex (`mObjective_qrRho_convex`) and converges pointwise by the law
  of large numbers (F4 `theorem_6_2`), so a minimiser exists with probability approaching one and
  every minimiser is consistent.

**Departures** (corrections): the density conditions of Theorem 24.3 (`f_τ(e | x) ≤ D`) are
replaced by what the proof uses: no conditional atoms and a derivative `f_τ(0 | x)` (bounded)
of the conditional distribution function at the quantile, with `Q_τ ≻ 0` (24.18). Moments:
`E|Y| < ∞` and `E‖X‖² < ∞`, as printed.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_quantile_convex IsIdentifiedBy)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin prop_7_2_min)
open Econometrics.Asymptotics (RandomSample sampleMean theorem_6_2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, §24.6: the quantile-regression m-estimator criterion `ρ(w, β) = ρ_τ(y − x'β)` for
`w = (y, x)`. -/
noncomputable def qrRho (τ : ℝ) (w : ℝ × (Fin k → ℝ)) (b : Fin k → ℝ) : ℝ :=
  checkFn τ (w.1 - w.2 ⬝ᵥ b)

omit [MeasurableSpace Ω] in
/-- The m-estimator objective of `qrRho` is the sample criterion `Mₙ(β; τ)` of §24.6. -/
theorem mObjective_qrRho (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (n : ℕ) (ω : Ω)
    (b : Fin k → ℝ) :
    mObjective (qrRho τ) W n ω b = qrCrit τ (fun i : Fin n => (W i ω).1)
      (fun i : Fin n => (W i ω).2) b := by
  simp only [mObjective, qrCrit, qrRho]
  rw [Finset.sum_range (fun i => checkFn τ ((W i ω).1 - (W i ω).2 ⬝ᵥ b))]

/-- `ρ(w, ·)` is continuous. -/
theorem continuous_qrRho (τ : ℝ) (w : ℝ × (Fin k → ℝ)) : Continuous (qrRho τ w) := by
  unfold qrRho
  exact (continuous_checkFn τ).comp (continuous_const.sub (by fun_prop))

/-- `ρ(·, β)` is measurable. -/
theorem measurable_qrRho (τ : ℝ) (b : Fin k → ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) => qrRho τ w b := by
  unfold qrRho
  exact (continuous_checkFn τ).measurable.comp (measurable_fst.sub
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul_const _))

/-- Hansen, proof of Theorem 24.3 (p. 808), condition 3: on a parameter set with `|βⱼ| ≤ C`,
`|ρ_τ(Y − X'β)| ≤ (|τ| + 1)(|Y| + C Σⱼ |Xⱼ|)`. -/
theorem qrRho_dominated (τ : ℝ) {C : ℝ} (w : ℝ × (Fin k → ℝ)) (b : Fin k → ℝ)
    (hb : ∀ j, |b j| ≤ C) :
    |qrRho τ w b| ≤ (|τ| + 1) * (|w.1| + C * ∑ j, |w.2 j|) := by
  unfold qrRho
  refine (abs_checkFn_le τ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

omit [MeasurableSpace Ω] in
/-- `Mₙ(·; τ)` is convex. -/
theorem mObjective_qrRho_convex (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (n : ℕ) (ω : Ω) :
    ConvexOn ℝ Set.univ (mObjective (qrRho τ) W n ω) := by
  have e : mObjective (qrRho τ) W n ω = qrCrit τ (fun i : Fin n => (W i ω).1)
      (fun i : Fin n => (W i ω).2) := funext (mObjective_qrRho τ W n ω)
  rw [e]
  exact qrCrit_convex τ _ _

/-- **Theorem 24.3** (Hansen, p. 798): **consistency of the quantile regression estimator.**
Let `(Yᵢ, Xᵢ)` be i.i.d. with `E|Y| < ∞` and `E‖X‖² < ∞`, let `β_τ` be the best linear quantile
predictor (24.16) (a minimiser of `E ρ_τ(Y − X'b)`), let the conditional law of `Y` given `X`
have no atoms and a distribution function with bounded derivative `f_τ(0 | x)` at `x'β_τ`, and let
(24.18) `Q_τ = E[XX'f_τ(0 | X)] ≻ 0` hold. If the parameter space `B ∋ β_τ` is compact, every
quantile regression estimator `β̂_τ` (a minimiser of `Mₙ(·; τ)` over `B`) satisfies
`β̂_τ →p β_τ`. (Proof: Theorem 22.3, as in Hansen.) -/
theorem theorem_24_3 {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W)
    (hY1 : Integrable (fun ω => (W 0 ω).1) P) (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P)
    (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {B : Set (Fin k → ℝ)} (hB : IsCompact B)
    (hβB : β ∈ B) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsMEstimatorMin (mObjective (qrRho τ) W) B θh) :
    TendstoInMeasure P θh atTop (fun _ => β) := by
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j =>
    (hX2 j).integrable one_le_two
  have hXX : ∀ i j, Integrable (fun ω => (W 0 ω).2 i * (W 0 ω).2 j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  obtain ⟨C, hC⟩ := hB.isBounded.exists_norm_le
  have hbC : ∀ b ∈ B, ∀ j, |b j| ≤ C := fun b hb j =>
    (norm_le_pi_norm b j).trans (hC b hb)
  set G : ℝ × (Fin k → ℝ) → ℝ := fun w => (|τ| + 1) * (|w.1| + C * ∑ j, |w.2 j|) with hG
  have hGi : Integrable (fun ω => G (W 0 ω)) P :=
    (hY1.abs.add ((integrable_finsetSum _ fun j _ => (hXi j).abs).const_mul C)).const_mul _
  have hid : IsIdentifiedBy (fun θ => ∫ ω, qrRho τ (W 0 ω) θ ∂P) B β :=
    ⟨hβB, fun θ _ hne => beta_tau_unique hXm hYm hY1 hXi hXX τ hmin hatom hf₀m hf₀b hderiv hQ
      θ hne⟩
  exact Hansen.MEstimators.theorem_22_3 hW
    (Eventually.of_forall fun w => (continuous_qrRho τ w).continuousOn) hGi
    (fun w θ hθ => qrRho_dominated τ w θ (hbC θ hθ)) hB (fun θ _ => measurable_qrRho τ θ) hid
    hθh

/-- **Theorem 24.3 by the convexity lemma** (Hansen §24.7 route; F6 `prop_7_2_min`): under the
assumptions of `theorem_24_3` but with no compact parameter space (`β ∈ ℝᵏ`), a minimiser of
`Mₙ(·; τ)` exists with probability approaching one, and every estimator that minimises
`Mₙ(·; τ)` whenever a minimiser exists is consistent for `β_τ`. -/
theorem theorem_24_3_convex {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W)
    (hY1 : Integrable (fun ω => (W 0 ω).1) P) (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P)
    (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ})
      atTop (𝓝 0) ∧
    ∀ θh : ℕ → Ω → (Fin k → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
        IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ) →
        θh n ω ∈ Set.univ ∧ IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => β) := by
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j =>
    (hX2 j).integrable one_le_two
  have hXX : ∀ i j, Integrable (fun ω => (W 0 ω).2 i * (W 0 ω).2 j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  refine prop_7_2_min convex_univ (by simp) (fun n ω => mObjective_qrRho_convex τ W n ω)
    (fun n θ _ => ?_) (S₀ := fun θ => ∫ ω, qrRho τ (W 0 ω) θ ∂P) (θ₀ := β)
    (fun θ _ hne => beta_tau_unique hXm hYm hY1 hXi hXX τ hmin hatom hf₀m hf₀b hderiv hQ
      θ hne) (fun θ _ => ?_)
  · simp only [mObjective]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (measurable_qrRho τ θ).comp (hW.measurable i))
  · have hint : Integrable (fun ω => qrRho τ (W 0 ω) θ) P :=
      integrable_check_lin hXm hYm hY1 hXi τ θ
    have h := (theorem_6_2 hW (measurable_qrRho τ θ) hint).1
    have e : sampleMean (fun i ω => qrRho τ (W i ω) θ) =
        fun n ω => mObjective (qrRho τ) W n ω θ := by
      funext n ω
      simp [sampleMean, mObjective, smul_eq_mul]
    rwa [e] at h

end Hansen.QuantileRegression
