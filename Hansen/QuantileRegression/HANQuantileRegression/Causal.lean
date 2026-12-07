/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Conditional
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Quantile causal effects and the random-coefficient representation (Hansen §§24.11–24.12)

Treatment response model `Y = h(D, X, U)` with `U` real (Assumption 24.1.1), causal effect
`C(x, u) = h(d₁, x, u) − h(d₀, x, u)` (Hansen takes `D` binary, `d₁ = 1`, `d₀ = 0`).

* `condDistrib_comp_dep`: the conditional law of `g(X, U)` given `X = x` is the image of that of
  `U` under `g(x, ·)`.
* `causal_core`: if `h(d₁, x, ·)`, `h(d₀, x, ·)` and `C(x, ·)` are nondecreasing and
  left-continuous (Assumptions 24.1.2–24.1.3), then for every law of `U`,
  `Q_τ[C(x, U)] = Q_τ[h(d₁, x, U)] − Q_τ[h(d₀, x, U)]`.
* **Theorem 24.5** (`theorem_24_5`, with the two steps `theorem_24_5_qreg` and
  `theorem_24_5_qte`): under Assumption 24.1, `D_τ(x) = q_τ(d₁, x) − q_τ(d₀, x)` equals the
  quantile treatment effect `Q_τ(x) = Q_τ[C(X, U) | X = x]`. Assumption 24.1.4 (`D ⊥ U | X`,
  stated as: the conditional law of `U` given `(D, X)` is that given `X`) is used explicitly, in
  `theorem_24_5_qreg`, for the step `Q_τ[h(d, X, U) | D = d, X = x] = Q_τ[h(d, X, U) | X = x]`
  that Hansen's proof (p. 809) passes over (corrections). The monotonicity assumptions need left
  continuity (as for equivariance, `equivariance_printed_false`).
* Exercise 24.12 (`exercise_24_12`): if `h(d₀, x, ·) = 0` then Assumption 24.1.3 is not needed
  (`h(d₁, x, ·) = C(x, ·)` is then nondecreasing by 24.1.2).
* §24.12 (`random_coef_repr`, `random_coef_repr_linear`): if `F(· | x)` has no atoms then
  `U = F(Y | x)` is uniform on `[0, 1]` for every `x` (so `U` is independent of `X`), and
  `q_U(x)` has the conditional law of `Y`; in the linear model, `Y = x'β_U` in law.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.SamplingDistributions (quantile quantile_pit quantile_inverse_pit)

variable {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional law of `g(X, U)` given `X = x` is the image of the conditional law of `U`
given `X = x` under `g(x, ·)`, for `P_X`-almost every `x`. -/
theorem condDistrib_comp_dep {X : Ω → E} {U : Ω → ℝ} (hX : Measurable X) (hU : Measurable U)
    {g : E × ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ x ∂(P.map X), condDistrib (fun ω => g (X ω, U ω)) X P x =
      (condDistrib U X P x).map (fun u => g (x, u)) := by
  set κ := condDistrib U X P with hκ
  set κ' : Kernel E ℝ := (Kernel.deterministic id measurable_id ×ₖ κ).map g with hκ'
  have happ : ∀ x, κ' x = (κ x).map (fun u => g (x, u)) := by
    intro x
    rw [hκ', Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  have hF : Measurable fun p : E × ℝ => (p.1, g p) := measurable_fst.prodMk hg
  have hmeas : P.map (fun ω => (X ω, g (X ω, U ω))) = P.map X ⊗ₘ κ' := by
    ext s hs
    rw [show (fun ω => (X ω, g (X ω, U ω))) = (fun p : E × ℝ => (p.1, g p)) ∘
      (fun ω => (X ω, U ω)) from rfl, ← Measure.map_map hF (hX.prodMk hU),
      ← compProd_map_condDistrib hX.aemeasurable hU.aemeasurable, Measure.map_apply hF hs,
      Measure.compProd_apply (hF hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x => ?_
    rw [happ x, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    (hg.comp (hX.prodMk hU)).aemeasurable hmeas] with x hx
  exact hx.trans (happ x)

/-- The core of Theorem 24.5: for every law `μ` of `U` and nondecreasing, left-continuous
`h₁ = h(d₁, x, ·)`, `h₀ = h(d₀, x, ·)` and `C = h₁ − h₀`,
`Q_τ[C(U)] = Q_τ[h₁(U)] − Q_τ[h₀(U)]`. -/
theorem causal_core {μ : Measure ℝ} [IsProbabilityMeasure μ] {h₁ h₀ : ℝ → ℝ}
    (hm₁ : Measurable h₁) (hm₀ : Measurable h₀) (hC : Monotone (h₁ - h₀))
    (hCl : ∀ u, ContinuousWithinAt (h₁ - h₀) (Set.Iio u) u) (h1 : Monotone h₁)
    (h1l : ∀ u, ContinuousWithinAt h₁ (Set.Iio u) u) (h0 : Monotone h₀)
    (h0l : ∀ u, ContinuousWithinAt h₀ (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map (h₁ - h₀))) τ =
      quantile (cdf (μ.map h₁)) τ - quantile (cdf (μ.map h₀)) τ := by
  rw [quantile_map_eq (hm₁.sub hm₀) hC hCl hτ0 hτ1, quantile_map_eq hm₁ h1 h1l hτ0 hτ1,
    quantile_map_eq hm₀ h0 h0l hτ0 hτ1, Pi.sub_apply]

variable {D : Ω → T} {X : Ω → E} {U : Ω → ℝ}

/-- **Theorem 24.5**, the quantile-regression step: in the treatment response model
`Y = h(D, X, U)` with `U` real (24.1.1), `h(d, x, ·)` nondecreasing and left-continuous
(24.1.3), and `D ⊥ U | X` (24.1.4: the conditional law of `U` given `(D, X) = (d, x)` is that
given `X = x`), the quantile regression function is
`q_τ(d, x) = Q_τ[Y | D = d, X = x] = h(d, x, Q_τ[U | X = x])` for almost every `(d, x)`. -/
theorem theorem_24_5_qreg (hD : Measurable D) (hX : Measurable X) (hU : Measurable U)
    {h : T → E → ℝ → ℝ} (hh : Measurable fun p : (T × E) × ℝ => h p.1.1 p.1.2 p.2)
    (h3 : ∀ d x, Monotone (h d x)) (h3l : ∀ d x u, ContinuousWithinAt (h d x) (Set.Iio u) u)
    (h4 : ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condDistrib U (fun ω => (D ω, X ω)) P p = condDistrib U X P p.2)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condQuantile (fun ω => h (D ω) (X ω) (U ω)) (fun ω => (D ω, X ω)) P τ p =
        h p.1 p.2 (condQuantile U X P τ p.2) := by
  have hDX : Measurable fun ω => (D ω, X ω) := hD.prodMk hX
  filter_upwards [condDistrib_comp_dep (P := P) hDX hU hh, h4] with p hp hp4
  have hmeas : Measurable (h p.1 p.2) := hh.comp (measurable_const.prodMk measurable_id)
  unfold condQuantile
  rw [hp, hp4]
  exact quantile_map_eq hmeas (h3 p.1 p.2) (h3l p.1 p.2) hτ0 hτ1

/-- **Theorem 24.5**, the treatment-effect step: if `C(x, ·)` is nondecreasing and
left-continuous (24.1.2), the quantile treatment effect is
`Q_τ(x) = Q_τ[C(X, U) | X = x] = C(x, Q_τ[U | X = x])` for `P_X`-almost every `x`. -/
theorem theorem_24_5_qte (hX : Measurable X) (hU : Measurable U) {C : E → ℝ → ℝ}
    (hCm : Measurable fun p : E × ℝ => C p.1 p.2) (h2 : ∀ x, Monotone (C x))
    (h2l : ∀ x u, ContinuousWithinAt (C x) (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω => C (X ω) (U ω)) X P τ x =
      C x (condQuantile U X P τ x) := by
  filter_upwards [condDistrib_comp_dep (P := P) hX hU hCm] with x hx
  have hmeas : Measurable (C x) := hCm.comp (measurable_const.prodMk measurable_id)
  unfold condQuantile
  rw [hx]
  exact quantile_map_eq hmeas (h2 x) (h2l x) hτ0 hτ1

omit [MeasurableSpace E] [MeasurableSpace T] in
/-- **Theorem 24.5** (Hansen, p. 804): **quantile causal effect.** Under Assumption 24.1, at
every `x` where the quantile regression function at `(d₁, x)` and `(d₀, x)` and the quantile
treatment effect at `x` are given by `theorem_24_5_qreg` and `theorem_24_5_qte` (almost every
`(d, x)`, resp. `x`), the quantile regression derivative equals the quantile treatment effect:
`D_τ(x) = q_τ(d₁, x) − q_τ(d₀, x) = Q_τ(x)`, where `C(x, u) = h(d₁, x, u) − h(d₀, x, u)`. -/
theorem theorem_24_5 {h : T → E → ℝ → ℝ} {d₁ d₀ : T} {x : E} {qU q₁ q₀ Qτ : ℝ}
    (hq₁ : q₁ = h d₁ x qU) (hq₀ : q₀ = h d₀ x qU) (hQ : Qτ = h d₁ x qU - h d₀ x qU) :
    q₁ - q₀ = Qτ := by
  rw [hq₁, hq₀, hQ]

/-- **Theorem 24.5**, assembled (Hansen, p. 804): under Assumption 24.1 (U real; `C(x, ·)`,
`h(d, x, ·)` nondecreasing and left-continuous; `D ⊥ U | X`), for almost every `x` and almost
every pair of treatment values at `x`, `q_τ(d₁, x) − q_τ(d₀, x) = Q_τ[C(X, U) | X = x]`, where
`C(x, u) = h(d₁, x, u) − h(d₀, x, u)`: the quantile regression derivative is the quantile
treatment effect. -/
theorem theorem_24_5_ae (hD : Measurable D) (hX : Measurable X) (hU : Measurable U)
    {h : T → E → ℝ → ℝ} (hh : Measurable fun p : (T × E) × ℝ => h p.1.1 p.1.2 p.2)
    (d₁ d₀ : T) (h2 : ∀ x, Monotone (fun u => h d₁ x u - h d₀ x u))
    (h2l : ∀ x u, ContinuousWithinAt (fun u => h d₁ x u - h d₀ x u) (Set.Iio u) u)
    (h3 : ∀ d x, Monotone (h d x)) (h3l : ∀ d x u, ContinuousWithinAt (h d x) (Set.Iio u) u)
    (h4 : ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condDistrib U (fun ω => (D ω, X ω)) P p = condDistrib U X P p.2)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condQuantile (fun ω => h (D ω) (X ω) (U ω)) (fun ω => (D ω, X ω)) P τ p =
        h p.1 p.2 (condQuantile U X P τ p.2)) ∧
    ∀ᵐ x ∂(P.map X), ∀ q₁ q₀ : ℝ, q₁ = h d₁ x (condQuantile U X P τ x) →
      q₀ = h d₀ x (condQuantile U X P τ x) →
      q₁ - q₀ = condQuantile (fun ω => h d₁ (X ω) (U ω) - h d₀ (X ω) (U ω)) X P τ x := by
  refine ⟨theorem_24_5_qreg hD hX hU hh h3 h3l h4 hτ0 hτ1, ?_⟩
  have hCm : Measurable fun p : E × ℝ => h d₁ p.1 p.2 - h d₀ p.1 p.2 :=
    (hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub
      (hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  filter_upwards [theorem_24_5_qte (P := P) hX hU (C := fun x u => h d₁ x u - h d₀ x u) hCm h2
    h2l hτ0 hτ1] with x hx q₁ q₀ hq₁ hq₀
  rw [hx]
  exact theorem_24_5 hq₁ hq₀ rfl

/-- **Exercise 24.12** (Hansen, p. 810): if `h(d₀, x, ·) = 0` (no response without treatment),
Assumption 24.1.3 is not needed: `h(d₁, x, ·) = C(x, ·)` is nondecreasing and left-continuous by
24.1.2 and `h(d₀, x, ·) = 0` trivially is, so the conclusion of Theorem 24.5 holds under 24.1.2
and 24.1.4 alone. -/
theorem exercise_24_12 {μ : Measure ℝ} [IsProbabilityMeasure μ] {h₁ h₀ : ℝ → ℝ}
    (hm₁ : Measurable h₁) (hzero : h₀ = 0) (hC : Monotone (h₁ - h₀))
    (hCl : ∀ u, ContinuousWithinAt (h₁ - h₀) (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    quantile (cdf (μ.map (h₁ - h₀))) τ =
      quantile (cdf (μ.map h₁)) τ - quantile (cdf (μ.map h₀)) τ := by
  subst hzero
  have hC' : Monotone h₁ := fun a b hab => by simpa using hC hab
  have hCl' : ∀ u, ContinuousWithinAt h₁ (Set.Iio u) u := fun u => by simpa using hCl u
  exact causal_core hm₁ measurable_const hC hCl hC' hCl' (fun _ _ _ => le_rfl)
    (fun _ => continuousWithinAt_const) hτ0 hτ1

/-- **§24.12, random-coefficient representation** (Hansen, p. 804): if the conditional law
`F(· | x)` of `Y` has no atoms, `U = F(Y | x)` is uniform on `[0, 1]` whatever `x` is (so the
relative rank `U` is independent of `X`), and `q_U(x)` has the conditional law of `Y`:
`Y = q_U(X)` in law. -/
theorem random_coef_repr {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ y, μ {y} = 0) :
    μ.map (cdf μ) = volume.restrict (Set.Icc 0 1) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u => quantile (cdf μ) u) = μ := by
  have hP := unifIcc_isProb
  refine ⟨(quantile_pit (X := id) (P := μ) ⟨aemeasurable_id, by simp⟩ hatom).map_eq, ?_⟩
  exact (quantile_inverse_pit (U := id) ⟨aemeasurable_id, by simp⟩ μ).map_eq

/-- §24.12 (Hansen, p. 804), the linear case: if `Q_u[Y | X = x] = x'β(u)` for every
`u ∈ (0, 1)`, then `Y = X'β_U` in law, with `U ~ U[0, 1]` independent of `X`. -/
theorem random_coef_repr_linear {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : Fin k → ℝ) (β : ℝ → Fin k → ℝ) (hlin : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      quantile (cdf μ) u = x ⬝ᵥ β u) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u => x ⬝ᵥ β u) = μ := by
  have hP := unifIcc_isProb
  have h := (quantile_inverse_pit (U := id) (P := volume.restrict (Set.Icc (0 : ℝ) 1))
    ⟨aemeasurable_id, by simp⟩ μ).map_eq
  rw [← h]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
      simp [ae_iff]
    have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 1 := by
      simp [ae_iff]
    filter_upwards [h0, h1] with u hu0 hu1 hu
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
  filter_upwards [hae] with u hu
  exact (hlin u hu).symm

end Hansen.QuantileRegression
