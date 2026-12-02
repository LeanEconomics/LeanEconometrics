/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.Applications
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-!
# Local average treatment effects (Hansen §12.34, and the Wald slope (12.27))

Hansen, *Econometrics* (2022), §12.11, pp. 343–344 ((12.27)), and §12.34, pp. 382–385.

Potential outcomes (Hansen §2.30; Ch 2's `causalEffect`): an unobservable `U`, the instrument
`Z ∈ {0, 1}` (`Bool`), the treatment `X = g(Z, U)` (`Bool`, `X(z) = g(z, U)`) and the outcome
`Y = h(X, U)` (`Y(x) = h(x, U)`), with causal effect `C = Y(1) − Y(0)`. The conditional means
given an event `A` of positive probability are `E[f | A] = E[f 1_A]/P[A]` (`lateCondMean`).

* (12.27) (`eq_12_27`): if `Y = Xβ + α + e` with `E[e | Z = 1] = E[e | Z = 0] = 0`, then
  `β = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])`.
* **Assumption 12.3** (`Assumption123`): `U` and `Z` independent, `P[X(1) − X(0) < 0] = 0`
  (no defiers); jointly satisfiable with compliers of positive probability (`late_instance`).
* (12.68) (`eq_12_68`): under Assumption 12.3,
  `E[Y | Z = 1] − E[Y | Z = 0] = E[C 1{complier}]`, `E[X | Z = 1] − E[X | Z = 0] =
  P[X(1) − X(0) = 1]`, and `LATE = E[C | X(1) > X(0)]` is the Wald ratio.

Printed errors in the proof on pp. 384–385 (corrections):
* the display `Y = Y(0) + X(0)C + Z(X(1) − Y(0))C` should read `Z(X(1) − X(0))C`
  (`late_identity`; the printed one is false, `late_identity_printed_false`);
* `E[X | X = 1] − E[X | Z = 0]` should read `E[X | Z = 1] − E[X | Z = 0]`: `E[X | X = 1] = 1`,
  and in `late_instance` `P[X(1) − X(0) = 1] = 1/2` while `E[X | X = 1] − E[X | Z = 0] = 1`
  (`late_step_printed_false`);
* "the independence of `u` and `Z`" refers to `U` (notation).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The conditional mean `E[f | A] = E[f 1_A]/P[A]` given an event `A` (Hansen's `E[Y | Z = 1]`
etc. for a binary conditioning variable). -/
noncomputable def lateCondMean (P : Measure Ω) (f : Ω → ℝ) (A : Set Ω) : ℝ :=
  (∫ ω in A, f ω ∂P) / P.real A

/-- A Boolean as the real `0`/`1`. -/
def lateB (b : Bool) : ℝ := if b then 1 else 0

/-- Hansen, (12.27), p. 344: if `Y = Xβ + α + e` with `E[e | Z = 1] = E[e | Z = 0] = 0` and
`E[X | Z = 1] ≠ E[X | Z = 0]`, then
`β = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])` (any two events `A₁`, `A₀` of
positive probability in place of `{Z = 1}`, `{Z = 0}`). -/
theorem eq_12_27 [IsFiniteMeasure P] {Yv Xv e : Ω → ℝ} {β α : ℝ}
    (hY : ∀ ω, Yv ω = Xv ω * β + α + e ω)
    (hX : Integrable Xv P) (he : Integrable e P) {A₁ A₀ : Set Ω} (h1 : P.real A₁ ≠ 0)
    (h0 : P.real A₀ ≠ 0) (he1 : lateCondMean P e A₁ = 0) (he0 : lateCondMean P e A₀ = 0)
    (hne : lateCondMean P Xv A₁ ≠ lateCondMean P Xv A₀) :
    β = (lateCondMean P Yv A₁ - lateCondMean P Yv A₀) /
      (lateCondMean P Xv A₁ - lateCondMean P Xv A₀) := by
  have hmean : ∀ A : Set Ω, P.real A ≠ 0 →
      lateCondMean P Yv A = lateCondMean P Xv A * β + α + lateCondMean P e A := by
    intro A hA
    have hfin : P A ≠ ∞ := by
      intro h; apply hA; simp [Measure.real, h]
    simp only [lateCondMean]
    have i1 : Integrable (fun ω => Xv ω * β) P := hX.mul_const β
    have i2 : Integrable (fun ω => Xv ω * β + α) P := i1.add (integrable_const α)
    rw [show (fun ω => Yv ω) = fun ω => Xv ω * β + α + e ω from funext hY,
      integral_add i2.integrableOn he.integrableOn,
      integral_add i1.integrableOn (integrable_const α).integrableOn,
      integral_mul_const, setIntegral_const, smul_eq_mul]
    field_simp
  rw [hmean A₁ h1, hmean A₀ h0, he1, he0]
  have hd : lateCondMean P Xv A₁ - lateCondMean P Xv A₀ ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- Hansen, p. 384, corrected: for the potential outcomes, `X = X(0) + Z(X(1) − X(0))` and
`Y = Y(0) + X(0)C + Z(X(1) − X(0))C` (all values `0`/`1` as reals). -/
theorem late_identity (z x0 x1 : Bool) (y0 y1 : ℝ) :
    lateB (if z then x1 else x0) = lateB x0 + lateB z * (lateB x1 - lateB x0) ∧
      (if (if z then x1 else x0) then y1 else y0) =
        y0 + lateB x0 * (y1 - y0) + lateB z * (lateB x1 - lateB x0) * (y1 - y0) := by
  cases z <;> cases x0 <;> cases x1 <;> simp [lateB]

/-- Hansen, p. 384, as printed: `Y = Y(0) + X(0)C + Z(X(1) − Y(0))C` is false: with
`Y(0) = 1`, `Y(1) = 3`, `X(0) = 0`, `X(1) = 1`, `Z = 1` the outcome is `Y = Y(1) = 3` but the
printed expression is `1`. -/
theorem late_identity_printed_false :
    ¬ ∀ (z x0 x1 : Bool) (y0 y1 : ℝ), (if (if z then x1 else x0) then y1 else y0) =
      y0 + lateB x0 * (y1 - y0) + lateB z * (lateB x1 - y0) * (y1 - y0) := by
  intro h
  have := h true false true 1 3
  norm_num [lateB] at this

variable {Υ : Type*} [MeasurableSpace Υ]

variable (P : Measure Ω) (Z : Ω → Bool) (U : Ω → Υ) (g : Bool → Υ → Bool) in
/-- Hansen, **Assumption 12.3** (p. 384): `U` and `Z` are independent, and
`P[X(1) − X(0) < 0] = 0` (no defiers: the event `X(1) = 0, X(0) = 1` is null). -/
structure Assumption123 : Prop where
  /-- `U` and `Z` are independent. -/
  indep : IndepFun Z U P
  /-- `P[X(1) − X(0) < 0] = 0`. -/
  monotone : P {ω | g true (U ω) = false ∧ g false (U ω) = true} = 0

omit [MeasurableSpace Υ] in
/-- Pointwise: `Y(X(1)) − Y(X(0)) = (X(1) − X(0))C`. -/
theorem late_diff (x0 x1 : Bool) (y0 y1 : ℝ) :
    (if x1 then y1 else y0) - (if x0 then y1 else y0) = (lateB x1 - lateB x0) * (y1 - y0) := by
  cases x0 <;> cases x1 <;> simp [lateB]

/-- Under independence of `Z` and `U`, `E[f(U) 1{Z = z}] = P[Z = z]E[f(U)]`. -/
theorem late_setIntegral_indep [IsProbabilityMeasure P] {Z : Ω → Bool} {U : Ω → Υ}
    (hZ : Measurable Z) (hU : Measurable U) (hind : IndepFun Z U P) {f : Υ → ℝ}
    (hf : Measurable f) (z : Bool) :
    ∫ ω in Z ⁻¹' {z}, f (U ω) ∂P = P.real (Z ⁻¹' {z}) * ∫ ω, f (U ω) ∂P := by
  have hs : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
  have hind2 : IndepFun (fun ω => (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) ω)
      (fun ω => f (U ω)) P := by
    have h := hind.comp (φ := fun b : Bool => if b = z then (1 : ℝ) else 0) (ψ := f)
      (measurable_of_countable _) hf
    refine h.congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    by_cases hω : Z ω = z <;> simp [Set.indicator, hω]
  rw [← integral_indicator hs]
  have e : (Z ⁻¹' {z}).indicator (fun ω => f (U ω)) =
      fun ω => (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) ω * f (U ω) := by
    funext ω
    by_cases hω : ω ∈ Z ⁻¹' {z} <;> simp [Set.indicator, hω]
  rw [e]
  refine (hind2.integral_mul_eq_mul_integral
    ((measurable_const.indicator hs).aestronglyMeasurable)
    ((hf.comp hU).aestronglyMeasurable)).trans ?_
  rw [show (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) = (Z ⁻¹' {z}).indicator 1 from rfl,
    integral_indicator_one hs]

/-- Hansen, **(12.68)** (p. 383; proof pp. 384–385, corrected): under Assumption 12.3, with
`P[Z = 1]`, `P[Z = 0]` positive and `Y(0)`, `Y(1)` integrable,
`E[Y | Z = 1] − E[Y | Z = 0] = E[C 1{X(1) > X(0)}]`,
`E[X | Z = 1] − E[X | Z = 0] = P[X(1) − X(0) = 1]`, and if the compliers have positive probability
`LATE = E[C | X(1) > X(0)] = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])`. -/
theorem eq_12_68 [IsProbabilityMeasure P] {Z : Ω → Bool} {U : Ω → Υ} {g : Bool → Υ → Bool}
    {h : Bool → Υ → ℝ} (hA : Assumption123 P Z U g) (hZ : Measurable Z) (hU : Measurable U)
    (hg : ∀ z, Measurable (g z)) (hh : ∀ x, Measurable (h x))
    (hint : ∀ x, Integrable (fun ω => h x (U ω)) P) (hz1 : P.real (Z ⁻¹' {true}) ≠ 0)
    (hz0 : P.real (Z ⁻¹' {false}) ≠ 0) :
    lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
        lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false}) =
      ∫ ω in {ω | g true (U ω) = true ∧ g false (U ω) = false},
        Hansen.ConditionalExpectation.causalEffect h (U ω) ∂P ∧
    lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
        lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}) =
      P.real {ω | g true (U ω) = true ∧ g false (U ω) = false} ∧
    (P.real {ω | g true (U ω) = true ∧ g false (U ω) = false} ≠ 0 →
      lateCondMean P (fun ω => Hansen.ConditionalExpectation.causalEffect h (U ω))
          {ω | g true (U ω) = true ∧ g false (U ω) = false} =
        (lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
            lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false})) /
          (lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
            lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}))) := by
  set S := {ω | g true (U ω) = true ∧ g false (U ω) = false} with hSdef
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {u : Υ | g true u = true ∧ g false u = false} :=
      ((hg true) (measurableSet_singleton true)).inter ((hg false) (measurableSet_singleton false))
    exact hU h1
  -- the conditional means given `Z = z` are unconditional means of functions of `U`
  have hcond : ∀ (f : Bool → Υ → ℝ), (∀ x, Measurable (f x)) → ∀ z : Bool,
      P.real (Z ⁻¹' {z}) ≠ 0 →
      lateCondMean P (fun ω => f (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {z}) =
        ∫ ω, f (g z (U ω)) (U ω) ∂P := by
    intro f hf z hz
    have hs : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
    have hfm : Measurable fun u => f (g z u) u := by
      have : (fun u => f (g z u) u) = fun u => if g z u then f true u else f false u := by
        funext u; cases g z u <;> rfl
      rw [this]
      exact Measurable.ite ((hg z) (measurableSet_singleton true)) (hf true) (hf false)
    rw [lateCondMean, setIntegral_congr_fun hs (g := fun ω => f (g z (U ω)) (U ω))
      (fun ω hω => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω]),
      late_setIntegral_indep hZ hU hA.indep hfm z]
    field_simp
  -- pointwise differences, and the a.e. reduction to the compliers
  have hnull : ∀ᵐ ω ∂P, ¬ (g true (U ω) = false ∧ g false (U ω) = true) :=
    measure_eq_zero_iff_ae_notMem.1 hA.monotone
  have hY1 := hcond h hh true hz1
  have hY0 := hcond h hh false hz0
  have hXm : ∀ x, Measurable fun _ : Υ => lateB x := fun _ => measurable_const
  have hX1 := hcond (fun x _ => lateB x) hXm true hz1
  have hX0 := hcond (fun x _ => lateB x) hXm false hz0
  have hintY : ∀ z, Integrable (fun ω => h (g z (U ω)) (U ω)) P := by
    intro z
    have : (fun ω => h (g z (U ω)) (U ω)) =
        fun ω => if g z (U ω) then h true (U ω) else h false (U ω) := by
      funext ω; cases g z (U ω) <;> rfl
    rw [this]
    refine Integrable.mono' ((hint true).norm.add (hint false).norm)
      (Measurable.aestronglyMeasurable ?_) (Eventually.of_forall fun ω => ?_)
    · exact Measurable.ite ((hU) ((hg z) (measurableSet_singleton true)))
        ((hh true).comp hU) ((hh false).comp hU)
    · split_ifs <;> simp
  have hintX : ∀ z, Integrable (fun ω => lateB (g z (U ω))) P := fun z =>
    Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by
      unfold lateB
      exact Measurable.ite ((hU) ((hg z) (measurableSet_singleton true))) measurable_const
        measurable_const)) (Eventually.of_forall fun ω => by
          unfold lateB; split_ifs <;> simp)
  have hYdiff : lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
      lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false}) =
      ∫ ω in S, Hansen.ConditionalExpectation.causalEffect h (U ω) ∂P := by
    rw [hY1, hY0, ← integral_sub (hintY true) (hintY false), ← integral_indicator hSm]
    refine integral_congr_ae (hnull.mono fun ω hω => ?_)
    have e := late_diff (g false (U ω)) (g true (U ω)) (h false (U ω)) (h true (U ω))
    simp only [Hansen.ConditionalExpectation.causalEffect, Set.indicator, hSdef,
      Set.mem_ofPred_eq]
    have e1 : h (g true (U ω)) (U ω) =
        if g true (U ω) then h true (U ω) else h false (U ω) := by cases g true (U ω) <;> rfl
    have e0 : h (g false (U ω)) (U ω) =
        if g false (U ω) then h true (U ω) else h false (U ω) := by cases g false (U ω) <;> rfl
    rw [e1, e0, e]
    revert hω
    cases g true (U ω) <;> cases g false (U ω) <;> simp [lateB]
  have hXdiff : lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
      lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}) = P.real S := by
    rw [hX1, hX0, ← integral_sub (hintX true) (hintX false), ← integral_indicator_one hSm]
    refine integral_congr_ae (hnull.mono fun ω hω => ?_)
    simp only [Set.indicator, hSdef, Set.mem_ofPred_eq]
    revert hω
    cases g true (U ω) <;> cases g false (U ω) <;> simp [lateB]
  refine ⟨hYdiff, hXdiff, fun hS => ?_⟩
  rw [hYdiff, hXdiff, lateCondMean]

/-! ### An instance -/

/-- The uniform law on `Bool`. -/
noncomputable def lateMu : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- `(Z, U)` independent and uniform on `Bool × Bool`. -/
noncomputable def lateP : Measure (Bool × Bool) := lateMu.prod lateMu

/-- Treatment choice: `X(z) = z ∧ U` (compliers have `U = 1`, never-takers `U = 0`). -/
def lateG (z u : Bool) : Bool := z && u

/-- `lateMu` is a probability measure. -/
theorem late_isProb_mu : IsProbabilityMeasure lateMu := by
  unfold lateMu; infer_instance

/-- `lateP` is a probability measure. -/
theorem late_isProb : IsProbabilityMeasure lateP := by
  have := late_isProb_mu
  unfold lateP; infer_instance

/-- `lateMu {b} = 1/2`. -/
theorem late_mu_singleton (b : Bool) : lateMu {b} = 2⁻¹ := by
  rw [lateMu, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply]
  simp

/-- **Non-vacuity of Assumption 12.3** (with compliers): `Z` and `U` independent uniform bits,
`X(z) = z ∧ U`: there are no defiers, `P[Z = 1] = P[Z = 0] = 1/2`, and the compliers
`{U = 1}` have probability `1/2`. -/
theorem late_instance :
    Assumption123 lateP Prod.fst Prod.snd lateG ∧ lateP.real (Prod.fst ⁻¹' {true}) = 1 / 2 ∧
      lateP.real (Prod.fst ⁻¹' {false}) = 1 / 2 ∧
      lateP.real {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} = 1 / 2 := by
  have := late_isProb_mu
  have hfst : ∀ b : Bool, lateP.real (Prod.fst ⁻¹' {b}) = 1 / 2 := by
    intro b
    rw [Measure.real, show Prod.fst ⁻¹' ({b} : Set Bool) = ({b} : Set Bool) ×ˢ Set.univ by
      ext ω; simp, lateP, Measure.prod_prod, late_mu_singleton, measure_univ, mul_one]
    simp
  refine ⟨⟨indepFun_prod measurable_id measurable_id, ?_⟩, hfst true, hfst false, ?_⟩
  · have : {ω : Bool × Bool | lateG true ω.2 = false ∧ lateG false ω.2 = true} = ∅ := by
      ext ω; simp [lateG]
    rw [this, measure_empty]
  · have : {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} =
        Set.univ ×ˢ ({true} : Set Bool) := by
      ext ω; simp [lateG]
    rw [this, Measure.real, lateP, Measure.prod_prod, late_mu_singleton, measure_univ, one_mul]
    simp

/-- Hansen, p. 385, as printed: `P[X(1) − X(0) = 1] = E[X | X = 1] − E[X | Z = 0]` is false. In
`late_instance`, `E[X | X = 1] = 1` and `E[X | Z = 0] = 0`, while the compliers have probability
`1/2` (the correct identity uses `E[X | Z = 1] = 1/2`). -/
theorem late_step_printed_false :
    lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) {ω | lateB (lateG ω.1 ω.2) = 1} -
        lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) (Prod.fst ⁻¹' {false}) = 1 ∧
      lateP.real {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} = 1 / 2 := by
  have := late_isProb
  have := late_isProb_mu
  refine ⟨?_, late_instance.2.2.2⟩
  have hA : {ω : Bool × Bool | lateB (lateG ω.1 ω.2) = 1} = ({true} : Set Bool) ×ˢ {true} := by
    ext ω; rcases ω with ⟨a, b⟩; cases a <;> cases b <;> simp [lateB, lateG]
  have hAm : MeasurableSet (({true} : Set Bool) ×ˢ ({true} : Set Bool)) :=
    (measurableSet_singleton true).prod (measurableSet_singleton true)
  have hPA : lateP.real (({true} : Set Bool) ×ˢ ({true} : Set Bool)) = 1 / 4 := by
    rw [Measure.real, lateP, Measure.prod_prod, late_mu_singleton]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have h1 : lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2))
      {ω | lateB (lateG ω.1 ω.2) = 1} = 1 := by
    rw [lateCondMean, hA, setIntegral_congr_fun hAm (g := fun _ => (1 : ℝ)) (fun ω hω => by
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hω
      rcases ω with ⟨a, b⟩
      rw [hω.1, hω.2]; simp [lateB, lateG]), setIntegral_const, smul_eq_mul, mul_one, hPA]
    norm_num
  have h0 : lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) (Prod.fst ⁻¹' {false}) = 0 := by
    have hs : MeasurableSet ((Prod.fst : Bool × Bool → Bool) ⁻¹' ({false} : Set Bool)) :=
      measurable_fst (measurableSet_singleton false)
    rw [lateCondMean, setIntegral_congr_fun hs (g := fun _ => (0 : ℝ)) (fun ω hω => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [lateB, lateG, hω]), integral_zero, zero_div]
  rw [h1, h0, sub_zero]

end Hansen.InstrumentalVariables
