import ErgodicTheory.StationaryErgodicity
import EMFAsymptotics.RandomSample
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasuredSets
import EMFAsymptotics.CLT
import LimitTheorems.BirkhoffErgodic
import ErgodicTheory.ErgodicTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev
import LimitTheorems.MartingaleCLT
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import LSTimeSeries.Spectrum
import EMFAsymptotics.Slutsky
import EMFAsymptotics.Modes
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import LSTimeSeries.LinearStateSpace
import StructuralEstimation.GMLongRun
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.ContinuousMapping
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Strictly stationary processes (Hayashi §2.2, pp. 98–99; Hansen §§14.4–14.5, pp. 448–450)

A process is a family `X : T → Ω → E` of random elements indexed by time `T`; the two time sets
used by the books are `ℕ` (Hayashi's `i = 1, 2, …`, shifted to start at `0`) and `ℤ` (Hansen's
doubly infinite `…, Y_{t−1}, Y_t, Y_{t+1}, …`). The results are proved for any time set with an
addition, so they cover both. The path of the process is `procPath X ω = (t ↦ X_t(ω))`, its law
on path space `E^T` is `procLaw P X`, and `tshift t` is the time shift `(tshift t x)_s = x_{t+s}`.
For `T = ℕ` these are Miao's `pathOf`, `pathLaw` and `shift` (DynamicProgramming,
`EconomicDynamics/ErgodicTheory`), definitionally.

* `IsStrictlyStationary`: Hayashi's definition (p. 98): for every finite set `J` of dates the
  joint law of `(X_{t+j})_{j ∈ J}` does not depend on `t`.
* `isStrictlyStationary_iff_map_tshift`: stationarity is invariance of the path law under every
  time shift (the "law of the process is shift invariant"); `measurePreserving_tshift` is the
  measure-preserving shift on path space, and `isStrictlyStationary_tshift_coord` goes back: the
  coordinate process under a shift-invariant law is stationary.
* `isStrictlyStationary_iff_isStationary`: for `T = ℕ` Hayashi's definition agrees with Hansen's
  **Definition 14.2** (windows `(Y_t, …, Y_{t+ℓ})`) in the form of Miao's `IsStationary`.
* `stat_identDistrib`: a stationary process is identically distributed.
* **Theorem 14.1** (`theorem_14_1`) and Hayashi's Example 2.1: an i.i.d. sequence is stationary;
  `stat_randomSample`: F4's `RandomSample` is stationary.
* **Theorem 14.2** (`theorem_14_2`): `X_t = φ(Y_t, Y_{t−1}, Y_{t−2}, …)` of a stationary
  `ℤ`-indexed `Y` is stationary; the general statement for shift-commuting maps of the path is
  `stat_factor`, with `stat_comp` (Hayashi p. 98: `f(z_i)` is stationary) and
  `stat_comp_future` (`φ(z_t, z_{t+1}, …)` for `ℕ`-indexed processes).
* Examples: Hayashi's Example 2.2 and Hansen's Example 14.2 (a constant series,
  `stat_const`), Hansen's Example 14.3 (`stat_neg_one_pow_mul`), Hansen's Examples 14.4–14.6
  (`stat_not_id`, `stat_not_neg_one_pow`, `stat_not_cos`) and Hayashi's Example 2.3 (a vector
  process with stationary elements that is not jointly stationary, `stat_example_2_3`).

**Departures.** Hansen's Example 14.6 (`Y_t = cos(θt)` is not stationary) needs `cos θ ≠ 1`:
for `θ ∈ 2πℤ` the series is constant, hence stationary (`stat_cos_two_pi_mul`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω E F : Type*} {T : Type*}

/-! ### Paths, shifts and the law of a process -/

/-- The path `t ↦ X_t(ω)` of a process (Hayashi p. 97: "a realization or a sample path"). -/
def procPath (X : T → Ω → E) (ω : Ω) : T → E := fun t => X t ω

/-- The time shift on path space, `(tshift t x)_s = x_{t+s}` (Hansen p. 452, `Ỹ_{t+ℓ}`). -/
def tshift [Add T] (t : T) (x : T → E) : T → E := fun s => x (t + s)

@[simp] theorem procPath_apply (X : T → Ω → E) (ω : Ω) (t : T) : procPath X ω t = X t ω := rfl

@[simp] theorem tshift_apply [Add T] (t : T) (x : T → E) (s : T) : tshift t x s = x (t + s) :=
  rfl

/-- Shifting the path of `X` by `t` gives the path of `s ↦ X_{t+s}`. -/
theorem tshift_procPath [Add T] (X : T → Ω → E) (t : T) (ω : Ω) :
    tshift t (procPath X ω) = procPath (fun s => X (t + s)) ω := rfl

/-- For `T = ℕ` the time shift is Miao's `shift`. -/
theorem tshift_eq_shift (t : ℕ) : tshift (E := E) t = Miao.ErgodicTheory.shift t := rfl

variable [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- The law `P ∘ (X_t)_t⁻¹` of a process on path space. -/
noncomputable def procLaw (P : Measure Ω) (X : T → Ω → E) : Measure (T → E) :=
  P.map (procPath X)

/-- The path map is measurable when every `X_t` is. -/
theorem measurable_procPath {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) :
    Measurable (procPath X) :=
  measurable_pi_iff.2 hX

/-- The time shift is measurable. -/
theorem measurable_tshift [Add T] (t : T) : Measurable (tshift (E := E) t) :=
  measurable_pi_iff.2 fun s => measurable_pi_apply (t + s)

/-- The law of a process is a probability measure. -/
theorem isProbabilityMeasure_procLaw {P : Measure Ω} [IsProbabilityMeasure P]
    (X : T → Ω → E) : IsProbabilityMeasure (procLaw P X) := by
  unfold procLaw
  infer_instance

/-- For `T = ℕ` the law of a process is Miao's `pathLaw`. -/
theorem procLaw_eq_pathLaw (P : Measure Ω) (X : ℕ → Ω → E) :
    procLaw P X = Miao.ErgodicTheory.pathLaw P X := rfl

/-! ### Strict stationarity -/

/-- Hayashi, §2.2, p. 98 (strict stationarity): for every finite set `J` of dates and every
date `t`, the joint law of `(X_{t+j})_{j ∈ J}` equals that of `(X_j)_{j ∈ J}`: it depends only
on the relative positions. Hansen calls this "strictly stationary" (Definition 14.2, p. 448;
see `isStrictlyStationary_iff_isStationary` for his window form). -/
def IsStrictlyStationary [Add T] (P : Measure Ω) (X : T → Ω → E) : Prop :=
  ∀ (t : T) (J : Finset T),
    P.map (fun ω (j : J) => X (t + j) ω) = P.map (fun ω (j : J) => X j ω)

/-- The finite-dimensional laws are images of the path law under restriction. -/
theorem stat_map_restrict {P : Measure Ω} {X : T → Ω → E} (hX : ∀ t, Measurable (X t))
    (J : Finset T) : (procLaw P X).map J.restrict = P.map (fun ω (j : J) => X j ω) := by
  rw [procLaw, Measure.map_map (Finset.measurable_restrict J) (measurable_procPath hX)]
  rfl

/-- **Stationarity is shift invariance of the law of the process** (Hansen p. 499, footnote 9;
Hayashi p. 98). `X` is strictly stationary iff its law on `E^T` is invariant under every time
shift. The proof identifies the law by its finite-dimensional distributions (uniqueness of
projective limits). -/
theorem isStrictlyStationary_iff_map_tshift [Add T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsStrictlyStationary P X ↔ ∀ t, (procLaw P X).map (tshift t) = procLaw P X := by
  have hΦ := measurable_procPath hX
  have hshift : ∀ (t : T) (J : Finset T), ((procLaw P X).map (tshift t)).map J.restrict =
      P.map (fun ω (j : J) => X (t + j) ω) := by
    intro t J
    rw [procLaw, Measure.map_map (measurable_tshift t) hΦ,
      Measure.map_map (Finset.measurable_restrict J) ((measurable_tshift t).comp hΦ)]
    rfl
  constructor
  · intro h t
    have := isProbabilityMeasure_procLaw (P := P) X
    have hfin : ∀ J : Finset T, IsFiniteMeasure ((procLaw P X).map J.restrict) :=
      fun J => inferInstance
    refine IsProjectiveLimit.unique (P := fun J => (procLaw P X).map J.restrict) ?_ ?_
    · intro J
      change ((procLaw P X).map (tshift t)).map J.restrict = (procLaw P X).map J.restrict
      rw [hshift t J, h t J, stat_map_restrict hX J]
    · intro J
      rfl
  · intro h t J
    rw [← hshift t J, h t, stat_map_restrict hX J]

/-- Hayashi p. 98, Hansen p. 499: for a stationary process the time shift preserves the law of
the process on path space (the measure-preserving shift of ergodic theory). -/
theorem measurePreserving_tshift [Add T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (t : T) :
    MeasurePreserving (tshift t) (procLaw P X) (procLaw P X) :=
  ⟨measurable_tshift t, (isStrictlyStationary_iff_map_tshift hX).1 hst t⟩

/-- The converse representation (Hansen p. 499; Miao p. 121): on path space with a
shift-invariant probability `μ`, the coordinate process `x ↦ x_t` is strictly stationary. -/
theorem isStrictlyStationary_tshift_coord [Add T] {μ : Measure (T → E)} [IsProbabilityMeasure μ]
    (hμ : ∀ t, μ.map (tshift t) = μ) :
    IsStrictlyStationary μ (fun t (x : T → E) => x t) := by
  have hX : ∀ t, Measurable fun x : T → E => x t := fun t => measurable_pi_apply t
  rw [isStrictlyStationary_iff_map_tshift hX]
  have hid : procLaw μ (fun t (x : T → E) => x t) = μ := by
    rw [procLaw]
    exact Measure.map_id
  rw [hid]
  exact hμ

/-- For `T = ℕ`, Hayashi's definition of strict stationarity agrees with Hansen's
**Definition 14.2** (p. 448): the law of `(Y_t, …, Y_{t+ℓ})` does not depend on `t`, in the form
of Miao's `IsStationary` (Definition 4.2.1). -/
theorem isStrictlyStationary_iff_isStationary {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsStrictlyStationary P X ↔ Miao.ErgodicTheory.IsStationary P X := by
  rw [isStrictlyStationary_iff_map_tshift hX, Miao.ErgodicTheory.isStationary_iff_map_shift hX]
  rfl

/-- Hayashi p. 98: the distribution of `z_i` does not depend on `i`; a stationary process is
identically distributed. -/
theorem stat_identDistrib [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (t : T) :
    IdentDistrib (X t) (X 0) P P := by
  refine ⟨(hX t).aemeasurable, (hX 0).aemeasurable, ?_⟩
  have h := congrArg (fun μ : Measure (T → E) => μ.map (fun x => x 0))
    ((isStrictlyStationary_iff_map_tshift hX).1 hst t)
  rw [procLaw, Measure.map_map (measurable_tshift t) (measurable_procPath hX),
    Measure.map_map (measurable_pi_apply 0) ((measurable_tshift t).comp
    (measurable_procPath hX)), Measure.map_map (measurable_pi_apply 0)
    (measurable_procPath hX)] at h
  convert h using 2
  · funext ω
    simp
  · rfl

/-- Hayashi p. 98: the joint law of `(X_{t+j}, X_{t+k})` is that of `(X_j, X_k)`. -/
theorem stat_map_pair [Add T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (t j k : T) :
    P.map (fun ω => (X (t + j) ω, X (t + k) ω)) = P.map (fun ω => (X j ω, X k ω)) := by
  have hg : Measurable fun x : T → E => (x j, x k) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have h := congrArg (fun μ : Measure (T → E) => μ.map (fun x => (x j, x k)))
    ((isStrictlyStationary_iff_map_tshift hX).1 hst t)
  rw [procLaw, Measure.map_map (measurable_tshift t) (measurable_procPath hX),
    Measure.map_map hg ((measurable_tshift t).comp (measurable_procPath hX)),
    Measure.map_map hg (measurable_procPath hX)] at h
  exact h

/-! ### Functions of a stationary process (Hansen Theorem 14.2) -/

/-- Hansen, **Theorem 14.2** (p. 450), general form: if `X` is strictly stationary and
`Y = Φ(X)` for a measurable map `Φ : E^T → F^T` of paths that commutes with every time shift,
then `Y` is strictly stationary. -/
theorem stat_factor [Add T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    {Φ : (T → E) → T → F} (hΦ : Measurable Φ) (hcomm : ∀ t, Φ ∘ tshift t = tshift t ∘ Φ)
    {Y : T → Ω → F} (hY : ∀ t ω, Y t ω = Φ (procPath X ω) t) :
    IsStrictlyStationary P Y := by
  have hpath : procPath Y = Φ ∘ procPath X := by
    funext ω t
    exact hY t ω
  have hYm : ∀ t, Measurable (Y t) := by
    intro t
    have : Y t = (fun y : T → F => y t) ∘ Φ ∘ procPath X := by
      funext ω
      exact hY t ω
    rw [this]
    exact (measurable_pi_apply t).comp (hΦ.comp (measurable_procPath hX))
  rw [isStrictlyStationary_iff_map_tshift hYm]
  intro t
  have hlaw : procLaw P Y = (procLaw P X).map Φ := by
    rw [procLaw, procLaw, hpath, Measure.map_map hΦ (measurable_procPath hX)]
  rw [hlaw, Measure.map_map (measurable_tshift t) hΦ, ← hcomm t,
    ← Measure.map_map hΦ (measurable_tshift t),
    (isStrictlyStationary_iff_map_tshift hX).1 hst t]

/-- Hayashi p. 98: "any transformation (function) of a stationary process is itself
stationary": if `{z_i}` is stationary, so is `{f(z_i)}` (e.g. `{z_i z_i'}`). -/
theorem stat_comp [Add T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    {f : E → F} (hf : Measurable f) : IsStrictlyStationary P (fun t ω => f (X t ω)) :=
  stat_factor hX hst (Φ := fun x t => f (x t))
    (measurable_pi_iff.2 fun t => hf.comp (measurable_pi_apply t)) (fun _ => rfl)
    (fun _ _ => rfl)

/-- Hansen, Theorem 14.2 (p. 450) for `ℕ`-indexed processes: a measurable function
`X_t = φ(Y_t, Y_{t+1}, …)` of the current and future path of a stationary process is
stationary (the `ℕ`-indexed form of a transformation of the whole history). -/
theorem stat_comp_future {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    IsStrictlyStationary P (fun t ω => φ (tshift t (procPath X ω))) := by
  refine stat_factor hX hst (Φ := fun x t => φ (tshift t x))
    (measurable_pi_iff.2 fun t => hφ.comp (measurable_tshift t)) (fun t => ?_)
    (fun _ _ => rfl)
  funext x s
  simp only [Function.comp_apply, tshift_apply]
  congr 1
  funext r
  simp only [tshift_apply, add_assoc]

/-- The path of the infinite past `(Y_t, Y_{t−1}, Y_{t−2}, …)` of a `ℤ`-indexed path. -/
def pastPath (y : ℤ → E) (t : ℤ) : ℕ → E := fun j => y (t - j)

/-- Hansen, **Theorem 14.2** (p. 450): if `Y_t` (`t ∈ ℤ`) is strictly stationary and
`X_t = φ(Y_t, Y_{t−1}, Y_{t−2}, …)` for a measurable `φ`, then `X_t` is strictly stationary. -/
theorem theorem_14_2 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y)
    {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    IsStrictlyStationary P (fun t ω => φ (pastPath (procPath Y ω) t)) := by
  have hpast : ∀ t : ℤ, Measurable fun y : ℤ → E => pastPath y t := fun t =>
    measurable_pi_iff.2 fun j => measurable_pi_apply (t - j)
  refine stat_factor hY hst (Φ := fun y t => φ (pastPath y t))
    (measurable_pi_iff.2 fun t => hφ.comp (hpast t)) (fun t => ?_) (fun _ _ => rfl)
  funext y s
  simp only [Function.comp_apply, tshift_apply]
  congr 1
  funext j
  simp only [pastPath, tshift_apply]
  congr 1
  ring

/-! ### i.i.d. sequences (Hansen Theorem 14.1, Hayashi Example 2.1) -/

/-- Hansen, **Theorem 14.1** (p. 449), and Hayashi, Example 2.1 (p. 98): an i.i.d. sequence
(mutually independent, identically distributed) is strictly stationary. -/
theorem theorem_14_1 [Add T] [IsLeftCancelAdd T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {t₀ : T}
    (hid : ∀ t, IdentDistrib (X t) (X t₀) P P) : IsStrictlyStationary P X := by
  intro t J
  have hlaw : ∀ s : T, P.map (fun ω (j : J) => X (s + j) ω) =
      Measure.pi (fun _ : J => P.map (X t₀)) := by
    intro s
    have hinj : Function.Injective fun j : J => s + (j : T) := by
      intro i j hij
      exact Subtype.ext (add_left_cancel hij)
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun j : J => X (s + j))
      (fun j => (hX (s + j)).aemeasurable)).1 (hind.precomp hinj)
    rw [h]
    congr 1
    funext j
    exact (hid _).map_eq
  have hlaw0 : P.map (fun ω (j : J) => X j ω) = Measure.pi (fun _ : J => P.map (X t₀)) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun j : J => X j)
      (fun j => (hX j).aemeasurable)).1 (hind.precomp Subtype.val_injective)
    rw [h]
    congr 1
    funext j
    exact (hid _).map_eq
  rw [hlaw t, hlaw0]

/-- Hansen, Theorem 14.1 (p. 449): a random sample (F4's `RandomSample`) is strictly
stationary. -/
theorem stat_randomSample {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : Econometrics.Asymptotics.RandomSample P X) : IsStrictlyStationary P X :=
  theorem_14_1 hX.measurable hX.indep hX.identDistrib

/-! ### Examples -/

/-- Hayashi, Example 2.2 (p. 99), Hansen, Example 14.2 (p. 449): a constant series `z_i = z₁`
is strictly stationary. -/
theorem stat_const [Add T] (P : Measure Ω) (Z : Ω → E) :
    IsStrictlyStationary P (fun _ : T => Z) := fun _ _ => rfl

/-- Hayashi, Example 2.3 (p. 99): element-wise versus joint stationarity. For an i.i.d. scalar
`ε_i` whose law is not degenerate (some event has probability strictly between `0` and `1`),
`z_{i1} = ε_i` and `z_{i2} = ε_1` are each stationary, but the vector process
`z_i = (ε_i, ε_1)` is not. -/
theorem stat_example_2_3 {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i)) (hind : iIndepFun ε P)
    (hid : ∀ i, IdentDistrib (ε i) (ε 0) P P) {B : Set ℝ} (hB : MeasurableSet B)
    (hp0 : 0 < P (ε 0 ⁻¹' B)) (hp1 : P (ε 0 ⁻¹' B) < 1) :
    IsStrictlyStationary P ε ∧ IsStrictlyStationary P (fun (_ : ℕ) => ε 0) ∧
      ¬ IsStrictlyStationary P (fun i ω => (ε i ω, ε 0 ω)) := by
  refine ⟨theorem_14_1 hε hind hid, stat_const P (ε 0), fun h => ?_⟩
  have hzm : ∀ i, Measurable fun ω => (ε i ω, ε 0 ω) := fun i => (hε i).prodMk (hε 0)
  have hS : MeasurableSet (B ×ˢ Bᶜ) := hB.prod hB.compl
  have h1 := (stat_identDistrib hzm h 1).measure_mem_eq hS
  have e0 : (fun ω => (ε 0 ω, ε 0 ω)) ⁻¹' (B ×ˢ Bᶜ) = ∅ := by
    ext ω
    simp
  have e1 : (fun ω => (ε 1 ω, ε 0 ω)) ⁻¹' (B ×ˢ Bᶜ) = ε 1 ⁻¹' B ∩ ε 0 ⁻¹' Bᶜ := rfl
  rw [e0, e1, measure_empty,
    (hind.indepFun (by decide : (1 : ℕ) ≠ 0)).measure_inter_preimage_eq_mul _ _ hB hB.compl,
    (hid 1).measure_mem_eq hB, Set.preimage_compl,
    prob_compl_eq_one_sub ((hε 0) hB)] at h1
  exact mul_ne_zero hp0.ne' (tsub_pos_of_lt hp1).ne' h1

/-- Hansen, Example 14.3 (p. 449): `Y_t = (−1)^t Z` with `Z` symmetric about `0` is strictly
stationary. -/
theorem stat_neg_one_pow_mul {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hsym : P.map (fun ω => -Z ω) = P.map Z) :
    IsStrictlyStationary P (fun (t : ℕ) ω => (-1) ^ t * Z ω) := by
  intro t J
  have hg : ∀ s : ℕ, Measurable fun z : ℝ => fun j : J => (-1 : ℝ) ^ (s + (j : ℕ)) * z :=
    fun s => measurable_pi_iff.2 fun j => measurable_const.mul measurable_id
  have e1 : (fun ω (j : J) => (-1 : ℝ) ^ (t + (j : ℕ)) * Z ω) =
      (fun z : ℝ => fun j : J => (-1 : ℝ) ^ (t + (j : ℕ)) * z) ∘ Z := rfl
  have e0 : (fun ω (j : J) => (-1 : ℝ) ^ ((j : ℕ)) * Z ω) =
      (fun z : ℝ => fun j : J => (-1 : ℝ) ^ (0 + (j : ℕ)) * z) ∘ Z := by
    funext ω j
    simp
  rw [e1, e0, ← Measure.map_map (hg t) hZ, ← Measure.map_map (hg 0) hZ]
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · congr 1
    funext z j
    rw [pow_add, hk, ← two_mul, pow_mul]
    simp
  · conv_lhs => rw [← hsym]
    rw [Measure.map_map (hg t) (show Measurable fun ω => -Z ω from hZ.neg),
      Measure.map_map (hg 0) hZ]
    congr 1
    funext ω j
    simp only [Function.comp_apply, zero_add]
    rw [pow_add, hk, pow_succ, pow_mul]
    simp

/-- Hansen, Example 14.4 (p. 449): `Y_t = t` is not stationary. -/
theorem stat_not_id (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsStrictlyStationary P (fun (t : ℕ) (_ : Ω) => (t : ℝ)) := by
  intro h
  have h1 := (stat_identDistrib (fun _ => measurable_const) h 1).map_eq
  simp only [Measure.map_const, measure_univ, one_smul, Nat.cast_one, Nat.cast_zero] at h1
  have := congrArg (fun μ : Measure ℝ => μ {1}) h1
  simp [Measure.dirac_apply'] at this

/-- Hansen, Example 14.5 (p. 449): `Y_t = (−1)^t` is not stationary. -/
theorem stat_not_neg_one_pow (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsStrictlyStationary P (fun (t : ℕ) (_ : Ω) => ((-1 : ℝ) ^ t)) := by
  intro h
  have h1 := (stat_identDistrib (fun _ => measurable_const) h 1).map_eq
  simp only [Measure.map_const, measure_univ, one_smul, pow_one, pow_zero] at h1
  have := congrArg (fun μ : Measure ℝ => μ {1}) h1
  norm_num [Measure.dirac_apply'] at this

/-- Hansen, Example 14.6 (p. 449): `Y_t = cos(θt)` is not stationary, provided `cos θ ≠ 1`. -/
theorem stat_not_cos (P : Measure Ω) [IsProbabilityMeasure P] {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    ¬ IsStrictlyStationary P (fun (t : ℕ) (_ : Ω) => Real.cos (θ * t)) := by
  intro h
  have h1 := (stat_identDistrib (fun _ => measurable_const) h 1).map_eq
  simp only [Measure.map_const, measure_univ, one_smul, Nat.cast_one, Nat.cast_zero, mul_one,
    mul_zero, Real.cos_zero] at h1
  have := congrArg (fun μ : Measure ℝ => μ {1}) h1
  simp [Measure.dirac_apply', Set.indicator, hθ] at this

/-- Correction to Hansen, Example 14.6 (p. 449): for `θ = 2πk` the series `cos(θt) = 1` is
constant and hence stationary, so the example needs `cos θ ≠ 1`. -/
theorem stat_cos_two_pi_mul (P : Measure Ω) (k : ℤ) :
    IsStrictlyStationary P (fun (t : ℕ) (_ : Ω) => Real.cos (2 * Real.pi * k * t)) := by
  have h : ∀ t : ℕ, Real.cos (2 * Real.pi * k * t) = 1 := by
    intro t
    have : 2 * Real.pi * (k : ℝ) * (t : ℝ) = ((k * t : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [this, Real.cos_int_mul_two_pi]
  simp only [h]
  exact stat_const P (fun _ => (1 : ℝ))

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Covariance-stationary processes (Hayashi §2.2, pp. 99–101; Hansen §14.4, pp. 448–449)

Second-moment versions of stationarity, for scalar processes `X : T → Ω → ℝ` and vector
processes `X : T → Ω → ℝ^ι` (`EuclideanSpace ℝ ι`, the convention of F4). Covariances are
Mathlib's `cov[X, Y; P] = E[(X − EX)(Y − EY)]`; the cross-covariance matrix of two random vectors
is `crossCov P Y Z = E[(Y − EY)(Z − EZ)']`, entry by entry.

* `IsCovStationary` (scalar) and `IsCovStationaryVec` (vector): Hayashi's weak (covariance)
  stationarity (p. 99) and Hansen's **Definition 14.1** (p. 448): finite second moments, constant
  mean, and `Cov(X_{t+j}, X_t)` independent of `t`.
* `autocov`, `autocovMat`, `autocorr`: the `j`-th order autocovariance `γ_j`, `Γ_j` and
  autocorrelation `ρ_j` (Hayashi p. 100, (2.2.3); Hansen p. 448).
* `covstat_of_stationary`, `covstat_vec_of_stationary`: a strictly stationary process with finite
  second moments is covariance stationary (Hayashi p. 99; Hansen p. 449), from
  `covstat_covariance_comp` (covariances of functions of a stationary process are
  shift invariant).
* `eq_2_2_1` (Hayashi (2.2.1) and Review Question 2.2.1, Hansen p. 448): `Γ_{−j} = Γ_j'` for
  `ℤ`-indexed processes, and `covstat_crossCov_lead` (`Cov(X_t, X_{t+j}) = Γ_j'`) for `ℕ`;
  `eq_2_2_2` (`γ_{−j} = γ_j`), `covstat_autocorr_neg` (`ρ(−k) = ρ(k)`, Hansen p. 448),
  `covstat_autocorr_zero` (`ρ_0 = 1`), and the band (Toeplitz) form of the autocovariance matrix
  of `(z_i, …, z_{i+n−1})` (`covstat_toeplitz`, Hayashi p. 100).
* `IsWhiteNoise`: Hayashi's white noise (p. 101) and Hansen's **Definition 14.6** (p. 474);
  `covstat_whiteNoise_of_iid`: an i.i.d. sequence with mean zero and finite variance is
  (independent) white noise; `covstat_const_autocov`: the constant series of Example 2.2 has
  `γ_j = γ_0`.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {T : Type*}
variable {ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- Hayashi, §2.2, p. 99, and Hansen, **Definition 14.1** (p. 448), scalar case: `X` is
covariance (weakly) stationary if every `X_t` has a finite second moment, `E X_t` does not
depend on `t`, and `Cov(X_{t+j}, X_t)` depends only on `j`. -/
def IsCovStationary [AddZeroClass T] (P : Measure Ω) (X : T → Ω → ℝ) : Prop :=
  (∀ t, MemLp (X t) 2 P) ∧ (∀ t, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    ∀ t j, cov[X (t + j), X t; P] = cov[X j, X 0; P]

/-- Hayashi, (2.2.2) and p. 100: the `j`-th order autocovariance `γ_j = Cov(z_{i+j}, z_i)` of a
scalar process (Hansen's `γ(k)`, p. 448). -/
noncomputable def autocov [Zero T] (P : Measure Ω) (X : T → Ω → ℝ) (j : T) : ℝ :=
  cov[X j, X 0; P]

/-- Hayashi, (2.2.3), p. 100, and Hansen p. 448: the `j`-th order autocorrelation coefficient
`ρ_j = γ_j / γ_0`. -/
noncomputable def autocorr [Zero T] (P : Measure Ω) (X : T → Ω → ℝ) (j : T) : ℝ :=
  autocov P X j / autocov P X 0

/-- The cross-covariance matrix `Cov(Y, Z) = E[(Y − EY)(Z − EZ)']` of two random vectors in
`ℝ^ι`, entry by entry (Hayashi p. 100, Hansen p. 448). For `Z = Y` it is F4's `covMat`. -/
noncomputable def crossCov (P : Measure Ω) (Y Z : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => cov[fun ω => Y ω a, fun ω => Z ω b; P]

/-- Hayashi, §2.2, p. 99, and Hansen, **Definition 14.1** (p. 448): a vector process is
covariance stationary if `E‖X_t‖² < ∞`, `E X_t` is constant and the autocovariance matrices
`Cov(X_{t+j}, X_t)` depend only on `j`. -/
def IsCovStationaryVec [AddZeroClass T] (P : Measure Ω) (X : T → Ω → EuclideanSpace ℝ ι) :
    Prop :=
  (∀ t, MemLp (X t) 2 P) ∧ (∀ t, ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    ∀ t j, crossCov P (X (t + j)) (X t) = crossCov P (X j) (X 0)

/-- Hayashi, p. 100: the `j`-th order autocovariance matrix `Γ_j = Cov(z_{i+j}, z_i)`
(Hansen's `Γ(k)`, p. 448). -/
noncomputable def autocovMat [Zero T] (P : Measure Ω) (X : T → Ω → EuclideanSpace ℝ ι) (j : T) :
    Matrix ι ι ℝ :=
  crossCov P (X j) (X 0)

/-- Hayashi, p. 101, and Hansen, **Definition 14.6** (p. 474): a covariance-stationary process
is white noise if `E X_t = 0` and `Cov(X_{t+j}, X_t) = 0` for `j ≠ 0`. -/
def IsWhiteNoise [AddZeroClass T] (P : Measure Ω) (X : T → Ω → ℝ) : Prop :=
  IsCovStationary P X ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ ∀ j, j ≠ 0 → autocov P X j = 0

/-! ### Basic facts -/

omit [Fintype ι] in
/-- The cross-covariance matrix is transposed when the two vectors are swapped. -/
theorem covstat_crossCov_swap (P : Measure Ω) (Y Z : Ω → EuclideanSpace ℝ ι) :
    crossCov P Z Y = (crossCov P Y Z).transpose := by
  ext a b
  simp only [crossCov, Matrix.transpose_apply, Matrix.of_apply]
  exact covariance_comm _ _

/-- Under covariance stationarity `Cov(X_{t+j}, X_t) = Γ_j` for every `t`. -/
theorem covstat_crossCov_eq [AddZeroClass T] {P : Measure Ω}
    {X : T → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X) (t j : T) :
    crossCov P (X (t + j)) (X t) = autocovMat P X j :=
  h.2.2 t j

/-- Hayashi, (2.2.1), p. 100, and **Review Question 2.2.1** (p. 108); Hansen p. 448
("by symmetry `Γ(−k) = Γ(k)'`"): for a covariance-stationary `ℤ`-indexed vector process,
`Γ_{−j} = Γ_j'`. -/
theorem eq_2_2_1 {P : Measure Ω} {X : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P X) (j : ℤ) :
    autocovMat P X (-j) = (autocovMat P X j).transpose := by
  have h1 := h.2.2 (-j) j
  rw [neg_add_cancel] at h1
  rw [autocovMat, covstat_crossCov_swap, h1]
  rfl

/-- Hayashi, Review Question 2.2.1 (p. 108), for `ℕ`-indexed processes: the lead
autocovariance is the transpose, `Cov(z_i, z_{i+j}) = Γ_j'`. -/
theorem covstat_crossCov_lead {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P X) (t j : ℕ) :
    crossCov P (X t) (X (t + j)) = (autocovMat P X j).transpose := by
  rw [covstat_crossCov_swap, h.2.2 t j]
  rfl

/-- Hayashi, (2.2.2), p. 100: for a scalar covariance-stationary `ℤ`-indexed process,
`γ_{−j} = γ_j`. -/
theorem eq_2_2_2 {P : Measure Ω} {X : ℤ → Ω → ℝ} (h : IsCovStationary P X) (j : ℤ) :
    autocov P X (-j) = autocov P X j := by
  have h1 := h.2.2 (-j) j
  rw [neg_add_cancel] at h1
  rw [autocov, covariance_comm, h1]
  rfl

/-- Hansen, p. 448: the autocorrelations are symmetric, `ρ(−k) = ρ(k)`. -/
theorem covstat_autocorr_neg {P : Measure Ω} {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (j : ℤ) : autocorr P X (-j) = autocorr P X j := by
  rw [autocorr, autocorr, eq_2_2_2 h]

/-- Hayashi, p. 100: `ρ_0 = 1` (when `γ_0 = Var(z_i) ≠ 0`). -/
theorem covstat_autocorr_zero [Zero T] {P : Measure Ω} {X : T → Ω → ℝ}
    (h0 : autocov P X 0 ≠ 0) : autocorr P X 0 = 1 :=
  div_self h0

/-- Hayashi, p. 100: the autocovariance matrix of `(z_i, z_{i+1}, …, z_{i+n−1})` is the band
(Toeplitz) matrix with `(k, l)` entry `γ_{|k−l|}`, the same for every `i`. -/
theorem covstat_toeplitz {P : Measure Ω} {X : ℕ → Ω → ℝ} (h : IsCovStationary P X)
    (i n : ℕ) :
    (Matrix.of fun k l : Fin n => cov[X (i + k), X (i + l); P]) =
      Matrix.of fun k l : Fin n => autocov P X (Int.natAbs ((k : ℤ) - l)) := by
  ext k l
  simp only [Matrix.of_apply]
  rcases le_total (l : ℕ) (k : ℕ) with hlk | hkl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlk
    have habs : Int.natAbs ((k : ℤ) - l) = d := by omega
    rw [habs, hd, ← add_assoc]
    exact h.2.2 (i + l) d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkl
    have habs : Int.natAbs ((k : ℤ) - l) = d := by omega
    rw [habs, hd, ← add_assoc, covariance_comm]
    exact h.2.2 (i + k) d

/-! ### Strict stationarity and finite variance imply covariance stationarity -/

/-- Covariances of functions of a strictly stationary process are shift invariant:
`Cov(f(X_{t+j}), g(X_t)) = Cov(f(X_j), g(X_0))`. -/
theorem covstat_covariance_comp [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (t j : T)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[fun ω => f (X (t + j) ω), fun ω => g (X t ω); P] =
      cov[fun ω => f (X j ω), fun ω => g (X 0 ω); P] := by
  have h := stat_map_pair hX hst t j 0
  rw [add_zero] at h
  have hp : ∀ s s', AEMeasurable (fun ω => (X s ω, X s' ω)) P := fun s s' =>
    ((hX s).prodMk (hX s')).aemeasurable
  have hF : ∀ μ : Measure (E × E), AEStronglyMeasurable (fun p : E × E => f p.1) μ :=
    fun μ => (hf.comp measurable_fst).aestronglyMeasurable
  have hG : ∀ μ : Measure (E × E), AEStronglyMeasurable (fun p : E × E => g p.2) μ :=
    fun μ => (hg.comp measurable_snd).aestronglyMeasurable
  calc cov[fun ω => f (X (t + j) ω), fun ω => g (X t ω); P]
      = cov[fun p : E × E => f p.1, fun p => g p.2;
          P.map (fun ω => (X (t + j) ω, X t ω))] :=
        (covariance_map_fun (hF _) (hG _) (hp _ _)).symm
    _ = cov[fun p : E × E => f p.1, fun p => g p.2; P.map (fun ω => (X j ω, X 0 ω))] := by
        rw [h]
    _ = cov[fun ω => f (X j ω), fun ω => g (X 0 ω); P] :=
        covariance_map_fun (hF _) (hG _) (hp _ _)

/-- Hayashi, p. 99, and Hansen, p. 449: a strictly stationary scalar process with finite second
moments is covariance stationary. -/
theorem covstat_of_stationary [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (hL : MemLp (X 0) 2 P) : IsCovStationary P X := by
  refine ⟨fun t => (stat_identDistrib hX hst t).memLp_iff.2 hL,
    fun t => (stat_identDistrib hX hst t).integral_eq, fun t j => ?_⟩
  exact covstat_covariance_comp hX hst t j measurable_id measurable_id

omit [Fintype ι] in
/-- Coordinates of a vector in `ℝ^ι` are measurable. -/
theorem covstat_measurable_coord [Finite ι] (a : ι) :
    Measurable fun y : EuclideanSpace ℝ ι => y a := by
  have := Fintype.ofFinite ι
  exact (measurable_pi_apply a).comp (PiLp.continuous_ofLp 2 _).measurable

/-- Hayashi, p. 99, and Hansen, p. 449: a strictly stationary vector process with
`E‖X_t‖² < ∞` is covariance stationary. -/
theorem covstat_vec_of_stationary [AddZeroClass T] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (hL : MemLp (X 0) 2 P) : IsCovStationaryVec P X := by
  refine ⟨fun t => (stat_identDistrib hX hst t).memLp_iff.2 hL,
    fun t => (stat_identDistrib hX hst t).integral_eq, fun t j => ?_⟩
  ext a b
  exact covstat_covariance_comp hX hst t j (covstat_measurable_coord a)
    (covstat_measurable_coord b)

/-! ### White noise -/

/-- Hayashi, p. 101 ("independent white noise"), and Hansen p. 474: an i.i.d. sequence with mean
zero and finite variance is white noise. -/
theorem covstat_whiteNoise_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) : IsWhiteNoise P X := by
  have hst := stat_randomSample hX
  have hcs := covstat_of_stationary hX.measurable hst hL
  refine ⟨hcs, fun t => (hcs.2.1 t).trans h0, fun j hj => ?_⟩
  exact (hX.indep.indepFun hj).covariance_eq_zero (hcs.1 j) (hcs.1 0)

/-- Hayashi, Example 2.2 (p. 99, p. 100): for the constant series `z_i = z₁`, `γ_j = γ_0`. -/
theorem covstat_const_autocov [Zero T] (P : Measure Ω) (Z : Ω → ℝ) (j : T) :
    autocov P (fun _ : T => Z) j = autocov P (fun _ : T => Z) 0 := rfl

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Ergodic processes (Hayashi §2.2, pp. 101–102; Hansen §14.7, pp. 451–452)

* `IsErgodicProc`: Hansen's definition (p. 452): every invariant event `{(X_t)_t ∈ A}`
  (`A` unaffected by every time shift) has probability `0` or `1`.
* For `ℕ`-indexed stationary processes this is Miao's Definition 4.2.3
  (`erg_iff_isErgodicProcess`), it suffices to test invariance under the one-step shift
  (`erg_iff_shift_one`), and it says that the measure-preserving shift on path space is
  ergodic in Mathlib's sense (`erg_iff_ergodic`).
* **Hayashi's definition** (p. 101) asks that `|E[f(z_i, …, z_{i+k}) g(z_{i+n}, …, z_{i+n+l})]|`
  tend to `|E f| |E g|` for all bounded `f, g` (`IsHayashiErgodic`). It implies ergodicity
  (`erg_of_isHayashiErgodic`), but it is strictly stronger: it is a mixing condition, and an
  ergodic stationary process of period two violates it (`erg_hayashi_strictly_stronger`). The
  Ergodic Theorem and the MDS CLT need only ergodicity.
* **Functions of ergodic stationary processes** (Hansen **Theorem 14.5**, p. 451; Hayashi p. 102):
  `erg_factor` (any shift-commuting measurable map of paths), `theorem_14_5`
  (`X_t = φ(Y_t, Y_{t−1}, …)`, `ℤ`-indexed), `erg_comp` (`f(z_i)`), `erg_comp_future`
  (`φ(z_t, z_{t+1}, …)`), `erg_comp_window` (`g(z_t, …, z_{t+k})`).
* `erg_restrict`, `stat_restrict`: the `ℕ`-part `(Y_0, Y_1, …)` of a stationary (ergodic)
  `ℤ`-indexed process is stationary (ergodic).
* **Theorem 14.4** (`theorem_14_4`, Hansen p. 451) and Hayashi p. 102: an i.i.d. sequence is
  strictly stationary and ergodic (Kolmogorov's 0-1 law); `erg_randomSample`: F4's
  `RandomSample` is ergodic stationary.
* Hansen p. 452: a constant series `Y_t = Z` with a non-degenerate `Z` is not ergodic
  (`erg_not_const`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal symmDiff

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
variable {T : Type*}

/-- Hansen, §14.7, p. 452: a process is ergodic if every invariant event is trivial: for every
measurable `A ⊆ E^T` with `tshift t ⁻¹' A = A` for all `t`, `P{(X_t)_t ∈ A} ∈ {0, 1}`. -/
def IsErgodicProc [Add T] (P : Measure Ω) (X : T → Ω → E) : Prop :=
  ∀ A : Set (T → E), MeasurableSet A → (∀ t, tshift t ⁻¹' A = A) →
    P (procPath X ⁻¹' A) = 0 ∨ P (procPath X ⁻¹' A) = 1

/-! ### `ℕ`-indexed processes: the links to Miao and Mathlib -/

omit [MeasurableSpace E] in
/-- On `ℕ`, invariance under the one-step shift gives invariance under every shift. -/
theorem erg_preimage_tshift_of_one {A : Set (ℕ → E)} (hA : tshift 1 ⁻¹' A = A) (t : ℕ) :
    tshift t ⁻¹' A = A := by
  induction t with
  | zero =>
    ext x
    rw [Set.mem_preimage, show tshift (0 : ℕ) x = x from funext fun s => by simp]
  | succ t ih =>
    have e : tshift (E := E) (t + 1) = tshift t ∘ tshift 1 := by
      funext x s
      simp only [tshift_apply, Function.comp_apply]
      congr 1
      ring
    rw [e, Set.preimage_comp, ih, hA]

/-- For `ℕ`-indexed processes it suffices to test events invariant under the one-step
shift. -/
theorem erg_iff_shift_one {P : Measure Ω} {X : ℕ → Ω → E} :
    IsErgodicProc P X ↔ ∀ A : Set (ℕ → E), MeasurableSet A → tshift 1 ⁻¹' A = A →
      P (procPath X ⁻¹' A) = 0 ∨ P (procPath X ⁻¹' A) = 1 :=
  ⟨fun h A hA hinv => h A hA (erg_preimage_tshift_of_one hinv),
    fun h A hA hinv => h A hA (hinv 1)⟩

/-- Hansen's definition of ergodicity (p. 452) agrees, for a stationary `ℕ`-indexed process,
with Miao's Definition 4.2.3 (`IsErgodicProcess`, shift-invariant sets in the sense `θA ⊆ A`). -/
theorem erg_iff_isErgodicProcess {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) :
    IsErgodicProc P X ↔ Miao.ErgodicTheory.IsErgodicProcess P X := by
  rw [erg_iff_shift_one]
  have h : Miao.ErgodicTheory.IsErgodicProcess P X ↔ ∀ A : Set (ℕ → E), MeasurableSet A →
      Miao.ErgodicTheory.shift 1 ⁻¹' A = A →
        P (Miao.ErgodicTheory.pathOf X ⁻¹' A) = 0 ∨ P (Miao.ErgodicTheory.pathOf X ⁻¹' A) = 1 :=
    (Miao.ErgodicTheory.theorem_4_2_2 hX
      ((isStrictlyStationary_iff_isStationary hX).1 hst)).out 1 2
  exact h.symm

/-- A stationary `ℕ`-indexed process is ergodic iff the measure-preserving shift on its path
space `(E^ℕ, procLaw P X)` is ergodic in Mathlib's sense (`Ergodic`). -/
theorem erg_iff_ergodic {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) :
    IsErgodicProc P X ↔ Ergodic (tshift 1) (procLaw P X) := by
  have := isProbabilityMeasure_procLaw (P := P) X
  have := Miao.ErgodicTheory.isProbabilityMeasure_pathLaw P (X := X)
  rw [erg_iff_isErgodicProcess hX hst, Miao.ErgodicTheory.isErgodicProcess_iff_isErgodic hX
    ((isStrictlyStationary_iff_isStationary hX).1 hst)]
  exact Miao.ErgodicTheory.isErgodic_iff_ergodic (measurePreserving_tshift hX hst 1)

/-! ### Functions of ergodic processes (Hansen Theorem 14.5) -/

/-- Hansen, **Theorem 14.5** (p. 451), general form (proof p. 500): if `X` is ergodic and
`Y = Φ(X)` for a measurable shift-commuting map `Φ` of paths, `Y` is ergodic. -/
theorem erg_factor [Add T] {P : Measure Ω} {X : T → Ω → E} (herg : IsErgodicProc P X)
    {Φ : (T → E) → T → F} (hΦ : Measurable Φ) (hcomm : ∀ t, Φ ∘ tshift t = tshift t ∘ Φ)
    {Y : T → Ω → F} (hY : ∀ t ω, Y t ω = Φ (procPath X ω) t) : IsErgodicProc P Y := by
  intro A hA hinv
  have hpath : procPath Y = Φ ∘ procPath X := by
    funext ω t
    exact hY t ω
  have hB : ∀ t, tshift t ⁻¹' (Φ ⁻¹' A) = Φ ⁻¹' A := by
    intro t
    rw [← Set.preimage_comp, hcomm t, Set.preimage_comp, hinv t]
  have h := herg (Φ ⁻¹' A) (hΦ hA) hB
  rwa [hpath, Set.preimage_comp]

/-- Hansen, **Theorem 14.5** (p. 451): if `Y_t` (`t ∈ ℤ`) is strictly stationary and ergodic
and `X_t = φ(Y_t, Y_{t−1}, Y_{t−2}, …)` for a measurable `φ`, then `X_t` is strictly stationary
and ergodic. -/
theorem theorem_14_5 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y)
    (herg : IsErgodicProc P Y) {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    IsStrictlyStationary P (fun t ω => φ (pastPath (procPath Y ω) t)) ∧
      IsErgodicProc P (fun t ω => φ (pastPath (procPath Y ω) t)) := by
  refine ⟨theorem_14_2 hY hst hφ, erg_factor herg (Φ := fun y t => φ (pastPath y t))
    (measurable_pi_iff.2 fun t => hφ.comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply (t - j))) (fun t => ?_)
    (fun _ _ => rfl)⟩
  funext y s
  simp only [Function.comp_apply, tshift_apply]
  congr 1
  funext j
  simp only [pastPath, tshift_apply]
  congr 1
  ring

/-- Hayashi, p. 102: "for any (measurable) function `f(·)`, `{f(z_i)}` is ergodic stationary
whenever `{z_i}` is" (the ergodicity half; stationarity is `stat_comp`). -/
theorem erg_comp [Add T] {P : Measure Ω} {X : T → Ω → E} (herg : IsErgodicProc P X)
    {f : E → F} (hf : Measurable f) : IsErgodicProc P (fun t ω => f (X t ω)) :=
  erg_factor herg (Φ := fun x t => f (x t))
    (measurable_pi_iff.2 fun t => hf.comp (measurable_pi_apply t)) (fun _ => rfl)
    (fun _ _ => rfl)

/-- Hansen, Theorem 14.5 (p. 451) for `ℕ`-indexed processes: `φ(X_t, X_{t+1}, …)` of an ergodic
process is ergodic. -/
theorem erg_comp_future {P : Measure Ω} {X : ℕ → Ω → E} (herg : IsErgodicProc P X)
    {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    IsErgodicProc P (fun t ω => φ (tshift t (procPath X ω))) := by
  refine erg_factor herg (Φ := fun x t => φ (tshift t x))
    (measurable_pi_iff.2 fun t => hφ.comp (measurable_tshift t)) (fun t => ?_)
    (fun _ _ => rfl)
  funext x s
  simp only [Function.comp_apply, tshift_apply]
  congr 1
  funext r
  simp only [tshift_apply, add_assoc]

/-- Hayashi, p. 102, Hansen, Theorem 14.5: `g(X_t, X_{t+1}, …, X_{t+k})` (Miao's `window`) of
an ergodic stationary `ℕ`-indexed process is ergodic stationary. -/
theorem erg_comp_window {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (k : ℕ) {g : (Fin (k + 1) → E) → F} (hg : Measurable g) :
    IsStrictlyStationary P (fun t ω => g (Miao.ErgodicTheory.window X t k ω)) ∧
      IsErgodicProc P (fun t ω => g (Miao.ErgodicTheory.window X t k ω)) := by
  have hφ : Measurable fun x : ℕ → E => g (Miao.ErgodicTheory.pathWindow k x) :=
    hg.comp (Miao.ErgodicTheory.measurable_pathWindow k)
  exact ⟨stat_comp_future hX hst hφ, erg_comp_future herg hφ⟩

/-! ### From `ℤ` to `ℕ` -/

omit [MeasurableSpace E] in
/-- On `ℤ`, invariance under the one-step shift gives invariance under every shift. -/
theorem erg_preimage_tshift_int {A : Set (ℤ → E)} (hA : tshift 1 ⁻¹' A = A) (t : ℤ) :
    tshift t ⁻¹' A = A := by
  have hcomp : ∀ a b : ℤ, tshift (E := E) (a + b) = tshift b ∘ tshift a := by
    intro a b
    funext x s
    simp only [tshift_apply, Function.comp_apply]
    congr 1
    ring
  have hnat : ∀ n : ℕ, tshift (n : ℤ) ⁻¹' A = A := by
    intro n
    induction n with
    | zero =>
      ext x
      rw [Set.mem_preimage, show tshift ((0 : ℕ) : ℤ) x = x from funext fun s => by simp]
    | succ n ih =>
      rw [Nat.cast_succ, hcomp, Set.preimage_comp, hA, ih]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · exact hnat n
  · have hid : tshift (E := E) (n : ℤ) ∘ tshift (-(n : ℤ)) = id := by
      rw [← hcomp, neg_add_cancel]
      funext x s
      simp
    calc tshift (-(n : ℤ)) ⁻¹' A = tshift (-(n : ℤ)) ⁻¹' (tshift (n : ℤ) ⁻¹' A) := by
          rw [hnat n]
      _ = A := by rw [← Set.preimage_comp, hid, Set.preimage_id]

omit [MeasurableSpace E] in
/-- The restriction of a `ℤ`-indexed path to `ℕ` commutes with the shifts by natural numbers. -/
theorem erg_restrict_comm (t : ℕ) :
    (fun (y : ℤ → E) (n : ℕ) => y n) ∘ tshift (t : ℤ) =
      tshift t ∘ fun (y : ℤ → E) (n : ℕ) => y n := by
  funext y n
  simp

/-- The `ℕ`-part `(Y_0, Y_1, …)` of a strictly stationary `ℤ`-indexed process is strictly
stationary. -/
theorem stat_restrict {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) :
    IsStrictlyStationary P (fun (n : ℕ) => Y n) := by
  have hr : Measurable fun (y : ℤ → E) (n : ℕ) => y n :=
    measurable_pi_iff.2 fun n => measurable_pi_apply (n : ℤ)
  rw [isStrictlyStationary_iff_map_tshift (X := fun (n : ℕ) => Y n) (fun n => hY n)]
  intro t
  have hlaw : procLaw P (fun (n : ℕ) => Y n) =
      (procLaw P Y).map fun (y : ℤ → E) (n : ℕ) => y n := by
    rw [procLaw, procLaw, Measure.map_map hr (measurable_procPath hY)]
    rfl
  rw [hlaw, Measure.map_map (measurable_tshift t) hr, ← erg_restrict_comm,
    ← Measure.map_map hr (measurable_tshift _),
    (isStrictlyStationary_iff_map_tshift hY).1 hst]

/-- The `ℕ`-part `(Y_0, Y_1, …)` of an ergodic `ℤ`-indexed process is ergodic. -/
theorem erg_restrict {P : Measure Ω} {Y : ℤ → Ω → E} (herg : IsErgodicProc P Y) :
    IsErgodicProc P (fun (n : ℕ) => Y n) := by
  intro A hA hinv
  have hrm : Measurable fun (y : ℤ → E) (n : ℕ) => y n :=
    measurable_pi_iff.2 fun n => measurable_pi_apply (n : ℤ)
  have hc := erg_restrict_comm (E := E) 1
  rw [Nat.cast_one] at hc
  have h1 : tshift (1 : ℤ) ⁻¹' ((fun (y : ℤ → E) (n : ℕ) => y n) ⁻¹' A) =
      (fun (y : ℤ → E) (n : ℕ) => y n) ⁻¹' A := by
    rw [← Set.preimage_comp, hc, Set.preimage_comp, hinv 1]
  exact herg _ (hrm hA) (erg_preimage_tshift_int h1)

/-! ### i.i.d. sequences are ergodic (Hansen Theorem 14.4) -/

/-- Hansen, **Theorem 14.4** (p. 451), and Hayashi, p. 102 ("the simplest example of ergodic
stationary processes is independent white noise"): an i.i.d. sequence is strictly stationary and
ergodic. Ergodicity is Kolmogorov's 0-1 law: an invariant event `{(X_t)_t ∈ A}` equals
`{(X_{n+t})_t ∈ A}` for every `n`, so it lies in the tail σ-algebra. -/
theorem theorem_14_4 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P)
    (hid : ∀ t, IdentDistrib (X t) (X 0) P P) :
    IsStrictlyStationary P X ∧ IsErgodicProc P X := by
  refine ⟨theorem_14_1 hX hind hid, fun A hA hinv => ?_⟩
  set s : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (X n) ‹_› with hs
  have h_le : ∀ n, s n ≤ ‹MeasurableSpace Ω› := fun n => (hX n).comap_le
  have h_indep : iIndep s P := (iIndepFun_iff_iIndep _ X P).1 hind
  refine measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep ?_
  rw [limsup_eq_iInf_iSup_of_nat]
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  have hmeas : Measurable[⨆ i ≥ n, s i] (fun ω => tshift n (procPath X ω)) := by
    refine (@measurable_pi_iff Ω ℕ (fun _ => E) (⨆ i ≥ n, s i) _ _).2 fun i => ?_
    refine (comap_measurable (X (n + i))).mono ?_ le_rfl
    exact le_iSup₂ (f := fun j (_ : j ≥ n) => s j) (n + i) (Nat.le_add_right n i)
  have heq : procPath X ⁻¹' A = (fun ω => tshift n (procPath X ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_preimage]
    rw [← Set.mem_preimage (f := tshift n), erg_preimage_tshift_of_one (hinv 1) n]
  rw [heq]
  exact hmeas hA

/-- Hansen, Theorem 14.4 (p. 451): a random sample (F4's `RandomSample`) is strictly stationary
and ergodic. -/
theorem erg_randomSample {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : Econometrics.Asymptotics.RandomSample P X) :
    IsStrictlyStationary P X ∧ IsErgodicProc P X :=
  theorem_14_4 hX.measurable hX.indep hX.identDistrib

/-! ### A non-ergodic stationary process -/

/-- Hansen, §14.7, p. 452 (and Hayashi's Example 2.2, the constant series): `Y_t = Z` for all
`t ∈ ℤ` is stationary but not ergodic when `Z` is not degenerate: the event
`{Y_t ∈ B for all t}` (Hansen: `{max_t Y_t ≤ 0}`) is invariant and has probability
`P(Z ∈ B) ∉ {0, 1}`. -/
theorem erg_not_const {P : Measure Ω} {Z : Ω → E} {B : Set E}
    (hB : MeasurableSet B) (h0 : P (Z ⁻¹' B) ≠ 0) (h1 : P (Z ⁻¹' B) ≠ 1) :
    IsStrictlyStationary P (fun _ : ℤ => Z) ∧ ¬ IsErgodicProc P (fun _ : ℤ => Z) := by
  refine ⟨stat_const P Z, fun herg => ?_⟩
  set A : Set (ℤ → E) := {y | ∀ t, y t ∈ B} with hAdef
  have hA : MeasurableSet A := by
    rw [hAdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun t => measurable_pi_apply t hB
  have hinv : ∀ t, tshift t ⁻¹' A = A := by
    intro t
    ext y
    simp only [hAdef, Set.mem_preimage, Set.mem_ofPred_eq, tshift_apply]
    constructor
    · intro h s
      have := h (s - t)
      rwa [add_sub_cancel] at this
    · intro h s
      exact h (t + s)
  have hpre : procPath (fun _ : ℤ => Z) ⁻¹' A = Z ⁻¹' B := by
    ext ω
    simp [hAdef]
  have h := herg A hA hinv
  rw [hpre] at h
  rcases h with h | h
  · exact h0 h
  · exact h1 h

/-! ### Hayashi's definition of ergodicity -/

/-- Hayashi, §2.2, p. 101: Hayashi calls a stationary process ergodic if for all bounded
(measurable) `f : E^{k+1} → ℝ` and `g : E^{l+1} → ℝ`,
`lim_n |E[f(z_i, …, z_{i+k}) g(z_{i+n}, …, z_{i+n+l})]| = |E f(z_i, …, z_{i+k})| |E g(…)|`
("asymptotic independence"). For a stationary process `E g(z_{i+n}, …)` does not depend on `n`,
so the right side is written with the window at `i`. This is a mixing condition; see
`erg_of_isHayashiErgodic` and `erg_hayashi_strictly_stronger`. -/
def IsHayashiErgodic (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ (k l : ℕ) (f : (Fin (k + 1) → E) → ℝ) (g : (Fin (l + 1) → E) → ℝ),
    Measurable f → Measurable g → (∃ C, ∀ y, |f y| ≤ C) → (∃ C, ∀ y, |g y| ≤ C) → ∀ i : ℕ,
    Tendsto (fun n : ℕ => |∫ ω, f (Miao.ErgodicTheory.window X i k ω) *
        g (Miao.ErgodicTheory.window X (i + n) l ω) ∂P|) atTop
      (𝓝 (|∫ ω, f (Miao.ErgodicTheory.window X i k ω) ∂P| *
        |∫ ω, g (Miao.ErgodicTheory.window X i l ω) ∂P|))

omit [MeasurableSpace E] in
/-- `|μ s − μ t| ≤ μ (s ∆ t)` for a finite measure. -/
theorem erg_abs_measureReal_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s t : Set α) : |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  have h1 : μ.real s ≤ μ.real t + μ.real (s ∆ t) := by
    refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le t (s ∆ t))
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hx, hxt⟩))
  have h2 : μ.real t ≤ μ.real s + μ.real (s ∆ t) := by
    refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le s (s ∆ t))
    by_cases hxs : x ∈ s
    · exact Or.inl hxs
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hx, hxs⟩))
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

omit [MeasurableSpace E] in
/-- For an invariant `A` (`θ⁻¹A = A`) of a measure-preserving `θ` and any measurable `C`:
`|μ A − μ(C ∩ θ⁻¹C)| ≤ 2 μ(A ∆ C)`. -/
theorem erg_abs_sub_inter_preimage_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {θ : α → α} (hθ : MeasurePreserving θ μ μ) {A C : Set α}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hinv : θ ⁻¹' A = A) :
    |μ.real A - μ.real (C ∩ θ ⁻¹' C)| ≤ 2 * μ.real (A ∆ C) := by
  have hAA : μ.real A = μ.real (A ∩ θ ⁻¹' A) := by rw [hinv, Set.inter_self]
  have hsub : (A ∩ θ ⁻¹' A) ∆ (C ∩ θ ⁻¹' C) ⊆ (A ∆ C) ∪ θ ⁻¹' (A ∆ C) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
    tauto
  have hpre : μ.real (θ ⁻¹' (A ∆ C)) = μ.real (A ∆ C) := by
    rw [measureReal_def, measureReal_def,
      hθ.measure_preimage (hA.symmDiff hC).nullMeasurableSet]
  rw [hAA]
  calc |μ.real (A ∩ θ ⁻¹' A) - μ.real (C ∩ θ ⁻¹' C)|
      ≤ μ.real ((A ∩ θ ⁻¹' A) ∆ (C ∩ θ ⁻¹' C)) := erg_abs_measureReal_sub_le μ _ _
    _ ≤ μ.real ((A ∆ C) ∪ θ ⁻¹' (A ∆ C)) := measureReal_mono hsub
    _ ≤ μ.real (A ∆ C) + μ.real (θ ⁻¹' (A ∆ C)) := measureReal_union_le _ _
    _ = 2 * μ.real (A ∆ C) := by rw [hpre]; ring

/-- Hayashi's definition of ergodicity (p. 101) implies ergodicity (Hansen p. 452): approximate
an invariant event `A` on path space by a cylinder `C` depending on `(x_0, …, x_k)`; Hayashi's
condition with `f = g = 1_C` gives `P(C ∩ θ⁻ⁿC) → P(C)²`, while `P(A ∩ θ⁻ⁿA) = P(A)`, so
`P(A) = P(A)²`. -/
theorem erg_of_isHayashiErgodic {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (hH : IsHayashiErgodic P X) : IsErgodicProc P X := by
  intro A hA hinv
  set μ := procLaw P X with hμdef
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_procLaw X
  have hΦ := measurable_procPath hX
  rw [← Measure.map_apply hΦ hA]
  change μ A = 0 ∨ μ A = 1
  set a := μ.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  -- the main estimate: `|a − a²| ≤ 4ε` for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε → |a - a * a| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨C, hCcyl, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _, by
        simp only [Set.singleton_subset_iff]
        exact (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩,
        by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
    have hδ : μ.real (A ∆ C) < ε := by
      rw [symmDiff_comm]
      exact ENNReal.toReal_lt_of_lt_ofReal hCA
    have hCm := MeasurableSet.of_mem_measurableCylinders hCcyl
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hCcyl
    set k := s.sup id with hk
    have hlt : ∀ i : s, (i : ℕ) < k + 1 := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
    set ρ : (Fin (k + 1) → E) → s → E := fun y i => y ⟨i, hlt i⟩ with hρ
    have hρm : Measurable ρ := measurable_pi_iff.2 fun i => measurable_pi_apply _
    set f : (Fin (k + 1) → E) → ℝ := (ρ ⁻¹' S).indicator 1 with hf
    have hfm : Measurable f := measurable_one.indicator (hρm hS)
    have hfb : ∃ c, ∀ y, |f y| ≤ c := ⟨1, fun y => by
      simp only [hf, Set.indicator]
      split_ifs <;> norm_num⟩
    -- `f(z_n, …, z_{n+k}) = 1_C(θⁿ z)`
    have hfw : ∀ (n : ℕ) (ω : Ω), f (Miao.ErgodicTheory.window X n k ω) =
        (MeasureTheory.cylinder s S).indicator 1 (tshift n (procPath X ω)) := by
      intro n ω
      have hr : s.restrict (tshift n (procPath X ω)) = ρ (Miao.ErgodicTheory.window X n k ω) :=
        rfl
      by_cases h : ρ (Miao.ErgodicTheory.window X n k ω) ∈ S
      · rw [hf, Set.indicator_of_mem (show _ ∈ ρ ⁻¹' S from h), Set.indicator_of_mem
          (show tshift n (procPath X ω) ∈ MeasureTheory.cylinder s S by
            rw [MeasureTheory.mem_cylinder, hr]
            exact h)]
        rfl
      · rw [hf, Set.indicator_of_notMem (show _ ∉ ρ ⁻¹' S from h), Set.indicator_of_notMem
          (show tshift n (procPath X ω) ∉ MeasureTheory.cylinder s S by
            rw [MeasureTheory.mem_cylinder, hr]
            exact h)]
    have hint : ∀ n : ℕ, ∫ ω, f (Miao.ErgodicTheory.window X 0 k ω) *
        f (Miao.ErgodicTheory.window X (0 + n) k ω) ∂P =
        μ.real (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S) := by
      intro n
      have hD := hCm.inter ((measurable_tshift n) hCm)
      have hfun : (fun ω => f (Miao.ErgodicTheory.window X 0 k ω) *
          f (Miao.ErgodicTheory.window X (0 + n) k ω)) = fun ω =>
          (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S).indicator
            (1 : (ℕ → E) → ℝ) (procPath X ω) := by
        funext ω
        rw [hfw, hfw, zero_add]
        have h0 : tshift 0 (procPath X ω) = procPath X ω := funext fun i => by simp
        rw [h0]
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply]
        split_ifs <;> simp_all
      rw [hfun, ← integral_map hΦ.aemeasurable
        ((measurable_one.indicator hD).aestronglyMeasurable), integral_indicator_one hD]
      rfl
    have hint0 : ∫ ω, f (Miao.ErgodicTheory.window X 0 k ω) ∂P =
        μ.real (MeasureTheory.cylinder s S) := by
      have hfun : (fun ω => f (Miao.ErgodicTheory.window X 0 k ω)) = fun ω =>
          (MeasureTheory.cylinder s S).indicator (1 : (ℕ → E) → ℝ) (procPath X ω) := by
        funext ω
        rw [hfw]
        have h0 : tshift 0 (procPath X ω) = procPath X ω := funext fun i => by simp
        rw [h0]
      rw [hfun, ← integral_map hΦ.aemeasurable
        ((measurable_one.indicator hCm).aestronglyMeasurable), integral_indicator_one hCm]
      rfl
    set c := μ.real (MeasureTheory.cylinder s S) with hc
    have hc0 : 0 ≤ c := measureReal_nonneg
    have hc1 : c ≤ 1 := measureReal_le_one
    have hlim := hH k k f f hfm hfm hfb hfb 0
    simp only [hint, hint0, abs_of_nonneg measureReal_nonneg] at hlim
    rw [abs_of_nonneg hc0] at hlim
    -- `|a − μ(C ∩ θ⁻ⁿC)| ≤ 2δ` for every `n`, hence `|a − c²| ≤ 2δ`
    have hbound : ∀ n : ℕ, |a - μ.real (MeasureTheory.cylinder s S ∩
        tshift n ⁻¹' MeasureTheory.cylinder s S)| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) :=
      fun n => erg_abs_sub_inter_preimage_le (measurePreserving_tshift hX hst n) hA hCm
        (erg_preimage_tshift_of_one (hinv 1) n)
    have hlim' : |a - c * c| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) :=
      le_of_tendsto' ((tendsto_const_nhds.sub hlim).abs) hbound
    have hca : |c - a| ≤ μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [abs_sub_comm, symmDiff_comm]
      have := erg_abs_measureReal_sub_le μ A (MeasureTheory.cylinder s S)
      rwa [symmDiff_comm] at this
    have hsq : |c * c - a * a| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) := by
      have e : c * c - a * a = (c - a) * (c + a) := by ring
      rw [e, abs_mul]
      have : |c + a| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (c - a), abs_nonneg (c + a)]
    calc |a - a * a| = |(a - c * c) + (c * c - a * a)| := by ring_nf
      _ ≤ |a - c * c| + |c * c - a * a| := abs_add_le _ _
      _ ≤ 4 * ε := by linarith
  have haa : a = a * a := by
    by_contra hne
    have hpos : 0 < |a - a * a| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|a - a * a| / 8) (by positivity)
    linarith
  have hμA : μ A ≠ ⊤ := measure_ne_top μ A
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linarith) with h0 | h1
  · left
    exact (measureReal_eq_zero_iff hμA).1 h0
  · right
    have : μ.real A = 1 := by linarith
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at this

/-! ### Ergodic does not imply Hayashi's condition -/

/-- The uniform law on `Bool`. -/
noncomputable def ergCexMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The uniform law on `Bool` is a probability measure. -/
theorem erg_cex_isProbabilityMeasure : IsProbabilityMeasure ergCexMeasure := by
  constructor
  simp only [ergCexMeasure, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Integrals against the uniform law on `Bool`. -/
theorem erg_cex_integral (F : Bool → ℝ) :
    ∫ b, F b ∂ergCexMeasure = (F true + F false) / 2 := by
  rw [ergCexMeasure, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The 2-periodic process `0, 1, 0, 1, …` or `1, 0, 1, 0, …`, each with probability `1/2`. -/
noncomputable def ergCexProc (t : ℕ) (b : Bool) : ℝ := (((t + b.toNat) % 2 : ℕ) : ℝ)

/-- Shifting the periodic process by `t` flips the phase when `t` is odd. -/
theorem erg_cex_shift (t : ℕ) (b : Bool) :
    tshift t (procPath ergCexProc b) =
      procPath ergCexProc (if t % 2 = 0 then b else !b) := by
  funext s
  simp only [tshift_apply, procPath_apply, ergCexProc]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> cases b <;>
    simp only [h, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false,
      one_ne_zero, ↓reduceIte] <;> omega

/-- **Correction to Hayashi p. 101.** Hayashi's "ergodicity" is strictly stronger than
ergodicity: the 2-periodic process (`ergCexProc`, uniform phase) is strictly stationary and
ergodic (Hansen's definition, p. 452), but `E[z_0 z_n]` alternates between `1/2` and `0`, so it
does not converge to `(E z_0)² = 1/4` as Hayashi's condition requires. -/
theorem erg_hayashi_strictly_stronger :
    IsStrictlyStationary ergCexMeasure ergCexProc ∧ IsErgodicProc ergCexMeasure ergCexProc ∧
      ¬ IsHayashiErgodic ergCexMeasure ergCexProc := by
  have hP := erg_cex_isProbabilityMeasure
  have hXm : ∀ t, Measurable (ergCexProc t) := fun t => measurable_of_countable _
  have hflip : ∀ t : ℕ, ergCexMeasure.map (fun b : Bool => if t % 2 = 0 then b else !b) =
      ergCexMeasure := by
    intro t
    split_ifs with h
    · exact Measure.map_id
    · rw [ergCexMeasure, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
        Measure.map_dirac, Measure.map_dirac, Bool.not_true, Bool.not_false, add_comm]
      exact (measurable_of_countable _).aemeasurable
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictlyStationary_iff_map_tshift hXm]
    intro t
    have hcomm : tshift t ∘ procPath ergCexProc =
        procPath ergCexProc ∘ fun b : Bool => if t % 2 = 0 then b else !b := by
      funext b
      exact erg_cex_shift t b
    rw [procLaw, Measure.map_map (measurable_tshift t) (measurable_procPath hXm), hcomm,
      ← Measure.map_map (measurable_procPath hXm) (measurable_of_countable _), hflip t]
  · intro A hA hinv
    have hiff : procPath ergCexProc true ∈ A ↔ procPath ergCexProc false ∈ A := by
      have h1 := erg_cex_shift 1 true
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, Bool.not_true] at h1
      rw [← h1, ← Set.mem_preimage (f := tshift 1), hinv 1]
    by_cases ht : procPath ergCexProc true ∈ A
    · right
      have : procPath ergCexProc ⁻¹' A = Set.univ := by
        ext b
        cases b
        · simpa using hiff.1 ht
        · simpa using ht
      rw [this, measure_univ]
    · left
      have : procPath ergCexProc ⁻¹' A = ∅ := by
        ext b
        cases b
        · simpa using fun h => ht (hiff.2 h)
        · simpa using ht
      rw [this, measure_empty]
  · intro hH
    set f : (Fin 1 → ℝ) → ℝ := fun y => if y 0 = 1 then 1 else 0 with hf
    have hfm : Measurable f := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hfb : ∃ C, ∀ y, |f y| ≤ C := ⟨1, fun y => by
      simp only [hf]
      split_ifs <;> norm_num⟩
    have h := hH 0 0 f f hfm hfm hfb hfb 0
    have hw : ∀ (t : ℕ) (b : Bool), f (Miao.ErgodicTheory.window ergCexProc t 0 b) =
        if (t + b.toNat) % 2 = 1 then 1 else 0 := by
      intro t b
      simp only [hf, Miao.ErgodicTheory.window, Fin.val_zero, add_zero, ergCexProc]
      rcases Nat.mod_two_eq_zero_or_one (t + b.toNat) with h | h <;> simp [h]
    have hmean : ∫ b, f (Miao.ErgodicTheory.window ergCexProc 0 0 b) ∂ergCexMeasure =
        1 / 2 := by
      rw [erg_cex_integral, hw, hw]
      norm_num
    have heven : ∀ m : ℕ, ∫ b, f (Miao.ErgodicTheory.window ergCexProc 0 0 b) *
        f (Miao.ErgodicTheory.window ergCexProc (0 + 2 * m) 0 b) ∂ergCexMeasure = 1 / 2 := by
      intro m
      rw [erg_cex_integral, hw, hw, hw, hw]
      simp
    rw [hmean] at h
    have h2 := h.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
    have h3 : Tendsto (fun m : ℕ => |∫ b, f (Miao.ErgodicTheory.window ergCexProc 0 0 b) *
        f (Miao.ErgodicTheory.window ergCexProc (0 + 2 * m) 0 b) ∂ergCexMeasure|) atTop
        (𝓝 (1 / 2)) := by
      simp only [heven]
      norm_num
    have := tendsto_nhds_unique h3 h2
    norm_num at this

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The ergodic theorem (Hayashi §2.2, pp. 101–102; Hansen §§14.7–14.8, pp. 451–453)

For a strictly stationary and ergodic `ℕ`-indexed process with `E‖X‖ < ∞` the sample mean
converges to the population mean almost surely, in `L¹` and in probability. Everything is
derived from Birkhoff's theorem for the measure-preserving shift on path space
(Meyn–Tweedie's `ae_tendsto_birkhoffAverage_of_ergodic`, DynamicProgramming
`StochasticStability/LimitTheorems`, and Miao's `theorem_4_1_1_ergodic_L1`).

* `ergthm_path`: the ergodic theorem for any integrable function `φ` of the whole path,
  `(1/n) Σ_{t<n} φ(X_t, X_{t+1}, …) → E φ(X_0, X_1, …)` a.s.; `ergthm_path_L1` in `L¹`.
* Hayashi's **Ergodic Theorem** (p. 101) and Hansen's **Theorem 14.9** (p. 453): `ergthm_ae`
  (scalar, a.s.), `ergthm_tendstoInMeasure` and `ergthm_L1` (scalar, (14.7) and (14.6)),
  `ergthm_vec_ae` (vectors, a.s.) and `theorem_14_9` (vectors: `E‖Ȳ − μ‖ → 0` and `Ȳ →p μ`).
* Hayashi, p. 102: "any moment of a stationary and ergodic process (if it exists and is finite)
  is consistently estimated by the sample moment": `ergthm_comp` (`(1/n) Σ f(z_i) → E f(z_i)`),
  `ergthm_second_moment` (`(1/n) Σ z_i z_i' → E(z_i z_i')`, matrices) and the lagged cross
  moments `ergthm_lag_moment` (`(1/n) Σ z_{i+j} z_i' → E(z_j z_0')`).
* Sample autocovariances (Hayashi (2.10.1), p. 146; Hansen (14.48) region): `ergthm_autocov`
  (`γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄) → γ_j` a.s.) and the vector version
  `ergthm_autocovMat` (entry by entry `Γ̂_j → Γ_j`).
* **Theorem 14.8** (`theorem_14_8`, Hansen p. 452): a stationary process is ergodic iff
  `(1/n) Σ_{ℓ=1}^n P(A_ℓ ∩ B) → P(A) P(B)` for all events `A, B` of the path. Hansen cites it
  (Walters, Corollary 1.14.2); here it is proved from the ergodic theorem.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### The ergodic theorem on path space -/

omit [MeasurableSpace E] in
/-- On `ℕ`, the iterates of the one-step shift are the shifts. -/
theorem ergthm_iterate_tshift (k : ℕ) : (tshift (E := E) 1)^[k] = tshift k :=
  funext (Miao.ErgodicTheory.iterate_shift_one k)

/-- The invariant events of the path law of an ergodic process are trivial. -/
theorem ergthm_herg {P : Measure Ω} {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (herg : IsErgodicProc P X) :
    ∀ A, MeasurableSet A → tshift 1 ⁻¹' A = A →
      procLaw P X A = 0 ∨ procLaw P X A = 1 := by
  intro A hA hinv
  rw [procLaw, Measure.map_apply (measurable_procPath hX) hA]
  exact erg_iff_shift_one.1 herg A hA hinv

/-- **The ergodic theorem for functions of the path** (Hayashi p. 102, Hansen Theorems 14.5 and
14.9 combined): if `X` is strictly stationary and ergodic and `φ` is a measurable function of
the path with `E|φ(X_0, X_1, …)| < ∞`, then `(1/n) Σ_{t<n} φ(X_t, X_{t+1}, …) → E φ(X_0, …)`
almost surely. Glued onto Meyn–Tweedie's `ae_tendsto_birkhoffAverage_of_ergodic`. -/
theorem ergthm_path {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {φ : (ℕ → E) → ℝ} (hφ : Measurable φ) (hint : Integrable (fun ω => φ (procPath X ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      φ (tshift t (procPath X ω))) atTop (𝓝 (∫ ω, φ (procPath X ω) ∂P)) := by
  have hΦ := measurable_procPath hX
  have := isProbabilityMeasure_procLaw (P := P) X
  have hint' : Integrable φ (procLaw P X) :=
    (integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).2 hint
  have h := MeynTweedie.LimitTheorems.ae_tendsto_birkhoffAverage_of_ergodic
    (measurePreserving_tshift hX hst 1) hφ hint' (ergthm_herg hX herg)
  have hE : ∫ x, φ x ∂procLaw P X = ∫ ω, φ (procPath X ω) ∂P :=
    integral_map hΦ.aemeasurable hφ.aestronglyMeasurable
  rw [hE] at h
  filter_upwards [ae_of_ae_map hΦ.aemeasurable h] with ω hω
  refine hω.congr fun n => ?_
  rw [MeynTweedie.LimitTheorems.birkhoffAverage_eq_div, birkhoffSum, div_eq_inv_mul]
  simp only [ergthm_iterate_tshift]

/-- The ergodic theorem for functions of the path in `L¹` (Hansen (14.6) for `φ(X_0, X_1, …)`):
`E|(1/n) Σ_{t<n} φ(X_t, …) − E φ| → 0`. Glued onto Miao's `theorem_4_1_1_ergodic_L1`. -/
theorem ergthm_path_L1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {φ : (ℕ → E) → ℝ} (hφ : Measurable φ) (hint : Integrable (fun ω => φ (procPath X ω)) P) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      φ (tshift t (procPath X ω)) - ∫ ω, φ (procPath X ω) ∂P| ∂P) atTop (𝓝 0) := by
  have hΦ := measurable_procPath hX
  have := isProbabilityMeasure_procLaw (P := P) X
  have hint' : Integrable φ (procLaw P X) :=
    (integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).2 hint
  have hmp := measurePreserving_tshift hX hst 1
  have hergM : Miao.ErgodicTheory.IsErgodic (procLaw P X) (tshift 1) :=
    (Miao.ErgodicTheory.isErgodic_iff_ergodic hmp).2 ((erg_iff_ergodic hX hst).1 herg)
  have h := Miao.ErgodicTheory.theorem_4_1_1_ergodic_L1 hmp hergM hφ hint'
  have hE : ∫ x, φ x ∂procLaw P X = ∫ ω, φ (procPath X ω) ∂P :=
    integral_map hΦ.aemeasurable hφ.aestronglyMeasurable
  rw [hE] at h
  refine h.congr fun n => ?_
  have hg : Measurable fun x : ℕ → E => |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      φ ((tshift 1)^[k] x) - ∫ ω, φ (procPath X ω) ∂P| := by
    refine continuous_abs.measurable.comp ((measurable_const.mul
      (Finset.measurable_sum _ fun k _ => ?_)).sub measurable_const)
    exact hφ.comp ((measurable_tshift 1).iterate k)
  rw [procLaw, integral_map hΦ.aemeasurable hg.aestronglyMeasurable]
  simp only [ergthm_iterate_tshift]

/-! ### Scalar processes -/

/-- Hayashi, **Ergodic Theorem** (p. 101), and Hansen, Theorem 14.9 (p. 453), almost sure
form: if `{z_i}` is stationary and ergodic with `E|z_i| < ∞`, then `z̄_n → E z_i` a.s. -/
theorem ergthm_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  filter_upwards [ergthm_path hX hst herg (measurable_pi_apply 0) hint] with ω hω
  refine hω.congr fun n => ?_
  simp [sampleMean]

/-- Hansen, **Theorem 14.9**, (14.7) (p. 453), scalar case: `Ȳ →p μ`. -/
theorem ergthm_tendstoInMeasure {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    TendstoInMeasure P (sampleMean X) atTop (fun _ => ∫ ω, X 0 ω ∂P) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (randomSample_measurable_sampleMean hX n).aestronglyMeasurable)
    (ergthm_ae hX hst herg hint)

/-- Hansen, **Theorem 14.9**, (14.6) (p. 453), scalar case: `E|Ȳ − μ| → 0`. -/
theorem ergthm_L1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hint : Integrable (X 0) P) :
    Tendsto (fun n => ∫ ω, |sampleMean X n ω - ∫ ω, X 0 ω ∂P| ∂P) atTop (𝓝 0) := by
  refine (ergthm_path_L1 hX hst herg (measurable_pi_apply 0) hint).congr fun n => ?_
  simp [sampleMean]

/-- Hayashi, p. 102: for any measurable `f` with `E|f(z_i)| < ∞`, the sample moment
`(1/n) Σ f(z_i)` of an ergodic stationary process converges to `E f(z_i)` almost surely and in
probability. -/
theorem ergthm_comp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {f : E → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (X 0 ω)) P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun t ω => f (X t ω)) n ω) atTop
      (𝓝 (∫ ω, f (X 0 ω) ∂P))) ∧
    TendstoInMeasure P (sampleMean (fun t ω => f (X t ω))) atTop
      (fun _ => ∫ ω, f (X 0 ω) ∂P) := by
  have hY : ∀ t, Measurable fun ω => f (X t ω) := fun t => hf.comp (hX t)
  exact ⟨ergthm_ae hY (stat_comp hX hst hf) (erg_comp herg hf) hint,
    ergthm_tendstoInMeasure hY (stat_comp hX hst hf) (erg_comp herg hf) hint⟩

/-! ### Vectors and matrices -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [MeasurableSpace Ω] in
/-- The `j`-th coordinate of a vector sample mean is the sample mean of the `j`-th
coordinates. -/
theorem ergthm_sampleMean_apply (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) (j : ι) :
    sampleMean X n ω j = sampleMean (fun t ω => X t ω j) n ω := by
  simp [sampleMean, WithLp.ofLp_sum, Finset.sum_apply]

/-- Hayashi, Ergodic Theorem (p. 101) for vector processes, almost sure form: `z̄_n → E z_i`. -/
theorem ergthm_vec_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hint : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  rw [modes_ae_tendsto_euclidean_iff]
  intro j
  have hc := covstat_measurable_coord (ι := ι) j
  have h := (ergthm_comp hX hst herg hc
    (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint)).1
  filter_upwards [h] with ω hω
  rw [clt_integral_euclidean_apply hint j]
  simpa only [ergthm_sampleMean_apply] using hω

/-- `‖v‖ ≤ Σ_j |v_j|` in `ℝ^ι`. -/
theorem ergthm_norm_le_sum (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ j, |v j| := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤ Real.sqrt ((∑ j, ‖v j‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _)
    _ = ∑ j, |v j| := by
        rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _)]
        rfl

/-- Hansen, **Theorem 14.9** (p. 453), the Ergodic Theorem: if `Y_t ∈ ℝ^m` is strictly
stationary, ergodic and `E‖Y‖ < ∞`, then (14.6) `E‖Ȳ − μ‖ → 0` and (14.7) `Ȳ →p μ`, with
`μ = E Y`. -/
theorem theorem_14_9 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hint : Integrable (X 0) P) :
    Tendsto (fun n => ∫ ω, ‖sampleMean X n ω - ∫ ω, X 0 ω ∂P‖ ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (sampleMean X) atTop (fun _ => ∫ ω, X 0 ω ∂P) := by
  have hint_t : ∀ t, Integrable (X t) P := fun t =>
    (stat_identDistrib hX hst t).integrable_iff.2 hint
  have hm : ∀ n, Measurable (sampleMean X n) := randomSample_measurable_sampleMean hX
  refine ⟨?_, tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    (ergthm_vec_ae hX hst herg hint)⟩
  have hcoord : ∀ j, Tendsto (fun n => ∫ ω, |sampleMean X n ω j - ∫ ω, X 0 ω j ∂P| ∂P) atTop
      (𝓝 0) := by
    intro j
    have hc := covstat_measurable_coord (ι := ι) j
    have hY : ∀ t, Measurable fun ω => X t ω j := fun t => hc.comp (hX t)
    have h := ergthm_L1 hY (stat_comp hX hst hc) (erg_comp herg hc)
      (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint)
    simpa only [ergthm_sampleMean_apply] using h
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hcoord j
  simp only [Finset.sum_const_zero] at hsum
  have hsmi : ∀ n, Integrable (sampleMean X n) P := by
    intro n
    have e : sampleMean X n = fun ω => (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, X t ω := rfl
    rw [e]
    exact (integrable_finsetSum _ fun t _ => hint_t t).smul ((n : ℝ)⁻¹)
  refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) hsum
  rw [← integral_finsetSum _ fun j _ => ?_]
  · refine integral_mono ((hsmi n).sub (integrable_const _)).norm
      (integrable_finsetSum _ fun j _ => ?_) fun ω => ?_
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hsmi n)).sub
        (integrable_const _)).abs
    · refine (ergthm_norm_le_sum _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.sub_apply, clt_integral_euclidean_apply hint j]
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hsmi n)).sub
      (integrable_const _)).abs

/-- Hayashi, p. 102: "suppose `{z_i}` is stationary and ergodic and `E(z_i z_i')` exists and is
finite. Then `(1/n) Σ z_i z_i'` is consistent for `E(z_i z_i')`": almost surely and in
probability, element by element (F4's `sampleMeanMat`). -/
theorem ergthm_second_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (a b : ι) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun t ω => Matrix.vecMulVec (X t ω : ι → ℝ) (X t ω : ι → ℝ)) n ω a b) atTop
        (𝓝 (∫ ω, X 0 ω a * X 0 ω b ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun t ω => Matrix.vecMulVec (X t ω : ι → ℝ) (X t ω : ι → ℝ)) n ω a b) atTop
        (fun _ => ∫ ω, X 0 ω a * X 0 ω b ∂P) := by
  have hf : Measurable fun x : EuclideanSpace ℝ ι => x a * x b :=
    (covstat_measurable_coord a).mul (covstat_measurable_coord b)
  have h := ergthm_comp hX hst herg hf
    ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL b))
  simp_rw [lln_sampleMeanMat_apply, Matrix.vecMulVec_apply]
  exact h

/-- Hayashi, p. 102, lagged cross moments: for an ergodic stationary vector process with
`E‖z‖² < ∞`, `(1/n) Σ_{t<n} z_{t+j} z_t' → E(z_j z_0')` almost surely, element by element. -/
theorem ergthm_lag_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (j : ℕ) (a b : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun t ω => X (t + j) ω a * X t ω b) n ω) atTop
      (𝓝 (∫ ω, X j ω a * X 0 ω b ∂P)) := by
  have hφ : Measurable fun x : ℕ → EuclideanSpace ℝ ι => x j a * x 0 b :=
    ((covstat_measurable_coord a).comp (measurable_pi_apply j)).mul
      ((covstat_measurable_coord b).comp (measurable_pi_apply 0))
  have hLj : MemLp (X j) 2 P := (stat_identDistrib hX hst j).memLp_iff.2 hL
  have h := ergthm_path hX hst herg hφ
    ((lln_memLp_two_coord hLj a).integrable_mul (lln_memLp_two_coord hL b))
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  simp only [sampleMean, smul_eq_mul, tshift_apply, procPath_apply, add_zero]

/-! ### Sample autocovariances -/

/-- If `(1/n) Σ_{s<n} y_s → L`, then also `(1/n) Σ_{s<n−j} y_s → L`. -/
theorem ergthm_tendsto_trunc {y : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, y s) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), y s) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (j : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.1 (le_trans (by omega) hn))
      exact this.ne'
    rw [Nat.cast_sub (by omega), sub_div, div_self hn0]
  have hcomp := h.comp (tendsto_sub_atTop_nat j)
  have := hratio.mul hcomp
  rw [one_mul] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
  · rw [h0]
    simp
  · have hm : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc ((n : ℝ)⁻¹), mul_comm ((n : ℝ)⁻¹),
      mul_assoc, ← mul_assoc ((n - j : ℕ) : ℝ), mul_inv_cancel₀ hm, one_mul]

/-- Sample cross-autocovariances of functions of an ergodic stationary process converge:
for measurable `u, v` with `E u(z)² < ∞` and `E v(z)² < ∞`,
`(1/n) Σ_{t=j}^{n−1} (u(z_t) − ū)(v(z_{t−j}) − v̄) → Cov(u(z_j), v(z_0))` almost surely. -/
theorem ergthm_autocov_comp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hLu : MemLp (fun ω => u (X 0 ω)) 2 P) (hLv : MemLp (fun ω => v (X 0 ω)) 2 P) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (u (X (s + j) ω) - sampleMean (fun t ω => u (X t ω)) n ω) *
        (v (X s ω) - sampleMean (fun t ω => v (X t ω)) n ω)) atTop
      (𝓝 (cov[fun ω => u (X j ω), fun ω => v (X 0 ω); P])) := by
  have hidj : IdentDistrib (X j) (X 0) P P := stat_identDistrib hX hst j
  have hLuj : MemLp (fun ω => u (X j ω)) 2 P := (hidj.comp hu).memLp_iff.2 hLu
  set μU := ∫ ω, u (X 0 ω) ∂P with hμU
  set μV := ∫ ω, v (X 0 ω) ∂P with hμV
  set M := ∫ ω, u (X j ω) * v (X 0 ω) ∂P with hM
  have hμUj : ∫ ω, u (X j ω) ∂P = μU := (hidj.comp hu).integral_eq
  -- the four averages
  have hφ1 : Measurable fun x : ℕ → E => u (x j) * v (x 0) :=
    (hu.comp (measurable_pi_apply j)).mul (hv.comp (measurable_pi_apply 0))
  have h1 := ergthm_path hX hst herg hφ1 (hLuj.integrable_mul hLv)
  have h2 := ergthm_path hX hst herg (hu.comp (measurable_pi_apply j))
    (hLuj.integrable one_le_two)
  have h3 := (ergthm_comp hX hst herg hv (hLv.integrable one_le_two)).1
  have h4 := (ergthm_comp hX hst herg hu (hLu.integrable one_le_two)).1
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  simp only [tshift_apply, procPath_apply, add_zero, Function.comp_apply] at h1 h2
  rw [hμUj] at h2
  set A := fun n => sampleMean (fun t ω => u (X t ω)) n ω
  set B := fun n => sampleMean (fun t ω => v (X t ω)) n ω
  have h3' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v (X s ω)) atTop
      (𝓝 μV) := h3.congr fun n => rfl
  have t1 := ergthm_tendsto_trunc h1 j
  have t2 := ergthm_tendsto_trunc h2 j
  have t3 := ergthm_tendsto_trunc h3' j
  have hratio : Tendsto (fun n : ℕ => ((n - j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have := ergthm_tendsto_trunc (y := fun _ => (1 : ℝ)) (L := 1) ?_ j
    · refine this.congr fun n => ?_
      simp [div_eq_inv_mul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [inv_mul_cancel₀ this]
  have hlim := ((t1.sub (h3.mul t2)).sub (h4.mul t3)).add ((hratio.mul h4).mul h3)
  have hcov : cov[fun ω => u (X j ω), fun ω => v (X 0 ω); P] =
      M - μV * μU - μU * μV + 1 * μU * μV := by
    rw [covariance_eq_sub hLuj hLv, hμUj]
    simp only [Pi.mul_apply]
    ring
  rw [hcov]
  convert hlim using 2 with n
  simp only [A, B]
  rw [div_eq_mul_inv]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Hayashi, (2.10.1) and Review Question 2.10.1 (pp. 146–147), Hansen, Exercise 14.1: for a
scalar ergodic stationary process with `E z² < ∞` the sample autocovariance
`γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄)` converges almost surely to `γ_j`. -/
theorem ergthm_autocov {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hL : MemLp (X 0) 2 P) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P X j)) :=
  ergthm_autocov_comp hX hst herg measurable_id measurable_id hL hL j

/-- Hansen, Exercise 14.1 (p. 508), corrected (the book prints `ρ̂(k) →p γ(k)`): for a scalar
ergodic stationary process with `E Y² < ∞` and `γ(0) ≠ 0`, the sample autocorrelation
`ρ̂(k) = γ̂(k)/γ̂(0)` converges to `ρ(k)` almost surely and in probability, and `γ̂(k) →p γ(k)`. -/
theorem ergthm_autocorr {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    (hL : MemLp (X 0) 2 P) (h0 : autocov P X 0 ≠ 0) (k : ℕ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - k),
      (X (s + k) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) /
      ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - 0),
      (X (s + 0) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω))) atTop
      (𝓝 (autocorr P X k))) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - k),
      (X (s + k) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (fun _ => autocov P X k) := by
  have hm : ∀ (j n : ℕ), Measurable fun ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) := by
    intro j n
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun s _ => ?_)
    exact ((hX (s + j)).sub (randomSample_measurable_sampleMean hX n)).mul
      ((hX s).sub (randomSample_measurable_sampleMean hX n))
  refine ⟨?_, tendstoInMeasure_of_tendsto_ae (fun n => (hm k n).aestronglyMeasurable)
    (ergthm_autocov hX hst herg hL k)⟩
  filter_upwards [ergthm_autocov hX hst herg hL k, ergthm_autocov hX hst herg hL 0]
    with ω hk h0'
  exact hk.div h0' h0

/-- The vector form of `ergthm_autocov`: the sample autocovariance matrix
`Γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄)'` converges to `Γ_j` almost surely, entry by
entry. -/
theorem ergthm_autocovMat {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) (hL : MemLp (X 0) 2 P)
    (j : ℕ) (a b : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω a - sampleMean X n ω a) * (X s ω b - sampleMean X n ω b)) atTop
      (𝓝 (autocovMat P X j a b)) := by
  have h := ergthm_autocov_comp hX hst herg (covstat_measurable_coord a)
    (covstat_measurable_coord b) (lln_memLp_two_coord hL a) (lln_memLp_two_coord hL b) j
  simpa only [ergthm_sampleMean_apply, autocovMat, crossCov, Matrix.of_apply] using h

/-! ### Theorem 14.8 -/

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- `1_S(f(x)) = 1_{f⁻¹S}(x)`. -/
theorem ergthm_indicator_comp {α β : Type*} (f : α → β) (S : Set β) (x : α) :
    S.indicator (1 : β → ℝ) (f x) = (f ⁻¹' S).indicator 1 x := by
  by_cases h : f x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ f ⁻¹' S from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ f ⁻¹' S from h)]

/-- Hansen, **Theorem 14.8** (p. 452): a stationary process is ergodic iff for all events
`A = {(Y_t, Y_{t+1}, …) ∈ G}` and `B = {(Y_t, …) ∈ H}` of the path,
`(1/n) Σ_{ℓ=1}^n P(A_ℓ ∩ B) → P(A) P(B)`, where `A_ℓ = {(Y_{t+ℓ}, …) ∈ G}` is the time-shifted
event. Hansen cites it (Walters, Corollary 1.14.2); here `⇒` is the ergodic theorem for `1_G`
integrated against `1_H`, and `⇐` takes `A = B` invariant. -/
theorem theorem_14_8 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) :
    IsErgodicProc P X ↔ ∀ G H : Set (ℕ → E), MeasurableSet G → MeasurableSet H →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' G) ∩ procPath X ⁻¹' H)) atTop
        (𝓝 (P.real (procPath X ⁻¹' G) * P.real (procPath X ⁻¹' H))) := by
  have hΦ := measurable_procPath hX
  constructor
  · intro herg G H hG hH
    have hφ : Measurable fun x : ℕ → E => G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 x) :=
      (measurable_one.indicator hG).comp (measurable_tshift 1)
    have hint : Integrable (fun ω => G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (procPath X ω))) P := by
      refine Integrable.of_bound (C := 1) (hφ.comp hΦ).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
    have hE : ∫ ω, G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (procPath X ω)) ∂P =
        P.real (procPath X ⁻¹' G) := by
      have e : (fun ω => G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (procPath X ω))) =
          (procPath X ⁻¹' (tshift 1 ⁻¹' G)).indicator 1 := by
        funext ω
        rw [ergthm_indicator_comp (fun ω => tshift 1 (procPath X ω))]
        rfl
      rw [e, integral_indicator_one (hΦ ((measurable_tshift 1) hG)), measureReal_def,
        measureReal_def, ← Measure.map_apply hΦ ((measurable_tshift 1) hG),
        ← Measure.map_apply hΦ hG]
      change ENNReal.toReal ((procLaw P X) _) = ENNReal.toReal ((procLaw P X) _)
      rw [(measurePreserving_tshift hX hst 1).measure_preimage hG.nullMeasurableSet]
    have h := ergthm_path hX hst herg hφ hint
    rw [hE] at h
    set Hs := procPath X ⁻¹' H with hHs
    have hHm : MeasurableSet Hs := hΦ hH
    -- dominated convergence for the averages times `1_H`
    set g : ℕ → Ω → ℝ := fun n ω => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (tshift t (procPath X ω)))) *
        Hs.indicator 1 ω with hg
    have hgm : ∀ n, Measurable (g n) := by
      intro n
      refine (measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)).mul
        (measurable_one.indicator hHm)
      exact hφ.comp ((measurable_tshift t).comp hΦ)
    have hind_le : ∀ x : ℕ → E, |G.indicator (1 : (ℕ → E) → ℝ) x| ≤ 1 := by
      intro x
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
    have hgb : ∀ n ω, ‖g n ω‖ ≤ 1 := by
      intro n ω
      rw [Real.norm_eq_abs, hg, abs_mul]
      have hH1 : |Hs.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
        simp only [Set.indicator, Pi.one_apply]
        split_ifs <;> norm_num
      have havg : |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          G.indicator (1 : (ℕ → E) → ℝ) (tshift 1 (tshift t (procPath X ω)))| ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp
        rw [abs_mul, abs_inv, Nat.abs_cast]
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [inv_mul_le_iff₀ hnpos, mul_one]
        calc |∑ t ∈ Finset.range n, G.indicator (1 : (ℕ → E) → ℝ)
              (tshift 1 (tshift t (procPath X ω)))|
            ≤ ∑ t ∈ Finset.range n, |G.indicator (1 : (ℕ → E) → ℝ)
              (tshift 1 (tshift t (procPath X ω)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun t _ => hind_le _
          _ = n := by simp
      calc _ ≤ 1 * 1 := mul_le_mul havg hH1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hlimg : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop
        (𝓝 (P.real (procPath X ⁻¹' G) * Hs.indicator 1 ω)) := by
      filter_upwards [h] with ω hω
      exact hω.mul tendsto_const_nhds
    have hdom := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hgm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hgb n)) hlimg
    rw [integral_const_mul, integral_indicator_one hHm] at hdom
    have hshift : ∀ t, (fun ω => G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (tshift t (procPath X ω))) * Hs.indicator 1 ω) =
        (procPath X ⁻¹' (tshift (t + 1) ⁻¹' G) ∩ Hs).indicator 1 := by
      intro t
      funext ω
      have e : tshift 1 (tshift t (procPath X ω)) = tshift (t + 1) (procPath X ω) := by
        funext s
        simp only [tshift_apply, procPath_apply]
        congr 1
        ring
      rw [e, ergthm_indicator_comp (fun ω => tshift (t + 1) (procPath X ω)),
        Set.inter_indicator_one]
      rfl
    refine hdom.congr fun n => ?_
    have hpt : g n = fun ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, G.indicator (1 : (ℕ → E) → ℝ)
        (tshift 1 (tshift t (procPath X ω))) * Hs.indicator 1 ω := by
      funext ω
      rw [hg]
      simp only [Finset.sum_mul, mul_assoc]
    rw [hpt, integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hshift t, integral_indicator_one ((hΦ ((measurable_tshift (t + 1)) hG)).inter hHm)]
    · intro t _
      rw [hshift t]
      exact (integrable_const 1).indicator ((hΦ ((measurable_tshift (t + 1)) hG)).inter hHm)
  · intro h A hA hinv
    have hlim := h A A hA hA
    have hconst : ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' A) ∩ procPath X ⁻¹' A) =
        P.real (procPath X ⁻¹' A) := by
      intro n hn
      simp only [hinv, Set.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    have hlim2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n,
        P.real (procPath X ⁻¹' (tshift (l + 1) ⁻¹' A) ∩ procPath X ⁻¹' A)) atTop
        (𝓝 (P.real (procPath X ⁻¹' A))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hconst n hn).symm
    have haa := tendsto_nhds_unique hlim2 hlim
    rcases mul_eq_zero.1 (show P.real (procPath X ⁻¹' A) * (P.real (procPath X ⁻¹' A) - 1) = 0
      by linarith) with h0 | h1
    · left
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
    · right
      have : P.real (procPath X ⁻¹' A) = 1 := by linarith
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at this

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The variance of the sample mean and the Cesàro mean of autocovariances (Hansen §§14.7–14.8,
pp. 451–453)

* Hansen, **(14.8)** (p. 453): for a covariance-stationary scalar process,
  `var(Ȳ) = σ²/n + (2/n) Σ_{ℓ=1}^{n} (1 − ℓ/n) γ(ℓ)` (`eq_14_8`), from the counting identity
  `Σ_{t,s<n} γ(|t − s|) = n γ(0) + 2 Σ_{ℓ=1}^{n} (n − ℓ) γ(ℓ)` (`varmean_double_sum`).
* The ergodic theorem in mean square (Hayashi's `→m.s.`, Hansen's proof of Theorem 14.9 under
  `var Y < ∞`): for a strictly stationary ergodic process with `E Y² < ∞`, `E(Ȳ − μ)² → 0`
  (`varmean_tendsto_sq`). The proof bounds `(Ȳ − μ)² ≤ (1/n) Σ (Y_t − μ)²` and combines the
  almost sure ergodic theorem for `Ȳ` with the `L¹` ergodic theorem for `(Y_t − μ)²`.
* Hansen, **Theorem 14.7** (p. 451): `(1/n) Σ_{ℓ=1}^n cov(Y_t, Y_{t+ℓ}) → 0` (`theorem_14_7`).
  Hansen proves it for discrete `Y` from Theorem 14.8 and says that "this can be extended to the
  case of continuous distributions using the monotone convergence theorem". Here it is proved
  for every square-integrable `Y` from the mean-square ergodic theorem:
  `|(1/n) Σ_{ℓ=1}^n γ(ℓ)| = |E[(Y_0 − μ)(Ȳ'_n − μ)]| ≤ (δ σ² + E(Ȳ'_n − μ)²/δ)/2` for every
  `δ > 0`, where `Ȳ'_n` is the mean of `Y_1, …, Y_n`.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Hansen (14.8) -/

/-- The counting identity behind Hansen (14.8): the `n × n` matrix `(γ(|t − s|))_{t,s}` has `n`
diagonal entries `γ(0)` and `2(n − ℓ)` entries `γ(ℓ)` for `ℓ = 1, …, n` (indexed `ℓ + 1`,
`ℓ < n`). -/
theorem varmean_double_sum (γ : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - s)) =
      n * γ 0 + 2 * ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * γ (l + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ t ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - n)) =
        ∑ l ∈ Finset.range n, γ (l + 1) := by
      rw [← Finset.sum_range_reflect (fun l => γ (l + 1)) n]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      congr 1
      omega
    have hcol : ∑ s ∈ Finset.range n, γ (Int.natAbs ((n : ℤ) - s)) =
        ∑ l ∈ Finset.range n, γ (l + 1) := by
      rw [← hrow]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      omega
    have hsplit : ∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        γ (Int.natAbs ((t : ℤ) - s)) =
        ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - s)) +
          ∑ t ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - n)) +
          ∑ s ∈ Finset.range n, γ (Int.natAbs ((n : ℤ) - s)) + γ 0 := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self, Int.natAbs_zero]
      ring
    rw [hsplit, ih, hrow, hcol, Finset.sum_range_succ (fun l => ((↑(n + 1) : ℝ) - (l + 1)) *
      γ (l + 1))]
    have e : ∀ l ∈ Finset.range n, ((↑(n + 1) : ℝ) - (l + 1)) * γ (l + 1) =
        ((n : ℝ) - (l + 1)) * γ (l + 1) + γ (l + 1) := by
      intro l _
      push_cast
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    push_cast
    ring

/-- Hansen, **(14.8)** (p. 453): for a covariance-stationary scalar process,
`var(Ȳ) = σ²/n + (2/n) Σ_{ℓ=1}^{n} (1 − ℓ/n) γ(ℓ)` (here `ℓ + 1` runs over `1, …, n`). -/
theorem eq_14_8 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    Var[sampleMean X n; P] = autocov P X 0 / n +
      2 / n * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hcov : ∀ t s : ℕ, cov[X t, X s; P] = autocov P X (Int.natAbs ((t : ℤ) - s)) := by
    intro t s
    have h1 := congrFun (congrFun (covstat_toeplitz h 0 (max t s + 1)) ⟨t, by omega⟩)
      ⟨s, by omega⟩
    simpa using h1
  have e : sampleMean X n = fun ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, X t ω := by
    funext ω
    simp [sampleMean]
  rw [e, variance_const_mul, variance_fun_sum' fun t _ => h.1 t]
  simp only [hcov]
  rw [varmean_double_sum (autocov P X) n]
  have hs : ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) =
      (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * autocov P X (l + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hs]
  field_simp

/-! ### The ergodic theorem in mean square -/

/-- `(n⁻¹ Σ_{t<n} a_t)² ≤ n⁻¹ Σ_{t<n} a_t²` (Cauchy–Schwarz). -/
theorem varmean_sq_avg_le (a : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := a)
  rw [Finset.card_range] at hcs
  rw [mul_pow, inv_pow]
  calc ((n : ℝ) ^ 2)⁻¹ * (∑ t ∈ Finset.range n, a t) ^ 2
      ≤ ((n : ℝ) ^ 2)⁻¹ * (n * ∑ t ∈ Finset.range n, a t ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t ^ 2 := by
        field_simp

/-- The mean-square ergodic theorem for a mean-zero process: if `W` is strictly stationary and
ergodic with `E W = 0` and `E W² < ∞`, then `E(W̄_n)² → 0`. -/
theorem varmean_tendsto_sq_zero {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (hWst : IsStrictlyStationary P W)
    (hWerg : IsErgodicProc P W) (hWL : MemLp (W 0) 2 P) (hW0 : ∫ ω, W 0 ω ∂P = 0) :
    Tendsto (fun n : ℕ => ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
  have hWL' : ∀ t, MemLp (W t) 2 P := fun t => (stat_identDistrib hWm hWst t).memLp_iff.2 hWL
  set σ2 := ∫ ω, W 0 ω ^ 2 ∂P with hσ2
  set A : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω with hA
  set B : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω ^ 2 with hB
  have hAm : ∀ n, Measurable (A n) := fun n =>
    measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => hWm t)
  have hAL : ∀ n, MemLp (A n) 2 P := fun n =>
    (memLp_finsetSum _ fun t _ => hWL' t).const_mul _
  have hBi : ∀ n, Integrable (B n) P := fun n =>
    (integrable_finsetSum _ fun t _ => (hWL' t).integrable_sq).const_mul _
  -- almost sure convergence of `A` and `L¹` convergence of `B`
  have hAae : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 0) := by
    filter_upwards [ergthm_ae hWm hWst hWerg (hWL.integrable one_le_two)] with ω hω
    rw [hW0] at hω
    exact hω.congr fun n => by simp [A, sampleMean]
  have hsqm : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have hBL1 : Tendsto (fun n => ∫ ω, |B n ω - σ2| ∂P) atTop (𝓝 0) := by
    have h := ergthm_L1 (fun t => hsqm.comp (hWm t)) (stat_comp hWm hWst hsqm)
      (erg_comp hWerg hsqm) hWL.integrable_sq
    exact h.congr fun n => by simp [B, sampleMean, ← hσ2]
  -- the bound `A² ≤ min(A², σ²) + |B − σ²|`
  have hpt : ∀ n ω, A n ω ^ 2 ≤ min (A n ω ^ 2) σ2 + |B n ω - σ2| := by
    intro n ω
    have hle : A n ω ^ 2 ≤ B n ω := varmean_sq_avg_le (fun t => W t ω) n
    rcases le_total (A n ω ^ 2) σ2 with h | h
    · rw [min_eq_left h]
      linarith [abs_nonneg (B n ω - σ2)]
    · rw [min_eq_right h]
      linarith [le_abs_self (B n ω - σ2)]
  have hmin : Tendsto (fun n => ∫ ω, min (A n ω ^ 2) σ2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ ω, min (0 ^ 2) σ2 ∂P := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [min_eq_left (integral_nonneg fun ω => sq_nonneg (W 0 ω)), integral_zero]
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => σ2)
      (fun n => (((hAm n).pow_const 2).min measurable_const).aestronglyMeasurable)
      (integrable_const σ2) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hσ0)]
      exact min_le_right _ _
    · filter_upwards [hAae] with ω hω
      exact ((hω.pow 2).min tendsto_const_nhds)
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  have hmi : ∀ n, Integrable (fun ω => min (A n ω ^ 2) σ2) P := by
    intro n
    refine (hAL n).integrable_sq.mono'
      ((((hAm n).pow_const 2).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hσ0)]
    exact min_le_left _ _
  have hsum := hmin.add hBL1
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hsum
  have hB' : Integrable (fun ω => |B n ω - σ2|) P := ((hBi n).sub (integrable_const σ2)).abs
  calc ∫ ω, A n ω ^ 2 ∂P ≤ ∫ ω, (min (A n ω ^ 2) σ2 + |B n ω - σ2|) ∂P :=
        integral_mono (hAL n).integrable_sq ((hmi n).add hB') (hpt n)
    _ = _ := integral_add (hmi n) hB'

/-- The ergodic theorem in mean square (Hansen's proof of Theorem 14.9 under `var Y < ∞`,
p. 453; Hayashi's `→m.s.`, p. 89): if `Y` is strictly stationary and ergodic with `E Y² < ∞`
and `μ = E Y`, then `E(Ȳ_n − μ)² → 0`. -/
theorem varmean_tendsto_sq {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) :
    Tendsto (fun n => ∫ ω, (sampleMean Y n ω - ∫ ω, Y 0 ω ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  set μ := ∫ ω, Y 0 ω ∂P with hμ
  have hWm : ∀ t, Measurable fun ω => Y t ω - μ := fun t => (hY t).sub_const μ
  have hW0 : ∫ ω, Y 0 ω - μ ∂P = 0 := by
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), integral_const]
    simp [hμ]
  have h := varmean_tendsto_sq_zero hWm (stat_comp hY hst (measurable_id.sub_const μ))
    (erg_comp herg (measurable_id.sub_const μ)) (hL.sub (memLp_const μ)) hW0
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sampleMean, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  congr 1
  field_simp

/-! ### Theorem 14.7 -/

/-- `2|ab| ≤ δ a² + b²/δ` for `δ > 0`. -/
theorem varmean_two_abs_mul_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    2 * |a * b| ≤ δ * a ^ 2 + b ^ 2 / δ := by
  rw [abs_mul]
  have h : δ * a ^ 2 + b ^ 2 / δ - 2 * (|a| * |b|) = (δ * |a| - |b|) ^ 2 / δ := by
    field_simp
    nlinarith [sq_abs a, sq_abs b]
  have : 0 ≤ (δ * |a| - |b|) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  linarith

/-- Hansen, **Theorem 14.7** (p. 451): if `Y_t ∈ ℝ` is strictly stationary, ergodic and
`E Y² < ∞`, then `lim_n (1/n) Σ_{ℓ=1}^n cov(Y_t, Y_{t+ℓ}) = 0` (here at `t = 0`, `ℓ + 1` running
over `1, …, n`). -/
theorem theorem_14_7 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, cov[Y 0, Y (l + 1); P]) atTop
      (𝓝 0) := by
  set μ := ∫ ω, Y 0 ω ∂P with hμ
  set W : ℕ → Ω → ℝ := fun t ω => Y t ω - μ with hWdef
  have hWm : ∀ t, Measurable (W t) := fun t => (hY t).sub_const μ
  have hWst : IsStrictlyStationary P W := stat_comp hY hst (measurable_id.sub_const μ)
  have hWerg : IsErgodicProc P W := erg_comp herg (measurable_id.sub_const μ)
  have hWL : MemLp (W 0) 2 P := hL.sub (memLp_const μ)
  have hWL' : ∀ t, MemLp (W t) 2 P := fun t => (stat_identDistrib hWm hWst t).memLp_iff.2 hWL
  have hW0 : ∫ ω, W 0 ω ∂P = 0 := by
    simp only [hWdef]
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), integral_const]
    simp [hμ]
  set σ2 := ∫ ω, W 0 ω ^ 2 ∂P with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  -- the covariances as `E[W_0 W_{ℓ+1}]`
  have hcov : ∀ l, cov[Y 0, Y (l + 1); P] = ∫ ω, W 0 ω * W (l + 1) ω ∂P := by
    intro l
    have hm : ∫ ω, Y (l + 1) ω ∂P = μ := (stat_identDistrib hY hst (l + 1)).integral_eq
    rw [covariance, hm]
  set A' : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, W (l + 1) ω with hA'
  have hA'L : ∀ n, MemLp (A' n) 2 P := fun n =>
    (memLp_finsetSum _ fun t _ => hWL' (t + 1)).const_mul _
  have hc : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, cov[Y 0, Y (l + 1); P] =
      ∫ ω, W 0 ω * A' n ω ∂P := by
    intro n
    simp only [hcov, hA']
    rw [← integral_finsetSum (f := fun l ω => W 0 ω * W (l + 1) ω) _
      fun l _ => (hWL' 0).integrable_mul (hWL' (l + 1)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- `E A'_n² = E A_n²` by stationarity, and `E A_n² → 0`
  have he := varmean_tendsto_sq_zero hWm hWst hWerg hWL hW0
  have hshift : ∀ n : ℕ, ∫ ω, A' n ω ^ 2 ∂P =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P := by
    intro n
    set φ : (ℕ → ℝ) → ℝ := fun x => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t) ^ 2 with hφ
    have hφm : Measurable φ :=
      (measurable_const.mul
        (Finset.measurable_fun_sum _ fun t _ => measurable_pi_apply t)).pow_const 2
    have hΦ := measurable_procPath hWm
    have h1 : ∫ ω, A' n ω ^ 2 ∂P = ∫ x, φ (tshift 1 x) ∂(procLaw P W) := by
      rw [procLaw, integral_map (f := fun x => φ (tshift 1 x)) hΦ.aemeasurable
        (hφm.comp (measurable_tshift 1)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hA', hφ, tshift_apply, procPath_apply, add_comm 1]
    have h2 : ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P = ∫ x, φ x ∂(procLaw P W) := by
      rw [procLaw, integral_map hΦ.aemeasurable hφm.aestronglyMeasurable]
      rfl
    rw [h1, h2, ← integral_map (f := φ) (measurable_tshift 1).aemeasurable
      hφm.aestronglyMeasurable,
      (measurePreserving_tshift hWm hWst 1).map_eq]
  -- the bound `|c_n| ≤ (δ σ² + E A'_n² / δ) / 2`
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ,
      |∫ ω, W 0 ω * A' n ω ∂P| ≤ (δ * σ2 + (∫ ω, A' n ω ^ 2 ∂P) / δ) / 2 := by
    intro δ hδ n
    have hint : Integrable (fun ω => (δ * W 0 ω ^ 2 + A' n ω ^ 2 / δ) / 2) P :=
      ((hWL.integrable_sq.const_mul δ).add ((hA'L n).integrable_sq.div_const δ)).div_const 2
    calc |∫ ω, W 0 ω * A' n ω ∂P| ≤ ∫ ω, |W 0 ω * A' n ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (δ * W 0 ω ^ 2 + A' n ω ^ 2 / δ) / 2 ∂P := by
          refine integral_mono ((hWL.integrable_mul (hA'L n)).abs) hint fun ω => ?_
          have := varmean_two_abs_mul_le hδ (W 0 ω) (A' n ω)
          linarith
      _ = (δ * σ2 + (∫ ω, A' n ω ^ 2 ∂P) / δ) / 2 := by
          rw [integral_div, integral_add (hWL.integrable_sq.const_mul δ)
            ((hA'L n).integrable_sq.div_const δ), integral_const_mul, integral_div]
  -- conclusion
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (σ2 + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδσ : δ * σ2 < ε := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hev := (Metric.tendsto_atTop.1 he) (δ * ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, hc n]
  refine (hbound δ hδ n).trans_lt ?_
  rw [hshift n]
  have h2 : (∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P) / δ < ε / 2 := by
    rw [div_lt_iff₀ hδ]
    linarith
  linarith

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Martingales and martingale difference sequences (Hayashi §2.2, pp. 102–106; Hansen
§§14.9–14.10, pp. 453–456)

Time is `ℕ`. A filtration `ℱ` is read as "information sets before each date": `ℱ k` is the
information available before observation `k` (Hansen's `ℱ_{t−1}`, Hayashi's
`(g_{i−1}, …, g_1)`), so an observation `g k` is `ℱ (k+1)`-measurable. This is the convention of
Meyn–Tweedie's `martingale_clt`, which the CLT module applies.

* `IsMDS`: Hansen's **Definition 14.4** (p. 455): `g k` is adapted (`ℱ (k+1)`-measurable),
  integrable, and `E[g k | ℱ k] = 0`. `IsMDSVec`: a vector m.d.s. (Hayashi (2.2.9), p. 104),
  coordinatewise.
* `pastFiltration`: the information in the own past `σ(g_0, …, g_{k−1})`; an m.d.s. "with respect
  to its own past" (Hayashi (2.2.9)) is `IsMDS P (pastFiltration g hg) g`. `mds_of_le`: an m.d.s.
  with respect to a larger filtration is one with respect to a smaller one (Hansen p. 455), in
  particular with respect to its own past (`mds_own_past`).
* `mds_integral_eq_zero`: an m.d.s. has mean zero (Hansen p. 455; Hayashi p. 104).
* **Theorem 14.10** (`theorem_14_10`, Hansen p. 456) and Hayashi p. 104: a square-integrable
  m.d.s. is serially uncorrelated; `mds_vec_uncorrelated`: `E(g_i g_{i−j}') = 0` for vectors.
* `mds_of_indep_mul`: `g_k = h_k ε_k` with `h_k` known before date `k` and `ε_k` independent of
  the past with mean zero is an m.d.s.; this is Hayashi's ARCH argument (2.2.11)–(2.2.12), Review
  Question 2.2.7 (`g_i = ε_i ε_{i−1}`, `mds_review_2_2_7`) and Hansen's example (14.11). The
  conditional second moment is `h_k² E ε_k²` (`mds_condExp_sq_indep_mul`, Hayashi (2.2.13),
  Hansen p. 456). `mds_of_iid`: an i.i.d. mean-zero sequence is an m.d.s. (Hansen p. 455).
* ARCH(1) (Hayashi (2.2.10)–(2.2.14)): `mds_arch_condExp`, `mds_arch_condExp_sq`,
  `mds_arch_second_moment`.
* Homoskedastic m.d.s. (Hansen **Definition 14.5**, p. 456): `IsHomoskedasticMDS`,
  `mds_homoskedastic_of_iid`.
* Martingales (Hayashi (2.2.4)–(2.2.8); Hansen p. 455): partial sums of an m.d.s. form a martingale
  (`mds_partialSum_martingale`); the first differences of a martingale are an m.d.s.
  (`mds_of_martingale`, Review Question 2.2.6); no anticipated changes (`mds_review_2_2_3`,
  Review Question 2.2.3); revisions of expectations are an m.d.s. (`mds_review_2_2_8`, Review
  Question 2.2.8).
* Random walks (Hayashi (2.2.6)–(2.2.8), Review Question 2.2.5; Hansen Example 14.9):
  `randomWalk`, `mds_randomWalk_martingale`, `mds_randomWalk_variance` (`Var z_n = n σ²`) and
  `mds_randomWalk_not_stationary`.
* The hierarchy (2.2.15) (Hayashi p. 106): an i.i.d. mean-zero finite-variance sequence is a
  stationary m.d.s. (`mds_of_iid`), and a stationary m.d.s. with finite variance is white noise
  (`mds_whiteNoise`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]

/-! ### Definitions -/

/-- Hansen, **Definition 14.4** (p. 455): `(g, ℱ)` is a martingale difference sequence if
`g k` is adapted (measurable with respect to `ℱ (k+1)`, the information including date `k`), has
`E|g k| < ∞`, and `E[g k | ℱ k] = 0`, where `ℱ k` is the information before date `k`. -/
def IsMDS (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : ℕ → Ω → ℝ) : Prop :=
  (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧ (∀ k, Integrable (g k) P) ∧
    ∀ k, P[g k | ℱ k] =ᵐ[P] 0

/-- Hayashi, (2.2.9), p. 104: a vector process is a martingale difference sequence if each of
its coordinates is one (`E(g_i | g_{i−1}, …, g_1) = 0` element by element). -/
def IsMDSVec {ι : Type*} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℕ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ a, IsMDS P ℱ (fun k ω => g k ω a)

/-- The information in the own past, `ℱ k = σ(g_0, …, g_{k−1})` (Hayashi p. 102, Hansen p. 455:
"the natural filtration"). -/
noncomputable def pastFiltration (g : ℕ → Ω → E) (hg : ∀ k, Measurable (g k)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (g j) mE
  mono' := by
    intro i k hik
    exact iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) =>
      MeasurableSpace.comap (g j) mE) j (Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hj) hik))
  le' := fun _ => iSup₂_le fun j _ => (hg j).comap_le

/-- `g k` is measurable with respect to its own past up to and including date `k`. -/
theorem mds_measurable_pastFiltration {g : ℕ → Ω → E} (hg : ∀ k, Measurable (g k)) (k : ℕ) :
    Measurable[pastFiltration g hg (k + 1)] (g k) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ Set.Iio (k + 1)) => MeasurableSpace.comap (g j) mE) k
    (Set.mem_Iio.2 (Nat.lt_succ_self k))

/-- `g j` is measurable with respect to the information before any later date `k > j`. -/
theorem mds_measurable_pastFiltration_lt {g : ℕ → Ω → E} (hg : ∀ k, Measurable (g k))
    {j k : ℕ} (hjk : j < k) : Measurable[pastFiltration g hg k] (g j) :=
  (mds_measurable_pastFiltration hg j).mono ((pastFiltration g hg).mono hjk) le_rfl

/-- Hansen, **Definition 14.5** (p. 456): a homoskedastic m.d.s. has constant conditional
variance, `E[g_k² | ℱ k] = σ²`. -/
def IsHomoskedasticMDS (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : ℕ → Ω → ℝ) (σ2 : ℝ) :
    Prop :=
  IsMDS P ℱ g ∧ ∀ k, P[fun ω => g k ω ^ 2 | ℱ k] =ᵐ[P] fun _ => σ2

/-! ### Basic facts -/

/-- Hansen, p. 455, and Hayashi, (2.2.9), p. 104: an m.d.s. has mean zero,
`E g_k = E[E[g_k | ℱ k]] = 0`. -/
theorem mds_integral_eq_zero {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (k : ℕ) : ∫ ω, g k ω ∂P = 0 := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (h.2.2 k)]
  simp

/-- Hansen, p. 455, Hayashi, Review Question 2.2.7 hint: an m.d.s. with respect to `ℱ` is an
m.d.s. with respect to any smaller filtration `𝒢 ≤ ℱ` to which it is adapted (by the law of
iterated expectations). -/
theorem mds_of_le {P : Measure Ω} [IsFiniteMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hle : ∀ k, 𝒢 k ≤ ℱ k)
    (hg : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (g k)) : IsMDS P 𝒢 g := by
  refine ⟨hg, h.2.1, fun k => ?_⟩
  have h1 : P[P[g k | ℱ k] | 𝒢 k] =ᵐ[P] P[g k | 𝒢 k] := condExp_condExp_of_le (hle k) (ℱ.le k)
  refine h1.symm.trans ?_
  refine (condExp_congr_ae (h.2.2 k)).trans ?_
  rw [condExp_zero]

/-- Hansen, p. 455 ("when no explicit definition is given it is standard to assume that `ℱ_t`
is the natural filtration"): an m.d.s. with respect to any filtration is an m.d.s. with respect
to its own past (Hayashi's (2.2.9)). -/
theorem mds_own_past {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hgm : ∀ k, Measurable (g k)) :
    IsMDS P (pastFiltration g hgm) g := by
  refine mds_of_le h (fun k => iSup₂_le fun j hj => ?_)
    (fun k => (mds_measurable_pastFiltration hgm k).stronglyMeasurable)
  have hj' : j + 1 ≤ k := Set.mem_Iio.1 hj
  exact (measurable_iff_comap_le.1 ((h.1 j).measurable)).trans (ℱ.mono hj')

/-- Hansen, **Theorem 14.10** (p. 456), and Hayashi, p. 104: a square-integrable m.d.s. is
serially uncorrelated, `E[g_j g_k] = 0` for `j < k`. -/
theorem theorem_14_10 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hL : ∀ k, MemLp (g k) 2 P) {j k : ℕ} (hjk : j < k) :
    ∫ ω, g j ω * g k ω ∂P = 0 :=
  MeynTweedie.LimitTheorems.integral_mul_eq_zero_of_condExp (ℱ.le k)
    ((h.1 j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))) ((hL j).integrable_mul (hL k))
    (h.2.1 k) (h.2.2 k)

/-- Hansen, Theorem 14.10 (p. 456), covariance form: `Cov(g_j, g_k) = 0` for `j ≠ k`. -/
theorem mds_covariance_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hL : ∀ k, MemLp (g k) 2 P) {j k : ℕ} (hjk : j ≠ k) :
    cov[g j, g k; P] = 0 := by
  rw [covariance_eq_sub (hL j) (hL k)]
  simp only [mds_integral_eq_zero h, mul_zero, sub_zero]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact theorem_14_10 h hL hlt
  · have := theorem_14_10 h hL hgt
    simp only [Pi.mul_apply]
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, p. 104 (proof that an m.d.s. has no serial correlation), vector form:
`E(g_i g_{i−j}') = 0` for `j ≥ 1`, element by element. -/
theorem mds_vec_uncorrelated {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsMDSVec P ℱ g)
    (hL : ∀ k a, MemLp (fun ω => g k ω a) 2 P) {j k : ℕ} (hjk : j < k) (a b : ι) :
    ∫ ω, g k ω a * g j ω b ∂P = 0 := by
  have h0 := MeynTweedie.LimitTheorems.integral_mul_eq_zero_of_condExp (ℱ.le k)
    (((h b).1 j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))) ((hL j b).integrable_mul (hL k a))
    ((h a).2.1 k) ((h a).2.2 k)
  rw [← h0]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hansen, **Exercise 14.2** (p. 508): if `(e_t, ℱ_t)` is an m.d.s. and `X_{t−1}` is known at
date `t − 1`, then `u_t = X_{t−1} e_t` is an m.d.s. The book omits the integrability of `u_t`,
which the definition of an m.d.s. requires; it is assumed here. -/
theorem mds_mul_predictable {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {e h : ℕ → Ω → ℝ} (he : IsMDS P ℱ e) (hh : ∀ k, StronglyMeasurable[ℱ k] (h k))
    (hint : ∀ k, Integrable (fun ω => h k ω * e k ω) P) :
    IsMDS P ℱ (fun k ω => h k ω * e k ω) := by
  refine ⟨fun k => ((hh k).mono (ℱ.mono (Nat.le_succ k))).mul (he.1 k), hint, fun k => ?_⟩
  have h1 : P[h k * e k | ℱ k] =ᵐ[P] h k * P[e k | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left (hh k) (hint k) (he.2.1 k)
  change P[h k * e k | ℱ k] =ᵐ[P] 0
  filter_upwards [h1, he.2.2 k] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, Pi.zero_apply, mul_zero]

/-- Hansen, **Exercise 14.3** (p. 508): with `σ_t² = E[e_t² | ℱ_{t−1}]`, `u_t = e_t² − σ_t²` is an
m.d.s. (for any adapted `e` with `E e_t² < ∞`). -/
theorem mds_sq_sub_condExp {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ℝ} (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k))
    (hL : ∀ k, MemLp (e k) 2 P) :
    IsMDS P ℱ (fun k => (fun ω => e k ω ^ 2) - P[fun ω => e k ω ^ 2 | ℱ k]) := by
  refine ⟨fun k => ((he k).pow 2).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    fun k => (hL k).integrable_sq.sub integrable_condExp, fun k => ?_⟩
  have h1 := condExp_sub (hL k).integrable_sq
    (integrable_condExp (μ := P) (m := ℱ k) (f := fun ω => e k ω ^ 2)) (ℱ k)
  have h3 : P[P[fun ω => e k ω ^ 2 | ℱ k] | ℱ k] = P[fun ω => e k ω ^ 2 | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [h1] with ω hω1
  rw [hω1, Pi.sub_apply, h3, sub_self]
  rfl

/-! ### Products with independent innovations -/

/-- Hayashi, (2.2.11)–(2.2.12), p. 105, and Hansen, (14.11), p. 455: if `h_k` is known before
date `k` and `ε_k` is independent of the information before date `k` with `E ε_k = 0`, then
`g_k = h_k ε_k` is an m.d.s.: `E[h_k ε_k | ℱ k] = h_k E[ε_k] = 0`. -/
theorem mds_of_indep_mul {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {h ε : ℕ → Ω → ℝ} (hh : ∀ k, StronglyMeasurable[ℱ k] (h k))
    (hε : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ε k)) (hεi : ∀ k, Integrable (ε k) P)
    (hprod : ∀ k, Integrable (fun ω => h k ω * ε k ω) P)
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε k) inferInstance) (ℱ k) P)
    (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0) : IsMDS P ℱ (fun k ω => h k ω * ε k ω) := by
  refine ⟨fun k => ((hh k).mono (ℱ.mono (Nat.le_succ k))).mul (hε k), hprod, fun k => ?_⟩
  have hεm : Measurable (ε k) := (hε k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have h1 : P[h k * ε k | ℱ k] =ᵐ[P] h k * P[ε k | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left (hh k) (hprod k) (hεi k)
  have h2 : P[ε k | ℱ k] =ᵐ[P] fun _ => ∫ ω, ε k ω ∂P :=
    condExp_indep_eq hεm.comap_le (ℱ.le k) (comap_measurable (ε k)).stronglyMeasurable (hind k)
  change P[h k * ε k | ℱ k] =ᵐ[P] 0
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, h0 k, mul_zero]
  rfl

/-- Hayashi, (2.2.13), p. 105, and Hansen, p. 456: for `g_k = h_k ε_k` as in `mds_of_indep_mul`,
the conditional second moment is `E[g_k² | ℱ k] = h_k² E[ε_k²]`. -/
theorem mds_condExp_sq_indep_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {h ε : Ω → ℝ} {k : ℕ} (hh : StronglyMeasurable[ℱ k] h)
    (hεm : Measurable ε) (hε2 : Integrable (fun ω => ε ω ^ 2) P)
    (hprod : Integrable (fun ω => (h ω * ε ω) ^ 2) P)
    (hind : Indep (MeasurableSpace.comap ε inferInstance) (ℱ k) P) :
    P[fun ω => (h ω * ε ω) ^ 2 | ℱ k] =ᵐ[P] fun ω => h ω ^ 2 * ∫ ω, ε ω ^ 2 ∂P := by
  have e : (fun ω => (h ω * ε ω) ^ 2) = (fun ω => h ω ^ 2) * fun ω => ε ω ^ 2 := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  have hprod' : Integrable ((fun ω => h ω ^ 2) * fun ω => ε ω ^ 2) P := by
    rw [← e]
    exact hprod
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ k)
    (f := fun ω => h ω ^ 2) (hh.pow 2) hprod' hε2
  have hsq : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] fun ω => ε ω ^ 2 :=
    ((comap_measurable ε).pow_const 2).stronglyMeasurable
  have h2 : P[fun ω => ε ω ^ 2 | ℱ k] =ᵐ[P] fun _ => ∫ ω, ε ω ^ 2 ∂P :=
    condExp_indep_eq hεm.comap_le (ℱ.le k) hsq hind
  rw [e]
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2]

/-- Hansen, p. 455: an i.i.d. sequence with mean zero is an m.d.s. with respect to its own past
(the first formulation in Hayashi's hierarchy (2.2.15)). -/
theorem mds_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hint : Integrable (X 0) P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) : IsMDS P (pastFiltration X hX.measurable) X := by
  have hint' : ∀ k, Integrable (X k) P := fun k => (hX.identDistrib k).integrable_iff.2 hint
  refine ⟨fun k => (mds_measurable_pastFiltration hX.measurable k).stronglyMeasurable,
    hint', fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (X k) inferInstance)
      (pastFiltration X hX.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ X P).1 hX.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have h2 := condExp_indep_eq (hX.measurable k).comap_le ((pastFiltration X hX.measurable).le k)
    (comap_measurable (X k)).stronglyMeasurable hind
  rw [(hX.identDistrib k).integral_eq, h0] at h2
  exact h2

/-- Hansen, p. 456: a square-integrable i.i.d. sequence with mean zero is a homoskedastic m.d.s.
with respect to its own past, `E[g_k² | ℱ k] = E g_0²`. -/
theorem mds_homoskedastic_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) :
    IsHomoskedasticMDS P (pastFiltration X hX.measurable) X (∫ ω, X 0 ω ^ 2 ∂P) := by
  refine ⟨mds_of_iid hX (hL.integrable one_le_two) h0, fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (X k) inferInstance)
      (pastFiltration X hX.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ X P).1 hX.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have hsq : StronglyMeasurable[MeasurableSpace.comap (X k) inferInstance] fun ω => X k ω ^ 2 :=
    ((comap_measurable (X k)).pow_const 2).stronglyMeasurable
  have h2 := condExp_indep_eq (hX.measurable k).comap_le ((pastFiltration X hX.measurable).le k)
    hsq hind
  have hE : ∫ ω, X k ω ^ 2 ∂P = ∫ ω, X 0 ω ^ 2 ∂P :=
    ((hX.identDistrib k).comp (measurable_id.pow_const 2)).integral_eq
  rw [hE] at h2
  exact h2

/-- The filtration shifted by one date, `ℱ' k = ℱ (k+1)`. -/
def mdsNextFiltration (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' := fun _ _ hik => ℱ.mono (Nat.succ_le_succ hik)
  le' := fun k => ℱ.le (k + 1)

/-- Hayashi, **Review Question 2.2.7** (p. 108), and Hansen, (14.11), p. 455: for an independent
white noise process `ε` (i.i.d., mean zero), `g_i = ε_i ε_{i−1}` is an m.d.s., with respect to
`σ(ε_0, …, ε_i)` and, by the hint (iterated expectations), with respect to its own past. -/
theorem mds_review_2_2_7 {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : Econometrics.Asymptotics.RandomSample P ε) (hint : Integrable (ε 0) P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) :
    IsMDS P (mdsNextFiltration (pastFiltration ε hε.measurable))
      (fun k ω => ε k ω * ε (k + 1) ω) ∧
    IsMDS P (pastFiltration (fun k ω => ε k ω * ε (k + 1) ω)
      (fun k => (hε.measurable k).mul (hε.measurable (k + 1))))
      (fun k ω => ε k ω * ε (k + 1) ω) := by
  set ℱ := pastFiltration ε hε.measurable
  have hint' : ∀ k, Integrable (ε k) P := fun k => (hε.identDistrib k).integrable_iff.2 hint
  have hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance)
      (mdsNextFiltration ℱ k) P := by
    intro k
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
      (fun i => (hε.measurable i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hε.indep)
      (S := {k + 1}) (T := Set.Iio (k + 1)) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have h1 : IsMDS P (mdsNextFiltration ℱ) (fun k ω => ε k ω * ε (k + 1) ω) := by
    refine mds_of_indep_mul (h := ε) (ε := fun k => ε (k + 1))
      (fun k => (mds_measurable_pastFiltration hε.measurable k).stronglyMeasurable)
      (fun k => (mds_measurable_pastFiltration hε.measurable (k + 1)).stronglyMeasurable)
      (fun k => hint' (k + 1)) (fun k => ?_) hind
      (fun k => by rw [(hε.identDistrib (k + 1)).integral_eq, h0])
    exact (hε.indep.indepFun (Nat.ne_of_lt (Nat.lt_succ_self k))).integrable_mul
      (hint' k) (hint' (k + 1))
  refine ⟨h1, mds_own_past h1 _⟩

/-! ### ARCH(1) (Hayashi (2.2.10)–(2.2.14)) -/

/-- Hayashi, (2.2.10)–(2.2.12), p. 105: in an ARCH(1) process
`g_{k+1} = √(ζ + α g_k²) ε_{k+1}`, with `ε_{k+1}` independent of the information before date
`k+1` and `E ε = 0`, `E[g_{k+1} | ℱ (k+1)] = 0`. -/
theorem mds_arch_condExp {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (hgi : ∀ k, Integrable (g k) P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ) :
    P[g (k + 1) | ℱ (k + 1)] =ᵐ[P] 0 := by
  have hh : StronglyMeasurable[ℱ (k + 1)] fun ω => Real.sqrt (ζ + α * g k ω ^ 2) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((hg k).measurable.pow_const 2)))).stronglyMeasurable
  have e : g (k + 1) = (fun ω => Real.sqrt (ζ + α * g k ω ^ 2)) * ε (k + 1) := by
    funext ω
    exact hrec k ω
  have hprod : Integrable ((fun ω => Real.sqrt (ζ + α * g k ω ^ 2)) * ε (k + 1)) P := by
    rw [← e]
    exact hgi (k + 1)
  have h1 := condExp_mul_of_stronglyMeasurable_left hh hprod (hεi (k + 1))
  have h2 : P[ε (k + 1) | ℱ (k + 1)] =ᵐ[P] fun _ => ∫ ω, ε (k + 1) ω ∂P :=
    condExp_indep_eq (hε (k + 1)).comap_le (ℱ.le (k + 1))
      (comap_measurable (ε (k + 1))).stronglyMeasurable (hind k)
  rw [e]
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, hε0, mul_zero]
  rfl

/-- Hayashi, (2.2.13), p. 105: in an ARCH(1) process with `ζ ≥ 0`, `α ≥ 0` and `E ε² = 1`, the
conditional second moment is `E[g_{k+1}² | ℱ (k+1)] = ζ + α g_k²` (own conditional
heteroskedasticity). -/
theorem mds_arch_condExp_sq {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεL : ∀ k, MemLp (ε k) 2 P) (hε2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1)
    (hgL : ∀ k, MemLp (g k) 2 P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ) :
    P[fun ω => g (k + 1) ω ^ 2 | ℱ (k + 1)] =ᵐ[P] fun ω => ζ + α * g k ω ^ 2 := by
  have hh : StronglyMeasurable[ℱ (k + 1)] fun ω => Real.sqrt (ζ + α * g k ω ^ 2) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((hg k).measurable.pow_const 2)))).stronglyMeasurable
  have e : (fun ω => g (k + 1) ω ^ 2) =
      fun ω => (Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) ^ 2 := by
    funext ω
    rw [hrec k ω]
  have hprod : Integrable (fun ω => (Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) ^ 2) P := by
    rw [← e]
    exact (hgL (k + 1)).integrable_sq
  have h := mds_condExp_sq_indep_mul (k := k + 1) hh (hε (k + 1)) (hεL (k + 1)).integrable_sq
    hprod (hind k)
  rw [e]
  filter_upwards [h] with ω hω
  rw [hω, hε2, mul_one, Real.sq_sqrt (add_nonneg hζ (mul_nonneg hα (sq_nonneg _)))]

/-- Hayashi, (2.2.14), p. 105: in a stationary ARCH(1) process (`E g_{k+1}² = E g_k²`) with
`α ≠ 1`, the unconditional second moment is `E g² = ζ / (1 − α)`. The book states the
stationarity condition as `|α| < 1`; the model needs `α ≥ 0` (so that `ζ + α g² ≥ 0`), and
the formula needs only `α ≠ 1`. -/
theorem mds_arch_second_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    (hα1 : α ≠ 1) (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεL : ∀ k, MemLp (ε k) 2 P) (hε2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1)
    (hgL : ∀ k, MemLp (g k) 2 P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ)
    (hstat : ∫ ω, g (k + 1) ω ^ 2 ∂P = ∫ ω, g k ω ^ 2 ∂P) :
    ∫ ω, g k ω ^ 2 ∂P = ζ / (1 - α) := by
  have h := mds_arch_condExp_sq hζ hα hg hε hind hεL hε2 hgL hrec k
  have hE : ∫ ω, g (k + 1) ω ^ 2 ∂P = ζ + α * ∫ ω, g k ω ^ 2 ∂P := by
    rw [← integral_condExp (ℱ.le (k + 1)), integral_congr_ae h,
      integral_add (integrable_const _) ((hgL k).integrable_sq.const_mul α), integral_const,
      integral_const_mul]
    simp
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  rw [eq_div_iff h1]
  linarith

/-- Non-vacuity of the ARCH(1) results: for an i.i.d. sequence `ε` with mean `0` and unit
variance and any `ζ ≥ 0`, `g_k = √ζ ε_k` is an ARCH(1) process with `α = 0` with respect to the
own past of `ε`, so all hypotheses of `mds_arch_condExp_sq` hold. -/
theorem mds_arch_instance {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : Econometrics.Asymptotics.RandomSample P ε) (hL : MemLp (ε 0) 2 P) (ζ : ℝ) :
    (∀ k, StronglyMeasurable[pastFiltration ε hε.measurable (k + 1)]
      (fun ω => Real.sqrt ζ * ε k ω)) ∧
    (∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance)
      (pastFiltration ε hε.measurable (k + 1)) P) ∧
    (∀ k, MemLp (fun ω => Real.sqrt ζ * ε k ω) 2 P) ∧
    ∀ k ω, Real.sqrt ζ * ε (k + 1) ω =
      Real.sqrt (ζ + 0 * (Real.sqrt ζ * ε k ω) ^ 2) * ε (k + 1) ω := by
  refine ⟨fun k => (measurable_const.mul
    (mds_measurable_pastFiltration hε.measurable k)).stronglyMeasurable, fun k => ?_,
    fun k => ((hε.identDistrib k).memLp_iff.2 hL).const_mul _, fun k ω => by simp⟩
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
    (fun i => (hε.measurable i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hε.indep)
    (S := {k + 1}) (T := Set.Iio (k + 1)) (Set.disjoint_singleton_left.2 (by simp))
  rwa [iSup_singleton] at h

/-! ### Martingales -/

/-- Hayashi, p. 104 ("the cumulative sum created from a martingale difference sequence is a
martingale"), Hansen, p. 455: the partial sums `S_n = Σ_{k<n} g_k` of an m.d.s. form a
martingale. -/
theorem mds_partialSum_martingale {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) :
    Martingale (fun n ω => ∑ k ∈ Finset.range n, g k ω) ℱ P := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_)
    (fun n => integrable_finsetSum _ fun k _ => h.2.1 k) (fun n => ?_)
  · refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    exact (h.1 k).mono (ℱ.mono (Finset.mem_range.1 hk))
  · have e : ((fun ω => ∑ k ∈ Finset.range (n + 1), g k ω) -
        fun ω => ∑ k ∈ Finset.range n, g k ω) = g n := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [e]
    exact h.2.2 n

/-- Hayashi, **Review Question 2.2.6** (p. 108), and p. 104: the first differences
`g_k = z_{k+1} − z_k` of a martingale form an m.d.s. -/
theorem mds_of_martingale {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → ℝ} (hz : Martingale z ℱ P) :
    IsMDS P ℱ (fun k => z (k + 1) - z k) := by
  refine ⟨fun k => (hz.stronglyAdapted (k + 1)).sub
      ((hz.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k))),
    fun k => (hz.integrable (k + 1)).sub (hz.integrable k), fun k => ?_⟩
  have h1 := condExp_sub (hz.integrable (k + 1)) (hz.integrable k) (ℱ k)
  have h2 := hz.condExp_ae_eq (Nat.le_succ k)
  have h3 : P[z k | ℱ k] = z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hz.stronglyAdapted k) (hz.integrable k)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.sub_apply, hω2, h3, sub_self]
  rfl

/-- Hayashi, **Review Question 2.2.3** (p. 108), no anticipated changes in martingales: for a
martingale `x` with respect to `ℱ`, `E(x_{i+j} | ℱ i) = x_i` and
`E(x_{i+j+1} − x_{i+j} | ℱ i) = 0` for all `j ≥ 0`. -/
theorem mds_review_2_2_3 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → ℝ} (hx : Martingale x ℱ P) (i j : ℕ) :
    P[x (i + j) | ℱ i] =ᵐ[P] x i ∧ P[x (i + j + 1) - x (i + j) | ℱ i] =ᵐ[P] 0 := by
  refine ⟨hx.condExp_ae_eq (Nat.le_add_right i j), ?_⟩
  have h1 := condExp_sub (hx.integrable (i + j + 1)) (hx.integrable (i + j)) (ℱ i)
  have h2 := hx.condExp_ae_eq (show i ≤ i + j + 1 by omega)
  have h3 := hx.condExp_ae_eq (Nat.le_add_right i j)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [hω1, Pi.sub_apply, hω2, hω3, sub_self]
  rfl

/-- Hayashi, **Review Question 2.2.8** (p. 108), revision of expectations: for integrable `y_k`,
the revisions `r_k = E(y_{k+1} | ℱ (k+1)) − E(y_{k+1} | ℱ k)` (the change in the forecast of
`y_{k+1}` when one more observation is added to the information set) form an m.d.s. With
`ℱ = pastFiltration y` these are Hayashi's `r_{i1}`. -/
theorem mds_review_2_2_8 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {y : ℕ → Ω → ℝ} :
    IsMDS P ℱ (fun k => P[y (k + 1) | ℱ (k + 1)] - P[y (k + 1) | ℱ k]) := by
  refine ⟨fun k => stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    fun k => integrable_condExp.sub integrable_condExp, fun k => ?_⟩
  have h1 := condExp_sub (integrable_condExp (μ := P) (m := ℱ (k + 1)) (f := y (k + 1)))
    (integrable_condExp (μ := P) (m := ℱ k) (f := y (k + 1))) (ℱ k)
  have h2 : P[P[y (k + 1) | ℱ (k + 1)] | ℱ k] =ᵐ[P] P[y (k + 1) | ℱ k] :=
    condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))
  have h3 : P[P[y (k + 1) | ℱ k] | ℱ k] = P[y (k + 1) | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.sub_apply, hω2, h3, sub_self]
  rfl

/-! ### Random walks -/

/-- Hayashi, (2.2.6), p. 103, and Hansen, Example 14.9 (p. 449): the random walk
`z_n = g_0 + ⋯ + g_{n−1}` (with `z_0 = 0`). -/
def randomWalk (g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, g k ω

/-- Hayashi, (2.2.8), p. 103: a random walk built from an independent white noise process is a
martingale (with respect to the own past of the increments). -/
theorem mds_randomWalk_martingale {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ}
    (hg : Econometrics.Asymptotics.RandomSample P g) (hint : Integrable (g 0) P)
    (h0 : ∫ ω, g 0 ω ∂P = 0) :
    Martingale (randomWalk g) (pastFiltration g hg.measurable) P :=
  mds_partialSum_martingale (mds_of_iid hg hint h0)

/-- Hayashi, Review Question 2.2.5 (p. 108), and Hansen, Example 14.9: the variance of a random
walk grows linearly, `Var(z_n) = n σ²`. -/
theorem mds_randomWalk_variance {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ}
    (hg : Econometrics.Asymptotics.RandomSample P g) (hL : MemLp (g 0) 2 P) (n : ℕ) :
    Var[randomWalk g n; P] = n * Var[g 0; P] := by
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hg.identDistrib k).memLp_iff.2 hL
  have e : randomWalk g n = ∑ k ∈ Finset.range n, g k := by
    funext ω
    simp [randomWalk]
  rw [e, IndepFun.variance_sum (fun k _ => hL' k)
    (fun i _ j _ hij => hg.indep.indepFun hij)]
  simp [(hg.identDistrib _).variance_eq]

/-- Hayashi, **Review Question 2.2.5** (p. 108): a random walk with non-degenerate increments
(`Var g > 0`) is not stationary, neither covariance stationary nor strictly stationary. -/
theorem mds_randomWalk_not_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → ℝ} (hg : Econometrics.Asymptotics.RandomSample P g) (hL : MemLp (g 0) 2 P)
    (hσ : Var[g 0; P] ≠ 0) :
    ¬ IsCovStationary P (randomWalk g) ∧ ¬ IsStrictlyStationary P (randomWalk g) := by
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hg.identDistrib k).memLp_iff.2 hL
  have hzm : ∀ n, Measurable (randomWalk g n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => hg.measurable k
  have hzL : ∀ n, MemLp (randomWalk g n) 2 P := by
    intro n
    have e : randomWalk g n = ∑ k ∈ Finset.range n, g k := by
      funext ω
      simp [randomWalk]
    rw [e]
    exact memLp_finsetSum' _ fun k _ => hL' k
  have hcs : ¬ IsCovStationary P (randomWalk g) := by
    intro h
    have h1 := h.2.2 1 0
    rw [covariance_self (hzm 1).aemeasurable,
      covariance_self (hzm 0).aemeasurable, mds_randomWalk_variance hg hL,
      mds_randomWalk_variance hg hL] at h1
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul] at h1
    exact hσ h1
  exact ⟨hcs, fun h => hcs (covstat_of_stationary hzm h (hzL 0))⟩

/-! ### The hierarchy (2.2.15) -/

/-- Hayashi, (2.2.15), p. 106, "(2) ⇒ (3)", and Hansen p. 474 ("a MDS is white noise"): a
strictly stationary m.d.s. with finite variance is white noise. -/
theorem mds_whiteNoise {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hgm : ∀ k, Measurable (g k))
    (hst : IsStrictlyStationary P g) (hL : MemLp (g 0) 2 P) : IsWhiteNoise P g := by
  have hcs := covstat_of_stationary hgm hst hL
  exact ⟨hcs, mds_integral_eq_zero h, fun j hj => mds_covariance_eq_zero h hcs.1 hj⟩

/-- Hayashi, (2.2.15), p. 106, "(1) ⇒ (2)": an independent white noise process (i.i.d., mean
zero, finite variance) is a stationary m.d.s. with finite variance. -/
theorem mds_stationary_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) :
    IsStrictlyStationary P X ∧ IsMDS P (pastFiltration X hX.measurable) X :=
  ⟨stat_randomSample hX, mds_of_iid hX (hL.integrable one_le_two) h0⟩

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The CLT for ergodic stationary martingale differences (Hayashi §2.2, pp. 106–107; Hansen
§14.11, p. 457)

**Billingsley's CLT** (Hayashi's "Ergodic Stationary Martingale Differences CLT", p. 106) and
Hansen's **Theorem 14.11** (MDS CLT): if `g_t` is a strictly stationary and ergodic martingale
difference sequence with `E(g_t g_t') = Σ` finite, then `√n ḡ = n^{−1/2} Σ_{t<n} g_t →d N(0, Σ)`.

The proof follows the route of Hansen's sketch (p. 501) and Hayashi's reduction (p. 96):
* scalar case (`mdsclt_scalar`): Meyn–Tweedie's martingale CLT `martingale_clt`
  (DynamicProgramming `StochasticStability/LimitTheorems`, McLeish's method) needs
  `(1/n) Σ g_t² → σ²` almost surely, which the ergodic theorem supplies (`ergthm_comp` applied to
  `g²`, a function of the ergodic stationary process), and `Σ_{t<n} E g_t² ≤ C n`, which
  stationarity supplies (`E g_t² = E g_0²`);
* vector case (`theorem_14_11`): every projection `λ'g_t` is a scalar ergodic stationary m.d.s.
  (`mdsclt_comb`, `stat_comp`, `erg_comp`) with variance `λ'Σλ`, and the multivariate
  convergence in distribution theorem (Cramér–Wold) assembles the projections.
* `mdsclt_billingsley`: Hayashi's form `√n ḡ →d N(0, Σ)` with `Σ = E(g g')`
  (`mdsclt_covMat_eq`: the covariance matrix of an m.d.s. is its second-moment matrix), and with
  any limit variable of law `N(0, Σ)`.
* `mdsclt_review_2_2_9`: Hayashi's **Review Question 2.2.9** ("Billingsley is stronger than
  Lindeberg–Lévy"): for an i.i.d. sample, `z_i − μ` is an ergodic stationary m.d.s., so the
  multivariate Lindeberg–Lévy CLT follows from Billingsley's.

Hansen's sketch approximates moment generating functions, which need not exist; the proof here
uses characteristic functions (inside `martingale_clt`). The limit covariance `Σ` may be
singular.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {Ω' : Type*} [MeasurableSpace Ω']
variable {ι : Type*} [Fintype ι]

/-- A linear combination `λ'g_t = Σ_a λ_a g_{t,a}` of the coordinates of a vector m.d.s. is a
scalar m.d.s. -/
theorem mdsclt_comb {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsMDSVec P ℱ g) (t : ι → ℝ) :
    IsMDS P ℱ (fun k ω => ∑ a, t a * g k ω a) := by
  refine ⟨fun k => Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      ((h a).1 k).const_mul (t a),
    fun k => integrable_finsetSum _ fun a _ => ((h a).2.1 k).const_mul (t a), fun k => ?_⟩
  have e : (fun ω => ∑ a, t a * g k ω a) = ∑ a, t a • (fun ω => g k ω a) := by
    funext ω
    simp [Finset.sum_apply]
  change P[(fun ω => ∑ a, t a * g k ω a) | ℱ k] =ᵐ[P] 0
  rw [e]
  refine (condExp_finsetSum (fun a _ => ((h a).2.1 k).smul (t a)) _).trans ?_
  have hz : ∀ a, P[t a • (fun ω => g k ω a) | ℱ k] =ᵐ[P] 0 := by
    intro a
    refine (condExp_smul (t a) _ _).trans ?_
    filter_upwards [(h a).2.2 k] with ω hω
    simp [hω]
  have hall : ∀ᵐ ω ∂P, ∀ a, P[t a • (fun ω => g k ω a) | ℱ k] ω = 0 :=
    ae_all_iff.2 fun a => hz a
  filter_upwards [hall] with ω hω
  simp [Finset.sum_apply, hω]

/-- Billingsley's CLT, scalar case (Hayashi p. 106; Hansen Theorem 14.11 for `m = 1`): if `g_t`
is a strictly stationary, ergodic m.d.s. with `E g_t² = σ² < ∞`, then
`n^{−1/2} Σ_{t<n} g_t →d N(0, σ²)`. -/
theorem mdsclt_scalar {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ g) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∫ ω, g 0 ω ^ 2 ∂P).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, g k ω) atTop
      Z (fun _ => P) Q' := by
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hid : ∀ k, IdentDistrib (g k) (g 0) P P := stat_identDistrib hgm hst
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hid k).memLp_iff.2 hL
  have hvar := (ergthm_comp hgm hst herg (f := fun x => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).1
  refine MeynTweedie.LimitTheorems.martingale_clt hmds.1 hL' hmds.2.2
    (integral_nonneg fun ω => sq_nonneg _) ?_ (C := ∫ ω, g 0 ω ^ 2 ∂P) (fun n => ?_) hZ
  · filter_upwards [hvar] with ω hω
    refine hω.congr fun n => ?_
    simp [sampleMean, div_eq_inv_mul]
  · have hk : ∀ k, ∫ ω, g k ω ^ 2 ∂P = ∫ ω, g 0 ω ^ 2 ∂P := fun k =>
      ((hid k).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm]

omit [Fintype ι] in
/-- The covariance matrix of a square-integrable vector m.d.s. is its second-moment matrix,
`Var(g_t) = E(g_t g_t')` (Hayashi p. 107: "for the same reason, `Σ` also equals
`Var(g_i)`"). -/
theorem mdsclt_covMat_eq {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g) (k : ℕ) :
    covMat P (g k) = Matrix.of fun a b => ∫ ω, g k ω a * g k ω b ∂P := by
  ext a b
  simp only [covMat, Matrix.of_apply, mds_integral_eq_zero (hmds a) k,
    mds_integral_eq_zero (hmds b) k, sub_zero]

/-- Hansen, **Theorem 14.11** (MDS CLT, p. 457), and Hayashi's **Ergodic Stationary Martingale
Differences CLT** (Billingsley, p. 106): if `u_t ∈ ℝ^m` is a strictly stationary and ergodic
martingale difference sequence with `E‖u_t‖² < ∞` and `Σ = E(u_t u_t')`, then
`S_n = n^{−1/2} Σ_{t<n} u_t →d N(0, Σ)` (`Σ` may be singular). -/
theorem theorem_14_11 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g)
    (hgm : ∀ k, Measurable (g k)) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) atTop
      id (fun _ => P) (multivariateGaussian 0 (covMat P (g 0))) := by
  set S := covMat P (g 0) with hSdef
  have hS : S.PosSemidef := clt_covMat_posSemidef hL
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) P := fun n =>
    (show Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) from
      Measurable.const_smul (g := fun ω => ∑ k ∈ Finset.range n, g k ω)
        (Finset.measurable_fun_sum (Finset.range n) fun k _ => hgm k) (√(n : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  set f : EuclideanSpace ℝ ι → ℝ := fun y => ∑ j, t j * y j with hfdef
  have hfm : Measurable f :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (covstat_measurable_coord j)
  set X : ℕ → Ω → ℝ := fun k ω => f (g k ω) with hXdef
  have hXmds : IsMDS P ℱ X := mdsclt_comb hmds (fun j => t j)
  have hmean0 : ∀ j, ∫ ω, g 0 ω j ∂P = 0 := fun j => mds_integral_eq_zero (hmds j) 0
  have hX0L2 : MemLp (X 0) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun j ω => t j * g 0 ω j) fun j _ => (lln_memLp_two_coord hL j).const_mul _
    convert this using 1
    funext ω
    simp [hXdef, hfdef]
  have hX0mean : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [hXdef, hfdef]
    rw [integral_finsetSum _ fun j _ =>
      ((lln_memLp_two_coord hL j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hmean0, mul_zero]
  have hvar : Var[X 0; P] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [variance_of_integral_eq_zero (X := X 0) (hfm.comp (hgm 0)).aemeasurable
      hX0mean, hSdef, clt_covMat_quad hL]
    simp only [hXdef, hfdef, hmean0, sub_zero]
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 Var[X 0; P].toNNReal) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
    have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
    have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
      funext z
      rw [innerSL_apply_apply]
    have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
      have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hc
      rw [hfun', ← hc]
    rw [hm0, hv0, ← hvar, hfun] at hL'
    exact hL'
  have hsq : Var[X 0; P] = ∫ ω, X 0 ω ^ 2 ∂P :=
    variance_of_integral_eq_zero (hfm.comp (hgm 0)).aemeasurable hX0mean
  rw [hsq] at hlaw
  have hclt := mdsclt_scalar hXmds (stat_comp hgm hst hfm) (erg_comp herg hfm) hX0L2 hlaw
  have heq : (fun (n : ℕ) ω => inner ℝ ((√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) t) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
    funext n ω
    rw [inner_smul_left, sum_inner]
    simp only [RCLike.conj_to_real, hXdef, hfdef]
    congr 1
  rw [heq]
  exact hclt

/-- Hayashi's form of Billingsley's CLT (p. 106): `√n ḡ →d N(0, Σ)` with `ḡ = (1/n) Σ g_i` and
`Σ = E(g_i g_i')`, for any limit variable `ξ ~ N(0, Σ)`. -/
theorem mdsclt_billingsley [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g)
    (hgm : ∀ k, Measurable (g k)) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {ξ : Ω' → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (covMat P (g 0))) Q') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean g n ω) atTop ξ
      (fun _ => P) Q' := by
  have h := clt_tendstoInDistribution_congr_law (theorem_14_11 hmds hgm hst herg hL) hξ
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [sampleMean, smul_smul, clt_sqrt_mul_inv]

/-! ### Review Question 2.2.9 -/

/-- Hayashi, **Review Question 2.2.9** (p. 108), "Billingsley is stronger than Lindeberg–Lévy":
for an i.i.d. sequence `z_i ∈ ℝ^ι` with `E‖z‖² < ∞`, `z_i − μ` is an ergodic stationary m.d.s.
(with respect to its own past), so Billingsley's CLT gives `√n (z̄_n − μ) →d N(0, Σ)` with
`Σ = Var(z_i)`, the claim of the Lindeberg–Lévy CLT (F4's `theorem_6_3`). -/
theorem mdsclt_review_2_2_9 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop id
      (fun _ => P) (multivariateGaussian 0 (covMat P (Y 0))) := by
  set μ := ∫ ω', Y 0 ω' ∂P with hμ
  have hint0 : Integrable (Y 0) P := hL.integrable one_le_two
  set g : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω => Y k ω - μ with hg
  have hgS : RandomSample P g := hY.comp (f := fun y => y - μ) (measurable_id.sub_const μ)
  have hgL : MemLp (g 0) 2 P := hL.sub (memLp_const μ)
  obtain ⟨hst, herg⟩ := erg_randomSample hgS
  have hmean : ∀ k a, ∫ ω, g k ω a ∂P = 0 := by
    intro k a
    have hk : Integrable (g k) P :=
      (hgS.identDistrib k).integrable_iff.2 (hgL.integrable one_le_two)
    rw [← clt_integral_euclidean_apply hk a, (hgS.identDistrib k).integral_eq, hg]
    simp only
    rw [integral_sub hint0 (integrable_const μ), integral_const]
    simp [hμ]
  -- `g` is a vector m.d.s. with respect to its own past
  have hmds : IsMDSVec P (pastFiltration g hgS.measurable) g := by
    intro a
    have hca : Measurable fun y : EuclideanSpace ℝ ι => y a := covstat_measurable_coord a
    refine ⟨fun k => (hca.comp (mds_measurable_pastFiltration hgS.measurable k)).stronglyMeasurable,
      fun k => ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp
        ((hgS.identDistrib k).integrable_iff.2 (hgL.integrable one_le_two))), fun k => ?_⟩
    have hind : Indep (MeasurableSpace.comap (g k) inferInstance)
        (pastFiltration g hgS.measurable k) P := by
      have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (g i) inferInstance)
        (fun i => (hgS.measurable i).comap_le) ((iIndepFun_iff_iIndep _ g P).1 hgS.indep)
        (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
      rwa [iSup_singleton] at h
    have hind' : Indep (MeasurableSpace.comap (fun ω => g k ω a) inferInstance)
        (pastFiltration g hgS.measurable k) P := by
      refine indep_of_indep_of_le_left hind ?_
      have : (fun ω => g k ω a) = (fun y : EuclideanSpace ℝ ι => y a) ∘ g k := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hca.comap_le
    have h2 := condExp_indep_eq ((hca.comp (hgS.measurable k)).comap_le)
      ((pastFiltration g hgS.measurable).le k)
      (comap_measurable (fun ω => g k ω a)).stronglyMeasurable hind'
    rw [hmean k a] at h2
    exact h2
  have hcov : covMat P (g 0) = covMat P (Y 0) := by
    ext a b
    simp only [covMat, Matrix.of_apply]
    rw [hmean 0 a, hmean 0 b, ← clt_integral_euclidean_apply hint0 a,
      ← clt_integral_euclidean_apply hint0 b]
    simp only [sub_zero, hg, PiLp.sub_apply]
    rfl
  have h := theorem_14_11 hmds hgS.measurable hst herg hgL
  rw [hcov] at h
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [hg]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsm : sampleMean Y n ω - μ = (n : ℝ)⁻¹ • ∑ s ∈ Finset.range n, (Y s ω - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, sampleMean,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [hsm, smul_smul, clt_sqrt_mul_inv]

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Filters, lag polynomials and their inverses (Hayashi §6.1, pp. 369–375; Hansen §§14.17,
14.22, 14.25, 14.27, pp. 463–476)

A filter `a(L) = a₀ + a₁L + a₂L² + ⋯` is a real sequence `a : ℕ → ℝ`; the product of filters is
the convolution (6.1.12), which is the multiplication of formal power series
(`PowerSeries.mk a`). This module is deterministic; applying filters to processes is
`LinearProcess`.

* `filtConv`: Hayashi's convolution (6.1.12) `δ_j = Σ_{k+l=j} a_k b_l` (`filt_coeff_mul`), which
  is commutative (Hayashi p. 371, `filt_conv_comm`) and absolutely summable for absolutely
  summable inputs with `Σ δ_j = (Σ a_j)(Σ b_j)` (Hayashi p. 371, citing Fuller;
  `filt_summable_conv`, `filt_tsum_conv`).
* `filtInv`: the inverse filter (6.1.14), defined whenever `a₀ ≠ 0` (`eq_6_1_14`), commuting
  with `a` (`eq_6_1_15a`), with (6.1.15b) (`eq_6_1_15b`) and uniqueness (`filt_inv_unique`);
  `(1 − L)⁻¹ = 1 + L + L² + ⋯` is not absolutely summable (`filt_inv_one_sub_lag`), and
  `(1 − φL)⁻¹ = Σ φʲ Lʲ` ((6.1.20), Review Question 6.1.6, Hansen (14.30): `eq_6_1_20`).
* AR lag polynomials `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` (`arLag`, `arPoly`): the equations (6.1.16)
  for `ψ(L) = φ(L)⁻¹` (`eq_6_1_16`) and the homogeneous difference equation (6.1.17) for
  `j ≥ p` (`eq_6_1_17`, Hansen's recursion for the impulse responses, p. 475); the stability
  condition (6.1.18) (`IsStableAR`) and its equivalent (6.1.18') for the reversed polynomial
  (`eq_6_1_18'`).
* Hansen, **Theorem 14.24** (p. 475): if every root of `α(z)` has `|r| > 1` and `λ` bounds every
  `|r⁻¹|`, then `|b_j| ≤ (j + 1)^p λ^j` for the coefficients of `α(z)⁻¹` (`theorem_14_24`, from
  `filt_inv_coeff_bound` for any real polynomial with `α(0) = 1`), with `Σ|b_j| < ∞`. The proof
  factors `α(z) = Π_ℓ (1 − λ_ℓ z)` over `ℂ`, inverts each factor as a geometric series and bounds
  the coefficients of the product by induction on the number of factors; it gives Hansen's
  bound directly, without the binomial coefficient step.
* Hayashi, **Proposition 6.3** (p. 374) and (6.1.19): under the stability condition there are
  `A > 0` and `0 < b < 1` with `|ψ_j| < A bʲ`, so `ψ` is absolutely summable (`prop_6_3`); the
  lemma of Analytical Exercise 4(c) (`exercise_6_4_c`); the ARMA filter `φ(L)⁻¹θ(L)`
  (Hayashi Prop 6.5(a), Hansen Thm 14.25) is geometrically bounded too (`filt_arma_geom`,
  `filt_arma_bound`).
* The AR(1) illustration after Proposition 6.3 sets "`A = 1.1` and `b = φ`"; `b` must be `|φ|`
  (`filt_ar1_geom`, `filt_ar1_b_neg`; correction in `docs/corrections.md`).
-/

namespace Econometrics.ErgodicStationary

open Filter Topology

/-! ### Convolution and inverses -/

/-- Hayashi, (6.1.12), p. 370: the convolution `δ_j = α₀β_j + α₁β_{j−1} + ⋯ + α_jβ₀` of two
sequences, the coefficients of the product filter `δ(L) = α(L)β(L)`. -/
noncomputable def filtConv (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ kl ∈ Finset.antidiagonal j, a kl.1 * b kl.2

/-- The unit filter `1` (`δ₀ = 1`, `δ_j = 0` for `j ≥ 1`). -/
def filtOne (j : ℕ) : ℝ := if j = 0 then 1 else 0

/-- Hayashi, (6.1.14), p. 371: the coefficients of the inverse filter `α(L)⁻¹` (the inverse of
the formal power series; it is the inverse filter when `α₀ ≠ 0`, `eq_6_1_14`). -/
noncomputable def filtInv (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j (PowerSeries.mk a)⁻¹

/-- The product of filters is the product of power series. -/
theorem filt_coeff_mul (a b : ℕ → ℝ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.mk a * PowerSeries.mk b) = filtConv a b j := by
  simp [filtConv, PowerSeries.coeff_mul]

/-- The filter of a convolution is the product of the filters. -/
theorem filt_mk_conv (a b : ℕ → ℝ) :
    PowerSeries.mk (filtConv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext j
  rw [PowerSeries.coeff_mk, filt_coeff_mul]

/-- The unit filter is the power series `1`. -/
theorem filt_mk_one : PowerSeries.mk filtOne = 1 := by
  ext j
  simp [filtOne, PowerSeries.coeff_one]

/-- Hayashi, p. 371: filters are commutative, `α(L)β(L) = β(L)α(L)`. -/
theorem filt_conv_comm (a b : ℕ → ℝ) : filtConv a b = filtConv b a := by
  funext j
  rw [← filt_coeff_mul, mul_comm, filt_coeff_mul]

/-- Products of filters are associative. -/
theorem filt_conv_assoc (a b c : ℕ → ℝ) :
    filtConv (filtConv a b) c = filtConv a (filtConv b c) := by
  funext j
  rw [← filt_coeff_mul, filt_mk_conv, ← filt_coeff_mul, filt_mk_conv, mul_assoc]

/-- Hayashi, p. 371 (citing Fuller, p. 30): the convolution of two absolutely summable
sequences is absolutely summable. -/
theorem filt_summable_conv {a b : ℕ → ℝ} (ha : Summable fun j => |a j|)
    (hb : Summable fun j => |b j|) : Summable fun j => |filtConv a b j| := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := a) (g := b)
    (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)
  simpa [Real.norm_eq_abs, filtConv] using h

/-- The sum of the coefficients of a product filter, `δ(1) = α(1)β(1)`. -/
theorem filt_tsum_conv {a b : ℕ → ℝ} (ha : Summable fun j => |a j|)
    (hb : Summable fun j => |b j|) : ∑' j, filtConv a b j = (∑' j, a j) * ∑' j, b j := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)]
  rfl

/-- Hayashi, (6.1.14), p. 371: if `α₀ ≠ 0`, `α(L)α(L)⁻¹ = 1`. -/
theorem eq_6_1_14 {a : ℕ → ℝ} (ha : a 0 ≠ 0) : filtConv a (filtInv a) = filtOne := by
  funext j
  have h := PowerSeries.mul_inv_cancel (PowerSeries.mk a) (by simpa using ha)
  rw [← filt_coeff_mul]
  have e : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
    ext n
    simp [filtInv]
  rw [e, h, ← filt_mk_one, PowerSeries.coeff_mk]

/-- Hayashi, (6.1.15a), p. 372: inverses are commutative, `α(L)⁻¹α(L) = 1`. -/
theorem eq_6_1_15a {a : ℕ → ℝ} (ha : a 0 ≠ 0) : filtConv (filtInv a) a = filtOne := by
  rw [filt_conv_comm, eq_6_1_14 ha]

/-- The inverse filter as a power series. -/
theorem filt_mk_inv (a : ℕ → ℝ) : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
  ext n
  simp [filtInv]

/-- Uniqueness of the inverse: if `α(L)β(L) = 1` then `β(L) = α(L)⁻¹`. -/
theorem filt_inv_unique {a b : ℕ → ℝ} (h : filtConv a b = filtOne) : b = filtInv a := by
  have h1 : PowerSeries.mk a * PowerSeries.mk b = 1 := by
    rw [← filt_mk_conv, h, filt_mk_one]
  have ha : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h2 : PowerSeries.mk b = (PowerSeries.mk a)⁻¹ := by
    rw [← one_mul (PowerSeries.mk b), ← PowerSeries.inv_mul_cancel _ ha, mul_assoc, h1,
      mul_one]
  funext j
  rw [← PowerSeries.coeff_mk j b, h2]
  rfl

/-- Hayashi, (6.1.15b), p. 372 (Review Question 6.1.3): if `α₀ ≠ 0` and `β₀ ≠ 0`, then
`α(L)β(L) = δ(L)` iff `β(L) = α(L)⁻¹δ(L)`, iff `α(L) = δ(L)β(L)⁻¹`. -/
theorem eq_6_1_15b {a b d : ℕ → ℝ} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    (filtConv a b = d ↔ b = filtConv (filtInv a) d) ∧
      (filtConv a b = d ↔ a = filtConv d (filtInv b)) := by
  have ha' : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by simpa using ha
  have hb' : PowerSeries.constantCoeff (PowerSeries.mk b) ≠ 0 := by simpa using hb
  have key : ∀ u v : ℕ → ℝ, (u = v ↔ PowerSeries.mk u = PowerSeries.mk v) := by
    intro u v
    constructor
    · rintro rfl
      rfl
    · intro h
      funext j
      rw [← PowerSeries.coeff_mk j u, h, PowerSeries.coeff_mk]
  rw [key, key b, key a, filt_mk_conv, filt_mk_conv, filt_mk_conv, filt_mk_inv, filt_mk_inv]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← h, ← mul_assoc, PowerSeries.inv_mul_cancel _ ha', one_mul]
  · rw [h, ← mul_assoc, PowerSeries.mul_inv_cancel _ ha', one_mul]
  · rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ hb', mul_one]
  · rw [h, mul_assoc, PowerSeries.inv_mul_cancel _ hb', mul_one]

/-- `(1 − cX) Σ cⁿXⁿ = 1` in any commutative ring. -/
theorem filt_one_sub_mul_geom {R : Type*} [CommRing R] (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp [PowerSeries.coeff_one]
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp [pow_succ']

/-! ### AR lag polynomials -/

/-- The coefficients of the AR lag polynomial `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` (Hayashi (6.1.18),
p. 373; Hansen (14.39), p. 474). -/
def arLag (p : ℕ) (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ p then -φ j else 0

/-- The AR polynomial `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p` (Hayashi (6.1.18); Hansen (14.39)). -/
noncomputable def arPoly (p : ℕ) (φ : ℕ → ℝ) : Polynomial ℝ :=
  1 - ∑ i ∈ Finset.Icc 1 p, Polynomial.C (φ i) * Polynomial.X ^ i

/-- Hayashi, (6.1.18), p. 373 (the stability condition) and Hansen, p. 474 (the stationarity
condition): every root of `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p` lies outside the unit circle. -/
def IsStableAR (p : ℕ) (φ : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → 1 < ‖z‖

/-- The coefficients of `arPoly` are `arLag`. -/
theorem filt_arPoly_coeff (p : ℕ) (φ : ℕ → ℝ) (j : ℕ) : (arPoly p φ).coeff j = arLag p φ j := by
  simp only [arPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, arLag]
  rw [Finset.sum_ite_eq]
  by_cases h0 : j = 0
  · subst h0
    simp
  · have h0' : (0 : ℕ) ≠ j := fun h => h0 h.symm
    by_cases hp : j ≤ p
    · have hm : j ∈ Finset.Icc 1 p := Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, hp⟩
      simp [h0, hp, hm]
    · have hm : j ∉ Finset.Icc 1 p := fun h => hp (Finset.mem_Icc.1 h).2
      simp [h0, hp, hm]

/-- The AR polynomial evaluated at a complex number. -/
theorem filt_arPoly_eval (p : ℕ) (φ : ℕ → ℝ) (z : ℂ) :
    ((arPoly p φ).map Complex.ofRealHom).eval z = 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i := by
  simp [arPoly, Polynomial.map_sub, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- The AR polynomial has degree at most `p`. -/
theorem filt_arPoly_natDegree (p : ℕ) (φ : ℕ → ℝ) : (arPoly p φ).natDegree ≤ p := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [filt_arPoly_coeff, arLag]
  have h1 : N ≠ 0 := by omega
  have h2 : ¬ N ≤ p := by omega
  simp [h1, h2]

/-- Hayashi, (6.1.16), p. 373: the coefficients of `ψ(L) = φ(L)⁻¹` solve the system
`φ(L)ψ(L) = 1`, which gives `ψ₀ = 1`, `ψ₁ = φ₁`, `ψ₂ = φ₂ + φ₁²`, etc. -/
theorem eq_6_1_16 (p : ℕ) (φ : ℕ → ℝ) :
    filtConv (arLag p φ) (filtInv (arLag p φ)) = filtOne ∧ filtInv (arLag p φ) 0 = 1 ∧
      (1 ≤ p → filtInv (arLag p φ) 1 = φ 1) ∧
      (2 ≤ p → filtInv (arLag p φ) 2 = φ 2 + φ 1 ^ 2) := by
  have h0 : arLag p φ 0 ≠ 0 := by simp [arLag]
  have hc := eq_6_1_14 h0
  set ψ := filtInv (arLag p φ) with hψ
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  simp only [filtConv, filtOne, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero] at e0 e1 e2
  simp only [arLag] at e0 e1 e2
  have h0' : ψ 0 = 1 := by simpa using e0
  refine ⟨hc, h0', fun hp => ?_, fun hp => ?_⟩
  · have hp1 : (1 : ℕ) ≤ p := hp
    have e1' : ψ 1 + -φ 1 * ψ 0 = 0 := by simpa [hp1] using e1
    rw [h0'] at e1'
    linarith
  · have hp1 : (1 : ℕ) ≤ p := by omega
    have hp2 : (2 : ℕ) ≤ p := hp
    have e1' : ψ 1 + -φ 1 * ψ 0 = 0 := by simpa [hp1] using e1
    have e2' : ψ 2 + -φ 1 * ψ 1 + -φ 2 * ψ 0 = 0 := by simpa [hp1, hp2, add_assoc] using e2
    rw [h0'] at e1' e2'
    have h1' : ψ 1 = φ 1 := by linarith
    rw [h1'] at e2'
    linear_combination e2'

/-- Hayashi, (6.1.17), p. 373, and Hansen's recursion for the impulse responses (p. 475): for
`j ≥ p` (and `j ≥ 1`) the coefficients of `ψ(L) = φ(L)⁻¹` follow the homogeneous difference equation
`ψ_j = φ₁ψ_{j−1} + ⋯ + φ_pψ_{j−p}` (here `i + 1` runs over `1, …, p`). -/
theorem eq_6_1_17 (p : ℕ) (φ : ℕ → ℝ) {j : ℕ} (hj : p ≤ j) (hj0 : j ≠ 0) :
    filtInv (arLag p φ) j =
      ∑ i ∈ Finset.range p, φ (i + 1) * filtInv (arLag p φ) (j - (i + 1)) := by
  have h0 : arLag p φ 0 ≠ 0 := by simp [arLag]
  set ψ := filtInv (arLag p φ) with hψ
  have hc := congrFun (eq_6_1_14 h0) j
  rw [filtConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hsub : ∑ k ∈ Finset.range (j + 1), arLag p φ k * ψ (j - k) =
      ∑ k ∈ Finset.range (p + 1), arLag p φ k * ψ (j - k) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    have : ¬ k < p + 1 := fun h => hk (Finset.mem_range.2 h)
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]
  rw [hsub, Finset.sum_range_succ'] at hc
  have hrest : ∑ k ∈ Finset.range p, arLag p φ (k + 1) * ψ (j - (k + 1)) =
      -∑ i ∈ Finset.range p, φ (i + 1) * ψ (j - (i + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    simp [arLag, show k + 1 ≤ p by omega]
  rw [hrest] at hc
  simp only [filtOne, hj0, ↓reduceIte, arLag, Nat.sub_zero, one_mul] at hc
  linarith

/-- The geometric inverse as a filter identity: `(1 − φL)(1 + φL + φ²L² + ⋯) = 1`. -/
theorem filt_conv_ar1_geom (φ : ℝ) : filtConv (arLag 1 fun _ => φ) (fun j => φ ^ j) = filtOne := by
  have e : PowerSeries.mk (arLag 1 fun _ => φ) = 1 - PowerSeries.C φ * PowerSeries.X := by
    ext n
    rcases n with _ | _ | n
    · simp [arLag]
    · simp [arLag, PowerSeries.coeff_one]
    · rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp [arLag]
  funext j
  rw [← filt_coeff_mul, e, filt_one_sub_mul_geom, ← filt_mk_one, PowerSeries.coeff_mk]

/-- Hayashi, (6.1.20), p. 374, Review Question 6.1.6, and Hansen (14.30), p. 469:
`(1 − φL)⁻¹ = 1 + φL + φ²L² + ⋯`. -/
theorem eq_6_1_20 (φ : ℝ) : filtInv (arLag 1 fun _ => φ) = fun j => φ ^ j :=
  (filt_inv_unique (filt_conv_ar1_geom φ)).symm

/-- Hayashi, p. 372: the inverse of `1 − L` is `1 + L + L² + ⋯`, whose coefficients are not
absolutely summable ("an inverse filter may not be absolutely summable"). -/
theorem filt_inv_one_sub_lag :
    filtInv (arLag 1 fun _ => 1) = (fun _ => 1) ∧
      ¬ Summable fun j => |filtInv (arLag 1 fun _ => (1 : ℝ)) j| := by
  have h := eq_6_1_20 1
  simp only [one_pow] at h
  refine ⟨h, fun hs => ?_⟩
  rw [h] at hs
  have := hs.tendsto_atTop_zero
  simp only [abs_one] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-! ### Stability and the reversed polynomial -/

/-- Hayashi, (6.1.18'), p. 374: for `φ_p ≠ 0`, the stability condition (6.1.18) (roots of
`φ(z)` outside the unit circle) is equivalent to: every root of
`z^p − φ₁z^{p−1} − ⋯ − φ_{p−1}z − φ_p` lies inside the unit circle. -/
theorem eq_6_1_18' {p : ℕ} {φ : ℕ → ℝ} (hp : φ p ≠ 0) :
    IsStableAR p φ ↔ ∀ z : ℂ, z ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ (p - i) = 0 →
      ‖z‖ < 1 := by
  have key : ∀ z : ℂ, z ≠ 0 → z ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ (p - i) =
      z ^ p * (1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z⁻¹ ^ i) := by
    intro z hz
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Icc.1 hi).2
    rw [inv_pow, mul_left_comm, pow_sub₀ _ hz hi']
  constructor
  · intro hs z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0
        simp at hz
      · have : ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * (0 : ℂ) ^ (p - i) = φ p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro b hb hbp
            have := (Finset.mem_Icc.1 hb).2
            rw [zero_pow (by omega), mul_zero]
          · intro h
            exact absurd (Finset.mem_Icc.2 ⟨h0, le_rfl⟩) h
        rw [this, zero_pow h0.ne', zero_sub, neg_eq_zero] at hz
        exact hp (by exact_mod_cast hz)
    rw [key z hz0] at hz
    have h2 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz0)
    have h3 := hs z⁻¹ h2
    rw [norm_inv] at h3
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have := (one_lt_inv₀ hpos).1 h3
    exact this
  · intro hs z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * (0 : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [zero_pow (by have := (Finset.mem_Icc.1 hi).1; omega), mul_zero]
      rw [this, sub_zero] at hz
      exact one_ne_zero hz
    have hz' : z⁻¹ ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z⁻¹ ^ (p - i) = 0 := by
      rw [key z⁻¹ (inv_ne_zero hz0), inv_inv, hz, mul_zero]
    have h3 := hs z⁻¹ hz'
    rw [norm_inv] at h3
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact (inv_lt_one₀ hpos).1 h3

/-! ### Hansen's coefficient bound (Theorem 14.24) -/

/-- The coefficients of `Π_{μ ∈ s} (1 + μz + μ²z² + ⋯)` are bounded by `(j + 1)^{|s|} λ^j` when
every `|μ| ≤ λ`. -/
theorem filt_coeff_prod_geom_le (s : Multiset ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : ∀ μ ∈ s, ‖μ‖ ≤ lam) (j : ℕ) :
    ‖PowerSeries.coeff j (s.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖ ≤
      ((j : ℝ) + 1) ^ Multiset.card s * lam ^ j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, PowerSeries.coeff_one, Multiset.card_zero,
      pow_zero, one_mul]
    split_ifs with h
    · subst h
      simp
    · simpa using pow_nonneg hlam j
  | cons μ t ih =>
    have hμ : ‖μ‖ ≤ lam := hs μ (Multiset.mem_cons_self μ t)
    have ht : ∀ ν ∈ t, ‖ν‖ ≤ lam := fun ν hν => hs ν (Multiset.mem_cons_of_mem hν)
    rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_mul, Multiset.card_cons]
    calc ‖∑ kl ∈ Finset.antidiagonal j, PowerSeries.coeff kl.1 (PowerSeries.mk fun n => μ ^ n) *
          PowerSeries.coeff kl.2 (t.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖
        ≤ ∑ kl ∈ Finset.antidiagonal j, ((j : ℝ) + 1) ^ Multiset.card t * lam ^ j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl => ?_)
          have hkl' := Finset.mem_antidiagonal.1 hkl
          rw [norm_mul, PowerSeries.coeff_mk, norm_pow]
          have h1 := ih ht kl.2
          have h2 : ((kl.2 : ℝ) + 1) ^ Multiset.card t ≤ ((j : ℝ) + 1) ^ Multiset.card t := by
            gcongr
            exact_mod_cast (show kl.2 ≤ j by omega)
          calc ‖μ‖ ^ kl.1 * ‖PowerSeries.coeff kl.2
                (t.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖
              ≤ lam ^ kl.1 * (((kl.2 : ℝ) + 1) ^ Multiset.card t * lam ^ kl.2) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμ _) h1 (norm_nonneg _)
                  (pow_nonneg hlam _)
            _ ≤ lam ^ kl.1 * (((j : ℝ) + 1) ^ Multiset.card t * lam ^ kl.2) := by
                gcongr
            _ = ((j : ℝ) + 1) ^ Multiset.card t * lam ^ j := by
                rw [← hkl', pow_add]
                ring
      _ = ((j : ℝ) + 1) ^ (Multiset.card t + 1) * lam ^ j := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
          push_cast
          ring

/-- A product of linear factors with nonzero roots, normalised to constant term `1`:
`Π (X − r) = (Π (−r)) Π (1 − r⁻¹X)`. -/
theorem filt_prod_X_sub_C (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod =
      Polynomial.C (s.map fun r => -r).prod *
        ((s.map fun r => r⁻¹).map fun μ => 1 - Polynomial.C μ * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    have hr : r ≠ 0 := hs r (Multiset.mem_cons_self r t)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Polynomial.C_mul]
    have e : Polynomial.X - Polynomial.C r =
        Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr,
        Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [e]
    ring

/-- Hansen, Theorem 14.24 (p. 475), for any real polynomial `α` with `α(0) = 1`: if `λ ≥ 0`
bounds `|r⁻¹|` for every complex root `r` of `α`, the coefficients `b_j` of `α(z)⁻¹` satisfy
`|b_j| ≤ (j + 1)^{deg α} λ^j`. -/
theorem filt_inv_coeff_bound {a : Polynomial ℝ} (ha : a.coeff 0 = 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (hroots : ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → ‖z‖⁻¹ ≤ lam) (j : ℕ) :
    |filtInv (fun n => a.coeff n) j| ≤ ((j : ℝ) + 1) ^ a.natDegree * lam ^ j := by
  set α := a.map Complex.ofRealHom with hαdef
  have hα0 : α.coeff 0 = 1 := by simp [hαdef, ha]
  have hroot0 : ∀ r ∈ α.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have h := (Polynomial.mem_roots'.1 hr).2
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hα0] at h
    exact one_ne_zero h
  have hcard : Multiset.card α.roots = α.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfact := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [filt_prod_X_sub_C _ hroot0] at hfact
  set Q := ((α.roots.map fun r => r⁻¹).map fun μ => 1 - Polynomial.C μ * Polynomial.X).prod
    with hQ
  have hQ0 : Q.eval 0 = 1 := by
    rw [hQ, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hαQ : α = Q := by
    have hc : α.leadingCoeff * (α.roots.map fun r => -r).prod = 1 := by
      have := congrArg (Polynomial.eval 0) hfact
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        hQ0, mul_one, ← Polynomial.coeff_zero_eq_eval_zero, hα0] at this
      exact this
    rw [← hfact, ← mul_assoc, ← Polynomial.C_mul, hc, Polynomial.C_1, one_mul]
  -- power series
  set G : PowerSeries ℂ :=
    ((α.roots.map fun r => r⁻¹).map fun μ => PowerSeries.mk fun n => μ ^ n).prod with hG
  have hQG : (Q : PowerSeries ℂ) * G = 1 := by
    have hcoe : (Q : PowerSeries ℂ) =
        ((α.roots.map fun r => r⁻¹).map fun μ =>
          (1 - PowerSeries.C μ * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [hQ]
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun μ _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hcoe, hG, ← Multiset.prod_map_mul]
    rw [Multiset.prod_eq_one]
    intro x hx
    obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.1 hx
    exact filt_one_sub_mul_geom μ
  -- the real inverse mapped to `ℂ`
  set b : ℕ → ℝ := fun n => a.coeff n with hb
  have hb0 : PowerSeries.constantCoeff (PowerSeries.mk b) ≠ 0 := by simp [hb, ha]
  have hmap : PowerSeries.map Complex.ofRealHom (PowerSeries.mk b) = (α : PowerSeries ℂ) := by
    ext n
    simp [hb, hαdef, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hM : (α : PowerSeries ℂ) * PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ = 1 := by
    rw [← hmap, ← map_mul, PowerSeries.mul_inv_cancel _ hb0, map_one]
  have hMG : PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ = G := by
    rw [hαQ] at hM
    calc PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹
        = (G * (Q : PowerSeries ℂ)) * PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ := by
          rw [mul_comm G, hQG, one_mul]
      _ = G := by rw [mul_assoc, hM, mul_one]
  have hcoef : ((filtInv b j : ℝ) : ℂ) = PowerSeries.coeff j G := by
    rw [← hMG, PowerSeries.coeff_map]
    rfl
  have hbound := filt_coeff_prod_geom_le (α.roots.map fun r => r⁻¹) hlam (by
    intro μ hμ
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hμ
    rw [norm_inv]
    exact hroots r (Polynomial.mem_roots'.1 hr).2) j
  rw [← hG, ← hcoef, Complex.norm_real, Real.norm_eq_abs, Multiset.card_map, hcard,
    hαdef, Polynomial.natDegree_map] at hbound
  exact hbound

/-- A polynomial with `α(0) = 1` whose complex roots all lie outside the unit circle has a
`λ < 1` bounding every `|r⁻¹|` (Hansen's `λ = max_j |r_j⁻¹|`, p. 475). -/
theorem filt_exists_lam {a : Polynomial ℝ} (ha : a.coeff 0 = 1)
    (hroots : ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → ‖z‖⁻¹ ≤ lam := by
  classical
  set α := a.map Complex.ofRealHom with hαdef
  have hα : α ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff 0) h
    simp [hαdef, ha] at this
  set S : Finset ℝ := α.roots.toFinset.image fun r => ‖r‖⁻¹ with hS
  have hS1 : ∀ x ∈ S, x < 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    have h1 := hroots r (Polynomial.mem_roots hα |>.1 (Multiset.mem_toFinset.1 hr))
    exact inv_lt_one_of_one_lt₀ h1
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, le_rfl, one_pos, fun z hz => ?_⟩
    have : ‖z‖⁻¹ ∈ S := Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hα).2 hz), rfl⟩
    rw [hE] at this
    simp at this
  · refine ⟨max 0 (S.max' hne), le_max_left _ _, max_lt one_pos (hS1 _ (S.max'_mem hne)),
      fun z hz => ?_⟩
    have : ‖z‖⁻¹ ∈ S := Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hα).2 hz), rfl⟩
    exact (S.le_max' _ this).trans (le_max_right _ _)

/-- `(j + 1)^p λ^j` is bounded by a geometric sequence `A bʲ` for any `b > λ ≥ 0`. -/
theorem filt_pow_mul_lt_geom {lam b : ℝ} (hlam : 0 ≤ lam) (hlb : lam < b) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, ((j : ℝ) + 1) ^ p * lam ^ j < A * b ^ j := by
  have hb : 0 < b := hlam.trans_lt hlb
  set r := lam / b with hr
  have hr0 : 0 ≤ r := div_nonneg hlam hb.le
  have hr1 : |r| < 1 := by
    rw [abs_of_nonneg hr0, div_lt_one hb]
    exact hlb
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one p hr1).bddAbove_range
  have hM' : ∀ j : ℕ, (j : ℝ) ^ p * r ^ j ≤ M := fun j => hM ⟨j, rfl⟩
  refine ⟨2 ^ (p - 1) * (M + 1) + 1, by
    have : 0 ≤ M := (by simpa using hM' 0 : (0 : ℝ) ^ p * 1 ≤ M) |>.trans' (by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp
      · simp [zero_pow h.ne'])
    positivity, fun j => ?_⟩
  have hrj : r ^ j ≤ 1 := pow_le_one₀ hr0 (le_of_lt (by simpa [abs_of_nonneg hr0] using hr1))
  have hadd : ((j : ℝ) + 1) ^ p ≤ 2 ^ (p - 1) * ((j : ℝ) ^ p + 1 ^ p) :=
    add_pow_le (Nat.cast_nonneg j) zero_le_one p
  have hlamj : lam ^ j = r ^ j * b ^ j := by
    rw [hr, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  rw [hlamj, ← mul_assoc]
  have hbj : 0 < b ^ j := pow_pos hb j
  refine mul_lt_mul_of_pos_right ?_ hbj
  calc ((j : ℝ) + 1) ^ p * r ^ j ≤ 2 ^ (p - 1) * ((j : ℝ) ^ p + 1) * r ^ j := by
        rw [one_pow] at hadd
        exact mul_le_mul_of_nonneg_right hadd (pow_nonneg hr0 j)
    _ = 2 ^ (p - 1) * ((j : ℝ) ^ p * r ^ j + r ^ j) := by ring
    _ ≤ 2 ^ (p - 1) * (M + 1) := by
        gcongr
        · exact hM' j
    _ < 2 ^ (p - 1) * (M + 1) + 1 := lt_add_one _

/-- Hayashi, Analytical Exercise 4(c), p. 432: for `0 ≤ δ < 1` and `n ∈ ℕ` there are `A` and `b`
with `δ < b < 1` and `jⁿ δʲ < A bʲ` for all `j`. -/
theorem exercise_6_4_c {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    ∃ A b : ℝ, δ < b ∧ b < 1 ∧ ∀ j : ℕ, (j : ℝ) ^ n * δ ^ j < A * b ^ j := by
  obtain ⟨A, -, hA⟩ := filt_pow_mul_lt_geom h0 (show δ < (δ + 1) / 2 by linarith) n
  refine ⟨A, (δ + 1) / 2, by linarith, by linarith, fun j => ?_⟩
  refine lt_of_le_of_lt ?_ (hA j)
  gcongr
  linarith

/-- Hansen, **Theorem 14.24** (p. 475): if all roots `r` of the autoregressive polynomial
`α(z) = 1 − α₁z − ⋯ − α_pz^p` satisfy `|r| > 1`, then with `λ = max |r⁻¹| < 1` the
coefficients of `b(z) = α(z)⁻¹` satisfy `|b_j| ≤ (j + 1)^p λ^j` and `Σ|b_j| < ∞`. (The bound
holds for every `λ ≥ 0` dominating the `|r⁻¹|`, `filt_inv_coeff_bound`.) -/
theorem theorem_14_24 {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      (∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → ‖z‖⁻¹ ≤ lam) ∧
      (∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j) ∧
      Summable fun j => |filtInv (arLag p φ) j| := by
  have ha : (arPoly p φ).coeff 0 = 1 := by rw [filt_arPoly_coeff]; simp [arLag]
  have hco : (fun n => (arPoly p φ).coeff n) = arLag p φ := funext (filt_arPoly_coeff p φ)
  obtain ⟨lam, h0, h1, hl⟩ := filt_exists_lam ha (fun z hz => hst z (by
    rwa [filt_arPoly_eval] at hz))
  have hbd : ∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j := by
    intro j
    have h := filt_inv_coeff_bound ha h0 hl j
    rw [hco] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 j))
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (filt_arPoly_natDegree p φ)
  refine ⟨lam, h0, h1, fun z hz => hl z (by rwa [filt_arPoly_eval]), hbd, ?_⟩
  obtain ⟨A, -, hA⟩ := filt_pow_mul_lt_geom h0 (show lam < (lam + 1) / 2 by linarith) p
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => (hbd j).trans (hA j).le)
    ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left A)

/-- Hayashi, **Proposition 6.3** (p. 374) and (6.1.19): if `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p`
satisfies the stability condition, the coefficients of `ψ(L) = φ(L)⁻¹` satisfy `|ψ_j| < A bʲ`
for some `A > 0` and `0 < b < 1`, and hence are absolutely summable. -/
theorem prop_6_3 {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ b < 1 ∧ (∀ j : ℕ, |filtInv (arLag p φ) j| < A * b ^ j) ∧
      Summable fun j => |filtInv (arLag p φ) j| := by
  obtain ⟨lam, h0, h1, -, hbd, hsum⟩ := theorem_14_24 hst
  obtain ⟨A, hA0, hA⟩ := filt_pow_mul_lt_geom h0 (show lam < (lam + 1) / 2 by linarith) p
  exact ⟨A, (lam + 1) / 2, hA0, by linarith, by linarith,
    fun j => (hbd j).trans_lt (hA j), hsum⟩

/-! ### ARMA filters -/

/-- The coefficients of the MA lag polynomial `θ(L) = 1 + θ₁L + ⋯ + θ_qL^q` (Hayashi (6.2.9),
p. 380; Hansen (14.43), p. 476). -/
def maLag (q : ℕ) (θ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ q then θ j else 0

/-- A geometrically bounded filter times a filter of finite length is geometrically bounded:
if `|a_j| ≤ A bʲ` and `c_j = 0` for `j > q`, then `|(a c)_j| ≤ A (Σ_{i ≤ q} |c_i| b^{−i}) bʲ`. -/
theorem filt_conv_geom_bound {a c : ℕ → ℝ} {A b : ℝ} (hb : 0 < b)
    (ha : ∀ j, |a j| ≤ A * b ^ j) {q : ℕ} (hc : ∀ j, q < j → c j = 0) (j : ℕ) :
    |filtConv a c j| ≤ A * (∑ i ∈ Finset.range (q + 1), |c i| * (b ^ i)⁻¹) * b ^ j := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg (a 0)).trans (ha 0)
    simpa using this
  set g : ℕ → ℝ := fun l => |c l| * (b ^ l)⁻¹ with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (by positivity))
  calc |filtConv a c j| ≤ ∑ kl ∈ Finset.antidiagonal j, |a kl.1| * |c kl.2| := by
        rw [filtConv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ kl ∈ Finset.antidiagonal j, A * b ^ j * g kl.2 := by
        refine Finset.sum_le_sum fun kl hkl => ?_
        have hkl' := Finset.mem_antidiagonal.1 hkl
        have e : A * b ^ j * g kl.2 = A * b ^ kl.1 * |c kl.2| := by
          simp only [hg, ← hkl', pow_add]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)
    _ = A * b ^ j * ∑ l ∈ Finset.range (j + 1), g l := by
        rw [← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        congr 1
        exact Finset.sum_range_reflect g (j + 1)
    _ ≤ A * b ^ j * ∑ l ∈ Finset.range (q + 1), g l := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ l ∈ Finset.range (j + 1), g l ≤ ∑ l ∈ Finset.range (max j q + 1), g l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.2 (by omega)) fun l _ _ => hg0 l
          _ = ∑ l ∈ Finset.range (q + 1), g l := by
              symm
              refine Finset.sum_subset (Finset.range_subset_range.2 (by omega))
                fun l _ hl => ?_
              have : q < l := by
                have := Finset.mem_range.not.1 hl
                omega
              simp [hg, hc l this]
    _ = A * (∑ i ∈ Finset.range (q + 1), |c i| * (b ^ i)⁻¹) * b ^ j := by ring

/-- Hayashi, **Proposition 6.5(a)** (p. 381), the coefficient part: under the stability condition
the coefficients of `ψ(L) = φ(L)⁻¹θ(L)` are bounded by a geometrically declining sequence and
are absolutely summable. -/
theorem filt_arma_geom {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ b < 1 ∧
      (∀ j : ℕ, |filtConv (filtInv (arLag p φ)) (maLag q θ) j| ≤ A * b ^ j) ∧
      Summable fun j => |filtConv (filtInv (arLag p φ)) (maLag q θ) j| := by
  obtain ⟨A, b, hA, hb0, hb1, hbd, -⟩ := prop_6_3 hst
  have hc : ∀ j, q < j → maLag q θ j = 0 := fun j hj => by
    simp [maLag, show j ≠ 0 by omega, show ¬ j ≤ q by omega]
  set A' := A * ∑ i ∈ Finset.range (q + 1), |maLag q θ i| * (b ^ i)⁻¹ with hA'
  have hbd' := filt_conv_geom_bound hb0 (fun j => (hbd j).le) hc
  refine ⟨A', b, by positivity, hb0, hb1, hbd', ?_⟩
  exact Summable.of_nonneg_of_le (fun j => abs_nonneg _) hbd'
    ((summable_geometric_of_lt_one hb0.le hb1).mul_left A')

/-- Hansen, **Theorem 14.25** (p. 476), the coefficient part: for an ARMA(p, q) with the roots
of `α(z)` outside the unit circle and `0 < λ` bounding their inverses, the coefficients of
`b(z) = α(z)⁻¹θ(z)` satisfy `|b_j| ≤ C (j + 1)^p λ^j`, i.e. `b_j = O(j^p λ^j)`, and are
absolutely summable. -/
theorem filt_arma_bound {p q : ℕ} {φ θ : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hroots : ∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → ‖z‖⁻¹ ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |filtConv (filtInv (arLag p φ)) (maLag q θ) j| ≤ C * (((j : ℝ) + 1) ^ p * lam ^ j) := by
  have ha : (arPoly p φ).coeff 0 = 1 := by rw [filt_arPoly_coeff]; simp [arLag]
  have hco : (fun n => (arPoly p φ).coeff n) = arLag p φ := funext (filt_arPoly_coeff p φ)
  have hbd : ∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j := by
    intro j
    have h := filt_inv_coeff_bound ha hlam.le (fun z hz => hroots z (by
      rwa [filt_arPoly_eval] at hz)) j
    rw [hco] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.le j))
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (filt_arPoly_natDegree p φ)
  set C := ∑ i ∈ Finset.range (q + 1), |maLag q θ i| * (lam ^ i)⁻¹ with hC
  refine ⟨C, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
    (inv_nonneg.2 (pow_nonneg hlam.le _)), fun j => ?_⟩
  have hc : ∀ l, q < l → maLag q θ l = 0 := fun l hl => by
    simp [maLag, show l ≠ 0 by omega, show ¬ l ≤ q by omega]
  set g : ℕ → ℝ := fun l => |maLag q θ l| * (lam ^ l)⁻¹ with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l =>
    mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_nonneg hlam.le _))
  calc |filtConv (filtInv (arLag p φ)) (maLag q θ) j|
      ≤ ∑ kl ∈ Finset.antidiagonal j, |filtInv (arLag p φ) kl.1| * |maLag q θ kl.2| := by
        rw [filtConv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ kl ∈ Finset.antidiagonal j, ((j : ℝ) + 1) ^ p * lam ^ j * g kl.2 := by
        refine Finset.sum_le_sum fun kl hkl => ?_
        have hkl' := Finset.mem_antidiagonal.1 hkl
        have e : ((j : ℝ) + 1) ^ p * lam ^ j * g kl.2 =
            ((j : ℝ) + 1) ^ p * lam ^ kl.1 * |maLag q θ kl.2| := by
          simp only [hg, ← hkl', pow_add]
          field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_right ((hbd _).trans ?_) (abs_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.le _)
        gcongr
        exact_mod_cast (show kl.1 ≤ j by omega)
    _ = ((j : ℝ) + 1) ^ p * lam ^ j * ∑ l ∈ Finset.range (j + 1), g l := by
        rw [← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        congr 1
        exact Finset.sum_range_reflect g (j + 1)
    _ ≤ ((j : ℝ) + 1) ^ p * lam ^ j * C := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ l ∈ Finset.range (j + 1), g l ≤ ∑ l ∈ Finset.range (max j q + 1), g l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.2 (by omega)) fun l _ _ => hg0 l
          _ = C := by
              symm
              refine Finset.sum_subset (Finset.range_subset_range.2 (by omega))
                fun l _ hl => ?_
              have : q < l := by
                have := Finset.mem_range.not.1 hl
                omega
              simp [hc l this]
    _ = C * (((j : ℝ) + 1) ^ p * lam ^ j) := by ring

/-! ### The AR(1) illustration -/

/-- Hayashi, p. 374 (corrected): for `0 < |φ| < 1`, `A = 1.1` and `b = |φ|` give
`0 < b < 1` and `|φʲ| < A bʲ`. -/
theorem filt_ar1_geom {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < 1) :
    0 < |φ| ∧ |φ| < 1 ∧ ∀ j : ℕ, |φ ^ j| < 1.1 * |φ| ^ j := by
  refine ⟨abs_pos.2 h0, h1, fun j => ?_⟩
  rw [abs_pow]
  have : 0 < |φ| ^ j := pow_pos (abs_pos.2 h0) j
  linarith

/-- Hayashi, p. 374: the printed choice `b = φ` violates `0 < b` when `φ < 0` (e.g.
`φ = −1/2`, which satisfies the stability condition `|φ| < 1`). -/
theorem filt_ar1_b_neg : |(-1 / 2 : ℝ)| < 1 ∧ ¬ (0 < (-1 / 2 : ℝ)) := by
  norm_num [abs_of_neg]

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear processes in mean square (Hayashi §§6.1–6.2, pp. 365–379; Hansen §§14.20–14.21,
pp. 464–466)

Filters act on covariance-stationary processes through the Hilbert space `L²(P)`.

* Hilbert-space layer: for a family `X : ℤ → E` in a real inner product space,
  `linFilt h X t = Σ_k h_k X_{t−k}` (a `tsum`). It converges when `h` is absolutely summable and
  `‖X_s‖` is bounded (`linproc_summable`), and inner products pass through it
  (`linproc_inner_left`, `linproc_inner_right`, `linproc_inner`). Filters compose by convolution:
  Hayashi's (6.1.13) `α(L)β(L)x_t = δ(L)x_t` (`eq_6_1_13`).
* `centLift P x hx t ∈ L²(P)` is the class of `x_t − E x_0`; for a covariance-stationary process
  its Gram matrix is the autocovariance, `⟪x̃_s, x̃_r⟫ = γ_{s−r}` (`linproc_gram`).
* `filterProc P h x hx t = (Σ h_k) E x_0 + (the L² limit of Σ_k h_k (x_{t−k} − E x_0))` is
  Hayashi's `h(L)x_t`. Hayashi, **Proposition 6.2** (p. 369; proof deferred to Fuller):
  (a) the partial sums `Σ_{k<n} h_k x_{t−k}` converge in mean square to it and it is
  covariance stationary (`prop_6_2_a`); its autocovariances are
  `γ^y_j = Σ_k Σ_l h_k h_l γ^x_{j−k+l}` (Analytical Exercise 3(b), `exercise_6_3_b`;
  the finite filter of 3(a) is the special case of a finitely supported `h`,
  `exercise_6_3_a`); (b) absolutely summable autocovariances stay absolutely summable
  (`prop_6_2_b`).
* Hayashi, **Proposition 6.1** (p. 367) for white noise `ε` and `y_t = μ + Σ ψ_j ε_{t−j}`:
  (a) mean-square convergence and covariance stationarity, (b) `E y_t = μ` and
  `γ_j = σ² Σ_k ψ_{j+k}ψ_k` (6.1.7), (c) `Σ|γ_j| < ∞` (6.1.8) (`prop_6_1_a`, `prop_6_1_b`,
  `prop_6_1_c`); Hansen's MA(∞) moments (p. 466). Hayashi's footnote 1 says that only part (a)
  survives square summability; in fact (a) and (b) hold for square-summable `ψ`
  (`linproc_ma_sq_summable`, Analytical Exercise 2), while (c) fails:
  `ψ_j = 1/(j+1)` gives `Σ γ_j = ∞` (`linproc_sq_summable_not_abs`).
* MA(q), (6.1.2) and Hansen p. 465: `γ_j = σ² Σ_{k=0}^{q−j} θ_{j+k}θ_k` for `j ≤ q`, `0` for
  `j > q` (`eq_6_1_2`).
* Hayashi, Analytical Exercise 1: mean-square limits are a.s. unique (`exercise_6_1`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Filters in an inner product space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The filtered family `h(L)X_t = Σ_k h_k X_{t−k}` in a real inner product space (Hayashi
(6.1.9), (6.1.11)). -/
noncomputable def linFilt (h : ℕ → ℝ) (X : ℤ → E) (t : ℤ) : E :=
  ∑' k : ℕ, h k • X (t - k)

/-- An absolutely summable filter applied to a bounded family converges (absolutely). -/
theorem linproc_summable [CompleteSpace E] {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    Summable fun k : ℕ => h k • X (t - k) := by
  refine Summable.of_norm_bounded (hh.mul_right C) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX _) (abs_nonneg _)

/-- The norm bound `‖h(L)X_t‖ ≤ (Σ|h_k|) C`. -/
theorem linproc_norm_le [CompleteSpace E] {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    ‖linFilt h X t‖ ≤ (∑' k, |h k|) * C := by
  rw [linFilt, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hh.mul_right C).hasSum fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX _) (abs_nonneg _)

/-- Inner products pass through a convergent filter, on the left. -/
theorem linproc_inner_left {h : ℕ → ℝ} {X : ℤ → E} {t : ℤ}
    (hs : Summable fun k : ℕ => h k • X (t - k)) (v : E) :
    inner ℝ (linFilt h X t) v = ∑' k : ℕ, h k * inner ℝ (X (t - k)) v := by
  rw [real_inner_comm, linFilt]
  have := (innerSL ℝ v).map_tsum hs
  simp only [innerSL_apply_apply] at this
  rw [this]
  refine tsum_congr fun k => ?_
  rw [inner_smul_right, real_inner_comm]

/-- Inner products pass through a convergent filter, on the right. -/
theorem linproc_inner_right {h : ℕ → ℝ} {X : ℤ → E} {t : ℤ}
    (hs : Summable fun k : ℕ => h k • X (t - k)) (v : E) :
    inner ℝ v (linFilt h X t) = ∑' k : ℕ, h k * inner ℝ v (X (t - k)) := by
  rw [real_inner_comm, linproc_inner_left hs]
  exact tsum_congr fun k => by rw [real_inner_comm]

/-- The inner product of two filtered families:
`⟪h(L)X_t, g(L)Y_s⟫ = Σ_k h_k Σ_l g_l ⟪X_{t−k}, Y_{s−l}⟫`. -/
theorem linproc_inner {h g : ℕ → ℝ} {X Y : ℤ → E} {t s : ℤ}
    (hs1 : Summable fun k : ℕ => h k • X (t - k)) (hs2 : Summable fun l : ℕ => g l • Y (s - l)) :
    inner ℝ (linFilt h X t) (linFilt g Y s) =
      ∑' k : ℕ, h k * ∑' l : ℕ, g l * inner ℝ (X (t - k)) (Y (s - l)) := by
  rw [linproc_inner_left hs1]
  exact tsum_congr fun k => by rw [linproc_inner_right hs2]

omit [InnerProductSpace ℝ E] in
/-- Summation over `ℕ × ℕ` by antidiagonals. -/
theorem linproc_tsum_antidiagonal [CompleteSpace E] {F : ℕ × ℕ → E} (hF : Summable F) :
    ∑' p, F p = ∑' n, ∑ kl ∈ Finset.antidiagonal n, F kl := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hF).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

/-- Hayashi, **(6.1.13)**, p. 371: if `α(L)` and `β(L)` are absolutely summable and
`δ(L) = α(L)β(L)`, then `α(L)(β(L)x_t) = δ(L)x_t`, here for any bounded family `x` in a Hilbert
space (in particular `L²`, see `prop_6_2_a`). -/
theorem eq_6_1_13 [CompleteSpace E] {a b : ℕ → ℝ} (ha : Summable fun k => |a k|)
    (hb : Summable fun k => |b k|) {X : ℤ → E} {C : ℝ} (hX : ∀ s, ‖X s‖ ≤ C) (t : ℤ) :
    linFilt a (linFilt b X) t = linFilt (filtConv a b) X t := by
  set F : ℕ × ℕ → E := fun p => (a p.1 * b p.2) • X (t - p.1 - p.2) with hF
  have hg : Summable fun p : ℕ × ℕ => |a p.1| * |b p.2| * C := by
    exact (ha.mul_of_nonneg hb (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right C
  have hFs : Summable F := by
    refine Summable.of_norm_bounded hg fun p => ?_
    rw [hF, norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hX _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlhs : linFilt a (linFilt b X) t = ∑' p, F p := by
    rw [hFs.tsum_prod' fun k => hFs.comp_injective (Prod.mk_right_injective k), linFilt]
    refine tsum_congr fun k => ?_
    rw [linFilt, ← (linproc_summable hb hX (t - k)).tsum_const_smul (a k)]
    refine tsum_congr fun l => ?_
    rw [hF, smul_smul]
  have hrhs : linFilt (filtConv a b) X t = ∑' p, F p := by
    rw [linproc_tsum_antidiagonal hFs, linFilt]
    refine tsum_congr fun n => ?_
    rw [filtConv, Finset.sum_smul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h := Finset.mem_antidiagonal.1 hkl
    rw [hF]
    congr 2
    rw [← h]
    push_cast
    ring
  rw [hlhs, hrhs]

/-! ### The `L²` lift of a covariance-stationary process -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `L²` inner product is `E[vw]`. -/
theorem linproc_inner_eq_integral {P : Measure Ω} (v w : Lp ℝ 2 P) :
    inner ℝ v w = ∫ ω, v ω * w ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp [mul_comm]

/-- The `L²` norm: `‖v‖² = E v²`. -/
theorem linproc_norm_sq_eq_integral {P : Measure Ω} (v : Lp ℝ 2 P) :
    ‖v‖ ^ 2 = ∫ ω, v ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, linproc_inner_eq_integral]
  simp [sq]

/-- The constant `1` as an element of `L²(P)`. -/
noncomputable def l2One (P : Measure Ω) [IsFiniteMeasure P] : Lp ℝ 2 P :=
  (memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)

/-- `E v = ⟪v, 1⟫`. -/
theorem linproc_integral_eq_inner_one {P : Measure Ω} [IsFiniteMeasure P] (v : Lp ℝ 2 P) :
    ∫ ω, v ω ∂P = inner ℝ v (l2One P) := by
  rw [linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := P) (p := 2)] with ω hω
  rw [l2One, hω, mul_one]

/-- The centred `L²` class `x_t − E x_0` of a process with finite second moments. -/
noncomputable def centLift (P : Measure Ω) [IsFiniteMeasure P] (x : ℤ → Ω → ℝ)
    (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) : Lp ℝ 2 P :=
  ((hx t).sub (memLp_const (∫ ω, x 0 ω ∂P))).toLp fun ω => x t ω - ∫ ω, x 0 ω ∂P

/-- The representative of the centred lift. -/
theorem linproc_centLift_ae {P : Measure Ω} [IsFiniteMeasure P] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) :
    centLift P x hx t =ᵐ[P] fun ω => x t ω - ∫ ω, x 0 ω ∂P :=
  ((hx t).sub (memLp_const (∫ ω, x 0 ω ∂P))).coeFn_toLp

/-- The Gram matrix of the centred lift of a covariance-stationary process is its
autocovariance function: `⟪x̃_s, x̃_r⟫ = γ_{s−r}`. -/
theorem linproc_gram {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s r : ℤ) :
    inner ℝ (centLift P x h.1 s) (centLift P x h.1 r) = autocov P x (s - r) := by
  rw [linproc_inner_eq_integral]
  have hc : cov[x s, x r; P] = autocov P x (s - r) := by
    have := h.2.2 r (s - r)
    rwa [add_sub_cancel] at this
  rw [← hc, covariance, h.2.1 s, h.2.1 r]
  refine integral_congr_ae ?_
  filter_upwards [linproc_centLift_ae h.1 s, linproc_centLift_ae h.1 r] with ω h1 h2
  rw [h1, h2]

/-- The centred lift has mean zero. -/
theorem linproc_centLift_inner_one {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s : ℤ) : inner ℝ (centLift P x h.1 s) (l2One P) = 0 := by
  rw [← linproc_integral_eq_inner_one]
  rw [integral_congr_ae (linproc_centLift_ae h.1 s),
    integral_sub ((h.1 s).integrable one_le_two) (integrable_const _), integral_const, h.2.1 s]
  simp

/-- The centred lift has constant norm `‖x̃_s‖ = √γ₀`. -/
theorem linproc_norm_centLift {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → ℝ}
    (h : IsCovStationary P x) (s : ℤ) : ‖centLift P x h.1 s‖ = √(autocov P x 0) := by
  rw [norm_eq_sqrt_real_inner, linproc_gram h, sub_self]

/-- Covariances of `c + v` and `d + w` for mean-zero `v, w ∈ L²` are `⟪v, w⟫`. -/
theorem linproc_cov_const_add {P : Measure Ω} [IsProbabilityMeasure P] (c d : ℝ)
    (v w : Lp ℝ 2 P) (hv : inner ℝ v (l2One P) = 0) (hw : inner ℝ w (l2One P) = 0) :
    cov[fun ω => c + v ω, fun ω => d + w ω; P] = inner ℝ v w := by
  have hv' : ∫ ω, v ω ∂P = 0 := by rw [linproc_integral_eq_inner_one, hv]
  have hw' : ∫ ω, w ω ∂P = 0 := by rw [linproc_integral_eq_inner_one, hw]
  have e1 : ∫ ω, c + v ω ∂P = c := by
    rw [integral_add (integrable_const c) ((Lp.memLp v).integrable one_le_two), hv']
    simp
  have e2 : ∫ ω, d + w ω ∂P = d := by
    rw [integral_add (integrable_const d) ((Lp.memLp w).integrable one_le_two), hw']
    simp
  rw [covariance, e1, e2, linproc_inner_eq_integral]
  simp

/-- The representative of a finite filter in `L²`. -/
theorem linproc_coe_partial {P : Measure Ω} [IsFiniteMeasure P] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, MemLp (x t) 2 P) (h : ℕ → ℝ) (t : ℤ) (n : ℕ) :
    (⇑(∑ k ∈ Finset.range n, h k • centLift P x hx (t - k)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range n, h k * (x (t - k) ω - ∫ ω, x 0 ω ∂P) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, (h k • centLift P x hx (t - k) : Lp ℝ 2 P) ω =
      h k * (x (t - k) ω - ∫ ω, x 0 ω ∂P) := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (h k) (centLift P x hx (t - k)),
      linproc_centLift_ae hx (t - k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
    (fun k => h k • centLift P x hx (t - k)), hall] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- If `v_n → v` in `L²` then `E(v_n − v)² → 0` for representatives `f_n =ᵐ v_n`. -/
theorem linproc_tendsto_sq {P : Measure Ω} {v : ℕ → Lp ℝ 2 P} {w : Lp ℝ 2 P}
    (hv : Tendsto v atTop (𝓝 w)) {f : ℕ → Ω → ℝ} (hf : ∀ n, f n =ᵐ[P] v n) :
    Tendsto (fun n => ∫ ω, (f n ω - w ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖v n - w‖ ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hv).pow 2)
    simpa using this
  refine h1.congr fun n => ?_
  rw [linproc_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (v n) w, hf n] with ω h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- Adding deterministic terms `c_n → 0` preserves mean-square convergence to `0`. -/
theorem linproc_tendsto_sq_add {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ n, MemLp (D n) 2 P) (h0 : Tendsto (fun n => ∫ ω, D n ω ^ 2 ∂P) atTop (𝓝 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (c n + D n ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2 * (P.real Set.univ * c n ^ 2) + 2 * ∫ ω, D n ω ^ 2 ∂P) atTop
      (𝓝 0) := by
    have := ((hc.pow 2).const_mul (P.real Set.univ)).const_mul 2 |>.add (h0.const_mul 2)
    simpa using this
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hb
  have hi : Integrable (fun ω => 2 * c n ^ 2 + 2 * D n ω ^ 2) P :=
    (integrable_const _).add ((hD n).integrable_sq.const_mul 2)
  calc ∫ ω, (c n + D n ω) ^ 2 ∂P ≤ ∫ ω, (2 * c n ^ 2 + 2 * D n ω ^ 2) ∂P := by
        refine integral_mono ((((memLp_const (c n)).add (hD n))).integrable_sq) hi fun ω => ?_
        nlinarith [sq_nonneg (c n - D n ω)]
    _ = 2 * (P.real Set.univ * c n ^ 2) + 2 * ∫ ω, D n ω ^ 2 ∂P := by
        rw [integral_add (integrable_const _) ((hD n).integrable_sq.const_mul 2),
          integral_const, integral_const_mul, smul_eq_mul]
        ring

/-! ### Filtering covariance-stationary processes (Proposition 6.2) -/

/-- Hayashi's `y_t = h(L)x_t` (6.1.9) for a process with finite second moments:
`(Σ h_k) E x_0` plus the `L²` limit of `Σ_k h_k (x_{t−k} − E x_0)`. -/
noncomputable def filterProc (P : Measure Ω) [IsFiniteMeasure P] (h : ℕ → ℝ)
    (x : ℤ → Ω → ℝ) (hx : ∀ t, MemLp (x t) 2 P) (t : ℤ) (ω : Ω) : ℝ :=
  (∑' k, h k) * (∫ ω, x 0 ω ∂P) + linFilt h (centLift P x hx) t ω

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The filtered process has finite second moments. -/
theorem linproc_filterProc_memLp (a : ℕ → ℝ) {x : ℤ → Ω → ℝ} (hx : ∀ t, MemLp (x t) 2 P)
    (t : ℤ) : MemLp (filterProc P a x hx t) 2 P :=
  (memLp_const ((∑' k, a k) * ∫ ω, x 0 ω ∂P)).add (Lp.memLp (linFilt a (centLift P x hx) t))

/-- The filter converges in `L²`. -/
theorem linproc_summable_centLift {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (t : ℤ) :
    Summable fun k : ℕ => a k • centLift P x h.1 (t - k) :=
  linproc_summable ha (fun s => (linproc_norm_centLift h s).le) t

/-- The filtered centred process has mean zero. -/
theorem linproc_linFilt_inner_one {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    {t : ℤ} (hs : Summable fun k : ℕ => a k • centLift P x h.1 (t - k)) :
    inner ℝ (linFilt a (centLift P x h.1) t) (l2One P) = 0 := by
  rw [linproc_inner_left hs]
  simp [linproc_centLift_inner_one h]

/-- The covariances of filtered processes:
`Cov(h(L)x_t, g(L)x_s) = Σ_k h_k Σ_l g_l γ_{(t−k)−(s−l)}`. -/
theorem linproc_cov_filt {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a b : ℕ → ℝ} {t s : ℤ}
    (hs1 : Summable fun k : ℕ => a k • centLift P x h.1 (t - k))
    (hs2 : Summable fun l : ℕ => b l • centLift P x h.1 (s - l)) (c d : ℝ) :
    cov[fun ω => c + linFilt a (centLift P x h.1) t ω,
        fun ω => d + linFilt b (centLift P x h.1) s ω; P] =
      ∑' k : ℕ, a k * ∑' l : ℕ, b l * autocov P x ((t - k) - (s - l)) := by
  rw [linproc_cov_const_add c d _ _ (linproc_linFilt_inner_one h hs1)
    (linproc_linFilt_inner_one h hs2), linproc_inner hs1 hs2]
  simp only [linproc_gram h]

/-- Hayashi, **Analytical Exercise 3(b)** (p. 430): the autocovariances of `y_t = h(L)x_t` are
`γ^y_j = Σ_k Σ_l h_k h_l γ^x_{j−k+l}` for absolutely summable `h`. -/
theorem exercise_6_3_b {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (j : ℤ) :
    autocov P (filterProc P a x h.1) j =
      ∑' k : ℕ, ∑' l : ℕ, a k * a l * autocov P x (j - k + l) := by
  rw [autocov]
  change cov[fun ω => _ + linFilt a (centLift P x h.1) j ω,
    fun ω => _ + linFilt a (centLift P x h.1) 0 ω; P] = _
  rw [linproc_cov_filt h (linproc_summable_centLift h ha j)
    (linproc_summable_centLift h ha 0)]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [mul_assoc]
  congr 3
  ring

/-- Hayashi, **Proposition 6.2(a)** (p. 369; proof deferred to Fuller): for a
covariance-stationary `x` and absolutely summable `h`, the partial sums `Σ_{k<n} h_k x_{t−k}`
converge in mean square to `y_t = h(L)x_t`, `E y_t = (Σ h_k) E x_t`, and `y` is covariance
stationary. -/
theorem prop_6_2_a {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) :
    IsCovStationary P (filterProc P a x h.1) ∧
      (∀ t, ∫ ω, filterProc P a x h.1 t ω ∂P = (∑' k, a k) * ∫ ω, x 0 ω ∂P) ∧
      ∀ t, Tendsto (fun n : ℕ => ∫ ω, (∑ k ∈ Finset.range n, a k * x (t - k) ω -
        filterProc P a x h.1 t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  set μ := ∫ ω, x 0 ω ∂P with hμ
  have hmean : ∀ t, ∫ ω, filterProc P a x h.1 t ω ∂P = (∑' k, a k) * μ := by
    intro t
    have h0 : ∫ ω, linFilt a (centLift P x h.1) t ω ∂P = 0 := by
      rw [linproc_integral_eq_inner_one,
        linproc_linFilt_inner_one h (linproc_summable_centLift h ha t)]
    simp only [filterProc]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two), h0]
    simp [← hμ]
  have hcov : ∀ t s, cov[filterProc P a x h.1 t, filterProc P a x h.1 s; P] =
      ∑' k : ℕ, a k * ∑' l : ℕ, a l * autocov P x ((t - k) - (s - l)) := by
    intro t s
    change cov[fun ω => _ + linFilt a (centLift P x h.1) t ω,
      fun ω => _ + linFilt a (centLift P x h.1) s ω; P] = _
    exact linproc_cov_filt h (linproc_summable_centLift h ha t)
      (linproc_summable_centLift h ha s) _ _
  refine ⟨⟨fun t => linproc_filterProc_memLp a h.1 t, fun t => by rw [hmean, hmean],
    fun t j => ?_⟩, hmean, fun t => ?_⟩
  · rw [hcov, hcov]
    refine tsum_congr fun k => ?_
    congr 1
    refine tsum_congr fun l => ?_
    congr 2
    ring
  · -- mean-square convergence
    set v : ℕ → Lp ℝ 2 P := fun n => ∑ k ∈ Finset.range n, a k • centLift P x h.1 (t - k)
    have hv : Tendsto v atTop (𝓝 (linFilt a (centLift P x h.1) t)) :=
      (linproc_summable_centLift h ha t).hasSum.tendsto_sum_nat
    have hD := linproc_tendsto_sq hv (fun n => (linproc_coe_partial h.1 a t n).symm)
    have hc : Tendsto (fun n => (∑ k ∈ Finset.range n, a k - ∑' k, a k) * μ) atTop (𝓝 0) := by
      have := ((ha.of_abs.hasSum.tendsto_sum_nat).sub_const (∑' k, a k)).mul_const μ
      simpa using this
    have hDm : ∀ n, MemLp (fun ω => ∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) -
        linFilt a (centLift P x h.1) t ω) 2 P := fun n => by
      have h1 := memLp_finsetSum (Finset.range n)
        (fun k _ => ((h.1 (t - k)).sub (memLp_const μ)).const_mul (a k))
      exact h1.sub (Lp.memLp (linFilt a (centLift P x h.1) t))
    refine (linproc_tendsto_sq_add hDm hD hc).congr fun n => ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e : ∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) =
        ∑ k ∈ Finset.range n, a k * x (t - k) ω - (∑ k ∈ Finset.range n, a k) * μ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : filterProc P a x h.1 t ω = (∑' k, a k) * μ + linFilt a (centLift P x h.1) t ω :=
      rfl
    change ((∑ k ∈ Finset.range n, a k - ∑' k, a k) * μ +
      (∑ k ∈ Finset.range n, a k * (x (t - k) ω - μ) - linFilt a (centLift P x h.1) t ω)) ^ 2 =
      (∑ k ∈ Finset.range n, a k * x (t - k) ω - filterProc P a x h.1 t ω) ^ 2
    rw [e, e2]
    ring

omit [IsProbabilityMeasure P] in
/-- For a covariance-stationary process, `Cov(x_s, x_r) = γ_{s−r}`. -/
theorem linproc_cov_eq_autocov {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) (s r : ℤ) :
    cov[x s, x r; P] = autocov P x (s - r) := by
  have := h.2.2 r (s - r)
  rwa [add_sub_cancel] at this

/-- Hayashi, **Analytical Exercise 3(a)** (p. 430): for the finite filter
`y_{t,n} = h₀x_t + h₁x_{t−1} + ⋯ + h_nx_{t−n}`,
`Cov(y_{t+j,n}, y_{t,n}) = Σ_{k=0}^n Σ_{l=0}^n h_k h_l γ^x_{j−k+l}`. -/
theorem exercise_6_3_a {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) (a : ℕ → ℝ) (n : ℕ)
    (t j : ℤ) :
    cov[fun ω => ∑ k ∈ Finset.range (n + 1), a k * x (t + j - k) ω,
        fun ω => ∑ l ∈ Finset.range (n + 1), a l * x (t - l) ω; P] =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        a k * a l * autocov P x (j - k + l) := by
  rw [covariance_fun_sum_fun_sum' (X := fun k ω => a k * x (t + j - k) ω)
    (Y := fun l ω => a l * x (t - l) ω) (fun k _ => (h.1 _).const_mul _)
    (fun l _ => (h.1 _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, linproc_cov_eq_autocov h]
  rw [show t + j - (k : ℤ) - (t - l) = j - k + l by ring]
  ring

/-- `|Σ f| ≤ Σ |f|` for an absolutely summable real series. -/
theorem linproc_abs_tsum_le {ι : Type*} {f : ι → ℝ} (hf : Summable fun k => |f k|) :
    |∑' k, f k| ≤ ∑' k, |f k| := by
  simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by
    simpa [Real.norm_eq_abs] using hf)

/-- Hayashi, **Proposition 6.2(b)** (p. 369): if the autocovariances of `x` are absolutely
summable, so are those of `y_t = h(L)x_t` for absolutely summable `h`. -/
theorem prop_6_2_b {x : ℤ → Ω → ℝ} (h : IsCovStationary P x) {a : ℕ → ℝ}
    (ha : Summable fun k => |a k|) (hγ : Summable fun j : ℤ => |autocov P x j|) :
    Summable fun j : ℤ => |autocov P (filterProc P a x h.1) j| := by
  set γ := autocov P x with hγdef
  set F : ℤ × (ℕ × ℕ) → ℝ := fun p => |a p.2.1| * |a p.2.2| * |γ (p.1 - p.2.1 + p.2.2)|
    with hF
  set G : ℤ × (ℕ × ℕ) → ℝ := fun p => |γ p.1| * (|a p.2.1| * |a p.2.2|) with hG
  have hGs : Summable G := hγ.mul_of_nonneg (ha.mul_of_nonneg ha (fun _ => abs_nonneg _)
    fun _ => abs_nonneg _) (fun _ => abs_nonneg _) fun _ => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)
  let e : ℤ × (ℕ × ℕ) ≃ ℤ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1 - p.2.1 + p.2.2, p.2)
      invFun := fun p => (p.1 + p.2.1 - p.2.2, p.2)
      left_inv := fun p => Prod.ext (by simp only; ring) rfl
      right_inv := fun p => Prod.ext (by simp only; ring) rfl }
  have hFs : Summable F := by
    have : F = G ∘ e := by
      funext p
      simp only [hF, hG, e, Function.comp_apply, Equiv.coe_fn_mk]
      ring
    rw [this]
    exact (e.summable_iff).2 hGs
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hFs.prod
  rw [exercise_6_3_b h ha j]
  have hj := hFs.prod_factor j
  have hrow : ∀ k, Summable fun l : ℕ => F (j, (k, l)) := fun k => hj.prod_factor k
  have hrowabs : ∀ k, |∑' l : ℕ, a k * a l * γ (j - k + l)| ≤ ∑' l : ℕ, F (j, (k, l)) := by
    intro k
    refine (linproc_abs_tsum_le ((hrow k).congr fun l => ?_)).trans (le_of_eq ?_)
    · simp [hF, abs_mul]
    · exact tsum_congr fun l => by simp [hF, abs_mul]
  have hsabs : Summable fun k : ℕ => |∑' l : ℕ, a k * a l * γ (j - k + l)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hrowabs hj.prod
  calc |∑' k : ℕ, ∑' l : ℕ, a k * a l * γ (j - k + l)|
      ≤ ∑' k : ℕ, |∑' l : ℕ, a k * a l * γ (j - k + l)| := linproc_abs_tsum_le hsabs
    _ ≤ ∑' k : ℕ, ∑' l : ℕ, F (j, (k, l)) := Summable.tsum_le_tsum hrowabs hsabs hj.prod
    _ = ∑' kl : ℕ × ℕ, F (j, kl) := (hj.tsum_prod' hrow).symm

/-! ### Linear processes driven by white noise (Proposition 6.1) -/

/-- Hayashi's MA(∞) `y_t = μ + Σ_j ψ_j ε_{t−j}` (6.1.6) and Hansen's linear process (14.24): the
mean `μ` plus the `L²` limit of the moving average of the centred innovations. -/
noncomputable def maInf (P : Measure Ω) [IsFiniteMeasure P] (μ : ℝ) (ψ : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (hε : ∀ t, MemLp (ε t) 2 P) (t : ℤ) (ω : Ω) : ℝ :=
  μ + linFilt ψ (centLift P ε hε) t ω

/-- Reindexing a series whose first `j` terms vanish. -/
theorem linproc_tsum_shift {f : ℕ → ℝ} {j : ℕ} (hf : ∀ k < j, f k = 0) :
    ∑' k, f k = ∑' m, f (m + j) := by
  by_cases hs : Summable f
  · rw [← hs.sum_add_tsum_nat_add j, Finset.sum_eq_zero fun k hk => hf k
      (Finset.mem_range.1 hk), zero_add]
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable]
    exact fun h' => hs ((summable_nat_add_iff j).1 h')

/-- The white-noise Gram computation: for `t = s + j`,
`⟪ψ(L)ε̃_t, ψ(L)ε̃_s⟫ = σ² Σ_k ψ_{j+k}ψ_k` whenever both series converge in `L²`. -/
theorem linproc_wn_inner {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (s : ℤ) (j : ℕ)
    (hs1 : Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (s + j - k))
    (hs2 : Summable fun l : ℕ => ψ l • centLift P ε hwn.1.1 (s - l)) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) (s + j)) (linFilt ψ (centLift P ε hwn.1.1) s) =
      autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
  set σ2 := autocov P ε 0
  rw [linproc_inner hs1 hs2]
  simp only [linproc_gram hwn.1]
  have hγ : ∀ m : ℤ, autocov P ε m = if m = 0 then σ2 else 0 := by
    intro m
    split_ifs with hm
    · rw [hm]
    · exact hwn.2.2 m hm
  have hinner : ∀ k : ℕ, ∑' l : ℕ, ψ l * autocov P ε (s + j - k - (s - l)) =
      if j ≤ k then ψ (k - j) * σ2 else 0 := by
    intro k
    split_ifs with hjk
    · rw [tsum_eq_single (k - j)]
      · have h0 : (s + j - ((k : ℕ) : ℤ) - (s - ((k - j : ℕ) : ℤ)) : ℤ) = 0 := by
          push_cast [Nat.cast_sub hjk]
          ring
        rw [hγ]
        simp only [h0, ↓reduceIte]
      · intro l hl
        have hne : (s + j - (k : ℤ) - (s - (l : ℤ)) : ℤ) ≠ 0 := by
          intro h0
          apply hl
          have : (l : ℤ) = k - j := by linarith
          omega
        rw [hγ]
        simp only [hne, ↓reduceIte, mul_zero]
    · refine (tsum_congr fun l => ?_).trans tsum_zero
      have hne : (s + j - (k : ℤ) - (s - (l : ℤ)) : ℤ) ≠ 0 := by
        intro h0
        have : (l : ℤ) + j = k := by linarith
        omega
      rw [hγ]
      simp only [hne, ↓reduceIte, mul_zero]
  simp only [hinner]
  rw [linproc_tsum_shift (j := j) (fun k hk => by simp [show ¬ j ≤ k by omega]), ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [show j ≤ m + j by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [add_comm j m]
  ring

/-- The white-noise lift: `ε̃_t = ε_t` almost surely. -/
theorem linproc_wn_centLift {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (t : ℤ) :
    centLift P ε hwn.1.1 t =ᵐ[P] ε t := by
  filter_upwards [linproc_centLift_ae hwn.1.1 t] with ω h
  rw [h, hwn.2.1 0, sub_zero]

/-- The variance of white noise is nonnegative. -/
theorem linproc_wn_var_nonneg {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) :
    0 ≤ autocov P ε 0 := by
  rw [← sub_self (0 : ℤ), ← linproc_gram hwn.1 0 0]
  exact real_inner_self_nonneg

/-- Square-summable coefficients give a convergent MA(∞) in `L²` (Hayashi's footnote 1 and
Analytical Exercise 2, p. 368): the `ε̃_{t−k}/σ` are orthonormal. -/
theorem linproc_wn_summable_sq {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => ψ k ^ 2) (t : ℤ) :
    Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (t - k) := by
  set σ2 := autocov P ε 0 with hσ2
  have hσ0 : 0 ≤ σ2 := linproc_wn_var_nonneg hwn
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hz : ∀ s, centLift P ε hwn.1.1 s = 0 := by
      intro s
      rw [← norm_eq_zero, linproc_norm_centLift hwn.1, ← hσ2, ← h0, Real.sqrt_zero]
    simp only [hz, smul_zero]
    exact summable_zero
  · set c := √σ2 with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hpos
    set e : ℕ → Lp ℝ 2 P := fun k => c⁻¹ • centLift P ε hwn.1.1 (t - k) with he
    have hon : Orthonormal ℝ e := by
      classical
      rw [orthonormal_iff_ite]
      intro k l
      simp only [he, inner_smul_left, inner_smul_right, linproc_gram hwn.1, RCLike.conj_to_real]
      split_ifs with hkl
      · subst hkl
        rw [sub_self, ← hσ2]
        field_simp
        rw [hc, Real.sq_sqrt hσ0]
      · rw [hwn.2.2 _ (by omega)]
        ring
    have h := (hon.orthogonalFamily.summable_iff_norm_sq_summable (fun k => ψ k * c)).2
      (by
        simp only [Real.norm_eq_abs, sq_abs, mul_pow]
        exact hψ.mul_right _)
    refine h.congr fun k => ?_
    simp only [LinearIsometry.toSpanSingleton_apply, he, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]

/-- The common core of Proposition 6.1(a)–(b): if the MA(∞) series converge in `L²`, then
`y_t = μ + Σ ψ_j ε_{t−j}` is covariance stationary, the partial sums converge in mean square,
`E y_t = μ` and `γ_j = σ² Σ_k ψ_{j+k}ψ_k`. -/
theorem linproc_ma_core {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (μ : ℝ)
    (hs : ∀ t, Summable fun k : ℕ => ψ k • centLift P ε hwn.1.1 (t - k)) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      (∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
  have hone : ∀ t, inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (l2One P) = 0 := fun t =>
    linproc_linFilt_inner_one hwn.1 (hs t)
  have hmean : ∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ := by
    intro t
    have h0 : ∫ ω, linFilt ψ (centLift P ε hwn.1.1) t ω ∂P = 0 := by
      rw [linproc_integral_eq_inner_one, hone]
    simp only [maInf]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two), h0]
    simp
  have hcov : ∀ t s, cov[maInf P μ ψ ε hwn.1.1 t, maInf P μ ψ ε hwn.1.1 s; P] =
      inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (linFilt ψ (centLift P ε hwn.1.1) s) :=
    fun t s => linproc_cov_const_add μ μ _ _ (hone t) (hone s)
  have hγ : ∀ (s : ℤ) (j : ℕ), cov[maInf P μ ψ ε hwn.1.1 (s + j), maInf P μ ψ ε hwn.1.1 s; P] =
      autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k := by
    intro s j
    rw [hcov]
    exact linproc_wn_inner hwn s j (hs _) (hs _)
  refine ⟨⟨fun t => (memLp_const μ).add (Lp.memLp _), fun t => by rw [hmean, hmean],
    fun t j => ?_⟩, fun t => ?_, hmean, fun j => ?_⟩
  · -- covariance stationarity: split the sign of `j`
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · have h0 := hγ 0 m
      rw [zero_add] at h0
      rw [hγ t m, h0]
    · have h1 := hγ (t - m) m
      have h2 := hγ (-(m : ℤ)) m
      rw [sub_add_cancel] at h1
      rw [neg_add_cancel] at h2
      rw [show t + -(m : ℤ) = t - m by ring, covariance_comm, h1, covariance_comm, h2]
  · set v : ℕ → Lp ℝ 2 P := fun n => ∑ k ∈ Finset.range n, ψ k • centLift P ε hwn.1.1 (t - k)
    have hv : Tendsto v atTop (𝓝 (linFilt ψ (centLift P ε hwn.1.1) t)) :=
      (hs t).hasSum.tendsto_sum_nat
    have hD := linproc_tendsto_sq hv (fun n => (linproc_coe_partial hwn.1.1 ψ t n).symm)
    refine hD.congr fun n => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [maInf, hwn.2.1 0, sub_zero]
    ring
  · have := hγ 0 j
    rwa [zero_add] at this

/-- Hayashi, **Proposition 6.1(a)** (p. 367): for white noise `ε` and absolutely summable `ψ`,
`y_t = μ + Σ ψ_j ε_{t−j}` converges in mean square and is covariance stationary. -/
theorem prop_6_1_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      ∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -⟩ := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  exact ⟨h1, h2⟩

/-- Hayashi, **Proposition 6.1(b)** (p. 368), (6.1.7), and Hansen's MA(∞) moments (p. 466):
`E y_t = μ` and `γ_j = σ² Σ_k ψ_{j+k}ψ_k` for `j ≥ 0`. -/
theorem prop_6_1_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k :=
  (linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)).2.2

/-- Hayashi, Proposition 6.1 under square summability only (footnote 1 and Analytical
Exercise 2, p. 368): if `Σ ψ_j² < ∞`, the MA(∞) converges in mean square, is covariance
stationary, has mean `μ` and autocovariances (6.1.7). (Hayashi's footnote says absolute
summability is needed for the parts other than (a); for (b) it is not.) -/
theorem linproc_ma_sq_summable {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => ψ k ^ 2) (μ : ℝ) :
    IsCovStationary P (maInf P μ ψ ε hwn.1.1) ∧
      (∀ t, Tendsto (fun n : ℕ => ∫ ω, (μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω -
        maInf P μ ψ ε hwn.1.1 t ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ t, ∫ ω, maInf P μ ψ ε hwn.1.1 t ω ∂P = μ) ∧
      ∀ j : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) j =
        autocov P ε 0 * ∑' k : ℕ, ψ (j + k) * ψ k :=
  linproc_ma_core hwn μ (linproc_wn_summable_sq hwn hψ)

/-- The double series `Σ_{j,k} |ψ_{j+k}| |ψ_k|` converges for absolutely summable `ψ`. -/
theorem linproc_summable_shift_prod {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) :
    Summable fun p : ℕ × ℕ => |ψ (p.1 + p.2)| * |ψ p.2| := by
  have hG : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.2) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have h2 := hG.comp_injective hinj
  exact h2

/-- Hayashi, **Proposition 6.1(c)** (p. 368), (6.1.8): the autocovariances of an MA(∞) with
absolutely summable coefficients are absolutely summable. -/
theorem prop_6_1_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    Summable fun j : ℕ => |autocov P (maInf P μ ψ ε hwn.1.1) j| := by
  have hF := linproc_summable_shift_prod hψ
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
    (hF.prod.mul_left |autocov P ε 0|)
  rw [(prop_6_1_b hwn hψ μ).2 j, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (linproc_abs_tsum_le ?_).trans (le_of_eq ?_)
  · exact (hF.prod_factor j).congr fun k => by simp [abs_mul]
  · exact tsum_congr fun k => by simp [abs_mul]

/-- Hayashi's footnote 1 (p. 368), part (c): square summability does not give (6.1.8). For
`ψ_j = 1/(j + 1)` (square summable, not absolutely summable) and white noise with `σ² > 0`,
`γ_j ≥ σ²/(j + 1)`, so `Σ_j |γ_j| = ∞`. -/
theorem linproc_sq_summable_not_abs {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (μ : ℝ) :
    (Summable fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) ∧
      (¬ Summable fun k : ℕ => |1 / ((k : ℝ) + 1)|) ∧
      ¬ Summable fun j : ℕ =>
        |autocov P (maInf P μ (fun k => 1 / ((k : ℝ) + 1)) ε hwn.1.1) j| := by
  set ψ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hψ
  have hsq : Summable fun k : ℕ => ψ k ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k => ?_
    simp [hψ]
  have hnot : ¬ Summable fun k : ℕ => |ψ k| := by
    intro h
    have h' : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) :=
      h.congr fun k => by
        simp only [hψ, Nat.cast_add, Nat.cast_one]
        rw [abs_of_pos (by positivity)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h')
  refine ⟨hsq, hnot, fun h => hnot ?_⟩
  have hb := (linproc_ma_sq_summable hwn hsq μ).2.2.2
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
    (h.mul_left (autocov P ε 0)⁻¹)
  rw [hb j]
  have hterm : Summable fun k : ℕ => ψ (j + k) * ψ k := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsq
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [hψ]
    gcongr
    simp
  have hle : ψ j = ψ (j + 0) * ψ 0 := by simp [hψ]
  have h1 : ψ j ≤ ∑' k : ℕ, ψ (j + k) * ψ k := by
    rw [hle]
    exact hterm.le_tsum 0 fun k _ => by positivity
  rw [abs_of_pos (by positivity : 0 < ψ j), abs_of_nonneg (by
    exact mul_nonneg hσ.le (tsum_nonneg fun k => by positivity)), ← mul_assoc,
    inv_mul_cancel₀ hσ.ne', one_mul]
  exact h1

/-- Hayashi, **(6.1.2)**, p. 366, and Hansen's MA(q) moments (p. 465): for
`y_t = μ + θ₀ε_t + ⋯ + θ_qε_{t−q}` with white noise `ε`,
`γ_j = σ² Σ_{k=0}^{q−j} θ_{j+k}θ_k` for `0 ≤ j ≤ q` and `γ_j = 0` for `j > q` (here as
`Cov(y_{t+j}, y_t)`). -/
theorem eq_6_1_2 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (μ : ℝ) (θ : ℕ → ℝ) (q : ℕ) (t : ℤ)
    (j : ℕ) :
    cov[fun ω => μ + ∑ k ∈ Finset.range (q + 1), θ k * ε (t + j - k) ω,
        fun ω => μ + ∑ l ∈ Finset.range (q + 1), θ l * ε (t - l) ω; P] =
      if j ≤ q then autocov P ε 0 * ∑ k ∈ Finset.range (q - j + 1), θ (j + k) * θ k else 0 := by
  have hint : ∀ s : ℤ, Integrable (fun ω => ∑ k ∈ Finset.range (q + 1), θ k * ε (s - k) ω) P :=
    fun s => integrable_finsetSum _ fun k _ => ((hwn.1.1 _).integrable one_le_two).const_mul _
  rw [covariance_const_add_left (hint (t + j)), covariance_const_add_right (hint t),
    exercise_6_3_a hwn.1 θ q t j]
  have hγ : ∀ k l : ℕ, autocov P ε ((j : ℤ) - k + l) =
      if k = j + l then autocov P ε 0 else 0 := by
    intro k l
    split_ifs with h
    · rw [h]
      push_cast
      ring_nf
    · exact hwn.2.2 _ (by omega)
  simp only [hγ, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hjq
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.range (q + 1)).filter (fun l => j + l < q + 1) =
        Finset.range (q - j + 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp only [show ¬ j + l < q + 1 by omega, ↓reduceIte]

omit [IsProbabilityMeasure P] in
/-- Hayashi, **Analytical Exercise 1** (p. 428): mean-square limits are unique: if `z_n → z` and
`z_n → z'` in mean square then (a) `E(z − z')² = 0` and (b) `z = z'` almost surely. -/
theorem exercise_6_1 {z : ℕ → Ω → ℝ} {w w' : Ω → ℝ} (hz : ∀ n, MemLp (z n) 2 P)
    (hw : MemLp w 2 P) (hw' : MemLp w' 2 P)
    (h1 : Tendsto (fun n => ∫ ω, (z n ω - w ω) ^ 2 ∂P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ ω, (z n ω - w' ω) ^ 2 ∂P) atTop (𝓝 0)) :
    ∫ ω, (w ω - w' ω) ^ 2 ∂P = 0 ∧ w =ᵐ[P] w' := by
  have hle : ∀ n, ∫ ω, (w ω - w' ω) ^ 2 ∂P ≤
      2 * ∫ ω, (z n ω - w ω) ^ 2 ∂P + 2 * ∫ ω, (z n ω - w' ω) ^ 2 ∂P := by
    intro n
    have i1 : Integrable (fun ω => 2 * (z n ω - w ω) ^ 2) P :=
      ((hz n).sub hw).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * (z n ω - w' ω) ^ 2) P :=
      ((hz n).sub hw').integrable_sq.const_mul 2
    calc ∫ ω, (w ω - w' ω) ^ 2 ∂P ≤ ∫ ω, (2 * (z n ω - w ω) ^ 2 + 2 * (z n ω - w' ω) ^ 2) ∂P :=
          integral_mono (hw.sub hw').integrable_sq (i1.add i2) fun ω => by
            nlinarith [sq_nonneg (z n ω - w ω + (z n ω - w' ω))]
      _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  have hlim : Tendsto (fun n => 2 * ∫ ω, (z n ω - w ω) ^ 2 ∂P +
      2 * ∫ ω, (z n ω - w' ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul 2)
  have h0 : ∫ ω, (w ω - w' ω) ^ 2 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun ω => sq_nonneg _)
  refine ⟨h0, ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (w ω - w' ω))
    (hw.sub hw').integrable_sq).1 h0
  filter_upwards [hae] with ω hω
  have : (w ω - w' ω) ^ 2 = 0 := hω
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Almost-sure convergence of linear filters; i.i.d. innovations (Hansen §§14.6–14.7,
pp. 450–452; Hayashi Proposition 6.1(d), p. 368)

* `asFilt a Y t ω = Σ_j a_j Y_{t−j}(ω)` is the pointwise series (Hansen (14.3)); it is a
  measurable function of the past path (`as_measurable_tsum`).
* Hansen, **Definition 14.3** and **Theorem 14.3** (p. 450): for strictly stationary `Y` with
  `E|Y| < ∞` and `Σ|a_j| < ∞` the series converges (absolutely) almost surely and `X_t` is
  strictly stationary (`theorem_14_3`); **Theorem 14.6** (p. 452): if `Y` is moreover ergodic,
  `X_t` is ergodic (`theorem_14_6`). The proof bounds `E Σ |a_j||Y_{t−j}| = Σ|a_j| E|Y|` by
  monotone convergence, as in Hansen's proof (p. 499).
* i.i.d. sequences indexed by `ℤ` are strictly stationary and ergodic (Kolmogorov's 0-1 law on
  `ℤ`, `as_iid_int`; Hansen Theorem 14.4 for `ℤ`-indexed processes).
* Hayashi, **Proposition 6.1(d)** (p. 368; the book cites Hannan): if the white noise is i.i.d.,
  the MA(∞) with absolutely summable coefficients is strictly stationary and ergodic, and the
  almost-sure series is almost surely the mean-square limit of Proposition 6.1(a)
  (`prop_6_1_d`, via `as_ae_eq_of_ms`: a pointwise limit and a mean-square limit agree a.s.).
* Non-vacuity: i.i.d. standard Gaussian coordinates on `ℝ^ℤ` (`Measure.infinitePi`) are an
  i.i.d. white noise with `σ² = 1` (`as_gaussian_iid`, `as_gaussian_whiteNoise`); with them the
  counterexample to Hayashi's footnote 1 is realised (`as_sq_summable_cex`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal symmDiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, (14.3), p. 450: the pointwise series `X_t = Σ_j a_j Y_{t−j}` (a `tsum`, which is
`0` where the series does not converge absolutely). -/
noncomputable def asFilt (a : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, a j * Y (t - j) ω

omit [MeasurableSpace Ω] in
/-- The pointwise series is a function of the past path. -/
theorem as_asFilt_eq_past (a : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    asFilt a Y t ω = (fun z : ℕ → ℝ => ∑' j, a j * z j) (pastPath (procPath Y ω) t) := rfl

/-- The sum of a series of measurable `[0, ∞]`-valued functions is measurable. -/
theorem as_measurable_ennreal_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (h : ∀ i, Measurable (f i)) : Measurable fun x => ∑' i, f i x := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s ↦ s.measurable_fun_sum fun i _ => h i

/-- The sum of a series of measurable real functions is measurable. -/
theorem as_measurable_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ j, Measurable (f j)) : Measurable fun x => ∑' j, f j x := by
  set S : Set α := {x | Summable fun j => f j x} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable fun x => ∑' j, (‖f j x‖₊ : ℝ≥0∞) :=
      as_measurable_ennreal_tsum fun j => ((hf j).nnnorm).coe_nnreal_ennreal
    have : S = (fun x => ∑' j, (‖f j x‖₊ : ℝ≥0∞)) ⁻¹' {∞}ᶜ := by
      ext x
      simp only [hS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      rw [← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      exact summable_abs_iff.symm
    rw [this]
    exact hm (measurableSet_singleton _).compl
  refine measurable_of_tendsto_metrizable (f := fun n => S.indicator fun x =>
    ∑ j ∈ Finset.range n, f j x) (fun n => (Finset.measurable_fun_sum _ fun j _ =>
      hf j).indicator hSm) (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact hx.hasSum.tendsto_sum_nat
  · simp only [Set.indicator_of_notMem hx]
    rw [tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds

/-- The coefficient map `z ↦ Σ_j a_j z_j` on paths is measurable. -/
theorem as_measurable_coeff (a : ℕ → ℝ) : Measurable fun z : ℕ → ℝ => ∑' j, a j * z j :=
  as_measurable_tsum fun j => measurable_const.mul (measurable_pi_apply j)

/-- Hansen, **Definition 14.3** and **Theorem 14.3** (p. 450): if `Y_t` (`t ∈ ℤ`) is strictly
stationary, `E|Y| < ∞` and `Σ|a_j| < ∞`, then `Σ_j a_j Y_{t−j}` converges (absolutely) almost
surely, and `X_t = Σ_j a_j Y_{t−j}` is strictly stationary. -/
theorem theorem_14_3 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hint : Integrable (Y 0) P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |a j * Y (t - j) ω|) ∧
      IsStrictlyStationary P (asFilt a Y) := by
  refine ⟨fun t => ?_, theorem_14_2 hY hst (as_measurable_coeff a)⟩
  have hE : ∀ s, ∫⁻ ω, ‖Y s ω‖ₑ ∂P = ∫⁻ ω, ‖Y 0 ω‖ₑ ∂P := by
    intro s
    have := (stat_identDistrib hY hst s).eLpNorm_eq 1
    rwa [eLpNorm_one_eq_lintegral_enorm (hY s).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hY 0).aestronglyMeasurable] at this
  have hfin : ∫⁻ ω, ∑' j : ℕ, ‖a j * Y (t - j) ω‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum (f := fun (j : ℕ) ω => ‖a j * Y (t - j) ω‖ₑ)
      fun j => (((hY (t - j)).const_mul (a j)).enorm).aemeasurable]
    have : ∀ j : ℕ, ∫⁻ ω, ‖a j * Y (t - j) ω‖ₑ ∂P = ‖a j‖ₑ * ∫⁻ ω, ‖Y 0 ω‖ₑ ∂P := by
      intro j
      simp only [enorm_mul]
      rw [lintegral_const_mul _ (hY _).enorm, hE]
    simp only [this]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hint.2.ne
    have : ∑' j, ‖a j‖ₑ = ∑' j, ((‖a j‖₊ : ℝ≥0) : ℝ≥0∞) := rfl
    rw [this, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simpa [Real.norm_eq_abs] using ha
  have hae := ae_lt_top' (as_measurable_ennreal_tsum (f := fun (j : ℕ) ω => ‖a j * Y (t - j) ω‖ₑ)
    fun j => ((hY (t - j)).const_mul (a j)).enorm).aemeasurable hfin
  filter_upwards [hae] with ω hω
  have h1 : ∑' j, ((‖a j * Y (t - j) ω‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ∞ := hω.ne
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h1
  simpa [Real.norm_eq_abs] using h1

/-- Hansen, **Theorem 14.6** (p. 452): if `Y_t` is strictly stationary and ergodic, `E|Y| < ∞`
and `Σ|a_j| < ∞`, then `X_t = Σ_j a_j Y_{t−j}` is strictly stationary and ergodic. -/
theorem theorem_14_6 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hint : Integrable (Y 0) P) {a : ℕ → ℝ} (ha : Summable fun j => |a j|) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |a j * Y (t - j) ω|) ∧
      IsStrictlyStationary P (asFilt a Y) ∧ IsErgodicProc P (asFilt a Y) :=
  ⟨(theorem_14_3 hY hst hint ha).1, (theorem_14_5 hY hst herg (as_measurable_coeff a)).1,
    (theorem_14_5 hY hst herg (as_measurable_coeff a)).2⟩

/-- Hansen, Theorem 14.4 (p. 451) for `ℤ`-indexed processes: an i.i.d. sequence `(X_t)_{t ∈ ℤ}`
is strictly stationary and ergodic. An invariant event `A` of the path is approximated by a
cylinder `C` on finitely many coordinates `s`; for `n` beyond the span of `s` the events `C` and
`θ⁻ⁿC` depend on disjoint sets of coordinates, so `P(C ∩ θ⁻ⁿC) = P(C)²`, while
`P(A ∩ θ⁻ⁿA) = P(A)`; hence `P(A) = P(A)²`. -/
theorem as_iid_int {E : Type*} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P)
    (hid : ∀ t, IdentDistrib (X t) (X 0) P P) :
    IsStrictlyStationary P X ∧ IsErgodicProc P X := by
  have hst : IsStrictlyStationary P X := theorem_14_1 hX hind hid
  refine ⟨hst, fun A hA hinv => ?_⟩
  set μ := procLaw P X with hμdef
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_procLaw X
  have hΦ := measurable_procPath hX
  rw [← Measure.map_apply hΦ hA]
  change μ A = 0 ∨ μ A = 1
  set a := μ.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  set m : ℤ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) ‹_› with hm
  have h_le : ∀ i, m i ≤ ‹MeasurableSpace Ω› := fun i => (hX i).comap_le
  have h_indep : iIndep m P := (iIndepFun_iff_iIndep _ X P).1 hind
  have key : ∀ ε : ℝ, 0 < ε → |a - a * a| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨C, hCcyl, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _, by
        simp only [Set.singleton_subset_iff]
        exact (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩,
        by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
    have hδ : μ.real (A ∆ C) < ε := by
      rw [symmDiff_comm]
      exact ENNReal.toReal_lt_of_lt_ofReal hCA
    have hCm := MeasurableSet.of_mem_measurableCylinders hCcyl
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hCcyl
    set M : ℕ := s.sup fun i => i.natAbs with hM
    have hMle : ∀ i ∈ s, i.natAbs ≤ M := fun i hi => Finset.le_sup (f := fun i => i.natAbs) hi
    set n : ℤ := 2 * M + 1 with hn
    have hdisj : Disjoint (↑s : Set ℤ) ((fun i => n + i) '' ↑s) := by
      rw [Set.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, hji⟩ := hi'
      have hji' : n + j = i := hji
      have h1 := hMle i hi
      have h2 := hMle j hj
      omega
    have hI := indep_iSup_of_disjoint h_le h_indep hdisj
    -- the two events and their measurability
    have hE1 : MeasurableSet[⨆ i ∈ (↑s : Set ℤ), m i]
        ((fun ω (i : s) => X i ω) ⁻¹' S) := by
      have hg : Measurable[⨆ i ∈ (↑s : Set ℤ), m i] (fun ω (i : s) => X i ω) := by
        refine (@measurable_pi_iff Ω s (fun _ => E) (⨆ i ∈ (↑s : Set ℤ), m i) _ _).2
          fun i => ?_
        exact (comap_measurable (X i)).mono (le_iSup₂ (f := fun j (_ : j ∈ (↑s : Set ℤ)) => m j)
          (i : ℤ) i.2) le_rfl
      exact hg hS
    have hE2 : MeasurableSet[⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i]
        ((fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
      have hg : Measurable[⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i]
          (fun ω (i : s) => X (n + i) ω) := by
        refine (@measurable_pi_iff Ω s (fun _ => E)
          (⨆ i ∈ (fun i => n + i) '' (↑s : Set ℤ), m i) _ _).2 fun i => ?_
        exact (comap_measurable (X (n + i))).mono (le_iSup₂ (f := fun j
          (_ : j ∈ (fun i => n + i) '' (↑s : Set ℤ)) => m j) (n + i) ⟨i, i.2, rfl⟩) le_rfl
      exact hg hS
    have hmul := (hI.indepSet_of_measurableSet hE1 hE2).measure_inter_eq_mul
    set c := μ.real (MeasureTheory.cylinder s S) with hc
    have hpre1 : procPath X ⁻¹' MeasureTheory.cylinder s S = (fun ω (i : s) => X i ω) ⁻¹' S :=
      rfl
    have hpre2 : procPath X ⁻¹' (tshift n ⁻¹' MeasureTheory.cylinder s S) =
        (fun ω (i : s) => X (n + i) ω) ⁻¹' S := rfl
    have hT : μ.real (tshift n ⁻¹' MeasureTheory.cylinder s S) = c := by
      rw [hc]
      simp only [measureReal_def]
      rw [(measurePreserving_tshift hX hst n).measure_preimage hCm.nullMeasurableSet]
    have hcc : μ.real (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S) =
        c * c := by
      have hD := hCm.inter ((measurable_tshift n) hCm)
      have e1 : μ.real (MeasureTheory.cylinder s S ∩ tshift n ⁻¹' MeasureTheory.cylinder s S) =
          P.real ((fun ω (i : s) => X i ω) ⁻¹' S ∩ (fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
        rw [measureReal_def, hμdef, procLaw, Measure.map_apply hΦ hD, Set.preimage_inter,
          hpre1, hpre2]
        rfl
      have e2 : c = P.real ((fun ω (i : s) => X i ω) ⁻¹' S) := by
        rw [hc, measureReal_def, hμdef, procLaw, Measure.map_apply hΦ hCm, hpre1]
        rfl
      have e3 : c = P.real ((fun ω (i : s) => X (n + i) ω) ⁻¹' S) := by
        rw [← hT, measureReal_def, hμdef, procLaw, Measure.map_apply hΦ
          ((measurable_tshift n) hCm), hpre2]
        rfl
      rw [e1, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        ← e2, ← e3]
    have hc0 : 0 ≤ c := measureReal_nonneg
    have hc1 : c ≤ 1 := measureReal_le_one
    have hbound : |a - c * c| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [← hcc]
      exact erg_abs_sub_inter_preimage_le (measurePreserving_tshift hX hst n) hA hCm (hinv n)
    have hca : |c - a| ≤ μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [abs_sub_comm, symmDiff_comm]
      have := erg_abs_measureReal_sub_le μ A (MeasureTheory.cylinder s S)
      rwa [symmDiff_comm] at this
    have hsq : |c * c - a * a| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) := by
      have e : c * c - a * a = (c - a) * (c + a) := by ring
      rw [e, abs_mul]
      have : |c + a| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (c - a), abs_nonneg (c + a)]
    calc |a - a * a| = |(a - c * c) + (c * c - a * a)| := by ring_nf
      _ ≤ |a - c * c| + |c * c - a * a| := abs_add_le _ _
      _ ≤ 4 * ε := by linarith
  have haa : a = a * a := by
    by_contra hne
    have hpos : 0 < |a - a * a| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|a - a * a| / 8) (by positivity)
    linarith
  have hμA : μ A ≠ ⊤ := measure_ne_top μ A
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linarith) with h0 | h1
  · left
    exact (measureReal_eq_zero_iff hμA).1 h0
  · right
    have : μ.real A = 1 := by linarith
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at this

/-- A pointwise (almost-sure) limit and a mean-square limit agree almost surely (Fatou). -/
theorem as_ae_eq_of_ms {P : Measure Ω} {f : ℕ → Ω → ℝ} {g w : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hw : AEStronglyMeasurable w P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hms : Tendsto (fun n => ∫ ω, (f n ω - w ω) ^ 2 ∂P) atTop (𝓝 0))
    (hint : ∀ n, Integrable (fun ω => (f n ω - w ω) ^ 2) P) : g =ᵐ[P] w := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal ((f n ω - w ω) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((g ω - w ω) ^ 2))) := by
    filter_upwards [hae] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hω.sub_const _).pow 2)
  have hfat : ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P ≤
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((f n ω - w ω) ^ 2) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((f n ω - w ω) ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n =>
          ((((hf n).sub hw).pow 2).aemeasurable).ennreal_ofReal
  have hconv : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((f n ω - w ω) ^ 2) ∂P) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hms
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun ω => sq_nonneg _)]
  rw [hconv.liminf_eq] at hfat
  have h0 : ∫⁻ ω, ENNReal.ofReal ((g ω - w ω) ^ 2) ∂P = 0 := le_antisymm hfat zero_le
  have hgm : AEMeasurable g P := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hf n).aemeasurable) hae
  have hz := (lintegral_eq_zero_iff' (((hgm.sub hw.aemeasurable).pow_const 2).ennreal_ofReal)).1 h0
  filter_upwards [hz] with ω hω
  have h1 : ENNReal.ofReal ((g ω - w ω) ^ 2) = 0 := hω
  rw [ENNReal.ofReal_eq_zero] at h1
  have h2 : (g ω - w ω) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  have := pow_eq_zero_iff two_ne_zero |>.1 h2
  linarith

/-- Hayashi, **Proposition 6.1(d)** (p. 368; the book cites Hannan, p. 204): if the white noise
`ε_t` (`t ∈ ℤ`) is i.i.d. and `ψ` is absolutely summable, the MA(∞) process
`y_t = μ + Σ_j ψ_j ε_{t−j}` (the almost surely convergent series) is strictly stationary and
ergodic, and `y_t` is almost surely the mean-square limit of Proposition 6.1(a). -/
theorem prop_6_1_d {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P)
    (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (μ : ℝ) :
    IsStrictlyStationary P (fun t ω => μ + asFilt ψ ε t ω) ∧
      IsErgodicProc P (fun t ω => μ + asFilt ψ ε t ω) ∧
      ∀ t, (fun ω => μ + asFilt ψ ε t ω) =ᵐ[P] maInf P μ ψ ε hwn.1.1 t := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hφ : Measurable fun z : ℕ → ℝ => μ + ∑' j, ψ j * z j :=
    measurable_const.add (as_measurable_coeff ψ)
  obtain ⟨h1, h2⟩ := theorem_14_5 hε hst herg hφ
  refine ⟨h1, h2, fun t => ?_⟩
  -- identify the almost sure limit with the mean-square limit
  obtain ⟨hcs, hms⟩ := prop_6_1_a hwn hψ μ
  have hsum := (theorem_14_3 hε hst ((hwn.1.1 0).integrable one_le_two) hψ).1 t
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω) atTop
      (𝓝 (μ + asFilt ψ ε t ω)) := by
    filter_upwards [hsum] with ω hω
    exact tendsto_const_nhds.add (hω.of_abs.hasSum.tendsto_sum_nat)
  refine as_ae_eq_of_ms (fun n => (measurable_const.add (Finset.measurable_fun_sum _
    fun k _ => measurable_const.mul (hε _))).aestronglyMeasurable)
    (hcs.1 t).aestronglyMeasurable hae (hms t) fun n => ?_
  exact ((memLp_const μ).add (memLp_finsetSum _ fun k _ =>
    (hwn.1.1 _).const_mul _)).sub (hcs.1 t) |>.integrable_sq

/-! ### A Gaussian instance -/

/-- Non-vacuity: under `P = ⊗_{t ∈ ℤ} N(0, 1)` on `ℝ^ℤ` the coordinates are i.i.d. -/
theorem as_gaussian_iid :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) ∧
      ∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) := by
  refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Non-vacuity: i.i.d. standard Gaussian coordinates on `ℝ^ℤ` are white noise with `σ² = 1`. -/
theorem as_gaussian_whiteNoise :
    IsWhiteNoise (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      autocov (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 = 1 := by
  set P := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1 with hP
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  have hmp : ∀ t, MeasurePreserving (fun ω : ℤ → ℝ => ω t) P (gaussianReal 0 1) := fun t =>
    measurePreserving_eval_infinitePi _ t
  have hL : ∀ t, MemLp (fun ω : ℤ → ℝ => ω t) 2 P := fun t =>
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving (hmp t)
  have hmean : ∀ t, ∫ ω, (fun ω : ℤ → ℝ => ω t) ω ∂P = 0 := by
    intro t
    have : ∫ ω, (fun ω : ℤ → ℝ => ω t) ω ∂P = ∫ x, x ∂(gaussianReal 0 1) := by
      rw [← (hmp t).map_eq]
      exact (integral_map (hm t).aemeasurable aestronglyMeasurable_id).symm
    rw [this, integral_id_gaussianReal]
  have hvar : ∀ t, cov[fun ω : ℤ → ℝ => ω t, fun ω : ℤ → ℝ => ω t; P] = 1 := by
    intro t
    rw [covariance_self (measurable_pi_apply t).aemeasurable]
    have : Var[fun ω : ℤ → ℝ => ω t; P] = Var[id; gaussianReal 0 1] := by
      rw [← (hmp t).map_eq, variance_map aemeasurable_id (hm t).aemeasurable]
      rfl
    rw [this, variance_id_gaussianReal]
    rfl
  have hzero : ∀ s r : ℤ, s ≠ r →
      cov[fun ω : ℤ → ℝ => ω s, fun ω : ℤ → ℝ => ω r; P] = 0 := fun s r hsr =>
    (hind.indepFun hsr).covariance_eq_zero (hL s) (hL r)
  have hcs : IsCovStationary P (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) := by
    refine ⟨hL, fun t => by rw [hmean, hmean], fun t j => ?_⟩
    by_cases hj : j = 0
    · subst hj
      rw [add_zero]
      exact (hvar t).trans (hvar 0).symm
    · rw [hzero _ _ (by omega), hzero _ _ hj]
  refine ⟨⟨hcs, hmean, fun j hj => hzero j 0 hj⟩, hvar 0⟩

/-- The counterexample to Hayashi's footnote 1 (p. 368) is not vacuous: for i.i.d. `N(0, 1)`
innovations and `ψ_j = 1/(j + 1)`, the square-summable MA(∞) has non-summable autocovariances. -/
theorem as_sq_summable_cex :
    ¬ Summable fun j : ℕ => |autocov (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
      (maInf (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) 0 (fun k => 1 / ((k : ℝ) + 1))
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) as_gaussian_whiteNoise.1.1.1) j| :=
  (linproc_sq_summable_not_abs as_gaussian_whiteNoise.1
    (by rw [as_gaussian_whiteNoise.2]; exact one_pos) 0).2.2

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# AR(p) and ARMA(p, q) processes (Hayashi §6.2, pp. 375–382; Hansen §§14.22, 14.25, 14.27,
pp. 466–476)

For white noise `ε` and a lag polynomial `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` satisfying the stability
condition (6.1.18), the ARMA equation (Hayashi (6.2.9); Hansen (14.43))
`y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + ε_t + θ₁ε_{t−1} + ⋯ + θ_qε_{t−q}`
has a unique covariance-stationary solution, the MA(∞) `y_t = μ + ψ(L)ε_t` with
`ψ(L) = φ(L)⁻¹θ(L)` and `μ = c/φ(1)`.

* Hayashi, **Proposition 6.5** (p. 381): (a) existence and uniqueness of the
  covariance-stationary solution, with geometrically bounded (absolutely summable) `ψ`
  (`prop_6_5_a`); (b) `μ = φ(1)⁻¹c` (`prop_6_5_b`); (c) the autocovariances are bounded by a
  geometrically declining sequence and absolutely summable (`prop_6_5_c`). **Proposition 6.4**
  (p. 379) is the case `q = 0` (`prop_6_4_a`, `prop_6_4_b`, `prop_6_4_c`).
  Existence applies `φ(L)` to `ψ(L)ε̃` and uses (6.1.13) with `φ(L)φ(L)⁻¹θ(L) = θ(L)`; uniqueness
  applies `φ(L)⁻¹` to the equation, exactly Hayashi's argument (p. 376 for AR(1), p. 380). Review
  Question 6.2.3: the stability condition gives `φ(1) ≠ 0` (`arma_phi_one_ne_zero`), and every
  covariance-stationary solution has mean `c/φ(1)` (`arma_mean_of_solution`).
* Hansen, **Theorems 14.21, 14.23 and 14.25** (pp. 468, 474, 476): if `e_t` is strictly stationary
  and ergodic white noise, the series `μ + Σ_j b_j e_{t−j}` converges absolutely almost surely,
  is strictly stationary and ergodic, solves the AR(1)/AR(p)/ARMA equation almost surely, and is
  almost surely the mean-square solution (`theorem_14_21`, `theorem_14_23`, `theorem_14_25`).
  With i.i.d. innovations this is Hayashi's p. 102 claim that an AR(1) driven by independent
  white noise is ergodic stationary (`arma_ar1_iid`).
* AR(1) moments, Hayashi (6.2.2), (6.2.5), and Hansen p. 468: `ψ_j = φ^j`,
  `γ_j = φ^jσ²/(1 − φ²)`, `ρ_j = φ^j` (`eq_6_2_5`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Finite filters -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A filter of finite length is a finite sum. -/
theorem arma_linFilt_eq_sum {h : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → h k = 0) (X : ℤ → E)
    (t : ℤ) : linFilt h X t = ∑ k ∈ Finset.range N, h k • X (t - k) := by
  rw [linFilt]
  exact tsum_eq_sum fun k hk => by
    rw [hN k (by simpa using hk), zero_smul]

/-- A filter of finite length is absolutely summable. -/
theorem arma_summable_of_finite {h : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → h k = 0) :
    Summable fun k => |h k| :=
  summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
    rw [hN k (by simpa using hk), abs_zero]

/-- The unit filter is the identity: `1·X_t = X_t`. -/
theorem arma_linFilt_one (X : ℤ → E) (t : ℤ) : linFilt filtOne X t = X t := by
  rw [arma_linFilt_eq_sum (N := 1) (fun k hk => by simp [filtOne, show k ≠ 0 by omega])]
  simp [filtOne]

/-- `1 · b(L) = b(L)` for convolution. -/
theorem arma_conv_one_left (b : ℕ → ℝ) : filtConv filtOne b = b := by
  funext j
  rw [← filt_coeff_mul, filt_mk_one, one_mul, PowerSeries.coeff_mk]

/-- The AR polynomial has finite length `p + 1`. -/
theorem arma_arLag_zero {p : ℕ} {φ : ℕ → ℝ} {k : ℕ} (hk : p + 1 ≤ k) : arLag p φ k = 0 := by
  simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]

/-- The MA polynomial has finite length `q + 1`. -/
theorem arma_maLag_zero {q : ℕ} {θ : ℕ → ℝ} {k : ℕ} (hk : q + 1 ≤ k) : maLag q θ k = 0 := by
  simp [maLag, show k ≠ 0 by omega, show ¬ k ≤ q by omega]

/-- The MA polynomial of order `0` is the unit filter. -/
theorem arma_maLag_zero_eq (θ : ℕ → ℝ) : maLag 0 θ = filtOne := by
  funext j
  by_cases h : j = 0
  · simp [maLag, filtOne, h]
  · simp [maLag, filtOne, h, show ¬ j ≤ 0 by omega]

/-- `Σ_{i=1}^p f(i) = Σ_{i<p} f(i + 1)`. -/
theorem arma_sum_Icc (f : ℕ → ℂ) (p : ℕ) :
    ∑ i ∈ Finset.Icc 1 p, f i = ∑ i ∈ Finset.range p, f (i + 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Hayashi, **Review Question 6.2.3** (p. 386), first part: under the stability condition
`φ(1) = 1 − φ₁ − ⋯ − φ_p ≠ 0` (`z = 1` is not a root, as `|1| = 1`). -/
theorem arma_phi_one_ne_zero {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    1 - ∑ i ∈ Finset.range p, φ (i + 1) ≠ 0 := by
  intro h
  have h1 := hst 1 (by
    rw [arma_sum_Icc (fun i => (φ i : ℂ) * 1 ^ i)]
    simp only [one_pow, mul_one]
    exact_mod_cast h)
  simp at h1

/-- The ARMA coefficients `ψ(L) = φ(L)⁻¹θ(L)` (Hayashi (6.2.10); Hansen (14.41) for `q = 0`). -/
noncomputable def armaCoeff (p q : ℕ) (φ θ : ℕ → ℝ) : ℕ → ℝ :=
  filtConv (filtInv (arLag p φ)) (maLag q θ)

/-- `φ(L)ψ(L) = θ(L)`. -/
theorem arma_conv_arLag_coeff (p q : ℕ) (φ θ : ℕ → ℝ) :
    filtConv (arLag p φ) (armaCoeff p q φ θ) = maLag q θ := by
  rw [armaCoeff, ← filt_conv_assoc, eq_6_1_14 (by simp [arLag]), arma_conv_one_left]

/-- `φ(L)⁻¹θ(L)` composed: `φ(L)⁻¹(φ(L)) = 1`. -/
theorem arma_conv_inv_arLag (p : ℕ) (φ : ℕ → ℝ) :
    filtConv (filtInv (arLag p φ)) (arLag p φ) = filtOne :=
  eq_6_1_15a (by simp [arLag])

/-- The ARMA coefficients are absolutely summable under the stability condition. -/
theorem arma_summable_coeff {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) :
    Summable fun k => |armaCoeff p q φ θ k| := by
  obtain ⟨A, b, -, -, -, -, h⟩ := filt_arma_geom (q := q) (θ := θ) hst
  exact h

/-! ### The `L²` solution (Propositions 6.4 and 6.5) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The representative of a finite filter applied to a family in `L²`. -/
theorem arma_coe_sum (V : ℤ → Lp ℝ 2 P) (h : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    (⇑(∑ k ∈ Finset.range N, h k • V (t - k)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range N, h k * V (t - k) ω := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, (h k • V (t - k) : Lp ℝ 2 P) ω = h k * V (t - k) ω := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (h k) (V (t - k))] with ω h1
    rw [h1, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun k => h k • V (t - k)), hall]
    with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- The AR operator in deviation form: `Σ_{k ≤ p} a_k z_{t−k} = z_t − Σ_{i=1}^p φ_i z_{t−i}`. -/
theorem arma_arLag_sum (p : ℕ) (φ : ℕ → ℝ) (z : ℤ → ℝ) (t : ℤ) :
    ∑ k ∈ Finset.range (p + 1), arLag p φ k * z (t - k) =
      z t - ∑ i ∈ Finset.range p, φ (i + 1) * z (t - (i + 1 : ℕ)) := by
  rw [Finset.sum_range_succ']
  have h1 : ∀ k ∈ Finset.range p, arLag p φ (k + 1) * z (t - ↑(k + 1)) =
      -(φ (k + 1) * z (t - ↑(k + 1))) := by
    intro k hk
    have := Finset.mem_range.1 hk
    simp [arLag, show k + 1 ≤ p by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
  simp [arLag]
  ring

/-- The ARMA equation (Hayashi (6.2.9), Hansen (14.43)) holding almost surely at every date:
`y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + θ₀ε_t + ⋯ + θ_qε_{t−q}` with `θ₀ = 1`. -/
def IsARMASolution (P : Measure Ω) (p q : ℕ) (φ θ : ℕ → ℝ) (c : ℝ) (ε y : ℤ → Ω → ℝ) :
    Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P, y t ω = c + ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω +
    ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω

/-- Hayashi, **Review Question 6.2.3** (p. 386), second part: a covariance-stationary solution of
the ARMA equation has mean `c/φ(1)` (take expectations and use stationarity). -/
theorem arma_mean_of_solution {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ}
    {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) {c : ℝ} (hy : IsCovStationary P y)
    (hsol : IsARMASolution P p q φ θ c ε y) (t : ℤ) :
    ∫ ω, y t ω ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) := by
  set m := ∫ ω, y 0 ω ∂P with hm
  have hφ := arma_phi_one_ne_zero hst
  have hyi : ∀ s, Integrable (y s) P := fun s => (hy.1 s).integrable one_le_two
  have hεi : ∀ s, Integrable (ε s) P := fun s => (hwn.1.1 s).integrable one_le_two
  have i1 : Integrable (fun ω => ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω) P :=
    integrable_finsetSum _ fun i _ => (hyi _).const_mul _
  have i2 : Integrable (fun ω => ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω) P :=
    integrable_finsetSum _ fun j _ => (hεi _).const_mul _
  have heq := integral_congr_ae (hsol t)
  rw [integral_add (f := fun ω => c + ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω)
    ((integrable_const c).add i1) i2, integral_add (integrable_const c) i1,
    integral_const, integral_finsetSum _ fun i _ => (hyi _).const_mul _,
    integral_finsetSum _ fun j _ => (hεi _).const_mul _] at heq
  simp only [integral_const_mul, hwn.2.1, mul_zero, Finset.sum_const_zero, add_zero,
    probReal_univ, smul_eq_mul, one_mul] at heq
  have hmy : ∀ s, ∫ ω, y s ω ∂P = m := fun s => hy.2.1 s
  simp only [hmy] at heq
  rw [hmy t, eq_div_iff hφ, ← Finset.sum_mul] at *
  linarith

/-- The ARMA(p, 0) coefficients are those of `φ(L)⁻¹`. -/
theorem arma_coeff_ar (p : ℕ) (φ θ : ℕ → ℝ) : armaCoeff p 0 φ θ = filtInv (arLag p φ) := by
  rw [armaCoeff, arma_maLag_zero_eq, filt_conv_comm, arma_conv_one_left]

/-- Hayashi, **Proposition 6.5(a)** (p. 381): under the stability condition the ARMA(p, q)
equation has a covariance-stationary solution, the MA(∞) `y_t = μ + ψ(L)ε_t` with
`ψ(L) = φ(L)⁻¹θ(L)` bounded by a geometrically declining sequence and `μ = c/φ(1)`, and it is
the unique covariance-stationary solution (up to almost sure equality at each date). -/
theorem prop_6_5_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    (∃ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ b < 1 ∧ ∀ j, |armaCoeff p q φ θ j| ≤ A * b ^ j) ∧
      IsCovStationary P (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (armaCoeff p q φ θ) ε hwn.1.1) ∧
      IsARMASolution P p q φ θ c ε (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (armaCoeff p q φ θ) ε hwn.1.1) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y → IsARMASolution P p q φ θ c ε y →
        ∀ t, y t =ᵐ[P] maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
          (armaCoeff p q φ θ) ε hwn.1.1 t := by
  set φ1 := 1 - ∑ i ∈ Finset.range p, φ (i + 1) with hφ1
  have hφ := arma_phi_one_ne_zero hst
  set μ := c / φ1 with hμ
  have hμc : μ * φ1 = c := by rw [hμ]; exact div_mul_cancel₀ c hφ
  set ψ := armaCoeff p q φ θ with hψdef
  obtain ⟨A, b, hA, hb0, hb1, hbd, hψ0⟩ := filt_arma_geom (q := q) (θ := θ) hst
  have hψ : Summable fun k => |ψ k| := hψ0
  set V := centLift P ε hwn.1.1 with hV
  have hVb : ∀ s, ‖V s‖ ≤ √(autocov P ε 0) := fun s => (linproc_norm_centLift hwn.1 s).le
  have hsumA : Summable fun k => |arLag p φ k| :=
    arma_summable_of_finite (N := p + 1) fun k hk => arma_arLag_zero hk
  have hsumθ : Summable fun k => |maLag q θ k| :=
    arma_summable_of_finite (N := q + 1) fun k hk => arma_maLag_zero hk
  have hinv : Summable fun k => |filtInv (arLag p φ) k| := (prop_6_3 hst).choose_spec.choose_spec
    |>.2.2.2.2
  have hε0 : ∫ ω, ε 0 ω ∂P = 0 := hwn.2.1 0
  -- the right-hand side `θ(L)ε_t`
  have hθV : ∀ t, (⇑(linFilt (maLag q θ) V t) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω := by
    intro t
    rw [arma_linFilt_eq_sum (N := q + 1) (fun k hk => arma_maLag_zero hk)]
    filter_upwards [linproc_coe_partial hwn.1.1 (maLag q θ) t (q + 1)] with ω hω
    rw [hω, hε0]
    simp
  -- the AR operator on a family in `L²`
  have hAR : ∀ (W : ℤ → Lp ℝ 2 P) (t : ℤ), (⇑(linFilt (arLag p φ) W t) : Ω → ℝ) =ᵐ[P]
      fun ω => W t ω - ∑ i ∈ Finset.range p, φ (i + 1) * W (t - (i + 1 : ℕ)) ω := by
    intro W t
    rw [arma_linFilt_eq_sum (N := p + 1) (fun k hk => arma_arLag_zero hk)]
    filter_upwards [arma_coe_sum W (arLag p φ) t (p + 1)] with ω hω
    rw [hω]
    exact arma_arLag_sum p φ (fun r => W r ω) t
  -- existence
  have hZ : ∀ t, linFilt (arLag p φ) (linFilt ψ V) t = linFilt (maLag q θ) V t := by
    intro t
    rw [eq_6_1_13 hsumA hψ hVb t, hψdef, arma_conv_arLag_coeff]
  have hexist : IsARMASolution P p q φ θ c ε (maInf P μ ψ ε hwn.1.1) := by
    intro t
    have h1 := hAR (linFilt ψ V) t
    rw [hZ t] at h1
    filter_upwards [h1, hθV t] with ω h1 h2
    rw [h2] at h1
    simp only [maInf]
    have e : ∑ i ∈ Finset.range p, φ (i + 1) * (μ + linFilt ψ V (t - (i + 1 : ℕ)) ω) =
        μ * (1 - φ1) + ∑ i ∈ Finset.range p, φ (i + 1) * linFilt ψ V (t - (i + 1 : ℕ)) ω := by
      rw [hφ1, sub_sub_cancel, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← hV]
    linear_combination -h1 + hμc
  refine ⟨⟨A, b, hA, hb0, hb1, hbd⟩, (prop_6_1_a hwn hψ μ).1, hexist, fun y hy hsol t => ?_⟩
  -- uniqueness
  have hm : ∫ ω, y 0 ω ∂P = μ := arma_mean_of_solution hwn hst hy hsol 0
  set X := centLift P y hy.1 with hX
  have hXb : ∀ s, ‖X s‖ ≤ √(autocov P y 0) := fun s => (linproc_norm_centLift hy s).le
  have hXae : ∀ r, (X r : Ω → ℝ) =ᵐ[P] fun ω => y r ω - ∫ ω, y 0 ω ∂P := fun r =>
    linproc_centLift_ae hy.1 r
  have hkey : ∀ s, linFilt (arLag p φ) X s = linFilt (maLag q θ) V s := by
    intro s
    refine Lp.ext ?_
    filter_upwards [hAR X s, hθV s, hsol s, ae_all_iff.2 hXae] with ω h1 h2 h3 h4
    rw [h1, h2, h4 s]
    simp only [h4, hm]
    rw [h3]
    have e : ∑ i ∈ Finset.range p, φ (i + 1) * (y (s - (i + 1 : ℕ)) ω - μ) =
        ∑ i ∈ Finset.range p, φ (i + 1) * y (s - (i + 1 : ℕ)) ω - μ * (1 - φ1) := by
      rw [hφ1, sub_sub_cancel, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linear_combination -hμc
  have hXt : X t = linFilt ψ V t := by
    calc X t = linFilt filtOne X t := (arma_linFilt_one X t).symm
      _ = linFilt (filtConv (filtInv (arLag p φ)) (arLag p φ)) X t := by
          rw [arma_conv_inv_arLag]
      _ = linFilt (filtInv (arLag p φ)) (linFilt (arLag p φ) X) t :=
          (eq_6_1_13 hinv hsumA hXb t).symm
      _ = linFilt (filtInv (arLag p φ)) (linFilt (maLag q θ) V) t := by
          rw [show linFilt (arLag p φ) X = linFilt (maLag q θ) V from funext hkey]
      _ = linFilt ψ V t := by rw [eq_6_1_13 hinv hsumθ hVb t]; rfl
  filter_upwards [hXae t] with ω h1
  have h3 : X t ω = linFilt ψ V t ω := by rw [hXt]
  simp only [maInf]
  rw [← h3, h1, hm]
  ring

/-- Hayashi, **Proposition 6.5(b)** (p. 381), (6.2.11): the mean of the ARMA process is
`μ = φ(1)⁻¹c`. -/
theorem prop_6_5_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℤ) :
    ∫ ω, maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))) (armaCoeff p q φ θ) ε hwn.1.1 t ω
      ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) :=
  (linproc_ma_core hwn _ (linproc_summable_centLift hwn.1 (arma_summable_coeff hst))).2.2.1 t

/-- Hayashi, **Proposition 6.5(c)** (p. 381): the autocovariances of the ARMA process are
bounded by a geometrically declining sequence, `|γ_j| ≤ C bʲ`, and are absolutely summable. -/
theorem prop_6_5_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (μ : ℝ) :
    (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ b < 1 ∧ ∀ j : ℕ,
      |autocov P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) j| ≤ C * b ^ j) ∧
      Summable fun j : ℕ => |autocov P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) j| := by
  obtain ⟨A, b, hA, hb0, hb1, hbd0, hψ0⟩ := filt_arma_geom (q := q) (θ := θ) hst
  have hψ : Summable fun k => |armaCoeff p q φ θ k| := hψ0
  have hbd : ∀ j, |armaCoeff p q φ θ j| ≤ A * b ^ j := hbd0
  refine ⟨⟨autocov P ε 0 * (A * A * (1 - b ^ 2)⁻¹), b, ?_, hb0, hb1, fun j => ?_⟩,
    prop_6_1_c hwn hψ μ⟩
  · have hσ := linproc_wn_var_nonneg hwn
    have : 0 < 1 - b ^ 2 := by nlinarith
    positivity
  have hσ := linproc_wn_var_nonneg hwn
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun k : ℕ => A * A * b ^ j * (b ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hb2).mul_left _
  have hle : ∀ k, |armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k| ≤
      A * A * b ^ j * (b ^ 2) ^ k := by
    intro k
    rw [abs_mul]
    calc |armaCoeff p q φ θ (j + k)| * |armaCoeff p q φ θ k| ≤ (A * b ^ (j + k)) * (A * b ^ k) :=
          mul_le_mul (hbd _) (hbd _) (abs_nonneg _) (by positivity)
      _ = A * A * b ^ j * (b ^ 2) ^ k := by ring
  rw [(prop_6_1_b hwn hψ μ).2 j, abs_mul, abs_of_nonneg hσ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  calc |∑' k : ℕ, armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k|
      ≤ ∑' k : ℕ, |armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k| :=
        linproc_abs_tsum_le (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hgeom)
    _ ≤ ∑' k : ℕ, A * A * b ^ j * (b ^ 2) ^ k :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hgeom)
          hgeom
    _ = A * A * (1 - b ^ 2)⁻¹ * b ^ j := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hb2]
        ring

/-- Hayashi, **Proposition 6.4(a)** (p. 379), and Hansen (14.41): under the stability condition
the AR(p) equation `y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + ε_t` has the unique
covariance-stationary solution `y_t = μ + ψ(L)ε_t`, `ψ(L) = φ(L)⁻¹` geometrically bounded. -/
theorem prop_6_4_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    (∃ A b : ℝ, 0 < A ∧ 0 < b ∧ b < 1 ∧ ∀ j, |filtInv (arLag p φ) j| < A * b ^ j) ∧
      IsCovStationary P (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (filtInv (arLag p φ)) ε hwn.1.1) ∧
      IsARMASolution P p 0 φ 0 c ε (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (filtInv (arLag p φ)) ε hwn.1.1) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y → IsARMASolution P p 0 φ 0 c ε y →
        ∀ t, y t =ᵐ[P] maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
          (filtInv (arLag p φ)) ε hwn.1.1 t := by
  obtain ⟨-, h2, h3, h4⟩ := prop_6_5_a (q := 0) (θ := 0) hwn hst c
  rw [arma_coeff_ar] at h2 h3 h4
  obtain ⟨A, b, hA, hb0, hb1, hbd, -⟩ := prop_6_3 hst
  exact ⟨⟨A, b, hA, hb0, hb1, hbd⟩, h2, h3, h4⟩

/-- Hayashi, **Proposition 6.4(b)** (p. 379), (6.2.8): `μ = φ(1)⁻¹c`. -/
theorem prop_6_4_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℤ) :
    ∫ ω, maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))) (filtInv (arLag p φ)) ε hwn.1.1 t
      ω ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) := by
  have h := prop_6_5_b (q := 0) (θ := 0) hwn hst c t
  rwa [arma_coeff_ar] at h

/-- Hayashi, **Proposition 6.4(c)** (p. 379): the AR(p) autocovariances are bounded by a
geometrically declining sequence and absolutely summable. -/
theorem prop_6_4_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (μ : ℝ) :
    (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ b < 1 ∧ ∀ j : ℕ,
      |autocov P (maInf P μ (filtInv (arLag p φ)) ε hwn.1.1) j| ≤ C * b ^ j) ∧
      Summable fun j : ℕ => |autocov P (maInf P μ (filtInv (arLag p φ)) ε hwn.1.1) j| := by
  have h := prop_6_5_c (q := 0) (θ := 0) hwn hst μ
  rwa [arma_coeff_ar] at h

/-! ### Almost-sure representations (Hansen Theorems 14.21, 14.23, 14.25) -/

omit [IsProbabilityMeasure P] in
/-- An ARMA solution is preserved by almost sure equality at every date. -/
theorem arma_solution_congr {ε y y' : ℤ → Ω → ℝ} {p q : ℕ} {φ θ : ℕ → ℝ} {c : ℝ}
    (h : ∀ t, y t =ᵐ[P] y' t) (hsol : IsARMASolution P p q φ θ c ε y') :
    IsARMASolution P p q φ θ c ε y := by
  intro t
  filter_upwards [hsol t, h t, ae_all_iff.2 fun i : ℕ => h (t - (i + 1 : ℕ))] with ω h1 h2 h3
  rw [h2, h1]
  simp only [h3]

/-- The a.s. linear process driven by stationary ergodic white noise: absolutely convergent
almost surely, strictly stationary and ergodic (Hansen Theorems 14.3, 14.6), and almost surely
equal to the mean-square MA(∞) of Proposition 6.1. -/
theorem arma_as_linear {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (μ : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |ψ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => μ + asFilt ψ ε t ω) ∧
      IsErgodicProc P (fun t ω => μ + asFilt ψ ε t ω) ∧
      ∀ t, (fun ω => μ + asFilt ψ ε t ω) =ᵐ[P] maInf P μ ψ ε hwn.1.1 t := by
  have hφ : Measurable fun z : ℕ → ℝ => μ + ∑' j, ψ j * z j :=
    measurable_const.add (as_measurable_coeff ψ)
  obtain ⟨h1, h2⟩ := theorem_14_5 hε hst herg hφ
  have hsum := (theorem_14_3 hε hst ((hwn.1.1 0).integrable one_le_two) hψ).1
  refine ⟨hsum, h1, h2, fun t => ?_⟩
  obtain ⟨hcs, hms⟩ := prop_6_1_a hwn hψ μ
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω) atTop
      (𝓝 (μ + asFilt ψ ε t ω)) := by
    filter_upwards [hsum t] with ω hω
    exact tendsto_const_nhds.add (hω.of_abs.hasSum.tendsto_sum_nat)
  refine as_ae_eq_of_ms (fun n => (measurable_const.add (Finset.measurable_fun_sum _
    fun k _ => measurable_const.mul (hε _))).aestronglyMeasurable)
    (hcs.1 t).aestronglyMeasurable hae (hms t) fun n => ?_
  exact ((memLp_const μ).add (memLp_finsetSum _ fun k _ =>
    (hwn.1.1 _).const_mul _)).sub (hcs.1 t) |>.integrable_sq

/-- Hansen, **Theorem 14.25** (p. 476): if `e_t` is strictly stationary and ergodic white noise
and all roots of `α(z)` lie outside the unit circle, the ARMA(p, q) process
`Y_t = μ + b(L)e_t` (`b(L) = α(L)⁻¹θ(L)`, `μ = α₀/α(1)`) converges absolutely almost surely,
is strictly stationary and ergodic, solves the ARMA equation almost surely, and is almost surely
the covariance-stationary solution of Proposition 6.5; `b_j = O(j^p λ^j)` with
`Σ|b_j| < ∞` (`filt_arma_bound`, `arma_summable_coeff`). -/
theorem theorem_14_25 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |armaCoeff p q φ θ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) ∧
      IsARMASolution P p q φ θ c ε (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := arma_as_linear hε hstat herg hwn (arma_summable_coeff
    (q := q) (θ := θ) hst) (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
  exact ⟨h1, h2, h3, arma_solution_congr h4 (prop_6_5_a hwn hst c).2.2.1⟩

/-- Hansen, **Theorem 14.23** (p. 474): if `e_t` is strictly stationary and ergodic white noise
and all roots of `α(z)` lie outside the unit circle, the AR(p) process `Y_t = μ + α(L)⁻¹e_t`
is absolutely convergent, strictly stationary and ergodic, and solves the AR(p) equation. -/
theorem theorem_14_23 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |filtInv (arLag p φ) j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) ∧
      IsARMASolution P p 0 φ 0 c ε (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) := by
  have h := theorem_14_25 (q := 0) (θ := 0) hε hstat herg hwn hst c
  rwa [arma_coeff_ar] at h

/-- `|φ| < 1` is the stability condition for `1 − φz`. -/
theorem arma_stable_ar1 {φ : ℝ} (h : |φ| < 1) : IsStableAR 1 fun _ => φ := by
  intro z hz
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at hz
  have hφ0 : (φ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_zero] at hz
    exact one_ne_zero hz
  have hz' : z = (φ : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination -hz)
  rw [hz', norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact one_lt_inv₀ (abs_pos.2 (by exact_mod_cast hφ0)) |>.2 h

/-- Hansen, **Theorem 14.21** (p. 468), and Hayashi (6.2.2): if `e_t` is strictly stationary and
ergodic white noise and `|α₁| < 1`, the AR(1) process has the convergent representation
`Y_t = μ + Σ_j α₁^j e_{t−j}` with `μ = α₀/(1 − α₁)`; it is strictly stationary and ergodic and
solves `Y_t = α₀ + α₁Y_{t−1} + e_t` almost surely. -/
theorem theorem_14_21 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {α₀ α₁ : ℝ} (h1 : |α₁| < 1) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |α₁ ^ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω) ∧
      IsErgodicProc P (fun t ω => α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω) ∧
      ∀ t, ∀ᵐ ω ∂P, α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω =
        α₀ + α₁ * (α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε (t - 1) ω) + ε t ω := by
  obtain ⟨h1', h2, h3, h4⟩ := theorem_14_23 hε hstat herg hwn (arma_stable_ar1 h1) α₀
  rw [eq_6_1_20] at h1' h2 h3 h4
  simp only [Finset.range_one, Finset.sum_singleton] at h2 h3 h4
  refine ⟨h1', h2, h3, fun t => ?_⟩
  filter_upwards [h4 t] with ω hω
  simpa [maLag] using hω

/-- Hayashi, p. 102 (deferred from pass 1): an AR(1) with `|φ| < 1` driven by independent white
noise is ergodic stationary (the innovations are i.i.d., `as_iid_int`, and Theorem 14.21
applies). -/
theorem arma_ar1_iid {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {c φ : ℝ}
    (h1 : |φ| < 1) :
    IsStrictlyStationary P (fun t ω => c / (1 - φ) + asFilt (fun j => φ ^ j) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - φ) + asFilt (fun j => φ ^ j) ε t ω) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  obtain ⟨-, h2, h3, -⟩ := theorem_14_21 (α₀ := c) hε hst herg hwn h1
  exact ⟨h2, h3⟩

/-- Hayashi, **(6.2.5)** (p. 378), and Hansen's AR(1) moments (p. 468): for `|φ| < 1` the AR(1)
process `y_t = μ + Σ φ^j ε_{t−j}` has `γ_j = φ^j σ²/(1 − φ²)` and, if `σ² > 0`, `ρ_j = φ^j`. -/
theorem eq_6_2_5 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (h1 : |φ| < 1) (μ : ℝ)
    (j : ℕ) :
    autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
        φ ^ j * autocov P ε 0 / (1 - φ ^ 2) ∧
      (0 < autocov P ε 0 → autocorr P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j = φ ^ j) := by
  have hψ : Summable fun k => |φ ^ k| := by
    simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) h1
  have hφ2 : φ ^ 2 < 1 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hγ : ∀ j : ℕ, autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
      φ ^ j * autocov P ε 0 / (1 - φ ^ 2) := by
    intro j
    rw [(prop_6_1_b hwn hψ μ).2 j]
    have e : ∑' k : ℕ, φ ^ (j + k) * φ ^ k = φ ^ j * ∑' k : ℕ, (φ ^ 2) ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    rw [e, tsum_geometric_of_lt_one (sq_nonneg φ) hφ2]
    field_simp
  refine ⟨hγ j, fun hσ => ?_⟩
  rw [autocorr, hγ j]
  have h0 := hγ 0
  simp only [Nat.cast_zero, pow_zero, one_mul] at h0
  rw [h0]
  have : 0 < 1 - φ ^ 2 := by linarith
  field_simp

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample means of serially correlated processes (Hayashi §6.5, pp. 400–402)

* Hayashi, **(6.5.2)** (p. 401): `Var(√n ȳ) = γ₀ + 2 Σ_{j=1}^{n−1} (1 − j/n) γ_j` (`eq_6_5_2`, from
  pass 1's Hansen (14.8), `eq_14_8`).
* Hayashi, **Proposition 6.8(a)** (p. 401) and Analytical Exercise 9: if `γ_j → 0` then
  `ȳ → μ` in mean square (`prop_6_8_a`, `exercise_6_9_a` the Cesàro step).
* Hayashi, **Proposition 6.8(b)** (p. 401) and Analytical Exercise 10: if `Σ_j γ_j` converges
  (absolute summability is not needed, Hayashi's footnote 6), then
  `Var(√n ȳ) → γ₀ + 2 Σ_{j≥1} γ_j` (`prop_6_8_b`, with Kronecker's lemma
  `(1/n) Σ_{j=1}^n j a_j → 0`, `exercise_6_10_a`). For a `ℤ`-indexed process with summable
  autocovariances the limit, the long-run variance, is `Σ_{j=−∞}^{∞} γ_j`
  (`smean_lrv_int`, `smean_tendsto_lrv`), which is the spectral density
  `S(0) = Σ_τ γ_τ = 2π s(0)` of Ljungqvist–Sargent's (2.11.1) at frequency zero
  (`smean_lrv_spec`; Hayashi p. 402).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.5.2)** (p. 401): `Var(√n ȳ) = γ₀ + 2 Σ_{j=1}^{n−1} (1 − j/n) γ_j` (written with
`j = l + 1` for `l < n`; the `j = n` term has coefficient `0`). -/
theorem eq_6_5_2 {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    Var[fun ω => √(n : ℝ) * sampleMean X n ω; P] =
      autocov P X 0 + 2 * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [variance_const_mul, eq_14_8 h hn, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- Hayashi, **Analytical Exercise 9(a)** (p. 437): if `a_j → 0` then
`(1/n) Σ_{j=1}^n a_j → 0`. -/
theorem exercise_6_9_a {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a (j + 1)) atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat 1).2 ha).cesaro

/-- The mean of the sample mean of a covariance-stationary process is `μ`. -/
theorem smean_integral {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    ∫ ω, sampleMean X n ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [sampleMean, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (h.1 k).integrable one_le_two]
  simp only [h.2.1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Hayashi, **Proposition 6.8(a)** (p. 401) and **Analytical Exercise 9(b)**: for a
covariance-stationary process with `γ_j → 0`, `Var(ȳ) → 0` and `ȳ → μ` in mean square. -/
theorem prop_6_8_a {X : ℕ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Tendsto (fun j : ℕ => autocov P X j) atTop (𝓝 0)) :
    Tendsto (fun n => Var[sampleMean X n; P]) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, (sampleMean X n ω - ∫ ω, X 0 ω ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => |autocov P X 0| / n +
      2 * ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, |autocov P X (l + 1)|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => |autocov P X 0| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (exercise_6_9_a (a := fun j => |autocov P X j|) (by
      simpa using hγ.abs)).const_mul 2
    simpa using h1.add h2
  have hvar : Tendsto (fun n => Var[sampleMean X n; P]) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => variance_nonneg _ _) ?_ hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [eq_14_8 h hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hterm : ∀ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) ≤
        |autocov P X (l + 1)| := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have h0 : 0 ≤ 1 - ((l : ℝ) + 1) / n := by
        rw [sub_nonneg, div_le_one hn']
        exact_mod_cast hl'
      have h1 : 1 - ((l : ℝ) + 1) / n ≤ 1 := by
        have : 0 ≤ ((l : ℝ) + 1) / n := by positivity
        linarith
      calc (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1)
          ≤ |(1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1)| := le_abs_self _
        _ = (1 - ((l : ℝ) + 1) / n) * |autocov P X (l + 1)| := by
            rw [abs_mul, abs_of_nonneg h0]
        _ ≤ |autocov P X (l + 1)| := by
            nlinarith [abs_nonneg (autocov P X (l + 1))]
    have hs := Finset.sum_le_sum hterm
    have e1 : autocov P X 0 / n ≤ |autocov P X 0| / n :=
      div_le_div_of_nonneg_right (le_abs_self _) hn'.le
    have e2 : 2 / (n : ℝ) * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) *
        autocov P X (l + 1) ≤ 2 * ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, |autocov P X (l + 1)|) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
        (by norm_num)
    linarith
  refine ⟨hvar, hvar.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm : AEMeasurable (sampleMean X n) P := by
    have : sampleMean X n = fun ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
      funext ω
      simp [sampleMean]
    rw [this]
    exact ((Finset.aemeasurable_fun_sum _ fun k _ => (h.1 k).aestronglyMeasurable.aemeasurable)
      ).const_mul _
  rw [variance_eq_integral hm, smean_integral h hn]

/-- Abel summation: `Σ_{l<n} (l + 1) b_l = n S_n − Σ_{l<n} S_l` with `S_k = Σ_{l<k} b_l`. -/
theorem smean_abel (b : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range n, ((l : ℝ) + 1) * b l =
      n * ∑ l ∈ Finset.range n, b l - ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k, b l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ (fun k =>
      ∑ l ∈ Finset.range k, b l)]
    push_cast
    ring

/-- Hayashi, **Analytical Exercise 10(a)** (p. 438), Kronecker's lemma: if `Σ_j a_j` converges
(here `a_{l+1} = b_l` and `S_n = Σ_{l<n} b_l → s`) then `(1/n) Σ_{j=1}^n j a_j → 0`. -/
theorem exercise_6_10_a {b : ℕ → ℝ} {s : ℝ}
    (hb : Tendsto (fun n => ∑ l ∈ Finset.range n, b l) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ((l : ℝ) + 1) * b l) atTop
      (𝓝 0) := by
  have hc := hb.cesaro
  have h := hb.sub hc
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [smean_abel]
  field_simp

/-- Hayashi, **Proposition 6.8(b)** (p. 401) and **Analytical Exercise 10(b)**: if
`Σ_{j≥1} γ_j` converges (to `S`), then `Var(√n ȳ) → γ₀ + 2S`; absolute summability is not
needed (footnote 6). -/
theorem prop_6_8_b {X : ℕ → Ω → ℝ} (h : IsCovStationary P X) {S : ℝ}
    (hS : Tendsto (fun n => ∑ l ∈ Finset.range n, autocov P X (l + 1)) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => Var[fun ω => √(n : ℝ) * sampleMean X n ω; P]) atTop
      (𝓝 (autocov P X 0 + 2 * S)) := by
  have hk := exercise_6_10_a hS
  have hlim := (tendsto_const_nhds (x := autocov P X 0)).add ((hS.sub hk).const_mul 2)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [eq_6_5_2 h hn]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

omit [IsProbabilityMeasure P] in
/-- The long-run variance of a `ℤ`-indexed process with summable autocovariances:
`Σ_{j=−∞}^{∞} γ_j = γ₀ + 2 Σ_{j≥1} γ_j` (Hayashi p. 401, using `γ_{−j} = γ_j`). -/
theorem smean_lrv_int {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Summable fun j : ℤ => autocov P X j) :
    ∑' j : ℤ, autocov P X j = autocov P X 0 + 2 * ∑' l : ℕ, autocov P X ((l : ℤ) + 1) := by
  have h1 : Summable fun n : ℕ => autocov P X n := hγ.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => autocov P X (-((n : ℤ) + 1)) :=
    hγ.comp_injective fun a b hab => by simpa using hab
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  simp only [eq_2_2_2 h]
  push_cast
  ring

/-- Hayashi, Proposition 6.8(b) for a `ℤ`-indexed process with summable autocovariances: the
long-run variance `lim Var(√n ȳ)` of the observations `y_0, …, y_{n−1}` is `Σ_{j=−∞}^{∞} γ_j`. -/
theorem smean_tendsto_lrv {X : ℤ → Ω → ℝ} (h : IsCovStationary P X)
    (hγ : Summable fun j : ℤ => autocov P X j) :
    Tendsto (fun n : ℕ => Var[fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω; P])
      atTop (𝓝 (∑' j : ℤ, autocov P X j)) := by
  have hN : IsCovStationary P (fun k : ℕ => X k) :=
    ⟨fun t => h.1 t, fun t => by simpa using h.2.1 t, fun t j => by
      have := h.2.2 t j
      push_cast at this ⊢
      exact this⟩
  have hs : Summable fun l : ℕ => autocov P X ((l : ℤ) + 1) :=
    hγ.comp_injective fun a b hab => by simpa using hab
  have hS : Tendsto (fun n => ∑ l ∈ Finset.range n, autocov P (fun k : ℕ => X k) (l + 1)) atTop
      (𝓝 (∑' l : ℕ, autocov P X ((l : ℤ) + 1))) := by
    refine hs.hasSum.tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun l _ => ?_
    simp [autocov]
  have h0 : autocov P (fun k : ℕ => X k) 0 = autocov P X 0 := by simp [autocov]
  rw [smean_lrv_int h hγ, ← h0]
  exact prop_6_8_b hN hS

/-- Hayashi, p. 402: the long-run variance equals the value of the autocovariance-generating
function at `z = 1`, i.e. `2π` times the spectrum at frequency zero; here as Ljungqvist–Sargent's
spectral density (2.11.1) `S(0) = Σ_τ γ_τ` of the `1 × 1` covariogram. -/
theorem smean_lrv_spec (γ : ℤ → ℝ) :
    LS.TimeSeries.spec_density (fun τ => (Matrix.of fun _ _ => γ τ : Matrix Unit Unit ℝ)) 0 () () =
      ((∑' τ : ℤ, γ τ : ℝ) : ℂ) := by
  simp only [LS.TimeSeries.spec_density, Matrix.of_apply, mul_zero, neg_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  exact (Complex.ofReal_tsum γ).symm

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The CLT for linear processes (Hayashi §6.5, pp. 402, 405–406)

* Hayashi, **Review Question 6.5.2** (p. 406): for an MA(∞) with absolutely summable
  coefficients, the long-run variance is `Σ_{j=−∞}^{∞} γ_j = σ² (Σ_j ψ_j)²` (`review_6_5_2`), from
  the identity `Σ_k ψ_k² + 2 Σ_{l≥1} Σ_k ψ_{l+k}ψ_k = (Σ ψ_k)²` (`lclt_lrv_identity`).
* Hayashi, **Proposition 6.9** (p. 402; the book cites Anderson and Brockwell–Davis): if
  `y_t = μ + Σ ψ_j ε_{t−j}` with `ε` independent white noise and `Σ|ψ_j| < ∞`, then
  `√n(ȳ − μ) →d N(0, σ²(Σψ_j)²)` (`prop_6_9`). Proof by martingale approximation: the
  i.i.d. part `ψ(1) n^{−1/2} Σ ε_t` satisfies Billingsley's CLT (pass 1's `mdsclt_scalar`), and
  the remainder `n^{−1/2} Σ_t (y_t − μ − ψ(1)ε_t)` has second moment
  `σ²[r₀ + 2Σ_{l<n}(1 − (l+1)/n) r_{l+1} − 2ψ(1)Σ_{l<n}(1 − l/n)ψ_l + ψ(1)²] → 0`
  (`lclt_remainder_norm_sq`, `lclt_remainder_tendsto`), with `r_l = Σ_k ψ_{l+k}ψ_k`, by
  Kronecker's lemma and the identity above; Slutsky (F4's `eq_2_1_7`) concludes. No condition
  beyond absolute summability (such as `Σ j|ψ_j| < ∞` for a Beveridge–Nelson decomposition) is
  needed.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics

/-! ### The long-run variance of an MA(∞) -/

/-- The weighted Kronecker step: if `Σ_{l<n} b_l → S` then
`Σ_{l<n} (1 − (l+1)/n) b_l → S`. -/
theorem lclt_weighted_tendsto {b : ℕ → ℝ} {S : ℝ}
    (hb : Tendsto (fun n => ∑ l ∈ Finset.range n, b l) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * b l) atTop (𝓝 S) := by
  have h := hb.sub (exercise_6_10_a hb)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-- The identity behind Review Question 6.5.2: with `r_l = Σ_k ψ_{l+k}ψ_k`,
`r₀ + 2 Σ_{l≥0} r_{l+1} = (Σ_k ψ_k)²` for absolutely summable `ψ`. -/
theorem lclt_lrv_identity {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) :
    ∑' k, ψ (0 + k) * ψ k + 2 * ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k = (∑' k, ψ k) ^ 2 := by
  have hs : Summable ψ := hψ.of_abs
  set M := ∑' k, |ψ k| with hM
  have hle : ∀ k, |ψ k| ≤ M := fun k => hψ.le_tsum k fun j _ => abs_nonneg _
  have hP : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  -- the upper triangle `C`
  set F : ℕ → ℕ → ℝ := fun k l => ψ k * ψ (l + 1 + k) with hF
  have hFs : Summable (Function.uncurry F) := by
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1 + p.1) := by
      intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (by omega)
    have h2 := hP.comp_injective hinj
    refine Summable.of_norm_bounded h2 fun p => ?_
    obtain ⟨a, b⟩ := p
    simp [hF]
  -- the lower triangle `A`
  set G : ℕ → ℕ → ℝ := fun k m => if m < k then ψ k * ψ m else 0 with hG
  have hGs : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hP fun p => ?_
    obtain ⟨a, b⟩ := p
    simp only [hG, Function.uncurry_apply_pair]
    split_ifs
    · simp
    · simp only [norm_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC : ∑' k, ψ k * ∑' l, ψ (l + 1 + k) = ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k := by
    have e : ∀ k, ψ k * ∑' l, ψ (l + 1 + k) = ∑' l, F k l := fun k => by
      rw [← tsum_mul_left]
    rw [tsum_congr e, ← hFs.tsum_comm]
    exact tsum_congr fun l => tsum_congr fun k => mul_comm _ _
  have hA : ∑' k, ψ k * ∑ m ∈ Finset.range k, ψ m = ∑' k, ψ k * ∑' l, ψ (l + 1 + k) := by
    have h1 : ∀ k, ψ k * ∑ m ∈ Finset.range k, ψ m = ∑' m, G k m := by
      intro k
      rw [tsum_eq_sum (s := Finset.range k) fun m hm => by
        simp [hG, show ¬ m < k by simpa using hm], Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm => by simp [hG, Finset.mem_range.1 hm]
    have h2 : ∀ m, ∑' k, G k m = ψ m * ∑' l, ψ (l + 1 + m) := by
      intro m
      rw [linproc_tsum_shift (j := m + 1) fun k hk => by simp [hG, show ¬ m < k by omega],
        ← tsum_mul_left]
      refine tsum_congr fun l => ?_
      simp only [hG, show m < l + (m + 1) by omega, ↓reduceIte]
      rw [show l + (m + 1) = l + 1 + m by omega]
      ring
    simp only [h1]
    rw [← hGs.tsum_comm]
    exact tsum_congr h2
  -- split `ψ_k s`
  have hsplit : ∀ k, ψ k * ∑' m, ψ m = ψ k * ∑ m ∈ Finset.range k, ψ m + ψ k * ψ k +
      ψ k * ∑' l, ψ (l + 1 + k) := by
    intro k
    rw [← hs.sum_add_tsum_nat_add k, ((summable_nat_add_iff k).2 hs).tsum_eq_zero_add]
    simp only [zero_add]
    ring
  have hsA : Summable fun k => ψ k * ∑ m ∈ Finset.range k, ψ m := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hψ.sum_le_tsum _ fun j _ => abs_nonneg _)
  have hsB : Summable fun k => ψ k * ψ k := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hle k) (abs_nonneg _)
  have hsC : Summable fun k => ψ k * ∑' l, ψ (l + 1 + k) := by
    refine Summable.of_norm_bounded (hψ.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsk : Summable fun l => |ψ (l + 1 + k)| := by
      have := (summable_nat_add_iff (1 + k)).2 hψ
      refine this.congr fun l => ?_
      rw [add_assoc]
    refine (linproc_abs_tsum_le hsk).trans ?_
    exact Summable.tsum_le_tsum_of_inj (fun l => l + 1 + k) (fun a b h => by
        simp only at h
        omega)
      (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hsk hψ
  have htot : (∑' k, ψ k) ^ 2 = ∑' k, ψ k * ∑ m ∈ Finset.range k, ψ m +
      ∑' k, ψ k * ψ k + ∑' k, ψ k * ∑' l, ψ (l + 1 + k) := by
    rw [sq, ← tsum_mul_right, ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC]
    exact tsum_congr fun k => by rw [hsplit k]
  rw [htot, hA, hC]
  simp only [zero_add]
  ring

/-- The triangular counting identity `Σ_{t<n} Σ_{s≤t} f(t − s) = Σ_{l<n} (n − l) f(l)`. -/
theorem lclt_count_tri (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, (if s ≤ t then f (t - s) else 0) =
      ∑ l ∈ Finset.range n, ((n : ℝ) - l) * f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ s ∈ Finset.range (n + 1), (if s ≤ n then f (n - s) else 0) =
        ∑ l ∈ Finset.range (n + 1), f l := by
      rw [← Finset.sum_range_reflect f (n + 1)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := Finset.mem_range.1 hs
      simp only [show s ≤ n by omega, ↓reduceIte]
      congr 1
    have hcol : ∀ t ∈ Finset.range n, (if n ≤ t then f (t - n) else 0) = 0 := by
      intro t ht
      simp [show ¬ n ≤ t by have := Finset.mem_range.1 ht; omega]
    rw [Finset.sum_range_succ, hrow]
    have h2 : ∀ t ∈ Finset.range n, ∑ s ∈ Finset.range (n + 1), (if s ≤ t then f (t - s) else 0)
        = ∑ s ∈ Finset.range n, (if s ≤ t then f (t - s) else 0) := by
      intro t ht
      rw [Finset.sum_range_succ, hcol t ht, add_zero]
    rw [Finset.sum_congr rfl h2, ih, Finset.sum_range_succ (fun l => ((↑(n + 1) : ℝ) - l) * f l),
      Finset.sum_range_succ f]
    have e : ∀ l ∈ Finset.range n, ((↑(n + 1) : ℝ) - l) * f l = ((n : ℝ) - l) * f l + f l := by
      intro l _
      push_cast
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    push_cast
    ring

/-! ### The remainder of the martingale approximation -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `⟪ψ(L)ε̃_t, ψ(L)ε̃_s⟫ = σ² r_{|t−s|}` with `r_l = Σ_k ψ_{l+k}ψ_k`. -/
theorem lclt_inner_ZZ {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (t s : ℕ) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (linFilt ψ (centLift P ε hwn.1.1) s) =
      autocov P ε 0 * ∑' k, ψ (Int.natAbs ((t : ℤ) - s) + k) * ψ k := by
  have hs := linproc_summable_centLift hwn.1 hψ
  rcases le_total s t with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := linproc_wn_inner hwn s j (hs _) (hs _)
    push_cast at e ⊢
    rw [e]
    congr 2
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := linproc_wn_inner hwn t j (hs _) (hs _)
    rw [real_inner_comm]
    push_cast at e ⊢
    rw [e]
    congr 2
    have : ((t : ℤ) - (t + j)) = -(j : ℤ) := by ring
    simp [this]

/-- `⟪ψ(L)ε̃_t, ε̃_s⟫ = σ² ψ_{t−s}` for `s ≤ t`, and `0` for `s > t`. -/
theorem lclt_inner_ZV {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (t s : ℕ) :
    inner ℝ (linFilt ψ (centLift P ε hwn.1.1) t) (centLift P ε hwn.1.1 s) =
      if s ≤ t then autocov P ε 0 * ψ (t - s) else 0 := by
  rw [linproc_inner_left (linproc_summable_centLift hwn.1 hψ t)]
  simp only [linproc_gram hwn.1]
  have hγ : ∀ m : ℤ, autocov P ε m = if m = 0 then autocov P ε 0 else 0 := by
    intro m
    split_ifs with hm
    · rw [hm]
    · exact hwn.2.2 m hm
  split_ifs with hst
  · rw [tsum_eq_single (t - s)]
    · rw [hγ]
      simp only [show ((t : ℤ) - ((t - s : ℕ) : ℤ) - s) = 0 by push_cast [Nat.cast_sub hst]; ring,
        ↓reduceIte]
      ring
    · intro k hk
      rw [hγ]
      simp only [show ((t : ℤ) - (k : ℤ) - s) ≠ 0 by omega, ↓reduceIte, mul_zero]
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [hγ]
    simp only [show ((t : ℤ) - (k : ℤ) - s) ≠ 0 by omega, ↓reduceIte, mul_zero]

/-- The squared norm of the remainder
`Σ_{t<n} (ψ(L)ε̃_t − ψ(1)ε̃_t)`:
`σ²[n r₀ + 2 Σ_{l<n} (n − l − 1) r_{l+1} − 2ψ(1) Σ_{l<n} (n − l) ψ_l + n ψ(1)²]`. -/
theorem lclt_remainder_norm_sq {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (n : ℕ) :
    ‖∑ t ∈ Finset.range n, (linFilt ψ (centLift P ε hwn.1.1) t -
        (∑' k, ψ k) • centLift P ε hwn.1.1 t)‖ ^ 2 =
      autocov P ε 0 * ((n * ∑' k, ψ (0 + k) * ψ k + 2 * ∑ l ∈ Finset.range n,
        ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k) -
        2 * (∑' k, ψ k) * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l +
        n * (∑' k, ψ k) ^ 2) := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set Z : ℕ → Lp ℝ 2 P := fun t => linFilt ψ (centLift P ε hwn.1.1) t with hZ
  set V : ℕ → Lp ℝ 2 P := fun t => centLift P ε hwn.1.1 t with hV
  have hZZ : ∀ t s, inner ℝ (Z t) (Z s) = σ2 * ∑' k, ψ (Int.natAbs ((t : ℤ) - s) + k) * ψ k :=
    fun t s => lclt_inner_ZZ hwn hψ t s
  have hZV : ∀ t s, inner ℝ (Z t) (V s) = if s ≤ t then σ2 * ψ (t - s) else 0 :=
    fun t s => lclt_inner_ZV hwn hψ t s
  have hVZ : ∀ t s, inner ℝ (V t) (Z s) = if t ≤ s then σ2 * ψ (s - t) else 0 := fun t s => by
    rw [real_inner_comm]
    exact hZV s t
  have hVV : ∀ t s : ℕ, inner ℝ (V t) (V s) = if t = s then σ2 else 0 := by
    intro t s
    simp only [hV, linproc_gram hwn.1]
    split_ifs with h
    · subst h
      simp [hσ2]
    · exact hwn.2.2 _ (by omega)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  simp only [Finset.sum_sub_distrib]
  -- the four double sums
  have h1 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, inner ℝ (Z t) (Z s) =
      σ2 * (n * ∑' k, ψ (0 + k) * ψ k + 2 * ∑ l ∈ Finset.range n,
        ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k) := by
    simp only [hZZ, ← Finset.mul_sum]
    rw [varmean_double_sum (fun m => ∑' k, ψ (m + k) * ψ k) n]
  have h2 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (Z t) (V s) =
      c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
    calc ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (Z t) (V s)
        = c * ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, inner ℝ (Z t) (V s) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
      _ = c * ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n,
          (if s ≤ t then σ2 * ψ (t - s) else 0) := by simp only [hZV]
      _ = c * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * (σ2 * ψ l) := by
          rw [lclt_count_tri (fun l => σ2 * ψ l) n]
      _ = c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * inner ℝ (V t) (Z s) =
      c * σ2 * ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l := by
    rw [Finset.sum_comm]
    simp only [hVZ]
    rw [← h2]
    simp only [hZV]
  have h4 : ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, c * (c * inner ℝ (V t) (V s)) =
      n * c ^ 2 * σ2 := by
    simp only [hVV, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_ite_of_true (fun x hx => Finset.mem_range.1 hx)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [hZ, hV] at h1 h2 h3 h4
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- The remainder is `o(√n)` in mean square: `‖Σ_{t<n} (ψ(L)ε̃_t − ψ(1)ε̃_t)‖²/n → 0`. -/
theorem lclt_remainder_tendsto {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖∑ t ∈ Finset.range n,
      (linFilt ψ (centLift P ε hwn.1.1) t - (∑' k, ψ k) • centLift P ε hwn.1.1 t)‖ ^ 2) atTop
      (𝓝 0) := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set r : ℕ → ℝ := fun m => ∑' k, ψ (m + k) * ψ k with hr
  have hF := linproc_summable_shift_prod hψ
  have hrs : Summable fun l : ℕ => r (l + 1) := by
    have h1 : Summable fun m : ℕ => r m := by
      refine Summable.of_norm_bounded hF.prod fun m => ?_
      rw [Real.norm_eq_abs]
      refine (linproc_abs_tsum_le ((hF.prod_factor m).congr fun k => by simp [abs_mul])).trans
        (le_of_eq (tsum_congr fun k => by simp [abs_mul]))
    exact (summable_nat_add_iff 1).2 h1
  have hA := lclt_weighted_tendsto hrs.hasSum.tendsto_sum_nat
  have hB : Tendsto (fun n : ℕ => ∑ l ∈ Finset.range n, (1 - (l : ℝ) / n) * ψ l) atTop (𝓝 c) := by
    have h1 := lclt_weighted_tendsto hψ.of_abs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ψ l) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        hψ.of_abs.hasSum.tendsto_sum_nat
      simpa using this
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hlim := (tendsto_const_nhds (x := r 0)).add (hA.const_mul 2) |>.sub
    (hB.const_mul (2 * c)) |>.add (tendsto_const_nhds (x := c ^ 2)) |>.const_mul σ2
  have hval : σ2 * (r 0 + 2 * ∑' l, r (l + 1) - 2 * c * c + c ^ 2) = 0 := by
    have hid := lclt_lrv_identity hψ
    simp only [hr]
    rw [hid]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [lclt_remainder_norm_sq hwn hψ n]
  have e1 : ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * ∑' k, ψ (l + 1 + k) * ψ k =
      n * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * r (l + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hr]
    field_simp
  have e2 : ∑ l ∈ Finset.range n, ((n : ℝ) - l) * ψ l =
      n * ∑ l ∈ Finset.range n, (1 - (l : ℝ) / n) * ψ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [e1, e2]
  simp only [hr, zero_add]
  field_simp
  ring

/-- Hayashi, **Review Question 6.5.2** (p. 406): for an MA(∞) with absolutely summable
coefficients, the long-run variance `γ₀ + 2 Σ_{j≥1} γ_j` (the asymptotic variance of `√n ȳ` by
Proposition 6.8(b)) is `σ² (Σ_j ψ_j)²`. -/
theorem review_6_5_2 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    autocov P (maInf P μ ψ ε hwn.1.1) 0 +
        2 * ∑' l : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) ((l : ℤ) + 1) =
      autocov P ε 0 * (∑' k, ψ k) ^ 2 := by
  have hb := (prop_6_1_b hwn hψ μ).2
  have h0 := hb 0
  have hl : ∀ l : ℕ, autocov P (maInf P μ ψ ε hwn.1.1) ((l : ℤ) + 1) =
      autocov P ε 0 * ∑' k, ψ (l + 1 + k) * ψ k := fun l => by
    have := hb (l + 1)
    push_cast at this
    exact this
  simp only [Nat.cast_zero] at h0
  rw [h0, tsum_congr hl, tsum_mul_left, ← lclt_lrv_identity hψ]
  ring

omit [IsProbabilityMeasure P] in
/-- An m.d.s. scaled by a constant is an m.d.s. -/
theorem lclt_mds_const_mul {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (c : ℝ) : IsMDS P ℱ (fun k ω => c * g k ω) := by
  refine ⟨fun k => (h.1 k).const_mul c, fun k => (h.2.1 k).const_mul c, fun k => ?_⟩
  change P[(fun ω => c * g k ω) | ℱ k] =ᵐ[P] 0
  have e : (fun ω => c * g k ω) = c • g k := rfl
  rw [e]
  filter_upwards [condExp_smul c (g k) (ℱ k), h.2.2 k] with ω h1 h2
  rw [h1, Pi.smul_apply, h2]
  simp

/-- Hayashi, **Proposition 6.9** (p. 402; CLT for MA(∞)): if `y_t = μ + Σ_j ψ_j ε_{t−j}` with
`{ε_t}` independent white noise and `Σ|ψ_j| < ∞`, then
`√n (ȳ − μ) →d N(0, σ² (Σ_j ψ_j)²)` (`ȳ` the mean of `y_0, …, y_{n−1}`; by
`review_6_5_2` the variance is the long-run variance `Σ_j γ_j`). -/
theorem prop_6_9 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) (μ : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (autocov P ε 0 * (∑' k, ψ k) ^ 2).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) * (sampleMean (fun (k : ℕ) ω => μ + asFilt ψ ε k ω) n ω - μ)) atTop Z
      (fun _ => P) Q' := by
  set c := ∑' k, ψ k with hc
  set σ2 := autocov P ε 0 with hσ2
  set εN : ℕ → Ω → ℝ := fun k => ε k with hεN
  have hRS : RandomSample P εN :=
    ⟨fun k => hε k, hind.precomp Nat.cast_injective, fun k => by
      simpa [hεN] using hid k⟩
  obtain ⟨hstN, hergN⟩ := erg_randomSample hRS
  have hε0 : ∫ ω, εN 0 ω ∂P = 0 := by simpa [hεN] using hwn.2.1 0
  have hmds := lclt_mds_const_mul (mds_of_iid hRS ((hwn.1.1 0).integrable one_le_two) hε0) c
  have hmeas : Measurable fun x : ℝ => c * x := measurable_const.mul measurable_id
  have hL : MemLp (fun ω => c * εN 0 ω) 2 P := (hwn.1.1 0).const_mul c
  have hvar : ∫ ω, (c * εN 0 ω) ^ 2 ∂P = σ2 * c ^ 2 := by
    have h1 : σ2 = ∫ ω, ε 0 ω ^ 2 ∂P := by
      rw [hσ2, autocov, covariance, hwn.2.1 0]
      simp [sq]
    simp only [hεN, mul_pow, integral_const_mul]
    rw [h1]
    push_cast
    ring
  have hZ' : HasLaw Z (gaussianReal 0 (∫ ω, (c * εN 0 ω) ^ 2 ∂P).toNNReal) Q' := by
    rw [hvar]
    exact hZ
  have hM := mdsclt_scalar hmds (stat_comp (fun k => hRS.measurable k) hstN hmeas)
    (erg_comp hergN hmeas) hL hZ'
  -- the remainder
  obtain ⟨hstZ, hergZ⟩ := as_iid_int hε hind hid
  have hident := (arma_as_linear hε hstZ hergZ hwn hψ μ).2.2.2
  set V := centLift P ε hwn.1.1 with hV
  set v : ℕ → Lp ℝ 2 P := fun n => ∑ t ∈ Finset.range n,
    (linFilt ψ V t - c • V t) with hv
  set R : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n,
    (μ + asFilt ψ ε k ω - μ - c * εN k ω) with hR
  have hRv : ∀ n, R n =ᵐ[P] fun ω => (√(n : ℝ))⁻¹ * v n ω := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, μ + asFilt ψ ε k ω - μ - c * εN k ω =
        (linFilt ψ V k - c • V k : Lp ℝ 2 P) ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [hident k, linproc_wn_centLift hwn k,
        Lp.coeFn_sub (linFilt ψ V k) (c • V k), Lp.coeFn_smul c (V k)] with ω h1 h2 h3 h4
      rw [h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
      have h2' : V k ω = ε k ω := h2
      have h1' : asFilt ψ ε k ω = linFilt ψ V k ω := by
        have : μ + asFilt ψ ε k ω = μ + linFilt ψ V k ω := h1
        linarith
      rw [h2', h1']
      simp only [hεN]
      ring
    filter_upwards [hall, Lp.coeFn_fun_finsetSum (Finset.range n)
      (fun t => linFilt ψ V t - c • V t)] with ω h1 h2
    simp only [hR, hv]
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hRm : ∀ n, AEMeasurable (R n) P := fun n =>
    (aemeasurable_const.mul (Lp.aestronglyMeasurable (v n)).aemeasurable).congr (hRv n).symm
  have hRL : ∀ n : ℕ, MemLp (fun ω => (√(n : ℝ))⁻¹ * v n ω) 2 P := fun n =>
    (Lp.memLp (v n)).const_mul _
  have hRmean : ∀ n : ℕ, ∫ ω, (√(n : ℝ))⁻¹ * v n ω ∂P = 0 := by
    intro n
    rw [integral_const_mul, linproc_integral_eq_inner_one, hv, sum_inner]
    simp only [inner_sub_left, inner_smul_left, linproc_linFilt_inner_one hwn.1
      (linproc_summable_centLift hwn.1 hψ _), hV, linproc_centLift_inner_one hwn.1]
    simp
  have hRvar : Tendsto (fun n : ℕ => Var[fun ω => (√(n : ℝ))⁻¹ * v n ω; P]) atTop
      (𝓝 0) := by
    refine (lclt_remainder_tendsto hwn hψ).congr fun n => ?_
    rw [variance_of_integral_eq_zero ((Lp.aestronglyMeasurable (v n)).aemeasurable.const_mul _)
      (hRmean n)]
    simp only [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [linproc_norm_sq_eq_integral]
  have hRp : TendstoInMeasure P R atTop (fun _ => 0) := by
    have := (modes_chebychev_wlln (μ := 0) hRL (by simp [hRmean]) hRvar).2
    exact this.congr' (Eventually.of_forall fun n => (hRv n).symm) (ae_eq_refl _)
  have hsum := eq_2_1_7 hM hRp hRm
  refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_eq_refl _)
  simp only [hR, sampleMean, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    rw [← mul_add, ← Finset.sum_add_distrib]
    have e : ∀ k ∈ Finset.range n, c * εN k ω + (μ + asFilt ψ ε k ω - μ - c * εN k ω) =
        μ + asFilt ψ ε k ω - μ := fun k _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Projection on the infinite past (Hansen §§14.14–14.15, pp. 460–461)

In a real Hilbert space, `pastSpan V t` is the closed linear span of `{V_s : s < t}` and
`projErr V t = V_t − P_{t−1}[V_t]` is the error of the orthogonal projection of `V_t` onto it
(Hansen's projection theorem for Hilbert spaces, cited to Brockwell–Davis Theorem 2.3.1, is
Mathlib's `Submodule.starProjection`). The errors are orthogonal to the past (`proj_err_orth`),
mutually orthogonal (`proj_err_uncorr`), no longer than `V_t` (`proj_err_norm_le`) and
orthogonal to any vector orthogonal to all `V_s` (`proj_err_orth_of`).

Hansen, **Theorem 14.16** (p. 461) for a covariance-stationary `Y_t` (`theorem_14_16`), with
`V_t` the centred `L²` class of `Y_t`: `Y_t = μ + P_{t−1}[Y_t] + e_t`, `E e_t = 0`,
`E(e_{t−j}e_t) = 0` for `j ≥ 1`, and `E e_t² ≤ var Y_t ≤ E Y_t² < ∞`. Hansen projects on
`(1, Ỹ_{t−1})`; projecting the centred variable on the centred past is the same projection.

Not formalised (recorded in `docs/source-map.md`): that `σ² = E e_t²` does not depend on `t`
(it needs the unitary shift of the closed span), the strict stationarity of `e_t` for strictly
stationary `Y_t` (it needs a measurable version of the projection), and the Wold decomposition
(Hansen **Theorems 14.17–14.18**, which Hansen only sketches and cites to Brockwell–Davis
Theorem 5.7.1).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hansen, §14.14, p. 460: the closed linear span of the infinite past `{V_s : s < t}`. -/
noncomputable def pastSpan (V : ℤ → E) (t : ℤ) : Submodule ℝ E :=
  (Submodule.span ℝ (V '' Set.Iio t)).topologicalClosure

/-- The closed span of the past is complete. -/
theorem proj_complete [CompleteSpace E] (V : ℤ → E) (t : ℤ) : CompleteSpace (pastSpan V t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Hansen, (14.18), p. 460: the projection error `e_t = V_t − P_{t−1}[V_t]`. -/
noncomputable def projErr [CompleteSpace E] (V : ℤ → E) (t : ℤ) : E :=
  letI := proj_complete V t
  V t - (pastSpan V t).starProjection (V t)

/-- The past spans increase with `t`. -/
theorem proj_pastSpan_mono (V : ℤ → E) {s t : ℤ} (h : s ≤ t) : pastSpan V s ≤ pastSpan V t :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono fun _ hr =>
    lt_of_lt_of_le hr h))

/-- `V_s` lies in the past span at `t` for `s < t`. -/
theorem proj_mem_pastSpan (V : ℤ → E) {s t : ℤ} (h : s < t) : V s ∈ pastSpan V t :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, h, rfl⟩)

/-- The projection error is orthogonal to the past. -/
theorem proj_err_orth [CompleteSpace E] (V : ℤ → E) (t : ℤ) {w : E} (hw : w ∈ pastSpan V t) :
    inner ℝ (projErr V t) w = 0 := by
  have := proj_complete V t
  exact Submodule.starProjection_inner_eq_zero (V t) w hw

/-- The projection error at `t − j` lies in the past span at `t` for `j ≥ 1`. -/
theorem proj_err_mem [CompleteSpace E] (V : ℤ → E) {s t : ℤ} (h : s < t) :
    projErr V s ∈ pastSpan V t := by
  have := proj_complete V s
  refine Submodule.sub_mem _ (proj_mem_pastSpan V h) ?_
  exact proj_pastSpan_mono V h.le (Submodule.starProjection_apply_mem _ _)

/-- Hansen, Theorem 14.16 (p. 461), in a Hilbert space: projection errors at different dates
are orthogonal (`E(e_{t−j}e_t) = 0`, `j ≥ 1`). -/
theorem proj_err_uncorr [CompleteSpace E] (V : ℤ → E) {s t : ℤ} (h : s < t) :
    inner ℝ (projErr V s) (projErr V t) = 0 := by
  rw [real_inner_comm]
  exact proj_err_orth V t (proj_err_mem V h)

/-- Hansen, (14.19), p. 461: `‖e_t‖ ≤ ‖V_t‖` (`σ² = E e_t² ≤ E Y_t²`). -/
theorem proj_err_norm_le [CompleteSpace E] (V : ℤ → E) (t : ℤ) : ‖projErr V t‖ ≤ ‖V t‖ := by
  have := proj_complete V t
  have horth : inner ℝ ((pastSpan V t).starProjection (V t)) (projErr V t) = 0 := by
    rw [real_inner_comm]
    exact proj_err_orth V t (Submodule.starProjection_apply_mem _ _)
  have hsum : (pastSpan V t).starProjection (V t) + projErr V t = V t := by
    simp [projErr]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  nlinarith [norm_nonneg (projErr V t), norm_nonneg (V t),
    mul_self_nonneg ‖(pastSpan V t).starProjection (V t)‖]

/-- If `u` is orthogonal to every `V_s`, it is orthogonal to the projection errors. -/
theorem proj_err_orth_of [CompleteSpace E] (V : ℤ → E) {u : E}
    (hu : ∀ s, inner ℝ (V s) u = 0) (t : ℤ) : inner ℝ (projErr V t) u = 0 := by
  have := proj_complete V t
  have hle : pastSpan V t ≤ (ℝ ∙ u)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨s, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hu s
  have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1
    (hle (Submodule.starProjection_apply_mem (pastSpan V t) (V t)))
  rw [projErr, inner_sub_left, hu t, h1, sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, **Theorem 14.16** (p. 461): for a covariance-stationary `Y_t`, with
`P_{t−1}[Y_t]` the projection on the closed span of the past and `e_t = Y_t − μ − P_{t−1}[Y_t]`
(in `L²`): `Y_t = μ + P_{t−1}[Y_t] + e_t`, `E e_t = 0`, `E(e_{t−j}e_t) = 0` for `j ≥ 1`, and
`E e_t² ≤ var(Y_t) ≤ E Y_t² < ∞`. -/
theorem theorem_14_16 {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (t : ℤ) :
    (∀ᵐ ω ∂P, Y t ω = ∫ ω, Y 0 ω ∂P +
        (centLift P Y h.1 t - projErr (centLift P Y h.1) t : Lp ℝ 2 P) ω +
        projErr (centLift P Y h.1) t ω) ∧
      ∫ ω, projErr (centLift P Y h.1) t ω ∂P = 0 ∧
      (∀ j : ℕ, 1 ≤ j → ∫ ω, projErr (centLift P Y h.1) (t - j) ω *
        projErr (centLift P Y h.1) t ω ∂P = 0) ∧
      ∫ ω, projErr (centLift P Y h.1) t ω ^ 2 ∂P ≤ autocov P Y 0 ∧
      autocov P Y 0 ≤ ∫ ω, Y t ω ^ 2 ∂P := by
  set V := centLift P Y h.1 with hV
  refine ⟨?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · filter_upwards [linproc_centLift_ae h.1 t, Lp.coeFn_sub (V t) (projErr V t)] with ω h1 h2
    rw [h2, Pi.sub_apply]
    have h1' : V t ω = Y t ω - ∫ ω, Y 0 ω ∂P := h1
    rw [h1']
    ring
  · rw [linproc_integral_eq_inner_one]
    exact proj_err_orth_of V (fun s => linproc_centLift_inner_one h s) t
  · rw [← linproc_inner_eq_integral]
    exact proj_err_uncorr V (by omega)
  · rw [← linproc_norm_sq_eq_integral]
    have h1 := proj_err_norm_le V t
    have h2 : ‖V t‖ ^ 2 = autocov P Y 0 := by
      rw [← real_inner_self_eq_norm_sq, hV, linproc_gram h, sub_self]
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have h2 : autocov P Y 0 = Var[Y t; P] := by
      rw [autocov, ← h.2.2 t 0, add_zero,
        covariance_self ((h.1 t).aestronglyMeasurable.aemeasurable)]
    rw [h2]
    exact variance_le_expectation_sq (h.1 t).aestronglyMeasurable

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Revisions of expectations and Gordin's martingale approximation (Hayashi §6.5, pp. 402–404)

The Hilbert-space core of Gordin's CLT (Hayashi **Proposition 6.10**, p. 404). In a real
inner product space `H` (later `L²(P)`), let `K s` (`s ∈ ℤ`) be an increasing family of closed
subspaces with orthogonal projections `E_s` (later: the conditional expectations
`E(· | I_s)` given the information `I_s = (y_s, y_{s−1}, …)`). Hayashi's **revision of
expectations** `r_{tk} = E(y_t | I_{t−k}) − E(y_t | I_{t−k−1})` (p. 403) is the operator
`revOp K s = E_s − E_{s−1}` applied to `y_t`, with `s = t − k`.

* Algebra of revisions: `revOp K s` maps into `K s` (`rev_mem`), is killed by `E_r` for `r < s`
  (`rev_proj_rev_of_lt`), vanishes on `K r` for `r < s` (`rev_of_mem_lt`), is a symmetric
  idempotent (`rev_rev_self`, `rev_inner_symm`), and revisions at different dates are
  orthogonal (`rev_inner_rev_of_ne`, `rev_norm_sq_sum_range`).
* Hayashi's **telescoping sum** (p. 403, finite form): for `y ∈ K t`,
  `y = Σ_{k<n} r_{t,k} + E_{t−n} y` (`rev_telescope`); under Gordin's condition (b) the
  remainder vanishes and `y_t = Σ_k r_{tk}` (`rev_hasSum_telescope`).
* The autocovariance as a sum of products of revisions,
  `⟨y_t, w⟩ = Σ_k ⟨r_{t,k}, E_{t−k}w − E_{t−k−1}w⟩` (`rev_inner_hasSum`), and the bound
  `|⟨y_t, y_{t+j}⟩| ≤ Σ_k a_k a_{k+j}` when `‖r_{t,k}‖ ≤ a_k` (`rev_inner_le`).
* **Gordin's martingale approximation**: `gordinMD K Y s = Σ_j r_{s+j, j}` (the revision at
  date `s` of all present and future `y`) lies in `K s` and is orthogonal to `K (s − 1)`
  (`rev_md_mem`, `rev_proj_md`): a martingale difference. With `‖r_{t,k}‖ ≤ a_k`,
  `A = Σ a_k < ∞` and `T_m = Σ_{i} a_{i+m+1}`,
  `‖Σ_{t<n} (y_t − e_t)‖² ≤ 2A Σ_{m<n} T_m` (`rev_approx_bound`), so
  `‖Σ_{t<n}(y_t − e_t)‖²/n → 0` (`rev_approx_tendsto`).

The bound is the Hannan–Heyde form of Gordin's argument (Hannan 1973; Hall–Heyde 1980,
Theorem 5.4), which is the version that uses exactly Hayashi's condition (c)
`Σ_j (E r_{tj}²)^{1/2} < ∞`.
-/

namespace Econometrics.ErgodicStationary

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hayashi, p. 403: the revision operator `E_s − E_{s−1}`, so that the revision of
expectations `r_{tk} = E(y_t | I_{t−k}) − E(y_t | I_{t−k−1})` is `revOp K (t − k) y_t`. -/
noncomputable def revOp (K : ℤ → Submodule ℝ H) [∀ s, (K s).HasOrthogonalProjection] (s : ℤ) :
    H →L[ℝ] H :=
  (K s).starProjection - (K (s - 1)).starProjection

/-- Gordin's martingale difference `e_s = Σ_{j ≥ 0} r_{s+j, j}`: the revision at date `s` of
the expectations of `y_s, y_{s+1}, …`. -/
noncomputable def gordinMD (K : ℤ → Submodule ℝ H) [∀ s, (K s).HasOrthogonalProjection]
    (Y : ℤ → H) (s : ℤ) : H :=
  ∑' j : ℕ, revOp K s (Y (s + j))

variable {K : ℤ → Submodule ℝ H} [∀ s, (K s).HasOrthogonalProjection]

/-! ### The algebra of revisions -/

/-- The revision operator applied to a vector. -/
theorem rev_apply (s : ℤ) (v : H) :
    revOp K s v = (K s).starProjection v - (K (s - 1)).starProjection v := rfl

/-- The projection on a smaller subspace absorbs the projection on a larger one. -/
theorem rev_proj_proj_of_le (hK : Monotone K) {s r : ℤ} (h : s ≤ r) (v : H) :
    (K s).starProjection ((K r).starProjection v) = (K s).starProjection v :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (hK h)) v

/-- The projection fixes the members of its subspace. -/
theorem rev_proj_of_mem {s : ℤ} {v : H} (hv : v ∈ K s) : (K s).starProjection v = v :=
  (Submodule.starProjection_eq_self_iff).2 hv

/-- The projection on a larger subspace fixes the projection on a smaller one. -/
theorem rev_proj_proj_of_ge (hK : Monotone K) {s r : ℤ} (h : s ≤ r) (v : H) :
    (K r).starProjection ((K s).starProjection v) = (K s).starProjection v :=
  rev_proj_of_mem (hK h (Submodule.starProjection_apply_mem _ v))

/-- A revision at date `s` is in `K s` (it is known at date `s`). -/
theorem rev_mem (hK : Monotone K) (s : ℤ) (v : H) : revOp K s v ∈ K s :=
  (K s).sub_mem (Submodule.starProjection_apply_mem _ v)
    (hK (by omega : s - 1 ≤ s) (Submodule.starProjection_apply_mem _ v))

/-- A revision at date `s` is unpredictable from any earlier date `r < s`. -/
theorem rev_proj_rev_of_lt (hK : Monotone K) {r s : ℤ} (h : r < s) (v : H) :
    (K r).starProjection (revOp K s v) = 0 := by
  rw [rev_apply, map_sub, rev_proj_proj_of_le hK h.le,
    rev_proj_proj_of_le hK (by omega : r ≤ s - 1), sub_self]

/-- A vector known at date `r` has no revision at any later date `s > r`. -/
theorem rev_of_mem_lt (hK : Monotone K) {r s : ℤ} (h : r < s) {v : H} (hv : v ∈ K r) :
    revOp K s v = 0 := by
  rw [rev_apply, rev_proj_of_mem (hK h.le hv),
    rev_proj_of_mem (hK (by omega : r ≤ s - 1) hv), sub_self]

/-- The revision operator is idempotent. -/
theorem rev_rev_self (hK : Monotone K) (s : ℤ) (v : H) :
    revOp K s (revOp K s v) = revOp K s v := by
  have h1 := rev_proj_of_mem (rev_mem hK s v)
  have h2 := rev_proj_rev_of_lt hK (by omega : s - 1 < s) v
  calc revOp K s (revOp K s v)
      = (K s).starProjection (revOp K s v) - (K (s - 1)).starProjection (revOp K s v) := rfl
    _ = revOp K s v := by rw [h1, h2, sub_zero]

/-- Revision operators at different dates annihilate each other. -/
theorem rev_rev_of_ne (hK : Monotone K) {s r : ℤ} (h : s ≠ r) (v : H) :
    revOp K s (revOp K r v) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [rev_apply, rev_proj_rev_of_lt hK h, rev_proj_rev_of_lt hK (by omega : s - 1 < r),
      sub_self]
  · exact rev_of_mem_lt hK h (rev_mem hK r v)

/-- The revision operator is symmetric. -/
theorem rev_inner_symm (s : ℤ) (u v : H) :
    inner ℝ (revOp K s u) v = inner ℝ u (revOp K s v) := by
  rw [rev_apply, rev_apply, inner_sub_left, inner_sub_right,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]

/-- Revisions at different dates are orthogonal (uncorrelated). -/
theorem rev_inner_rev_of_ne (hK : Monotone K) {s r : ℤ} (h : s ≠ r) (u v : H) :
    inner ℝ (revOp K s u) (revOp K r v) = 0 := by
  rw [rev_inner_symm, rev_rev_of_ne hK h, inner_zero_right]

/-- `⟨r_s u, v⟩ = ⟨r_s u, r_s v⟩`. -/
theorem rev_inner_left (hK : Monotone K) (s : ℤ) (u v : H) :
    inner ℝ (revOp K s u) v = inner ℝ (revOp K s u) (revOp K s v) := by
  rw [← rev_inner_symm s (revOp K s u) v, rev_rev_self hK]

/-- A revision at date `s` is orthogonal to everything known at an earlier date. -/
theorem rev_inner_proj_of_lt (hK : Monotone K) {r s : ℤ} (h : r < s) (u v : H) :
    inner ℝ (revOp K s u) ((K r).starProjection v) = 0 := by
  rw [← Submodule.inner_starProjection_left_eq_right, rev_proj_rev_of_lt hK h, inner_zero_left]

/-- Pythagoras for revisions at the distinct dates `c, c − 1, …, c − N + 1`. -/
theorem rev_norm_sq_sum_range (hK : Monotone K) (c : ℤ) (w : ℕ → H) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, revOp K (c - k) (w k)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖revOp K (c - k) (w k)‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
    have h0 : inner ℝ (∑ k ∈ Finset.range N, revOp K (c - k) (w k))
        (revOp K (c - N) (w N)) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_rev_of_ne hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    rw [h0]
    ring

/-- Pythagoras for revisions at the distinct dates `0, 1, …, N − 1`. -/
theorem rev_norm_sq_sum_up (hK : Monotone K) (w : ℕ → H) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, revOp K k (w k)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖revOp K k (w k)‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
    have h0 : inner ℝ (∑ k ∈ Finset.range N, revOp K k (w k)) (revOp K N (w N)) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_rev_of_ne hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    rw [h0]
    ring

/-! ### The telescoping sum (Hayashi p. 403) -/

/-- Hayashi, p. 403, the telescoping sum (finite form): for `y` known at date `t`,
`y = (r_{t0} + r_{t1} + ⋯ + r_{t,n−1}) + E(y | I_{t−n})`. -/
theorem rev_telescope {t : ℤ} {v : H} (hv : v ∈ K t) (n : ℕ) :
    v = ∑ k ∈ Finset.range n, revOp K (t - k) v + (K (t - n)).starProjection v := by
  induction n with
  | zero => simp [rev_proj_of_mem hv]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, rev_apply]
    have e : t - ((n + 1 : ℕ) : ℤ) = t - n - 1 := by push_cast; ring
    rw [e, sub_add_cancel]
    exact ih

/-- Hayashi, p. 403, the telescoping sum `y_t = Σ_{j≥0} r_{tj}`: if `E(y | I_{t−n}) → 0`
(Gordin's condition (b)), the partial sums of the revisions converge to `y`. -/
theorem rev_tendsto_telescope {t : ℤ} {v : H} (hv : v ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection v‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, revOp K (t - k) v) atTop (𝓝 v) := by
  have h : Tendsto (fun n : ℕ => v - (K (t - n)).starProjection v) atTop (𝓝 (v - 0)) :=
    tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2 hb)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  nth_rewrite 1 [rev_telescope hv n]
  abel

/-! ### Autocovariances as sums of products of revisions -/

/-- `⟨y, w⟩ = Σ_k ⟨r_{t,k} y, r_{t,k} w⟩` for `y` known at date `t` with `E(y | I_{t−n}) → 0`,
whenever the series converges absolutely. -/
theorem rev_inner_hasSum (hK : Monotone K) {t : ℤ} {v : H} (hv : v ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection v‖) atTop (𝓝 0)) (w : H)
    (hs : Summable fun k : ℕ => inner ℝ (revOp K (t - k) v) (revOp K (t - k) w)) :
    HasSum (fun k : ℕ => inner ℝ (revOp K (t - k) v) (revOp K (t - k) w)) (inner ℝ v w) := by
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  have h := ((rev_tendsto_telescope hv hb).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
  refine h.congr fun n => ?_
  rw [sum_inner]
  exact Finset.sum_congr rfl fun k _ => rev_inner_left hK _ _ _

/-- The cross-covariance bound behind Hayashi's claim (Prop. 6.10, p. 404) that Gordin's
condition makes the autocovariances absolutely summable: if the revisions of `u` and `v` satisfy
`‖r_{t,k}(u)‖ ≤ a_k`, `‖r_{t,k}(v)‖ ≤ b_k` with `Σ a_k < ∞`, `Σ b_k < ∞`, then
`|⟨u_t, v_{t+j}⟩| ≤ Σ_k a_k b_{k+j}`. -/
theorem rev_inner_le2 (hK : Monotone K) {U V : ℤ → H} {a b : ℕ → ℝ} (ha : Summable a)
    (hbs : Summable b)
    (hua : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (U t)‖ ≤ a k)
    (hvb : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (V t)‖ ≤ b k) {t : ℤ} (hU : U t ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (U t)‖) atTop (𝓝 0)) (j : ℕ) :
    |inner ℝ (U t) (V (t + j))| ≤ ∑' k, a k * b (k + j) := by
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hua 0 k)
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hvb 0 k)
  have hb2 : ∀ k : ℕ, ‖revOp K (t - k) (V (t + j))‖ ≤ b (k + j) := by
    intro k
    have := hvb (t + j) (k + j)
    have e : t + (j : ℤ) - ((k + j : ℕ) : ℤ) = t - k := by push_cast; ring
    rwa [e] at this
  have hbd : ∀ k : ℕ, ‖inner ℝ (revOp K (t - k) (U t)) (revOp K (t - k) (V (t + j)))‖ ≤
      a k * b (k + j) := by
    intro k
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hua t k) (hb2 k) (norm_nonneg _) (ha0 k))
  have hsb : Summable fun k => a k * b (k + j) := by
    have hc : ∀ k, b (k + j) ≤ ∑' i, b i := fun k =>
      hbs.le_tsum (k + j) fun i _ => hb0 i
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha0 k) (hb0 _))
      (fun k => mul_le_mul_of_nonneg_left (hc k) (ha0 k)) (ha.mul_right _)
  have hs := Summable.of_norm_bounded hsb hbd
  rw [← (rev_inner_hasSum hK hU hb _ hs).tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hbd hsb)

/-- The autocovariance bound behind Hayashi's claim (Prop. 6.10, p. 404) that Gordin's
condition makes the autocovariances absolutely summable: if `‖r_{t,k}‖ ≤ a_k` for all
`t, k` with `Σ a_k < ∞`, then `|⟨y_t, y_{t+j}⟩| ≤ Σ_k a_k a_{k+j}`. -/
theorem rev_inner_le (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {t : ℤ} (hY : Y t ∈ K t)
    (hb : Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0)) (j : ℕ) :
    |inner ℝ (Y t) (Y (t + j))| ≤ ∑' k, a k * a (k + j) :=
  rev_inner_le2 hK ha ha hab hab hY hb j

/-- The double sum `Σ_j Σ_k a_k b_{k+j}` is at most `(Σ a)(Σ b)`: the bounds of
`rev_inner_le2` are summable in `j`. -/
theorem rev_summable_bound2 {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) :
    Summable (fun j : ℕ => ∑' k, a k * b (k + j)) := by
  have hP : Summable fun p : ℕ × ℕ => a p.1 * b p.2 :=
    ha.mul_of_nonneg hb (fun k => ha0 k) fun k => hb0 k
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.2, p.2 + p.1) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hQ : Summable fun p : ℕ × ℕ => a p.2 * b (p.2 + p.1) :=
    hP.comp_injective hinj
  exact hQ.prod

/-- The double sum `Σ_j Σ_k a_k a_{k+j}` is at most `(Σ a)²`: the bounds of `rev_inner_le`
are summable in `j`. -/
theorem rev_summable_bound {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ k, 0 ≤ a k) :
    Summable (fun j : ℕ => ∑' k, a k * a (k + j)) :=
  rev_summable_bound2 ha ha ha0 ha0

/-! ### Gordin's martingale approximation -/

variable [CompleteSpace H]

/-- The revisions entering `e_s = Σ_j r_{s+j,j}` are summable when `‖r_{t,k}‖ ≤ a_k` with
`Σ a_k < ∞` (Hayashi's condition (c)). -/
theorem rev_md_summable {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    Summable fun j : ℕ => revOp K s (Y (s + j)) :=
  Summable.of_norm_bounded ha fun j => by
    have := hab (s + j) j
    rwa [add_sub_cancel_right] at this

omit [CompleteSpace H] in
/-- `‖e_s‖ ≤ Σ_k a_k`. -/
theorem rev_norm_md_le {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    ‖gordinMD K Y s‖ ≤ ∑' j, a j :=
  tsum_of_norm_bounded ha.hasSum fun j => by
    have := hab (s + j) j
    rwa [add_sub_cancel_right] at this

/-- The revision at date `s` of `e_s` is `e_s` itself. -/
theorem rev_rev_md_self (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    revOp K s (gordinMD K Y s) = gordinMD K Y s := by
  rw [gordinMD, ContinuousLinearMap.map_tsum _ (rev_md_summable ha hab s)]
  exact tsum_congr fun j => rev_rev_self hK _ _

/-- The revision of `e_s` at any other date is zero. -/
theorem rev_rev_md_ne (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {r s : ℤ} (h : r ≠ s) :
    revOp K r (gordinMD K Y s) = 0 := by
  rw [gordinMD, ContinuousLinearMap.map_tsum _ (rev_md_summable ha hab s)]
  simp [rev_rev_of_ne hK h]

/-- `e_s` is known at date `s`. -/
theorem rev_md_mem (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    gordinMD K Y s ∈ K s := by
  rw [← rev_rev_md_self hK ha hab s]
  exact rev_mem hK s _

/-- `e_s` is unpredictable from every earlier date: `E(e_s | I_r) = 0` for `r < s`. -/
theorem rev_proj_md_of_lt (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) {r s : ℤ} (h : r < s) :
    (K r).starProjection (gordinMD K Y s) = 0 := by
  rw [← rev_rev_md_self hK ha hab s]
  exact rev_proj_rev_of_lt hK h _

/-- `e_s` is a martingale difference: `E(e_s | I_{s−1}) = 0`. -/
theorem rev_proj_md (hK : Monotone K) {Y : ℤ → H} {a : ℕ → ℝ} (ha : Summable a)
    (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k) (s : ℤ) :
    (K (s - 1)).starProjection (gordinMD K Y s) = 0 :=
  rev_proj_md_of_lt hK ha hab (by omega)

/-- Gordin's martingale approximation (Hannan–Heyde bound): with `‖r_{t,k}‖ ≤ a_k`,
`A = Σ a_k` and `T_m = Σ_i a_{i+m+1}`, and `E(y_t | I_{t−n}) → 0` for every `t`,
`‖Σ_{t<n} (y_t − e_t)‖² ≤ 2A Σ_{m<n} T_m`. -/
theorem rev_approx_bound (hK : Monotone K) {Y : ℤ → H} (hY : ∀ t, Y t ∈ K t) {a : ℕ → ℝ}
    (ha : Summable a) (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k)
    (hb : ∀ t : ℤ, Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0))
    (n : ℕ) :
    ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2 ≤
      2 * (∑' j, a j) * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1)) := by
  set A := ∑' j, a j with hA
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hab 0 k)
  set T : ℕ → ℝ := fun m => ∑' i, a (i + (m + 1)) with hT
  have hT0 : ∀ m, 0 ≤ T m := fun m => tsum_nonneg fun i => ha0 _
  have hTA : ∀ m, T m ≤ A := by
    intro m
    have h := ha.sum_add_tsum_nat_add (m + 1)
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), a i := Finset.sum_nonneg fun i _ => ha0 i
    simp only [hT, hA]
    linarith
  set U : ℕ → ℝ := fun m => ∑ t ∈ Finset.range n, a (t + (m + 1)) with hU
  have hUT : ∀ m, U m ≤ T m := fun m =>
    ((summable_nat_add_iff (m + 1)).2 ha).sum_le_tsum _ fun i _ => ha0 _
  have hU0 : ∀ m, 0 ≤ U m := fun m => Finset.sum_nonneg fun t _ => ha0 _
  have hUsum : ∀ M, ∑ m ∈ Finset.range M, U m ≤ ∑ t ∈ Finset.range n, T t := by
    intro M
    simp only [hU]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    have e : ∀ m, a (t + (m + 1)) = a (m + (t + 1)) := fun m => by congr 1; ring
    simp only [e]
    exact ((summable_nat_add_iff (t + 1)).2 ha).sum_le_tsum _ fun i _ => ha0 _
  set D := ∑ t ∈ Finset.range n, (Y t - gordinMD K Y t) with hD
  set c : ℤ := (n : ℤ) - 1 with hc
  have hDmem : D ∈ K c := by
    refine Submodule.sum_mem _ fun t ht => ?_
    have htc : (t : ℤ) ≤ c := by
      have := Finset.mem_range.1 ht
      omega
    exact (K c).sub_mem (hK htc (hY t)) (hK htc (rev_md_mem hK ha hab t))
  -- the revisions of `D` at dates `c − k`, `k < n`
  have hlow : ∀ k < n, ‖revOp K (c - k) D‖ ≤ T k := by
    intro k hk
    set p : ℕ := n - 1 - k with hp
    have hcp : c - k = (p : ℤ) := by omega
    have hpn : p < n := by omega
    rw [hcp, hD, map_sum]
    simp only [map_sub]
    rw [Finset.sum_sub_distrib]
    have hmd : ∑ t ∈ Finset.range n, revOp K p (gordinMD K Y t) = gordinMD K Y p := by
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.2 hpn)
        (fun t _ htp => rev_rev_md_ne hK ha hab (by exact_mod_cast htp.symm)),
        rev_rev_md_self hK ha hab]
    have hn : n = p + (k + 1) := by omega
    have hY' : ∑ t ∈ Finset.range n, revOp K p (Y t) =
        ∑ i ∈ Finset.range (k + 1), revOp K p (Y ((p : ℤ) + i)) := by
      have h0 : ∑ t ∈ Finset.range p, revOp K p (Y t) = 0 :=
        Finset.sum_eq_zero fun (t : ℕ) ht => rev_of_mem_lt hK
          (by have := Finset.mem_range.1 ht; exact_mod_cast this) (hY (t : ℤ))
      rw [hn, Finset.sum_range_add, h0, zero_add]
      push_cast
      rfl
    have hsplit := (rev_md_summable ha hab (p : ℤ)).sum_add_tsum_nat_add (k + 1)
    rw [hmd, hY', gordinMD, ← hsplit, sub_add_cancel_left, norm_neg]
    refine tsum_of_norm_bounded ((summable_nat_add_iff (k + 1)).2 ha).hasSum fun j => ?_
    have := hab ((p : ℤ) + ((j + (k + 1) : ℕ) : ℤ)) (j + (k + 1))
    rwa [add_sub_cancel_right] at this
  -- the revisions of `D` at dates `c − n − m < 0`
  have hhigh : ∀ m : ℕ, ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ≤ U m := by
    intro m
    have hs : c - ((n + m : ℕ) : ℤ) = -1 - m := by push_cast; omega
    rw [hs, hD, map_sum]
    simp only [map_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_zero fun t _ => rev_rev_md_ne hK ha hab
      (by omega), sub_zero]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have := hab t (t + (m + 1))
    have e : (t : ℤ) - ((t + (m + 1) : ℕ) : ℤ) = -1 - m := by push_cast; ring
    rwa [e] at this
  -- the remainder
  set R : ℕ → ℝ := fun M => ∑ t ∈ Finset.range n,
    ‖(K ((t : ℤ) - ((M + (t + 1) : ℕ) : ℤ))).starProjection (Y t)‖ with hR
  have hRt : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range n) fun t _ =>
      (hb t).comp (tendsto_add_atTop_nat (t + 1))
    simp only [Finset.sum_const_zero] at h
    exact h
  have hbound : ∀ M : ℕ, ‖D‖ ^ 2 ≤ 2 * A * ∑ m ∈ Finset.range n, T m + R M ^ 2 := by
    intro M
    have htel := rev_telescope hDmem (n + M)
    have horth : inner ℝ (∑ k ∈ Finset.range (n + M), revOp K (c - k) D)
        ((K (c - ((n + M : ℕ) : ℤ))).starProjection D) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => rev_inner_proj_of_lt hK ?_ _ _
      have := Finset.mem_range.1 hk
      omega
    have hnorm : ‖D‖ ^ 2 = ∑ k ∈ Finset.range (n + M), ‖revOp K (c - k) D‖ ^ 2 +
        ‖(K (c - ((n + M : ℕ) : ℤ))).starProjection D‖ ^ 2 := by
      conv_lhs => rw [htel]
      rw [norm_add_sq_real, horth, rev_norm_sq_sum_range hK c (fun _ => D)]
      ring
    have hrem : ‖(K (c - ((n + M : ℕ) : ℤ))).starProjection D‖ ≤ R M := by
      rw [hD, map_sum]
      simp only [map_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_zero fun t _ =>
        rev_proj_md_of_lt hK ha hab (by push_cast; omega), sub_zero]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => le_of_eq ?_)
      have e : c - ((n + M : ℕ) : ℤ) = (t : ℤ) - ((M + (t + 1) : ℕ) : ℤ) := by
        rw [hc]
        push_cast
        ring
      rw [e]
    have hsum : ∑ k ∈ Finset.range (n + M), ‖revOp K (c - k) D‖ ^ 2 ≤
        2 * A * ∑ m ∈ Finset.range n, T m := by
      rw [Finset.sum_range_add]
      have h1 : ∑ k ∈ Finset.range n, ‖revOp K (c - k) D‖ ^ 2 ≤
          A * ∑ m ∈ Finset.range n, T m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have h := hlow k (Finset.mem_range.1 hk)
        calc ‖revOp K (c - k) D‖ ^ 2 ≤ T k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = T k * T k := sq _
          _ ≤ A * T k := mul_le_mul_of_nonneg_right (hTA k) (hT0 k)
      have h2 : ∑ m ∈ Finset.range M, ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ^ 2 ≤
          A * ∑ m ∈ Finset.range n, T m := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hUsum M) (by
          rw [hA]; exact tsum_nonneg ha0))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        calc ‖revOp K (c - ((n + m : ℕ) : ℤ)) D‖ ^ 2 ≤ U m ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hhigh m) 2
          _ = U m * U m := sq _
          _ ≤ A * U m := mul_le_mul_of_nonneg_right ((hUT m).trans (hTA m)) (hU0 m)
      push_cast at h2 ⊢
      linarith
    rw [hnorm]
    have := pow_le_pow_left₀ (norm_nonneg _) hrem 2
    linarith
  have hlim : Tendsto (fun M => 2 * A * ∑ m ∈ Finset.range n, T m + R M ^ 2) atTop
      (𝓝 (2 * A * ∑ m ∈ Finset.range n, T m + 0 ^ 2)) :=
    tendsto_const_nhds.add (hRt.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- Gordin's martingale approximation: `‖Σ_{t<n} (y_t − e_t)‖² / n → 0`. -/
theorem rev_approx_tendsto (hK : Monotone K) {Y : ℤ → H} (hY : ∀ t, Y t ∈ K t) {a : ℕ → ℝ}
    (ha : Summable a) (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp K (t - k) (Y t)‖ ≤ a k)
    (hb : ∀ t : ℤ, Tendsto (fun n : ℕ => ‖(K (t - n)).starProjection (Y t)‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2 / n) atTop
      (𝓝 0) := by
  have hT : Tendsto (fun m : ℕ => ∑' i, a (i + (m + 1))) atTop (𝓝 0) :=
    (tendsto_sum_nat_add a).comp (tendsto_add_atTop_nat 1)
  have hC := (hT.cesaro).const_mul (2 * ∑' j, a j)
  rw [mul_zero] at hC
  refine squeeze_zero (fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) (fun n => ?_) hC
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have h := rev_approx_bound hK hY ha hab hb n
    calc ‖∑ t ∈ Finset.range n, (Y t - gordinMD K Y t)‖ ^ 2
        ≤ 2 * (∑' j, a j) * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1)) := h
      _ = 2 * (∑' j, a j) * ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑' i, a (i + (m + 1))) * n := by
          field_simp

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gordin's condition and Gordin's CLT (Hayashi §6.5, pp. 402–404)

Hayashi's Gordin condition for an ergodic stationary process and **Proposition 6.10**
(Gordin's CLT), proved by Gordin's martingale approximation (`Revisions`) and pass 1's
Billingsley CLT (`mdsclt_scalar`) with F4's Slutsky lemma (`eq_2_1_7`).

The process is `y_t = f(x_t)` for a strictly stationary and ergodic `x : ℤ → Ω → E` (Hayashi's
own case is `x = y`, `f = id`, `prop_6_10`; the general `f` serves the vector theorem, where
`x` is the vector process and `f` a linear combination). The information set
`I_t = (x_t, x_{t−1}, …)` is `gordinInfo x t`, the σ-algebra of the past path.

* Stationarity of conditional expectations (`gordin_condExp_rep`): one measurable `g` on past
  paths gives `E(y_{s+j} | I_s) = g(x_s, x_{s−1}, …)` for every `s` (Doob–Dynkin plus the shift
  invariance of the law of `(past path, x_{s+j})`, `gordin_identDistrib`).
* In `L²(P)`, `E(· | I_t)` is the orthogonal projection on `gordinSub P x t` (`gordin_proj_ae`),
  so Hayashi's revisions `r_{tj}` are `revOp` of the `Revisions` module, with norms that depend
  only on `j` (`gordin_rev_rep`, `gordin_norm_eq_of_rep`, `gordin_setup`).
* Hayashi p. 403: condition (b) gives `E(y_t) = 0` (`gordin_integral_eq_zero`); the telescoping
  sum `y_t = Σ_j r_{tj}` (`gordin_telescope`); an m.d.s. satisfies Gordin's condition
  (`gordin_of_mds`).
* **Proposition 6.10**: the autocovariances are absolutely summable (`gordin_autocov_summable`,
  via `|γ_j| ≤ Σ_k a_k a_{k+j}`) and `√n ȳ →d N(0, Σ_j γ_j)` (`gordin_clt`, `prop_6_10`). Gordin's
  martingale difference `e_t = Σ_j r_{t+j,j}` is a fixed function of the past
  (`gordin_md_rep`), hence a strictly stationary ergodic m.d.s. with respect to
  `ℱ_k = I_{k−1}` (`gordinFiltration`); `E e_t² = Σ_j γ_j` because
  `‖Σ_{t<n}(y_t − e_t)‖²/n → 0`.

**Departures.** Conditions (b) and (c) are imposed at `t = 0` (Hayashi: "equivalent by
stationarity"). The sample mean is over `y_0, …, y_{n−1}`.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]

/-! ### Information sets -/

/-- Hayashi, p. 403: the information set `I_t = (x_t, x_{t−1}, x_{t−2}, …)`, the σ-algebra
generated by the infinite past of the process `x` at date `t`. -/
abbrev gordinInfo (x : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => pastPath (procPath x ω) t) inferInstance

/-- The past path at date `t` is measurable. -/
theorem gordin_measurable_past {x : ℤ → Ω → E} (hx : ∀ t, Measurable (x t)) (t : ℤ) :
    Measurable fun ω => pastPath (procPath x ω) t :=
  measurable_pi_iff.2 fun j => hx (t - j)

/-- The information set is a sub-σ-algebra. -/
theorem gordin_info_le {x : ℤ → Ω → E} (hx : ∀ t, Measurable (x t)) (t : ℤ) :
    gordinInfo x t ≤ mΩ :=
  (gordin_measurable_past hx t).comap_le

omit [MeasurableSpace E] in
/-- An earlier past path is a tail of a later one. -/
theorem gordin_past_drop (y : ℤ → E) {s t : ℤ} (h : s ≤ t) :
    pastPath y s = fun j => pastPath y t (j + (t - s).toNat) := by
  funext j
  simp only [pastPath]
  congr 1
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

omit mΩ in
/-- Information accumulates: `I_s ⊆ I_t` for `s ≤ t`. -/
theorem gordin_info_mono (x : ℤ → Ω → E) : Monotone (gordinInfo x) := by
  intro s t h
  have hm : Measurable fun z : ℕ → E => fun j => z (j + (t - s).toNat) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have e : (fun ω => pastPath (procPath x ω) s) =
      (fun z : ℕ → E => fun j => z (j + (t - s).toNat)) ∘
        fun ω => pastPath (procPath x ω) t := by
    funext ω
    exact gordin_past_drop _ h
  simp only [gordinInfo]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

omit mΩ in
/-- `x_s` is known at every date `t ≥ s`. -/
theorem gordin_measurable_info (x : ℤ → Ω → E) {s t : ℤ} (h : s ≤ t) :
    Measurable[gordinInfo x t] (x s) := by
  have e : x s = (fun z : ℕ → E => z 0) ∘ fun ω => pastPath (procPath x ω) s := by
    funext ω
    simp [pastPath]
  rw [e]
  exact ((measurable_pi_apply 0).comp (comap_measurable _)).mono (gordin_info_mono x h) le_rfl

omit [MeasurableSpace E] in
/-- The past path at date `s` is the past path at date `0` of the path shifted by `s`. -/
theorem gordin_past_tshift (y : ℤ → E) (s : ℤ) : pastPath y s = pastPath (tshift s y) 0 := by
  funext j
  simp only [pastPath, tshift_apply]
  congr 1
  ring

/-- Stationarity moves the pair (past path at `s`, `x_{s+j}`) to the pair at date `0`. -/
theorem gordin_identDistrib {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) (s j : ℤ) :
    IdentDistrib (fun ω => (pastPath (procPath x ω) s, x (s + j) ω))
      (fun ω => (pastPath (procPath x ω) 0, x j ω)) P P := by
  set Φ : (ℤ → E) → (ℕ → E) × E := fun z => (pastPath z 0, z j) with hΦdef
  have hΦ : Measurable Φ :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply j)
  have h1 : (fun ω => (pastPath (procPath x ω) s, x (s + j) ω)) =
      Φ ∘ tshift s ∘ procPath x := by
    funext ω
    simp only [Function.comp_apply, hΦdef, gordin_past_tshift (procPath x ω) s]
    rfl
  have h2 : (fun ω => (pastPath (procPath x ω) 0, x j ω)) = Φ ∘ procPath x := rfl
  have hp := measurable_procPath hx
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    exact (hΦ.comp ((measurable_tshift s).comp hp)).aemeasurable
  · rw [h2]
    exact (hΦ.comp hp).aemeasurable
  · rw [h1, h2, ← Measure.map_map hΦ ((measurable_tshift s).comp hp),
      ← Measure.map_map (measurable_tshift s) hp, ← Measure.map_map hΦ hp]
    have h := (isStrictlyStationary_iff_map_tshift hx).1 hst s
    rw [procLaw] at h
    rw [h]

/-- An integral over an event of the past is an integral against its indicator. -/
theorem gordin_setIntegral_eq {P : Measure Ω} {pz : Ω → ℕ → E} (hpz : Measurable pz)
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (u : Ω → ℝ) :
    ∫ ω in pz ⁻¹' B, u ω ∂P = ∫ ω, B.indicator (fun _ => (1 : ℝ)) (pz ω) * u ω ∂P := by
  rw [← integral_indicator (hpz hB)]
  congr 1
  funext ω
  by_cases hω : pz ω ∈ B
  · simp [Set.indicator, hω]
  · simp [Set.indicator, hω]

/-- **Stationarity of conditional expectations.** For a strictly stationary `x` and integrable
`y_t = f(x_t)`, there is one measurable `g` on past paths with
`E(y_{s+j} | I_s) = g(x_s, x_{s−1}, …)` for every date `s`. -/
theorem gordin_condExp_rep {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) {f : E → ℝ}
    (hf : Measurable f) (hint : Integrable (fun ω => f (x 0 ω)) P) (j : ℤ) :
    ∃ g : (ℕ → E) → ℝ, Measurable g ∧ ∀ s : ℤ,
      P[fun ω => f (x (s + j) ω) | gordinInfo x s] =ᵐ[P]
        fun ω => g (pastPath (procPath x ω) s) := by
  have hid : ∀ t, Integrable (fun ω => f (x t ω)) P := fun t =>
    ((stat_identDistrib hx hst t).comp hf).integrable_iff.2 hint
  obtain ⟨g, hg, hgeq⟩ := (stronglyMeasurable_condExp (m := gordinInfo x 0) (μ := P)
    (f := fun ω => f (x j ω))).exists_eq_measurable_comp
  refine ⟨g, hg.measurable, fun s => ?_⟩
  have hI := gordin_identDistrib hx hst s j
  have hm := gordin_info_le hx s
  have hpzs := gordin_measurable_past hx s
  have hpz0 := gordin_measurable_past hx 0
  have hgint0 : Integrable (fun ω => g (pastPath (procPath x ω) 0)) P := by
    have h : (fun ω => g (pastPath (procPath x ω) 0)) =
        P[fun ω => f (x j ω) | gordinInfo x 0] := hgeq.symm
    rw [h]
    exact integrable_condExp
  have hgint : Integrable (fun ω => g (pastPath (procPath x ω) s)) P :=
    (hI.comp (hg.measurable.comp measurable_fst)).integrable_iff.2 hgint0
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hid (s + j))
    (fun S _ _ => hgint.integrableOn) (fun S hS _ => ?_)
    (hg.measurable.comp (comap_measurable _)).aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hS
  have hF1 : Measurable fun p : (ℕ → E) × E => B.indicator (fun _ => (1 : ℝ)) p.1 * g p.1 :=
    ((measurable_const.indicator hB).comp measurable_fst).mul (hg.measurable.comp measurable_fst)
  have hF2 : Measurable fun p : (ℕ → E) × E => B.indicator (fun _ => (1 : ℝ)) p.1 * f p.2 :=
    ((measurable_const.indicator hB).comp measurable_fst).mul (hf.comp measurable_snd)
  have hS0 : MeasurableSet[gordinInfo x 0] ((fun ω => pastPath (procPath x ω) 0) ⁻¹' B) :=
    ⟨B, hB, rfl⟩
  rw [gordin_setIntegral_eq hpzs hB, gordin_setIntegral_eq hpzs hB]
  have e1 := (hI.comp hF1).integral_eq
  have e2 := (hI.comp hF2).integral_eq
  simp only [Function.comp_def] at e1 e2
  rw [e1, e2, ← gordin_setIntegral_eq hpz0 hB, ← gordin_setIntegral_eq hpz0 hB]
  have h : (fun ω => g (pastPath (procPath x ω) 0)) =
      P[fun ω => f (x j ω) | gordinInfo x 0] := hgeq.symm
  rw [h]
  exact setIntegral_condExp (gordin_info_le hx 0) (hid j) hS0

/-- The past path at any date has the law of the past path at date `0`. -/
theorem gordin_identDistrib_past {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) (s s' : ℤ) :
    IdentDistrib (fun ω => pastPath (procPath x ω) s) (fun ω => pastPath (procPath x ω) s')
      P P :=
  ((gordin_identDistrib hx hst s 0).comp measurable_fst).trans
    ((gordin_identDistrib hx hst s' 0).comp measurable_fst).symm

/-! ### The `L²` information subspaces -/

/-- The closed subspace `L²(I_t)` of `L²(P)` of square-integrable functions of the information
at date `t`; its orthogonal projection is `E(· | I_t)` (`gordin_proj_ae`). -/
noncomputable def gordinSub (P : Measure Ω) (x : ℤ → Ω → E) (t : ℤ) : Submodule ℝ (Lp ℝ 2 P) :=
  lpMeas ℝ ℝ (gordinInfo x t) 2 P

omit mΩ in
/-- The information subspaces increase. -/
theorem gordin_sub_mono {mΩ : MeasurableSpace Ω} (P : Measure Ω) (x : ℤ → Ω → E) :
    Monotone (gordinSub P x) := fun _ _ h _ hv =>
  mem_lpMeas_iff_aestronglyMeasurable.2
    ((mem_lpMeas_iff_aestronglyMeasurable.1 hv).mono (gordin_info_mono x h))

/-- The information subspaces have orthogonal projections. -/
theorem gordin_sub_hasOrth {P : Measure Ω} {x : ℤ → Ω → E} (hx : ∀ t, Measurable (x t))
    (t : ℤ) : (gordinSub P x t).HasOrthogonalProjection := by
  have : Fact (gordinInfo x t ≤ mΩ) := ⟨gordin_info_le hx t⟩
  unfold gordinSub
  infer_instance

/-- The orthogonal projection on `L²(I_s)` is the conditional expectation `E(· | I_s)`. -/
theorem gordin_proj_ae {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) [∀ s, (gordinSub P x s).HasOrthogonalProjection]
    (v : Lp ℝ 2 P) (s : ℤ) :
    ((gordinSub P x s).starProjection v : Ω → ℝ) =ᵐ[P] P[v | gordinInfo x s] := by
  have : Fact (gordinInfo x s ≤ mΩ) := ⟨gordin_info_le hx s⟩
  have h := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (gordin_info_le hx s)
  rw [Lp.toLp_coeFn] at h
  rw [Submodule.starProjection_apply]
  exact h

/-- The revision `E(v | I_s) − E(v | I_{s−1})` as a function. -/
theorem gordin_rev_ae {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) [∀ s, (gordinSub P x s).HasOrthogonalProjection]
    (v : Lp ℝ 2 P) (s : ℤ) :
    (revOp (gordinSub P x) s v : Ω → ℝ) =ᵐ[P]
      P[v | gordinInfo x s] - P[v | gordinInfo x (s - 1)] := by
  rw [rev_apply]
  filter_upwards [Lp.coeFn_sub ((gordinSub P x s).starProjection v)
    ((gordinSub P x (s - 1)).starProjection v), gordin_proj_ae hx v s,
    gordin_proj_ae hx v (s - 1)] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]

/-- Elements of `L²` with the same function of the past at two dates have the same norm. -/
theorem gordin_norm_eq_of_rep {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) {G : (ℕ → E) → ℝ}
    (hG : Measurable G) {v w : Lp ℝ 2 P} {s s' : ℤ}
    (hv : (v : Ω → ℝ) =ᵐ[P] fun ω => G (pastPath (procPath x ω) s))
    (hw : (w : Ω → ℝ) =ᵐ[P] fun ω => G (pastPath (procPath x ω) s')) : ‖v‖ = ‖w‖ := by
  have h2 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    have e1 : ∫ ω, v ω ^ 2 ∂P = ∫ ω, G (pastPath (procPath x ω) s) ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hv] with ω h; rw [h])
    have e2 : ∫ ω, w ω ^ 2 ∂P = ∫ ω, G (pastPath (procPath x ω) s') ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hw] with ω h; rw [h])
    rw [linproc_norm_sq_eq_integral, linproc_norm_sq_eq_integral, e1, e2]
    exact ((gordin_identDistrib_past hx hst s s').comp
      (hG.pow_const 2)).integral_eq
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- Stationary representation of the projections: `E(y_{s+j} | I_s) = g(x_s, x_{s−1}, …)` in
`L²` for one measurable `g` and every date `s`. -/
theorem gordin_proj_rep {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x)
    [∀ s, (gordinSub P x s).HasOrthogonalProjection] {f : E → ℝ} (hf : Measurable f)
    {Y : ℤ → Lp ℝ 2 P} (hY : ∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω)) (j : ℤ) :
    ∃ g : (ℕ → E) → ℝ, Measurable g ∧ ∀ s t, t = s + j →
      ((gordinSub P x s).starProjection (Y t) : Ω → ℝ) =ᵐ[P]
        fun ω => g (pastPath (procPath x ω) s) := by
  have hint : Integrable (fun ω => f (x 0 ω)) P :=
    ((Lp.memLp (Y 0)).integrable one_le_two).congr (hY 0)
  obtain ⟨g, hg, hrep⟩ := gordin_condExp_rep hx hst hf hint j
  refine ⟨g, hg, fun s t hts => ?_⟩
  subst hts
  exact (gordin_proj_ae hx (Y (s + j)) s).trans ((condExp_congr_ae (hY (s + j))).trans (hrep s))

/-- Stationary representation of the revisions: `r_{s+j, j} = G(x_s, x_{s−1}, …)` in `L²` for
one measurable `G` and every date `s`. -/
theorem gordin_rev_rep {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x)
    [∀ s, (gordinSub P x s).HasOrthogonalProjection] {f : E → ℝ} (hf : Measurable f)
    {Y : ℤ → Lp ℝ 2 P} (hY : ∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω)) (j : ℤ) :
    ∃ G : (ℕ → E) → ℝ, Measurable G ∧ ∀ s t, t = s + j →
      (revOp (gordinSub P x) s (Y t) : Ω → ℝ) =ᵐ[P]
        fun ω => G (pastPath (procPath x ω) s) := by
  obtain ⟨g, hg, hrep⟩ := gordin_proj_rep hx hst hf hY j
  obtain ⟨g', hg', hrep'⟩ := gordin_proj_rep hx hst hf hY (j + 1)
  have hdrop : Measurable fun z : ℕ → E => fun i => z (i + 1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨fun z => g z - g' (fun i => z (i + 1)), hg.sub (hg'.comp hdrop), fun s t hts => ?_⟩
  filter_upwards [Lp.coeFn_sub ((gordinSub P x s).starProjection (Y t))
    ((gordinSub P x (s - 1)).starProjection (Y t)), hrep s t hts,
    hrep' (s - 1) t (by rw [hts]; ring)] with ω h1 h2 h3
  rw [rev_apply, h1, Pi.sub_apply, h2, h3]
  congr 2
  rw [gordin_past_drop (procPath x ω) (by omega : s - 1 ≤ s)]
  have e : (s - (s - 1)).toNat = 1 := by omega
  rw [e]

/-! ### Gordin's condition in `L²` -/

/-- Gordin's condition (Hayashi p. 402–403) for `y_t = f(x_t)` put in `L²`: the classes `Y_t`
of `y_t` are known at `t`, the revisions satisfy `‖r_{t,k}‖ = a_k` with `Σ a_k < ∞`
(condition (c)), and `‖E(y_t | I_{t−n})‖ → 0` (condition (b)). Conditions (b) and (c) are
imposed at `t = 0` only, as Hayashi notes they may be by stationarity. -/
theorem gordin_setup {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x)
    [∀ s, (gordinSub P x s).HasOrthogonalProjection] {f : E → ℝ} (hf : Measurable f)
    (hL : MemLp (fun ω => f (x 0 ω)) 2 P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
      P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    ∃ (Y : ℤ → Lp ℝ 2 P) (a : ℕ → ℝ), (∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω)) ∧
      (∀ t, Y t ∈ gordinSub P x t) ∧ Summable a ∧
      (∀ (t : ℤ) (k : ℕ), ‖revOp (gordinSub P x) (t - k) (Y t)‖ ≤ a k) ∧
      ∀ t : ℤ, Tendsto (fun n : ℕ => ‖(gordinSub P x (t - n)).starProjection (Y t)‖) atTop
        (𝓝 0) := by
  have hLt : ∀ t, MemLp (fun ω => f (x t ω)) 2 P := fun t =>
    ((stat_identDistrib hx hst t).comp hf).memLp_iff.2 hL
  set Y : ℤ → Lp ℝ 2 P := fun t => (hLt t).toLp _ with hYdef
  have hY : ∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω) := fun t => (hLt t).coeFn_toLp
  have hYm : ∀ t, Y t ∈ gordinSub P x t := fun t => mem_lpMeas_iff_aestronglyMeasurable.2
    ((hf.comp (gordin_measurable_info x le_rfl)).aestronglyMeasurable.congr (hY t).symm)
  set a : ℕ → ℝ := fun k => ‖revOp (gordinSub P x) (-(k : ℤ)) (Y 0)‖ with hadef
  have hab : ∀ (t : ℤ) (k : ℕ), ‖revOp (gordinSub P x) (t - k) (Y t)‖ = a k := by
    intro t k
    obtain ⟨G, hG, hrep⟩ := gordin_rev_rep hx hst hf hY k
    exact gordin_norm_eq_of_rep hx hst hG (hrep _ _ (by ring)) (hrep _ _ (by ring))
  have hproj : ∀ (t : ℤ) (n : ℕ), ‖(gordinSub P x (t - n)).starProjection (Y t)‖ =
      ‖(gordinSub P x (-(n : ℤ))).starProjection (Y 0)‖ := by
    intro t n
    obtain ⟨g, hg, hrep⟩ := gordin_proj_rep hx hst hf hY n
    exact gordin_norm_eq_of_rep hx hst hg (hrep _ _ (by ring)) (hrep _ _ (by ring))
  have hnormsq : ∀ n : ℕ, ‖(gordinSub P x (-(n : ℤ))).starProjection (Y 0)‖ ^ 2 =
      ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-n)] ω) ^ 2 ∂P := by
    intro n
    rw [linproc_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [gordin_proj_ae hx (Y 0) (-(n : ℤ)),
      condExp_congr_ae (m := gordinInfo x (-(n : ℤ))) (hY 0)] with ω h1 h2
    rw [h1, h2]
  have ha_eq : ∀ k : ℕ, a k = √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-k)] ω -
      P[fun ω => f (x 0 ω) | gordinInfo x (-k - 1)] ω) ^ 2 ∂P) := by
    intro k
    change ‖revOp (gordinSub P x) (-(k : ℤ)) (Y 0)‖ = _
    rw [← Real.sqrt_sq (norm_nonneg (revOp (gordinSub P x) (-(k : ℤ)) (Y 0))),
      linproc_norm_sq_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [gordin_rev_ae hx (Y 0) (-(k : ℤ)),
      condExp_congr_ae (m := gordinInfo x (-(k : ℤ))) (hY 0),
      condExp_congr_ae (m := gordinInfo x (-(k : ℤ) - 1)) (hY 0)] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine ⟨Y, a, hY, hYm, hc.congr fun k => (ha_eq k).symm, fun t k => (hab t k).le,
    fun t => ?_⟩
  have h := hb.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  rw [hproj t n, ← hnormsq n, Real.sqrt_sq (norm_nonneg _)]

/-- The constant `1` is known at every date. -/
theorem gordin_one_mem {P : Measure Ω} [IsProbabilityMeasure P] (x : ℤ → Ω → E) (s : ℤ) :
    l2One P ∈ gordinSub P x s :=
  mem_lpMeas_iff_aestronglyMeasurable.2
    (aestronglyMeasurable_const.congr ((memLp_const (1 : ℝ)).coeFn_toLp (μ := P)).symm)

/-- Under condition (b), the `L²` class known at `t` has mean zero: `E y = ⟨Y, 1⟩ = 0`. -/
theorem gordin_inner_one_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    [∀ s, (gordinSub P x s).HasOrthogonalProjection] {v : Lp ℝ 2 P} {t : ℤ}
    (hb : Tendsto (fun n : ℕ => ‖(gordinSub P x (t - n)).starProjection v‖) atTop (𝓝 0)) :
    inner ℝ v (l2One P) = 0 := by
  have hle : ∀ n : ℕ, |inner ℝ v (l2One P)| ≤
      ‖(gordinSub P x (t - n)).starProjection v‖ * ‖l2One P‖ := by
    intro n
    have hQ1 : (gordinSub P x (t - n)).starProjection (l2One P) = l2One P :=
      Submodule.starProjection_eq_self_iff.2 (gordin_one_mem x (t - n))
    have e : inner ℝ v (l2One P) =
        inner ℝ ((gordinSub P x (t - n)).starProjection v) (l2One P) := by
      rw [Submodule.inner_starProjection_left_eq_right, hQ1]
    rw [e]
    exact abs_real_inner_le_norm _ _
  have hlim : Tendsto (fun n : ℕ => ‖(gordinSub P x (t - n)).starProjection v‖ * ‖l2One P‖)
      atTop (𝓝 0) := by
    simpa using hb.mul_const ‖l2One P‖
  have h0 : |inner ℝ v (l2One P)| ≤ 0 := ge_of_tendsto' hlim hle
  exact abs_nonpos_iff.1 h0

/-- Hayashi, p. 403: Gordin's condition (b) implies `E(y_t) = 0`. -/
theorem gordin_integral_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) {f : E → ℝ}
    (hf : Measurable f) (hL : MemLp (fun ω => f (x 0 ω)) 2 P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
      P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) (t : ℤ) :
    ∫ ω, f (x t ω) ∂P = 0 := by
  have : ∀ s, (gordinSub P x s).HasOrthogonalProjection := gordin_sub_hasOrth hx
  obtain ⟨Y, a, hY, -, -, -, hb'⟩ := gordin_setup hx hst hf hL hb hc
  rw [← integral_congr_ae (hY t), linproc_integral_eq_inner_one]
  exact gordin_inner_one_eq_zero (hb' t)

omit [MeasurableSpace E] in
/-- The autocovariances under Gordin's condition are the `L²` inner products of the classes. -/
theorem gordin_autocov_eq_inner {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    {f : E → ℝ} {Y : ℤ → Lp ℝ 2 P} (hY : ∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω))
    (h0 : ∀ t, ∫ ω, f (x t ω) ∂P = 0) (j : ℤ) :
    autocov P (fun t ω => f (x t ω)) j = inner ℝ (Y 0) (Y j) := by
  rw [autocov, covariance, h0 j, h0 0, linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hY 0, hY j] with ω h1 h2
  rw [h1, h2]
  simp only [sub_zero]
  ring

/-- Hayashi, **Proposition 6.10** (p. 404), first claims: under Gordin's condition the
autocovariances are absolutely summable, `Σ_{j=−∞}^{∞} |γ_j| < ∞`, with
`|γ_j| ≤ Σ_k (E r_{0k}²)^{1/2} (E r_{0,k+|j|}²)^{1/2}`. -/
theorem gordin_autocov_summable {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) {f : E → ℝ}
    (hf : Measurable f) (hL : MemLp (fun ω => f (x 0 ω)) 2 P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
      P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    Summable fun j : ℤ => |autocov P (fun t ω => f (x t ω)) j| := by
  have : ∀ s, (gordinSub P x s).HasOrthogonalProjection := gordin_sub_hasOrth hx
  have h0 := gordin_integral_eq_zero hx hst hf hL hb hc
  obtain ⟨Y, a, hY, hYm, ha, hab, hb'⟩ := gordin_setup hx hst hf hL hb hc
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hab 0 k)
  have hcov : IsCovStationary P (fun t ω => f (x t ω)) :=
    covstat_of_stationary (fun t => hf.comp (hx t)) (stat_comp hx hst hf) hL
  have hbd : ∀ n : ℕ, |autocov P (fun t ω => f (x t ω)) n| ≤ ∑' k, a k * a (k + n) := by
    intro n
    rw [gordin_autocov_eq_inner hY h0]
    have := rev_inner_le (gordin_sub_mono P x) ha hab (hYm 0) (by simpa using hb' 0) n
    rwa [zero_add] at this
  have hS := rev_summable_bound ha ha0
  refine Summable.of_nat_of_neg ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd hS
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hS
    rw [eq_2_2_2 hcov]
    exact hbd n

/-! ### Gordin's martingale difference as a stationary ergodic m.d.s. -/

/-- Gordin's martingale difference `e_s = Σ_j r_{s+j,j}` is one fixed function of the past:
`e_s = G(x_s, x_{s−1}, …)` for every date `s` (the series converges absolutely almost surely,
since `E Σ_j |r_{s+j,j}| ≤ Σ_j a_j < ∞`). -/
theorem gordin_md_rep {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x)
    [∀ s, (gordinSub P x s).HasOrthogonalProjection] {f : E → ℝ} (hf : Measurable f)
    {Y : ℤ → Lp ℝ 2 P} (hY : ∀ t, (Y t : Ω → ℝ) =ᵐ[P] fun ω => f (x t ω)) {a : ℕ → ℝ}
    (ha : Summable a) (hab : ∀ (t : ℤ) (k : ℕ), ‖revOp (gordinSub P x) (t - k) (Y t)‖ ≤ a k) :
    ∃ G : (ℕ → E) → ℝ, Measurable G ∧ ∀ s : ℤ,
      ⇑(gordinMD (gordinSub P x) Y s) =ᵐ[P] fun ω => G (pastPath (procPath x ω) s) := by
  choose G hG hGrep using fun j : ℕ => gordin_rev_rep hx hst hf hY (j : ℤ)
  refine ⟨fun z => ∑' j, G j z, as_measurable_tsum hG, fun s => ?_⟩
  set pz : Ω → ℕ → E := fun ω => pastPath (procPath x ω) s with hpz
  have hpzm : Measurable pz := gordin_measurable_past hx s
  set r : ℕ → Lp ℝ 2 P := fun j => revOp (gordinSub P x) s (Y (s + j)) with hr
  have hrG : ∀ j, (r j : Ω → ℝ) =ᵐ[P] fun ω => G j (pz ω) := fun j => hGrep j s (s + j) rfl
  have hra : ∀ j, ‖r j‖ ≤ a j := fun j => by
    have := hab (s + j) j
    rwa [add_sub_cancel_right] at this
  have ha0 : ∀ k, 0 ≤ a k := fun k => (norm_nonneg _).trans (hab 0 k)
  have hlin : ∀ j, ∫⁻ ω, ‖G j (pz ω)‖ₑ ∂P ≤ ENNReal.ofReal (a j) := by
    intro j
    calc ∫⁻ ω, ‖G j (pz ω)‖ₑ ∂P = ∫⁻ ω, ‖r j ω‖ₑ ∂P :=
          lintegral_congr_ae (by filter_upwards [hrG j] with ω h; rw [h])
      _ = eLpNorm (r j) 1 P := (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)).symm
      _ ≤ eLpNorm (r j) 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ = ENNReal.ofReal ‖r j‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal (a j) := ENNReal.ofReal_le_ofReal (hra j)
  have htot : ∫⁻ ω, ∑' j, ‖G j (pz ω)‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum (f := fun j ω => ‖G j (pz ω)‖ₑ) fun j =>
      ((hG j).comp hpzm).enorm.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlin)
    rw [← ENNReal.ofReal_tsum_of_nonneg ha0 ha]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top (as_measurable_ennreal_tsum fun j =>
    ((hG j).comp hpzm).enorm) htot
  have hsum : ∀ᵐ ω ∂P, Summable fun j => G j (pz ω) := by
    filter_upwards [hfin] with ω hω
    have h1 : ∑' j, (‖G j (pz ω)‖₊ : ℝ≥0∞) ≠ ⊤ := by
      simpa [enorm_eq_nnnorm] using hω.ne
    exact (ENNReal.tsum_coe_ne_top_iff_summable.1 h1).of_nnnorm
  have hpart : ∀ N : ℕ, (fun ω => ∑ j ∈ Finset.range N, G j (pz ω)) =ᵐ[P]
      ⇑(∑ j ∈ Finset.range N, r j) := by
    intro N
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) r, ae_all_iff.2 hrG]
      with ω h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => (h2 j).symm
  have hv : Tendsto (fun N => ∑ j ∈ Finset.range N, r j) atTop
      (𝓝 (gordinMD (gordinSub P x) Y s)) :=
    (rev_md_summable ha hab s).hasSum.tendsto_sum_nat
  refine (as_ae_eq_of_ms (f := fun N ω => ∑ j ∈ Finset.range N, G j (pz ω))
    (fun N => (Finset.measurable_sum _ fun j _ => (hG j).comp hpzm).aestronglyMeasurable)
    (Lp.aestronglyMeasurable _) ?_ (linproc_tendsto_sq hv hpart) fun N => ?_).symm
  · filter_upwards [hsum] with ω h
    exact h.hasSum.tendsto_sum_nat
  · refine (Lp.memLp (∑ j ∈ Finset.range N, r j - gordinMD (gordinSub P x) Y s)).integrable_sq
      |>.congr ?_
    filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range N, r j) (gordinMD (gordinSub P x) Y s),
      hpart N] with ω h1 h2
    rw [h1, Pi.sub_apply, ← h2]

/-- The filtration `ℱ_k = I_{k−1}` (the information before date `k`) on `ℕ`, for Billingsley's
CLT. -/
def gordinFiltration (x : ℤ → Ω → E) (hx : ∀ t, Measurable (x t)) : Filtration ℕ mΩ where
  seq k := gordinInfo x ((k : ℤ) - 1)
  mono' := fun _ _ h => gordin_info_mono x (by omega)
  le' := fun _ => gordin_info_le hx _

/-! ### Gordin's CLT -/

/-- **Gordin's CLT** (Hayashi, **Proposition 6.10**, p. 404; Gordin 1969, White 1984 Theorem
5.15), for `y_t = f(x_t)` with information `I_t = (x_t, x_{t−1}, …)` generated by a strictly
stationary and ergodic `x`: under Gordin's condition (a) `E y_t² < ∞`, (b)
`E(y_0 | I_{−j}) → 0` in mean square and (c) `Σ_j (E r_{0j}²)^{1/2} < ∞`,
`√n ȳ →d N(0, Σ_{j=−∞}^{∞} γ_j)` (`ȳ` the mean of `y_0, …, y_{n−1}`). -/
theorem gordin_clt {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) (herg : IsErgodicProc P x)
    {f : E → ℝ} (hf : Measurable f) (hL : MemLp (fun ω => f (x 0 ω)) 2 P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
      P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω) ^ 2 ∂P))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∑' j : ℤ, autocov P (fun t ω => f (x t ω)) j).toNNReal) Q') :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => f (x k ω)) n ω) atTop Z
      (fun _ => P) Q' := by
  have : ∀ s, (gordinSub P x s).HasOrthogonalProjection := gordin_sub_hasOrth hx
  have hK := gordin_sub_mono P x
  have h0 := gordin_integral_eq_zero hx hst hf hL hb hc
  have hsumγ := gordin_autocov_summable hx hst hf hL hb hc
  obtain ⟨Y, a, hY, hYm, ha, hab, hb'⟩ := gordin_setup hx hst hf hL hb hc
  obtain ⟨G, hG, hGrep⟩ := gordin_md_rep hx hst hf hY ha hab
  set e : ℤ → Lp ℝ 2 P := gordinMD (gordinSub P x) Y with he
  set g : ℕ → Ω → ℝ := fun k ω => G (pastPath (procPath x ω) k) with hg
  have hgZm : ∀ t : ℤ, Measurable fun ω => G (pastPath (procPath x ω) t) := fun t =>
    hG.comp (gordin_measurable_past hx t)
  obtain ⟨hstZ, hergZ⟩ := theorem_14_5 hx hst herg hG
  have hstg : IsStrictlyStationary P g := stat_restrict hgZm hstZ
  have hergg : IsErgodicProc P g := erg_restrict hergZ
  -- `g` is an m.d.s. with respect to `ℱ_k = I_{k−1}`
  have hmds : IsMDS P (gordinFiltration x hx) g := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · have hle : gordinInfo x (k : ℤ) ≤ gordinFiltration x hx (k + 1) :=
        gordin_info_mono x (by push_cast; omega)
      exact ((hG.comp (comap_measurable _)).mono hle le_rfl).stronglyMeasurable
    · exact ((Lp.memLp (e k)).integrable one_le_two).congr (hGrep k)
    · have h1 : P[g k | gordinFiltration x hx k] =ᵐ[P]
          P[⇑(e k) | gordinInfo x ((k : ℤ) - 1)] :=
        condExp_congr_ae (hGrep k).symm
      have h2 := gordin_proj_ae hx (e k) ((k : ℤ) - 1)
      rw [rev_proj_md hK ha hab] at h2
      filter_upwards [h1, h2, Lp.coeFn_zero ℝ 2 P] with ω q1 q2 q3
      rw [q1, ← q2, q3]
  -- the variance of the martingale difference is the long-run variance
  have hnorm_e : ∀ s : ℤ, ‖e s‖ = ‖e 0‖ := fun s =>
    gordin_norm_eq_of_rep hx hst hG (hGrep s) (hGrep 0)
  have hsum_e : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, e k‖ ^ 2 = n * ‖e 0‖ ^ 2 := by
    intro n
    have h1 : ∑ k ∈ Finset.range n, e k =
        ∑ k ∈ Finset.range n, revOp (gordinSub P x) k (e k) :=
      Finset.sum_congr rfl fun k _ => (rev_rev_md_self hK ha hab k).symm
    have h2 : ∀ k : ℕ, ‖revOp (gordinSub P x) k (e k)‖ ^ 2 = ‖e 0‖ ^ 2 := fun k => by
      have h3 : revOp (gordinSub P x) k (e k) = e k := rev_rev_md_self hK ha hab k
      rw [h3, hnorm_e]
    rw [h1, rev_norm_sq_sum_up hK (fun k => e k)]
    simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hD := rev_approx_tendsto hK hYm ha hab hb'
  have hDs : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, (Y k - e k)‖ / √(n : ℝ)) atTop
      (𝓝 0) := by
    have h := hD.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hv : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, e k‖ / √(n : ℝ)) atTop
      (𝓝 ‖e 0‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h2 : ‖∑ k ∈ Finset.range n, e k‖ = √(n : ℝ) * ‖e 0‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (∑ k ∈ Finset.range n, e k)), hsum_e n,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [h2]
    field_simp
  have hu : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, Y k‖ / √(n : ℝ)) atTop
      (𝓝 ‖e 0‖) := by
    have hdiff : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, Y k‖ / √(n : ℝ) -
        ‖∑ k ∈ Finset.range n, e k‖ / √(n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hDs
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        Finset.sum_sub_distrib]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
    have h := hdiff.add hv
    rw [zero_add] at h
    exact h.congr fun n => by ring
  have hlimY : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, Y k‖ ^ 2 / n) atTop
      (𝓝 (‖e 0‖ ^ 2)) := by
    refine (hu.pow 2).congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmeas_y : ∀ n : ℕ, Measurable fun ω =>
      √(n : ℝ) * sampleMean (fun (k : ℕ) ω => f (x k ω)) n ω := by
    intro n
    simp only [sampleMean, smul_eq_mul]
    exact measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun k _ => hf.comp (hx k)))
  have hvarY : ∀ n : ℕ, 0 < n →
      Var[fun ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => f (x k ω)) n ω; P] =
        ‖∑ k ∈ Finset.range n, Y k‖ ^ 2 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hint : ∀ k : ℕ, Integrable (fun ω => f (x k ω)) P := fun k =>
      ((Lp.memLp (Y k)).integrable one_le_two).congr (hY k)
    have hmean : ∫ ω, √(n : ℝ) * sampleMean (fun (k : ℕ) ω => f (x k ω)) n ω ∂P = 0 := by
      simp only [sampleMean, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => hint k]
      simp [h0]
    rw [variance_of_integral_eq_zero (hmeas_y n).aemeasurable hmean, linproc_norm_sq_eq_integral,
      div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun k : ℕ => Y k),
      ae_all_iff.2 fun k : ℕ => hY k] with ω h1 h2
    simp only [sampleMean, smul_eq_mul]
    rw [h1, Finset.sum_congr rfl fun k _ => h2 k]
    calc (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x k ω))) ^ 2
        = (√(n : ℝ) * ((√(n : ℝ) * √(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, f (x k ω))) ^ 2 := by
          rw [hsq]
      _ = (√(n : ℝ) * √(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, f (x k ω)) ^ 2 := by
          have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
          field_simp
      _ = (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, f (x k ω)) ^ 2 := by rw [hsq]
  have hcovZ : IsCovStationary P (fun t ω => f (x t ω)) :=
    covstat_of_stationary (fun t => hf.comp (hx t)) (stat_comp hx hst hf) hL
  have hlrv := smean_tendsto_lrv hcovZ hsumγ.of_abs
  have hσ : ‖e 0‖ ^ 2 = ∑' j : ℤ, autocov P (fun t ω => f (x t ω)) j := by
    refine tendsto_nhds_unique (hlimY.congr' ?_) hlrv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hvarY n hn).symm
  have hg0 : ∫ ω, g 0 ω ^ 2 ∂P = ‖e 0‖ ^ 2 := by
    rw [linproc_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hGrep 0] with ω h
    simp only [hg, Nat.cast_zero]
    rw [h]
  have hgL : MemLp (g 0) 2 P := (Lp.memLp (e 0)).ae_eq (by simpa [hg] using hGrep 0)
  have hZ' : HasLaw Z (gaussianReal 0 (∫ ω, g 0 ω ^ 2 ∂P).toNNReal) Q' := by
    rw [hg0, hσ]
    exact hZ
  have hM := mdsclt_scalar hmds hstg hergg hgL hZ'
  -- the remainder vanishes in probability
  set W : ℕ → Lp ℝ 2 P := fun n => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, (Y k - e k) with hW
  have hWt : Tendsto W atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hDs.congr fun n => ?_
    rw [hW, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      div_eq_inv_mul]
  set R : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (f (x k ω) - g k ω)
    with hR
  have hRW : ∀ n, R n =ᵐ[P] W n := by
    intro n
    filter_upwards [Lp.coeFn_smul ((√(n : ℝ))⁻¹) (∑ k ∈ Finset.range n, (Y k - e k)),
      Lp.coeFn_fun_finsetSum (Finset.range n) (fun k : ℕ => Y k - e k),
      ae_all_iff.2 fun k : ℕ => hY k, ae_all_iff.2 fun k : ℕ => hGrep k,
      ae_all_iff.2 fun k : ℕ => Lp.coeFn_sub (Y k) (e k)] with ω h1 h2 h3 h4 h5
    rw [hW]
    simp only
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    change (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (f (x k ω) - g k ω) = _
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h5 k, Pi.sub_apply, h3 k, h4 k]
  have hRp : TendstoInMeasure P R atTop (fun _ => 0) := by
    refine (tendstoInMeasure_of_tendsto_Lp hWt).congr'
      (Eventually.of_forall fun n => (hRW n).symm) ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h
    rw [h]
    rfl
  have hRm : ∀ n, AEMeasurable (R n) P := fun n =>
    (Lp.aestronglyMeasurable (W n)).aemeasurable.congr (hRW n).symm
  have hsum := eq_2_1_7 hM hRp hRm
  refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_eq_refl _)
  simp only [hR, sampleMean, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h
    simp
  · have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [show (n : ℝ)⁻¹ = (√(n : ℝ) * √(n : ℝ))⁻¹ by rw [hsq]]
    field_simp

/-- Hayashi, **Proposition 6.10** (p. 404; Gordin's CLT for zero-mean ergodic stationary
processes): if `{y_t}` is strictly stationary and ergodic and satisfies Gordin's condition
(a) `E y_t² < ∞`, (b) `E(y_t | y_{t−j}, y_{t−j−1}, …) → 0` in mean square, (c)
`Σ_j [E(r_{tj}²)]^{1/2} < ∞` with `r_{tj} = E(y_t | I_{t−j}) − E(y_t | I_{t−j−1})` (stated at
`t = 0`, which is equivalent by stationarity), then `E(y_t) = 0`, the autocovariances are
absolutely summable, and `√n ȳ →d N(0, Σ_{j=−∞}^{∞} γ_j)`. -/
theorem prop_6_10 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℤ → Ω → ℝ}
    (hy : ∀ t, Measurable (y t)) (hst : IsStrictlyStationary P y) (herg : IsErgodicProc P y)
    (hL : MemLp (y 0) 2 P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[y 0 | gordinInfo y (-j)] ω) ^ 2 ∂P) atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∫ ω, (P[y 0 | gordinInfo y (-j)] ω -
      P[y 0 | gordinInfo y (-j - 1)] ω) ^ 2 ∂P))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∑' j : ℤ, autocov P y j).toNNReal) Q') :
    (∀ t, ∫ ω, y t ω ∂P = 0) ∧ Summable (fun j : ℤ => |autocov P y j|) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => y k) n ω)
        atTop Z (fun _ => P) Q' :=
  ⟨gordin_integral_eq_zero (f := id) hy hst measurable_id hL hb hc,
    gordin_autocov_summable (f := id) hy hst measurable_id hL hb hc,
    gordin_clt (f := id) hy hst herg measurable_id hL hb hc hZ⟩

/-- Hayashi, p. 403, the **telescoping sum** `y_t = Σ_{j≥0} r_{tj}` (in mean square): under
Gordin's condition (b), `E[(y_0 − (r_{00} + ⋯ + r_{0,n−1}))²] → 0`. The partial sums telescope
to `y_0 − E(y_0 | I_{−n})`. -/
theorem gordin_telescope {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) {f : E → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (x 0 ω)) P)
    (hb : Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ ω, (f (x 0 ω) - ∑ j ∈ Finset.range n,
      (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
        P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have h0 : P[fun ω => f (x 0 ω) | gordinInfo x (-((0 : ℕ) : ℤ))] = fun ω => f (x 0 ω) := by
    rw [Nat.cast_zero, neg_zero]
    exact condExp_of_stronglyMeasurable (gordin_info_le hx 0)
      (hf.comp (gordin_measurable_info x le_rfl)).stronglyMeasurable hint
  refine hb.congr fun n => ?_
  congr 1
  funext ω
  have e : ∀ j : ℕ, (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
  simp only [e]
  rw [Finset.sum_range_sub' (fun j : ℕ => P[fun ω => f (x 0 ω) | gordinInfo x (-(j : ℤ))] ω),
    h0]
  ring

/-- Hayashi, p. 404: "Gordin's condition is satisfied if `{y_t}` is a martingale difference
sequence": if `E y_0² < ∞` and `E(y_0 | I_{−1}) = 0`, conditions (b) and (c) hold (the revisions
are `r_{00} = y_0` and `r_{0j} = 0` for `j ≥ 1`). -/
theorem gordin_of_mds {P : Measure Ω} [IsProbabilityMeasure P] {x : ℤ → Ω → E}
    (hx : ∀ t, Measurable (x t)) {f : E → ℝ}
    (hmds : P[fun ω => f (x 0 ω) | gordinInfo x (-1)] =ᵐ[P] 0) :
    Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Summable fun j : ℕ => √(∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
        P[fun ω => f (x 0 ω) | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  have hz : ∀ j : ℕ, 1 ≤ j → P[fun ω => f (x 0 ω) | gordinInfo x (-j)] =ᵐ[P] 0 := by
    intro j hj
    have hle : gordinInfo x (-(j : ℤ)) ≤ gordinInfo x (-1) :=
      gordin_info_mono x (by omega)
    have htow := condExp_condExp_of_le (μ := P) (f := fun ω => f (x 0 ω)) hle
      (gordin_info_le hx (-1))
    refine htow.symm.trans ?_
    refine (condExp_congr_ae hmds).trans ?_
    rw [condExp_zero]
  have hint0 : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω) ^ 2 ∂P = 0 := by
    intro j hj
    rw [integral_eq_zero_of_ae]
    filter_upwards [hz j hj] with ω h
    simp [h]
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact (hint0 j hj).symm
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj1 : 1 ≤ j := by
      rw [Finset.mem_singleton] at hj
      omega
    have h2 : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h2]
    have h3 : ∫ ω, (P[fun ω => f (x 0 ω) | gordinInfo x (-j)] ω -
        P[fun ω => f (x 0 ω) | gordinInfo x (-((j + 1 : ℕ) : ℤ))] ω) ^ 2 ∂P = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hz j hj1, hz (j + 1) (by omega)] with ω h h'
      rw [h, h']
      simp
    rw [h3, Real.sqrt_zero]

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The AR(1) example of Gordin's condition (Hayashi §6.5, pp. 403–404)

Hayashi's example of Gordin's condition: the zero-mean AR(1) `y_t = φ y_{t−1} + ε_t`,
`|φ| < 1`, with independent white noise `ε_t` (here i.i.d. with `E ε = 0`, `E ε² = σ²`), whose
stationary solution is `y_t = Σ_j φ^j ε_{t−j}` (pass 2's `theorem_14_21`, `arma_ar1_iid`).

* **(6.5.4)** `E(y_t | y_{t−j}, y_{t−j−1}, …) = φ^j y_{t−j}` (`eq_6_5_4`): `y_t` is
  `Σ_{k<j} φ^k ε_{t−k} + φ^j y_{t−j}`, and the innovations `ε_{t−k}`, `k < j`, are independent
  of the past `(y_{t−j}, y_{t−j−1}, …)`, which is a function of `(ε_{t−j}, ε_{t−j−1}, …)`.
* **(6.5.5)** `r_{tj} = φ^j y_{t−j} − φ^{j+1} y_{t−j−1} = φ^j ε_{t−j}` (`eq_6_5_5`): the
  telescoping sum of the AR(1) is its MA(∞) representation.
* Gordin's conditions hold (`gar_gordin`): (b) `E[(φ^j y_{−j})²] = φ^{2j} E y_0² → 0`, and
  (c) `[E r_{0j}²]^{1/2} = |φ|^j σ` with `Σ_j |φ|^j σ = σ/(1 − |φ|) < ∞`.
* Hence Gordin's CLT applies to the AR(1) (`gar_clt`): `√n ȳ →d N(0, Σ_j γ_j)`.

These theorems are non-vacuous: Gaussian i.i.d. white noise exists (pass 2's
`as_gaussian_whiteNoise`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit mΩ in
/-- The information `I_s` of a process is generated by its past values `x_r`, `r ≤ s`. -/
theorem gar_info_le_iSup {E : Type*} [MeasurableSpace E] (ε : ℤ → Ω → E) (s : ℤ) :
    gordinInfo ε s ≤ ⨆ i ∈ Set.Iic s, MeasurableSpace.comap (ε i) inferInstance := by
  change MeasurableSpace.comap _ (⨆ a, MeasurableSpace.comap (fun b : ℕ → E => b a)
    inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iic s) =>
    MeasurableSpace.comap (ε i) inferInstance) (s - j) (by simp) le_rfl

omit [IsProbabilityMeasure P] in
/-- A future innovation `ε_r` is independent of the past information `I_s = (ε_s, ε_{s−1}, …)`
(`s < r`) of an independent sequence. -/
theorem gar_indep_past {E : Type*} [MeasurableSpace E] {ε : ℤ → Ω → E}
    (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    {r s : ℤ} (h : s < r) :
    Indep (MeasurableSpace.comap (ε r) inferInstance) (gordinInfo ε s) P := by
  have h1 := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
    (fun i => (hε i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hind)
    (S := {r}) (T := Set.Iic s) (Set.disjoint_singleton_left.2 (by simp; omega))
  rw [iSup_singleton] at h1
  exact indep_of_indep_of_le_right h1 (gar_info_le_iSup ε s)

omit mΩ in
/-- The pointwise linear process is known at date `t` from the past of the innovations. -/
theorem gar_measurable_info (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) :
    Measurable[gordinInfo ε t] (asFilt a ε t) := by
  have e : asFilt a ε t = (fun z : ℕ → ℝ => ∑' j, a j * z j) ∘
      fun ω => pastPath (procPath ε ω) t := by
    funext ω
    exact as_asFilt_eq_past a ε t ω
  rw [e]
  exact (as_measurable_coeff a).comp (comap_measurable _)

omit mΩ in
/-- The information in the past of a linear process is contained in the information in the
past of its innovations. -/
theorem gar_info_le (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (s : ℤ) :
    gordinInfo (asFilt a ε) s ≤ gordinInfo ε s := by
  change MeasurableSpace.comap _ (⨆ i, MeasurableSpace.comap (fun b : ℕ → ℝ => b i)
    inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  exact ((gar_measurable_info a ε (s - j)).mono (gordin_info_mono ε (by omega)) le_rfl).comap_le

/-- The basic facts on the zero-mean AR(1) `y_t = Σ_j φ^j ε_{t−j}`: almost sure absolute
convergence, strict stationarity, ergodicity and finite second moments. -/
theorem gar_basic {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (h1 : |φ| < 1) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |φ ^ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (asFilt (fun k => φ ^ k) ε) ∧
      IsErgodicProc P (asFilt (fun k => φ ^ k) ε) ∧
      ∀ t, MemLp (asFilt (fun k => φ ^ k) ε t) 2 P := by
  obtain ⟨hstε, hergε⟩ := as_iid_int hε hind hid
  have hψ : Summable fun k => |φ ^ k| := by
    simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) h1
  obtain ⟨hs, hst, herg, hma⟩ := arma_as_linear hε hstε hergε hwn hψ 0
  simp only [zero_add] at hst herg hma
  exact ⟨hs, hst, herg, fun t => (((prop_6_1_a hwn hψ 0).1.1 t).ae_eq (hma t).symm)⟩

omit mΩ in
/-- `y_t = Σ_{k<j} φ^k ε_{t−k} + φ^j y_{t−j}` almost surely. -/
theorem gar_split {ε : ℤ → Ω → ℝ} {φ : ℝ} (t : ℤ) (j : ℕ) {ω : Ω}
    (hω : Summable fun k : ℕ => |φ ^ k * ε (t - k) ω|) :
    asFilt (fun k => φ ^ k) ε t ω = ∑ k ∈ Finset.range j, φ ^ k * ε (t - k) ω +
      φ ^ j * asFilt (fun k => φ ^ k) ε (t - j) ω := by
  rw [asFilt, ← hω.of_abs.sum_add_tsum_nat_add j, asFilt, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [pow_add]
  have e : t - ((i + j : ℕ) : ℤ) = t - j - i := by push_cast; ring
  rw [e]
  ring

/-- Hayashi, **(6.5.4)** (p. 404): for the AR(1) with independent white noise,
`E(y_t | y_{t−j}, y_{t−j−1}, …) = φ^j y_{t−j}`. -/
theorem eq_6_5_4 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (h1 : |φ| < 1) (t : ℤ) (j : ℕ) :
    P[asFilt (fun k => φ ^ k) ε t | gordinInfo (asFilt (fun k => φ ^ k) ε) (t - j)] =ᵐ[P]
      fun ω => φ ^ j * asFilt (fun k => φ ^ k) ε (t - j) ω := by
  obtain ⟨hs, -, -, hL⟩ := gar_basic hε hind hid hwn h1
  set y := asFilt (fun k => φ ^ k) ε with hy
  have hyx : ∀ s, Measurable (y s) := fun s =>
    (gar_measurable_info _ ε s).mono (gordin_info_le hε s) le_rfl
  have hIle : gordinInfo y (t - j) ≤ mΩ := gordin_info_le hyx (t - j)
  have hεi : ∀ s, Integrable (ε s) P := fun s => (hwn.1.1 s).integrable one_le_two
  have hterm : ∀ k ∈ Finset.range j,
      P[fun ω => φ ^ k * ε (t - k) ω | gordinInfo y (t - j)] =ᵐ[P] 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hm1 : MeasurableSpace.comap (fun ω => φ ^ k * ε (t - k) ω) inferInstance ≤
        MeasurableSpace.comap (ε (t - k)) inferInstance :=
      (measurable_const.mul (comap_measurable (ε (t - k)))).comap_le
    have hind' : Indep (MeasurableSpace.comap (fun ω => φ ^ k * ε (t - k) ω) inferInstance)
        (gordinInfo y (t - j)) P :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left
        (gar_indep_past hε hind (by omega : t - j < t - k)) hm1) (gar_info_le _ ε (t - j))
    have h := condExp_indep_eq (f := fun ω => φ ^ k * ε (t - k) ω)
      (hm1.trans (hε (t - k)).comap_le) hIle (comap_measurable _).stronglyMeasurable hind'
    refine h.trans (Eventually.of_forall fun ω => ?_)
    change ∫ ω', φ ^ k * ε (t - k) ω' ∂P = 0
    rw [integral_const_mul, hwn.2.1, mul_zero]
  have hsumi : ∀ k ∈ Finset.range j, Integrable (fun ω => φ ^ k * ε (t - k) ω) P :=
    fun k _ => (hεi _).const_mul _
  have hsplit : y t =ᵐ[P] (∑ k ∈ Finset.range j, fun ω => φ ^ k * ε (t - k) ω) +
      fun ω => φ ^ j * y (t - j) ω := by
    filter_upwards [hs t] with ω hω
    rw [Pi.add_apply, Finset.sum_apply]
    exact gar_split t j hω
  have hlast : P[fun ω => φ ^ j * y (t - j) ω | gordinInfo y (t - j)] =
      fun ω => φ ^ j * y (t - j) ω :=
    condExp_of_stronglyMeasurable hIle
      ((measurable_const.mul (gordin_measurable_info y le_rfl)).stronglyMeasurable)
      (((hL (t - j)).integrable one_le_two).const_mul _)
  refine (condExp_congr_ae hsplit).trans ?_
  refine (condExp_add (integrable_finsetSum' _ hsumi)
    (((hL (t - j)).integrable one_le_two).const_mul _) (gordinInfo y (t - j))).trans ?_
  rw [hlast]
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, k ∈ Finset.range j →
      P[fun ω => φ ^ k * ε (t - k) ω | gordinInfo y (t - j)] ω = 0 := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ∈ Finset.range j
    · filter_upwards [hterm k hk] with ω h _
      exact h
    · exact Eventually.of_forall fun ω h => absurd h hk
  filter_upwards [condExp_finsetSum hsumi (gordinInfo y (t - j)), hall] with ω h2 h3
  rw [Pi.add_apply, h2, Finset.sum_apply, Finset.sum_eq_zero fun k hk => h3 k hk, zero_add]

/-- Hayashi, **(6.5.5)** (p. 404): the revision of expectations of the AR(1) is
`r_{tj} = φ^j y_{t−j} − φ^{j+1} y_{t−j−1} = φ^j ε_{t−j}`. -/
theorem eq_6_5_5 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (h1 : |φ| < 1) (t : ℤ) (j : ℕ) :
    (fun ω => P[asFilt (fun k => φ ^ k) ε t | gordinInfo (asFilt (fun k => φ ^ k) ε) (t - j)] ω -
      P[asFilt (fun k => φ ^ k) ε t |
        gordinInfo (asFilt (fun k => φ ^ k) ε) (t - j - 1)] ω) =ᵐ[P]
      fun ω => φ ^ j * ε (t - j) ω := by
  obtain ⟨hs, -, -, -⟩ := gar_basic hε hind hid hwn h1
  have h2 := eq_6_5_4 hε hind hid hwn h1 t (j + 1)
  have e : t - ((j + 1 : ℕ) : ℤ) = t - j - 1 := by push_cast; ring
  rw [e] at h2
  filter_upwards [eq_6_5_4 hε hind hid hwn h1 t j, h2, hs (t - j)] with ω q1 q2 q3
  rw [q1, q2, gar_split (t - j) 1 q3]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.cast_zero,
    sub_zero, Nat.cast_one, pow_succ]
  ring

/-- Hayashi, p. 404: the zero-mean AR(1) with independent white noise satisfies Gordin's
conditions (b) and (c), with `[E(r_{0j}²)]^{1/2} = |φ|^j σ` and `Σ_j |φ|^j σ = σ/(1 − |φ|)`
(`σ² = Var(ε_t)`). -/
theorem gar_gordin {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (h1 : |φ| < 1) :
    Tendsto (fun j : ℕ => ∫ ω, (P[asFilt (fun k => φ ^ k) ε 0 |
        gordinInfo (asFilt (fun k => φ ^ k) ε) (-j)] ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      (∀ j : ℕ, √(∫ ω, (P[asFilt (fun k => φ ^ k) ε 0 |
          gordinInfo (asFilt (fun k => φ ^ k) ε) (-j)] ω -
        P[asFilt (fun k => φ ^ k) ε 0 |
          gordinInfo (asFilt (fun k => φ ^ k) ε) (-j - 1)] ω) ^ 2 ∂P) =
        |φ| ^ j * √(autocov P ε 0)) ∧
      HasSum (fun j : ℕ => |φ| ^ j * √(autocov P ε 0)) (√(autocov P ε 0) / (1 - |φ|)) := by
  obtain ⟨-, hst, -, hL⟩ := gar_basic hε hind hid hwn h1
  set y := asFilt (fun k => φ ^ k) ε with hy
  have hyx : ∀ s, Measurable (y s) := fun s =>
    (gar_measurable_info _ ε s).mono (gordin_info_le hε s) le_rfl
  have hεsq : ∀ s, ∫ ω, ε s ω ^ 2 ∂P = autocov P ε 0 := by
    intro s
    have h := hwn.1.2.2 s 0
    rw [add_zero] at h
    rw [autocov, ← h, covariance, hwn.2.1 s]
    simp [sq]
  refine ⟨?_, fun j => ?_, ?_⟩
  · have hval : ∀ j : ℕ, ∫ ω, (P[y 0 | gordinInfo y (-j)] ω) ^ 2 ∂P =
        (φ ^ 2) ^ j * ∫ ω, y 0 ω ^ 2 ∂P := by
      intro j
      have h := eq_6_5_4 hε hind hid hwn h1 0 j
      rw [zero_sub] at h
      have e1 : ∫ ω, (P[y 0 | gordinInfo y (-j)] ω) ^ 2 ∂P =
          ∫ ω, (φ ^ j * y (-(j : ℤ)) ω) ^ 2 ∂P :=
        integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])
      have hid' := ((stat_identDistrib hyx hst (-(j : ℤ))).comp
        (measurable_id.pow_const 2)).integral_eq
      simp only [Function.comp_def, id] at hid'
      rw [e1]
      simp only [mul_pow, integral_const_mul]
      rw [hid', ← pow_mul, ← pow_mul, mul_comm 2 j]
    simp only [hval]
    have hφ2 : φ ^ 2 < 1 := by nlinarith [abs_nonneg φ, sq_abs φ]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg φ) hφ2).mul_const
      (∫ ω, y 0 ω ^ 2 ∂P)
  · have h := eq_6_5_5 hε hind hid hwn h1 0 j
    rw [zero_sub] at h
    have e1 : ∫ ω, (P[y 0 | gordinInfo y (-j)] ω - P[y 0 | gordinInfo y (-j - 1)] ω) ^ 2 ∂P =
        ∫ ω, (φ ^ j * ε (-(j : ℤ)) ω) ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [h] with ω hω; rw [← hω])
    have e : ∫ ω, (φ ^ j * ε (-(j : ℤ)) ω) ^ 2 ∂P = (|φ| ^ j) ^ 2 * autocov P ε 0 := by
      simp only [mul_pow, integral_const_mul]
      rw [hεsq, ← abs_pow, sq_abs]
    rw [e1, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)]
  · have h := (hasSum_geometric_of_lt_one (abs_nonneg φ) h1).mul_right (√(autocov P ε 0))
    convert h using 1
    field_simp

/-- Gordin's CLT for Hayashi's AR(1) example (p. 404): `√n ȳ →d N(0, Σ_j γ_j)`. -/
theorem gar_clt {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {φ : ℝ}
    (h1 : |φ| < 1) {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∑' j : ℤ, autocov P (asFilt (fun k => φ ^ k) ε) j).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) * sampleMean (fun (k : ℕ) => asFilt (fun k => φ ^ k) ε k) n ω) atTop Z
      (fun _ => P) Q' := by
  obtain ⟨-, hst, herg, hL⟩ := gar_basic hε hind hid hwn h1
  obtain ⟨hb, hc, hsum⟩ := gar_gordin hε hind hid hwn h1
  have hyx : ∀ s, Measurable (asFilt (fun k => φ ^ k) ε s) := fun s =>
    (gar_measurable_info _ ε s).mono (gordin_info_le hε s) le_rfl
  exact (prop_6_10 hyx hst herg (hL 0) hb
    (hsum.summable.congr fun j => (hc j).symm) hZ).2.2

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gordin's CLT for vector processes (Hayashi §6.5, pp. 404–405, and §6.6, pp. 406–407)

* `gv_condExp_comb`, `gv_sq_bound`, `gv_scalar`, `gv_coord`: Hayashi's vector Gordin condition
  (a) `E(y_t y_t')` finite, (b) `E(y_t | I_{t−j}) → 0` in mean square, (c)
  `Σ_j [E(r_{tj}' r_{tj})]^{1/2} < ∞` (p. 405) gives the scalar condition for every `λ'y_t` and
  every coordinate.
* **(6.5.8)** (`eq_6_5_8`): the multivariate Proposition 6.10, `E(y_t) = 0`, every entry of
  `Γ_j` absolutely summable (cross-covariance bound `rev_inner_le2`), and
  `√n ȳ →d N(0, Σ_j Γ_j)`, by Cramér–Wold (`tendstoInDistribution_iff_tendstoInDistribution_inner`)
  from the scalar Gordin CLT, with `S = Σ_j Γ_j` symmetric positive semidefinite.
* **(6.5.6)** (`eq_6_5_6`): `Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`.
* §6.6, **Assumption 3.5′** and **(6.6.1)**–**(6.6.2)** (`eq_6_6_1`, `eq_6_6_2`): under Gordin's
  condition for `g_t`, `√n ḡ →d N(0, S)` with `S = Avar(ḡ) = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`, and
  `Γ_j = E(g_t g_{t−j}')`. The nonsingularity of `S` in Assumption 3.5′ is a GMM hypothesis and
  is not needed for the CLT.
* `gv_of_coords`, `gv_iid`: coordinatewise conditions give the vector condition (c), and a
  mean-zero i.i.d. sequence satisfies the vector Gordin condition, so the hypotheses of
  `eq_6_5_8` are satisfiable.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure P] in
/-- Conditional expectation is linear: `E(Σ_a λ_a u_a | m) = Σ_a λ_a E(u_a | m)`. -/
theorem gv_condExp_comb (m : MeasurableSpace Ω) {u : ι → Ω → ℝ}
    (hu : ∀ a, Integrable (u a) P) (l : ι → ℝ) :
    P[fun ω => ∑ a, l a * u a ω | m] =ᵐ[P] fun ω => ∑ a, l a * P[u a | m] ω := by
  have e : (fun ω => ∑ a, l a * u a ω) = ∑ a, (l a • u a) := by
    funext ω
    simp [Finset.sum_apply]
  rw [e]
  filter_upwards [condExp_finsetSum (fun a _ => (hu a).smul (l a)) m,
    ae_all_iff.2 fun a => condExp_smul (μ := P) (l a) (u a) m] with ω h1 h2
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h2 a]
  simp

omit [IsProbabilityMeasure P] in
/-- The Cauchy–Schwarz bound `E(Σ_a λ_a c_a)² ≤ (Σ_a λ_a²) Σ_a E c_a²`. -/
theorem gv_sq_bound {F : Ω → ℝ} {c : ι → Ω → ℝ} (l : ι → ℝ)
    (hF : F =ᵐ[P] fun ω => ∑ a, l a * c a ω) (hc : ∀ a, Integrable (fun ω => c a ω ^ 2) P) :
    ∫ ω, F ω ^ 2 ∂P ≤ (∑ a, l a ^ 2) * ∑ a, ∫ ω, c a ω ^ 2 ∂P := by
  rw [← integral_finsetSum _ fun a _ => hc a, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    ((integrable_finsetSum _ fun a _ => hc a).const_mul _) ?_
  filter_upwards [hF] with ω h
  rw [h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The scalar Gordin conditions for `λ'y_t` follow from the vector ones (Hayashi p. 405). -/
theorem gv_scalar {x : ℤ → Ω → EuclideanSpace ℝ ι} (hL : MemLp (x 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) (l : ι → ℝ) :
    Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Summable fun j : ℕ => √(∫ ω, (P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j)] ω -
        P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  have hLa : ∀ a, MemLp (fun ω => x 0 ω a) 2 P := fun a => lln_memLp_two_coord hL a
  have hia : ∀ a, Integrable (fun ω => x 0 ω a) P := fun a => (hLa a).integrable one_le_two
  have hsq : ∀ (m : MeasurableSpace Ω) a, Integrable (fun ω => (P[fun ω => x 0 ω a | m] ω) ^ 2)
      P := fun m a => ((hLa a).condExp (m := m) one_le_two).integrable_sq
  set L := ∑ a, l a ^ 2 with hLdef
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun a _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun j : ℕ => L * ∑ a, ∫ ω,
        (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have h := (tendsto_finsetSum (Finset.univ : Finset ι) fun a _ => hb a).const_mul L
      simpa using h
    refine squeeze_zero (fun j => integral_nonneg fun ω => sq_nonneg _) (fun j => ?_) hlim
    exact gv_sq_bound l (gv_condExp_comb _ hia l) fun a => hsq _ a
  · refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_)
      (hc.mul_left √L)
    rw [← Real.sqrt_mul hL0]
    refine Real.sqrt_le_sqrt (gv_sq_bound (c := fun a ω =>
      P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
        P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) l ?_ fun a => ?_)
    · filter_upwards [gv_condExp_comb (gordinInfo x (-j)) hia l,
        gv_condExp_comb (gordinInfo x (-j - 1)) hia l] with ω h1 h2
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    · exact ((((hLa a).condExp (m := gordinInfo x (-j)) one_le_two).sub
        ((hLa a).condExp (m := gordinInfo x (-j - 1)) one_le_two))).integrable_sq

omit [IsProbabilityMeasure P] in
/-- The scalar Gordin condition (c) for one coordinate follows from the vector one. -/
theorem gv_coord {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) (b : ι) :
    Summable fun j : ℕ => √(∫ ω, (P[fun ω => x 0 ω b | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω b | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_) hc
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)
    (fun a _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ b)

/-- Hayashi, **(6.5.8)** (p. 405), the multivariate version of Proposition 6.10 (Gordin's CLT
for vector processes): if `{y_t}` (`y_t ∈ ℝ^ι`) is strictly stationary and ergodic and satisfies
Gordin's condition (a) `E(y_t y_t')` finite, (b) `E(y_t | y_{t−j}, y_{t−j−1}, …) → 0` in mean
square, (c) `Σ_j [E(r_{tj}' r_{tj})]^{1/2} < ∞` (stated at `t = 0`), then `E(y_t) = 0`, each
entry of `Γ_j` is absolutely summable, and `√n ȳ →d N(0, Σ_{j=−∞}^{∞} Γ_j)`. Proof by
Cramér–Wold from the scalar theorem applied to every `λ'y_t`. -/
theorem eq_6_5_8 [DecidableEq ι] {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) (herg : IsErgodicProc P x)
    (hL : MemLp (x 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    (∀ t a, ∫ ω, x t ω a ∂P = 0) ∧ (∀ a b, Summable fun j : ℤ => |autocovMat P x j a b|) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω)
        atTop id (fun _ => P)
        (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b)) := by
  have : ∀ s, (gordinSub P x s).HasOrthogonalProjection := gordin_sub_hasOrth hx
  have hK := gordin_sub_mono P x
  have hca : ∀ a, Measurable fun v : EuclideanSpace ℝ ι => v a := covstat_measurable_coord
  have hLa : ∀ a, MemLp (fun ω => x 0 ω a) 2 P := fun a => lln_memLp_two_coord hL a
  have hcovv := covstat_vec_of_stationary hx hst hL
  have h0 : ∀ t a, ∫ ω, x t ω a ∂P = 0 := fun t a =>
    gordin_integral_eq_zero (f := fun v : EuclideanSpace ℝ ι => v a) hx hst (hca a) (hLa a)
      (hb a) (gv_coord hc a) t
  -- absolute summability of the entries of `Γ_j`
  have hsum : ∀ a b, Summable fun j : ℤ => |autocovMat P x j a b| := by
    choose Y A hY hYm hA hab hb' using fun a => gordin_setup
      (f := fun v : EuclideanSpace ℝ ι => v a) hx hst (hca a) (hLa a) (hb a) (gv_coord hc a)
    have hcov : ∀ a b (j : ℤ), autocovMat P x j a b = inner ℝ (Y a j) (Y b 0) := by
      intro a b j
      simp only [autocovMat, crossCov, Matrix.of_apply]
      rw [covariance, h0 j a, h0 0 b, linproc_inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hY a j, hY b 0] with ω h1 h2
      rw [h1, h2]
      simp
    have hA0 : ∀ a k, 0 ≤ A a k := fun a k => (norm_nonneg _).trans (hab a 0 k)
    intro a b
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        (rev_summable_bound2 (hA b) (hA a) (hA0 b) (hA0 a))
      rw [hcov, real_inner_comm]
      have := rev_inner_le2 hK (hA b) (hA a) (hab b) (hab a) (hYm b 0) (hb' b 0) m
      rwa [zero_add] at this
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        (rev_summable_bound2 (hA a) (hA b) (hA0 a) (hA0 b))
      rw [hcov]
      have := rev_inner_le2 hK (hA a) (hA b) (hab a) (hab b) (hYm a (-m)) (hb' a (-m)) m
      rwa [neg_add_cancel] at this
  set S : Matrix ι ι ℝ := Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b with hSdef
  -- the long-run variance of `λ'y_t` is `λ'Sλ`
  have hquad : ∀ l : ι → ℝ,
      ∑' j : ℤ, autocov P (fun t ω => ∑ a, l a * x t ω a) j = l ⬝ᵥ S *ᵥ l := by
    intro l
    have hγ : ∀ j : ℤ, autocov P (fun t ω => ∑ a, l a * x t ω a) j =
        ∑ a, ∑ b, l a * l b * autocovMat P x j a b := by
      intro j
      rw [autocov, covariance_fun_sum_fun_sum' (X := fun a ω => l a * x j ω a)
        (Y := fun b ω => l b * x 0 ω b)
        (fun a _ => (lln_memLp_two_coord (hcovv.1 j) a).const_mul _)
        (fun b _ => (hLa b).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
        covariance_comm]
      simp only [autocovMat, crossCov, Matrix.of_apply]
      ring
    simp_rw [hγ]
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ =>
      (hsum a b).of_abs.mul_left _]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => (hsum a b).of_abs.mul_left _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_mul_left, hSdef, Matrix.of_apply]
    ring
  -- `S` is symmetric positive semidefinite
  have hSsymm : Sᵀ = S := by
    ext a b
    simp only [transpose_apply, hSdef, of_apply]
    have e : ∀ j : ℤ, autocovMat P x j b a = autocovMat P x (-j) a b := by
      intro j
      rw [eq_2_2_1 hcovv j]
      rfl
    simp_rw [e]
    exact (Equiv.neg ℤ).tsum_eq (fun j => autocovMat P x j a b)
  have hfl : ∀ l : ι → ℝ, Measurable fun v : EuclideanSpace ℝ ι => ∑ a, l a * v a := fun l =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hca a)
  have hLl : ∀ l : ι → ℝ, MemLp (fun ω => ∑ a, l a * x 0 ω a) 2 P := fun l =>
    memLp_finsetSum _ fun a _ => (hLa a).const_mul _
  have hnonneg : ∀ l : ι → ℝ, 0 ≤ l ⬝ᵥ S *ᵥ l := by
    intro l
    rw [← hquad l]
    obtain ⟨hbl, hcl⟩ := gv_scalar hL hb hc l
    have hs := gordin_autocov_summable hx hst (hfl l) (hLl l) hbl hcl
    have hcovl : IsCovStationary P (fun t ω => ∑ a, l a * x t ω a) :=
      covstat_of_stationary (fun t => (hfl l).comp (hx t)) (stat_comp hx hst (hfl l)) (hLl l)
    exact ge_of_tendsto' (smean_tendsto_lrv hcovl hs.of_abs) fun n => variance_nonneg _ _
  have hS : S.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hSsymm]
    · simpa using hnonneg v
  refine ⟨h0, hsum, ?_⟩
  -- Cramér–Wold
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω) P := by
    intro n
    simp only [sampleMean]
    exact ((measurable_const (a := √(n : ℝ))).smul ((measurable_const (a := (n : ℝ)⁻¹)).smul
      (Finset.measurable_sum (Finset.range n) fun k _ => hx k))).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  obtain ⟨hbl, hcl⟩ := gv_scalar hL hb hc (fun a => t a)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 (∑' j : ℤ, autocov P (fun s ω => ∑ a, t a * x s ω a) j).toNNReal)
      (multivariateGaussian 0 S) := by
    rw [hquad (fun a => t a)]
    refine ⟨by fun_prop, ?_⟩
    have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
    have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
    have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
      funext z
      rw [innerSL_apply_apply]
    have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
      have hcb := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hcb
      rw [hfun', ← hcb]
    rw [hm0, hv0, hfun] at hL'
    exact hL'
  have hclt := gordin_clt hx hst herg (hfl fun a => t a) (hLl fun a => t a) hbl hcl hlaw
  have heq : (fun (n : ℕ) ω => inner ℝ (√(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω) t) =
      fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => ∑ a, t a * x k ω a) n ω := by
    funext n ω
    simp only [sampleMean, inner_smul_left, sum_inner, smul_eq_mul, RCLike.conj_to_real,
      PiLp.inner_apply, RCLike.inner_apply]
  rw [heq]
  exact hclt

omit [IsProbabilityMeasure P] in
/-- Hayashi, **(6.5.6)** (p. 405): the long-run covariance matrix
`Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1} (Γ_j + Γ_j')` (entry by entry, for summable entries; uses
`Γ_{−j} = Γ_j'`). -/
theorem eq_6_5_6 {x : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P x)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P x j a b) (a b : ι) :
    ∑' j : ℤ, autocovMat P x j a b = autocovMat P x 0 a b +
      ∑' l : ℕ, (autocovMat P x ((l : ℤ) + 1) a b + (autocovMat P x ((l : ℤ) + 1))ᵀ a b) := by
  have h1 : Summable fun n : ℕ => autocovMat P x n a b :=
    (hs a b).comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => autocovMat P x (-((n : ℤ) + 1)) a b :=
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  have hneg : ∀ l : ℕ, autocovMat P x (-((l : ℤ) + 1)) a b =
      (autocovMat P x ((l : ℤ) + 1))ᵀ a b := fun l => by rw [eq_2_2_1 h]
  have h1' : Summable fun l : ℕ => autocovMat P x ((l : ℤ) + 1) a b :=
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  have e1 : ∑' n : ℕ, autocovMat P x (n : ℤ) a b =
      autocovMat P x 0 a b + ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) a b := by
    rw [h1.tsum_eq_zero_add]
    congr 1
  have e2 : ∑' n : ℕ, autocovMat P x (-((n : ℤ) + 1)) a b =
      ∑' l : ℕ, (autocovMat P x ((l : ℤ) + 1))ᵀ a b := tsum_congr hneg
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ => autocovMat P x j a b) h1 h2, e1, e2,
    add_assoc, ← h1'.tsum_add (h2.congr hneg)]

omit [IsProbabilityMeasure P] in
/-- Hayashi, **(6.6.2)** (p. 407): with `E(g_t) = 0` the `j`-th autocovariance matrix is
`Γ_j = E(g_t g_{t−j}')` for every date `t`. -/
theorem eq_6_6_2 {g : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P g)
    (h0 : ∀ t a, ∫ ω, g t ω a ∂P = 0) (t j : ℤ) :
    autocovMat P g j = Matrix.of fun a b => ∫ ω, g t ω a * g (t - j) ω b ∂P := by
  have h1 := covstat_crossCov_eq h (t - j) j
  rw [sub_add_cancel] at h1
  rw [← h1]
  ext a b
  simp [crossCov, covariance, h0]

/-- Hayashi, **(6.6.1)** (p. 407), Assumption 3.5′ (Gordin's condition for `g_t`): `√n ḡ` is
asymptotically normal with variance the long-run covariance matrix
`S = Avar(ḡ) = Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`. (The nonsingularity of `S` in
Assumption 3.5′ is used by GMM, not by the CLT.) -/
theorem eq_6_6_1 [DecidableEq ι] {g : ℤ → Ω → EuclideanSpace ℝ ι}
    (hg : ∀ t, Measurable (g t)) (hst : IsStrictlyStationary P g) (herg : IsErgodicProc P g)
    (hL : MemLp (g 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => g 0 ω a | gordinInfo g (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => g 0 ω a | gordinInfo g (-j)] ω -
      P[fun ω => g 0 ω a | gordinInfo g (-j - 1)] ω) ^ 2 ∂P)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => g k) n ω)
        atTop id (fun _ => P)
        (multivariateGaussian 0 (Matrix.of fun a b => autocovMat P g 0 a b +
          ∑' l : ℕ, (autocovMat P g ((l : ℤ) + 1) a b +
            (autocovMat P g ((l : ℤ) + 1))ᵀ a b))) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hg hst herg hL hb hc
  have e : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b) =
      Matrix.of fun a b => autocovMat P g 0 a b +
        ∑' l : ℕ, (autocovMat P g ((l : ℤ) + 1) a b + (autocovMat P g ((l : ℤ) + 1))ᵀ a b) := by
    ext a b
    exact eq_6_5_6 (covstat_vec_of_stationary hg hst hL) (fun a b => (hs a b).of_abs) a b
  rw [← e]
  exact hclt

omit [IsProbabilityMeasure P] in
/-- The vector Gordin condition (c) follows from the scalar condition (c) for every coordinate
(`[Σ_a E r_a²]^{1/2} ≤ Σ_a (E r_a²)^{1/2}`). -/
theorem gv_of_coords {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hc : ∀ a, Summable fun j : ℕ => √(∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  have hS : Summable fun j : ℕ => ∑ a, √(∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) :=
    summable_sum fun a _ => hc a
  refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_) hS
  set s : ι → ℝ := fun a => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P with hs
  have hs0 : ∀ a, 0 ≤ s a := fun a => integral_nonneg fun ω => sq_nonneg _
  change √(∑ a, s a) ≤ ∑ a, √(s a)
  have h1 : ∑ a, s a ≤ (∑ a, √(s a)) ^ 2 := by
    calc ∑ a, s a = ∑ a, √(s a) ^ 2 := Finset.sum_congr rfl fun a _ =>
          (Real.sq_sqrt (hs0 a)).symm
      _ ≤ (∑ a, √(s a)) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => Real.sqrt_nonneg _
  calc √(∑ a, s a) ≤ √((∑ a, √(s a)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ a, √(s a) := Real.sqrt_sq (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _)

/-- The vector Gordin CLT applies to a mean-zero i.i.d. sequence with finite second moments
(Hayashi p. 404: an m.d.s. satisfies Gordin's condition), so the hypotheses of `eq_6_5_8` are
satisfiable; the limit is `N(0, Σ_j Γ_j)`. -/
theorem gv_iid [DecidableEq ι] {x : ℤ → Ω → EuclideanSpace ℝ ι} (hx : ∀ t, Measurable (x t))
    (hind : iIndepFun x P) (hid : ∀ t, IdentDistrib (x t) (x 0) P P) (hL : MemLp (x 0) 2 P)
    (h0 : ∀ a, ∫ ω, x 0 ω a ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω)
      atTop id (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b)) := by
  obtain ⟨hst, herg⟩ := as_iid_int hx hind hid
  have hca : ∀ a, Measurable fun v : EuclideanSpace ℝ ι => v a := covstat_measurable_coord
  have hmds : ∀ a, P[fun ω => x 0 ω a | gordinInfo x (-1)] =ᵐ[P] 0 := by
    intro a
    have hle : MeasurableSpace.comap (fun ω => x 0 ω a) inferInstance ≤
        MeasurableSpace.comap (x 0) inferInstance :=
      ((hca a).comp (comap_measurable (x 0))).comap_le
    have hind' := indep_of_indep_of_le_left (gar_indep_past hx hind (by omega : (-1 : ℤ) < 0))
      hle
    have h := condExp_indep_eq (f := fun ω => x 0 ω a) (hle.trans (hx 0).comap_le)
      (gordin_info_le hx (-1)) (comap_measurable _).stronglyMeasurable hind'
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp [h0 a]
  have hcoord := fun a => gordin_of_mds (f := fun v : EuclideanSpace ℝ ι => v a) hx (hmds a)
  exact (eq_6_5_8 hx hst herg hL (fun a => (hcoord a).1) (gv_of_coords fun a =>
    (hcoord a).2)).2.2

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vector linear processes and VAR(p) (Hayashi §6.3, pp. 387–391, and §6.5, pp. 404–405)

* Multivariate filters (Hayashi p. 387) on families in a Hilbert space (`vecFilt`), the
  white-noise collapse `⟨h(L)X_{s+j}, g(L)Y_s⟩ = c Σ_l h_{j+l} g_l` (`vlin_wn_inner`) and its
  vector form (`vlin_inner_vecFilt`); the covariances of a filtered vector family, the
  multivariate Proposition 6.2 (`vlin_inner_vecFilt_gen`).
* Vector white noise (6.3.1) (`IsVecWhiteNoise`, with an instance `vlin_vwn_instance`) and the
  vector MA(∞) (6.3.2) (`vmaInf`): **(6.3.4)** `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` and `E y_t = μ`
  (`eq_6_3_4`); the entries of `Γ_j` are absolutely summable (`vlin_summable_autocov`, the
  multivariate Proposition 6.1(c)).
* The multivariate **Proposition 6.8** (p. 404): (a) `ȳ → μ` in mean square when the diagonal
  of `Γ_j` vanishes (`vlin_prop_6_8_a`), (b) `lim Var(√n ȳ) = Σ_j Γ_j` for summable entries
  (`vlin_prop_6_8_b`, by polarization from the scalar Proposition 6.8(b)).
* VAR(p) in companion form (Hayashi (6.3.7)–(6.3.9), Hansen §15.7): the companion matrix
  (`varCompanion`), the MA coefficients `Ψ_j` (`varPsi`, the top-left block of `F^j`), `Ψ_0 = I`
  and the recursion `Ψ_{j+1} = Σ_i Φ_{i+1}Ψ_{j−i}` (`var_psi_zero`, `var_psi_succ`, Hansen
  Theorem 15.5), geometric bounds and absolute summability under companion stability
  (`var_psi_summable`, via Miao's `hasGeomDecay_of_isStableMatrix`), and the stationarity of the
  resulting MA(∞) (`var_stationary`); `var_stable_zero` shows the stability hypothesis is
  satisfiable.

**Departures.** Stability is stated for the companion matrix (all eigenvalues inside the unit
circle, Hayashi's (6.3.8′) in companion form); the equivalence with the determinantal condition
(6.3.8) is not formalised. Hayashi's positive definiteness of `Ω` is not needed. That the
MA(∞) solves the VAR equation in `L²` is not formalised (see `docs/source-map.md`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix

/-! ### Vector filters in a Hilbert space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hayashi, p. 387: a multivariate filter `H(L) = H₀ + H₁L + ⋯` applied to a vector family
`X_t = (X_{t,b})_b` of elements of `E`: `(H(L)X_t)_a = Σ_b Σ_k H_{k,ab} X_{t−k,b}`. -/
noncomputable def vecFilt {ι κ : Type*} [Fintype κ] (H : ℕ → Matrix ι κ ℝ) (X : κ → ℤ → E)
    (a : ι) (t : ℤ) : E :=
  ∑ b, linFilt (fun k => H k a b) (X b) t

/-- The white-noise collapse for two filtered families with
`⟨X_r, Y_{r'}⟩ = c` if `r = r'` and `0` otherwise:
`⟨h(L)X_{s+j}, g(L)Y_s⟩ = c Σ_l h_{j+l} g_l`. -/
theorem vlin_wn_inner {X Y : ℤ → E} {c : ℝ}
    (hXY : ∀ r r', inner ℝ (X r) (Y r') = if r = r' then c else 0) {h g : ℕ → ℝ} (s : ℤ)
    (j : ℕ) (hs1 : Summable fun k : ℕ => h k • X (s + j - k))
    (hs2 : Summable fun l : ℕ => g l • Y (s - l)) :
    inner ℝ (linFilt h X (s + j)) (linFilt g Y s) = c * ∑' l : ℕ, h (j + l) * g l := by
  rw [linproc_inner hs1 hs2]
  have hinner : ∀ k : ℕ, ∑' l : ℕ, g l * inner ℝ (X (s + j - k)) (Y (s - l)) =
      if j ≤ k then g (k - j) * c else 0 := by
    intro k
    split_ifs with hjk
    · rw [tsum_eq_single (k - j)]
      · have h0 : (s + j - ((k : ℕ) : ℤ) = s - ((k - j : ℕ) : ℤ)) := by
          push_cast [Nat.cast_sub hjk]
          ring
        rw [hXY]
        simp only [h0, ↓reduceIte]
      · intro l hl
        have hne : (s + j - (k : ℤ)) ≠ s - (l : ℤ) := by
          intro h0
          apply hl
          omega
        rw [hXY]
        simp only [hne, ↓reduceIte, mul_zero]
    · refine (tsum_congr fun l => ?_).trans tsum_zero
      have hne : (s + j - (k : ℤ)) ≠ s - (l : ℤ) := by
        intro h0
        omega
      rw [hXY]
      simp only [hne, ↓reduceIte, mul_zero]
  simp only [hinner]
  rw [linproc_tsum_shift (j := j) (fun k hk => by simp [show ¬ j ≤ k by omega]),
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [show j ≤ m + j by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [add_comm j m]
  ring

/-- The product of an absolutely summable sequence and a shifted absolutely summable sequence is
summable. -/
theorem vlin_summable_shift_mul {u v : ℕ → ℝ} (hu : Summable fun k => |u k|)
    (hv : Summable fun k => |v k|) (j : ℕ) : Summable fun l => u (j + l) * v l := by
  have hb : ∀ l, |u (j + l)| ≤ ∑' k, |u k| := fun l =>
    hu.le_tsum (j + l) fun k _ => abs_nonneg _
  refine Summable.of_norm_bounded (hv.mul_left (∑' k, |u k|)) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb l) (abs_nonneg _)

variable [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- Hayashi, **(6.3.4)** (p. 387) in a Hilbert space: for a vector white-noise family
(`⟨X_{r,b}, X_{r',d}⟩ = Ω_{bd}` if `r = r'`, `0` otherwise) and absolutely summable `Ψ_j`,
`⟨(Ψ(L)X)_{s+j,a}, (Ψ(L)X)_{s,c}⟩ = Σ_k (Ψ_{j+k} Ω Ψ_k')_{ac}`. -/
theorem vlin_inner_vecFilt {X : ι → ℤ → E} {Ωm : Matrix ι ι ℝ}
    (hX : ∀ b d r r', inner ℝ (X b r) (X d r') = if r = r' then Ωm b d else 0)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (s : ℤ) (j : ℕ)
    (a c : ι) :
    inner ℝ (vecFilt Ψ X a (s + j)) (vecFilt Ψ X c s) =
      ∑' k : ℕ, (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c := by
  have hnorm : ∀ b r, ‖X b r‖ ≤ √(Ωm b b) := by
    intro b r
    have h := hX b b r r
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hsum : ∀ a b (t : ℤ), Summable fun k : ℕ => Ψ k a b • X b (t - k) := fun a b t =>
    linproc_summable (hΨ a b) (hnorm b) t
  rw [vecFilt, vecFilt, sum_inner]
  simp_rw [inner_sum]
  have hterm : ∀ b d, inner ℝ (linFilt (fun k => Ψ k a b) (X b) (s + j))
      (linFilt (fun k => Ψ k c d) (X d) s) =
      Ωm b d * ∑' l : ℕ, Ψ (j + l) a b * Ψ l c d := fun b d =>
    vlin_wn_inner (hX b d) s j (hsum a b _) (hsum c d s)
  simp only [hterm]
  have hsl : ∀ b d, Summable fun l : ℕ => Ψ (j + l) a b * Ωm b d * Ψ l c d := by
    intro b d
    have := (vlin_summable_shift_mul (hΨ a b) (hΨ c d) j).mul_left (Ωm b d)
    refine this.congr fun l => ?_
    ring
  have e : ∀ l : ℕ, (Ψ (j + l) * Ωm * (Ψ l)ᵀ) a c =
      ∑ b, ∑ d, Ψ (j + l) a b * Ωm b d * Ψ l c d := by
    intro l
    simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun d _ => hsl b d]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun d _ => hsl b d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by ring

omit [CompleteSpace E] [Fintype ι] in
/-- Hayashi, p. 388, the multivariate **Proposition 6.2** (covariances of a filtered vector
family): for convergent filters, `⟨(H(L)X)_{t,a}, (G(L)Y)_{s,c}⟩ =
Σ_b Σ_d Σ_k H_{k,ab} Σ_l G_{l,cd} ⟨X_{t−k,b}, Y_{s−l,d}⟩`, i.e.
`Γ^y_{t−s} = Σ_k Σ_l H_k Γ^x_{(t−k)−(s−l)} G_l'` when `⟨X_{r,b}, Y_{r',d}⟩ = Γ^x_{r−r'}(b,d)`. -/
theorem vlin_inner_vecFilt_gen {κ : Type*} [Fintype κ] {H G : ℕ → Matrix ι κ ℝ}
    {X Y : κ → ℤ → E} {t s : ℤ} (a c : ι)
    (hs1 : ∀ b, Summable fun k : ℕ => H k a b • X b (t - k))
    (hs2 : ∀ d, Summable fun l : ℕ => G l c d • Y d (s - l)) :
    inner ℝ (vecFilt H X a t) (vecFilt G Y c s) = ∑ b, ∑ d,
      ∑' k : ℕ, H k a b * ∑' l : ℕ, G l c d * inner ℝ (X b (t - k)) (Y d (s - l)) := by
  rw [vecFilt, vecFilt, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun d _ => linproc_inner (hs1 b) (hs2 d)

omit [CompleteSpace E] in
/-- Hayashi, **Proposition 6.1(c)** for vector MA(∞) (p. 387, "generalizes in an obvious way"):
with absolutely summable `Ψ_j`, every entry of `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` is absolutely
summable in `j`. -/
theorem vlin_summable_autocov {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|)
    (Ωm : Matrix ι ι ℝ) (a c : ι) :
    Summable fun j : ℕ => |∑' k : ℕ, (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c| := by
  have hent : ∀ j k : ℕ, |(Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c| ≤
      ∑ b, ∑ d, |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) := by
    intro j k
    simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_mul, add_comm j k]
    nlinarith [abs_nonneg (Ψ k c d), abs_nonneg (Ψ (k + j) a b), abs_nonneg (Ωm b d)]
  have hG : ∀ j (b d : ι), Summable fun k : ℕ => |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) := by
    intro j b d
    have h0 : Summable fun l : ℕ => |Ψ (j + l) a b * Ψ l c d| :=
      (vlin_summable_shift_mul (hΨ a b) (hΨ c d) j).abs
    have h1 : Summable fun l : ℕ => |Ψ l c d| * |Ψ (l + j) a b| := by
      refine h0.congr fun l => ?_
      rw [abs_mul, add_comm j l, mul_comm]
    exact h1.mul_left _
  have hG' : ∀ j, Summable fun k : ℕ => ∑ b, ∑ d, |Ωm b d| * (|Ψ k c d| * |Ψ (k + j) a b|) :=
    fun j => summable_sum fun b _ => summable_sum fun d _ => hG j b d
  have hsk : ∀ j : ℕ, Summable fun k : ℕ => (Ψ (j + k) * Ωm * (Ψ k)ᵀ) a c := fun j =>
    Summable.of_norm_bounded (hG' j) fun k => (Real.norm_eq_abs _).trans_le (hent j k)
  have hB : Summable fun j : ℕ => ∑ b, ∑ d, |Ωm b d| * ∑' k, |Ψ k c d| * |Ψ (k + j) a b| :=
    summable_sum fun b _ => summable_sum fun d _ =>
      (rev_summable_bound2 (hΨ c d) (hΨ a b) (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _)).mul_left (|Ωm b d|)
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hB
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hsk j).norm).trans (((hsk j).norm.tsum_le_tsum
    (fun k => (Real.norm_eq_abs _).trans_le (hent j k)) (hG' j)).trans (le_of_eq ?_))
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun d _ => hG j b d]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun d _ => hG j b d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [tsum_mul_left]

/-! ### Vector white noise and the vector MA(∞) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.3.1)** (p. 387): a vector white noise process is jointly covariance
stationary with `E(ε_t) = 0` and `E(ε_t ε_{t−j}') = 0` for `j ≠ 0` (Hayashi also asks
`Ω = E(ε_t ε_t')` to be positive definite; it is not needed below). -/
def IsVecWhiteNoise (P : Measure Ω) (ε : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsCovStationaryVec P ε ∧ (∀ t a, ∫ ω, ε t ω a ∂P = 0) ∧ ∀ j, j ≠ 0 → autocovMat P ε j = 0

/-- The `L²` classes of the coordinates `ε_{t,b}` of a vector process. -/
noncomputable def vwnLift (P : Measure Ω) [IsFiniteMeasure P] (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (hε : ∀ t, MemLp (ε t) 2 P) (b : ι) (t : ℤ) : Lp ℝ 2 P :=
  (lln_memLp_two_coord (hε t) b).toLp _

/-- Hayashi, (6.3.2) (p. 387): the vector MA(∞) `y_t = μ + Σ_j Ψ_j ε_{t−j}` (the mean plus the
`L²` limit of the filtered coordinates). -/
noncomputable def vmaInf (P : Measure Ω) [IsFiniteMeasure P] (μ : ι → ℝ) (Ψ : ℕ → Matrix ι ι ℝ)
    (ε : ℤ → Ω → EuclideanSpace ℝ ι) (hε : ∀ t, MemLp (ε t) 2 P) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => μ a + vecFilt Ψ (vwnLift P ε hε) a t ω

/-- The Gram matrix of vector white noise:
`⟨ε_{r,b}, ε_{r',d}⟩ = Ω_{bd}` if `r = r'` and `0` otherwise. -/
theorem vlin_vwn_gram {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (b d : ι)
    (r r' : ℤ) : inner ℝ (vwnLift P ε h.1.1 b r) (vwnLift P ε h.1.1 d r') =
      if r = r' then autocovMat P ε 0 b d else 0 := by
  have hc : autocovMat P ε (r - r') b d = ∫ ω, ε r ω b * ε r' ω d ∂P := by
    have h1 := covstat_crossCov_eq h.1 r' (r - r')
    rw [add_sub_cancel] at h1
    rw [← h1]
    simp [crossCov, covariance, h.2.1]
  rw [linproc_inner_eq_integral]
  have e : ∫ ω, vwnLift P ε h.1.1 b r ω * vwnLift P ε h.1.1 d r' ω ∂P =
      ∫ ω, ε r ω b * ε r' ω d ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(lln_memLp_two_coord (h.1.1 r) b).coeFn_toLp,
      (lln_memLp_two_coord (h.1.1 r') d).coeFn_toLp] with ω h1 h2
    rw [vwnLift, vwnLift, h1, h2]
  rw [e, ← hc]
  split_ifs with hrr
  · rw [hrr, sub_self]
  · rw [h.2.2 _ (sub_ne_zero.2 hrr)]
    rfl

/-- The coordinates of vector white noise have mean zero. -/
theorem vlin_vwn_inner_one {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (b : ι)
    (r : ℤ) : inner ℝ (vwnLift P ε h.1.1 b r) (l2One P) = 0 := by
  rw [← linproc_integral_eq_inner_one, vwnLift, integral_congr_ae
    (lln_memLp_two_coord (h.1.1 r) b).coeFn_toLp, h.2.1]

/-- The filtered coordinates of vector white noise have mean zero. -/
theorem vlin_vecFilt_inner_one {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (a : ι) (t : ℤ) :
    inner ℝ (vecFilt Ψ (vwnLift P ε h.1.1) a t) (l2One P) = 0 := by
  have hnorm : ∀ b r, ‖vwnLift P ε h.1.1 b r‖ ≤ √(autocovMat P ε 0 b b) := by
    intro b r
    have hg := vlin_vwn_gram h b b r r
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hg
    rw [← hg, Real.sqrt_sq (norm_nonneg _)]
  rw [vecFilt, sum_inner]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [linproc_inner_left (linproc_summable (hΨ a b) (hnorm b) t)]
  simp [vlin_vwn_inner_one h]

/-- Hayashi, **(6.3.4)** (p. 387), the multivariate version of Proposition 6.1(b): the vector
MA(∞) `y_t = μ + Σ_j Ψ_j ε_{t−j}` with absolutely summable `Ψ_j` and vector white noise
`ε_t` (`E(ε_t ε_t') = Ω`) has mean `μ` and autocovariance matrices
`Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` (`j ≥ 0`). -/
theorem eq_6_3_4 {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ a b, Summable fun k => |Ψ k a b|) (μ : ι → ℝ) :
    (∀ t a, ∫ ω, vmaInf P μ Ψ ε h.1.1 t ω a ∂P = μ a) ∧
      ∀ (j : ℕ) (a c : ι), autocovMat P (vmaInf P μ Ψ ε h.1.1) j a c =
        ∑' k : ℕ, (Ψ (j + k) * autocovMat P ε 0 * (Ψ k)ᵀ) a c := by
  refine ⟨fun t a => ?_, fun j a c => ?_⟩
  · simp only [vmaInf, PiLp.toLp_apply]
    rw [integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two),
      linproc_integral_eq_inner_one, vlin_vecFilt_inner_one h hΨ]
    simp
  · simp only [autocovMat, crossCov, Matrix.of_apply, vmaInf, PiLp.toLp_apply]
    rw [linproc_cov_const_add _ _ _ _ (vlin_vecFilt_inner_one h hΨ a j)
      (vlin_vecFilt_inner_one h hΨ c 0)]
    have := vlin_inner_vecFilt (vlin_vwn_gram h) hΨ 0 j a c
    rwa [zero_add] at this

/-- Vector white noise exists whenever scalar white noise does (e.g. Gaussian i.i.d. noise,
`as_gaussian_whiteNoise`): `ε_t = e_t v` for a scalar white noise `e_t` and a fixed `v ∈ ℝ^ι`
(so the hypotheses of `eq_6_3_4` are satisfiable). -/
theorem vlin_vwn_instance {e : ℤ → Ω → ℝ} (he : IsWhiteNoise P e) (v : EuclideanSpace ℝ ι) :
    IsVecWhiteNoise P (fun t ω => e t ω • v) := by
  have hL : ∀ t, MemLp (fun ω => e t ω • v) 2 P := fun t =>
    (he.1.1 t).smul (memLp_const v) (p := 2) (q := ⊤)
  have hc : ∀ s r b d, cov[fun ω => (e s ω • v) b, fun ω => (e r ω • v) d; P] =
      v b * v d * cov[e s, e r; P] := by
    intro s r b d
    simp only [PiLp.smul_apply, smul_eq_mul]
    simp_rw [mul_comm (e s _) (v b), mul_comm (e r _) (v d)]
    rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
      covariance_comm]
    ring
  refine ⟨⟨hL, fun t => ?_, fun t j => ?_⟩, fun t a => ?_, fun j hj => ?_⟩
  · rw [integral_smul_const, integral_smul_const, he.2.1 t, he.2.1 0]
  · ext b d
    simp only [crossCov, Matrix.of_apply, hc]
    rw [he.1.2.2 t j]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [integral_mul_const, he.2.1 t, zero_mul]
  · ext b d
    simp only [autocovMat, crossCov, Matrix.of_apply, hc, Matrix.zero_apply]
    have := he.2.2 j hj
    rw [autocov] at this
    rw [this, mul_zero]

/-! ### The multivariate Proposition 6.8 -/

/-- Hayashi, p. 404, the multivariate **Proposition 6.8(a)**: if each diagonal element of `Γ_j`
goes to zero then `ȳ → μ` in mean square (coordinate by coordinate). -/
theorem vlin_prop_6_8_a {X : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X)
    (hγ : ∀ a, Tendsto (fun j : ℕ => autocovMat P X j a a) atTop (𝓝 0)) (a : ι) :
    Tendsto (fun n => ∫ ω, (sampleMean X n ω a - (∫ ω, X 0 ω ∂P) a) ^ 2 ∂P) atTop (𝓝 0) := by
  have hint : ∀ t, Integrable (X t) P := fun t => (h.1 t).integrable one_le_two
  have hcov : IsCovStationary P (fun t ω => X t ω a) := by
    refine ⟨fun t => lln_memLp_two_coord (h.1 t) a, fun t => ?_, fun t j => ?_⟩
    · rw [← clt_integral_euclidean_apply (hint t), ← clt_integral_euclidean_apply (hint 0),
        h.2.1 t]
    · have := congrArg (fun M : Matrix ι ι ℝ => M a a) (h.2.2 t j)
      simpa [crossCov] using this
  have h2 := (prop_6_8_a hcov (by simpa [autocov, autocovMat, crossCov] using hγ a)).2
  rw [clt_integral_euclidean_apply (hint 0)]
  refine h2.congr fun n => integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [sampleMean]

/-- Hayashi, p. 404, the multivariate **Proposition 6.8(b)**: if each entry of `Γ_j` is
summable over `j ∈ ℤ`, the long-run covariance matrix is
`lim Var(√n ȳ) = Σ_{j=−∞}^{∞} Γ_j` (entry by entry; the off-diagonal entries by polarization
from the scalar Proposition 6.8(b) for `y_{ta} ± y_{tc}`). -/
theorem vlin_prop_6_8_b {X : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P X)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P X j a b) (a c : ι) :
    Tendsto (fun n : ℕ => cov[fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω a,
        fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω c; P]) atTop
      (𝓝 (∑' j : ℤ, autocovMat P X j a c)) := by
  have hint : ∀ t, Integrable (X t) P := fun t => (h.1 t).integrable one_le_two
  have hL : ∀ b t, MemLp (fun ω => X t ω b) 2 P := fun b t => lln_memLp_two_coord (h.1 t) b
  have hmean : ∀ b t, ∫ ω, X t ω b ∂P = ∫ ω, X 0 ω b ∂P := fun b t => by
    rw [← clt_integral_euclidean_apply (hint t), ← clt_integral_euclidean_apply (hint 0),
      h.2.1 t]
  have hent : ∀ b d t j, cov[fun ω => X (t + j) ω b, fun ω => X t ω d; P] =
      autocovMat P X j b d := fun b d t j => by
    have := congrArg (fun M : Matrix ι ι ℝ => M b d) (h.2.2 t j)
    simpa [crossCov, autocovMat] using this
  -- the scalar processes `y_a ± y_c`
  have hpm : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsCovStationary P (fun t ω => X t ω a + σ * X t ω c) ∧
        ∀ j, autocov P (fun t ω => X t ω a + σ * X t ω c) j =
          autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
            σ ^ 2 * autocovMat P X j c c := by
    intro σ _
    have hf : ∀ t j, cov[fun ω => X (t + j) ω a + σ * X (t + j) ω c,
        fun ω => X t ω a + σ * X t ω c; P] =
        autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
          σ ^ 2 * autocovMat P X j c c := by
      intro t j
      have e1 : (fun ω => X (t + j) ω a + σ * X (t + j) ω c) =
          (fun ω => X (t + j) ω a) + fun ω => σ * X (t + j) ω c := rfl
      have e2 : (fun ω => X t ω a + σ * X t ω c) =
          (fun ω => X t ω a) + fun ω => σ * X t ω c := rfl
      rw [e1, e2, covariance_add_left (hL a _) ((hL c _).const_mul σ)
          ((hL a t).add ((hL c t).const_mul σ)),
        covariance_add_right (hL a _) (hL a t) ((hL c t).const_mul σ),
        covariance_add_right ((hL c _).const_mul σ) (hL a t) ((hL c t).const_mul σ)]
      have k2 : cov[fun ω => X (t + j) ω a, fun ω => σ * X t ω c; P] =
          σ * autocovMat P X j a c := by
        rw [covariance_comm, covariance_const_mul_left, covariance_comm, hent]
      have k3 : cov[fun ω => σ * X (t + j) ω c, fun ω => X t ω a; P] =
          σ * autocovMat P X j c a := by
        rw [covariance_const_mul_left, hent]
      have k4 : cov[fun ω => σ * X (t + j) ω c, fun ω => σ * X t ω c; P] =
          σ ^ 2 * autocovMat P X j c c := by
        rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
          covariance_comm, hent]
        ring
      rw [hent a a t j, k2, k3, k4]
      ring
    refine ⟨⟨fun t => (hL a t).add ((hL c t).const_mul σ), fun t => ?_, fun t j => ?_⟩,
      fun j => ?_⟩
    · rw [integral_add (hL a t |>.integrable one_le_two)
        ((hL c t).const_mul σ |>.integrable one_le_two), integral_add
        (hL a 0 |>.integrable one_le_two) ((hL c 0).const_mul σ |>.integrable one_le_two),
        integral_const_mul, integral_const_mul, hmean a t, hmean c t]
    · rw [hf t j]
      have := hf 0 j
      rw [zero_add] at this
      rw [this]
    · have := hf 0 j
      rw [zero_add] at this
      rw [autocov, this]
  obtain ⟨hp, hγp⟩ := hpm 1 (Or.inl rfl)
  obtain ⟨hm, hγm⟩ := hpm (-1) (Or.inr rfl)
  have hsum4 : ∀ σ : ℝ, Summable fun j : ℤ =>
      autocovMat P X j a a + σ * autocovMat P X j a c + σ * autocovMat P X j c a +
        σ ^ 2 * autocovMat P X j c c := fun σ =>
    (((hs a a).add ((hs a c).mul_left σ)).add ((hs c a).mul_left σ)).add
      ((hs c c).mul_left (σ ^ 2))
  have hlp := smean_tendsto_lrv hp ((hsum4 1).congr fun j => (hγp j).symm)
  have hlm := smean_tendsto_lrv hm ((hsum4 (-1)).congr fun j => (hγm j).symm)
  -- polarization
  set u : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω a with hu
  set w : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) * sampleMean (fun k : ℕ => X k) n ω c with hw
  have hsmA : ∀ (b : ι) (n : ℕ) (ω : Ω), sampleMean (fun k : ℕ => X k) n ω b =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω b := fun b n ω => by
    simp [sampleMean]
  have hsm : ∀ (σ : ℝ) (n : ℕ) (ω : Ω), √(n : ℝ) * sampleMean (fun (k : ℕ) ω =>
      X k ω a + σ * X k ω c) n ω = u n ω + σ * w n ω := by
    intro σ n ω
    simp only [hu, hw, hsmA]
    simp only [sampleMean, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have huL : ∀ n, MemLp (u n) 2 P := fun n => by
    have e : u n = fun ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω a) := by
      funext ω
      simp only [hu, hsmA]
    rw [e]
    have h1 : MemLp (fun ω => ∑ k ∈ Finset.range n, X k ω a) 2 P :=
      memLp_finsetSum (Finset.range n) fun k _ => hL a k
    exact (h1.const_mul ((n : ℝ)⁻¹)).const_mul (√(n : ℝ))
  have hwL : ∀ n, MemLp (w n) 2 P := fun n => by
    have e : w n = fun ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω c) := by
      funext ω
      simp only [hw, hsmA]
    rw [e]
    have h1 : MemLp (fun ω => ∑ k ∈ Finset.range n, X k ω c) 2 P :=
      memLp_finsetSum (Finset.range n) fun k _ => hL c k
    exact (h1.const_mul ((n : ℝ)⁻¹)).const_mul (√(n : ℝ))
  have hpol : ∀ n, cov[u n, w n; P] =
      (Var[fun ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => X k ω a + 1 * X k ω c) n ω; P] -
        Var[fun ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => X k ω a + -1 * X k ω c) n ω;
          P]) / 4 := by
    intro n
    simp only [hsm]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [variance_fun_add (huL n) (hwL n), variance_fun_sub (huL n) (hwL n)]
    ring
  have hlim := (hlp.sub hlm).div_const 4
  have hca : ∑' j : ℤ, autocovMat P X j c a = ∑' j : ℤ, autocovMat P X j a c := by
    have e : ∀ j : ℤ, autocovMat P X j c a = autocovMat P X (-j) a c := fun j => by
      rw [eq_2_2_1 h j]
      rfl
    simp_rw [e]
    exact (Equiv.neg ℤ).tsum_eq (fun j => autocovMat P X j a c)
  have e : ((∑' j : ℤ, autocov P (fun t ω => X t ω a + 1 * X t ω c) j) -
      ∑' j : ℤ, autocov P (fun t ω => X t ω a + -1 * X t ω c) j) / 4 =
      ∑' j : ℤ, autocovMat P X j a c := by
    rw [tsum_congr hγp, tsum_congr hγm, ← (hsum4 1).tsum_sub (hsum4 (-1))]
    have e1 : ∀ j : ℤ, (autocovMat P X j a a + 1 * autocovMat P X j a c +
        1 * autocovMat P X j c a + 1 ^ 2 * autocovMat P X j c c) -
        (autocovMat P X j a a + -1 * autocovMat P X j a c + -1 * autocovMat P X j c a +
          (-1) ^ 2 * autocovMat P X j c c) =
        2 * autocovMat P X j a c + 2 * autocovMat P X j c a := fun j => by ring
    rw [tsum_congr e1, ((hs a c).mul_left 2).tsum_add ((hs c a).mul_left 2), tsum_mul_left,
      tsum_mul_left, hca]
    ring
  rw [← e]
  exact hlim.congr fun n => (hpol n).symm

/-! ### VAR(p) in companion form -/

variable [DecidableEq ι]

/-- The companion matrix of `Φ(L) = I − Φ₁L − ⋯ − Φ_pL^p` (`p = q + 1`), acting on the stacked
vector `(y_t, y_{t−1}, …, y_{t−p+1})`: first block row `(Φ₁, …, Φ_p)`, identity blocks below
the diagonal (Hayashi, Analytical Exercise 7 for `r = 1`; Hansen §15.7). -/
noncomputable def varCompanion (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) :
    Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  Matrix.of fun r s => if (r.1 : ℕ) = 0 then Φ ((s.1 : ℕ) + 1) r.2 s.2
    else if (s.1 : ℕ) + 1 = r.1 ∧ r.2 = s.2 then 1 else 0

/-- The MA(∞) coefficients of a VAR(p): `Ψ_j` is the top-left block of `F^j`. -/
noncomputable def varPsi (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (varCompanion q Φ ^ j) (0, a) (0, b)

omit [Fintype ι] in
/-- The first block column of `F^j`: its `i`-th block is `Ψ_{j−i}` (zero for `i > j`). -/
theorem var_pow_col (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] (j : ℕ) (i : Fin (q + 1))
    (a b : ι) : (varCompanion q Φ ^ j) (i, a) (0, b) =
      if (i : ℕ) ≤ j then varPsi q Φ (j - i) a b else 0 := by
  induction j generalizing i a with
  | zero =>
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp [varPsi]
    · have hne : ((i, a) : Fin (q + 1) × ι) ≠ (0, b) := by
        intro h
        apply hi
        rw [Prod.mk.injEq] at h
        rw [h.1]
        rfl
      simp only [pow_zero, Matrix.one_apply, hne, ↓reduceIte, nonpos_iff_eq_zero, hi]
  | succ j ih =>
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      simp [varPsi]
    · have hF : ∀ k c, varCompanion q Φ (i, a) (k, c) =
          if (k : ℕ) + 1 = i ∧ a = c then 1 else 0 := fun k c => by
        simp only [varCompanion, Matrix.of_apply, hi, ↓reduceIte]
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [hF]
      have hi1 : (i : ℕ) - 1 < q + 1 := by omega
      rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1))]
      · rw [Finset.sum_eq_single a]
        · have hc : ((⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1)) : ℕ) + 1 = i ∧ a = a :=
            ⟨by simp only; omega, rfl⟩
          have e : (if ((⟨(i : ℕ) - 1, hi1⟩ : Fin (q + 1)) : ℕ) + 1 = i ∧ a = a then (1 : ℝ)
              else 0) = 1 := by
            split_ifs
            rfl
          rw [e, one_mul, ih]
          simp only
          by_cases hij : (i : ℕ) ≤ j + 1
          · have h4 : (i : ℕ) - 1 ≤ j := by omega
            simp only [h4, hij, ↓reduceIte]
            rw [show j - ((i : ℕ) - 1) = j + 1 - (i : ℕ) by omega]
          · have h4 : ¬ (i : ℕ) - 1 ≤ j := by omega
            simp only [h4, hij, ↓reduceIte]
        · intro c _ hc
          split_ifs with h1
          · exact absurd h1.2 (Ne.symm hc)
          · rw [zero_mul]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h1
        · exfalso
          apply hk
          ext
          simp only
          omega
        · rw [zero_mul]
      · simp

omit [Fintype ι] in
/-- The VAR(p) MA(∞) coefficients start at `Ψ_0 = I` (Hayashi (6.3.2), Hansen §15.4). -/
theorem var_psi_zero (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] : varPsi q Φ 0 = 1 := by
  ext a b
  simp [varPsi, Matrix.one_apply]

omit [Fintype ι] in
/-- The recursion for the MA(∞) coefficients of a VAR(p) (Hansen **Theorem 15.5**, p. 512;
Hayashi (6.3.5)–(6.3.6) with `D(L) = Φ(L)Ψ(L) = I`):
`Ψ_{j+1} = Σ_{i=0}^{min(p−1, j)} Φ_{i+1} Ψ_{j−i}`. -/
theorem var_psi_succ (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) [Fintype ι] (j : ℕ) :
    varPsi q Φ (j + 1) = ∑ i ∈ Finset.range (q + 1),
      if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0 := by
  ext a b
  have hL : varPsi q Φ (j + 1) a b = ∑ k : Fin (q + 1), ∑ c, Φ ((k : ℕ) + 1) a c *
      (if (k : ℕ) ≤ j then varPsi q Φ (j - k) c b else 0) := by
    change (varCompanion q Φ ^ (j + 1)) (0, a) (0, b) = _
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    rw [var_pow_col]
    simp [varCompanion]
  rw [hL, Fin.sum_univ_eq_sum_range (fun k => ∑ c, Φ (k + 1) a c *
    (if k ≤ j then varPsi q Φ (j - k) c b else 0)) (q + 1), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · simp [Matrix.mul_apply]
  · simp

/-- A VAR(p) whose companion matrix has all eigenvalues inside the unit circle (Hayashi's
(6.3.8′), Hansen's Theorem 15.6 condition) has absolutely summable MA(∞) coefficients: each
entry of `Ψ_j` is bounded by `K a^j` with `a < 1` (Hayashi p. 389: "bounded in absolute value by a
geometrically declining sequence"; Miao's `hasGeomDecay_of_isStableMatrix`). -/
theorem var_psi_summable {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) (a b : ι) :
    ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧ (∀ j, |varPsi q Φ j a b| ≤ K * r ^ j) ∧
      Summable fun j => |varPsi q Φ j a b| := by
  obtain ⟨K, r, hd⟩ := Miao.PartialInformation.hasGeomDecay_of_isStableMatrix _ hst
  obtain ⟨hr0, hr1, -, hd⟩ := hd
  have hb : ∀ j, |varPsi q Φ j a b| ≤ K * r ^ j := by
    intro j
    have h1 := hd j (Pi.single (0, b) 1)
    rw [mulVec_single_one, Pi.norm_single, norm_one, mul_one] at h1
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (0, a)).trans h1)
    simp [varPsi, Matrix.col, Real.norm_eq_abs]
  exact ⟨K, r, hr0, hr1, hb, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb
    ((summable_geometric_of_lt_one hr0 hr1).mul_left K)⟩

/-- Hayashi, **(6.3.9)** (p. 389) and the stationarity half of Hansen's **Theorem 15.7**
(p. 517): a VAR(p) with stable companion matrix has the MA(∞) representation
`y_t = μ + Σ_j Ψ_j ε_{t−j}` with `Ψ_0 = I`, `Φ(L)Ψ(L) = I` (the recursion `var_psi_succ`) and
absolutely summable `Ψ_j`; for vector white noise `ε_t` this process has mean `μ` and
autocovariance matrices `Γ_j = Σ_k Ψ_{j+k} Ω Ψ_k'` whose entries are absolutely summable
(Hayashi p. 390: "Proposition 6.4 generalizes straightforwardly"). -/
theorem var_stationary {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) :
    (∀ a b, Summable fun j => |varPsi q Φ j a b|) ∧
      (∀ t a, ∫ ω, vmaInf P μ (varPsi q Φ) ε h.1.1 t ω a ∂P = μ a) ∧
      (∀ (j : ℕ) (a c : ι), autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) j a c =
        ∑' k : ℕ, (varPsi q Φ (j + k) * autocovMat P ε 0 * (varPsi q Φ k)ᵀ) a c) ∧
      ∀ a c, Summable fun j : ℕ => |autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) j a c| := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b => by
    obtain ⟨-, -, -, -, -, hs⟩ := var_psi_summable hst a b
    exact hs
  obtain ⟨hmean, hcov⟩ := eq_6_3_4 h hΨ μ
  refine ⟨hΨ, hmean, hcov, fun a c => ?_⟩
  simp only [hcov]
  exact vlin_summable_autocov hΨ _ a c

omit [Fintype ι] in
/-- The hypotheses of `var_stationary` are satisfiable: the companion matrix of the VAR(1)
with `Φ₁ = 0` is stable. -/
theorem var_stable_zero [Fintype ι] :
    LS.TimeSeries.lss_IsStable (varCompanion (ι := ι) 0 fun _ => 0) := by
  have h0 : varCompanion (ι := ι) 0 (fun _ => 0) = 0 := by
    ext r s
    simp [varCompanion]
  intro μ hμ
  rw [h0, Matrix.map_zero _ (map_zero _), map_zero] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  rw [LinearMap.zero_apply] at h1
  have hμ0 : μ = 0 := by
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h hv.2
  rw [hμ0, norm_zero]
  exact zero_lt_one

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Kernel estimators of the long-run variance (Hayashi §6.6, pp. 408–410; Hansen §14.35,
pp. 483–484)

The sample autocovariances `Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}'` (Hayashi (6.6.3)) and the
kernel estimator `Ŝ = Σ_{j=−n+1}^{n−1} k(j/q(n)) Γ̂_j` (Hayashi (6.6.5)) are Miao's
`gm_sampleAutocov` and `gm_hac` (DynamicProgramming `StructuralEstimation`, Table 12.1), with
the data indexed `t = 0, …, n − 1` and the weights `w_j = k(j/q)`: `hacEst k q ĝ n`.

* Kernels: the truncated kernel (6.6.6) `hacTrunc`, the Bartlett kernel (6.6.7) `hacBartlett`
  (Miao's `gm_bartlett` at `|x|`) and the quadratic spectral kernel (6.6.9) `hacQS` (Miao's
  `gm_qs`, with `k(0) = 1`); each is even, equals `1` at `0`, tends to `1` at `0`, is bounded,
  and has `Σ_{0 ≤ i < N} |k(i/Q)| ≤ B Q` for `Q ≥ 1` (`hack_trunc_props`,
  `hack_bartlett_props`, `hack_qs_props`): the kernel conditions used for consistency in
  `HACConsistency`.
* `eq_6_6_5`: the one-sided form `Γ̂₀ + Σ_{j≥1} k(j/q)(Γ̂_j + Γ̂_j')` equals the two-sided sum
  `Σ_{|j|<n} k(j/q) Γ̂_j` with `Γ̂_{−j} = Γ̂_j'` for an even kernel with `k(0) = 1`.
* `eq_6_6_4`: with the truncated kernel and `q(n) = q`, `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`;
  `eq_14_49` is Hansen's `Ω̂_M` (the same estimator). `eq_6_6_8`: the Newey–West estimator with
  `q(n) = 3` is `Γ̂₀ + (2/3)(Γ̂₁ + Γ̂₁') + (1/3)(Γ̂₂ + Γ̂₂')`. `eq_14_50`: Hansen's Newey–West
  weights `1 − |ℓ|/(M + 1)` are the Bartlett kernel with `q = M + 1`.
* The QS kernel: `hack_qs_eq` (`k(x) = 3(sin m − m cos m)/m³`, `m = 6πx/5`),
  `hack_qs_abs_le` (`|k(x)| ≤ 12/(1 + x²)`), `hack_qs_tendsto` (continuity at `0`),
  `hack_qs_five_fourths` (`k(5/4) ≠ 0`) and `hack_qs_zero_gt_one` (a zero `x* ∈ [10/9, 5/4]`).

**Departures.** The QS formula (6.6.9) is undefined at `x = 0`; `k(0) = 1` (its limit) is
used. Hayashi's "`k(x) ≠ 0` for `|x| > 1` in the QS kernel" (p. 410) is false read literally:
the QS kernel has zeros beyond `1` (`hack_qs_zero_gt_one`); what is true and what the book
uses is that it does not vanish identically there (`hack_qs_five_fourths`).
-/

namespace Econometrics.ErgodicStationary

open Filter Topology Miao.StructuralEstimation

/-! ### The three kernels -/

/-- Hayashi, **(6.6.6)** (p. 409): the truncated kernel, `1` for `|x| ≤ 1`, `0` otherwise. -/
noncomputable def hacTrunc (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else 0

/-- Hayashi, **(6.6.7)** (p. 409): the Bartlett kernel `1 − |x|` for `|x| ≤ 1`, `0` otherwise;
Miao's `gm_bartlett` (Table 12.1) evaluated at `|x|`. -/
noncomputable def hacBartlett (x : ℝ) : ℝ := gm_bartlett |x|

/-- Hayashi, **(6.6.9)** (p. 410): the quadratic spectral kernel
`k(x) = 25/(12π²x²) (sin(6πx/5)/(6πx/5) − cos(6πx/5))` (Miao's `gm_qs`), with `k(0) = 1`. -/
noncomputable def hacQS (x : ℝ) : ℝ := if x = 0 then 1 else gm_qs x

/-- Hayashi, (6.6.7): the Bartlett kernel in the book's form. -/
theorem eq_6_6_7 (x : ℝ) : hacBartlett x = if |x| ≤ 1 then 1 - |x| else 0 := rfl

/-- Hayashi, (6.6.9): away from `0` the QS kernel is the printed formula. -/
theorem eq_6_6_9 {x : ℝ} (hx : x ≠ 0) : hacQS x = 25 / (12 * Real.pi ^ 2 * x ^ 2) *
    (Real.sin (6 * Real.pi * x / 5) / (6 * Real.pi * x / 5) - Real.cos (6 * Real.pi * x / 5)) := by
  simp only [hacQS, hx, ↓reduceIte, gm_qs]

/-- The kernel estimator (Hayashi (6.6.5), Hansen (14.50) for the Bartlett kernel):
`Ŝ = Γ̂₀ + Σ_{j=1}^{n−1} k(j/q)(Γ̂_j + Γ̂_j')`, Miao's `gm_hac` with weights `k(j/q)`. -/
noncomputable def hacEst {K : ℕ} (k : ℝ → ℝ) (q : ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  gm_hac (fun j => k (j / q)) hs n

/-! ### Kernel properties -/

/-- `Σ_{i<N} 1[i ≤ Q] ≤ Q + 1`. -/
theorem hack_count_le {Q : ℝ} (hQ : 0 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, (if (i : ℝ) ≤ Q then (1 : ℝ) else 0) ≤ Q + 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : Finset.filter (fun i : ℕ => (i : ℝ) ≤ Q) (Finset.range N) ⊆
      Finset.range (⌊Q⌋₊ + 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hi.2))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 : ((Finset.filter (fun i : ℕ => (i : ℝ) ≤ Q) (Finset.range N)).card : ℝ) ≤
      ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith [Nat.floor_le hQ]

/-- A kernel bounded by `1[|x| ≤ 1]` on `x ≥ 0` has `Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_sum_le_of_support {k : ℝ → ℝ} (hk : ∀ x, 0 ≤ x → |k x| ≤ if x ≤ 1 then 1 else 0)
    {Q : ℝ} (hQ : 1 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, |k (i / Q)| ≤ 2 * Q := by
  have hQ0 : 0 < Q := by linarith
  calc ∑ i ∈ Finset.range N, |k (i / Q)|
      ≤ ∑ i ∈ Finset.range N, (if (i : ℝ) ≤ Q then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (hk _ (by positivity)).trans (le_of_eq ?_)
        simp only [div_le_one hQ0]
    _ ≤ Q + 1 := hack_count_le hQ0.le N
    _ ≤ 2 * Q := by linarith

/-- The truncated kernel (6.6.6): even, `k(0) = 1`, `|k| ≤ 1`, `k → 1` at `0`, and
`Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_trunc_props :
    (∀ x, hacTrunc (-x) = hacTrunc x) ∧ hacTrunc 0 = 1 ∧ (∀ x, |hacTrunc x| ≤ 2) ∧
      Tendsto hacTrunc (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacTrunc (i / Q)| ≤ 2 * Q := by
  refine ⟨fun x => by simp [hacTrunc], by simp [hacTrunc], fun x => ?_, ?_, fun Q hQ N => ?_⟩
  · unfold hacTrunc
    split_ifs <;> norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [hacTrunc, hx.le, ↓reduceIte]
  · refine hack_sum_le_of_support (fun x hx => ?_) hQ N
    unfold hacTrunc
    rw [abs_of_nonneg hx]
    split_ifs <;> norm_num

/-- The Bartlett kernel (6.6.7): even, `k(0) = 1`, `|k| ≤ 1`, continuous (so `k → 1` at `0`),
and `Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_bartlett_props :
    (∀ x, hacBartlett (-x) = hacBartlett x) ∧ hacBartlett 0 = 1 ∧
      (∀ x, |hacBartlett x| ≤ 2) ∧ Tendsto hacBartlett (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacBartlett (i / Q)| ≤ 2 * Q := by
  have hmem : ∀ x, hacBartlett x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    gm_bartlett_mem_Icc (abs_nonneg x)
  refine ⟨fun x => by simp [hacBartlett], by simp [hacBartlett, gm_bartlett], fun x => ?_, ?_,
    fun Q hQ N => ?_⟩
  · rw [abs_of_nonneg (hmem x).1]
    linarith [(hmem x).2]
  · have hc : Continuous hacBartlett := gm_continuous_bartlett.comp continuous_abs
    have := hc.tendsto 0
    simpa [hacBartlett, gm_bartlett] using this
  · refine hack_sum_le_of_support (fun x hx => ?_) hQ N
    rw [abs_of_nonneg (hmem x).1]
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg hx]
    split_ifs <;> linarith

/-! ### The quadratic spectral kernel -/

/-- The QS kernel in the variable `m = 6πx/5`: `k(x) = 3 (sin m − m cos m)/m³` (`x ≠ 0`). -/
theorem hack_qs_eq {x : ℝ} (hx : x ≠ 0) : hacQS x =
    3 * (Real.sin (6 * Real.pi * x / 5) - 6 * Real.pi * x / 5 * Real.cos (6 * Real.pi * x / 5)) /
      (6 * Real.pi * x / 5) ^ 3 := by
  rw [eq_6_6_9 hx]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `|sin m − m cos m − m³/3| ≤ m⁴/16` for `|m| ≤ 1` (Taylor bounds `Real.sin_bound`,
`Real.cos_bound`). -/
theorem hack_sin_sub_mul_cos {m : ℝ} (hm : |m| ≤ 1) :
    |Real.sin m - m * Real.cos m - m ^ 3 / 3| ≤ |m| ^ 4 / 16 := by
  have h1 := Real.sin_bound hm
  have h2 := Real.cos_bound hm
  have e : Real.sin m - m * Real.cos m - m ^ 3 / 3 =
      (Real.sin m - (m - m ^ 3 / 6)) - m * (Real.cos m - (1 - m ^ 2 / 2)) := by ring
  have h5 : |m| ^ 5 ≤ |m| ^ 4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hm
  rw [e]
  calc |(Real.sin m - (m - m ^ 3 / 6)) - m * (Real.cos m - (1 - m ^ 2 / 2))|
      ≤ |Real.sin m - (m - m ^ 3 / 6)| + |m| * |Real.cos m - (1 - m ^ 2 / 2)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |m| ^ 5 / 100 + |m| * (|m| ^ 4 * (5 / 96)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg m))
    _ ≤ |m| ^ 4 / 16 := by nlinarith [pow_nonneg (abs_nonneg m) 4]

/-- Near `0` the QS kernel is within `(3/16)|m|` of `1`, `m = 6πx/5`. -/
theorem hack_qs_sub_one {x : ℝ} (hm : |6 * Real.pi * x / 5| ≤ 1) :
    |hacQS x - 1| ≤ 3 / 16 * |6 * Real.pi * x / 5| := by
  by_cases hx : x = 0
  · subst hx
    simp [hacQS]
  set m := 6 * Real.pi * x / 5 with hmdef
  have hm0 : m ≠ 0 := by
    rw [hmdef]
    have := Real.pi_pos
    positivity
  have hm3 : 0 < |m| ^ 3 := by positivity
  rw [hack_qs_eq hx]
  have e : 3 * (Real.sin m - m * Real.cos m) / m ^ 3 - 1 =
      3 * (Real.sin m - m * Real.cos m - m ^ 3 / 3) / m ^ 3 := by
    field_simp
  rw [e, abs_div, abs_mul, abs_pow, div_le_iff₀ hm3]
  have := hack_sin_sub_mul_cos hm
  calc |(3 : ℝ)| * |Real.sin m - m * Real.cos m - m ^ 3 / 3| ≤ 3 * (|m| ^ 4 / 16) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    _ = 3 / 16 * |m| * |m| ^ 3 := by ring

/-- The QS kernel is continuous at `0` with `k(0) = 1`. -/
theorem hack_qs_tendsto : Tendsto hacQS (𝓝 0) (𝓝 1) := by
  have hc : 0 < 6 * Real.pi / 5 := by have := Real.pi_pos; positivity
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (1 / (6 * Real.pi / 5)) (ε / (6 * Real.pi / 5)), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  have hm : |6 * Real.pi * x / 5| = 6 * Real.pi / 5 * |x| := by
    rw [show 6 * Real.pi * x / 5 = 6 * Real.pi / 5 * x by ring, abs_mul, abs_of_pos hc]
  have h1 : 6 * Real.pi / 5 * |x| < 1 := by
    have := lt_of_lt_of_le hx (min_le_left _ _)
    rwa [lt_div_iff₀ hc, mul_comm] at this
  have h2 : 6 * Real.pi / 5 * |x| < ε := by
    have := lt_of_lt_of_le hx (min_le_right _ _)
    rwa [lt_div_iff₀ hc, mul_comm] at this
  rw [Real.dist_eq]
  have := hack_qs_sub_one (x := x) (by rw [hm]; exact h1.le)
  rw [hm] at this
  linarith

/-- The QS kernel is even. -/
theorem hack_qs_neg (x : ℝ) : hacQS (-x) = hacQS x := by
  by_cases hx : x = 0
  · subst hx
    simp
  rw [hack_qs_eq hx, hack_qs_eq (neg_ne_zero.2 hx)]
  have e : 6 * Real.pi * -x / 5 = -(6 * Real.pi * x / 5) := by ring
  rw [e, Real.sin_neg, Real.cos_neg]
  have hm : 6 * Real.pi * x / 5 ≠ 0 := by have := Real.pi_pos; positivity
  field_simp
  ring

/-- The QS kernel decays like `x⁻²`: `|k(x)| ≤ 12/(1 + x²)`. -/
theorem hack_qs_abs_le (x : ℝ) : |hacQS x| ≤ 12 / (1 + x ^ 2) := by
  have hpi3 := Real.pi_gt_three
  have hx2 : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ hx2]
  set m := 6 * Real.pi * x / 5 with hmdef
  have hmx : x ^ 2 ≤ m ^ 2 := by
    rw [hmdef, div_pow, mul_pow, mul_pow]
    have : (36 : ℝ) * 9 / 25 ≤ 6 ^ 2 * Real.pi ^ 2 / 5 ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  by_cases hm : |m| ≤ 1
  · have h := hack_qs_sub_one hm
    have hk : |hacQS x| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (hacQS x) 1
      rw [abs_one] at this
      nlinarith [abs_nonneg m]
    have hx1 : x ^ 2 ≤ 1 := by
      have : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
      linarith
    nlinarith [abs_nonneg (hacQS x)]
  · rw [not_le] at hm
    have hx : x ≠ 0 := by
      rintro rfl
      simp [hmdef] at hm
      linarith
    have hm0 : m ≠ 0 := by rintro h; rw [h, abs_zero] at hm; linarith
    have hm2 : 0 < m ^ 2 := by positivity
    rw [hack_qs_eq hx]
    have hnum : |Real.sin m - m * Real.cos m| ≤ 2 * |m| := by
      calc |Real.sin m - m * Real.cos m| ≤ |Real.sin m| + |m| * |Real.cos m| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ 1 + |m| * 1 :=
            add_le_add (Real.abs_sin_le_one m)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one m) (abs_nonneg m))
        _ ≤ 2 * |m| := by linarith
    have hk : |3 * (Real.sin m - m * Real.cos m) / m ^ 3| ≤ 6 / m ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, div_le_div_iff₀ (by positivity) hm2]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), ← sq_abs m]
      calc 3 * |Real.sin m - m * Real.cos m| * |m| ^ 2 ≤ 3 * (2 * |m|) * |m| ^ 2 := by
            gcongr
        _ = 6 * |m| ^ 3 := by ring
    have hm1 : 1 ≤ m ^ 2 := by rw [← sq_abs]; nlinarith
    calc |3 * (Real.sin m - m * Real.cos m) / m ^ 3| * (1 + x ^ 2)
        ≤ 6 / m ^ 2 * (1 + x ^ 2) := mul_le_mul_of_nonneg_right hk hx2.le
      _ ≤ 6 / m ^ 2 * (2 * m ^ 2) := by
          gcongr
          linarith
      _ = 12 := by field_simp; ring

/-- `Σ_{i<N} 1/(1 + (i/Q)²) ≤ 4Q` for `Q ≥ 1` (telescoping against `1/(Q + i) − 1/(Q + i + 1)`). -/
theorem hack_sum_inv_one_add_sq {Q : ℝ} (hQ : 1 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2) ≤ 4 * Q := by
  have hQ0 : 0 < Q := by linarith
  have hterm : ∀ i : ℕ, 1 / (1 + ((i : ℝ) / Q) ^ 2) ≤
      4 * Q ^ 2 * (1 / (Q + i) - 1 / (Q + (i + 1 : ℕ))) := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have ha : 0 < Q + i := by linarith
    have hb : 0 < Q + (i + 1 : ℕ) := by push_cast; linarith
    have e : 1 / (Q + i) - 1 / (Q + (i + 1 : ℕ)) = 1 / ((Q + i) * (Q + i + 1)) := by
      push_cast
      field_simp
      ring
    rw [e]
    have e2 : 1 / (1 + ((i : ℝ) / Q) ^ 2) = Q ^ 2 / (Q ^ 2 + (i : ℝ) ^ 2) := by
      field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    rw [show 4 * Q ^ 2 * (1 / ((Q + i) * (Q + i + 1))) * (Q ^ 2 + (i : ℝ) ^ 2) =
      Q ^ 2 * (4 * (Q ^ 2 + (i : ℝ) ^ 2) / ((Q + i) * (Q + i + 1))) by ring]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg (Q - i)]
  calc ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2)
      ≤ ∑ i ∈ Finset.range N, 4 * Q ^ 2 * (1 / (Q + i) - 1 / (Q + (i + 1 : ℕ))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 4 * Q ^ 2 * (1 / (Q + (0 : ℕ)) - 1 / (Q + N)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i : ℕ => 1 / (Q + i))]
    _ ≤ 4 * Q := by
        have : 0 ≤ 1 / (Q + N) := by positivity
        rw [Nat.cast_zero, add_zero]
        have e : 4 * Q ^ 2 * (1 / Q) = 4 * Q := by field_simp
        nlinarith

/-- The QS kernel (6.6.9): even, `k(0) = 1`, `|k| ≤ 12`, `k → 1` at `0`, and
`Σ_{i<N} |k(i/Q)| ≤ 48 Q` for `Q ≥ 1`. -/
theorem hack_qs_props :
    (∀ x, hacQS (-x) = hacQS x) ∧ hacQS 0 = 1 ∧ (∀ x, |hacQS x| ≤ 48) ∧
      Tendsto hacQS (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacQS (i / Q)| ≤ 48 * Q := by
  refine ⟨hack_qs_neg, by simp [hacQS], fun x => ?_, hack_qs_tendsto, fun Q hQ N => ?_⟩
  · refine (hack_qs_abs_le x).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  · calc ∑ i ∈ Finset.range N, |hacQS (i / Q)|
        ≤ ∑ i ∈ Finset.range N, 12 * (1 / (1 + ((i : ℝ) / Q) ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            rw [mul_one_div]; exact hack_qs_abs_le _
      _ = 12 * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 12 * (4 * Q) := by gcongr; exact hack_sum_inv_one_add_sq hQ N
      _ = 48 * Q := by ring

/-- Hayashi, p. 410 ("`k(x) ≠ 0` for `|x| > 1` in the QS kernel"), in the sense the book uses:
the QS kernel does not vanish beyond `1`; e.g. `k(5/4) ≠ 0`. -/
theorem hack_qs_five_fourths : hacQS (5 / 4) ≠ 0 := by
  rw [hack_qs_eq (by norm_num)]
  have e : 6 * Real.pi * (5 / 4 : ℝ) / 5 = 3 * Real.pi / 2 := by ring
  rw [e]
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  rw [hs, hc]
  have := Real.pi_pos
  have : (3 * Real.pi / 2) ^ 3 ≠ 0 := by positivity
  field_simp
  norm_num

/-- Hayashi, p. 410, corrected: the literal claim "`k(x) ≠ 0` for `|x| > 1`" fails, since the
QS kernel has a zero `x* ∈ [10/9, 5/4]` (where `tan m = m`, `m = 6πx/5 ∈ [4π/3, 3π/2]`). -/
theorem hack_qs_zero_gt_one : ∃ x : ℝ, 1 < x ∧ x ≤ 5 / 4 ∧ hacQS x = 0 := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun m => Real.sin m - m * Real.cos m with hf
  have hcont : ContinuousOn f (Set.Icc (4 * Real.pi / 3) (3 * Real.pi / 2)) :=
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
  have hab : 4 * Real.pi / 3 ≤ 3 * Real.pi / 2 := by linarith
  have fa : 0 ≤ f (4 * Real.pi / 3) := by
    have hs : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_three]
    have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]
    simp only [hf, hs, hc]
    have h3 : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.pi_gt_three]
  have fb : f (3 * Real.pi / 2) ≤ 0 := by
    have hs : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hc : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [hf, hs, hc]
    norm_num
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := intermediate_value_Icc' hab hcont ⟨fb, fa⟩
  refine ⟨5 * m / (6 * Real.pi), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hx : 5 * m / (6 * Real.pi) ≠ 0 := by
      have : 0 < m := by nlinarith
      positivity
    rw [hack_qs_eq hx]
    have e : 6 * Real.pi * (5 * m / (6 * Real.pi)) / 5 = m := by field_simp
    rw [e]
    have : Real.sin m - m * Real.cos m = 0 := hm
    rw [this, mul_zero, zero_div]

/-! ### The estimators -/

/-- `Γ̂_j = 0` for `j ≥ n` (no products are available). -/
theorem hack_sampleAutocov_eq_zero {K : ℕ} (hs : ℕ → Fin K → ℝ) {n j : ℕ} (h : n ≤ j) :
    gm_sampleAutocov hs n j = 0 := by
  simp [gm_sampleAutocov, Finset.Ico_eq_empty_of_le h]

/-- A kernel estimator whose weights vanish beyond lag `q` only uses `Γ̂_1, …, Γ̂_q`. -/
theorem hack_hac_eq_of_support {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n q : ℕ)
    (hw : ∀ j, q < j → w j = 0) :
    gm_hac w hs n = gm_sampleAutocov hs n 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
      w j • (gm_sampleAutocov hs n j + (gm_sampleAutocov hs n j).transpose) := by
  unfold gm_hac
  congr 1
  have hz : ∀ j, (n ≤ j ∨ q < j) → w j • (gm_sampleAutocov hs n j +
      (gm_sampleAutocov hs n j).transpose) = 0 := by
    rintro j (h | h)
    · rw [hack_sampleAutocov_eq_zero hs h, Matrix.transpose_zero, add_zero, smul_zero]
    · rw [hw j h, zero_smul]
  rw [Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left n (q + 1))) ?_,
    Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right n (q + 1))) ?_]
  · intro j hj hj'
    simp only [Finset.mem_Ico, not_and, not_lt] at hj hj'
    exact hz j (Or.inr (by omega))
  · intro j hj hj'
    simp only [Finset.mem_Ico, not_and, not_lt] at hj hj'
    exact hz j (Or.inl (hj' hj.1))

/-- Hayashi, **(6.6.4)** (p. 408): with the truncated kernel and `q(n) = q`, the kernel
estimator is `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`. -/
theorem eq_6_6_4 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n q : ℕ) (hq : 0 < q) :
    hacEst hacTrunc q hs n = gm_sampleAutocov hs n 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
      (gm_sampleAutocov hs n j + (gm_sampleAutocov hs n j).transpose) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : ∀ j : ℕ, q < j → hacTrunc ((j : ℝ) / q) = 0 := by
    intro j hj
    have : (q : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 < (j : ℝ) / q := by rw [one_lt_div hq']; exact this
    simp only [hacTrunc, abs_of_pos (lt_trans one_pos h1), not_le.2 h1, ↓reduceIte]
  rw [hacEst, hack_hac_eq_of_support _ hs n q hw]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : (j : ℝ) ≤ q := by exact_mod_cast (by simp at hj; omega : j ≤ q)
  have h1 : |(j : ℝ) / q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hq']; exact hj'
  simp only [hacTrunc, h1, ↓reduceIte, one_smul]

/-- Hansen, **(14.49)** (p. 484): `Ω̂_M = Σ_{ℓ=−M}^{M} Γ̂(ℓ)` is the truncated-kernel estimator
with `q = M` (Hansen's `Γ̂(ℓ) = Γ̂_ℓ'` in Hayashi's orientation; the symmetric sum is the
same). -/
theorem eq_14_49 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n M : ℕ) (hM : 0 < M) :
    hacEst hacTrunc M hs n = gm_sampleAutocov hs n 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
      ((gm_sampleAutocov hs n l).transpose + gm_sampleAutocov hs n l) := by
  rw [eq_6_6_4 hs n M hM]
  simp only [add_comm (gm_sampleAutocov hs n _)]

/-- Hayashi, **(6.6.8)** (p. 409): the Newey–West estimator with `q(n) = 3` uses
autocovariances up to two lags: `Ŝ = Γ̂₀ + (2/3)(Γ̂₁ + Γ̂₁') + (1/3)(Γ̂₂ + Γ̂₂')`. -/
theorem eq_6_6_8 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    hacEst hacBartlett 3 hs n = gm_sampleAutocov hs n 0 +
      (2 / 3 : ℝ) • (gm_sampleAutocov hs n 1 + (gm_sampleAutocov hs n 1).transpose) +
      (1 / 3 : ℝ) • (gm_sampleAutocov hs n 2 + (gm_sampleAutocov hs n 2).transpose) := by
  have hw : ∀ j : ℕ, 2 < j → hacBartlett ((j : ℕ) / ((3 : ℕ) : ℝ)) = 0 := by
    intro j hj
    have : (3 : ℝ) ≤ j := by exact_mod_cast hj
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg (by positivity)]
    split_ifs with h
    · have : (j : ℝ) / ((3 : ℕ) : ℝ) = 1 :=
        le_antisymm h (by rw [le_div_iff₀ (by norm_num)]; push_cast; linarith)
      rw [this, sub_self]
    · rfl
  have := hack_hac_eq_of_support (fun j : ℕ => hacBartlett ((j : ℝ) / ((3 : ℕ) : ℝ))) hs n 2 hw
  rw [hacEst, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, this]
  rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by norm_num), add_assoc]
  congr 3 <;> norm_num [hacBartlett, gm_bartlett]

/-- Hansen, **(14.50)** (p. 484): the Newey–West weights `1 − |ℓ|/(M + 1)`, `|ℓ| ≤ M`, are the
Bartlett kernel at bandwidth `q = M + 1`, which vanishes for `|ℓ| ≥ M + 1`; so
`Ω̂_nw = Σ_{ℓ=−M}^{M} (1 − |ℓ|/(M+1)) Γ̂(ℓ)` is `hacEst hacBartlett (M + 1)`. -/
theorem eq_14_50 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n M : ℕ) :
    hacEst hacBartlett (M + 1 : ℕ) hs n = gm_sampleAutocov hs n 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
      (1 - (l : ℝ) / (M + 1)) • (gm_sampleAutocov hs n l + (gm_sampleAutocov hs n l).transpose) :=
  by
  have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hw : ∀ j : ℕ, M < j → hacBartlett ((j : ℝ) / ((M + 1 : ℕ) : ℝ)) = 0 := by
    intro j hj
    have : ((M + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg (by positivity)]
    split_ifs with h
    · have : (j : ℝ) / ((M + 1 : ℕ) : ℝ) = 1 :=
        le_antisymm h (by rw [le_div_iff₀ hM]; linarith)
      rw [this, sub_self]
    · rfl
  rw [hacEst, hack_hac_eq_of_support _ hs n M hw]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : (l : ℝ) ≤ M + 1 := by exact_mod_cast (by simp at hl; omega : l ≤ M + 1)
  congr 1
  unfold hacBartlett gm_bartlett
  push_cast
  have h' : (l : ℝ) / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 hl'
  rw [abs_of_nonneg (by positivity)]
  simp only [h', ↓reduceIte]

/-- `Σ_{j ∈ (−n, n)} f j = f 0 + Σ_{i=1}^{n−1} (f i + f (−i))` over the integers. -/
theorem hack_sum_Ioo_int {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, f j = f 0 + ∑ i ∈ Finset.Ico 1 n, (f i + f (-(i : ℤ))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} by decide]
    simp
  | succ n hn ih =>
    have hset : Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (n : ℤ) (insert (-(n : ℤ)) (Finset.Ioo (-(n : ℤ)) n)) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      push_cast
      omega
    have h1 : (n : ℤ) ∉ insert (-(n : ℤ)) (Finset.Ioo (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h2 : -(n : ℤ) ∉ Finset.Ioo (-(n : ℤ)) n := by
      simp only [Finset.mem_Ioo]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Ico_succ_top hn]
    abel

/-- `Γ̂_j` for `j ∈ ℤ`, with `Γ̂_{−j} = Γ̂_j'` (Hayashi, p. 408, "recall: `Γ̂_{−j} = Γ̂_j'`"). -/
noncomputable def hacGammaInt {K : ℕ} (hs : ℕ → Fin K → ℝ) (n : ℕ) (j : ℤ) :
    Matrix (Fin K) (Fin K) ℝ :=
  if 0 ≤ j then gm_sampleAutocov hs n j.toNat else (gm_sampleAutocov hs n (-j).toNat).transpose

/-- Hayashi, **(6.6.5)** (p. 408): for an even kernel with `k(0) = 1`, the kernel estimator is
the two-sided weighted sum `Ŝ = Σ_{j=−n+1}^{n−1} k(j/q(n)) Γ̂_j`. -/
theorem eq_6_6_5 {K : ℕ} {k : ℝ → ℝ} (hk : ∀ x, k (-x) = k x) (hk0 : k 0 = 1) (q : ℝ)
    (hs : ℕ → Fin K → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hacEst k q hs n = ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, k (j / q) • hacGammaInt hs n j := by
  rw [hack_sum_Ioo_int _ n hn, hacEst, gm_hac]
  simp only [hacGammaInt, Int.cast_zero, zero_div, hk0, one_smul, le_refl, ↓reduceIte,
    Int.toNat_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have hneg : ¬ (0 ≤ -(i : ℤ)) := by omega
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hneg, neg_neg, Int.cast_neg,
    Int.cast_natCast, neg_div, hk, smul_add]

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Newey–West estimator is positive semidefinite (Hayashi §6.6, p. 409; Hansen §14.35,
p. 484)

Newey and West (1987): the kernel estimator with the Bartlett kernel is positive semidefinite
in every sample (Hayashi p. 409; Hansen p. 484, "`Ω̂_nw ≥ 0`"); the truncated-kernel estimator
need not be (Hayashi p. 409; Hansen's example `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))`, p. 484).

* `nw_double_sum_lag`: `Σ_{t,s<n} f(t,s) = Σ_t f(t,t) + Σ_{j=1}^{n−1} Σ_{t=j}^{n−1}
  (f(t, t−j) + f(t−j, t))`.
* `nw_window_count`: two indices `t, s` lie together in exactly `q − |t − s|` (truncated at `0`)
  of the length-`q` windows `{k − q + 1, …, k}`.
* `nw_quad_window`: `q Σ_t y_t² + 2 Σ_{j≥1} (q − j)₊ Σ_t y_t y_{t−j} = Σ_k (Σ_{t ∈ window k} y_t)²`.
* `nw_quad_hac`: the quadratic form of a kernel estimator,
  `x'Ŝx = n⁻¹ [Σ_t y_t² + 2 Σ_{j≥1} w_j Σ_{t≥j} y_t y_{t−j}]` with `y_t = x'ĝ_t`.
* `nw_quad_repr` (the Newey–West representation): with the Bartlett kernel and an integer
  bandwidth `q ≥ 1`, `x'Ŝx = (nq)⁻¹ Σ_k (Σ_{t ∈ window k} x'ĝ_t)²`, and `nw_posSemidef`:
  `Ŝ` is positive semidefinite (Hansen's `Ω̂_nw` is the case `q = M + 1`, `nw_posSemidef_hansen`).
* `nw_trunc_not_posSemidef`: for `n = 3`, `ĝ_t = (−1)^t` and `q = 1` the truncated-kernel
  estimator is `−1/3`; `nw_hansen_omega_one`: Hansen's `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))`, negative iff
  `ρ̂(1) < −1/2` (for `γ̂(0) > 0`).

**Departure.** The bandwidth `q` is a positive integer (as in Hansen, `q = M + 1`, and Hayashi's
example `q(n) = 3`).
-/

namespace Econometrics.ErgodicStationary

open Matrix Miao.StructuralEstimation

/-- Regrouping a double sum by lags: `Σ_{t,s<n} f(t,s) = Σ_t f(t,t) +
Σ_{j=1}^{n−1} Σ_{t=j}^{n−1} (f(t, t−j) + f(t−j, t))`. -/
theorem nw_double_sum_lag (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s = ∑ t ∈ Finset.range n, f t t +
      ∑ j ∈ Finset.Ico 1 n, ∑ t ∈ Finset.Ico j n, (f t (t - j) + f (t - j) t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrefl : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Ico 1 (n + 1), g (n - j) =
        ∑ s ∈ Finset.range n, g s := by
      intro g
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega,
        ← Finset.sum_range_reflect g n]
      exact Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        congr 1
        omega
    have hsplit : ∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), f t s =
        ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s + ∑ t ∈ Finset.range n, f t n +
          ∑ s ∈ Finset.range n, f n s + f n n := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      ring
    have hinner : ∀ j ∈ Finset.Ico 1 (n + 1), ∑ t ∈ Finset.Ico j (n + 1),
        (f t (t - j) + f (t - j) t) = ∑ t ∈ Finset.Ico j n, (f t (t - j) + f (t - j) t) +
          (f n (n - j) + f (n - j) n) := by
      intro j hj
      exact Finset.sum_Ico_succ_top (by simp at hj; omega) _
    have hlast : ∑ t ∈ Finset.Ico n n, (f t (t - n) + f (t - n) t) = 0 := by simp
    rw [hsplit, ih, Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hrefl (f n), hrefl (fun s => f s n), Finset.sum_range_succ (fun t => f t t)]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · rw [Finset.sum_Ico_succ_top hpos (fun j => ∑ t ∈ Finset.Ico j n,
        (f t (t - j) + f (t - j) t))]
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      ring

/-- Two indices `t, s < n` lie together in `q − |t − s|` (truncated at `0`) of the windows
`{k − q + 1, …, k}`, `k < n + q`. -/
theorem nw_window_count (n q t s : ℕ) (hs : s < n) :
    ∑ k ∈ Finset.range (n + q), ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) *
      (if s ≤ k ∧ k < s + q then 1 else 0)) =
      ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) := by
  have e : ∀ k, ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) *
      (if s ≤ k ∧ k < s + q then 1 else 0)) =
      if (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q) then 1 else 0 := by
    intro k
    split_ifs <;> simp_all
  simp_rw [e]
  rw [Finset.sum_boole]
  congr 1
  split_ifs with hst
  · have hset : Finset.filter (fun k => (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q))
        (Finset.range (n + q)) = Finset.Ico t (s + q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega
  · have hset : Finset.filter (fun k => (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q))
        (Finset.range (n + q)) = Finset.Ico s (t + q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega

/-- The Newey–West window identity:
`Σ_{k<n+q} (Σ_{t<n, t ≤ k < t+q} y_t)² = q Σ_t y_t² + 2 Σ_{j=1}^{n−1} (q − j)₊ Σ_{t=j}^{n−1}
y_t y_{t−j}`. -/
theorem nw_quad_window (y : ℕ → ℝ) (n q : ℕ) :
    ∑ k ∈ Finset.range (n + q),
      (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then y t else 0) ^ 2 =
      q * ∑ t ∈ Finset.range n, y t ^ 2 + 2 * ∑ j ∈ Finset.Ico 1 n,
        ((q - j : ℕ) : ℝ) * ∑ t ∈ Finset.Ico j n, y t * y (t - j) := by
  have e1 : ∀ k, (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then y t else 0) ^ 2 =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n,
        ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) * (if s ≤ k ∧ k < s + q then 1 else 0)) *
          (y t * y s) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ t ∈ Finset.range n, ∑ k ∈ Finset.range (n + q), ∑ s ∈ Finset.range n,
      ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) * (if s ≤ k ∧ k < s + q then 1 else 0)) *
        (y t * y s) = ∑ s ∈ Finset.range n,
          ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) * (y t * y s) := by
    intro t _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.sum_mul, nw_window_count n q t s (Finset.mem_range.1 hs)]
  rw [Finset.sum_congr rfl e2, nw_double_sum_lag (fun t s =>
    ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) * (y t * y s)) n]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 := (Finset.mem_Ico.1 hj).1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hjt := (Finset.mem_Ico.1 ht).1
    have h1 : t - j ≤ t := Nat.sub_le t j
    have h2 : ¬ t ≤ t - j := by omega
    simp only [h1, h2, ↓reduceIte, show t - (t - j) = j by omega]
    ring

/-- `x'(ab')x = (x'a)(b'x)`. -/
theorem nw_quad_vecMulVec {K : ℕ} (x a b : Fin K → ℝ) :
    x ⬝ᵥ (vecMulVec a b *ᵥ x) = (x ⬝ᵥ a) * (b ⬝ᵥ x) := by
  rw [dotProduct, dotProduct, dotProduct, Finset.sum_mul_sum]
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `x'Γ̂_j x = n⁻¹ Σ_{t=j}^{n−1} (x'ĝ_t)(x'ĝ_{t−j})`. -/
theorem nw_quad_sampleAutocov {K : ℕ} (hs : ℕ → Fin K → ℝ) (n j : ℕ) (x : Fin K → ℝ) :
    x ⬝ᵥ (gm_sampleAutocov hs n j *ᵥ x) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)) := by
  rw [gm_sampleAutocov, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [nw_quad_vecMulVec, dotProduct_comm (hs (t - j))]

/-- `x'A'x = x'Ax`. -/
theorem nw_quad_transpose {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The quadratic form of a kernel estimator: with `y_t = x'ĝ_t`,
`x'Ŝx = n⁻¹ [Σ_t y_t² + 2 Σ_{j=1}^{n−1} w_j Σ_{t=j}^{n−1} y_t y_{t−j}]`. -/
theorem nw_quad_hac {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) (x : Fin K → ℝ) :
    x ⬝ᵥ (gm_hac w hs n *ᵥ x) = (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, (x ⬝ᵥ hs t) ^ 2 +
      2 * ∑ j ∈ Finset.Ico 1 n, w j * ∑ t ∈ Finset.Ico j n, (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j))) := by
  rw [gm_hac, add_mulVec, dotProduct_add, nw_quad_sampleAutocov, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, nw_quad_transpose,
    nw_quad_sampleAutocov, smul_eq_mul, Nat.sub_zero]
  have e : ∀ j ∈ Finset.Ico 1 n, w j * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)) + (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j))) = (n : ℝ)⁻¹ * (2 * (w j * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)))) := fun j _ => by ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.mul_sum, Finset.range_eq_Ico, ← mul_add]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

/-- With an integer bandwidth `q ≥ 1`, `q · k_Bartlett(j/q) = (q − j)₊`. -/
theorem nw_bartlett_mul (q j : ℕ) (hq : 0 < q) :
    (q : ℝ) * hacBartlett ((j : ℝ) / q) = ((q - j : ℕ) : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold hacBartlett gm_bartlett
  rw [abs_of_nonneg (by positivity)]
  split_ifs with h
  · have hjq : j ≤ q := by
      have : (j : ℝ) ≤ q := by rwa [div_le_one hq'] at h
      exact_mod_cast this
    rw [Nat.cast_sub hjq]
    field_simp
  · have hjq : q < j := by
      have : (q : ℝ) < j := by rw [not_le, one_lt_div hq'] at h; exact h
      exact_mod_cast this
    rw [Nat.sub_eq_zero_of_le hjq.le]
    simp

/-- The Newey–West representation (Newey and West 1987; Hayashi p. 409): with the Bartlett
kernel and an integer bandwidth `q ≥ 1`,
`x'Ŝx = (nq)⁻¹ Σ_{k<n+q} (Σ_{t<n, t ≤ k < t+q} x'ĝ_t)²`. -/
theorem nw_quad_repr {K : ℕ} (q : ℕ) (hq : 0 < q) (hs : ℕ → Fin K → ℝ) (n : ℕ)
    (x : Fin K → ℝ) :
    x ⬝ᵥ (hacEst hacBartlett q hs n *ᵥ x) = ((n : ℝ) * q)⁻¹ * ∑ k ∈ Finset.range (n + q),
      (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then x ⬝ᵥ hs t else 0) ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hacEst, nw_quad_hac, nw_quad_window (fun t => x ⬝ᵥ hs t) n q, mul_inv, mul_assoc]
  congr 1
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq', one_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← nw_bartlett_mul q j hq]
  field_simp

/-- **Newey and West (1987)** (Hayashi p. 409; Hansen p. 484): the Bartlett-kernel estimator
`Ŝ = Σ_{|j|<n} k(j/q) Γ̂_j` is positive semidefinite in every sample (integer `q ≥ 1`). -/
theorem nw_posSemidef {K : ℕ} (q : ℕ) (hq : 0 < q) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    (hacEst hacBartlett q hs n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact gm_hac_isSymm _ _ _
  · rw [star_trivial, nw_quad_repr q hq hs n x]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- Hansen, p. 484 (`Ω̂_nw ≥ 0`): the Newey–West estimator (14.50) with lag truncation `M` is
positive semidefinite. -/
theorem nw_posSemidef_hansen {K : ℕ} (M : ℕ) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    (hacEst hacBartlett (M + 1 : ℕ) hs n).PosSemidef :=
  nw_posSemidef (M + 1) (Nat.succ_pos M) hs n

/-- Hayashi, p. 409 ("this truncated kernel-based `Ŝ` is not guaranteed to be positive
semidefinite"): for `n = 3` observations `ĝ_t = (−1)^t` and `q = 1`,
`Ŝ = Γ̂₀ + 2Γ̂₁ = 1 − 4/3 = −1/3`, so `Ŝ` is not positive semidefinite. -/
theorem nw_trunc_not_posSemidef :
    hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 0 0 = -1 / 3 ∧
      ¬ (hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3).PosSemidef := by
  have hval : hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 0 0 = -1 / 3 := by
    have h := eq_6_6_4 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 1 one_pos
    rw [Nat.cast_one] at h
    rw [h]
    simp only [gm_sampleAutocov, Matrix.add_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton,
      show Finset.Ico 0 3 = {0, 1, 2} by decide, show Finset.Ico 1 3 = {1, 2} by decide]
    norm_num
  refine ⟨hval, fun h => ?_⟩
  have := h.diag_nonneg (i := 0)
  rw [hval] at this
  norm_num at this

/-- Hansen, p. 484: for scalar `u_t` and `M = 1`, `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))` with
`ρ̂(1) = γ̂(1)/γ̂(0)`, which is negative exactly when `ρ̂(1) < −1/2` (for `γ̂(0) > 0`). -/
theorem nw_hansen_omega_one (hs : ℕ → Fin 1 → ℝ) (n : ℕ)
    (h0 : 0 < gm_sampleAutocov hs n 0 0 0) :
    hacEst hacTrunc 1 hs n 0 0 = gm_sampleAutocov hs n 0 0 0 *
        (1 + 2 * (gm_sampleAutocov hs n 1 0 0 / gm_sampleAutocov hs n 0 0 0)) ∧
      (hacEst hacTrunc 1 hs n 0 0 < 0 ↔
        gm_sampleAutocov hs n 1 0 0 / gm_sampleAutocov hs n 0 0 0 < -1 / 2) := by
  have h := eq_6_6_4 hs n 1 one_pos
  rw [Nat.cast_one] at h
  have hval : hacEst hacTrunc 1 hs n 0 0 = gm_sampleAutocov hs n 0 0 0 +
      2 * gm_sampleAutocov hs n 1 0 0 := by
    rw [h, show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton]
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    ring
  have hne := h0.ne'
  refine ⟨by rw [hval]; field_simp, ?_⟩
  rw [hval, div_lt_iff₀ h0]
  constructor <;> intro hh <;> linarith

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample autocovariances with estimated residuals (Hayashi §6.6, p. 408; Hansen §§14.34–14.35,
pp. 483–484)

Hayashi estimates `Γ_j = E(g_t g_{t−j}')` by `Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}'` (6.6.3),
where `ĝ_t = x_t ε̂_t` and `ε̂_t = y_t − z_t'δ̂`, so that `ĝ_t = g_t − x_t z_t'(δ̂ − δ)`. He
states consistency "under some suitable fourth-moment condition (which we will not bother to
state)" and omits the proof as "very similar to the proof of Proposition 3.4". Here the
setting is: an ergodic stationary process `X_t` (all the data), measurable `g(X_t) ∈ ℝ^K` and
`A(X_t) ∈ ℝ^{K×L}`, and estimation errors `θ̂_n →p 0` in `ℝ^L`; the feasible series is
`ĝ_t = g(X_t) − A(X_t) θ̂_n` (Hayashi: `A = x z'`, `θ̂ = δ̂ − δ`; Hansen: `A = X X'`,
`θ̂ = α̂ − α`). The fourth-moment condition is made explicit as `E g_a(X_0)² < ∞` and
`E A_{ac}(X_0)² < ∞` (for Hayashi `E(x_{ta} z_{tc})² < ∞`).

* `sa_resid_bound` (deterministic): `|Γ̂_j(ĝ) − Γ̂_j(g)|_{ab} ≤ (T + T²) R_n` uniformly in `j`,
  where `T = Σ_c |θ̂_c|` and `R_n = (1/n) Σ_t (r_t² + G_t²)` (`r_t`, `G_t` the entrywise `ℓ¹`
  norms of `A(X_t)` and `g(X_t)`): the `o_p` argument.
* `sa_infeasible_ae`: with the true `g_t`, `Γ̂_j → Γ_j` almost surely (ergodic theorem).
* `eq_6_6_3_consistent`: Hayashi's claim (p. 408): `Γ̂_j →p Γ_j` for each fixed `j`.
* `eq_6_6_4_consistent` (Hayashi p. 408, "clearly S can be consistently estimated by (6.6.4)")
  and `eq_14_49_consistent` (Hansen p. 484: `Ω̂_M →p Ω_M` for fixed `M`).
* `theorem_14_33` (Hansen p. 483), corrected (`docs/corrections.md`): the robust middle matrix
  `Σ̂ = (1/n) Σ X_t X_t' ê_t² →p E(X_t X_t' e_t²)` and `V̂ = Q̂⁻¹ Σ̂ Q̂⁻¹ →p Q⁻¹ Σ Q⁻¹` for any
  consistent `α̂`; this is the asymptotic variance `V` of Theorem 14.30 (MDS errors), not of
  Theorem 14.32 (misspecified, mixing), which the book cites.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### Deterministic bounds -/

/-- The entries of `Γ̂_j`: `Γ̂_j(a, b) = n⁻¹ Σ_{t=j}^{n−1} ĝ_{t,a} ĝ_{t−j,b}`. -/
theorem sa_apply {K : ℕ} (hs : ℕ → Fin K → ℝ) (n j : ℕ) (a b : Fin K) :
    gm_sampleAutocov hs n j a b = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, hs t a * hs (t - j) b := by
  simp [gm_sampleAutocov, Matrix.sum_apply, vecMulVec_apply]

/-- The `ℓ¹` norm `Σ_c |θ_c|` of a vector. -/
noncomputable def saL1 {L : ℕ} (θ : Fin L → ℝ) : ℝ := ∑ c, |θ c|

/-- The entrywise `ℓ¹` norm `Σ_{a,c} |M_{ac}|` of a matrix. -/
noncomputable def saMatL1 {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) : ℝ := ∑ a, ∑ c, |M a c|

theorem sa_saL1_nonneg {L : ℕ} (θ : Fin L → ℝ) : 0 ≤ saL1 θ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sa_saMatL1_nonneg {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) : 0 ≤ saMatL1 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sa_abs_le_saL1 {L : ℕ} (θ : Fin L → ℝ) (c : Fin L) : |θ c| ≤ saL1 θ :=
  Finset.single_le_sum (f := fun c => |θ c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

/-- `|(Mθ)_a| ≤ (Σ_{a,c} |M_{ac}|)(Σ_c |θ_c|)`. -/
theorem sa_abs_mulVec_le {K L : ℕ} (M : Matrix (Fin K) (Fin L) ℝ) (θ : Fin L → ℝ) (a : Fin K) :
    |(M *ᵥ θ) a| ≤ saMatL1 M * saL1 θ := by
  have hM : ∀ c, |M a c| ≤ saMatL1 M := fun c =>
    (Finset.single_le_sum (f := fun c => |M a c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)).trans (Finset.single_le_sum (f := fun a => ∑ c, |M a c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  calc |(M *ᵥ θ) a| = |∑ c, M a c * θ c| := rfl
    _ ≤ ∑ c, |M a c * θ c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, saMatL1 M * |θ c| := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM c) (abs_nonneg _)
    _ = saMatL1 M * saL1 θ := by rw [← Finset.mul_sum]; rfl

/-- The product bound behind the `o_p` argument:
`|(g₁ − e₁)(g₂ − e₂) − g₁g₂| ≤ ((T + T²)/2)((r₁² + G₁²) + (r₂² + G₂²))` when `|gᵢ| ≤ Gᵢ` and
`|eᵢ| ≤ rᵢ T`. -/
theorem sa_prod_bound {g₁ g₂ e₁ e₂ G₁ G₂ r₁ r₂ T : ℝ} (hT : 0 ≤ T) (hr₁ : 0 ≤ r₁)
    (hg₁ : |g₁| ≤ G₁) (hg₂ : |g₂| ≤ G₂) (he₁ : |e₁| ≤ r₁ * T)
    (he₂ : |e₂| ≤ r₂ * T) :
    |(g₁ - e₁) * (g₂ - e₂) - g₁ * g₂| ≤
      (T + T ^ 2) / 2 * ((r₁ ^ 2 + G₁ ^ 2) + (r₂ ^ 2 + G₂ ^ 2)) := by
  have hG₁ : 0 ≤ G₁ := (abs_nonneg _).trans hg₁
  have hG₂ : 0 ≤ G₂ := (abs_nonneg _).trans hg₂
  have e : (g₁ - e₁) * (g₂ - e₂) - g₁ * g₂ = -(e₁ * g₂) - g₁ * e₂ + e₁ * e₂ := by ring
  rw [e]
  have h1 : |-(e₁ * g₂) - g₁ * e₂ + e₁ * e₂| ≤ |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| := by
    calc |-(e₁ * g₂) - g₁ * e₂ + e₁ * e₂| ≤ |-(e₁ * g₂) - g₁ * e₂| + |e₁ * e₂| := abs_add_le _ _
      _ ≤ |e₁ * g₂| + |g₁ * e₂| + |e₁ * e₂| := by
          gcongr
          rw [← abs_neg (e₁ * g₂)]
          exact abs_sub _ _
      _ = |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| := by rw [abs_mul, abs_mul, abs_mul]
  have h2 : |e₁| * |g₂| + |g₁| * |e₂| + |e₁| * |e₂| ≤
      r₁ * T * G₂ + G₁ * (r₂ * T) + r₁ * T * (r₂ * T) := by
    gcongr
  refine h1.trans (h2.trans ?_)
  nlinarith [mul_nonneg hT (sq_nonneg (r₁ - G₂)), mul_nonneg hT (sq_nonneg (G₁ - r₂)),
    mul_nonneg (sq_nonneg T) (sq_nonneg (r₁ - r₂)), mul_nonneg (sq_nonneg T) (sq_nonneg G₁),
    mul_nonneg (sq_nonneg T) (sq_nonneg G₂)]

/-- `Σ_{t=j}^{n−1} f(t − j) ≤ Σ_{t<n} f(t)` for `f ≥ 0`. -/
theorem sa_sum_shift_le (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (n j : ℕ) :
    ∑ t ∈ Finset.Ico j n, f (t - j) ≤ ∑ t ∈ Finset.range n, f t := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n j))
    fun t _ _ => hf t

/-- `Σ_{t=j}^{n−1} f(t) ≤ Σ_{t<n} f(t)` for `f ≥ 0`. -/
theorem sa_sum_Ico_le (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (n j : ℕ) :
    ∑ t ∈ Finset.Ico j n, f t ≤ ∑ t ∈ Finset.range n, f t := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hf t
  rw [Finset.mem_Ico] at ht
  exact Finset.mem_range.2 ht.2

/-- The `o_p` argument for estimated residuals, deterministic part: for `ĝ_t = g_t − A_t θ`,
`|Γ̂_j(ĝ)_{ab} − Γ̂_j(g)_{ab}| ≤ (T + T²) n⁻¹ Σ_{t<n} (r_t² + G_t²)` with `T = Σ_c |θ_c|`,
uniformly in the lag `j`. -/
theorem sa_resid_bound {K L : ℕ} (gs : ℕ → Fin K → ℝ) (As : ℕ → Matrix (Fin K) (Fin L) ℝ)
    (θ : Fin L → ℝ) (n j : ℕ) (a b : Fin K) :
    |gm_sampleAutocov (fun t => gs t - As t *ᵥ θ) n j a b - gm_sampleAutocov gs n j a b| ≤
      (saL1 θ + saL1 θ ^ 2) * ((n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, (saMatL1 (As t) ^ 2 + saL1 (gs t) ^ 2)) := by
  set h : ℕ → ℝ := fun t => saMatL1 (As t) ^ 2 + saL1 (gs t) ^ 2 with hh
  have hh0 : ∀ t, 0 ≤ h t := fun t => by positivity
  have hT := sa_saL1_nonneg θ
  rw [sa_apply, sa_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  have hterm : ∀ t ∈ Finset.Ico j n, |(gs t - As t *ᵥ θ) a * (gs (t - j) - As (t - j) *ᵥ θ) b -
      gs t a * gs (t - j) b| ≤ (saL1 θ + saL1 θ ^ 2) / 2 * (h t + h (t - j)) := by
    intro t _
    simp only [Pi.sub_apply]
    exact sa_prod_bound hT (sa_saMatL1_nonneg _) (sa_abs_le_saL1 _ a)
      (sa_abs_le_saL1 _ b) (sa_abs_mulVec_le _ _ a) (sa_abs_mulVec_le _ _ b)
  have hsum : |∑ t ∈ Finset.Ico j n, ((gs t - As t *ᵥ θ) a * (gs (t - j) - As (t - j) *ᵥ θ) b -
      gs t a * gs (t - j) b)| ≤ (saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := sa_sum_Ico_le h hh0 n j
    have h2 := sa_sum_shift_le h hh0 n j
    have hc : 0 ≤ (saL1 θ + saL1 θ ^ 2) / 2 := by positivity
    calc (saL1 θ + saL1 θ ^ 2) / 2 * (∑ t ∈ Finset.Ico j n, h t + ∑ t ∈ Finset.Ico j n, h (t - j))
        ≤ (saL1 θ + saL1 θ ^ 2) / 2 * (∑ t ∈ Finset.range n, h t + ∑ t ∈ Finset.range n, h t) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
      _ = (saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t := by ring
  calc (n : ℝ)⁻¹ * |∑ t ∈ Finset.Ico j n, ((gs t - As t *ᵥ θ) a *
        (gs (t - j) - As (t - j) *ᵥ θ) b - gs t a * gs (t - j) b)|
      ≤ (n : ℝ)⁻¹ * ((saL1 θ + saL1 θ ^ 2) * ∑ t ∈ Finset.range n, h t) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (saL1 θ + saL1 θ ^ 2) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, h t) := by ring

/-! ### Probabilistic helpers -/

/-- A sequence converging in probability to a constant is `O_p(1)`. -/
theorem sa_isOpOne_of_tendsto {P : Measure Ω} {Z : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P Z atTop (fun _ => c)) : IsOpOne P Z := by
  intro ε hε
  refine ⟨|c| + 1, ?_⟩
  have h1 := (tendsto_order.1 (h 1 one_pos)).2 ε hε
  filter_upwards [h1] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn.le
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  rw [edist_dist, Real.dist_eq, ENNReal.one_le_ofReal]
  have := abs_sub_abs_le_abs_sub (Z n ω) c
  linarith

/-- `θ →p 0` coordinatewise gives `Σ_c |θ_c| →p 0`. -/
theorem sa_saL1_tendsto {P : Measure Ω} {L : ℕ} {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    TendstoInMeasure P (fun n ω => saL1 (θ n ω)) atTop 0 := by
  have habs : ∀ c, TendstoInMeasure P (fun n ω => |θ n ω c|) atTop 0 := fun c ε hε => by
    simpa [Real.dist_eq, abs_abs] using hθ c ε hε
  have key : ∀ s : Finset (Fin L),
      TendstoInMeasure P (fun n ω => ∑ c ∈ s, |θ n ω c|) atTop 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ε hε
      simp only [Finset.sum_empty, Pi.zero_apply]
      simp [not_le.2 hε]
    | insert c s hc ih =>
      simp only [Finset.sum_insert hc]
      exact stochorder_isop_add (habs c) ih
  exact key Finset.univ

/-- `T →p 0` gives `T + T² →p 0`. -/
theorem sa_add_sq_tendsto {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : TendstoInMeasure P T atTop 0) :
    TendstoInMeasure P (fun n ω => T n ω + T n ω ^ 2) atTop 0 := by
  have h2 := stochorder_isop_mul hT hT
  simp only [← sq] at h2
  exact stochorder_isop_add hT h2

/-- `L²` entries give an integrable `(Σ_{a,c}|M_{ac}|)²`. -/
theorem sa_integrable_saMatL1_sq {P : Measure Ω} {K L : ℕ} {M : Ω → Matrix (Fin K) (Fin L) ℝ}
    (hM : ∀ a c, MemLp (fun ω => M ω a c) 2 P) :
    Integrable (fun ω => saMatL1 (M ω) ^ 2) P := by
  have h : MemLp (fun ω => saMatL1 (M ω)) 2 P := by
    unfold saMatL1
    refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun c _ => ?_
    simpa [Real.norm_eq_abs] using (hM a c).norm
  exact h.integrable_sq

/-- `L²` coordinates give an integrable `(Σ_a |v_a|)²`. -/
theorem sa_integrable_saL1_sq {P : Measure Ω} {K : ℕ} {v : Ω → Fin K → ℝ}
    (hv : ∀ a, MemLp (fun ω => v ω a) 2 P) : Integrable (fun ω => saL1 (v ω) ^ 2) P := by
  have h : MemLp (fun ω => saL1 (v ω)) 2 P := by
    unfold saL1
    refine memLp_finsetSum _ fun a _ => ?_
    simpa [Real.norm_eq_abs] using (hv a).norm
  exact h.integrable_sq

/-! ### Consistency for a fixed lag -/

/-- With the true series, `Γ̂_j(a, b) = n⁻¹ Σ_{t=j}^{n−1} g_a(X_t) g_b(X_{t−j}) → Γ_j(a, b) =
E[g_a(X_j) g_b(X_0)]` almost surely (the ergodic theorem; Hayashi p. 408: "if we had the true
value `g_t` … `Γ̂_j` would be consistent"). -/
theorem sa_infeasible_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P) (j : ℕ) (a b : Fin K) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop
      (𝓝 (gm_autocov P X g j a b)) := by
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hLj : MemLp (fun ω => g (X j ω) a) 2 P :=
    ((stat_identDistrib hX hst j).comp (hga a)).memLp_iff.2 (hL a)
  have hφ : Measurable fun x : ℕ → E => g (x j) a * g (x 0) b :=
    ((hga a).comp (measurable_pi_apply j)).mul ((hga b).comp (measurable_pi_apply 0))
  have h := ergthm_path hX hst herg hφ (hLj.integrable_mul (hL b))
  filter_upwards [h] with ω hω
  simp only [tshift_apply, procPath_apply, add_zero] at hω
  have ht := ergthm_tendsto_trunc hω j
  refine ht.congr fun n => ?_
  rw [sa_apply, Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Nat.add_sub_cancel_left, add_comm j s]

/-- The infeasible sample autocovariance entries are measurable. -/
theorem sa_measurable_sampleAutocov {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) {K : ℕ}
    {g : E → Fin K → ℝ} (hg : Measurable g) (n j : ℕ) (a b : Fin K) :
    Measurable fun ω => gm_sampleAutocov (fun t => g (X t ω)) n j a b := by
  simp only [sa_apply]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => ?_)
  exact ((measurable_pi_iff.1 hg a).comp (hX t)).mul ((measurable_pi_iff.1 hg b).comp (hX _))

/-- The feasible series `ĝ_t = g(X_t) − A(X_t) θ̂_n` (Hayashi p. 408: `ĝ_t = x_t ε̂_t` with
`ε̂_t = y_t − z_t'δ̂`, i.e. `g = x ε`, `A = x z'`, `θ̂ = δ̂ − δ`). -/
noncomputable def saResid {K L : ℕ} (g : E → Fin K → ℝ) (A : E → Matrix (Fin K) (Fin L) ℝ)
    (X : ℕ → Ω → E) (θ : ℕ → Ω → Fin L → ℝ) (n t : ℕ) (ω : Ω) : Fin K → ℝ :=
  g (X t ω) - A (X t ω) *ᵥ θ n ω

/-- The estimation-error term `Γ̂_j(ĝ) − Γ̂_j(g)` is `o_p(1)` uniformly in `j`: it is bounded by
`(T_n + T_n²) R_n` with `T_n →p 0` and `R_n` convergent almost surely. Returned as the
dominating pair. -/
theorem sa_resid_op {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    TendstoInMeasure P (fun n ω => saL1 (θ n ω) + saL1 (θ n ω) ^ 2) atTop 0 ∧
      IsOpOne P (fun n ω => (n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2)) ∧
      ∀ n ω j a b, |gm_sampleAutocov (saResid g A X θ n · ω) n j a b -
        gm_sampleAutocov (fun t => g (X t ω)) n j a b| ≤
        (saL1 (θ n ω) + saL1 (θ n ω) ^ 2) * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2)) := by
  refine ⟨sa_add_sq_tendsto (sa_saL1_tendsto hθ), ?_, fun n ω j a b =>
    sa_resid_bound (fun t => g (X t ω)) (fun t => A (X t ω)) (θ n ω) n j a b⟩
  set f : E → ℝ := fun x => saMatL1 (A x) ^ 2 + saL1 (g x) ^ 2 with hf
  have hfm : Measurable f := by
    have hAe : ∀ a c, Measurable fun x => A x a c := fun a c =>
      measurable_pi_iff.1 (measurable_pi_iff.1 hA a) c
    have hge : ∀ a, Measurable fun x => g x a := fun a => measurable_pi_iff.1 hg a
    refine (Measurable.pow_const ?_ 2).add (Measurable.pow_const ?_ 2)
    · exact Finset.measurable_fun_sum _ fun a _ =>
        Finset.measurable_fun_sum _ fun c _ => continuous_abs.measurable.comp (hAe a c)
    · exact Finset.measurable_fun_sum _ fun a _ => continuous_abs.measurable.comp (hge a)
  have hint : Integrable (fun ω => f (X 0 ω)) P :=
    (sa_integrable_saMatL1_sq hAL).add (sa_integrable_saL1_sq hgL)
  have h := (ergthm_comp hX hst herg hfm hint).2
  refine sa_isOpOne_of_tendsto (h.congr_left fun n => ?_)
  exact Eventually.of_forall fun ω => by simp [sampleMean, f, smul_eq_mul]

/-- Hayashi, **(6.6.3)** and p. 408: under ergodic stationarity, `E g_a(X_0)² < ∞`,
`E A_{ac}(X_0)² < ∞` (Hayashi's "suitable fourth-moment condition") and `θ̂_n →p 0`, the sample
autocovariance of the estimated series is consistent for each fixed `j`:
`Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}' →p Γ_j = E(g_t g_{t−j}')`. -/
theorem eq_6_6_3_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (j : ℕ) :
    PlimMat P (fun n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j) (gm_autocov P X g j) := by
  intro a b
  obtain ⟨hu, hv, hle⟩ := sa_resid_op hX hst herg hg hA hgL hAL hθ
  have hW : TendstoInMeasure P (fun n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j a b -
      gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop (fun _ => (0 : ℝ)) := by
    refine stochorder_isop_of_norm_le_mul hu hv fun n ω => ?_
    rw [Real.norm_eq_abs]
    refine (hle n ω j a b).trans (le_of_eq ?_)
    rw [abs_of_nonneg (add_nonneg (sa_saL1_nonneg _) (sq_nonneg _)),
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  have hG : TendstoInMeasure P (fun n ω => gm_sampleAutocov (fun t => g (X t ω)) n j a b) atTop
      (fun _ => gm_autocov P X g j a b) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (sa_measurable_sampleAutocov hX hg n j a b).aestronglyMeasurable)
      (sa_infeasible_ae hX hst herg hg hgL j a b)
  have := cmt_plim_add hG hW
  simp only [add_zero, add_sub_cancel] at this
  exact this

/-- A finite sum of consistent random matrices is consistent. -/
theorem sa_plimMat_sum {P : Measure Ω} {K : ℕ} {ι : Type*} (s : Finset ι)
    {Y : ι → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {Y₀ : ι → Matrix (Fin K) (Fin K) ℝ}
    (h : ∀ i ∈ s, PlimMat P (Y i) (Y₀ i)) :
    PlimMat P (fun n ω => ∑ i ∈ s, Y i n ω) (∑ i ∈ s, Y₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b ε hε
    simp [not_le.2 hε]
  | insert i s hi ih =>
    intro a b
    simp only [Finset.sum_insert hi, Matrix.add_apply]
    exact cmt_plim_add (h i (Finset.mem_insert_self i s) a b)
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) a b)

/-- Hayashi, p. 408 (after (6.6.4)): if the autocovariances vanish beyond a known lag `q`, the
estimator `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')` (6.6.4) is consistent for
`Γ₀ + Σ_{j=1}^q (Γ_j + Γ_j')`, which is `S` when `Γ_j = 0` for `j > q`. -/
theorem eq_6_6_4_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (q : ℕ) (hq : 0 < q) :
    PlimMat P (fun n ω => hacEst hacTrunc q (saResid g A X θ n · ω) n)
      (gm_autocov P X g 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
        (gm_autocov P X g j + (gm_autocov P X g j).transpose)) := by
  have hc := eq_6_6_3_consistent hX hst herg hg hA hgL hAL hθ
  have hT : ∀ j, PlimMat P (fun n ω => (gm_sampleAutocov (saResid g A X θ n · ω) n j).transpose)
      (gm_autocov P X g j).transpose := fun j a b => hc j b a
  have hsum := sa_plimMat_sum (Finset.Ico 1 (q + 1))
    (Y := fun j n ω => gm_sampleAutocov (saResid g A X θ n · ω) n j +
      (gm_sampleAutocov (saResid g A X θ n · ω) n j).transpose)
    (Y₀ := fun j => gm_autocov P X g j + (gm_autocov P X g j).transpose)
    fun j _ a b => cmt_plim_add (hc j a b) (hT j a b)
  intro a b
  have := cmt_plim_add (hc 0 a b) (hsum a b)
  simp only [Matrix.add_apply] at this ⊢
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [eq_6_6_4 _ n q hq, Matrix.add_apply]

/-- Hansen, p. 484: "for any fixed `M`, the estimator (14.49) is consistent for `Ω_M`"
(`Ω̂_M = Σ_{ℓ=−M}^{M} Γ̂(ℓ)`, the truncated kernel with `q = M`). -/
theorem eq_14_49_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P) {θ : ℕ → Ω → Fin L → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) (M : ℕ) (hM : 0 < M) :
    PlimMat P (fun n ω => hacEst hacTrunc M (saResid g A X θ n · ω) n)
      (gm_autocov P X g 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
        ((gm_autocov P X g l).transpose + gm_autocov P X g l)) := by
  have h := eq_6_6_4_consistent hX hst herg hg hA hgL hAL hθ M hM
  simp only [add_comm (gm_autocov P X g _)] at h ⊢
  exact h

/-! ### Hansen, Theorem 14.33 (corrected) -/

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- Hansen's residual score: for regressors `x(W_t) ∈ ℝ^K`, errors `e(W_t)` and an estimation
error `θ̂ = α̂ − α`, `X_t ê_t = X_t e_t − X_t X_t'(α̂ − α)` (`ê_t = e_t − X_t'(α̂ − α)`) is the
feasible series `saResid` with `g = x e` and `A = x x'`. -/
theorem sa_resid_regression {K : ℕ} (x : E → Fin K → ℝ) (e : E → ℝ) (X : ℕ → Ω → E)
    (θ : ℕ → Ω → Fin K → ℝ) (n t : ℕ) (ω : Ω) :
    saResid (fun w => e w • x w) (fun w => vecMulVec (x w) (x w)) X θ n t ω =
      (e (X t ω) - x (X t ω) ⬝ᵥ θ n ω) • x (X t ω) := by
  funext a
  simp only [saResid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    vecMulVec_apply]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Hansen, **Theorem 14.33** (p. 483), corrected. For a strictly stationary ergodic `W_t` with
regressors `X_t = x(W_t)`, errors `e_t = e(W_t)` with `E(X_{ta}e_t)² < ∞`, `E(X_{ta}X_{tb})² < ∞`,
`Q = E X_tX_t'` invertible, and any consistent `α̂` (`α̂ − α →p 0`, Theorem 14.29), the robust
estimator `V̂ = Q̂⁻¹ Σ̂ Q̂⁻¹` with `Q̂ = (1/n) Σ X_tX_t'` and `Σ̂ = (1/n) Σ X_tX_t' ê_t²` (14.48)
converges in probability to `Q⁻¹ Σ Q⁻¹`, `Σ = E(X_tX_t' e_t²)`. This is the `V` of
Theorem 14.30 (MDS errors), so the theorem holds "under the assumptions of Theorem 14.30"; the
book's "under the assumptions of Theorem 14.32" is wrong (there `V = Q⁻¹ΩQ⁻¹` with the long-run
variance `Ω ≠ Σ` in general, as §14.35 says). -/
theorem theorem_14_33 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : ∀ t, Measurable (W t)) (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W)
    {K : ℕ} {x : E → Fin K → ℝ} (hx : Measurable x) {e : E → ℝ} (he : Measurable e)
    (hxe : ∀ a, MemLp (fun ω => e (W 0 ω) * x (W 0 ω) a) 2 P)
    (hxx : ∀ a b, MemLp (fun ω => x (W 0 ω) a * x (W 0 ω) b) 2 P)
    (hQ : (gm_autocov P W x 0).det ≠ 0) {θ : ℕ → Ω → Fin K → ℝ}
    (hθ : ∀ c, TendstoInMeasure P (fun n ω => θ n ω c) atTop 0) :
    PlimMat P (fun n ω => gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) •
        x (W t ω)) n 0) (gm_autocov P W (fun w => e w • x w) 0) ∧
      PlimMat P (fun n ω => (gm_sampleAutocov (fun t => x (W t ω)) n 0)⁻¹ *
        gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) • x (W t ω)) n 0 *
        (gm_sampleAutocov (fun t => x (W t ω)) n 0)⁻¹)
        ((gm_autocov P W x 0)⁻¹ * gm_autocov P W (fun w => e w • x w) 0 *
          (gm_autocov P W x 0)⁻¹) := by
  have hg : Measurable fun w => e w • x w := he.smul hx
  have hA : Measurable fun w => vecMulVec (x w) (x w) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [vecMulVec_apply]
    exact (measurable_pi_iff.1 hx a).mul (measurable_pi_iff.1 hx b)
  have hgL : ∀ a, MemLp (fun ω => (e (W 0 ω) • x (W 0 ω)) a) 2 P := fun a => by
    simpa [smul_eq_mul] using hxe a
  have hAL : ∀ a c, MemLp (fun ω => vecMulVec (x (W 0 ω)) (x (W 0 ω)) a c) 2 P := fun a c => by
    simpa [vecMulVec_apply] using hxx a c
  have hSig : PlimMat P (fun n ω => gm_sampleAutocov (fun t => (e (W t ω) - x (W t ω) ⬝ᵥ θ n ω) •
      x (W t ω)) n 0) (gm_autocov P W (fun w => e w • x w) 0) := by
    have h := eq_6_6_3_consistent hW hst herg hg hA hgL hAL hθ 0
    intro a b
    refine (h a b).congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    congr 2
    funext t
    exact sa_resid_regression x e W θ n t ω
  have hxL : ∀ a, MemLp (fun ω => x (W 0 ω) a) 2 P := by
    intro a
    have h := hxx a a
    have hm : AEStronglyMeasurable (fun ω => x (W 0 ω) a) P :=
      ((measurable_pi_iff.1 hx a).comp (hW 0)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 (by simpa [sq] using h.integrable one_le_two)
  have hQc : PlimMat P (fun n ω => gm_sampleAutocov (fun t => x (W t ω)) n 0)
      (gm_autocov P W x 0) := fun a b =>
    tendstoInMeasure_of_tendsto_ae
      (fun n => (sa_measurable_sampleAutocov hW hx n 0 a b).aestronglyMeasurable)
      (sa_infeasible_ae hW hst herg hx hxL 0 a b)
  have hQi := cmt_plimMat_inv hQc hQ
  exact ⟨hSig, cmt_plimMat_mul (cmt_plimMat_mul hQi hSig) hQi⟩

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of kernel (HAC) estimators with a growing bandwidth (Hayashi §6.6, pp. 408–410;
Hansen §14.35, p. 484)

Hayashi (p. 409, footnote 12) cites Andrews (1991) and Den Haan–Levin for the consistency of
kernel estimators `Ŝ = Σ_{|j|<n} k(j/q(n)) Γ̂_j` with `q(n) → ∞`; Hansen's **Theorem 14.34**
(p. 484, citing B. E. Hansen 1992) states it for Newey–West under the mixing assumptions of
Theorem 14.32 strengthened to `Σ_ℓ α(ℓ)^{1/2−4/r} < ∞`, with `M → ∞` and `M³/n = O(1)`.
Neither book proves it. Here it is proved under explicit sufficient conditions:

* the data `X_t` are strictly stationary and ergodic, `ĝ_t = g(X_t) − A(X_t) θ̂_n` as in
  `SampleAutocov`, with `E g_a(X_0)² < ∞`, `E A_{ac}(X_0)² < ∞`, and the lag products
  `u_s = g_a(X_{s+i}) g_b(X_s)` square integrable;
* **(dependence)** the autocovariances of every lag-product process `u^{(i,a,b)}` are bounded by
  one summable sequence `c` (uniformly in `i, a, b`): the standard consequence of absolutely
  summable autocovariances and fourth-order cumulants, and what α-mixing with Hansen's moment
  and summability conditions delivers through Davydov's inequality (Hansen Ch 14 project);
* `Σ_j |Γ_j(a, b)| < ∞`;
* **(kernel)** `|k| ≤ B`, `k(x) → 1` as `x → 0`, `Σ_{0≤i<N} |k(i/Q)| ≤ B Q` for `Q ≥ 1` — the
  truncated, Bartlett and QS kernels satisfy it (`hack_*_props`);
* **(bandwidth)** `q(n) → ∞`, `q(n)²/n → 0`, and `q(n) Σ_c |θ̂_{n,c}| →p 0` (e.g. `√n`-consistent
  `θ̂` and `q(n)/√n → 0`).

Then `Ŝ →p S = Γ₀ + Σ_{j≥1} (Γ_j + Γ_j')` (`hac_consistent`). The proof splits
`Ŝ − S = D_n + V_n + (b_n − S)`: the estimation error `D_n` (bounded by
`(1 + 2Bq)(T + T²) R_n`, `SampleAutocov`), the sampling error `V_n` of the infeasible
autocovariances (mean square `O((1 + q²)/n)` from the dependence condition and Hansen (14.8)),
and the bias `b_n − S → 0` (dominated convergence, as in Miao's `gm_longRunVar_limit`).

* `hac_consistent_trunc`, `hac_consistent_bartlett`, `hac_consistent_qs`: the three kernels.
* `theorem_14_34`: Hansen's Newey–West version with `q = M + 1`, `M → ∞`, `M³/n = O(1)` and
  `√n`-consistent `α̂` (the dependence condition replacing the mixing conditions).
* `hacc_rate_instance`, `hacc_iid_instance`: the bandwidth conditions are met by `q(n) = n^{1/4}`
  and the dependence, moment and summability conditions by every i.i.d. sequence with
  `E g(X_0) = 0` and `E(g_a g_b)(X_0)² < ∞` (non-vacuity).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### The one-sided kernel combination -/

/-- `γ₀ + Σ_{i=1}^{n−1} w_i (γ_i + γ'_i)`: the entry `(a, b)` of a kernel estimator, with
`γ_i = Γ̂_i(a, b)` and `γ'_i = Γ̂_i(b, a)`. -/
noncomputable def haccComb (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) : ℝ :=
  γ 0 + ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)

theorem hacc_hac_apply {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) (a b : Fin K) :
    gm_hac w hs n a b = haccComb w n (fun i => gm_sampleAutocov hs n i a b)
      (fun i => gm_sampleAutocov hs n i b a) := by
  simp [gm_hac, haccComb, Matrix.sum_apply, mul_add]

theorem hacc_comb_add3 (w : ℕ → ℝ) (n : ℕ) (x y z x' y' z' : ℕ → ℝ) :
    haccComb w n (fun i => x i + y i + z i) (fun i => x' i + y' i + z' i) =
      haccComb w n x x' + haccComb w n y y' + haccComb w n z z' := by
  unfold haccComb
  have : ∑ i ∈ Finset.Ico 1 n, w i * (x i + y i + z i + (x' i + y' i + z' i)) =
      ∑ i ∈ Finset.Ico 1 n, w i * (x i + x' i) + ∑ i ∈ Finset.Ico 1 n, w i * (y i + y' i) +
        ∑ i ∈ Finset.Ico 1 n, w i * (z i + z' i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- `|γ₀ + Σ w_i(γ_i + γ'_i)| ≤ (1 + 2 Σ |w_i|) M` when all `|γ_i|, |γ'_i| ≤ M`. -/
theorem hacc_comb_abs_le (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) {M : ℝ} (hM : ∀ i, |γ i| ≤ M)
    (hM' : ∀ i, |γ' i| ≤ M) :
    |haccComb w n γ γ'| ≤ (1 + 2 * ∑ i ∈ Finset.Ico 1 n, |w i|) * M := by
  unfold haccComb
  calc |γ 0 + ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)|
      ≤ |γ 0| + ∑ i ∈ Finset.Ico 1 n, |w i * (γ i + γ' i)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ M + ∑ i ∈ Finset.Ico 1 n, |w i| * (2 * M) := by
        refine add_le_add (hM 0) (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_add_le (γ i) (γ' i), hM i, hM' i]
    _ = (1 + 2 * ∑ i ∈ Finset.Ico 1 n, |w i|) * M := by
        rw [← Finset.sum_mul]; ring

/-- `(γ₀ + Σ w_i(γ_i + γ'_i))² ≤ 2γ₀² + 4 (Σ|w_i|) Σ |w_i| (γ_i² + γ'_i²)` (Cauchy–Schwarz). -/
theorem hacc_comb_sq_le (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) :
    haccComb w n γ γ' ^ 2 ≤ 2 * γ 0 ^ 2 + 4 * (∑ i ∈ Finset.Ico 1 n, |w i|) *
      ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i ^ 2 + γ' i ^ 2) := by
  unfold haccComb
  set S := ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)
  have hS : S ^ 2 ≤ (∑ i ∈ Finset.Ico 1 n, |w i|) *
      ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i + γ' i) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => by
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  have h2 : ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i + γ' i) ^ 2 ≤
      2 * ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i ^ 2 + γ' i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_nonneg (w i)
    nlinarith [sq_nonneg (γ i - γ' i)]
  have hW : 0 ≤ ∑ i ∈ Finset.Ico 1 n, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := mul_le_mul_of_nonneg_left h2 hW
  nlinarith [sq_nonneg (γ 0 - S)]

/-! ### Helpers for convergence in probability -/

/-- A deterministic sequence `b_n → 0` converges to `0` in probability. -/
theorem hacc_tendsto_det {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ → ℝ}
    (h : Tendsto b atTop (𝓝 0)) : TendstoInMeasure P (fun n (_ : Ω) => b n) atTop 0 :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => h)

/-- Eventual domination `|u_n| ≤ v_n` by `v_n →p 0` gives `u_n →p 0`. -/
theorem hacc_tendsto_of_abs_le {P : Measure Ω} {u v : ℕ → Ω → ℝ}
    (hv : TendstoInMeasure P v atTop 0) (hle : ∀ᶠ n in atTop, ∀ ω, |u n ω| ≤ v n ω) :
    TendstoInMeasure P u atTop 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv ε hε)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hle] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, edist_dist, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.trans (ENNReal.ofReal_le_ofReal ((hn ω).trans (le_abs_self _)))

/-- `u_n →p 0` gives `r u_n →p 0`. -/
theorem hacc_const_mul {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (r : ℝ)
    (h : TendstoInMeasure P u atTop 0) : TendstoInMeasure P (fun n ω => r * u n ω) atTop 0 := by
  have hr : IsOpOne P (fun (_ : ℕ) (_ : Ω) => r) :=
    sa_isOpOne_of_tendsto (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  have := stochorder_isop_mul_isOpOne h hr
  simpa only [mul_comm] using this

/-! ### The bias -/

/-- The bias of a kernel estimator: with `|k| ≤ B`, `k(x) → 1` at `0` and `q(n) → ∞`,
`γ₀ + Σ_{i=1}^{n−1} k(i/q(n)) ((n − i)/n)(γ_i + γ'_i) → γ₀ + Σ_{j≥1} (γ_j + γ'_j)` for absolutely
summable `γ, γ'` (the kernel analogue of Miao's `gm_longRunVar_limit`). -/
theorem hacc_bias_tendsto {k : ℝ → ℝ} {B : ℝ} (hkB : ∀ x, |k x| ≤ B)
    (hk1 : Tendsto k (𝓝 0) (𝓝 1)) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) {γ γ' : ℕ → ℝ}
    (hγ : Summable fun j => |γ j|) (hγ' : Summable fun j => |γ' j|) :
    Tendsto (fun n : ℕ => haccComb (fun i => k (i / q n)) n
        (fun i => ((n - i : ℕ) : ℝ) / n * γ i) (fun i => ((n - i : ℕ) : ℝ) / n * γ' i)) atTop
      (𝓝 (γ 0 + ∑' j, (γ (j + 1) + γ' (j + 1)))) := by
  unfold haccComb
  refine Tendsto.add ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.sub_zero, div_self this, one_mul]
  set F : ℕ → ℕ → ℝ := fun n j => if j + 1 < n then k ((j + 1 : ℕ) / q n) *
    ((((n - (j + 1) : ℕ) : ℝ) / n * γ (j + 1)) + (((n - (j + 1) : ℕ) : ℝ) / n * γ' (j + 1)))
    else 0 with hF
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.Ico 1 n, k (i / q n) *
      ((((n - i : ℕ) : ℝ) / n * γ i) + (((n - i : ℕ) : ℝ) / n * γ' i)) = ∑' j, F n j := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n - 1)) fun j hj => ?_, Finset.sum_Ico_eq_sum_range]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [hF, show j + 1 < n by omega, ↓reduceIte, add_comm 1 j]
    · have := Finset.mem_range.not.1 hj
      simp only [hF, show ¬ j + 1 < n by omega, ↓reduceIte]
  simp_rw [hsum]
  have hbound : Summable fun j => B * (|γ (j + 1)| + |γ' (j + 1)|) :=
    (((summable_nat_add_iff 1).2 hγ).add ((summable_nat_add_iff 1).2 hγ')).mul_left B
  have hB : 0 ≤ B := (abs_nonneg _).trans (hkB 0)
  refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
  · have hkj : Tendsto (fun n : ℕ => k ((j + 1 : ℕ) / q n)) atTop (𝓝 1) :=
      hk1.comp (tendsto_const_nhds.div_atTop hq)
    have hr : Tendsto (fun n : ℕ => 1 - ((j + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((j + 1 : ℕ) : ℝ))
      rwa [sub_zero] at this
    have hw := hkj.mul ((hr.mul (tendsto_const_nhds (x := γ (j + 1)))).add
      (hr.mul (tendsto_const_nhds (x := γ' (j + 1)))))
    rw [one_mul, one_mul, one_mul] at hw
    refine hw.congr' ?_
    filter_upwards [eventually_gt_atTop (j + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [hF, hn, ↓reduceIte]
    rw [Nat.cast_sub hn.le]
    field_simp
  · refine Eventually.of_forall fun n j => ?_
    simp only [hF]
    split_ifs with hj
    · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hw0 : 0 ≤ (((n - (j + 1) : ℕ) : ℝ)) / n := by positivity
      have hw1 : (((n - (j + 1) : ℕ) : ℝ)) / n ≤ 1 := by
        rw [div_le_one hn]; exact_mod_cast Nat.sub_le n (j + 1)
      rw [Real.norm_eq_abs, abs_mul, ← mul_add]
      refine mul_le_mul (hkB _) ?_ (abs_nonneg _) hB
      rw [abs_mul, abs_of_nonneg hw0]
      calc (((n - (j + 1) : ℕ) : ℝ)) / n * |γ (j + 1) + γ' (j + 1)|
          ≤ 1 * |γ (j + 1) + γ' (j + 1)| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
        _ ≤ |γ (j + 1)| + |γ' (j + 1)| := by rw [one_mul]; exact abs_add_le _ _
    · rw [norm_zero]
      exact mul_nonneg hB (by positivity)

/-! ### Mean and variance of the infeasible autocovariances -/

/-- The lag-`i` product process `u_s = g_a(X_{s+i}) g_b(X_s)`. -/
def haccU {K : ℕ} (X : ℕ → Ω → E) (g : E → Fin K → ℝ) (i : ℕ) (a b : Fin K) : ℕ → Ω → ℝ :=
  fun s ω => g (X (s + i) ω) a * g (X s ω) b

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- `Γ̂_i(a, b) = n⁻¹ Σ_{s<n−i} u_s` for the true series. -/
theorem hacc_tilde_eq {K : ℕ} (X : ℕ → Ω → E) (g : E → Fin K → ℝ) (n i : ℕ) (a b : Fin K)
    (ω : Ω) : gm_sampleAutocov (fun t => g (X t ω)) n i a b =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - i), haccU X g i a b s ω := by
  rw [sa_apply, Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [haccU, add_comm i s, Nat.add_sub_cancel]

/-- The lag-product process of a stationary process is covariance stationary when
`E u_0² < ∞`. -/
theorem hacc_u_covstat {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    IsCovStationary P (haccU X g i a b) := by
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hφ : Measurable fun x : ℕ → E => g (x i) a * g (x 0) b :=
    ((hga a).comp (measurable_pi_apply i)).mul ((hga b).comp (measurable_pi_apply 0))
  have e : haccU X g i a b = fun s ω =>
      (fun x : ℕ → E => g (x i) a * g (x 0) b) (tshift s (procPath X ω)) := by
    funext s ω
    simp [haccU, tshift_apply, procPath_apply]
  have hm : ∀ s, Measurable (haccU X g i a b s) := fun s =>
    ((hga a).comp (hX _)).mul ((hga b).comp (hX s))
  have e0 : haccU X g i a b 0 = fun ω => g (X i ω) a * g (X 0 ω) b := by
    funext ω
    simp [haccU]
  refine covstat_of_stationary hm ?_ (by rw [e0]; exact hu2)
  rw [e]
  exact stat_comp_future hX hst hφ

/-- `E Γ̂_i(a, b) = ((n − i)/n) Γ_i(a, b)` for the true series. -/
theorem hacc_tilde_integral {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    ∫ ω, gm_sampleAutocov (fun t => g (X t ω)) n i a b ∂P =
      ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b := by
  have hc := hacc_u_covstat hX hst hg i a b hu2
  simp_rw [hacc_tilde_eq X g n i a b]
  rw [integral_const_mul, integral_finsetSum _ fun s _ => (hc.1 s).integrable one_le_two]
  simp_rw [hc.2.1]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : ∫ ω, haccU X g i a b 0 ω ∂P = gm_autocov P X g i a b := by
    simp [haccU, gm_autocov]
  rw [e, div_eq_inv_mul]
  ring

/-- For a covariance-stationary process with `|γ_d| ≤ c_d`, `c` summable:
`Var(Σ_{s<m} Y_s) ≤ 2m Σ_d c_d`. -/
theorem hacc_var_sum_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h : IsCovStationary P Y) {c : ℕ → ℝ} (hc : Summable c) (hγ : ∀ d, |autocov P Y d| ≤ c d)
    (m : ℕ) : Var[fun ω => ∑ s ∈ Finset.range m, Y s ω; P] ≤ m * (2 * ∑' d, c d) := by
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hγ d)
  have hcov : ∀ t s : ℕ, cov[Y t, Y s; P] = autocov P Y (Int.natAbs ((t : ℤ) - s)) := by
    intro t s
    have h1 := congrFun (congrFun (covstat_toeplitz h 0 (max t s + 1)) ⟨t, by omega⟩)
      ⟨s, by omega⟩
    simpa using h1
  rw [variance_fun_sum' fun t _ => h.1 t]
  simp only [hcov]
  rw [varmean_double_sum (autocov P Y) m]
  have h1 : (m : ℝ) * autocov P Y 0 ≤ m * c 0 :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hγ 0)) (Nat.cast_nonneg m)
  have h2 : ∑ l ∈ Finset.range m, ((m : ℝ) - (l + 1)) * autocov P Y (l + 1) ≤
      ∑ l ∈ Finset.range m, (m : ℝ) * c (l + 1) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' : (l : ℝ) + 1 ≤ m := by
      have := Finset.mem_range.1 hl
      exact_mod_cast this
    have hnn : 0 ≤ (m : ℝ) - (l + 1) := by linarith
    calc ((m : ℝ) - (l + 1)) * autocov P Y (l + 1) ≤ ((m : ℝ) - (l + 1)) * c (l + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hγ _)) hnn
      _ ≤ (m : ℝ) * c (l + 1) := mul_le_mul_of_nonneg_right (by linarith) (hc0 _)
  have h3 : c 0 + ∑ l ∈ Finset.range m, c (l + 1) ≤ ∑' d, c d := by
    rw [add_comm, ← Finset.sum_range_succ' c m]
    exact hc.sum_le_tsum _ fun d _ => hc0 d
  rw [← Finset.mul_sum] at h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : 0 ≤ ∑ l ∈ Finset.range m, c (l + 1) := Finset.sum_nonneg fun _ _ => hc0 _
  nlinarith [hc0 0]

/-- The sampling error of the infeasible autocovariances: under the dependence condition,
`E(Γ̂_i(a, b) − E Γ̂_i(a, b))² ≤ 2 Σ_d c_d / n`, uniformly in the lag `i`. -/
theorem hacc_tilde_var {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) {c : ℕ → ℝ} (hc : Summable c)
    (hcum : ∀ d, |autocov P (haccU X g i a b) d| ≤ c d) :
    ∫ ω, (gm_sampleAutocov (fun t => g (X t ω)) n i a b -
      ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b) ^ 2 ∂P ≤ 2 * (∑' d, c d) / n := by
  have hcs := hacc_u_covstat hX hst hg i a b hu2
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hcum d)
  have hC : 0 ≤ ∑' d, c d := tsum_nonneg hc0
  have hmeas : AEMeasurable (fun ω => gm_sampleAutocov (fun t => g (X t ω)) n i a b) P :=
    (sa_measurable_sampleAutocov hX hg n i a b).aemeasurable
  rw [← hacc_tilde_integral hX hst hg n i a b hu2, ← variance_eq_integral hmeas]
  simp_rw [hacc_tilde_eq X g n i a b]
  rw [variance_const_mul]
  have hv := hacc_var_sum_le hcs hc hcum (n - i)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have hmn : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
  calc ((n : ℝ)⁻¹) ^ 2 * Var[fun ω => ∑ s ∈ Finset.range (n - i), haccU X g i a b s ω; P]
      ≤ ((n : ℝ)⁻¹) ^ 2 * (((n - i : ℕ) : ℝ) * (2 * ∑' d, c d)) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (2 * ∑' d, c d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn (by positivity)) (by positivity)
    _ = 2 * (∑' d, c d) / n := by field_simp

/-- The infeasible autocovariance entries are square integrable. -/
theorem hacc_tilde_memLp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    MemLp (fun ω => gm_sampleAutocov (fun t => g (X t ω)) n i a b) 2 P := by
  have hcs := hacc_u_covstat hX hst hg i a b hu2
  simp_rw [hacc_tilde_eq X g n i a b]
  exact (memLp_finsetSum _ fun s _ => hcs.1 s).const_mul _

/-! ### The consistency theorem -/

/-- The long-run variance `S = Γ₀ + Σ_{j≥1} (Γ_j + Γ_j')` (Hayashi (6.6.1)–(6.6.2), with
`Γ_{−j} = Γ_j'`; Hansen's `Ω = Σ_ℓ Γ(ℓ)`), entrywise. -/
noncomputable def hacLRV {K : ℕ} (P : Measure Ω) (X : ℕ → Ω → E) (g : E → Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b => gm_autocov P X g 0 a b +
    ∑' j, (gm_autocov P X g (j + 1) a b + gm_autocov P X g (j + 1) b a)

/-- **Consistency of kernel (HAC) estimators with a growing bandwidth** (Hayashi §6.6,
pp. 408–410, cited there from Andrews (1991) and Den Haan–Levin (1996b); Hansen Theorem 14.34
for the Bartlett kernel). Under ergodic stationarity, the moment conditions, the dependence
condition (the autocovariances of all lag-product processes `g_a(X_{s+i}) g_b(X_s)` bounded by
one summable sequence), absolutely summable `Γ_j`, a kernel with `|k| ≤ B`, `k → 1` at `0` and
`Σ_{i<N} |k(i/Q)| ≤ BQ`, and a bandwidth with `q(n) → ∞`, `q(n)²/n → 0`,
`q(n) Σ_c |θ̂_{n,c}| →p 0`, the kernel estimator of the estimated series is consistent:
`Ŝ = Σ_{|j|<n} k(j/q(n)) Γ̂_j →p S`. -/
theorem hac_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {k : ℝ → ℝ} {B : ℝ} (hkB : ∀ x, |k x| ≤ B) (hk1 : Tendsto k (𝓝 0) (𝓝 1))
    (hkS : ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |k (i / Q)| ≤ B * Q)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst k (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) := by
  intro a b
  have hB : 0 ≤ B := (abs_nonneg _).trans (hkB 0)
  have hq1 : ∀ᶠ n in atTop, 1 ≤ q n := hq.eventually_ge_atTop 1
  -- kernel weight sums
  set w : ℕ → ℕ → ℝ := fun n i => k (i / q n) with hw
  set Sw : ℕ → ℝ := fun n => ∑ i ∈ Finset.Ico 1 n, |w n i| with hSw
  have hSw0 : ∀ n, 0 ≤ Sw n := fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSwle : ∀ᶠ n in atTop, Sw n ≤ B * q n := by
    filter_upwards [hq1] with n hn
    exact (sa_sum_Ico_le (fun i => |k (i / q n)|) (fun _ => abs_nonneg _) n 1).trans (hkS _ hn n)
  -- the three pieces
  set Gh : ℕ → Ω → ℕ → Fin K → Fin K → ℝ := fun n ω i a b =>
    gm_sampleAutocov (saResid g A X θ n · ω) n i a b with hGh
  set Gt : ℕ → Ω → ℕ → Fin K → Fin K → ℝ := fun n ω i a b =>
    gm_sampleAutocov (fun t => g (X t ω)) n i a b with hGt
  set m : ℕ → ℕ → Fin K → Fin K → ℝ := fun n i a b =>
    ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b with hm
  set D : ℕ → Ω → ℝ := fun n ω => haccComb (w n) n (fun i => Gh n ω i a b - Gt n ω i a b)
    (fun i => Gh n ω i b a - Gt n ω i b a) with hD
  set V : ℕ → Ω → ℝ := fun n ω => haccComb (w n) n (fun i => Gt n ω i a b - m n i a b)
    (fun i => Gt n ω i b a - m n i b a) with hV
  set bias : ℕ → ℝ := fun n => haccComb (w n) n (fun i => m n i a b) (fun i => m n i b a)
    with hbias
  have hdecomp : ∀ n ω, hacEst k (q n) (saResid g A X θ n · ω) n a b =
      D n ω + V n ω + bias n := by
    intro n ω
    rw [hacEst, hacc_hac_apply]
    have e1 : (fun i => gm_sampleAutocov (saResid g A X θ n · ω) n i a b) = fun i =>
        (Gh n ω i a b - Gt n ω i a b) + (Gt n ω i a b - m n i a b) + m n i a b := by
      funext i; simp only [hGh]; ring
    have e2 : (fun i => gm_sampleAutocov (saResid g A X θ n · ω) n i b a) = fun i =>
        (Gh n ω i b a - Gt n ω i b a) + (Gt n ω i b a - m n i b a) + m n i b a := by
      funext i; simp only [hGh]; ring
    rw [e1, e2, hacc_comb_add3]
  -- (1) the estimation error `D`
  have hT : TendstoInMeasure P (fun n ω => saL1 (θ n ω)) atTop 0 := by
    refine hacc_tendsto_of_abs_le hqθ ?_
    filter_upwards [hq1] with n hn ω
    rw [abs_of_nonneg (sa_saL1_nonneg _)]
    exact le_mul_of_one_le_left (sa_saL1_nonneg _) hn
  have hθc : ∀ c', TendstoInMeasure P (fun n ω => θ n ω c') atTop 0 := fun c' =>
    hacc_tendsto_of_abs_le hT (Eventually.of_forall fun n ω => sa_abs_le_saL1 _ c')
  obtain ⟨hU, hR, hle⟩ := sa_resid_op hX hst herg hg hA hgL hAL hθc
  set U : ℕ → Ω → ℝ := fun n ω => saL1 (θ n ω) + saL1 (θ n ω) ^ 2 with hUdef
  set R : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2) with hRdef
  have hU0 : ∀ n ω, 0 ≤ U n ω := fun n ω => add_nonneg (sa_saL1_nonneg _) (sq_nonneg _)
  have hR0 : ∀ n ω, 0 ≤ R n ω := fun n ω => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDle : ∀ n ω, |D n ω| ≤ ((1 + 2 * Sw n) * U n ω) * R n ω := fun n ω => by
    have := hacc_comb_abs_le (w n) n (fun i => Gh n ω i a b - Gt n ω i a b)
      (fun i => Gh n ω i b a - Gt n ω i b a) (M := U n ω * R n ω)
      (fun i => hle n ω i a b) (fun i => hle n ω i b a)
    rw [mul_assoc]
    exact this
  have hqU : TendstoInMeasure P (fun n ω => q n * U n ω) atTop 0 := by
    have h2 := stochorder_isop_add hqθ (stochorder_isop_mul hqθ hT)
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hUdef]
    ring
  have hv : TendstoInMeasure P (fun n ω => U n ω + 2 * B * (q n * U n ω)) atTop 0 :=
    stochorder_isop_add hU (hacc_const_mul (2 * B) hqU)
  have hu : TendstoInMeasure P (fun n ω => (1 + 2 * Sw n) * U n ω) atTop 0 := by
    refine hacc_tendsto_of_abs_le hv ?_
    filter_upwards [hSwle] with n hn ω
    rw [abs_of_nonneg (mul_nonneg (by linarith [hSw0 n]) (hU0 n ω))]
    nlinarith [hU0 n ω, hSw0 n]
  have hDp : TendstoInMeasure P D atTop 0 := by
    refine stochorder_isop_of_norm_le_mul hu hR fun n ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 n ω),
      abs_of_nonneg (mul_nonneg (by linarith [hSw0 n]) (hU0 n ω))]
    exact hDle n ω
  -- (2) the sampling error `V`
  set C := 2 * ∑' d, c d with hCdef
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hcum 0 a a d)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (tsum_nonneg hc0)
  have hVi : ∀ n i a' b', ∫ ω, (Gt n ω i a' b' - m n i a' b') ^ 2 ∂P ≤ C / n :=
    fun n i a' b' => by
      have := hacc_tilde_var hX hst hg n i a' b' (hu2 i a' b') hc (hcum i a' b')
      simpa only [hCdef, hGt, hm] using this
  have hVmem : ∀ n i a' b', MemLp (fun ω => Gt n ω i a' b' - m n i a' b') 2 P :=
    fun n i a' b' => (hacc_tilde_memLp hX hst hg n i a' b' (hu2 i a' b')).sub (memLp_const _)
  have hVL : ∀ n, MemLp (V n) 2 P := by
    intro n
    simp only [hV, haccComb]
    exact (hVmem n 0 a b).add (memLp_finsetSum _ fun i _ =>
      ((hVmem n i a b).add (hVmem n i b a)).const_mul (w n i))
  have hVsq : ∀ n, ∫ ω, V n ω ^ 2 ∂P ≤ 2 * (C / n) + 4 * Sw n * (Sw n * (2 * (C / n))) := by
    intro n
    have hI : ∀ i a' b', Integrable (fun ω => (Gt n ω i a' b' - m n i a' b') ^ 2) P :=
      fun i a' b' => (hVmem n i a' b').integrable_sq
    have hRint : Integrable (fun ω => 2 * (Gt n ω 0 a b - m n 0 a b) ^ 2 + 4 * Sw n *
        ∑ i ∈ Finset.Ico 1 n, |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
          (Gt n ω i b a - m n i b a) ^ 2)) P :=
      ((hI 0 a b).const_mul 2).add ((integrable_finsetSum _ fun i _ =>
        ((hI i a b).add (hI i b a)).const_mul _).const_mul _)
    calc ∫ ω, V n ω ^ 2 ∂P
        ≤ ∫ ω, (2 * (Gt n ω 0 a b - m n 0 a b) ^ 2 + 4 * Sw n *
          ∑ i ∈ Finset.Ico 1 n, |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
            (Gt n ω i b a - m n i b a) ^ 2)) ∂P :=
          integral_mono (hVL n).integrable_sq hRint fun ω => hacc_comb_sq_le _ _ _ _
      _ = 2 * ∫ ω, (Gt n ω 0 a b - m n 0 a b) ^ 2 ∂P + 4 * Sw n *
          ∑ i ∈ Finset.Ico 1 n, |w n i| * (∫ ω, (Gt n ω i a b - m n i a b) ^ 2 ∂P +
            ∫ ω, (Gt n ω i b a - m n i b a) ^ 2 ∂P) := by
          have hI2 : ∀ i, Integrable (fun ω => (Gt n ω i a b - m n i a b) ^ 2 +
              (Gt n ω i b a - m n i b a) ^ 2) P := fun i => (hI i a b).add (hI i b a)
          have hI3 : ∀ i, Integrable (fun ω => |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
              (Gt n ω i b a - m n i b a) ^ 2)) P := fun i => (hI2 i).const_mul _
          have hI5 : Integrable (fun ω => 4 * Sw n * ∑ i ∈ Finset.Ico 1 n, |w n i| *
              ((Gt n ω i a b - m n i a b) ^ 2 + (Gt n ω i b a - m n i b a) ^ 2)) P :=
            (integrable_finsetSum _ fun i _ => hI3 i).const_mul _
          have hI6 : Integrable (fun ω => 2 * (Gt n ω 0 a b - m n 0 a b) ^ 2) P :=
            (hI 0 a b).const_mul 2
          rw [integral_add hI6 hI5, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun i _ => hI3 i]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_add (hI i a b) (hI i b a)]
      _ ≤ 2 * (C / n) + 4 * Sw n * ∑ i ∈ Finset.Ico 1 n, |w n i| * (C / n + C / n) := by
          gcongr with i hi
          · exact hVi n 0 a b
          · exact hVi n i a b
          · exact hVi n i b a
      _ = 2 * (C / n) + 4 * Sw n * (Sw n * (2 * (C / n))) := by
          rw [← Finset.sum_mul]
          ring
  have hVp : TendstoInMeasure P V atTop 0 := by
    have hlim : Tendsto (fun n : ℕ => 2 * (C / n) + 8 * B ^ 2 * C * (q n ^ 2 / n)) atTop
        (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat C).const_mul 2
      have h2 := hq2.const_mul (8 * B ^ 2 * C)
      simpa using h1.add h2
    have hbd : ∀ᶠ n in atTop, ∫ ω, V n ω ^ 2 ∂P ≤ 2 * (C / n) + 8 * B ^ 2 * C * (q n ^ 2 / n) := by
      filter_upwards [hSwle, hq1] with n hn hq1n
      refine (hVsq n).trans ?_
      have hCn : 0 ≤ C / n := div_nonneg hC (Nat.cast_nonneg n)
      have hsq : Sw n * Sw n ≤ B ^ 2 * q n ^ 2 := by
        have := mul_le_mul hn hn (hSw0 n) (mul_nonneg hB (by linarith))
        nlinarith
      have e : 8 * B ^ 2 * C * (q n ^ 2 / n) = 8 * (B ^ 2 * q n ^ 2) * (C / n) := by ring
      rw [e]
      nlinarith
    have hlim' : Tendsto (fun n => ∫ ω, ‖V n ω - (0 : Ω → ℝ) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) hbd
    refine lemma_2_2_a (fun n => ?_) hlim'
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs] using (hVL n).integrable_sq
  -- (3) the bias
  have hbias : Tendsto (fun n => bias n - hacLRV P X g a b) atTop (𝓝 0) := by
    have h := hacc_bias_tendsto hkB hk1 hq (hsum a b) (hsum b a)
    have h' := h.sub_const (hacLRV P X g a b)
    simp only [hacLRV, Matrix.of_apply, sub_self] at h'
    exact h'
  -- assembly
  have hall := stochorder_isop_add (stochorder_isop_add hDp hVp) (hacc_tendsto_det (P := P) hbias)
  have := cmt_plim_add (β := (0 : ℝ)) (γ := hacLRV P X g a b) hall
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  rw [zero_add] at this
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [hdecomp n ω]
  ring

/-! ### The three kernels and Hansen's Theorem 14.34 -/

/-- `hac_consistent` for the truncated kernel (6.6.6) with `q(n) → ∞` (Hayashi p. 409: "we
could use the truncated kernel with a bandwidth `q(n)` that increases with the sample size";
Hansen p. 484: "`Ω̂_M` will be consistent for `Ω`" if `M` grows slowly enough, White and
Domowitz 1984). -/
theorem hac_consistent_trunc {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacTrunc (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_trunc_props.2.2.1
    hack_trunc_props.2.2.2.1 hack_trunc_props.2.2.2.2 hq hq2 hqθ

/-- `hac_consistent` for the Bartlett kernel (6.6.7): the Newey–West estimator is consistent
when `q(n) → ∞` with `q(n)²/n → 0` (Hayashi p. 409). -/
theorem hac_consistent_bartlett {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacBartlett (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_bartlett_props.2.2.1
    hack_bartlett_props.2.2.2.1 hack_bartlett_props.2.2.2.2 hq hq2 hqθ

/-- `hac_consistent` for the quadratic spectral kernel (6.6.9), which uses all `n − 1`
autocovariances (Hayashi p. 410). -/
theorem hac_consistent_qs {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacQS (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_qs_props.2.2.1
    hack_qs_props.2.2.2.1 hack_qs_props.2.2.2.2 hq hq2 hqθ

/-- Hansen, **Theorem 14.34** (p. 484), with the dependence condition of `hac_consistent` in
place of the α-mixing conditions: the Newey–West estimator (14.50) with lag truncation `M(n)`,
`M → ∞` and `M³/n = O(1)`, computed from residuals of a `√n`-consistent estimator
(`√n Σ_c |α̂_c − α_c| = O_p(1)`, which Theorem 14.32 provides), is consistent for the long-run
variance `Ω`. (The rate `M³/n = O(1)` is more than the proof needs: `M²/n → 0` suffices.) -/
theorem theorem_14_34 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {C : ℝ}
    (hM3 : ∀ᶠ n in atTop, (M n : ℝ) ^ 3 ≤ C * n)
    {θ : ℕ → Ω → Fin L → ℝ} (hθ : IsOpOne P (fun n ω => √(n : ℝ) * saL1 (θ n ω))) :
    PlimMat P (fun n ω => hacEst hacBartlett ((M n + 1 : ℕ) : ℝ) (saResid g A X θ n · ω) n)
      (hacLRV P X g) := by
  set q : ℕ → ℝ := fun n => ((M n + 1 : ℕ) : ℝ) with hqdef
  have hMr : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [hqdef]; push_cast; linarith) hMr
  have hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 4 * C / (M n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hM3, hM.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h3 h1 hn1
    have hM1 : (1 : ℝ) ≤ M n := by exact_mod_cast h1
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have hMp : (0 : ℝ) < M n := by linarith
    have hq' : q n ≤ 2 * M n := by simp only [hqdef]; push_cast; linarith
    have hq0 : 0 ≤ q n := by simp only [hqdef]; positivity
    rw [div_le_div_iff₀ hn hMp]
    calc q n ^ 2 * M n ≤ (2 * M n) ^ 2 * M n := by gcongr
      _ = 4 * (M n : ℝ) ^ 3 := by ring
      _ ≤ 4 * C * n := by linarith
  have hratio : Tendsto (fun n => q n / √(n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hq2
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by simp only [hqdef]; positivity)]
  have hprod := stochorder_isop_mul_isOpOne (hacc_tendsto_det (P := P) hratio) hθ
  have hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0 := by
    refine hacc_tendsto_of_abs_le hprod ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hs : √(n : ℝ) ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact_mod_cast hn
    rw [abs_of_nonneg (mul_nonneg (by simp only [hqdef]; positivity) (sa_saL1_nonneg _))]
    exact le_of_eq (by field_simp)
  exact hac_consistent_bartlett hX hst herg hg hA hgL hAL hu2 hc hcum hsum hq hq2 hqθ

/-- The bandwidth conditions are satisfiable: `q(n) = n^{1/4}` has `q(n) → ∞` and
`q(n)²/n = n^{−1/2} → 0`. -/
theorem hacc_rate_instance :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / n) atTop (𝓝 0) := by
  refine ⟨(tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop, ?_⟩
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_sub_one hn0.ne']
  norm_num

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity of the HAC consistency conditions: i.i.d. data

The dependence, moment and summability hypotheses of `hac_consistent` hold for every random
sample (F4's `RandomSample`, i.i.d.) with `E g(X_0) = 0`, `E g_a(X_0)² < ∞` and
`E (g_a g_b)(X_0)² < ∞` (`haci_instance`): the lag products have
`Cov(u_d, u_0) = 0` for `d ≥ 1` (the largest index `d + i` is independent of the other three)
and a variance bounded uniformly in the lag, and `Γ_j = 0` for `j ≥ 1`. Consequently the
Newey–West estimator is consistent for i.i.d. data with growing bandwidth
(`hac_consistent_iid`), which shows `hac_consistent` is not vacuous. Ergodic stationarity of a
random sample is pass 1's `erg_randomSample` (Hansen Theorem 14.4).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Non-vacuity of `hac_consistent`.** For a random sample `X` and measurable `g` with
`E g(X_0) = 0`, `E g_a(X_0)² < ∞` and `E(g_a g_b)(X_0)² < ∞`: the lag products are square
integrable, their autocovariances are bounded by one summable sequence (zero beyond lag `0`),
and `Σ_j |Γ_j(a, b)| < ∞` (`Γ_j = 0` for `j ≥ 1`). -/
theorem haci_instance {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : RandomSample P X) {K : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hmean : ∀ a, ∫ ω, g (X 0 ω) a ∂P = 0) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hg4 : ∀ a b, MemLp (fun ω => g (X 0 ω) a * g (X 0 ω) b) 2 P) :
    (∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) ∧
      (∃ c : ℕ → ℝ, Summable c ∧ ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d) ∧
      ∀ a b, Summable fun j => |gm_autocov P X g j a b| := by
  have hm := hX.measurable
  have hind := hX.indep
  have hst := (erg_randomSample hX).1
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hgt : ∀ t a, Measurable fun ω => g (X t ω) a := fun t a => (hga a).comp (hm t)
  have hid : ∀ t (φ : E → ℝ), Measurable φ →
      IdentDistrib (fun ω => φ (X t ω)) (fun ω => φ (X 0 ω)) P P :=
    fun t φ hφ => (hX.identDistrib t).comp hφ
  have hLt : ∀ t a, MemLp (fun ω => g (X t ω) a) 2 P := fun t a =>
    (hid t _ (hga a)).memLp_iff.2 (hgL a)
  have hEt : ∀ t a, ∫ ω, g (X t ω) a ∂P = 0 := fun t a =>
    ((hid t _ (hga a)).integral_eq).trans (hmean a)
  have hsq : ∀ t a, Integrable (fun ω => g (X t ω) a ^ 2) P := fun t a =>
    (hLt t a).integrable_sq
  have hsqE : ∀ t a, ∫ ω, g (X t ω) a ^ 2 ∂P = ∫ ω, g (X 0 ω) a ^ 2 ∂P := fun t a =>
    (hid t _ ((hga a).pow_const 2)).integral_eq
  have hpair : ∀ s t, s ≠ t → ∀ (φ ψ : E → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (X s ω)) (fun ω => ψ (X t ω)) P := fun s t hst φ ψ hφ hψ =>
    (hind.indepFun hst).comp hφ hψ
  -- (i) the lag products are square integrable
  have hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P := by
    intro i a b
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact hg4 a b
    · have hI := (hpair i 0 (by omega) _ _ ((hga a).pow_const 2)
        ((hga b).pow_const 2)).integrable_mul (hsq i a) (hsq 0 b)
      refine (memLp_two_iff_integrable_sq ((hgt i a).mul (hgt 0 b)).aestronglyMeasurable).2 ?_
      refine hI.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]
      ring
  refine ⟨hu2, ?_, fun a b => ?_⟩
  · -- (ii) the dependence condition
    set C0 : ℝ := ∑ a, ∑ b, (Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
      (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P) with hC0
    have hterm : ∀ a b, 0 ≤ Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P := fun a b =>
      add_nonneg (variance_nonneg _ _)
        (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    have hle_C0 : ∀ a b, Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P ≤ C0 := fun a b =>
      (Finset.single_le_sum (f := fun b => Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P) (fun b _ => hterm a b)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b,
          (Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
            (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P))
          (fun a _ => Finset.sum_nonneg fun b _ => hterm a b) (Finset.mem_univ a))
    refine ⟨fun d => if d = 0 then C0 else 0, ?_, fun i a b d => ?_⟩
    · exact summable_of_ne_finset_zero (s := {0}) fun d hd => by
        simp only [Finset.mem_singleton] at hd
        simp only [hd, ↓reduceIte]
    have hcs := hacc_u_covstat hm hst hg i a b (hu2 i a b)
    have hu0 : haccU X g i a b 0 = fun ω => g (X i ω) a * g (X 0 ω) b := by
      funext ω
      simp [haccU]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, autocov]
      rw [covariance_self (hcs.1 0).aemeasurable, abs_of_nonneg (variance_nonneg _ _)]
      refine le_trans ?_ (hle_C0 a b)
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [hu0]
        exact le_add_of_nonneg_right
          (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      · refine le_add_of_nonneg_of_le (variance_nonneg _ _) ?_
        rw [hu0]
        refine (variance_le_expectation_sq ((hgt i a).mul (hgt 0 b)).aestronglyMeasurable).trans
          (le_of_eq ?_)
        have hind2 := hpair i 0 (by omega) _ _ ((hga a).pow_const 2) ((hga b).pow_const 2)
        simp only [Pi.pow_apply, Pi.mul_apply, mul_pow]
        rw [hind2.integral_fun_mul_eq_mul_integral (hsq i a).aestronglyMeasurable
          (hsq 0 b).aestronglyMeasurable, hsqE i a]
    · simp only [hd, ↓reduceIte]
      rw [abs_eq_zero.2 ?_]
      unfold autocov
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        have hφ : Measurable fun x : E => g x a * g x b := (hga a).mul (hga b)
        have hI := hpair d 0 hd _ _ hφ hφ
        have e1 : haccU X g 0 a b d = fun ω => g (X d ω) a * g (X d ω) b := by
          funext ω; simp [haccU]
        have e0 : haccU X g 0 a b 0 = fun ω => g (X 0 ω) a * g (X 0 ω) b := by
          funext ω; simp [haccU]
        rw [e1, e0]
        refine hI.covariance_eq_zero ?_ (hg4 a b)
        rw [← e1]
        exact hcs.1 d
      · rw [covariance_eq_sub (hcs.1 d) (hcs.1 0)]
        have hmean_d : ∫ ω, haccU X g i a b d ω ∂P = 0 := by
          simp only [haccU]
          rw [(hpair (d + i) d (by omega) _ _ (hga a) (hga b)).integral_fun_mul_eq_mul_integral
            (hgt _ a).aestronglyMeasurable (hgt d b).aestronglyMeasurable, hEt, zero_mul]
        have hS : Disjoint ({d + i} : Finset ℕ) {d, i, 0} := by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hT := hind.indepFun_finset {d + i} {d, i, 0} hS hm
        set φ₁ : (({d + i} : Finset ℕ) → E) → ℝ :=
          fun v => g (v ⟨d + i, Finset.mem_singleton_self _⟩) a with hφ₁
        set φ₂ : (({d, i, 0} : Finset ℕ) → E) → ℝ := fun v =>
          g (v ⟨d, by simp⟩) b * (g (v ⟨i, by simp⟩) a * g (v ⟨0, by simp⟩) b) with hφ₂
        have hm₁ : Measurable φ₁ := (hga a).comp (measurable_pi_apply _)
        have hm₂ : Measurable φ₂ := ((hga b).comp (measurable_pi_apply _)).mul
          (((hga a).comp (measurable_pi_apply _)).mul ((hga b).comp (measurable_pi_apply _)))
        have hI := hT.comp hm₁ hm₂
        have hprod : ∫ ω, (haccU X g i a b d * haccU X g i a b 0) ω ∂P = 0 := by
          have e : haccU X g i a b d * haccU X g i a b 0 =
              (φ₁ ∘ fun ω (j : ({d + i} : Finset ℕ)) => X j ω) *
                (φ₂ ∘ fun ω (j : ({d, i, 0} : Finset ℕ)) => X j ω) := by
            funext ω
            simp only [Pi.mul_apply, Function.comp_apply, haccU, hφ₁, hφ₂, zero_add]
            ring
          rw [e, hI.integral_mul_eq_mul_integral
            (hm₁.comp (measurable_pi_iff.2 fun j => hm j)).aestronglyMeasurable
            (hm₂.comp (measurable_pi_iff.2 fun j => hm j)).aestronglyMeasurable]
          have h1 : ∫ ω, (φ₁ ∘ fun ω (j : ({d + i} : Finset ℕ)) => X j ω) ω ∂P = 0 := by
            simp only [Function.comp_apply, hφ₁]
            exact hEt (d + i) a
          rw [h1, zero_mul]
        rw [hprod, hmean_d, zero_mul, sub_zero]
  · -- (iii) the autocovariances vanish beyond lag 0
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    simp only [Finset.mem_singleton] at hj
    simp only [gm_autocov, Matrix.of_apply, abs_eq_zero]
    rw [(hpair j 0 hj _ _ (hga a) (hga b)).integral_fun_mul_eq_mul_integral
      (hgt j a).aestronglyMeasurable (hgt 0 b).aestronglyMeasurable, hEt, zero_mul]

/-- The Newey–West estimator is consistent for i.i.d. data (`hac_consistent` applied through
`haci_instance`): with `E g(X_0) = 0`, the moment conditions, `q(n) → ∞`, `q(n)²/n → 0` and
`q(n) Σ_c |θ̂_{n,c}| →p 0`, `Ŝ →p S = E(g_t g_t')`. The hypotheses of `hac_consistent` are
therefore jointly satisfiable. -/
theorem hac_consistent_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : RandomSample P X) {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hmean : ∀ a, ∫ ω, g (X 0 ω) a ∂P = 0) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hg4 : ∀ a b, MemLp (fun ω => g (X 0 ω) a * g (X 0 ω) b) 2 P)
    {A : E → Matrix (Fin K) (Fin L) ℝ} (hA : Measurable A)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacBartlett (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) := by
  obtain ⟨hu2, ⟨c, hc, hcum⟩, hsum⟩ := haci_instance hX hg hmean hgL hg4
  obtain ⟨hst, herg⟩ := erg_randomSample hX
  exact hac_consistent_bartlett hX.measurable hst herg hg hA hgL hAL hu2 hc hcum hsum hq hq2 hqθ

end Econometrics.ErgodicStationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The VARHAC estimator (Hayashi §6.6, pp. 410–412)

Den Haan and Levin's VARHAC estimator fits a VAR to `ĝ_t` equation by equation (lag lengths
`p(k)` chosen by BIC (6.6.11)), assembles the coefficient matrices `Φ̂_p` row by row (6.6.13),
the residual variance `Ω̂ = (1/n) Σ ê_t ê_t'` (6.6.14), and sets
`Ŝ = (I − Σ_p Φ̂_p)⁻¹ Ω̂ (I − Σ_p Φ̂_p')⁻¹` (6.6.15), the long-run variance of the fitted VAR
((6.3.16) at `z = 1`).

* `varhacBIC` (6.6.11), `varhacPhi` (6.6.13) with `varhac_phi_eq_zero` (rows beyond `p(k)` are
  zero, so `Φ̂_p = 0` for `p > P = max_k p(k)`), `varhacOmega` (6.6.14) and `varhacS` (6.6.15).
* `varhac_omega_posSemidef`: `Ω̂` is positive semidefinite; `varhac_posSemidef`: `Ŝ` is positive
  semidefinite whenever `Ω̂` is, for any `Φ̂_p` ("positive semidefinite by construction",
  p. 412); `varhac_est_posSemidef` combines the two.
* Population counterpart: for a VAR(p) with stable companion matrix (pass 3's `varCompanion`,
  `varPsi`), `(I − Σ Φ_p) Ψ(1) = I` with `Ψ(1) = Σ_j Ψ_j` (`varhac_psi_sum_mul`), and the long-run
  variance of the stationary solution `y_t = μ + Σ_j Ψ_j ε_{t−j}` is
  `Γ₀ + Σ_{j≥1} (Γ_j + Γ_j') = (I − ΣΦ_p)⁻¹ Ω (I − ΣΦ_p')⁻¹` (`varhac_lrv`), i.e. the population
  `Ŝ` of (6.6.15) is the long-run variance `S` (6.6.1) of a stable VAR; `varhac_tsum_split`
  is the double-series rearrangement behind it.

The consistency rates of VARHAC (Den Haan–Levin, p. 412) are cited by Hayashi and not
formalised.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Matrix

/-! ### The estimator -/

/-- Hayashi, **(6.6.11)** (p. 411): the BIC for the `k`-th VAR equation with `p` lags,
`log(SSR_p^{(k)}/n) + pK log(n)/n`. -/
noncomputable def varhacBIC (SSR : ℝ) (p K n : ℕ) : ℝ :=
  Real.log (SSR / n) + p * K * Real.log n / n

/-- Hayashi, **(6.6.13)** (p. 412): the `k`-th row of `Φ̂_p` is the OLS coefficient row
`φ̂_p^{(k)}` for `1 ≤ p ≤ p(k)` and zero for `p(k) < p`. -/
noncomputable def varhacPhi {K : ℕ} (φ : Fin K → ℕ → Fin K → ℝ) (plen : Fin K → ℕ) (p : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l => if p ≤ plen k then φ k p l else 0

/-- Hayashi, p. 412: `Φ̂_p = 0` beyond `P = max_k p(k)`. -/
theorem varhac_phi_eq_zero {K : ℕ} (φ : Fin K → ℕ → Fin K → ℝ) (plen : Fin K → ℕ) {p : ℕ}
    (hp : ∀ k, plen k < p) : varhacPhi φ plen p = 0 := by
  ext k l
  simp [varhacPhi, not_le.2 (hp k)]

/-- Hayashi, **(6.6.14)** (p. 412): the VAR residual variance
`Ω̂ = (1/n) Σ_{t=p_max+1}^n ê_t ê_t'` (indices `t = p_max, …, n − 1` here). -/
noncomputable def varhacOmega {K : ℕ} (e : ℕ → Fin K → ℝ) (pmax n : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.Ico pmax n, vecMulVec (e t) (e t)

/-- Hayashi, **(6.6.15)** (p. 412): `Ŝ = [I − Σ_{p=1}^P Φ̂_p]⁻¹ Ω̂ [I − Σ_{p=1}^P Φ̂_p']⁻¹`. -/
noncomputable def varhacS {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    (Ω : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - ∑ p ∈ Finset.Icc 1 P, Φ p)⁻¹ * Ω * (1 - ∑ p ∈ Finset.Icc 1 P, (Φ p)ᵀ)⁻¹

/-- `Ω̂ = (1/n) Σ ê_t ê_t'` is positive semidefinite. -/
theorem varhac_omega_posSemidef {K : ℕ} (e : ℕ → Fin K → ℝ) (pmax n : ℕ) :
    (varhacOmega e pmax n).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun t _ => ?_) (by positivity)
  have h := posSemidef_vecMulVec_self_star (e t)
  simpa [star_trivial] using h

/-- Hayashi, p. 412: "this VARHAC estimator is positive semidefinite by construction": for any
`Φ̂_p` and positive semidefinite `Ω̂`, `(I − ΣΦ̂_p)⁻¹ Ω̂ (I − ΣΦ̂_p')⁻¹` is positive semidefinite
(it is `B Ω̂ B'` with `B = (I − ΣΦ̂_p)⁻¹`, since `(I − ΣΦ̂_p')⁻¹ = ((I − ΣΦ̂_p)⁻¹)'`). -/
theorem varhac_posSemidef {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    {Ω : Matrix (Fin K) (Fin K) ℝ} (hΩ : Ω.PosSemidef) : (varhacS Φ P Ω).PosSemidef := by
  have hT : (1 - ∑ p ∈ Finset.Icc 1 P, (Φ p)ᵀ)⁻¹ = ((1 - ∑ p ∈ Finset.Icc 1 P, Φ p)⁻¹)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_sub,
      transpose_one, transpose_sum]
  rw [varhacS, hT]
  exact hΩ.mul_mul_conjTranspose_same _

/-- The VARHAC estimator (6.6.15) built from the residual variance (6.6.14) is positive
semidefinite in every sample. -/
theorem varhac_est_posSemidef {K : ℕ} (Φ : ℕ → Matrix (Fin K) (Fin K) ℝ) (P : ℕ)
    (e : ℕ → Fin K → ℝ) (pmax n : ℕ) : (varhacS Φ P (varhacOmega e pmax n)).PosSemidef :=
  varhac_posSemidef Φ P (varhac_omega_posSemidef e pmax n)

/-! ### The population counterpart -/

/-- Rearranging an absolutely convergent double series over `ℕ × ℕ` into the diagonal, the
part below it and the part above it:
`Σ_{m,k} F(m,k) = Σ_k F(k,k) + Σ_j Σ_k F(j+1+k, k) + Σ_j Σ_k F(k, j+1+k)`. -/
theorem varhac_tsum_split (F : ℕ × ℕ → ℝ) (hF : Summable F) :
    ∑' p, F p = ∑' k, F (k, k) + (∑' j, ∑' k, F (j + 1 + k, k) + ∑' j, ∑' k, F (k, j + 1 + k)) := by
  let e : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ :=
    { toFun := Sum.elim (fun k => (k, k))
        (Sum.elim (fun p => (p.1 + 1 + p.2, p.2)) (fun p => (p.2, p.1 + 1 + p.2)))
      invFun := fun p => if p.1 = p.2 then Sum.inl p.1
        else if p.2 < p.1 then Sum.inr (Sum.inl (p.1 - p.2 - 1, p.2))
        else Sum.inr (Sum.inr (p.2 - p.1 - 1, p.1))
      left_inv := by
        rintro (k | ⟨j, k⟩ | ⟨j, k⟩)
        · simp
        · simp only [Sum.elim_inr, Sum.elim_inl]
          have h1 : ¬ j + 1 + k = k := by omega
          have h2 : k < j + 1 + k := by omega
          simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true]
          omega
        · simp only [Sum.elim_inr]
          have h1 : ¬ k = j + 1 + k := by omega
          have h2 : ¬ j + 1 + k < k := by omega
          simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
          omega
      right_inv := by
        rintro ⟨m, k⟩
        by_cases h1 : m = k
        · subst h1
          simp
        · by_cases h2 : k < m
          · simp only [h1, h2, ↓reduceIte, Sum.elim_inr, Sum.elim_inl, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
          · simp only [h1, h2, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]
            exact ⟨trivial, by omega⟩ }
  have hFe : Summable (F ∘ e) := hF.comp_injective e.injective
  have h1 : Summable ((F ∘ e) ∘ Sum.inl) := hFe.comp_injective Sum.inl_injective
  have h2 : Summable ((F ∘ e) ∘ Sum.inr) := hFe.comp_injective Sum.inr_injective
  have h21 : Summable (((F ∘ e) ∘ Sum.inr) ∘ Sum.inl) := h2.comp_injective Sum.inl_injective
  have h22 : Summable (((F ∘ e) ∘ Sum.inr) ∘ Sum.inr) := h2.comp_injective Sum.inr_injective
  have hp1 : Summable fun p : ℕ × ℕ => F (p.1 + 1 + p.2, p.2) := h21
  have hp2 : Summable fun p : ℕ × ℕ => F (p.2, p.1 + 1 + p.2) := h22
  rw [← e.tsum_eq F]
  change ∑' x, (F ∘ e) x = _
  rw [h1.tsum_sum h2]
  change ∑' k, F (k, k) + ∑' x, ((F ∘ e) ∘ Sum.inr) x = _
  rw [h21.tsum_sum h22]
  change ∑' k, F (k, k) + (∑' p : ℕ × ℕ, F (p.1 + 1 + p.2, p.2) +
    ∑' p : ℕ × ℕ, F (p.2, p.1 + 1 + p.2)) = _
  rw [hp1.tsum_prod' fun j => hp1.comp_injective (i := fun k : ℕ => (j, k)) fun a b h => by
      simpa using h,
    hp2.tsum_prod' fun j => hp2.comp_injective (i := fun k : ℕ => (j, k)) fun a b h => by
      simpa using h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The MA(∞) coefficients of a stable VAR(p) are summable as matrices. -/
theorem varhac_psi_summable {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b|) : Summable (varPsi q Φ) :=
  Pi.summable.2 fun a => Pi.summable.2 fun b => (hΨ a b).of_abs

/-- Hayashi (6.3.5)–(6.3.6) at `z = 1`: for a VAR(p) with absolutely summable MA(∞)
coefficients, `Ψ(1) = Σ_j Ψ_j` satisfies `(I − Σ_{i=1}^p Φ_i) Ψ(1) = I`, so
`Ψ(1) = (I − Σ_i Φ_i)⁻¹`. -/
theorem varhac_psi_sum_mul {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b|) :
    (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * ∑' j, varPsi q Φ j = 1 ∧
      (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ = ∑' j, varPsi q Φ j := by
  have hs := varhac_psi_summable hΨ
  set s := ∑' j, varPsi q Φ j with hsdef
  have hterm : ∀ i, ∑' j, (if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0) =
      Φ (i + 1) * s := by
    intro i
    have hshift : (fun j => (if i ≤ j + i then Φ (i + 1) * varPsi q Φ (j + i - i) else 0)) =
        fun j => Φ (i + 1) * varPsi q Φ j := by
      funext j
      simp
    have hsum : Summable fun j => (if i ≤ j then Φ (i + 1) * varPsi q Φ (j - i) else 0) := by
      refine (summable_nat_add_iff i).1 ?_
      rw [hshift]
      exact hs.mul_left _
    rw [← hsum.sum_add_tsum_nat_add i, hshift, hs.tsum_mul_left]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [show ¬ i ≤ j from by simpa using hj], zero_add]
  have hsucc : ∑' j, varPsi q Φ (j + 1) = (∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * s := by
    simp_rw [var_psi_succ]
    rw [Summable.tsum_finsetSum fun i _ => ?_, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun i _ => hterm i
    · refine (summable_nat_add_iff i).1 ?_
      have hshift : (fun j => (if i ≤ j + i then Φ (i + 1) * varPsi q Φ (j + i - i) else 0)) =
          fun j => Φ (i + 1) * varPsi q Φ j := by
        funext j
        simp
      rw [hshift]
      exact hs.mul_left _
  have h1 : (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) * s = 1 := by
    have hz := hs.tsum_eq_zero_add
    rw [← hsdef, var_psi_zero, hsucc] at hz
    rw [sub_mul, one_mul]
    nth_rewrite 1 [hz]
    abel
  exact ⟨h1, Matrix.inv_eq_right_inv h1⟩

/-- Hayashi, (6.3.16) at `z = 1` and (6.6.15) in the population: for a VAR(p) with stable
companion matrix and white-noise innovations with variance `Ω`, the long-run variance of the
stationary solution `y_t = μ + Σ_j Ψ_j ε_{t−j}` is
`Γ₀ + Σ_{j≥1} (Γ_j + Γ_j') = (I − Σ_{i=1}^p Φ_i)⁻¹ Ω (I − Σ_{i=1}^p Φ_i')⁻¹`, i.e. the population
VARHAC matrix is the long-run variance `S` of (6.6.1). -/
theorem varhac_lrv {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) (a c : ι) :
    autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((0 : ℕ) : ℤ) a c +
      ∑' j : ℕ, (autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) a c +
        autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) c a) =
      ((1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ * autocovMat P ε 0 *
        (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1))ᵀ)⁻¹) a c := by
  obtain ⟨hΨ, -, hcov, hsumΓ⟩ := var_stationary hst h μ
  obtain ⟨-, hinv⟩ := varhac_psi_sum_mul hΨ
  set Ψ := varPsi q Φ with hΨdef
  set Om := autocovMat P ε 0 with hOm
  set s := ∑' j, Ψ j with hsdef
  have hs : Summable Ψ := varhac_psi_summable hΨ
  have hOmT : Omᵀ = Om := by
    rw [hOm, autocovMat, ← covstat_crossCov_swap]
  have hinvT : (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1))ᵀ)⁻¹ = sᵀ := by
    rw [← transpose_one, ← transpose_sum, ← transpose_sub, ← transpose_nonsing_inv, hinv]
  rw [hinv, hinvT]
  -- the double series
  set F : ℕ × ℕ → ℝ := fun p => (Ψ p.1 * Om * (Ψ p.2)ᵀ) a c with hF
  have hFe : ∀ p : ℕ × ℕ, F p = ∑ y, ∑ x, Om x y * (Ψ p.1 a x * Ψ p.2 c y) := by
    intro p
    simp only [hF, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hprod : ∀ x y, Summable fun p : ℕ × ℕ => Ψ p.1 a x * Ψ p.2 c y := fun x y =>
    summable_mul_of_summable_norm (f := fun m => Ψ m a x) (g := fun k => Ψ k c y)
      (by simpa [Real.norm_eq_abs] using hΨ a x) (by simpa [Real.norm_eq_abs] using hΨ c y)
  have hFs : Summable F := by
    have : Summable fun p : ℕ × ℕ => ∑ y, ∑ x, Om x y * (Ψ p.1 a x * Ψ p.2 c y) :=
      summable_sum fun y _ => summable_sum fun x _ => (hprod x y).mul_left _
    exact this.congr fun p => (hFe p).symm
  have hval : ∑' p, F p = (s * Om * sᵀ) a c := by
    simp_rw [hFe]
    rw [Summable.tsum_finsetSum fun y _ => summable_sum fun x _ => (hprod x y).mul_left _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Summable.tsum_finsetSum fun x _ => (hprod x y).mul_left _]
    refine Finset.sum_congr rfl fun x _ => ?_
    have happ : ∀ a' x', s a' x' = ∑' m, Ψ m a' x' := fun a' x' => by
      have h1 : (∑' j, (Ψ j : ι → ι → ℝ)) a' = ∑' j, (Ψ j : ι → ι → ℝ) a' := Pi.tsum_apply hs
      have h2 : (∑' j, (Ψ j : ι → ι → ℝ) a') x' = ∑' j, Ψ j a' x' :=
        Pi.tsum_apply (Pi.summable.1 hs a')
      exact (congrFun h1 x').trans h2
    have hsa := happ a x
    have hsc := happ c y
    rw [hsa, hsc, tsum_mul_left, show (∑' m, Ψ m a x) * Om x y * ∑' k, Ψ k c y =
      Om x y * ((∑' m, Ψ m a x) * ∑' k, Ψ k c y) by ring, tsum_mul_tsum_of_summable_norm
      (f := fun m => Ψ m a x) (g := fun k => Ψ k c y)
      (by simpa [Real.norm_eq_abs] using hΨ a x) (by simpa [Real.norm_eq_abs] using hΨ c y)]
  rw [← hval, varhac_tsum_split F hFs]
  have hd : ∑' k, F (k, k) = autocovMat P (vmaInf P μ Ψ ε h.1.1) ((0 : ℕ) : ℤ) a c := by
    rw [hcov 0 a c]
    exact tsum_congr fun k => by simp [hF]
  have hu : ∀ j, ∑' k, F (j + 1 + k, k) =
      autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) a c := fun j => by
    rw [hcov (j + 1) a c]
  have hl : ∀ j, ∑' k, F (k, j + 1 + k) =
      autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) c a := fun j => by
    rw [hcov (j + 1) c a]
    refine tsum_congr fun k => ?_
    simp only [hF]
    rw [← Matrix.transpose_apply (Ψ (j + 1 + k) * Om * (Ψ k)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hOmT, Matrix.mul_assoc]
  have hS1 : Summable fun j : ℕ => autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) a c :=
    ((summable_nat_add_iff 1).2 (hsumΓ a c)).of_abs
  have hS2 : Summable fun j : ℕ => autocovMat P (vmaInf P μ Ψ ε h.1.1) ((j + 1 : ℕ) : ℤ) c a :=
    ((summable_nat_add_iff 1).2 (hsumΓ c a)).of_abs
  rw [hd, tsum_congr hu, tsum_congr hl, hS1.tsum_add hS2]

end Econometrics.ErgodicStationary

set_option linter.style.longLine false
#print axioms Econometrics.ErgodicStationary.procPath
#print axioms Econometrics.ErgodicStationary.tshift
#print axioms Econometrics.ErgodicStationary.procPath_apply
#print axioms Econometrics.ErgodicStationary.tshift_apply
#print axioms Econometrics.ErgodicStationary.tshift_procPath
#print axioms Econometrics.ErgodicStationary.tshift_eq_shift
#print axioms Econometrics.ErgodicStationary.procLaw
#print axioms Econometrics.ErgodicStationary.measurable_procPath
#print axioms Econometrics.ErgodicStationary.measurable_tshift
#print axioms Econometrics.ErgodicStationary.isProbabilityMeasure_procLaw
#print axioms Econometrics.ErgodicStationary.procLaw_eq_pathLaw
#print axioms Econometrics.ErgodicStationary.IsStrictlyStationary
#print axioms Econometrics.ErgodicStationary.stat_map_restrict
#print axioms Econometrics.ErgodicStationary.isStrictlyStationary_iff_map_tshift
#print axioms Econometrics.ErgodicStationary.measurePreserving_tshift
#print axioms Econometrics.ErgodicStationary.isStrictlyStationary_tshift_coord
#print axioms Econometrics.ErgodicStationary.isStrictlyStationary_iff_isStationary
#print axioms Econometrics.ErgodicStationary.stat_identDistrib
#print axioms Econometrics.ErgodicStationary.stat_map_pair
#print axioms Econometrics.ErgodicStationary.stat_factor
#print axioms Econometrics.ErgodicStationary.stat_comp
#print axioms Econometrics.ErgodicStationary.stat_comp_future
#print axioms Econometrics.ErgodicStationary.pastPath
#print axioms Econometrics.ErgodicStationary.theorem_14_2
#print axioms Econometrics.ErgodicStationary.theorem_14_1
#print axioms Econometrics.ErgodicStationary.stat_randomSample
#print axioms Econometrics.ErgodicStationary.stat_const
#print axioms Econometrics.ErgodicStationary.stat_example_2_3
#print axioms Econometrics.ErgodicStationary.stat_neg_one_pow_mul
#print axioms Econometrics.ErgodicStationary.stat_not_id
#print axioms Econometrics.ErgodicStationary.stat_not_neg_one_pow
#print axioms Econometrics.ErgodicStationary.stat_not_cos
#print axioms Econometrics.ErgodicStationary.stat_cos_two_pi_mul
#print axioms Econometrics.ErgodicStationary.IsCovStationary
#print axioms Econometrics.ErgodicStationary.autocov
#print axioms Econometrics.ErgodicStationary.autocorr
#print axioms Econometrics.ErgodicStationary.crossCov
#print axioms Econometrics.ErgodicStationary.IsCovStationaryVec
#print axioms Econometrics.ErgodicStationary.autocovMat
#print axioms Econometrics.ErgodicStationary.IsWhiteNoise
#print axioms Econometrics.ErgodicStationary.covstat_crossCov_swap
#print axioms Econometrics.ErgodicStationary.covstat_crossCov_eq
#print axioms Econometrics.ErgodicStationary.eq_2_2_1
#print axioms Econometrics.ErgodicStationary.covstat_crossCov_lead
#print axioms Econometrics.ErgodicStationary.eq_2_2_2
#print axioms Econometrics.ErgodicStationary.covstat_autocorr_neg
#print axioms Econometrics.ErgodicStationary.covstat_autocorr_zero
#print axioms Econometrics.ErgodicStationary.covstat_toeplitz
#print axioms Econometrics.ErgodicStationary.covstat_covariance_comp
#print axioms Econometrics.ErgodicStationary.covstat_of_stationary
#print axioms Econometrics.ErgodicStationary.covstat_measurable_coord
#print axioms Econometrics.ErgodicStationary.covstat_vec_of_stationary
#print axioms Econometrics.ErgodicStationary.covstat_whiteNoise_of_iid
#print axioms Econometrics.ErgodicStationary.covstat_const_autocov
#print axioms Econometrics.ErgodicStationary.IsErgodicProc
#print axioms Econometrics.ErgodicStationary.erg_preimage_tshift_of_one
#print axioms Econometrics.ErgodicStationary.erg_iff_shift_one
#print axioms Econometrics.ErgodicStationary.erg_iff_isErgodicProcess
#print axioms Econometrics.ErgodicStationary.erg_iff_ergodic
#print axioms Econometrics.ErgodicStationary.erg_factor
#print axioms Econometrics.ErgodicStationary.theorem_14_5
#print axioms Econometrics.ErgodicStationary.erg_comp
#print axioms Econometrics.ErgodicStationary.erg_comp_future
#print axioms Econometrics.ErgodicStationary.erg_comp_window
#print axioms Econometrics.ErgodicStationary.erg_preimage_tshift_int
#print axioms Econometrics.ErgodicStationary.erg_restrict_comm
#print axioms Econometrics.ErgodicStationary.stat_restrict
#print axioms Econometrics.ErgodicStationary.erg_restrict
#print axioms Econometrics.ErgodicStationary.theorem_14_4
#print axioms Econometrics.ErgodicStationary.erg_randomSample
#print axioms Econometrics.ErgodicStationary.erg_not_const
#print axioms Econometrics.ErgodicStationary.IsHayashiErgodic
#print axioms Econometrics.ErgodicStationary.erg_abs_measureReal_sub_le
#print axioms Econometrics.ErgodicStationary.erg_abs_sub_inter_preimage_le
#print axioms Econometrics.ErgodicStationary.erg_of_isHayashiErgodic
#print axioms Econometrics.ErgodicStationary.ergCexMeasure
#print axioms Econometrics.ErgodicStationary.erg_cex_isProbabilityMeasure
#print axioms Econometrics.ErgodicStationary.erg_cex_integral
#print axioms Econometrics.ErgodicStationary.ergCexProc
#print axioms Econometrics.ErgodicStationary.erg_cex_shift
#print axioms Econometrics.ErgodicStationary.erg_hayashi_strictly_stronger
#print axioms Econometrics.ErgodicStationary.ergthm_iterate_tshift
#print axioms Econometrics.ErgodicStationary.ergthm_herg
#print axioms Econometrics.ErgodicStationary.ergthm_path
#print axioms Econometrics.ErgodicStationary.ergthm_path_L1
#print axioms Econometrics.ErgodicStationary.ergthm_ae
#print axioms Econometrics.ErgodicStationary.ergthm_tendstoInMeasure
#print axioms Econometrics.ErgodicStationary.ergthm_L1
#print axioms Econometrics.ErgodicStationary.ergthm_comp
#print axioms Econometrics.ErgodicStationary.ergthm_sampleMean_apply
#print axioms Econometrics.ErgodicStationary.ergthm_vec_ae
#print axioms Econometrics.ErgodicStationary.ergthm_norm_le_sum
#print axioms Econometrics.ErgodicStationary.theorem_14_9
#print axioms Econometrics.ErgodicStationary.ergthm_second_moment
#print axioms Econometrics.ErgodicStationary.ergthm_lag_moment
#print axioms Econometrics.ErgodicStationary.ergthm_tendsto_trunc
#print axioms Econometrics.ErgodicStationary.ergthm_autocov_comp
#print axioms Econometrics.ErgodicStationary.ergthm_autocov
#print axioms Econometrics.ErgodicStationary.ergthm_autocorr
#print axioms Econometrics.ErgodicStationary.ergthm_autocovMat
#print axioms Econometrics.ErgodicStationary.ergthm_indicator_comp
#print axioms Econometrics.ErgodicStationary.theorem_14_8
#print axioms Econometrics.ErgodicStationary.varmean_double_sum
#print axioms Econometrics.ErgodicStationary.eq_14_8
#print axioms Econometrics.ErgodicStationary.varmean_sq_avg_le
#print axioms Econometrics.ErgodicStationary.varmean_tendsto_sq_zero
#print axioms Econometrics.ErgodicStationary.varmean_tendsto_sq
#print axioms Econometrics.ErgodicStationary.varmean_two_abs_mul_le
#print axioms Econometrics.ErgodicStationary.theorem_14_7
#print axioms Econometrics.ErgodicStationary.IsMDS
#print axioms Econometrics.ErgodicStationary.IsMDSVec
#print axioms Econometrics.ErgodicStationary.pastFiltration
#print axioms Econometrics.ErgodicStationary.mds_measurable_pastFiltration
#print axioms Econometrics.ErgodicStationary.mds_measurable_pastFiltration_lt
#print axioms Econometrics.ErgodicStationary.IsHomoskedasticMDS
#print axioms Econometrics.ErgodicStationary.mds_integral_eq_zero
#print axioms Econometrics.ErgodicStationary.mds_of_le
#print axioms Econometrics.ErgodicStationary.mds_own_past
#print axioms Econometrics.ErgodicStationary.theorem_14_10
#print axioms Econometrics.ErgodicStationary.mds_covariance_eq_zero
#print axioms Econometrics.ErgodicStationary.mds_vec_uncorrelated
#print axioms Econometrics.ErgodicStationary.mds_mul_predictable
#print axioms Econometrics.ErgodicStationary.mds_sq_sub_condExp
#print axioms Econometrics.ErgodicStationary.mds_of_indep_mul
#print axioms Econometrics.ErgodicStationary.mds_condExp_sq_indep_mul
#print axioms Econometrics.ErgodicStationary.mds_of_iid
#print axioms Econometrics.ErgodicStationary.mds_homoskedastic_of_iid
#print axioms Econometrics.ErgodicStationary.mdsNextFiltration
#print axioms Econometrics.ErgodicStationary.mds_review_2_2_7
#print axioms Econometrics.ErgodicStationary.mds_arch_condExp
#print axioms Econometrics.ErgodicStationary.mds_arch_condExp_sq
#print axioms Econometrics.ErgodicStationary.mds_arch_second_moment
#print axioms Econometrics.ErgodicStationary.mds_arch_instance
#print axioms Econometrics.ErgodicStationary.mds_partialSum_martingale
#print axioms Econometrics.ErgodicStationary.mds_of_martingale
#print axioms Econometrics.ErgodicStationary.mds_review_2_2_3
#print axioms Econometrics.ErgodicStationary.mds_review_2_2_8
#print axioms Econometrics.ErgodicStationary.randomWalk
#print axioms Econometrics.ErgodicStationary.mds_randomWalk_martingale
#print axioms Econometrics.ErgodicStationary.mds_randomWalk_variance
#print axioms Econometrics.ErgodicStationary.mds_randomWalk_not_stationary
#print axioms Econometrics.ErgodicStationary.mds_whiteNoise
#print axioms Econometrics.ErgodicStationary.mds_stationary_of_iid
#print axioms Econometrics.ErgodicStationary.mdsclt_comb
#print axioms Econometrics.ErgodicStationary.mdsclt_scalar
#print axioms Econometrics.ErgodicStationary.mdsclt_covMat_eq
#print axioms Econometrics.ErgodicStationary.theorem_14_11
#print axioms Econometrics.ErgodicStationary.mdsclt_billingsley
#print axioms Econometrics.ErgodicStationary.mdsclt_review_2_2_9
#print axioms Econometrics.ErgodicStationary.filtConv
#print axioms Econometrics.ErgodicStationary.filtOne
#print axioms Econometrics.ErgodicStationary.filtInv
#print axioms Econometrics.ErgodicStationary.filt_coeff_mul
#print axioms Econometrics.ErgodicStationary.filt_mk_conv
#print axioms Econometrics.ErgodicStationary.filt_mk_one
#print axioms Econometrics.ErgodicStationary.filt_conv_comm
#print axioms Econometrics.ErgodicStationary.filt_conv_assoc
#print axioms Econometrics.ErgodicStationary.filt_summable_conv
#print axioms Econometrics.ErgodicStationary.filt_tsum_conv
#print axioms Econometrics.ErgodicStationary.eq_6_1_14
#print axioms Econometrics.ErgodicStationary.eq_6_1_15a
#print axioms Econometrics.ErgodicStationary.filt_mk_inv
#print axioms Econometrics.ErgodicStationary.filt_inv_unique
#print axioms Econometrics.ErgodicStationary.eq_6_1_15b
#print axioms Econometrics.ErgodicStationary.filt_one_sub_mul_geom
#print axioms Econometrics.ErgodicStationary.arLag
#print axioms Econometrics.ErgodicStationary.arPoly
#print axioms Econometrics.ErgodicStationary.IsStableAR
#print axioms Econometrics.ErgodicStationary.filt_arPoly_coeff
#print axioms Econometrics.ErgodicStationary.filt_arPoly_eval
#print axioms Econometrics.ErgodicStationary.filt_arPoly_natDegree
#print axioms Econometrics.ErgodicStationary.eq_6_1_16
#print axioms Econometrics.ErgodicStationary.eq_6_1_17
#print axioms Econometrics.ErgodicStationary.filt_conv_ar1_geom
#print axioms Econometrics.ErgodicStationary.eq_6_1_20
#print axioms Econometrics.ErgodicStationary.filt_inv_one_sub_lag
#print axioms Econometrics.ErgodicStationary.eq_6_1_18'
#print axioms Econometrics.ErgodicStationary.filt_coeff_prod_geom_le
#print axioms Econometrics.ErgodicStationary.filt_prod_X_sub_C
#print axioms Econometrics.ErgodicStationary.filt_inv_coeff_bound
#print axioms Econometrics.ErgodicStationary.filt_exists_lam
#print axioms Econometrics.ErgodicStationary.filt_pow_mul_lt_geom
#print axioms Econometrics.ErgodicStationary.exercise_6_4_c
#print axioms Econometrics.ErgodicStationary.theorem_14_24
#print axioms Econometrics.ErgodicStationary.prop_6_3
#print axioms Econometrics.ErgodicStationary.maLag
#print axioms Econometrics.ErgodicStationary.filt_conv_geom_bound
#print axioms Econometrics.ErgodicStationary.filt_arma_geom
#print axioms Econometrics.ErgodicStationary.filt_arma_bound
#print axioms Econometrics.ErgodicStationary.filt_ar1_geom
#print axioms Econometrics.ErgodicStationary.filt_ar1_b_neg
#print axioms Econometrics.ErgodicStationary.linFilt
#print axioms Econometrics.ErgodicStationary.linproc_summable
#print axioms Econometrics.ErgodicStationary.linproc_norm_le
#print axioms Econometrics.ErgodicStationary.linproc_inner_left
#print axioms Econometrics.ErgodicStationary.linproc_inner_right
#print axioms Econometrics.ErgodicStationary.linproc_inner
#print axioms Econometrics.ErgodicStationary.linproc_tsum_antidiagonal
#print axioms Econometrics.ErgodicStationary.eq_6_1_13
#print axioms Econometrics.ErgodicStationary.linproc_inner_eq_integral
#print axioms Econometrics.ErgodicStationary.linproc_norm_sq_eq_integral
#print axioms Econometrics.ErgodicStationary.l2One
#print axioms Econometrics.ErgodicStationary.linproc_integral_eq_inner_one
#print axioms Econometrics.ErgodicStationary.centLift
#print axioms Econometrics.ErgodicStationary.linproc_centLift_ae
#print axioms Econometrics.ErgodicStationary.linproc_gram
#print axioms Econometrics.ErgodicStationary.linproc_centLift_inner_one
#print axioms Econometrics.ErgodicStationary.linproc_norm_centLift
#print axioms Econometrics.ErgodicStationary.linproc_cov_const_add
#print axioms Econometrics.ErgodicStationary.linproc_coe_partial
#print axioms Econometrics.ErgodicStationary.linproc_tendsto_sq
#print axioms Econometrics.ErgodicStationary.linproc_tendsto_sq_add
#print axioms Econometrics.ErgodicStationary.filterProc
#print axioms Econometrics.ErgodicStationary.linproc_filterProc_memLp
#print axioms Econometrics.ErgodicStationary.linproc_summable_centLift
#print axioms Econometrics.ErgodicStationary.linproc_linFilt_inner_one
#print axioms Econometrics.ErgodicStationary.linproc_cov_filt
#print axioms Econometrics.ErgodicStationary.exercise_6_3_b
#print axioms Econometrics.ErgodicStationary.prop_6_2_a
#print axioms Econometrics.ErgodicStationary.linproc_cov_eq_autocov
#print axioms Econometrics.ErgodicStationary.exercise_6_3_a
#print axioms Econometrics.ErgodicStationary.linproc_abs_tsum_le
#print axioms Econometrics.ErgodicStationary.prop_6_2_b
#print axioms Econometrics.ErgodicStationary.maInf
#print axioms Econometrics.ErgodicStationary.linproc_tsum_shift
#print axioms Econometrics.ErgodicStationary.linproc_wn_inner
#print axioms Econometrics.ErgodicStationary.linproc_wn_centLift
#print axioms Econometrics.ErgodicStationary.linproc_wn_var_nonneg
#print axioms Econometrics.ErgodicStationary.linproc_wn_summable_sq
#print axioms Econometrics.ErgodicStationary.linproc_ma_core
#print axioms Econometrics.ErgodicStationary.prop_6_1_a
#print axioms Econometrics.ErgodicStationary.prop_6_1_b
#print axioms Econometrics.ErgodicStationary.linproc_ma_sq_summable
#print axioms Econometrics.ErgodicStationary.linproc_summable_shift_prod
#print axioms Econometrics.ErgodicStationary.prop_6_1_c
#print axioms Econometrics.ErgodicStationary.linproc_sq_summable_not_abs
#print axioms Econometrics.ErgodicStationary.eq_6_1_2
#print axioms Econometrics.ErgodicStationary.exercise_6_1
#print axioms Econometrics.ErgodicStationary.asFilt
#print axioms Econometrics.ErgodicStationary.as_asFilt_eq_past
#print axioms Econometrics.ErgodicStationary.as_measurable_ennreal_tsum
#print axioms Econometrics.ErgodicStationary.as_measurable_tsum
#print axioms Econometrics.ErgodicStationary.as_measurable_coeff
#print axioms Econometrics.ErgodicStationary.theorem_14_3
#print axioms Econometrics.ErgodicStationary.theorem_14_6
#print axioms Econometrics.ErgodicStationary.as_iid_int
#print axioms Econometrics.ErgodicStationary.as_ae_eq_of_ms
#print axioms Econometrics.ErgodicStationary.prop_6_1_d
#print axioms Econometrics.ErgodicStationary.as_gaussian_iid
#print axioms Econometrics.ErgodicStationary.as_gaussian_whiteNoise
#print axioms Econometrics.ErgodicStationary.as_sq_summable_cex
#print axioms Econometrics.ErgodicStationary.arma_linFilt_eq_sum
#print axioms Econometrics.ErgodicStationary.arma_summable_of_finite
#print axioms Econometrics.ErgodicStationary.arma_linFilt_one
#print axioms Econometrics.ErgodicStationary.arma_conv_one_left
#print axioms Econometrics.ErgodicStationary.arma_arLag_zero
#print axioms Econometrics.ErgodicStationary.arma_maLag_zero
#print axioms Econometrics.ErgodicStationary.arma_maLag_zero_eq
#print axioms Econometrics.ErgodicStationary.arma_sum_Icc
#print axioms Econometrics.ErgodicStationary.arma_phi_one_ne_zero
#print axioms Econometrics.ErgodicStationary.armaCoeff
#print axioms Econometrics.ErgodicStationary.arma_conv_arLag_coeff
#print axioms Econometrics.ErgodicStationary.arma_conv_inv_arLag
#print axioms Econometrics.ErgodicStationary.arma_summable_coeff
#print axioms Econometrics.ErgodicStationary.arma_coe_sum
#print axioms Econometrics.ErgodicStationary.arma_arLag_sum
#print axioms Econometrics.ErgodicStationary.IsARMASolution
#print axioms Econometrics.ErgodicStationary.arma_mean_of_solution
#print axioms Econometrics.ErgodicStationary.arma_coeff_ar
#print axioms Econometrics.ErgodicStationary.prop_6_5_a
#print axioms Econometrics.ErgodicStationary.prop_6_5_b
#print axioms Econometrics.ErgodicStationary.prop_6_5_c
#print axioms Econometrics.ErgodicStationary.prop_6_4_a
#print axioms Econometrics.ErgodicStationary.prop_6_4_b
#print axioms Econometrics.ErgodicStationary.prop_6_4_c
#print axioms Econometrics.ErgodicStationary.arma_solution_congr
#print axioms Econometrics.ErgodicStationary.arma_as_linear
#print axioms Econometrics.ErgodicStationary.theorem_14_25
#print axioms Econometrics.ErgodicStationary.theorem_14_23
#print axioms Econometrics.ErgodicStationary.arma_stable_ar1
#print axioms Econometrics.ErgodicStationary.theorem_14_21
#print axioms Econometrics.ErgodicStationary.arma_ar1_iid
#print axioms Econometrics.ErgodicStationary.eq_6_2_5
#print axioms Econometrics.ErgodicStationary.eq_6_5_2
#print axioms Econometrics.ErgodicStationary.exercise_6_9_a
#print axioms Econometrics.ErgodicStationary.smean_integral
#print axioms Econometrics.ErgodicStationary.prop_6_8_a
#print axioms Econometrics.ErgodicStationary.smean_abel
#print axioms Econometrics.ErgodicStationary.exercise_6_10_a
#print axioms Econometrics.ErgodicStationary.prop_6_8_b
#print axioms Econometrics.ErgodicStationary.smean_lrv_int
#print axioms Econometrics.ErgodicStationary.smean_tendsto_lrv
#print axioms Econometrics.ErgodicStationary.smean_lrv_spec
#print axioms Econometrics.ErgodicStationary.lclt_weighted_tendsto
#print axioms Econometrics.ErgodicStationary.lclt_lrv_identity
#print axioms Econometrics.ErgodicStationary.lclt_count_tri
#print axioms Econometrics.ErgodicStationary.lclt_inner_ZZ
#print axioms Econometrics.ErgodicStationary.lclt_inner_ZV
#print axioms Econometrics.ErgodicStationary.lclt_remainder_norm_sq
#print axioms Econometrics.ErgodicStationary.lclt_remainder_tendsto
#print axioms Econometrics.ErgodicStationary.review_6_5_2
#print axioms Econometrics.ErgodicStationary.lclt_mds_const_mul
#print axioms Econometrics.ErgodicStationary.prop_6_9
#print axioms Econometrics.ErgodicStationary.pastSpan
#print axioms Econometrics.ErgodicStationary.proj_complete
#print axioms Econometrics.ErgodicStationary.projErr
#print axioms Econometrics.ErgodicStationary.proj_pastSpan_mono
#print axioms Econometrics.ErgodicStationary.proj_mem_pastSpan
#print axioms Econometrics.ErgodicStationary.proj_err_orth
#print axioms Econometrics.ErgodicStationary.proj_err_mem
#print axioms Econometrics.ErgodicStationary.proj_err_uncorr
#print axioms Econometrics.ErgodicStationary.proj_err_norm_le
#print axioms Econometrics.ErgodicStationary.proj_err_orth_of
#print axioms Econometrics.ErgodicStationary.theorem_14_16
#print axioms Econometrics.ErgodicStationary.revOp
#print axioms Econometrics.ErgodicStationary.gordinMD
#print axioms Econometrics.ErgodicStationary.rev_apply
#print axioms Econometrics.ErgodicStationary.rev_proj_proj_of_le
#print axioms Econometrics.ErgodicStationary.rev_proj_of_mem
#print axioms Econometrics.ErgodicStationary.rev_proj_proj_of_ge
#print axioms Econometrics.ErgodicStationary.rev_mem
#print axioms Econometrics.ErgodicStationary.rev_proj_rev_of_lt
#print axioms Econometrics.ErgodicStationary.rev_of_mem_lt
#print axioms Econometrics.ErgodicStationary.rev_rev_self
#print axioms Econometrics.ErgodicStationary.rev_rev_of_ne
#print axioms Econometrics.ErgodicStationary.rev_inner_symm
#print axioms Econometrics.ErgodicStationary.rev_inner_rev_of_ne
#print axioms Econometrics.ErgodicStationary.rev_inner_left
#print axioms Econometrics.ErgodicStationary.rev_inner_proj_of_lt
#print axioms Econometrics.ErgodicStationary.rev_norm_sq_sum_range
#print axioms Econometrics.ErgodicStationary.rev_norm_sq_sum_up
#print axioms Econometrics.ErgodicStationary.rev_telescope
#print axioms Econometrics.ErgodicStationary.rev_tendsto_telescope
#print axioms Econometrics.ErgodicStationary.rev_inner_hasSum
#print axioms Econometrics.ErgodicStationary.rev_inner_le2
#print axioms Econometrics.ErgodicStationary.rev_inner_le
#print axioms Econometrics.ErgodicStationary.rev_summable_bound2
#print axioms Econometrics.ErgodicStationary.rev_summable_bound
#print axioms Econometrics.ErgodicStationary.rev_md_summable
#print axioms Econometrics.ErgodicStationary.rev_norm_md_le
#print axioms Econometrics.ErgodicStationary.rev_rev_md_self
#print axioms Econometrics.ErgodicStationary.rev_rev_md_ne
#print axioms Econometrics.ErgodicStationary.rev_md_mem
#print axioms Econometrics.ErgodicStationary.rev_proj_md_of_lt
#print axioms Econometrics.ErgodicStationary.rev_proj_md
#print axioms Econometrics.ErgodicStationary.rev_approx_bound
#print axioms Econometrics.ErgodicStationary.rev_approx_tendsto
#print axioms Econometrics.ErgodicStationary.gordinInfo
#print axioms Econometrics.ErgodicStationary.gordin_measurable_past
#print axioms Econometrics.ErgodicStationary.gordin_info_le
#print axioms Econometrics.ErgodicStationary.gordin_past_drop
#print axioms Econometrics.ErgodicStationary.gordin_info_mono
#print axioms Econometrics.ErgodicStationary.gordin_measurable_info
#print axioms Econometrics.ErgodicStationary.gordin_past_tshift
#print axioms Econometrics.ErgodicStationary.gordin_identDistrib
#print axioms Econometrics.ErgodicStationary.gordin_setIntegral_eq
#print axioms Econometrics.ErgodicStationary.gordin_condExp_rep
#print axioms Econometrics.ErgodicStationary.gordin_identDistrib_past
#print axioms Econometrics.ErgodicStationary.gordinSub
#print axioms Econometrics.ErgodicStationary.gordin_sub_mono
#print axioms Econometrics.ErgodicStationary.gordin_sub_hasOrth
#print axioms Econometrics.ErgodicStationary.gordin_proj_ae
#print axioms Econometrics.ErgodicStationary.gordin_rev_ae
#print axioms Econometrics.ErgodicStationary.gordin_norm_eq_of_rep
#print axioms Econometrics.ErgodicStationary.gordin_proj_rep
#print axioms Econometrics.ErgodicStationary.gordin_rev_rep
#print axioms Econometrics.ErgodicStationary.gordin_setup
#print axioms Econometrics.ErgodicStationary.gordin_one_mem
#print axioms Econometrics.ErgodicStationary.gordin_inner_one_eq_zero
#print axioms Econometrics.ErgodicStationary.gordin_integral_eq_zero
#print axioms Econometrics.ErgodicStationary.gordin_autocov_eq_inner
#print axioms Econometrics.ErgodicStationary.gordin_autocov_summable
#print axioms Econometrics.ErgodicStationary.gordin_md_rep
#print axioms Econometrics.ErgodicStationary.gordinFiltration
#print axioms Econometrics.ErgodicStationary.gordin_clt
#print axioms Econometrics.ErgodicStationary.prop_6_10
#print axioms Econometrics.ErgodicStationary.gordin_telescope
#print axioms Econometrics.ErgodicStationary.gordin_of_mds
#print axioms Econometrics.ErgodicStationary.gar_info_le_iSup
#print axioms Econometrics.ErgodicStationary.gar_indep_past
#print axioms Econometrics.ErgodicStationary.gar_measurable_info
#print axioms Econometrics.ErgodicStationary.gar_info_le
#print axioms Econometrics.ErgodicStationary.gar_basic
#print axioms Econometrics.ErgodicStationary.gar_split
#print axioms Econometrics.ErgodicStationary.eq_6_5_4
#print axioms Econometrics.ErgodicStationary.eq_6_5_5
#print axioms Econometrics.ErgodicStationary.gar_gordin
#print axioms Econometrics.ErgodicStationary.gar_clt
#print axioms Econometrics.ErgodicStationary.gv_condExp_comb
#print axioms Econometrics.ErgodicStationary.gv_sq_bound
#print axioms Econometrics.ErgodicStationary.gv_scalar
#print axioms Econometrics.ErgodicStationary.gv_coord
#print axioms Econometrics.ErgodicStationary.eq_6_5_8
#print axioms Econometrics.ErgodicStationary.eq_6_5_6
#print axioms Econometrics.ErgodicStationary.eq_6_6_2
#print axioms Econometrics.ErgodicStationary.eq_6_6_1
#print axioms Econometrics.ErgodicStationary.gv_of_coords
#print axioms Econometrics.ErgodicStationary.gv_iid
#print axioms Econometrics.ErgodicStationary.vecFilt
#print axioms Econometrics.ErgodicStationary.vlin_wn_inner
#print axioms Econometrics.ErgodicStationary.vlin_summable_shift_mul
#print axioms Econometrics.ErgodicStationary.vlin_inner_vecFilt
#print axioms Econometrics.ErgodicStationary.vlin_inner_vecFilt_gen
#print axioms Econometrics.ErgodicStationary.vlin_summable_autocov
#print axioms Econometrics.ErgodicStationary.IsVecWhiteNoise
#print axioms Econometrics.ErgodicStationary.vwnLift
#print axioms Econometrics.ErgodicStationary.vmaInf
#print axioms Econometrics.ErgodicStationary.vlin_vwn_gram
#print axioms Econometrics.ErgodicStationary.vlin_vwn_inner_one
#print axioms Econometrics.ErgodicStationary.vlin_vecFilt_inner_one
#print axioms Econometrics.ErgodicStationary.eq_6_3_4
#print axioms Econometrics.ErgodicStationary.vlin_vwn_instance
#print axioms Econometrics.ErgodicStationary.vlin_prop_6_8_a
#print axioms Econometrics.ErgodicStationary.vlin_prop_6_8_b
#print axioms Econometrics.ErgodicStationary.varCompanion
#print axioms Econometrics.ErgodicStationary.varPsi
#print axioms Econometrics.ErgodicStationary.var_pow_col
#print axioms Econometrics.ErgodicStationary.var_psi_zero
#print axioms Econometrics.ErgodicStationary.var_psi_succ
#print axioms Econometrics.ErgodicStationary.var_psi_summable
#print axioms Econometrics.ErgodicStationary.var_stationary
#print axioms Econometrics.ErgodicStationary.var_stable_zero
#print axioms Econometrics.ErgodicStationary.hacTrunc
#print axioms Econometrics.ErgodicStationary.hacBartlett
#print axioms Econometrics.ErgodicStationary.hacQS
#print axioms Econometrics.ErgodicStationary.eq_6_6_7
#print axioms Econometrics.ErgodicStationary.eq_6_6_9
#print axioms Econometrics.ErgodicStationary.hacEst
#print axioms Econometrics.ErgodicStationary.hack_count_le
#print axioms Econometrics.ErgodicStationary.hack_sum_le_of_support
#print axioms Econometrics.ErgodicStationary.hack_trunc_props
#print axioms Econometrics.ErgodicStationary.hack_bartlett_props
#print axioms Econometrics.ErgodicStationary.hack_qs_eq
#print axioms Econometrics.ErgodicStationary.hack_sin_sub_mul_cos
#print axioms Econometrics.ErgodicStationary.hack_qs_sub_one
#print axioms Econometrics.ErgodicStationary.hack_qs_tendsto
#print axioms Econometrics.ErgodicStationary.hack_qs_neg
#print axioms Econometrics.ErgodicStationary.hack_qs_abs_le
#print axioms Econometrics.ErgodicStationary.hack_sum_inv_one_add_sq
#print axioms Econometrics.ErgodicStationary.hack_qs_props
#print axioms Econometrics.ErgodicStationary.hack_qs_five_fourths
#print axioms Econometrics.ErgodicStationary.hack_qs_zero_gt_one
#print axioms Econometrics.ErgodicStationary.hack_sampleAutocov_eq_zero
#print axioms Econometrics.ErgodicStationary.hack_hac_eq_of_support
#print axioms Econometrics.ErgodicStationary.eq_6_6_4
#print axioms Econometrics.ErgodicStationary.eq_14_49
#print axioms Econometrics.ErgodicStationary.eq_6_6_8
#print axioms Econometrics.ErgodicStationary.eq_14_50
#print axioms Econometrics.ErgodicStationary.hack_sum_Ioo_int
#print axioms Econometrics.ErgodicStationary.hacGammaInt
#print axioms Econometrics.ErgodicStationary.eq_6_6_5
#print axioms Econometrics.ErgodicStationary.nw_double_sum_lag
#print axioms Econometrics.ErgodicStationary.nw_window_count
#print axioms Econometrics.ErgodicStationary.nw_quad_window
#print axioms Econometrics.ErgodicStationary.nw_quad_vecMulVec
#print axioms Econometrics.ErgodicStationary.nw_quad_sampleAutocov
#print axioms Econometrics.ErgodicStationary.nw_quad_transpose
#print axioms Econometrics.ErgodicStationary.nw_quad_hac
#print axioms Econometrics.ErgodicStationary.nw_bartlett_mul
#print axioms Econometrics.ErgodicStationary.nw_quad_repr
#print axioms Econometrics.ErgodicStationary.nw_posSemidef
#print axioms Econometrics.ErgodicStationary.nw_posSemidef_hansen
#print axioms Econometrics.ErgodicStationary.nw_trunc_not_posSemidef
#print axioms Econometrics.ErgodicStationary.nw_hansen_omega_one
#print axioms Econometrics.ErgodicStationary.sa_apply
#print axioms Econometrics.ErgodicStationary.saL1
#print axioms Econometrics.ErgodicStationary.saMatL1
#print axioms Econometrics.ErgodicStationary.sa_saL1_nonneg
#print axioms Econometrics.ErgodicStationary.sa_saMatL1_nonneg
#print axioms Econometrics.ErgodicStationary.sa_abs_le_saL1
#print axioms Econometrics.ErgodicStationary.sa_abs_mulVec_le
#print axioms Econometrics.ErgodicStationary.sa_prod_bound
#print axioms Econometrics.ErgodicStationary.sa_sum_shift_le
#print axioms Econometrics.ErgodicStationary.sa_sum_Ico_le
#print axioms Econometrics.ErgodicStationary.sa_resid_bound
#print axioms Econometrics.ErgodicStationary.sa_isOpOne_of_tendsto
#print axioms Econometrics.ErgodicStationary.sa_saL1_tendsto
#print axioms Econometrics.ErgodicStationary.sa_add_sq_tendsto
#print axioms Econometrics.ErgodicStationary.sa_integrable_saMatL1_sq
#print axioms Econometrics.ErgodicStationary.sa_integrable_saL1_sq
#print axioms Econometrics.ErgodicStationary.sa_infeasible_ae
#print axioms Econometrics.ErgodicStationary.sa_measurable_sampleAutocov
#print axioms Econometrics.ErgodicStationary.saResid
#print axioms Econometrics.ErgodicStationary.sa_resid_op
#print axioms Econometrics.ErgodicStationary.eq_6_6_3_consistent
#print axioms Econometrics.ErgodicStationary.sa_plimMat_sum
#print axioms Econometrics.ErgodicStationary.eq_6_6_4_consistent
#print axioms Econometrics.ErgodicStationary.eq_14_49_consistent
#print axioms Econometrics.ErgodicStationary.sa_resid_regression
#print axioms Econometrics.ErgodicStationary.theorem_14_33
#print axioms Econometrics.ErgodicStationary.haccComb
#print axioms Econometrics.ErgodicStationary.hacc_hac_apply
#print axioms Econometrics.ErgodicStationary.hacc_comb_add3
#print axioms Econometrics.ErgodicStationary.hacc_comb_abs_le
#print axioms Econometrics.ErgodicStationary.hacc_comb_sq_le
#print axioms Econometrics.ErgodicStationary.hacc_tendsto_det
#print axioms Econometrics.ErgodicStationary.hacc_tendsto_of_abs_le
#print axioms Econometrics.ErgodicStationary.hacc_const_mul
#print axioms Econometrics.ErgodicStationary.hacc_bias_tendsto
#print axioms Econometrics.ErgodicStationary.haccU
#print axioms Econometrics.ErgodicStationary.hacc_tilde_eq
#print axioms Econometrics.ErgodicStationary.hacc_u_covstat
#print axioms Econometrics.ErgodicStationary.hacc_tilde_integral
#print axioms Econometrics.ErgodicStationary.hacc_var_sum_le
#print axioms Econometrics.ErgodicStationary.hacc_tilde_var
#print axioms Econometrics.ErgodicStationary.hacc_tilde_memLp
#print axioms Econometrics.ErgodicStationary.hacLRV
#print axioms Econometrics.ErgodicStationary.hac_consistent
#print axioms Econometrics.ErgodicStationary.hac_consistent_trunc
#print axioms Econometrics.ErgodicStationary.hac_consistent_bartlett
#print axioms Econometrics.ErgodicStationary.hac_consistent_qs
#print axioms Econometrics.ErgodicStationary.theorem_14_34
#print axioms Econometrics.ErgodicStationary.hacc_rate_instance
#print axioms Econometrics.ErgodicStationary.haci_instance
#print axioms Econometrics.ErgodicStationary.hac_consistent_iid
#print axioms Econometrics.ErgodicStationary.varhacBIC
#print axioms Econometrics.ErgodicStationary.varhacPhi
#print axioms Econometrics.ErgodicStationary.varhac_phi_eq_zero
#print axioms Econometrics.ErgodicStationary.varhacOmega
#print axioms Econometrics.ErgodicStationary.varhacS
#print axioms Econometrics.ErgodicStationary.varhac_omega_posSemidef
#print axioms Econometrics.ErgodicStationary.varhac_posSemidef
#print axioms Econometrics.ErgodicStationary.varhac_est_posSemidef
#print axioms Econometrics.ErgodicStationary.varhac_tsum_split
#print axioms Econometrics.ErgodicStationary.varhac_psi_summable
#print axioms Econometrics.ErgodicStationary.varhac_psi_sum_mul
#print axioms Econometrics.ErgodicStationary.varhac_lrv
