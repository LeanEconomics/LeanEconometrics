/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ErgodicTheory.StationaryErgodicity
import EMFAsymptotics.RandomSample
import Mathlib.MeasureTheory.Constructions.Projective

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
