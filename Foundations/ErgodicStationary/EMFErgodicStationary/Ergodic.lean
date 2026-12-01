/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.Stationary
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasuredSets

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
