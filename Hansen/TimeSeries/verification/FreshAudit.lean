import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic
import EMFErgodicStationary.Ergodic
import EMFErgodicStationary.Gordin
import EMFErgodicStationary.ARMA
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import HANAsymptoticLeastSquares.Setup
import HAYLargeSampleTheory.OLSAsymptotics
import EMFErgodicStationary.Projection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Strong mixing (Hansen §14.12, pp. 457–459)

Bruce E. Hansen, *Econometrics* (2022), §14.12. The discrepancy `α(A, B)` of (14.13), the
σ-fields `ℱ_{−∞}^t = σ(…, Y_{t−1}, Y_t)` and `ℱ_t^∞ = σ(Y_t, Y_{t+1}, …)` of a `ℤ`-indexed process,
the strong mixing coefficients `α(ℓ)` and

* **Theorem 14.12**: finite-window transformations `X_t = φ(Y_t, …, Y_{t−q})` have
  `α_X(ℓ) ≤ α_Y(ℓ − q)`, and inherit the summation and rate conditions;
* **Theorem 14.13.1**: `|cov(X, Z)| ≤ 4C₁C₂α` for bounded variables measurable with respect to
  two σ-fields whose discrepancies are at most `α`;
* **Theorem 14.14**: an i.i.d. process has `α(ℓ) = 0` for `ℓ ≥ 1`; it is strong mixing;
* p. 458: a strictly stationary strong mixing process is ergodic.

The covariance inequalities are proved for any two sub-σ-fields `G`, `H` with discrepancy bound
`a` (`IsAlphaBound`); the process versions take `G = ℱ_{−∞}^{t−ℓ}`, `H = ℱ_t^∞`, `a = α(ℓ)`.
The proof of 14.13.1 follows Hansen's (p. 502): with `W = Z − E Z`,
`cov(X, Z) = E[X E(W | G)]`, `E|E(W | G)| = cov(η, Z)` for the sign `η` of `E(W | G)`, and the
same step in `H` reduces to the covariance of two sign variables, at most `4α`.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### Discrepancies and mixing coefficients -/

/-- Hansen, (14.13), p. 457: the discrepancy `α(A, B) = |P[A ∩ B] − P[A]P[B]|`. -/
noncomputable def mixDisc {m : MeasurableSpace Ω} (P : Measure[m] Ω) (A B : Set Ω) : ℝ :=
  |P.real (A ∩ B) - P.real A * P.real B|

/-- The discrepancy of two events is at most `1`. -/
theorem mix_disc_le_one (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    mixDisc P A B ≤ 1 := by
  unfold mixDisc
  have h1 : 0 ≤ P.real (A ∩ B) := measureReal_nonneg
  have h2 : P.real (A ∩ B) ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real A := measureReal_nonneg
  have h4 : P.real A ≤ 1 := measureReal_le_one
  have h5 : 0 ≤ P.real B := measureReal_nonneg
  have h6 : P.real B ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h3 h5, mul_le_mul h4 h6 h5 zero_le_one]

/-- A bound `a` on the discrepancies `α(A, B)` of events `A ∈ G`, `B ∈ H` (Hansen, p. 457). -/
def IsAlphaBound {m : MeasurableSpace Ω} (P : Measure[m] Ω) (G H : MeasurableSpace Ω) (a : ℝ) :
    Prop :=
  ∀ A B, MeasurableSet[G] A → MeasurableSet[H] B → mixDisc P A B ≤ a

/-- A discrepancy bound for `(G, H)` is one for `(H, G)`. -/
theorem mix_isAlphaBound_symm {P : Measure Ω} {G H : MeasurableSpace Ω} {a : ℝ}
    (h : IsAlphaBound P G H a) : IsAlphaBound P H G a := by
  intro A B hA hB
  have := h B A hB hA
  unfold mixDisc at this ⊢
  rwa [Set.inter_comm, mul_comm]

/-- A discrepancy bound passes to smaller σ-fields and larger bounds. -/
theorem mix_isAlphaBound_mono {P : Measure Ω} {G H G' H' : MeasurableSpace Ω} {a a' : ℝ}
    (h : IsAlphaBound P G H a) (hG : G' ≤ G) (hH : H' ≤ H) (ha : a ≤ a') :
    IsAlphaBound P G' H' a' :=
  fun A B hA hB => (h A B (hG A hA) (hH B hB)).trans ha

variable {E : Type*} [MeasurableSpace E]

/-- Hansen, p. 457: the past σ-field `ℱ_{−∞}^t = σ(…, Y_{t−1}, Y_t)`. -/
abbrev pastSigma (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iic t, MeasurableSpace.comap (X s) inferInstance

/-- Hansen, p. 457: the future σ-field `ℱ_t^∞ = σ(Y_t, Y_{t+1}, …)`. -/
abbrev futSigma (X : ℤ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Ici t, MeasurableSpace.comap (X s) inferInstance

omit mΩ in
/-- `Y_s` is measurable with respect to `ℱ_{−∞}^t` for `s ≤ t`. -/
theorem mix_measurable_past {X : ℤ → Ω → E} {s t : ℤ} (h : s ≤ t) :
    Measurable[pastSigma X t] (X s) :=
  (comap_measurable (X s)).mono
    (le_iSup₂ (f := fun s (_ : s ∈ Set.Iic t) => MeasurableSpace.comap (X s) inferInstance)
      s (Set.mem_Iic.2 h)) le_rfl

omit mΩ in
/-- `Y_s` is measurable with respect to `ℱ_t^∞` for `t ≤ s`. -/
theorem mix_measurable_fut {X : ℤ → Ω → E} {s t : ℤ} (h : t ≤ s) :
    Measurable[futSigma X t] (X s) :=
  (comap_measurable (X s)).mono
    (le_iSup₂ (f := fun s (_ : s ∈ Set.Ici t) => MeasurableSpace.comap (X s) inferInstance)
      s (Set.mem_Ici.2 h)) le_rfl

/-- The past σ-field is a sub-σ-field. -/
theorem mix_pastSigma_le {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (t : ℤ) :
    pastSigma X t ≤ mΩ :=
  iSup₂_le fun s _ => (hX s).comap_le

/-- The future σ-field is a sub-σ-field. -/
theorem mix_futSigma_le {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (t : ℤ) :
    futSigma X t ≤ mΩ :=
  iSup₂_le fun s _ => (hX s).comap_le

/-- Hansen, p. 457: the strong mixing coefficients
`α(ℓ) = sup_t sup_{A ∈ ℱ_{−∞}^{t−ℓ}, B ∈ ℱ_t^∞} α(A, B)`. -/
noncomputable def alphaMix (P : Measure Ω) (X : ℤ → Ω → E) (ℓ : ℕ) : ℝ :=
  sSup {d | ∃ (t : ℤ) (A B : Set Ω), MeasurableSet[pastSigma X (t - ℓ)] A ∧
    MeasurableSet[futSigma X t] B ∧ d = mixDisc P A B}

/-- Every discrepancy between `ℱ_{−∞}^{t−ℓ}` and `ℱ_t^∞` is at most `α(ℓ)`. -/
theorem mix_le_alphaMix {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E} {ℓ : ℕ}
    {t : ℤ} {A B : Set Ω} (hA : MeasurableSet[pastSigma X (t - ℓ)] A)
    (hB : MeasurableSet[futSigma X t] B) : mixDisc P A B ≤ alphaMix P X ℓ :=
  le_csSup ⟨1, by
    rintro d ⟨t, A, B, -, -, rfl⟩
    exact mix_disc_le_one P A B⟩ ⟨t, A, B, hA, hB, rfl⟩

/-- `α(ℓ)` is a discrepancy bound for `(ℱ_{−∞}^{t−ℓ}, ℱ_t^∞)`. -/
theorem mix_isAlphaBound_alphaMix {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E}
    (ℓ : ℕ) (t : ℤ) : IsAlphaBound P (pastSigma X (t - ℓ)) (futSigma X t) (alphaMix P X ℓ) :=
  fun _ _ hA hB => mix_le_alphaMix hA hB

/-- `α(ℓ) ≥ 0`. -/
theorem mix_alphaMix_nonneg {P : Measure Ω} [IsProbabilityMeasure P] (X : ℤ → Ω → E) (ℓ : ℕ) :
    0 ≤ alphaMix P X ℓ :=
  (abs_nonneg _).trans (mix_le_alphaMix (P := P) (t := 0)
    (MeasurableSpace.measurableSet_empty _) (MeasurableSpace.measurableSet_empty _))

/-- `α(ℓ) ≤ a` once every discrepancy is at most `a`. -/
theorem mix_alphaMix_le {P : Measure Ω} {X : ℤ → Ω → E} {ℓ : ℕ} {a : ℝ}
    (h : ∀ (t : ℤ) (A B : Set Ω), MeasurableSet[pastSigma X (t - ℓ)] A →
      MeasurableSet[futSigma X t] B → mixDisc P A B ≤ a) : alphaMix P X ℓ ≤ a :=
  csSup_le ⟨_, 0, ∅, ∅, MeasurableSpace.measurableSet_empty _,
    MeasurableSpace.measurableSet_empty _, rfl⟩ (by
    rintro d ⟨t, A, B, hA, hB, rfl⟩
    exact h t A B hA hB)

/-- `α(ℓ) ≤ 1`. -/
theorem mix_alphaMix_le_one {P : Measure Ω} [IsProbabilityMeasure P] (X : ℤ → Ω → E) (ℓ : ℕ) :
    alphaMix P X ℓ ≤ 1 :=
  mix_alphaMix_le fun _ A B _ _ => mix_disc_le_one P A B

/-- Hansen, p. 458: `Y_t` is strong mixing if `α(ℓ) → 0`. -/
def IsStrongMixing (P : Measure Ω) (X : ℤ → Ω → E) : Prop :=
  Tendsto (alphaMix P X) atTop (𝓝 0)

/-! ### Theorem 14.14: i.i.d. processes -/

/-- Hansen, **Theorem 14.14** (p. 459), mixing coefficients: for mutually independent `Y_t`,
`α(ℓ) = 0` for every `ℓ ≥ 1`. -/
theorem theorem_14_14_alpha {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    alphaMix P X ℓ = 0 := by
  refine le_antisymm (mix_alphaMix_le fun t A B hA hB => ?_) (mix_alphaMix_nonneg X ℓ)
  have hi := (iIndepFun_iff_iIndep (fun _ => inferInstance) X P).1 hind
  have hdis : Disjoint (Set.Iic (t - ℓ)) (Set.Ici t) := by
    rw [Set.disjoint_left]
    intro s h1 h2
    simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2
    have : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
    omega
  have hInd := indep_iSup_of_disjoint (fun s => (hX s).comap_le) hi hdis
  have h := (Indep_iff _ _ P).1 hInd A B hA hB
  unfold mixDisc
  rw [measureReal_def, measureReal_def, measureReal_def, h, ENNReal.toReal_mul, sub_self,
    abs_zero]

/-- Hansen, **Theorem 14.14** (p. 459): an i.i.d. (indeed any mutually independent) process is
strong mixing. Ergodicity: `theorem_14_14`. -/
theorem theorem_14_14_mixing {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) : IsStrongMixing P X := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact (theorem_14_14_alpha hX hind hℓ).symm

/-! ### Theorem 14.12: finite-window transformations -/

/-- The window transformation `X_t = φ(Y_t, Y_{t−1}, …, Y_{t−q})` of Theorem 14.12. -/
def mixWindow {F : Type*} (q : ℕ) (φ : (Fin (q + 1) → E) → F) (Y : ℤ → Ω → E) (t : ℤ)
    (ω : Ω) : F :=
  φ fun i => Y (t - i) ω

variable {F : Type*} [MeasurableSpace F]

omit mΩ in
/-- The past σ-field of a window transformation is inside that of `Y`. -/
theorem mix_window_past {q : ℕ} {φ : (Fin (q + 1) → E) → F} (hφ : Measurable φ)
    (Y : ℤ → Ω → E) (t : ℤ) : pastSigma (mixWindow q φ Y) t ≤ pastSigma Y t := by
  refine iSup₂_le fun s hs => ?_
  have hs' : s ≤ t := hs
  let _ : MeasurableSpace Ω := pastSigma Y t
  have hw : Measurable[pastSigma Y t] (fun ω => fun i : Fin (q + 1) => Y (s - i) ω) :=
    measurable_pi_iff.2 fun i => mix_measurable_past (by omega)
  exact (hφ.comp hw).comap_le

omit mΩ in
/-- The future σ-field of a window transformation at `t` is inside that of `Y` at `t − q`. -/
theorem mix_window_fut {q : ℕ} {φ : (Fin (q + 1) → E) → F} (hφ : Measurable φ)
    (Y : ℤ → Ω → E) (t : ℤ) : futSigma (mixWindow q φ Y) t ≤ futSigma Y (t - q) := by
  refine iSup₂_le fun s hs => ?_
  have hs' : t ≤ s := hs
  let _ : MeasurableSpace Ω := futSigma Y (t - q)
  have hw : Measurable[futSigma Y (t - q)] (fun ω => fun i : Fin (q + 1) => Y (s - i) ω) :=
    measurable_pi_iff.2 fun i => mix_measurable_fut (by have := i.isLt; omega)
  exact (hφ.comp hw).comap_le

/-- Hansen, **Theorem 14.12** (p. 458): if `X_t = φ(Y_t, Y_{t−1}, …, Y_{t−q})` then
`α_X(ℓ) ≤ α_Y(ℓ − q)` for `ℓ ≥ q`. -/
theorem theorem_14_12 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} {q : ℕ}
    {φ : (Fin (q + 1) → E) → F} (hφ : Measurable φ) {ℓ : ℕ} (hℓ : q ≤ ℓ) :
    alphaMix P (mixWindow q φ Y) ℓ ≤ alphaMix P Y (ℓ - q) := by
  refine mix_alphaMix_le fun t A B hA hB => ?_
  have e : (t - q) - ((ℓ - q : ℕ) : ℤ) = t - ℓ := by
    rw [Nat.cast_sub hℓ]
    ring
  have hA' : MeasurableSet[pastSigma Y ((t - q) - ((ℓ - q : ℕ) : ℤ))] A := by
    rw [e]
    exact mix_window_past hφ Y _ A hA
  exact mix_le_alphaMix hA' (mix_window_fut hφ Y t B hB)

/-- Hansen, **Theorem 14.12** (p. 458), summation conditions: if `Σ_ℓ α_Y(ℓ)^s < ∞` (`s ≥ 0`)
then `Σ_ℓ α_X(ℓ)^s < ∞`. -/
theorem theorem_14_12_summable {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    {q : ℕ} {φ : (Fin (q + 1) → E) → F} (hφ : Measurable φ) {s : ℝ} (hs : 0 ≤ s)
    (h : Summable fun ℓ => alphaMix P Y ℓ ^ s) :
    Summable fun ℓ => alphaMix P (mixWindow q φ Y) ℓ ^ s := by
  refine (summable_nat_add_iff q).1 ?_
  refine Summable.of_nonneg_of_le (fun ℓ => Real.rpow_nonneg (mix_alphaMix_nonneg _ _) _)
    (fun ℓ => ?_) h
  have := theorem_14_12 (P := P) (Y := Y) hφ (show q ≤ ℓ + q by omega)
  rw [Nat.add_sub_cancel] at this
  exact Real.rpow_le_rpow (mix_alphaMix_nonneg _ _) this hs

/-- Hansen, **Theorem 14.12** (p. 458), rate conditions: if `α_Y(ℓ) = O(ℓ^{−r})` (`r ≥ 0`)
then `α_X(ℓ) = O(ℓ^{−r})`. -/
theorem theorem_14_12_rate {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    {q : ℕ} {φ : (Fin (q + 1) → E) → F} (hφ : Measurable φ) {r : ℝ} (hr : 0 ≤ r)
    (h : (fun ℓ : ℕ => alphaMix P Y ℓ) =O[atTop] fun ℓ => (ℓ : ℝ) ^ (-r)) :
    (fun ℓ : ℕ => alphaMix P (mixWindow q φ Y) ℓ) =O[atTop] fun ℓ => (ℓ : ℝ) ^ (-r) := by
  have h1 : (fun ℓ : ℕ => alphaMix P (mixWindow q φ Y) ℓ) =O[atTop]
      fun ℓ : ℕ => alphaMix P Y (ℓ - q) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop q] with ℓ hℓ
    rw [one_mul, Real.norm_of_nonneg (mix_alphaMix_nonneg _ _),
      Real.norm_of_nonneg (mix_alphaMix_nonneg _ _)]
    exact theorem_14_12 hφ hℓ
  have h2 : (fun ℓ : ℕ => alphaMix P Y (ℓ - q)) =O[atTop]
      fun ℓ : ℕ => ((ℓ - q : ℕ) : ℝ) ^ (-r) :=
    h.comp_tendsto (tendsto_sub_atTop_nat q)
  have h3 : (fun ℓ : ℕ => ((ℓ - q : ℕ) : ℝ) ^ (-r)) =O[atTop] fun ℓ => (ℓ : ℝ) ^ (-r) := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) ^ (-r)) ?_
    filter_upwards [eventually_ge_atTop (2 * q + 1)] with ℓ hℓ
    have hpos : (0 : ℝ) < (ℓ : ℝ) / 2 := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
      linarith
    have hle : (ℓ : ℝ) / 2 ≤ ((ℓ - q : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * q + 1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    calc ((ℓ - q : ℕ) : ℝ) ^ (-r) ≤ ((ℓ : ℝ) / 2) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      _ = (1 / 2 : ℝ) ^ (-r) * (ℓ : ℝ) ^ (-r) := by
          rw [div_eq_mul_one_div, Real.mul_rpow (Nat.cast_nonneg _) (by norm_num), mul_comm]
  exact h1.trans (h2.trans h3)

end Hansen.TimeSeries

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-! ### Conditional-expectation steps for the covariance inequalities -/

/-- Hansen's covariance `cov(X, Z) = E[XZ] − E[X]E[Z]`. -/
noncomputable def mixCov {m : MeasurableSpace Ω} (P : Measure[m] Ω) (X Z : Ω → ℝ) : ℝ :=
  ∫ ω, X ω * Z ω ∂P - (∫ ω, X ω ∂P) * ∫ ω, Z ω ∂P

/-- The covariance is symmetric. -/
theorem mix_cov_comm (P : Measure Ω) (X Z : Ω → ℝ) : mixCov P X Z = mixCov P Z X := by
  unfold mixCov
  simp only [mul_comm]

/-- The sign `η = 1{V > 0} − 1{V < 0}` of a random variable (Hansen, p. 502). -/
noncomputable def mixSign (V : Ω → ℝ) (ω : Ω) : ℝ :=
  {ω | 0 < V ω}.indicator (1 : Ω → ℝ) ω - {ω | V ω < 0}.indicator (1 : Ω → ℝ) ω

omit mΩ in
/-- `|η| ≤ 1`. -/
theorem mix_abs_sign_le (V : Ω → ℝ) (ω : Ω) : |mixSign V ω| ≤ 1 := by
  unfold mixSign
  by_cases h1 : 0 < V ω
  · have h2 : ¬ V ω < 0 := by linarith
    simp [Set.indicator, h1, h2]
  · by_cases h2 : V ω < 0
    · simp [Set.indicator, h1, h2]
    · simp [Set.indicator, h1, h2]

omit mΩ in
/-- `η V = |V|`. -/
theorem mix_sign_mul_self (V : Ω → ℝ) (ω : Ω) : mixSign V ω * V ω = |V ω| := by
  unfold mixSign
  by_cases h1 : 0 < V ω
  · have h2 : ¬ V ω < 0 := by linarith
    simp [Set.indicator, h1, h2, abs_of_pos h1]
  · by_cases h2 : V ω < 0
    · simp [Set.indicator, h1, h2, abs_of_neg h2]
    · have h3 : V ω = 0 := by linarith
      simp [Set.indicator, h3]

omit mΩ in
/-- The sign of a `G`-measurable variable is `G`-measurable. -/
theorem mix_sign_measurable {V : Ω → ℝ} (hV : Measurable[G] V) :
    Measurable[G] (mixSign V) :=
  (measurable_one.indicator (measurableSet_lt measurable_const hV)).sub
    (measurable_one.indicator (measurableSet_lt hV measurable_const))

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `G`-measurable bounded `V` and integrable `W`: `E[VW] = E[V E(W | G)]`. -/
theorem mix_integral_mul_condExp (hG : G ≤ mΩ) {V W : Ω → ℝ}
    (hV : Measurable[G] V) {C : ℝ} (hVb : ∀ ω, |V ω| ≤ C) (hW : Integrable W P) :
    ∫ ω, V ω * W ω ∂P = ∫ ω, V ω * (P[W | G]) ω ∂P := by
  have hVW : Integrable (V * W) P :=
    hW.bdd_mul ((hV.mono hG le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hVb ω)
  calc ∫ ω, V ω * W ω ∂P = ∫ ω, (V * W) ω ∂P := rfl
    _ = ∫ ω, (P[V * W | G]) ω ∂P := (integral_condExp hG).symm
    _ = ∫ ω, V ω * (P[W | G]) ω ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hV.stronglyMeasurable hVW hW)

/-- `E|E(W | G)| = E[η W]` with `η` the sign of `E(W | G)` (Hansen, p. 502). -/
theorem mix_integral_abs_condExp (hG : G ≤ mΩ) {W : Ω → ℝ}
    (hW : Integrable W P) :
    ∫ ω, |(P[W | G]) ω| ∂P = ∫ ω, mixSign (P[W | G]) ω * W ω ∂P := by
  rw [mix_integral_mul_condExp hG (mix_sign_measurable stronglyMeasurable_condExp.measurable)
    (mix_abs_sign_le _) hW]
  simp only [mix_sign_mul_self]

/-- Hansen, p. 502: for `G`-measurable `|X| ≤ C` and integrable `Z`,
`|cov(X, Z)| ≤ C E|E(Z − E Z | G)|`. -/
theorem mix_abs_cov_le_condExp (hG : G ≤ mΩ) {X Z : Ω → ℝ}
    (hX : Measurable[G] X) {C : ℝ} (hXb : ∀ ω, |X ω| ≤ C) (hZ : Integrable Z P) :
    |mixCov P X Z| ≤ C * ∫ ω, |(P[fun ω => Z ω - ∫ ω, Z ω ∂P | G]) ω| ∂P := by
  set W : Ω → ℝ := fun ω => Z ω - ∫ ω, Z ω ∂P with hWdef
  have hW : Integrable W P := hZ.sub (integrable_const _)
  have hXm : AEStronglyMeasurable X P := (hX.mono hG le_rfl).aestronglyMeasurable
  have hXb' : ∀ᵐ ω ∂P, ‖X ω‖ ≤ C := ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hXb ω
  have hXint : Integrable X P := (integrable_const C).mono' hXm hXb'
  have e1 : mixCov P X Z = ∫ ω, X ω * W ω ∂P := by
    unfold mixCov
    simp only [hWdef, mul_sub]
    rw [integral_sub (hZ.bdd_mul hXm hXb') (hXint.mul_const _), integral_mul_const]
  have hCE : Integrable (P[W | G]) P := integrable_condExp
  rw [e1, mix_integral_mul_condExp hG hX hXb hW]
  calc |∫ ω, X ω * (P[W | G]) ω ∂P| ≤ ∫ ω, |X ω * (P[W | G]) ω| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * |(P[W | G]) ω| ∂P := by
        refine integral_mono (hCE.bdd_mul hXm hXb').abs (hCE.abs.const_mul C) fun ω => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hXb ω) (abs_nonneg _)
    _ = C * ∫ ω, |(P[W | G]) ω| ∂P := integral_const_mul _ _

/-- `E[η (Z − E Z)] = cov(η, Z)` for bounded `η`. -/
theorem mix_integral_mul_centred {η Z : Ω → ℝ} (hη : AEStronglyMeasurable η P) {C : ℝ}
    (hηb : ∀ ω, |η ω| ≤ C) (hZ : Integrable Z P) :
    ∫ ω, η ω * (Z ω - ∫ ω, Z ω ∂P) ∂P = mixCov P η Z := by
  have hηb' : ∀ᵐ ω ∂P, ‖η ω‖ ≤ C := ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hηb ω
  have hηint : Integrable η P := (integrable_const C).mono' hη hηb'
  unfold mixCov
  simp only [mul_sub]
  rw [integral_sub (hZ.bdd_mul hη hηb') (hηint.mul_const _), integral_mul_const]

/-- The covariance of two sign variables, `η` `G`-measurable and `ξ` `H`-measurable, is at most
`4α` (Hansen, p. 503). -/
theorem mix_cov_sign_le (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ}
    (hα : IsAlphaBound P G H a) {V U : Ω → ℝ} (hV : Measurable[G] V) (hU : Measurable[H] U) :
    |mixCov P (mixSign V) (mixSign U)| ≤ 4 * a := by
  set A1 := {ω | 0 < V ω} with hA1d
  set A2 := {ω | V ω < 0} with hA2d
  set B1 := {ω | 0 < U ω} with hB1d
  set B2 := {ω | U ω < 0} with hB2d
  have hA1 : MeasurableSet[G] A1 := measurableSet_lt measurable_const hV
  have hA2 : MeasurableSet[G] A2 := measurableSet_lt hV measurable_const
  have hB1 : MeasurableSet[H] B1 := measurableSet_lt measurable_const hU
  have hB2 : MeasurableSet[H] B2 := measurableSet_lt hU measurable_const
  have mA1 := hG _ hA1
  have mA2 := hG _ hA2
  have mB1 := hH _ hB1
  have mB2 := hH _ hB2
  have hi : ∀ s : Set Ω, MeasurableSet[mΩ] s → Integrable (s.indicator (1 : Ω → ℝ)) P :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  have eV : ∫ ω, mixSign V ω ∂P = P.real A1 - P.real A2 := by
    unfold mixSign
    rw [integral_sub (hi _ mA1) (hi _ mA2), integral_indicator_one mA1,
      integral_indicator_one mA2]
  have eU : ∫ ω, mixSign U ω ∂P = P.real B1 - P.real B2 := by
    unfold mixSign
    rw [integral_sub (hi _ mB1) (hi _ mB2), integral_indicator_one mB1,
      integral_indicator_one mB2]
  have ef : (fun ω => mixSign V ω * mixSign U ω) =
      (A1 ∩ B1).indicator (1 : Ω → ℝ) - (A1 ∩ B2).indicator 1 -
        (A2 ∩ B1).indicator 1 + (A2 ∩ B2).indicator 1 := by
    funext ω
    simp only [mixSign, Set.inter_indicator_one, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have eVU : ∫ ω, mixSign V ω * mixSign U ω ∂P = P.real (A1 ∩ B1) - P.real (A1 ∩ B2) -
      P.real (A2 ∩ B1) + P.real (A2 ∩ B2) := by
    rw [ef, integral_add' (((hi _ (mA1.inter mB1)).sub (hi _ (mA1.inter mB2))).sub
        (hi _ (mA2.inter mB1))) (hi _ (mA2.inter mB2)),
      integral_sub' ((hi _ (mA1.inter mB1)).sub (hi _ (mA1.inter mB2)))
        (hi _ (mA2.inter mB1)),
      integral_sub' (hi _ (mA1.inter mB1)) (hi _ (mA1.inter mB2)),
      integral_indicator_one (mA1.inter mB1), integral_indicator_one (mA1.inter mB2),
      integral_indicator_one (mA2.inter mB1), integral_indicator_one (mA2.inter mB2)]
  have h11 := hα A1 B1 hA1 hB1
  have h12 := hα A1 B2 hA1 hB2
  have h21 := hα A2 B1 hA2 hB1
  have h22 := hα A2 B2 hA2 hB2
  unfold mixDisc at h11 h12 h21 h22
  unfold mixCov
  rw [eVU, eV, eU]
  have e : P.real (A1 ∩ B1) - P.real (A1 ∩ B2) - P.real (A2 ∩ B1) + P.real (A2 ∩ B2) -
      (P.real A1 - P.real A2) * (P.real B1 - P.real B2) =
      (P.real (A1 ∩ B1) - P.real A1 * P.real B1) - (P.real (A1 ∩ B2) - P.real A1 * P.real B2) -
      (P.real (A2 ∩ B1) - P.real A2 * P.real B1) +
      (P.real (A2 ∩ B2) - P.real A2 * P.real B2) := by ring
  rw [e]
  calc _ ≤ |(P.real (A1 ∩ B1) - P.real A1 * P.real B1) -
          (P.real (A1 ∩ B2) - P.real A1 * P.real B2) -
          (P.real (A2 ∩ B1) - P.real A2 * P.real B1)| +
        |P.real (A2 ∩ B2) - P.real A2 * P.real B2| := abs_add_le _ _
    _ ≤ (|(P.real (A1 ∩ B1) - P.real A1 * P.real B1) -
          (P.real (A1 ∩ B2) - P.real A1 * P.real B2)| +
          |P.real (A2 ∩ B1) - P.real A2 * P.real B1|) +
        |P.real (A2 ∩ B2) - P.real A2 * P.real B2| := by gcongr; exact abs_sub _ _
    _ ≤ ((|P.real (A1 ∩ B1) - P.real A1 * P.real B1| +
          |P.real (A1 ∩ B2) - P.real A1 * P.real B2|) +
          |P.real (A2 ∩ B1) - P.real A2 * P.real B1|) +
        |P.real (A2 ∩ B2) - P.real A2 * P.real B2| := by gcongr; exact abs_sub _ _
    _ ≤ 4 * a := by linarith

/-! ### Theorem 14.13.1 -/

/-- Hansen, **Theorem 14.13.1** (p. 459), for two σ-fields with discrepancy bound `α`: if
`X` is `G`-measurable with `|X| ≤ C₁` and `Z` is `H`-measurable with `|Z| ≤ C₂`, then
`|cov(X, Z)| ≤ 4C₁C₂α`. -/
theorem mix_cov_bdd_le (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ}
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {C₁ C₂ : ℝ} (hXb : ∀ ω, |X ω| ≤ C₁) (hZb : ∀ ω, |Z ω| ≤ C₂) :
    |mixCov P X Z| ≤ 4 * C₁ * C₂ * a := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hXb ω₀)
  have hZm : AEStronglyMeasurable Z P := (hZ.mono hH le_rfl).aestronglyMeasurable
  have hZint : Integrable Z P := (integrable_const C₂).mono' hZm
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hZb ω)
  -- first step, in `G`
  set W : Ω → ℝ := fun ω => Z ω - ∫ ω, Z ω ∂P with hWdef
  have hW : Integrable W P := hZint.sub (integrable_const _)
  set η := mixSign (P[W | G]) with hηdef
  have hηm : Measurable[G] η := mix_sign_measurable stronglyMeasurable_condExp.measurable
  have hηm' : AEStronglyMeasurable η P := (hηm.mono hG le_rfl).aestronglyMeasurable
  have h1 := mix_abs_cov_le_condExp hG hX hXb hZint
  rw [mix_integral_abs_condExp hG hW, mix_integral_mul_centred hηm' (mix_abs_sign_le _)
    hZint] at h1
  -- second step, in `H`
  have hηint : Integrable η P := (integrable_const (1 : ℝ)).mono' hηm'
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using mix_abs_sign_le _ ω)
  set W' : Ω → ℝ := fun ω => η ω - ∫ ω, η ω ∂P with hW'def
  have hW' : Integrable W' P := hηint.sub (integrable_const _)
  set ξ := mixSign (P[W' | H]) with hξdef
  have hξm : Measurable[H] ξ := mix_sign_measurable stronglyMeasurable_condExp.measurable
  have hξm' : AEStronglyMeasurable ξ P := (hξm.mono hH le_rfl).aestronglyMeasurable
  have h2 := mix_abs_cov_le_condExp hH hZ hZb hηint
  rw [mix_integral_abs_condExp hH hW', mix_integral_mul_centred hξm' (mix_abs_sign_le _)
    hηint] at h2
  -- the two sign variables
  have h3 := mix_cov_sign_le hG hH hα stronglyMeasurable_condExp.measurable
    stronglyMeasurable_condExp.measurable (V := P[W | G]) (U := P[W' | H])
  rw [← hηdef, ← hξdef, mix_cov_comm] at h3
  rw [mix_cov_comm] at h2
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hZb ω₀)
  calc |mixCov P X Z| ≤ C₁ * mixCov P η Z := h1
    _ ≤ C₁ * |mixCov P η Z| := mul_le_mul_of_nonneg_left (le_abs_self _) hC₁
    _ ≤ C₁ * (C₂ * mixCov P ξ η) := mul_le_mul_of_nonneg_left h2 hC₁
    _ ≤ C₁ * (C₂ * |mixCov P ξ η|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hC₂) hC₁
    _ ≤ C₁ * (C₂ * (4 * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₂) hC₁
    _ = 4 * C₁ * C₂ * a := by ring

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Davydov's covariance inequalities (Hansen Theorem 14.13, pp. 459, 502–504)

Bruce E. Hansen, *Econometrics* (2022), Theorem 14.13 parts 2–3 and the step (14.73) of the
proof, for two sub-σ-fields `G`, `H` with discrepancy bound `α` (`IsAlphaBound`), and their
process versions with `α(ℓ)`. Moments are written `‖Z‖_r = (E|Z|^r)^{1/r}` (`mixNorm`).

* (14.73): `G`-measurable `|X| ≤ C`, `H`-measurable `Z` with `E|Z|^r < ∞` (`r > 1`):
  `|cov(X, Z)| ≤ 6C‖Z‖_r α^{1−1/r}` (`mix_cov_bdd_Lr`), by Hansen's truncation of `Z` at
  `D = α^{−1/r}‖Z‖_r` and Theorem 14.13.1;
* **Theorem 14.13.2** (Davydov): `|cov(X, Z)| ≤ 8‖X‖_r‖Z‖_q α^{1−1/r−1/q}` for
  `1/r + 1/q < 1` (`mix_cov_Lr_Lq`), truncating `X` at `C = α^{−1/r}‖X‖_r` and Hölder's
  inequality with the conjugate exponent of `q`;
* **Theorem 14.13.3**: `E|E(Z | G)| ≤ 6‖Z‖_r α^{1−1/r}` for `E Z = 0`, `r ≥ 1`
  (`mix_condExp_L1`), and the mean-square form `‖E(Z | G)‖₂ ≤ 8‖Z‖_r α^{1/2−1/r}` for
  `r > 2` (`mix_condExp_L2`), used for the mixing CLT.

The degenerate cases `α = 0` and `‖Z‖_r = 0` (where Hansen's truncation level is undefined)
are handled by letting the truncation level tend to `0` or `∞`. For `r = 1` in 14.13.3 the bound
is the contraction `E|E(Z | G)| ≤ E|Z|`.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- Hansen's moment norm `‖Z‖_r = (E|Z|^r)^{1/r}`. -/
noncomputable def mixNorm {m : MeasurableSpace Ω} (P : Measure[m] Ω) (Z : Ω → ℝ) (r : ℝ) : ℝ :=
  (∫ ω, |Z ω| ^ r ∂P) ^ (1 / r)

variable {P : Measure Ω}

omit mΩ in
/-- `‖Z‖_r ≥ 0`. -/
theorem mix_norm_nonneg {m : MeasurableSpace Ω} (P : Measure[m] Ω) (Z : Ω → ℝ) (r : ℝ) :
    0 ≤ mixNorm P Z r :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- `|Z|^r` is integrable for `Z ∈ L^r`. -/
theorem mix_integrable_abs_rpow {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hZ : MemLp Z (ENNReal.ofReal r) P) : Integrable (fun ω => |Z ω| ^ r) P := by
  have h := hZ.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  simpa [Real.norm_eq_abs] using h

omit mΩ in
/-- Bilinearity of the covariance in the second argument. -/
theorem mix_cov_add_right {m : MeasurableSpace Ω} {P : Measure[m] Ω} {X V W : Ω → ℝ}
    (hXV : Integrable (fun ω => X ω * V ω) P) (hXW : Integrable (fun ω => X ω * W ω) P)
    (hV : Integrable V P) (hW : Integrable W P) :
    mixCov P X (fun ω => V ω + W ω) = mixCov P X V + mixCov P X W := by
  unfold mixCov
  simp only [mul_add]
  rw [integral_add hXV hXW, integral_add hV hW]
  ring

variable [IsProbabilityMeasure P]

/-- For bounded `|V| ≤ C`: `|cov(V, W)| ≤ 2C E|W|`. -/
theorem mix_abs_cov_le_L1 {V W : Ω → ℝ} (hVm : AEStronglyMeasurable V P) {C : ℝ}
    (hVb : ∀ ω, |V ω| ≤ C) (hW : Integrable W P) :
    |mixCov P V W| ≤ 2 * C * ∫ ω, |W ω| ∂P := by
  have hb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ C := ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hVb ω
  have hVint : Integrable V P := (integrable_const C).mono' hVm hb
  have hVW : Integrable (fun ω => V ω * W ω) P := hW.bdd_mul hVm hb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hVb ω₀)
  have h1 : |∫ ω, V ω * W ω ∂P| ≤ C * ∫ ω, |W ω| ∂P := by
    calc _ ≤ ∫ ω, |V ω * W ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * |W ω| ∂P := integral_mono hVW.abs (hW.abs.const_mul C) fun ω => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hVb ω) (abs_nonneg _)
      _ = C * ∫ ω, |W ω| ∂P := integral_const_mul _ _
  have h2 : |∫ ω, V ω ∂P| ≤ C := by
    calc _ ≤ ∫ ω, |V ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C ∂P := integral_mono hVint.abs (integrable_const C) hVb
      _ = C := by simp
  have h3 : |∫ ω, W ω ∂P| ≤ ∫ ω, |W ω| ∂P := abs_integral_le_integral_abs
  unfold mixCov
  calc _ ≤ |∫ ω, V ω * W ω ∂P| + |(∫ ω, V ω ∂P) * ∫ ω, W ω ∂P| := abs_sub _ _
    _ ≤ C * ∫ ω, |W ω| ∂P + C * ∫ ω, |W ω| ∂P := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul h2 h3 (abs_nonneg _) hC
    _ = 2 * C * ∫ ω, |W ω| ∂P := by ring

omit [IsProbabilityMeasure P] mΩ in
/-- The tail beyond `D > 0` is dominated: `|Z|1{|Z| > D} ≤ |Z|^r D^{1−r}` for `r ≥ 1`. -/
theorem mix_tail_le {Z : Ω → ℝ} {r D : ℝ} (hr : 1 ≤ r) (hD : 0 < D) (ω : Ω) :
    |(if |Z ω| ≤ D then 0 else Z ω)| ≤ |Z ω| ^ r * D ^ (1 - r) := by
  split_ifs with h
  · rw [abs_zero]
    positivity
  · rw [not_le] at h
    have hz : 0 < |Z ω| := hD.trans h
    have h1 : D ^ (r - 1) ≤ |Z ω| ^ (r - 1) := Real.rpow_le_rpow hD.le h.le (by linarith)
    have h2 := Real.rpow_add hz 1 (r - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (r - 1) = r by ring] at h2
    have h3 : D ^ (r - 1) * D ^ (1 - r) = 1 := by
      rw [← Real.rpow_add hD, show r - 1 + (1 - r) = (0 : ℝ) by ring, Real.rpow_zero]
    have h4 : 0 < D ^ (1 - r) := Real.rpow_pos_of_pos hD _
    rw [h2]
    have h5 : 1 ≤ |Z ω| ^ (r - 1) * D ^ (1 - r) := by nlinarith
    nlinarith

omit [IsProbabilityMeasure P] mΩ in
/-- The rate algebra of Hansen's truncation level `D = Kα^{−1/r}`: `Dα = Kα^{1−1/r}` and
`K^r D^{1−r} = Kα^{1−1/r}`. -/
theorem mix_trunc_algebra {K a r : ℝ} (hK : 0 < K) (ha : 0 < a) (hr : 0 < r) :
    K * a ^ (-1 / r) * a = K * a ^ (1 - 1 / r) ∧
      K ^ r * (K * a ^ (-1 / r)) ^ (1 - r) = K * a ^ (1 - 1 / r) := by
  constructor
  · have h := Real.rpow_add ha (-1 / r) 1
    rw [Real.rpow_one] at h
    rw [show (1 : ℝ) - 1 / r = -1 / r + 1 by ring, h]
    ring
  · rw [Real.mul_rpow hK.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le, ← mul_assoc,
      ← Real.rpow_add hK, show r + (1 - r) = (1 : ℝ) by ring, Real.rpow_one]
    congr 2
    field_simp
    ring

/-- Hansen, (14.73), p. 503: for `G`-measurable `|X| ≤ C` and `H`-measurable `Z` with
`E|Z|^r < ∞` (`r > 1`), `|cov(X, Z)| ≤ 6C‖Z‖_r α^{1−1/r}`. -/
theorem mix_cov_bdd_Lr (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {C : ℝ} (hXb : ∀ ω, |X ω| ≤ C) {r : ℝ} (hr : 1 < r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    |mixCov P X Z| ≤ 6 * C * mixNorm P Z r * a ^ (1 - 1 / r) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hXb ω₀)
  have hXm : AEStronglyMeasurable X P := (hX.mono hG le_rfl).aestronglyMeasurable
  have hXb' : ∀ᵐ ω ∂P, ‖X ω‖ ≤ C := ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hXb ω
  have hZint : Integrable Z P :=
    hZr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le)
  have hZr' := mix_integrable_abs_rpow (by linarith) hZr
  set M := ∫ ω, |Z ω| ^ r ∂P with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  -- the truncation bound for every level `D > 0`
  have key : ∀ D : ℝ, 0 < D → |mixCov P X Z| ≤ 4 * C * D * a + 2 * C * (M * D ^ (1 - r)) := by
    intro D hD
    set V : Ω → ℝ := fun ω => if |Z ω| ≤ D then Z ω else 0 with hVdef
    set W : Ω → ℝ := fun ω => if |Z ω| ≤ D then 0 else Z ω with hWdef
    have hs : MeasurableSet[H] {ω | |Z ω| ≤ D} :=
      measurableSet_le (continuous_abs.measurable.comp hZ) measurable_const
    have hVm : Measurable[H] V := Measurable.ite hs hZ measurable_const
    have hWm : Measurable[H] W := Measurable.ite hs measurable_const hZ
    have hVb : ∀ ω, |V ω| ≤ D := fun ω => by
      simp only [hVdef]
      split_ifs with h
      · exact h
      · simp [hD.le]
    have hVint : Integrable V P := hZint.abs.mono' (hVm.mono hH le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [hVdef, Real.norm_eq_abs]
        split_ifs <;> simp)
    have hWint : Integrable W P := hZint.abs.mono' (hWm.mono hH le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [hWdef, Real.norm_eq_abs]
        split_ifs <;> simp)
    have hsplit : mixCov P X Z = mixCov P X (fun ω => V ω + W ω) := by
      congr 1
      funext ω
      simp only [hVdef, hWdef]
      split_ifs <;> simp
    rw [hsplit, mix_cov_add_right (hVint.bdd_mul hXm hXb') (hWint.bdd_mul hXm hXb') hVint
      hWint]
    have h1 := mix_cov_bdd_le hG hH hα hX hVm hXb hVb
    have h2 := mix_abs_cov_le_L1 hXm hXb hWint
    have h3 : ∫ ω, |W ω| ∂P ≤ M * D ^ (1 - r) := by
      calc ∫ ω, |W ω| ∂P ≤ ∫ ω, |Z ω| ^ r * D ^ (1 - r) ∂P :=
            integral_mono hWint.abs (hZr'.mul_const _) fun ω => mix_tail_le hr.le hD ω
        _ = M * D ^ (1 - r) := integral_mul_const _ _
    calc |mixCov P X V + mixCov P X W| ≤ |mixCov P X V| + |mixCov P X W| := abs_add_le _ _
      _ ≤ 4 * C * D * a + 2 * C * (M * D ^ (1 - r)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hRHS : 0 ≤ 6 * C * mixNorm P Z r * a ^ (1 - 1 / r) :=
    mul_nonneg (mul_nonneg (by positivity) (mix_norm_nonneg P Z r)) (Real.rpow_nonneg ha _)
  rcases hM0.lt_or_eq with hM | hM
  · rcases ha.lt_or_eq with ha' | ha'
    · -- the main case: Hansen's truncation level
      set K := mixNorm P Z r with hKdef
      have hKpos : 0 < K := Real.rpow_pos_of_pos hM _
      have hKM : K ^ r = M := by
        rw [hKdef, mixNorm, ← Real.rpow_mul hM0, show 1 / r * r = (1 : ℝ) by field_simp,
          Real.rpow_one]
      obtain ⟨e1, e2⟩ := mix_trunc_algebra hKpos ha' (by linarith : 0 < r)
      have hD : 0 < K * a ^ (-1 / r) := mul_pos hKpos (Real.rpow_pos_of_pos ha' _)
      have := key _ hD
      rw [mul_assoc (4 * C), e1, ← hKM, e2] at this
      linarith
    · -- `α = 0`: let the truncation level tend to infinity
      have hlim : Tendsto (fun D : ℝ => 4 * C * D * a + 2 * C * (M * D ^ (1 - r))) atTop
          (𝓝 0) := by
        rw [← ha']
        have h := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < r - 1)).const_mul (2 * C * M)
        simp only [mul_zero, zero_add] at h ⊢
        refine h.congr fun D => ?_
        rw [show -(r - 1) = 1 - r by ring]
        ring
      have : |mixCov P X Z| ≤ 0 := ge_of_tendsto hlim
        ((eventually_gt_atTop 0).mono fun D hD => key D hD)
      linarith
  · -- `E|Z|^r = 0`: let the truncation level tend to zero
    have hlim : Tendsto (fun D : ℝ => 4 * C * D * a + 2 * C * (M * D ^ (1 - r))) (𝓝[>] 0)
        (𝓝 0) := by
      rw [← hM]
      have h : Tendsto (fun D : ℝ => 4 * C * D * a) (𝓝 0) (𝓝 (4 * C * 0 * a)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
      simp only [mul_zero, zero_mul, add_zero] at h ⊢
      exact h.mono_left nhdsWithin_le_nhds
    have : |mixCov P X Z| ≤ 0 := ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun D hD => key D hD)
    linarith

omit [IsProbabilityMeasure P] in
/-- `|Z| ∈ L^q` for `Z ∈ L^q`. -/
theorem mix_memLp_abs {Z : Ω → ℝ} {q : ℝ} (hZ : MemLp Z (ENNReal.ofReal q) P) :
    MemLp (fun ω => |Z ω|) (ENNReal.ofReal q) P := by
  simpa [Real.norm_eq_abs] using hZ.norm

/-- Lyapunov's inequality through Hölder: `E|Z| ≤ ‖Z‖_q` for `q > 1`. -/
theorem mix_integral_abs_le_norm {Z : Ω → ℝ} {q : ℝ} (hq : 1 < q)
    (hZ : MemLp Z (ENNReal.ofReal q) P) : ∫ ω, |Z ω| ∂P ≤ mixNorm P Z q := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) hpq
    (ae_of_all _ fun ω => abs_nonneg (Z ω)) (ae_of_all _ fun _ => zero_le_one)
    (mix_memLp_abs hZ) (memLp_const (1 : ℝ))
  simpa [mixNorm] using h

omit [IsProbabilityMeasure P] mΩ in
/-- The tail of `X` beyond `C > 0` in `L^p`: `|X|^p 1{|X| > C} ≤ |X|^r C^{p−r}` for `p ≤ r`. -/
theorem mix_tail_rpow_le {X : Ω → ℝ} {p r C : ℝ} (hp : 0 < p) (hpr : p ≤ r) (hC : 0 < C)
    (ω : Ω) : |(if |X ω| ≤ C then 0 else X ω)| ^ p ≤ |X ω| ^ r * C ^ (p - r) := by
  split_ifs with h
  · rw [abs_zero, Real.zero_rpow hp.ne']
    positivity
  · rw [not_le] at h
    have hx : 0 < |X ω| := hC.trans h
    have h1 : |X ω| ^ (p - r) ≤ C ^ (p - r) :=
      Real.rpow_le_rpow_of_nonpos hC h.le (by linarith)
    have h2 := Real.rpow_add hx r (p - r)
    rw [show r + (p - r) = p by ring] at h2
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)

/-- Hansen, **Theorem 14.13.2** (p. 459), main case `α > 0`, `‖X‖_r > 0`. -/
theorem mix_cov_Lr_Lq_pos (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 < a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : 1 / r + 1 / q < 1)
    (hXr : MemLp X (ENNReal.ofReal r) P) (hZq : MemLp Z (ENNReal.ofReal q) P)
    (hKx : 0 < mixNorm P X r) :
    |mixCov P X Z| ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) := by
  -- the conjugate exponent `p` of `q`
  set p := q / (q - 1) with hpdef
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hqp : p.HolderConjugate q := hpq.symm
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := div_pos (by linarith) hq1
  have hpinv : 1 / p = 1 - 1 / q := by
    rw [hpdef]
    field_simp
  have hpr : p < r := by
    have h1 : 1 / r < 1 / p := by rw [hpinv]; linarith
    have := (one_div_lt_one_div (by linarith) hp0).1 h1
    linarith
  set Kx := mixNorm P X r with hKxdef
  set Kz := mixNorm P Z q with hKzdef
  set Mx := ∫ ω, |X ω| ^ r ∂P with hMxdef
  have hMx0 : 0 ≤ Mx := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hKxM : Kx ^ r = Mx := by
    rw [hKxdef, mixNorm, ← Real.rpow_mul hMx0, show 1 / r * r = (1 : ℝ) by field_simp,
      Real.rpow_one]
  have hXint : Integrable X P :=
    hXr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le)
  have hZint : Integrable Z P :=
    hZq.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le)
  have hXr' := mix_integrable_abs_rpow (by linarith) hXr
  -- truncation of `X` at `C = Kx α^{−1/r}`
  set C := Kx * a ^ (-1 / r) with hCdef
  have hC : 0 < C := mul_pos hKx (Real.rpow_pos_of_pos ha _)
  set V : Ω → ℝ := fun ω => if |X ω| ≤ C then X ω else 0 with hVdef
  set W : Ω → ℝ := fun ω => if |X ω| ≤ C then 0 else X ω with hWdef
  have hs : MeasurableSet[G] {ω | |X ω| ≤ C} :=
    measurableSet_le (continuous_abs.measurable.comp hX) measurable_const
  have hVm : Measurable[G] V := Measurable.ite hs hX measurable_const
  have hWm : Measurable[G] W := Measurable.ite hs measurable_const hX
  have hVb : ∀ ω, |V ω| ≤ C := fun ω => by
    simp only [hVdef]
    split_ifs with h
    · exact h
    · simp [hC.le]
  have hVint : Integrable V P := hXint.abs.mono' (hVm.mono hG le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      simp only [hVdef, Real.norm_eq_abs]
      split_ifs <;> simp)
  have hWle : ∀ ω, ‖W ω‖ ≤ ‖X ω‖ := fun ω => by
    simp only [hWdef, Real.norm_eq_abs]
    split_ifs <;> simp
  have hWint : Integrable W P :=
    hXint.abs.mono' (hWm.mono hG le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hWle ω)
  have hWp : MemLp W (ENNReal.ofReal p) P :=
    (hXr.mono_exponent (ENNReal.ofReal_le_ofReal hpr.le)).of_le
      (hWm.mono hG le_rfl).aestronglyMeasurable (ae_of_all _ hWle)
  have hZm : AEStronglyMeasurable Z P := (hZ.mono hH le_rfl).aestronglyMeasurable
  have hZV : Integrable (fun ω => Z ω * V ω) P :=
    hZint.mul_bdd (hVm.mono hG le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hVb ω)
  have hZW : Integrable (fun ω => Z ω * W ω) P := by
    have := hqp.ennrealOfReal
    have h := hWp.integrable_mul hZq
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have hsplit : mixCov P X Z = mixCov P V Z + mixCov P W Z := by
    have hXsplit : X = fun ω => V ω + W ω := by
      funext ω
      simp only [hVdef, hWdef]
      split_ifs <;> simp
    rw [mix_cov_comm P X Z, mix_cov_comm P V Z, mix_cov_comm P W Z]
    conv_lhs => rw [hXsplit]
    exact mix_cov_add_right hZV hZW hVint hWint
  have h1 := mix_cov_bdd_Lr hG hH ha.le hα hVm hZ hVb hq hZq
  have hp1 : 1 < p := (Real.holderConjugate_iff.1 hqp).1
  have h2 : |mixCov P W Z| ≤ 2 * mixNorm P W p * Kz := by
    have hH1 : ∫ ω, |W ω| * |Z ω| ∂P ≤ mixNorm P W p * Kz :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hqp (ae_of_all _ fun ω => abs_nonneg (W ω))
        (ae_of_all _ fun ω => abs_nonneg (Z ω)) (mix_memLp_abs hWp) (mix_memLp_abs hZq)
    have hW1 := mix_integral_abs_le_norm hp1 hWp
    have hZ1 := mix_integral_abs_le_norm hq hZq
    have hWn := mix_norm_nonneg P W p
    unfold mixCov
    calc _ ≤ |∫ ω, W ω * Z ω ∂P| + |(∫ ω, W ω ∂P) * ∫ ω, Z ω ∂P| := abs_sub _ _
      _ ≤ mixNorm P W p * Kz + mixNorm P W p * Kz := by
          gcongr
          · calc _ ≤ ∫ ω, |W ω * Z ω| ∂P := abs_integral_le_integral_abs
              _ = ∫ ω, |W ω| * |Z ω| ∂P := by simp only [abs_mul]
              _ ≤ _ := hH1
          · rw [abs_mul]
            exact mul_le_mul (abs_integral_le_integral_abs.trans hW1)
              (abs_integral_le_integral_abs.trans hZ1) (abs_nonneg _) hWn
      _ = 2 * mixNorm P W p * Kz := by ring
  have h3 : mixNorm P W p ≤ (Mx * C ^ (p - r)) ^ (1 / p) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
      (by positivity)
    calc ∫ ω, |W ω| ^ p ∂P ≤ ∫ ω, |X ω| ^ r * C ^ (p - r) ∂P :=
          integral_mono (mix_integrable_abs_rpow hp0 hWp) (hXr'.mul_const _)
            fun ω => mix_tail_rpow_le hp0 hpr.le hC ω
      _ = Mx * C ^ (p - r) := integral_mul_const _ _
  -- the rate algebra
  have e1 : C * a ^ (1 - 1 / q) = Kx * a ^ (1 - 1 / r - 1 / q) := by
    rw [hCdef, mul_assoc, ← Real.rpow_add ha]
    congr 1
    ring_nf
  have e2 : (Mx * C ^ (p - r)) ^ (1 / p) = Kx * a ^ (1 - 1 / r - 1 / q) := by
    rw [← hKxM, hCdef, Real.mul_rpow hKx.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      ← mul_assoc, ← Real.rpow_add hKx, show r + (p - r) = p by ring,
      Real.mul_rpow (Real.rpow_nonneg hKx.le _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul hKx.le, ← Real.rpow_mul ha.le, show p * (1 / p) = (1 : ℝ) by field_simp,
      Real.rpow_one]
    congr 1
    have : -1 / r * (p - r) * (1 / p) = -1 / r + 1 / p := by
      field_simp
      ring
    rw [this, hpinv]
    ring_nf
  have hKz0 : 0 ≤ Kz := mix_norm_nonneg P Z q
  rw [hsplit]
  calc |mixCov P V Z + mixCov P W Z| ≤ |mixCov P V Z| + |mixCov P W Z| := abs_add_le _ _
    _ ≤ 6 * C * Kz * a ^ (1 - 1 / q) + 2 * (Mx * C ^ (p - r)) ^ (1 / p) * Kz := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 6 * Kz * (C * a ^ (1 - 1 / q)) + 2 * (Mx * C ^ (p - r)) ^ (1 / p) * Kz := by ring
    _ = 8 * Kx * Kz * a ^ (1 - 1 / r - 1 / q) := by rw [e1, e2]; ring

omit [IsProbabilityMeasure P] in
/-- If `‖X‖_r = 0` then `X = 0` almost surely and `cov(X, Z) = 0`. -/
theorem mix_cov_eq_zero_of_norm {X Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hXr : MemLp X (ENNReal.ofReal r) P) (h0 : mixNorm P X r = 0) : mixCov P X Z = 0 := by
  have hM : ∫ ω, |X ω| ^ r ∂P = 0 := by
    rw [mixNorm] at h0
    exact (Real.rpow_eq_zero (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)).1 h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (mix_integrable_abs_rpow hr hXr)).1 hM
  have hX0 : X =ᵐ[P] 0 := hae.mono fun ω hω => by
    have := (Real.rpow_eq_zero (abs_nonneg (X ω)) hr.ne').1 hω
    simpa using this
  unfold mixCov
  rw [integral_eq_zero_of_ae (hX0.mono fun ω hω => by simp [hω]),
    integral_eq_zero_of_ae hX0]
  ring

/-- Hansen, **Theorem 14.13.2** (p. 459), Davydov's inequality, for two σ-fields with
discrepancy bound `α ≥ 0`: for `G`-measurable `X` and `H`-measurable `Z` with `E|X|^r < ∞`,
`E|Z|^q < ∞` and `1/r + 1/q < 1`,
`|cov(X, Z)| ≤ 8 (E|X|^r)^{1/r} (E|Z|^q)^{1/q} α^{1−1/r−1/q}`. -/
theorem mix_cov_Lr_Lq (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {X Z : Ω → ℝ} (hX : Measurable[G] X) (hZ : Measurable[H] Z)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : 1 / r + 1 / q < 1)
    (hXr : MemLp X (ENNReal.ofReal r) P) (hZq : MemLp Z (ENNReal.ofReal q) P) :
    |mixCov P X Z| ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) := by
  have hRHS : 0 ≤ 8 * mixNorm P X r * mixNorm P Z q * a ^ (1 - 1 / r - 1 / q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mix_norm_nonneg P X r))
      (mix_norm_nonneg P Z q)) (Real.rpow_nonneg ha _)
  rcases (mix_norm_nonneg P X r).lt_or_eq with hK | hK
  · rcases ha.lt_or_eq with ha' | ha'
    · exact mix_cov_Lr_Lq_pos hG hH ha' hα hX hZ hr hq hrq hXr hZq hK
    · -- `α = 0`: every `b > 0` is a bound; let `b → 0`
      have he : 0 < 1 - 1 / r - 1 / q := by linarith
      have hb : ∀ b : ℝ, 0 < b → |mixCov P X Z| ≤
          8 * mixNorm P X r * mixNorm P Z q * b ^ (1 - 1 / r - 1 / q) := fun b hb =>
        mix_cov_Lr_Lq_pos hG hH hb (mix_isAlphaBound_mono hα le_rfl le_rfl (by linarith))
          hX hZ hr hq hrq hXr hZq hK
      have hlim : Tendsto (fun b : ℝ => 8 * mixNorm P X r * mixNorm P Z q *
          b ^ (1 - 1 / r - 1 / q)) (𝓝[>] 0) (𝓝 (8 * mixNorm P X r * mixNorm P Z q *
          (0 : ℝ) ^ (1 - 1 / r - 1 / q))) :=
        ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto.const_mul _).mono_left
          nhdsWithin_le_nhds
      have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun b hb' => hb b hb')
      rw [← ha']
      exact this
  · rw [mix_cov_eq_zero_of_norm (by linarith) hXr hK.symm, abs_zero]
    exact hRHS

/-- Hansen, **Theorem 14.13.3** (p. 459), for two σ-fields with discrepancy bound `α ≥ 0`: for
`H`-measurable `Z` with `E Z = 0` and `E|Z|^r < ∞`, `r ≥ 1`,
`E|E(Z | G)| ≤ 6 (E|Z|^r)^{1/r} α^{1−1/r}`. -/
theorem mix_condExp_L1 (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {Z : Ω → ℝ} (hZ : Measurable[H] Z) (hZ0 : ∫ ω, Z ω ∂P = 0)
    {r : ℝ} (hr : 1 ≤ r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    ∫ ω, |(P[Z | G]) ω| ∂P ≤ 6 * mixNorm P Z r * a ^ (1 - 1 / r) := by
  have hZint : Integrable Z P :=
    hZr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)
  rcases hr.lt_or_eq with hr' | hr'
  · have hηm : Measurable[G] (mixSign (P[Z | G])) :=
      mix_sign_measurable stronglyMeasurable_condExp.measurable
    have h := mix_cov_bdd_Lr hG hH ha hα hηm hZ (mix_abs_sign_le _) hr' hZr
    have e : ∫ ω, |(P[Z | G]) ω| ∂P = mixCov P (mixSign (P[Z | G])) Z := by
      rw [mix_integral_abs_condExp hG hZint, ← mix_integral_mul_centred
        ((hηm.mono hG le_rfl).aestronglyMeasurable) (mix_abs_sign_le _) hZint, hZ0]
      simp
    rw [e]
    calc _ ≤ |mixCov P (mixSign (P[Z | G])) Z| := le_abs_self _
      _ ≤ 6 * 1 * mixNorm P Z r * a ^ (1 - 1 / r) := h
      _ = 6 * mixNorm P Z r * a ^ (1 - 1 / r) := by ring
  · subst hr'
    have hn : mixNorm P Z 1 = ∫ ω, |Z ω| ∂P := by simp [mixNorm]
    rw [hn, show (1 : ℝ) - 1 / 1 = 0 by norm_num, Real.rpow_zero, mul_one]
    calc _ ≤ ∫ ω, |Z ω| ∂P := integral_abs_condExp_le Z
      _ ≤ 6 * ∫ ω, |Z ω| ∂P := by
          have h0 : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg (Z ω)
          linarith

/-- The mean-square form of Theorem 14.13.3 (McLeish's inequality), from Theorem 14.13.2 with
`X = E(Z | G)`: for `H`-measurable `Z` with `E Z = 0` and `E|Z|^r < ∞`, `r > 2`,
`(E[E(Z | G)²])^{1/2} ≤ 8 (E|Z|^r)^{1/r} α^{1/2−1/r}`. -/
theorem mix_condExp_L2 (hG : G ≤ mΩ) (hH : H ≤ mΩ) {a : ℝ} (ha : 0 ≤ a)
    (hα : IsAlphaBound P G H a) {Z : Ω → ℝ} (hZ : Measurable[H] Z) (hZ0 : ∫ ω, Z ω ∂P = 0)
    {r : ℝ} (hr : 2 < r) (hZr : MemLp Z (ENNReal.ofReal r) P) :
    √(∫ ω, (P[Z | G]) ω ^ 2 ∂P) ≤ 8 * mixNorm P Z r * a ^ (1 / 2 - 1 / r) := by
  have hZ2 : MemLp Z 2 P := by
    have := hZr.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  set X := P[Z | G] with hXdef
  have hX2 : MemLp X 2 P := MemLp.condExp (m := G) (by norm_num) hZ2
  have hX2' : MemLp X (ENNReal.ofReal 2) P := by simpa using hX2
  have hXm : Measurable[G] X := stronglyMeasurable_condExp.measurable
  have hZint : Integrable Z P := hZ2.integrable one_le_two
  have hXZ : Integrable (X * Z) P := hX2.integrable_mul hZ2
  -- `E[X Z] = E[X²]`
  have hproj : ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω ^ 2 ∂P := by
    calc ∫ ω, X ω * Z ω ∂P = ∫ ω, (X * Z) ω ∂P := rfl
      _ = ∫ ω, (P[X * Z | G]) ω ∂P := (integral_condExp hG).symm
      _ = ∫ ω, X ω * X ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
            stronglyMeasurable_condExp hXZ hZint)
      _ = ∫ ω, X ω ^ 2 ∂P := by simp only [sq]
  have hcov : mixCov P X Z = ∫ ω, X ω ^ 2 ∂P := by
    unfold mixCov
    rw [hZ0, hproj, mul_zero, sub_zero]
  have hD := mix_cov_Lr_Lq hG hH ha hα hXm hZ (by norm_num : (1 : ℝ) < 2) (by linarith)
    (by
      have : 1 / r < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith) hX2' hZr
  have hn2 : mixNorm P X 2 = √(∫ ω, X ω ^ 2 ∂P) := by
    rw [mixNorm, Real.sqrt_eq_rpow]
    congr 2
    funext ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hcov, hn2, show 1 - 1 / 2 - 1 / r = 1 / 2 - 1 / r by ring] at hD
  set S := ∫ ω, X ω ^ 2 ∂P with hSdef
  have hS0 : 0 ≤ S := integral_nonneg fun ω => sq_nonneg _
  rw [abs_of_nonneg hS0] at hD
  have hsq : √S * √S = S := Real.mul_self_sqrt hS0
  rcases (Real.sqrt_nonneg S).lt_or_eq with hpos | hzero
  · have : √S * √S ≤ √S * (8 * mixNorm P Z r * a ^ (1 / 2 - 1 / r)) := by
      rw [hsq]
      linarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mix_norm_nonneg P Z r))
      (Real.rpow_nonneg ha _)

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mixing implies ergodicity; the process forms of Theorems 14.13–14.14 (Hansen §14.12)

Bruce E. Hansen, *Econometrics* (2022), pp. 458–459.

* p. 458: "a mixing process is ergodic". For a strictly stationary `ℤ`-indexed process with
  `α(ℓ) → 0`, every shift-invariant event has probability `0` or `1` (`mix_ergodic`). Hansen
  argues through the Cesàro characterisation (14.5); the proof here approximates the invariant
  event by a cylinder event `C` depending on `Y_{−N}, …, Y_N` and uses
  `|P(C ∩ θ^{n+2N}C) − P(C)²| ≤ α(n) → 0`, the step of F5's `erg_of_isHayashiErgodic`.
* **Theorem 14.14** (p. 459): an i.i.d. process is strong mixing and ergodic (`theorem_14_14`).
* **Theorem 14.13** (p. 459) for a pair process `(X_t, Z_t)`, whose σ-fields `ℱ_{−∞}^t`,
  `ℱ_t^∞` are generated by the pairs: parts 1–3 (`theorem_14_13_1`, `theorem_14_13_2`,
  `theorem_14_13_3`) as instances of the σ-field forms.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open scoped ENNReal symmDiff

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]

omit mΩ in
/-- A cylinder event on coordinates in `[−N, N]` is in `ℱ_{−∞}^N`. -/
theorem mix_cyl_past {X : ℤ → Ω → E} {s : Finset ℤ} {S : Set (s → E)} (hS : MeasurableSet S)
    {N : ℕ} (hN : ∀ i ∈ s, i ≤ N) :
    MeasurableSet[pastSigma X N] (procPath X ⁻¹' MeasureTheory.cylinder s S) := by
  let _ : MeasurableSpace Ω := pastSigma X N
  have hm : Measurable fun ω => s.restrict (procPath X ω) :=
    measurable_pi_iff.2 fun i => mix_measurable_past (hN i i.2)
  exact hm hS

omit mΩ in
/-- The shifted cylinder event `θ^k C` (coordinates `k + i`, `i ∈ s ⊆ [−N, N]`) is in
`ℱ_{k−N}^∞`. -/
theorem mix_cyl_fut {X : ℤ → Ω → E} {s : Finset ℤ} {S : Set (s → E)} (hS : MeasurableSet S)
    {N : ℕ} (hN : ∀ i ∈ s, -(N : ℤ) ≤ i) (k : ℤ) :
    MeasurableSet[futSigma X (k - N)]
      (procPath X ⁻¹' (tshift k ⁻¹' MeasureTheory.cylinder s S)) := by
  let _ : MeasurableSpace Ω := futSigma X (k - N)
  have hm : Measurable fun ω => s.restrict (tshift k (procPath X ω)) :=
    measurable_pi_iff.2 fun i => by
      have := hN i i.2
      exact mix_measurable_fut (show k - N ≤ k + i by omega)
  exact hm hS

/-- Hansen, p. 458: a strictly stationary strong mixing process is ergodic. -/
theorem mix_ergodic {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (hmix : IsStrongMixing P X) : IsErgodicProc P X := by
  intro A hA hinv
  set μ := procLaw P X with hμdef
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_procLaw X
  have hΦ := measurable_procPath hX
  rw [← Measure.map_apply hΦ hA]
  change μ A = 0 ∨ μ A = 1
  set a := μ.real A with ha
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
    set N : ℕ := s.sup Int.natAbs with hNdef
    have hN1 : ∀ i ∈ s, i ≤ N := fun i hi => by
      have := Finset.le_sup (f := Int.natAbs) hi
      omega
    have hN2 : ∀ i ∈ s, -(N : ℤ) ≤ i := fun i hi => by
      have := Finset.le_sup (f := Int.natAbs) hi
      omega
    set c := μ.real (MeasureTheory.cylinder s S) with hc
    have hc0 : 0 ≤ c := measureReal_nonneg
    have hc1 : c ≤ 1 := measureReal_le_one
    -- `μ(C ∩ θ^{n+2N}C)` is within `α(n)` of `c²`
    have hmixn : ∀ n : ℕ, |μ.real (MeasureTheory.cylinder s S ∩
        tshift ((n : ℤ) + 2 * N) ⁻¹' MeasureTheory.cylinder s S) - c * c| ≤
        alphaMix P X n := by
      intro n
      set k : ℤ := (n : ℤ) + 2 * N
      have hpre := measurePreserving_tshift hX hst k
      have hA' : MeasurableSet[pastSigma X ((k - N) - n)]
          (procPath X ⁻¹' MeasureTheory.cylinder s S) := by
        rw [show k - N - n = ((N : ℕ) : ℤ) by ring]
        exact mix_cyl_past hS hN1
      have hB' := mix_cyl_fut (X := X) hS hN2 k
      have hd := mix_le_alphaMix (P := P) hA' hB'
      have e1 : μ.real (MeasureTheory.cylinder s S ∩ tshift k ⁻¹' MeasureTheory.cylinder s S) =
          P.real (procPath X ⁻¹' MeasureTheory.cylinder s S ∩
            procPath X ⁻¹' (tshift k ⁻¹' MeasureTheory.cylinder s S)) := by
        rw [measureReal_def, measureReal_def, hμdef, procLaw,
          Measure.map_apply hΦ (hCm.inter ((measurable_tshift k) hCm))]
        rfl
      have e2 : P.real (procPath X ⁻¹' MeasureTheory.cylinder s S) = c := by
        rw [hc, measureReal_def, measureReal_def, hμdef, procLaw, Measure.map_apply hΦ hCm]
      have e3 : P.real (procPath X ⁻¹' (tshift k ⁻¹' MeasureTheory.cylinder s S)) = c := by
        rw [hc, measureReal_def, measureReal_def, ← Measure.map_apply hΦ
          ((measurable_tshift k) hCm), ← procLaw, ← hμdef, hpre.measure_preimage
          hCm.nullMeasurableSet]
      unfold mixDisc at hd
      rw [e1, show c * c = P.real (procPath X ⁻¹' MeasureTheory.cylinder s S) *
        P.real (procPath X ⁻¹' (tshift k ⁻¹' MeasureTheory.cylinder s S)) by rw [e2, e3]]
      exact hd
    have hlim : Tendsto (fun n : ℕ => μ.real (MeasureTheory.cylinder s S ∩
        tshift ((n : ℤ) + 2 * N) ⁻¹' MeasureTheory.cylinder s S)) atTop (𝓝 (c * c)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg) (fun n => by
        rw [Real.dist_eq]
        exact hmixn n) hmix
    have hbound : ∀ n : ℕ, |a - μ.real (MeasureTheory.cylinder s S ∩
        tshift ((n : ℤ) + 2 * N) ⁻¹' MeasureTheory.cylinder s S)| ≤
        2 * μ.real (A ∆ MeasureTheory.cylinder s S) :=
      fun n => erg_abs_sub_inter_preimage_le (measurePreserving_tshift hX hst _) hA hCm
        (hinv _)
    have hlim' : |a - c * c| ≤ 2 * μ.real (A ∆ MeasureTheory.cylinder s S) :=
      le_of_tendsto' ((tendsto_const_nhds.sub hlim).abs) hbound
    have hca : |c - a| ≤ μ.real (A ∆ MeasureTheory.cylinder s S) := by
      rw [abs_sub_comm, symmDiff_comm]
      have := erg_abs_measureReal_sub_le μ A (MeasureTheory.cylinder s S)
      rwa [symmDiff_comm] at this
    have ha0 : 0 ≤ a := measureReal_nonneg
    have ha1 : a ≤ 1 := measureReal_le_one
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

/-- Hansen, **Theorem 14.14** (p. 459): an i.i.d. process `Y_t` (`t ∈ ℤ`) is strong mixing
(indeed `α(ℓ) = 0` for `ℓ ≥ 1`, `theorem_14_14_alpha`) and ergodic. -/
theorem theorem_14_14 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P)
    (hid : ∀ t, IdentDistrib (X t) (X 0) P P) :
    IsStrongMixing P X ∧ IsErgodicProc P X :=
  ⟨theorem_14_14_mixing hX hind,
    mix_ergodic hX (theorem_14_1 hX hind hid) (theorem_14_14_mixing hX hind)⟩

/-! ### Theorem 14.13 for a pair process -/

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit mΩ in
/-- `X_{t−ℓ}` (first component of the pair) is `ℱ_{−∞}^{t−ℓ}`-measurable. -/
theorem mix_fst_past {U : ℤ → Ω → ℝ × ℝ} (s : ℤ) :
    Measurable[pastSigma U s] fun ω => (U s ω).1 :=
  measurable_fst.comp (mix_measurable_past le_rfl)

omit mΩ in
/-- `Z_t` (second component of the pair) is `ℱ_t^∞`-measurable. -/
theorem mix_snd_fut {U : ℤ → Ω → ℝ × ℝ} (s : ℤ) :
    Measurable[futSigma U s] fun ω => (U s ω).2 :=
  measurable_snd.comp (mix_measurable_fut le_rfl)

/-- Hansen, **Theorem 14.13.1** (p. 459): with `ℱ_{−∞}^t`, `ℱ_t^∞` generated by the pairs
`U_t = (X_t, Z_t)`, if `|X_t| ≤ C₁` and `|Z_t| ≤ C₂` then
`|cov(X_{t−ℓ}, Z_t)| ≤ 4C₁C₂α(ℓ)`. -/
theorem theorem_14_13_1 {U : ℤ → Ω → ℝ × ℝ} (hU : ∀ t, Measurable (U t)) (t : ℤ) (ℓ : ℕ)
    {C₁ C₂ : ℝ} (hX : ∀ ω, |(U (t - ℓ) ω).1| ≤ C₁) (hZ : ∀ ω, |(U t ω).2| ≤ C₂) :
    |mixCov P (fun ω => (U (t - ℓ) ω).1) (fun ω => (U t ω).2)| ≤
      4 * C₁ * C₂ * alphaMix P U ℓ :=
  mix_cov_bdd_le (mix_pastSigma_le hU _) (mix_futSigma_le hU t)
    (mix_isAlphaBound_alphaMix ℓ t) (mix_fst_past _) (mix_snd_fut t) hX hZ

/-- Hansen, **Theorem 14.13.2** (p. 459), Davydov's inequality: if `E|X_t|^r < ∞`,
`E|Z_t|^q < ∞` and `1/r + 1/q < 1`, then
`|cov(X_{t−ℓ}, Z_t)| ≤ 8 (E|X|^r)^{1/r} (E|Z|^q)^{1/q} α(ℓ)^{1−1/r−1/q}`. -/
theorem theorem_14_13_2 {U : ℤ → Ω → ℝ × ℝ} (hU : ∀ t, Measurable (U t)) (t : ℤ) (ℓ : ℕ)
    {r q : ℝ} (hr : 1 < r) (hq : 1 < q) (hrq : 1 / r + 1 / q < 1)
    (hXr : MemLp (fun ω => (U (t - ℓ) ω).1) (ENNReal.ofReal r) P)
    (hZq : MemLp (fun ω => (U t ω).2) (ENNReal.ofReal q) P) :
    |mixCov P (fun ω => (U (t - ℓ) ω).1) (fun ω => (U t ω).2)| ≤
      8 * mixNorm P (fun ω => (U (t - ℓ) ω).1) r * mixNorm P (fun ω => (U t ω).2) q *
        alphaMix P U ℓ ^ (1 - 1 / r - 1 / q) :=
  mix_cov_Lr_Lq (mix_pastSigma_le hU _) (mix_futSigma_le hU t) (mix_alphaMix_nonneg U ℓ)
    (mix_isAlphaBound_alphaMix ℓ t) (mix_fst_past _) (mix_snd_fut t) hr hq hrq hXr hZq

/-- Hansen, **Theorem 14.13.3** (p. 459): if `E Z_t = 0` and `E|Z_t|^r < ∞`, `r ≥ 1`, then
`E|E(Z_t | ℱ_{−∞}^{t−ℓ})| ≤ 6 (E|Z_t|^r)^{1/r} α(ℓ)^{1−1/r}`. -/
theorem theorem_14_13_3 {U : ℤ → Ω → ℝ × ℝ} (hU : ∀ t, Measurable (U t)) (t : ℤ) (ℓ : ℕ)
    (hZ0 : ∫ ω, (U t ω).2 ∂P = 0) {r : ℝ} (hr : 1 ≤ r)
    (hZr : MemLp (fun ω => (U t ω).2) (ENNReal.ofReal r) P) :
    ∫ ω, |(P[fun ω => (U t ω).2 | pastSigma U (t - ℓ)]) ω| ∂P ≤
      6 * mixNorm P (fun ω => (U t ω).2) r * alphaMix P U ℓ ^ (1 - 1 / r) :=
  mix_condExp_L1 (mix_pastSigma_le hU _) (mix_futSigma_le hU t) (mix_alphaMix_nonneg U ℓ)
    (mix_isAlphaBound_alphaMix ℓ t) (mix_snd_fut t) hZ0 hr hZr

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The CLT for mixing processes (Hansen §14.13, pp. 459–460, 504–505)

Bruce E. Hansen, *Econometrics* (2022), §14.13.

* p. 460: `Σ_ℓ |γ(ℓ)| ≤ 8 (E|u|^r)^{2/r} Σ_ℓ α(ℓ)^{1−2/r}`, so the long-run variance (14.17)
  converges when `E|u|^r < ∞` and `Σ α(ℓ)^{1−2/r} < ∞` (`eq_14_17_bound`, `eq_14_17`), with
  Davydov's inequality (Theorem 14.13.2) for `X = u_0`, `Z = u_ℓ`.
* **Theorem 14.15** (`theorem_14_15`), proved through Gordin's CLT (F5 `gordin_clt`): the
  mean-square form of Theorem 14.13.3 (`mix_condExp_L2`) gives
  `‖E(u_0 | u_{−j}, u_{−j−1}, …)‖₂ ≤ 8‖u‖_r α(j)^{1/2−1/r}`, hence Gordin's conditions, and a
  strictly stationary strong mixing process is ergodic (`mix_ergodic`).

**Departure (corrections).** Theorem 14.15 is proved for scalar `u_t` under
`Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` instead of Hansen's `Σ_ℓ α(ℓ)^{1−2/r} < ∞` (Ibragimov's condition).
Since `α(ℓ)^{1/2−1/r} = (α(ℓ)^{1−2/r})^{1/2} ≥ α(ℓ)^{1−2/r}`, the condition used is stronger.
Hansen's own proof (pp. 504–505) does not close the gap: the step "`var[e_t] < ∞`" compares
`E|n^{−1/2}Σ e_t|` with the truncated `E|n^{−1/2}Σ e_{Bt}|`, and no inequality between the two is
given. The convergence of (14.17) itself is proved under Hansen's condition (`eq_14_17`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a strictly stationary process, `‖u_t‖_r = ‖u_0‖_r`. -/
theorem mix_norm_stationary {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) (r : ℝ) (t : ℤ) : mixNorm P (u t) r = mixNorm P (u 0) r := by
  unfold mixNorm
  congr 1
  have h := (stat_identDistrib hu hst t).comp
    (show Measurable fun x : ℝ => |x| ^ r from
      (continuous_abs.measurable).pow_const r)
  exact h.integral_eq

/-- Hansen, p. 460: for a strictly stationary process with `E|u|^r < ∞`, `r > 2`,
`|γ(ℓ)| ≤ 8 (E|u|^r)^{2/r} α(ℓ)^{1−2/r}` (Theorem 14.13.2 with `X = u_0`, `Z = u_ℓ`). -/
theorem eq_14_17_bound {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P) (ℓ : ℕ) :
    |autocov P u ℓ| ≤ 8 * mixNorm P (u 0) r ^ 2 * alphaMix P u ℓ ^ (1 - 2 / r) := by
  have hurℓ : MemLp (u ℓ) (ENNReal.ofReal r) P :=
    (stat_identDistrib hu hst (ℓ : ℤ)).memLp_iff.2 hur
  have h2 : ∀ t : ℤ, MemLp (u t) 2 P := fun t => by
    have := ((stat_identDistrib hu hst t).memLp_iff.2 hur).mono_exponent
      (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have hrq : 1 / r + 1 / r < 1 := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hD := mix_cov_Lr_Lq (mix_pastSigma_le hu _) (mix_futSigma_le hu (ℓ : ℤ))
    (mix_alphaMix_nonneg u ℓ) (mix_isAlphaBound_alphaMix ℓ (ℓ : ℤ))
    (mix_measurable_past (X := u) (le_of_eq (by ring : (0 : ℤ) = ℓ - ℓ)))
    (mix_measurable_fut (X := u) (le_refl (ℓ : ℤ))) (by linarith) (by linarith) hrq
    (by simpa using hur) hurℓ
  have e : autocov P u ℓ = mixCov P (u 0) (u ℓ) := by
    rw [autocov, covariance_comm, covariance_eq_sub (h2 0) (h2 ℓ)]
    rfl
  rw [e, mix_norm_stationary hu hst r ℓ,
    show 1 - 1 / r - 1 / r = 1 - 2 / r by ring] at *
  calc |mixCov P (u 0) (u ℓ)| ≤ _ := hD
    _ = 8 * mixNorm P (u 0) r ^ 2 * alphaMix P u ℓ ^ (1 - 2 / r) := by ring

/-- Hansen, (14.17), p. 460: under `E|u|^r < ∞` (`r > 2`) and `Σ_ℓ α(ℓ)^{1−2/r} < ∞` the
autocovariances are absolutely summable, so the long-run variance `Ω = Σ_ℓ γ(ℓ)` converges. -/
theorem eq_14_17 {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P u ℓ ^ (1 - 2 / r)) :
    Summable fun j : ℤ => |autocov P u j| := by
  have hL : MemLp (u 0) 2 P := by
    have := hur.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have hcov := covstat_of_stationary hu hst hL
  have hnat : Summable fun ℓ : ℕ => |autocov P u ℓ| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (eq_14_17_bound hu hst hr hur)
      (hsum.mul_left _)
  refine Summable.of_nat_of_neg hnat ?_
  refine hnat.congr fun ℓ => ?_
  rw [eq_2_2_2 hcov]

omit mΩ in
/-- The past information set of Gordin's CLT is inside Hansen's `ℱ_{−∞}^t`. -/
theorem mix_gordinInfo_le {u : ℤ → Ω → ℝ} (t : ℤ) : gordinInfo u t ≤ pastSigma u t := by
  let _ : MeasurableSpace Ω := pastSigma u t
  have hm : Measurable fun ω => pastPath (procPath u ω) t :=
    measurable_pi_iff.2 fun j => mix_measurable_past (by omega)
  exact hm.comap_le

/-- Summable `α(ℓ)^e` with `e > 0` gives strong mixing. -/
theorem mix_strongMixing_of_summable {E : Type*} [MeasurableSpace E] {X : ℤ → Ω → E} {e : ℝ}
    (he : 0 < e) (hsum : Summable fun ℓ : ℕ => alphaMix P X ℓ ^ e) : IsStrongMixing P X := by
  have h0 := hsum.tendsto_atTop_zero
  have h1 : Tendsto (fun ℓ : ℕ => (alphaMix P X ℓ ^ e) ^ e⁻¹) atTop (𝓝 ((0 : ℝ) ^ e⁻¹)) :=
    ((Real.continuousAt_rpow_const 0 e⁻¹ (Or.inr (inv_nonneg.2 he.le))).tendsto).comp h0
  rw [Real.zero_rpow (inv_ne_zero he.ne')] at h1
  refine h1.congr fun ℓ => ?_
  exact Real.rpow_rpow_inv (mix_alphaMix_nonneg X ℓ) he.ne'

/-- The mean-square mixing bound on Gordin's projections:
`(E[E(u_0 | u_{−j}, …)²])^{1/2} ≤ 8‖u_0‖_r α(j)^{1/2−1/r}`. -/
theorem mix_gordin_bound {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hmean : ∫ ω, u 0 ω ∂P = 0) {r : ℝ} (hr : 2 < r) (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (j : ℕ) :
    √(∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) ≤
      8 * mixNorm P (u 0) r * alphaMix P u j ^ (1 / 2 - 1 / r) := by
  have hα : IsAlphaBound P (gordinInfo u (-j)) (futSigma u 0) (alphaMix P u j) := by
    have h := mix_isAlphaBound_alphaMix (P := P) (X := u) j 0
    rw [zero_sub] at h
    exact mix_isAlphaBound_mono h (mix_gordinInfo_le _) le_rfl le_rfl
  exact mix_condExp_L2 (gordin_info_le hu _) (mix_futSigma_le hu 0) (mix_alphaMix_nonneg u j)
    hα (mix_measurable_fut le_rfl) hmean hr hur

omit [IsProbabilityMeasure P] in
/-- `√(E(f − g)²) ≤ 2√(E f²) + 2√(E g²)` for square-integrable `f`, `g`. -/
theorem mix_sqrt_sub_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    √(∫ ω, (f ω - g ω) ^ 2 ∂P) ≤ 2 * √(∫ ω, f ω ^ 2 ∂P) + 2 * √(∫ ω, g ω ^ 2 ∂P) := by
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf2.const_mul 2)
      (hg2.const_mul 2)]
    refine integral_mono ((hf.sub hg).integrable_sq) ((hf2.const_mul 2).add (hg2.const_mul 2))
      fun ω => ?_
    nlinarith [sq_nonneg (f ω + g ω)]
  rw [Real.sqrt_le_left (by positivity)]
  have ha := Real.sq_sqrt hA
  have hb := Real.sq_sqrt hB
  nlinarith [Real.sqrt_nonneg (∫ ω, f ω ^ 2 ∂P), Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂P),
    mul_nonneg (Real.sqrt_nonneg (∫ ω, f ω ^ 2 ∂P)) (Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂P))]

/-- Hansen, **Theorem 14.15** (p. 460), scalar case, with the summability condition
`Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` (see the module docstring): if `u_t` is strictly stationary,
`E u_t = 0`, `E|u_t|^r < ∞` for some `r > 2`, then `Ω = Σ_ℓ γ(ℓ)` is absolutely convergent and
`S_n = n^{−1/2} Σ_{t<n} u_t →d N(0, Ω)`. -/
theorem theorem_14_15 {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) (hmean : ∫ ω, u 0 ω ∂P = 0) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P u ℓ ^ (1 / 2 - 1 / r))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∑' j : ℤ, autocov P u j).toNNReal) Q') :
    Summable (fun j : ℤ => |autocov P u j|) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => u k) n ω)
        atTop Z (fun _ => P) Q' := by
  have he : 0 < 1 / 2 - 1 / r := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have herg : IsErgodicProc P u := mix_ergodic hu hst (mix_strongMixing_of_summable he hsum)
  have hL : MemLp (u 0) 2 P := by
    have := hur.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  set K := mixNorm P (u 0) r with hK
  have hK0 : 0 ≤ K := mix_norm_nonneg P (u 0) r
  have hbd := mix_gordin_bound hu hmean hr hur
  -- Gordin's condition (b)
  have hb : Tendsto (fun j : ℕ => ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hα0 : Tendsto (fun j : ℕ => (8 * K * alphaMix P u j ^ (1 / 2 - 1 / r)) ^ 2) atTop
        (𝓝 ((8 * K * 0) ^ 2)) :=
      ((hsum.tendsto_atTop_zero.const_mul (8 * K)).pow 2)
    rw [mul_zero, zero_pow two_ne_zero] at hα0
    refine squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hα0
    have h1 := hbd j
    have h0 : 0 ≤ ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P :=
      integral_nonneg fun _ => sq_nonneg _
    calc ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P =
        √(∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- Gordin's condition (c)
  have hc : Summable fun j : ℕ => √(∫ ω, (P[u 0 | gordinInfo u (-j)] ω -
      P[u 0 | gordinInfo u (-j - 1)] ω) ^ 2 ∂P) := by
    have hmaj : Summable fun j : ℕ => 2 * (8 * K * alphaMix P u j ^ (1 / 2 - 1 / r)) +
        2 * (8 * K * alphaMix P u (j + 1) ^ (1 / 2 - 1 / r)) :=
      ((hsum.mul_left (8 * K)).mul_left 2).add
        ((((summable_nat_add_iff 1).2 hsum).mul_left (8 * K)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) hmaj
    have e : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    refine (mix_sqrt_sub_le (MemLp.condExp (by norm_num) hL)
      (MemLp.condExp (by norm_num) hL)).trans ?_
    gcongr
    · exact hbd j
    · exact hbd (j + 1)
  have h := prop_6_10 hu hst herg hL hb hc hZ
  exact ⟨h.2.1, h.2.2⟩

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The AR(2) process and impulse responses (Hansen §§14.24, 14.26, pp. 471–476, 506)

Bruce E. Hansen, *Econometrics* (2022).

* (14.33)–(14.34): the companion matrix `A = [[α₁, α₂], [1, 0]]` has
  `det(A − λI) = λ² − α₁λ − α₂` (`eq_14_33_det`).
* **Theorem 14.22** and its proof (p. 506): both roots of `λ² − α₁λ − α₂` lie inside the unit
  circle iff `α₁ + α₂ < 1`, `α₂ − α₁ < 1`, `α₂ > −1` ((14.35)–(14.37), `theorem_14_22_iff`); this
  is the stability condition of the lag polynomial `1 − α₁z − α₂z²` (`ar2_isStableAR_iff`), so an
  AR(2) inside the triangle is absolutely convergent, strictly stationary and ergodic
  (`theorem_14_22`, a corollary of F5's `theorem_14_23`). The real/complex split along the
  parabola `α₁² + 4α₂ = 0` is the case analysis of the proof.
* (14.32), p. 472: the Samuelson multiplier–accelerator model `α₁ = b(1 + d)`, `α₂ = −bd` is
  stationary for `0 ≤ b < 1`, `0 ≤ d ≤ 1` (`eq_14_32_stationary`); its eigenvalues are real iff
  `b ≥ 4d/(1 + d)²` for `b > 0` (`samuelson_real_iff`). As printed ("if `b ≥ 0`") the
  equivalence fails at `b = 0 < d` (`samuelson_real_printed_false`).
* §14.26, Exercises 14.9(a), 14.10(a): impulse responses `b_j` of AR(1) and AR(2)
  (`exercise_14_9_a`, `exercise_14_10_a`), from F5's recursion `eq_6_1_16`–`eq_6_1_17`.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

/-- The AR(2) coefficient sequence `(φ₁, φ₂) = (α₁, α₂)`, `φ_i = 0` otherwise. -/
def ar2Coef (α₁ α₂ : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then α₁ else if i = 2 then α₂ else 0

/-- Hansen, (14.33)–(14.34), p. 471: `det(A − I₂λ) = λ² − λα₁ − α₂` for the companion matrix
`A = [[α₁, α₂], [1, 0]]`. -/
theorem eq_14_33_det (α₁ α₂ l : ℝ) :
    (!![α₁, α₂; 1, 0] - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = l ^ 2 - l * α₁ - α₂ := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The roots of `λ² − α₁λ − α₂` inside the unit circle imply the triangle. -/
theorem ar2_triangle_of_roots {α₁ α₂ : ℝ}
    (h : ∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1) :
    α₁ + α₂ < 1 ∧ α₂ - α₁ < 1 ∧ -1 < α₂ := by
  set D := α₁ ^ 2 + 4 * α₂ with hD
  rcases le_or_gt 0 D with hD0 | hD0
  · -- real roots `(α₁ ± √D)/2`
    set s := √D with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = D := Real.sq_sqrt hD0
    have hroot : ∀ x : ℝ, x ^ 2 - α₁ * x - α₂ = 0 → |x| < 1 := fun x hx => by
      have := h (x : ℂ) (by exact_mod_cast hx)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have h1 := hroot ((α₁ + s) / 2) (by nlinarith)
    have h2 := hroot ((α₁ - s) / 2) (by nlinarith)
    rw [abs_lt] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · -- complex roots `α₁/2 ± i√(−D)/2`
    set s := √(-D) with hs
    have hss : s ^ 2 = -D := Real.sq_sqrt (by linarith)
    have hl := h ⟨α₁ / 2, s / 2⟩ (by
      apply Complex.ext
      · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        nlinarith
      · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im]
        ring)
    have hn : ‖(⟨α₁ / 2, s / 2⟩ : ℂ)‖ ^ 2 = α₁ ^ 2 / 4 + s ^ 2 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : α₁ ^ 2 / 4 + s ^ 2 / 4 < 1 := by
      rw [← hn]
      have := norm_nonneg (⟨α₁ / 2, s / 2⟩ : ℂ)
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_nonneg (α₁ / 2 - 1)]
    · nlinarith [sq_nonneg (α₁ / 2 + 1)]
    · nlinarith

/-- The triangle implies that the roots of `λ² − α₁λ − α₂` lie inside the unit circle. -/
theorem ar2_roots_of_triangle {α₁ α₂ : ℝ} (h1 : α₁ + α₂ < 1) (h2 : α₂ - α₁ < 1)
    (h3 : -1 < α₂) (l : ℂ) (hl : l ^ 2 - α₁ * l - α₂ = 0) : ‖l‖ < 1 := by
  have hre := congrArg Complex.re hl
  have him := congrArg Complex.im hl
  simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.sub_im, Complex.mul_im, Complex.zero_im] at hre him
  set x := l.re
  set y := l.im
  have hn : ‖l‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : x ^ 2 + y ^ 2 < 1 := by
    have hy : y * (2 * x - α₁) = 0 := by linarith
    rcases mul_eq_zero.1 hy with hy0 | hx
    · rw [hy0] at hre ⊢
      have hq : x ^ 2 - α₁ * x - α₂ = 0 := by linarith
      by_contra hc
      push Not at hc
      rcases le_or_gt 1 x with hx1 | hx1
      · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx1)]
      · rcases le_or_gt x (-1) with hx2 | hx2
        · nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx2)]
        · nlinarith
    · have hx' : α₁ = 2 * x := by linarith
      rw [hx'] at hre
      nlinarith
  have hl0 := norm_nonneg l
  nlinarith

/-- Hansen, **Theorem 14.22** and its proof (p. 506): both roots `λ_j` of (14.34) satisfy
`|λ_j| < 1` iff (14.35)–(14.37) hold: `α₁ + α₂ < 1`, `α₂ − α₁ < 1`, `α₂ > −1`. -/
theorem theorem_14_22_iff (α₁ α₂ : ℝ) :
    (∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1) ↔ (α₁ + α₂ < 1 ∧ α₂ - α₁ < 1 ∧ -1 < α₂) :=
  ⟨ar2_triangle_of_roots, fun ⟨h1, h2, h3⟩ => ar2_roots_of_triangle h1 h2 h3⟩

/-- The sum defining the AR(2) polynomial. -/
theorem ar2_sum (α₁ α₂ : ℝ) (z : ℂ) :
    ∑ i ∈ Finset.Icc 1 2, (ar2Coef α₁ α₂ i : ℂ) * z ^ i = α₁ * z + α₂ * z ^ 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num)]
  simp [ar2Coef]

/-- Hansen, p. 472: the roots of `α(z) = 1 − α₁z − α₂z²` lie outside the unit circle iff the
roots `λ` of `λ² − α₁λ − α₂` (the reciprocals) lie inside it. -/
theorem ar2_isStableAR_iff (α₁ α₂ : ℝ) :
    IsStableAR 2 (ar2Coef α₁ α₂) ↔ ∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1 := by
  unfold IsStableAR
  simp only [ar2_sum]
  constructor
  · intro h l hl
    rcases eq_or_ne l 0 with h0 | h0
    · simp [h0]
    · have hz := h l⁻¹ (by
        field_simp
        linear_combination hl)
      rw [norm_inv] at hz
      have hpos : 0 < ‖l‖ := norm_pos_iff.2 h0
      rw [lt_inv_comm₀ one_pos hpos, inv_one] at hz
      exact hz
  · intro h z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hl := h z⁻¹ (by
      field_simp
      linear_combination hz)
    rw [norm_inv] at hl
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rwa [inv_lt_comm₀ hpos one_pos, inv_one] at hl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, **Theorem 14.22** (p. 473): if `e_t` is a strictly stationary ergodic white noise and
(14.35)–(14.37) hold, the AR(2) process (14.31) has the absolutely convergent representation
`μ + Σ_j b_j e_{t−j}`, which is strictly stationary, ergodic and solves (14.31) (F5's
`theorem_14_23` with `p = 2`). -/
theorem theorem_14_22 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {α₁ α₂ : ℝ} (h1 : α₁ + α₂ < 1) (h2 : α₂ - α₁ < 1) (h3 : -1 < α₂) (α₀ : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ =>
        |filtInv (arLag 2 (ar2Coef α₁ α₂)) j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
        asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) ∧
      IsErgodicProc P (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
        asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) ∧
      IsARMASolution P 2 0 (ar2Coef α₁ α₂) 0 α₀ ε
        (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
          asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) :=
  theorem_14_23 hε hstat herg hwn
    ((ar2_isStableAR_iff α₁ α₂).2 ((theorem_14_22_iff α₁ α₂).2 ⟨h1, h2, h3⟩)) α₀

/-- Hansen, (14.32), p. 472: the Samuelson model `α₁ = b(1 + d)`, `α₂ = −bd` satisfies
(14.35)–(14.37) when `0 ≤ b < 1` and `0 ≤ d ≤ 1`. -/
theorem eq_14_32_stationary {b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    b * (1 + d) + -(b * d) < 1 ∧ -(b * d) - b * (1 + d) < 1 ∧ -1 < -(b * d) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Hansen, p. 473: for `b > 0` (and `d ≥ 0`) the Samuelson model has real eigenvalues
(`α₁² + 4α₂ ≥ 0`) iff `b ≥ 4d/(1 + d)²`. -/
theorem samuelson_real_iff {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    0 ≤ (b * (1 + d)) ^ 2 + 4 * -(b * d) ↔ 4 * d / (1 + d) ^ 2 ≤ b := by
  have hpos : 0 < (1 + d) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Hansen, p. 473, as printed ("if `b ≥ 0`, real eigenvalues iff `b ≥ 4d/(1 + d)²`") fails at
`b = 0`, `d = 1`: the eigenvalues are real (`α₁ = α₂ = 0`) but `4d/(1 + d)² = 1 > 0`. -/
theorem samuelson_real_printed_false :
    ¬ ∀ b d : ℝ, 0 ≤ b → 0 ≤ d →
      (0 ≤ (b * (1 + d)) ^ 2 + 4 * -(b * d) ↔ 4 * d / (1 + d) ^ 2 ≤ b) := by
  intro h
  have := (h 0 1 le_rfl zero_le_one).1 (by norm_num)
  norm_num at this

/-- Hansen, **Exercise 14.9(a)** (p. 508): the impulse responses of the AR(1)
`Y_t = α₁Y_{t−1} + e_t` are `b_j = α₁^j` (F5's `eq_6_1_20`). -/
theorem exercise_14_9_a (α₁ : ℝ) (j : ℕ) : filtInv (arLag 1 fun _ => α₁) j = α₁ ^ j := by
  rw [eq_6_1_20]

/-- Hansen, **Exercise 14.10(a)** (p. 508, with the second lag `Y_{t−2}`, see the corrections):
the impulse responses of the AR(2) are `b₁ = α₁`, `b₂ = α₁² + α₂`, `b₃ = α₁³ + 2α₁α₂`,
`b₄ = α₁⁴ + 3α₁²α₂ + α₂²`. -/
theorem exercise_14_10_a (α₁ α₂ : ℝ) :
    filtInv (arLag 2 (ar2Coef α₁ α₂)) 1 = α₁ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 2 = α₁ ^ 2 + α₂ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 3 = α₁ ^ 3 + 2 * α₁ * α₂ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 4 = α₁ ^ 4 + 3 * α₁ ^ 2 * α₂ + α₂ ^ 2 := by
  obtain ⟨-, -, h1, h2⟩ := eq_6_1_16 2 (ar2Coef α₁ α₂)
  have e1 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 1 = α₁ := by
    rw [h1 (by norm_num)]
    simp [ar2Coef]
  have e2 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 2 = α₁ ^ 2 + α₂ := by
    rw [h2 le_rfl]
    simp [ar2Coef]
    ring
  have e3 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 3 = α₁ ^ 3 + 2 * α₁ * α₂ := by
    rw [eq_6_1_17 2 _ (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ, ar2Coef, e1, e2]
    ring
  have e4 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 4 = α₁ ^ 4 + 3 * α₁ ^ 2 * α₂ + α₂ ^ 2 := by
    rw [eq_6_1_17 2 _ (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ, ar2Coef, e2, e3]
    ring
  exact ⟨e1, e2, e3, e4⟩

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time trends (Hansen §14.42, pp. 491–493)

Bruce E. Hansen, *Econometrics* (2022), **Theorem 14.36**: for every `r > 0`,
`n^{−1−r} Σ_{t=1}^n t^r → 1/(1 + r)` (`theorem_14_36`), and its two uses
`n^{−2} Σ t → 1/2`, `n^{−3} Σ t² → 1/3` (`theorem_14_36_one`, `theorem_14_36_two`).

Hansen calls it the limit of a Riemann sum for `∫₀¹ xʳ dx`. The proof here brackets the sum
between the integrals `∫₀ⁿ xʳ dx = n^{r+1}/(r + 1)` and `∫₁^{n+1} xʳ dx ≤ (n + 1)^{r+1}/(r + 1)`
(monotone comparison, Mathlib's `MonotoneOn.integral_le_sum`, `MonotoneOn.sum_le_integral`).
The limit of the trend design matrix (p. 493) is F4's `eq_2_12_10`.
-/

namespace Hansen.TimeSeries

open Filter Topology

/-- The sum `Σ_{t=1}^n t^r` as a sum over `range n`. -/
theorem trend_sum_eq (r : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r = ∑ i ∈ Finset.range n, ((1 : ℝ) + i) ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast
    ring_nf

/-- Lower bound `n^{r+1}/(r + 1) ≤ Σ_{t=1}^n t^r`. -/
theorem trend_lower {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (n : ℝ) ^ (r + 1) / (r + 1) ≤ ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ r) (Set.Icc (0 : ℝ) ((0 : ℝ) + (n : ℕ))) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx.1 hxy hr.le
  have h := MonotoneOn.integral_le_sum (x₀ := 0) (a := n) hmono
  rw [integral_rpow (Or.inl (by linarith)), zero_add,
    Real.zero_rpow (by linarith), sub_zero] at h
  rw [trend_sum_eq]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  push_cast
  ring_nf

/-- Upper bound `Σ_{t=1}^n t^r ≤ (n + 1)^{r+1}/(r + 1)`. -/
theorem trend_upper {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ (r + 1) / (r + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ r) (Set.Icc (1 : ℝ) ((1 : ℝ) + (n : ℕ))) :=
    fun x hx y _ hxy => Real.rpow_le_rpow (by linarith [hx.1]) hxy hr.le
  have h := MonotoneOn.sum_le_integral (x₀ := 1) (a := n) hmono
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow] at h
  rw [trend_sum_eq]
  refine h.trans ?_
  rw [add_comm (1 : ℝ)]
  gcongr
  linarith

/-- Hansen, **Theorem 14.36** (p. 492): for any `r > 0`, `n^{−1−r} Σ_{t=1}^n t^r → 1/(1 + r)`. -/
theorem theorem_14_36 {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 - r) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r) atTop
      (𝓝 (1 / (1 + r))) := by
  have hr1 : 0 < r + 1 := by linarith
  -- `((n + 1)/n)^{r+1} → 1`
  have hq : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ (r + 1) / (r + 1)) atTop
      (𝓝 (1 / (1 + r))) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have := tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have h2 := ((Real.continuousAt_rpow_const 1 (r + 1) (Or.inl one_ne_zero)).tendsto.comp
      h1).div_const (r + 1)
    rw [Real.one_rpow] at h2
    rw [show (1 : ℝ) / (1 + r) = 1 / (r + 1) by rw [add_comm]]
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := trend_lower hr n
    have hp : 0 < (n : ℝ) ^ (-1 - r) := Real.rpow_pos_of_pos hn' _
    have e : (n : ℝ) ^ (-1 - r) * ((n : ℝ) ^ (r + 1) / (r + 1)) = 1 / (1 + r) := by
      rw [mul_div_assoc', ← Real.rpow_add hn', show -1 - r + (r + 1) = (0 : ℝ) by ring,
        Real.rpow_zero, add_comm]
    calc 1 / (1 + r) = (n : ℝ) ^ (-1 - r) * ((n : ℝ) ^ (r + 1) / (r + 1)) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hp.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hu := trend_upper hr n
    have hp : 0 < (n : ℝ) ^ (-1 - r) := Real.rpow_pos_of_pos hn' _
    have e : (n : ℝ) ^ (-1 - r) * (((n : ℝ) + 1) ^ (r + 1) / (r + 1)) =
        (((n : ℝ) + 1) / n) ^ (r + 1) / (r + 1) := by
      rw [Real.div_rpow (by positivity) hn'.le, show (-1 - r) = -(r + 1) by ring,
        Real.rpow_neg hn'.le]
      field_simp
    calc _ ≤ (n : ℝ) ^ (-1 - r) * (((n : ℝ) + 1) ^ (r + 1) / (r + 1)) :=
          mul_le_mul_of_nonneg_left hu hp.le
      _ = _ := e

/-- Hansen, p. 492: `n^{−2} Σ_{t=1}^n t → 1/2` (Theorem 14.36 with `r = 1`). -/
theorem theorem_14_36_one :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)) atTop
      (𝓝 (1 / 2)) := by
  have h := theorem_14_36 (r := 1) one_pos
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
  refine h.congr fun n => ?_
  rw [show (-1 - 1 : ℝ) = -2 by norm_num]
  simp only [Real.rpow_one]

/-- Hansen, p. 492: `n^{−3} Σ_{t=1}^n t² → 1/3` (Theorem 14.36 with `r = 2`). -/
theorem theorem_14_36_two :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2) atTop
      (𝓝 (1 / 3)) := by
  have h := theorem_14_36 (r := 2) two_pos
  rw [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] at h
  refine h.congr fun n => ?_
  rw [show (-1 - 2 : ℝ) = -3 by norm_num]
  simp only [Real.rpow_two]

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification and least squares for autoregressions and time-series regressions
(Hansen §§14.29–14.31, 14.40, pp. 477–482, 489–490)

Bruce E. Hansen, *Econometrics* (2022). Hayashi's ergodic stationary OLS theory
(`Hayashi.LargeSampleTheory`) is the general setting (proposal decision 1); Hansen's statements
are corollaries.

* **Theorem 14.35** (p. 490): for jointly strictly stationary ergodic `(Y_t, X_t)` with finite
  second moments and `Q = E[X_tX_t'] > 0`, the projection coefficient (14.55) is the unique
  solution of `E[X_t(Y_t − X_t'β)] = 0` and least squares is consistent (`theorem_14_35`);
  under the MDS condition with fourth moments, `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`,
  `Ω = E[X_tX_t'e_t²]` ((14.56), `theorem_14_35_mds`).
* **Theorem 14.28** (p. 479): for a strictly stationary non-deterministic `Y_t` with
  `E Y_t² < ∞`, the AR(p) design `Q = E[X_tX_t']`, `X_t = (1, Y_{t−1}, …, Y_{t−p})`, is positive
  definite for every `p` (`theorem_14_28`). Hansen's proof (p. 507): if `Q` were singular, the
  first lag with a nonzero coefficient would lie in the closed span of its own past, so its
  projection error (14.18) would vanish.
* **Theorem 14.29** (p. 480): `α̂ →p α` and `σ̂² →p σ²` for every `p` (`theorem_14_29`).

**Departure.** "Not purely deterministic" (`σ² > 0`, (14.19)) is assumed at every date
(`projErr (centLift P Y _) t ≠ 0` for all `t`); the constancy of `σ²` in `t` is F5's correction
21 (not formalised there).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Theorem 14.35 -/

/-- Under Theorem 14.35's first set of conditions Hayashi's Assumptions 2.1–2.4 hold with `β` the
projection coefficient (14.55). -/
theorem ts_olsAssumptions {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy2 : MemLp (y 0) 2 P) (hx2 : MemLp (x 0) 2 P) (hQ : (sigmaXX P x).PosDef) :
    OLSAssumptions P y x (projCoef P y x) := by
  have hm : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  refine ⟨hy, hx, hst, herg, hx2, setup_g_integrable hy2 hx2 _, fun t a => ?_,
    hQ.det_pos.ne'⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k =>
      w.2 a * (w.1 - inner ℝ w.2 (projCoef P y x)) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h1 := ((stat_identDistrib hm hst t).comp hf).integral_eq
  simp only [Function.comp_def] at h1
  simp only [olsErr]
  rw [h1]
  exact (eq_2_9_6 hy2 hx2 hQ.det_pos.ne' (projCoef P y x)).2 rfl a

/-- Hansen, **Theorem 14.35** (p. 490), first part: if `(Y_t, X_t)` is strictly stationary and
ergodic with finite second moments and `Q = E[X_tX_t'] > 0`, then `β` in (14.55) is the unique
solution of `E[X_t(Y_t − X_t'β)] = 0` and `β̂ →p β`. -/
theorem theorem_14_35 {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy2 : MemLp (y 0) 2 P) (hx2 : MemLp (x 0) 2 P) (hQ : (sigmaXX P x).PosDef) :
    (∀ βs : EuclideanSpace ℝ k,
      (∀ a, ∫ ω, x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) βs) ∂P = 0) ↔ βs = projCoef P y x) ∧
      TendstoInMeasure P (olsB y x) atTop (fun _ => projCoef P y x) :=
  ⟨fun βs => eq_2_9_6 hy2 hx2 hQ.det_pos.ne' βs,
    prop_2_1_a (ts_olsAssumptions hy hx hst herg hy2 hx2 hQ)⟩

omit [DecidableEq k] [IsProbabilityMeasure P] in
/-- Fourth moments of `Y` and `X` give `X_te_t ∈ L²` (Hansen, p. 481, Cauchy–Schwarz). -/
theorem ts_g_memLp_two {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy4 : MemLp (y 0) 4 P) (hx4 : MemLp (x 0) 4 P) (β : EuclideanSpace ℝ k) :
    MemLp (olsG y x β 0) 2 P := by
  have hb : MemLp (fun ω => inner ℝ (x 0 ω) β) 4 P := by
    have h1 := memLp_finsetSum' (μ := P) (p := 4) Finset.univ
      (f := fun a ω => β a * x 0 ω a) fun a _ => (setup_coord_memLp hx4 a).const_mul _
    convert h1 using 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
  have := setup_holder_four
  exact (hy4.sub hb).smul hx4

/-- Hansen, **Theorem 14.35** (p. 490), (14.56): if in addition `E[e_t | ℱ_{t−1}] = 0` for an
information set to which `(e_{t−1}, X_t)` is adapted (here: `X_t` is `ℱ t`-measurable and `e_t` is
`ℱ (t+1)`-measurable, F5's indexing), `E|Y_t|⁴ < ∞` and `E‖X_t‖⁴ < ∞`, then
`√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`, `Ω = E[X_tX_t'e_t²]`. -/
theorem theorem_14_35_mds {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy4 : MemLp (y 0) 4 P) (hx4 : MemLp (x 0) 4 P) (hQ : (sigmaXX P x).PosDef)
    (ℱ : Filtration ℕ mΩ) (hxF : ∀ t a, StronglyMeasurable[ℱ t] fun ω => x t ω a)
    (heF : ∀ t, StronglyMeasurable[ℱ (t + 1)] (olsErr y x (projCoef P y x) t))
    (hmds : ∀ t, P[olsErr y x (projCoef P y x) t | ℱ t] =ᵐ[P] 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) atTop
      id (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hy2 : MemLp (y 0) 2 P := hy4.mono_exponent (by norm_num)
  have hx2 : MemLp (x 0) 2 P := hx4.mono_exponent (by norm_num)
  have hA := ts_olsAssumptions hy hx hst herg hy2 hx2 hQ
  have hm : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  set β := projCoef P y x
  -- every `g_t` and `e_t` is integrable, by stationarity
  have hgint : ∀ t, Integrable (olsG y x β t) P := fun t => by
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) • w.2 :=
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)).smul
        measurable_snd
    have h1 := (stat_identDistrib hm hst t).comp hf
    exact h1.integrable_iff.2 (setup_g_integrable hy2 hx2 β)
  have heint : ∀ t, Integrable (olsErr y x β t) P := fun t => by
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
      measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)
    have h1 := (stat_identDistrib hm hst t).comp hf
    exact h1.integrable_iff.2 ((setup_err_memLp hy2 hx2 β).integrable one_le_two)
  have he : IsMDS P ℱ (olsErr y x β) := ⟨heF, heint, hmds⟩
  have hmdsv : IsMDSVec P ℱ (olsG y x β) := fun a => by
    have h := mds_mul_predictable he (fun t => hxF t a) fun t => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hgint t)
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [olsG, mul_comm]
    have e : (fun k ω => olsG y x β k ω a) = fun k ω => x k ω a * olsErr y x β k ω := by
      funext k ω
      simp [olsG, mul_comm]
    change IsMDS P ℱ (fun k ω => olsG y x β k ω a)
    rw [e]
    exact h
  exact ols_asymp_normal hA ⟨ℱ, hmdsv⟩ (ts_g_memLp_two hy4 hx4 β)

/-! ### Theorem 14.28: the AR(p) design matrix is positive definite -/

/-- Hansen, (14.45), p. 479: the AR(p) regressors `X_t = (1, Y_{t−1}, …, Y_{t−p})`. -/
noncomputable def arRegX (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => Y ((t : ℤ) - 1 - (j : ℕ)) ω)

/-- The dependent variable `Y_t` of the AR(p) regression, `t ≥ 0`. -/
def arRegY (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := Y t ω

omit [IsProbabilityMeasure P] mΩ in
/-- Coordinates of the AR(p) regressors. -/
theorem ts_arRegX_zero (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : arRegX p Y t ω 0 = 1 := rfl

omit [IsProbabilityMeasure P] mΩ in
/-- Coordinates of the AR(p) regressors. -/
theorem ts_arRegX_succ (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) (j : Fin p) :
    arRegX p Y t ω j.succ = Y ((t : ℤ) - 1 - (j : ℕ)) ω := rfl

/-- Hansen, p. 507 (proof of Theorem 14.27): if every projection error (14.18) is nonzero,
the centred lags `Y_{−1}, …, Y_{−p}` are linearly independent in `L²`: otherwise the first lag
with a nonzero coefficient lies in the closed span of its own past. -/
theorem ts_linearIndependent_lags {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y)
    (hnd : ∀ t, projErr (centLift P Y h.1) t ≠ 0) (p : ℕ) :
    LinearIndependent ℝ (fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter fun j : Fin p => g j ≠ 0 with hSdef
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simp [hSdef, hj]⟩
  set j0 := S.min' hS with hj0def
  have hj0 : g j0 ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hmin : ∀ j, g j ≠ 0 → j0 ≤ j := fun j hj => S.min'_le j (by simp [hSdef, hj])
  set V := centLift P Y h.1 with hV
  set t0 : ℤ := -1 - (j0 : ℕ) with ht0
  have hmem : g j0 • V t0 ∈ pastSpan V t0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hg
    rw [eq_neg_of_add_eq_zero_left hg]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hlt : j0 < j := lt_of_le_of_ne (hmin j hgj) (Finset.ne_of_mem_erase hj).symm
      refine Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨-1 - (j : ℕ), ?_, rfl⟩))
      have : (j0 : ℕ) < j := hlt
      simp only [Set.mem_Iio, ht0]
      omega
  have hmem' : V t0 ∈ pastSpan V t0 := by
    have := Submodule.smul_mem _ (g j0)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hj0, one_smul] at this
  apply hnd t0
  have := proj_complete V t0
  unfold projErr
  rw [Submodule.starProjection_eq_self_iff.2 hmem', sub_self]

/-- The `L²` representatives of the AR(p) regressors: `1` and `Y_{−j−1} = Ỹ_{−j−1} + μ`. -/
noncomputable def tsRegL2 {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) :
    Fin (p + 1) → Lp ℝ 2 P :=
  Fin.cons (l2One P) fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ)) + (∫ ω, Y 0 ω ∂P) • l2One P

/-- The representatives agree with the regressors at date `0`. -/
theorem ts_regL2_ae {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) (a : Fin (p + 1)) :
    (tsRegL2 h p a : Ω → ℝ) =ᵐ[P] fun ω => arRegX p Y 0 ω a := by
  have h1 : (l2One P : Ω → ℝ) =ᵐ[P] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [tsRegL2, Fin.cons_zero, ts_arRegX_zero]
    exact h1
  · simp only [tsRegL2, Fin.cons_succ, ts_arRegX_succ]
    filter_upwards [Lp.coeFn_add (centLift P Y h.1 (-1 - (j : ℕ)))
      ((∫ ω, Y 0 ω ∂P) • l2One P), Lp.coeFn_smul (∫ ω, Y 0 ω ∂P) (l2One P),
      linproc_centLift_ae h.1 (-1 - (j : ℕ)), h1] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul, mul_one, sub_add_cancel]
    congr 1

/-- `Q = E[X_tX_t']` is the Gram matrix of the representatives. -/
theorem ts_sigmaXX_gram {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) :
    sigmaXX P (arRegX p Y) = Matrix.gram ℝ (tsRegL2 h p) := by
  ext a b
  simp only [sigmaXX, Matrix.of_apply, Matrix.gram_apply, linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ts_regL2_ae h p a, ts_regL2_ae h p b] with ω h1 h2
  rw [h1, h2]

/-- With linearly independent centred lags, `1, Y_{−1}, …, Y_{−p}` are linearly independent
(the constant is orthogonal to the centred lags). -/
theorem ts_regL2_linearIndependent {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ)
    (hli : LinearIndependent ℝ (fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ)))) :
    LinearIndependent ℝ (tsRegL2 h p) := by
  set μ := ∫ ω, Y 0 ω ∂P
  have hC1 : ∀ j : Fin p, inner ℝ (centLift P Y h.1 (-1 - (j : ℕ))) (l2One P) = 0 :=
    fun j => linproc_centLift_inner_one h _
  have h11 : inner ℝ (l2One P) (l2One P) = 1 := by
    rw [linproc_inner_eq_integral]
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := P)] with ω hω
      rw [show (l2One P : Ω → ℝ) ω = 1 from hω, mul_one]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  simp only [tsRegL2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul,
    Finset.sum_add_distrib] at hg
  have hsum : (∑ j : Fin p, (g j.succ * μ) • l2One P) =
      (∑ j : Fin p, g j.succ * μ) • l2One P := by rw [Finset.sum_smul]
  rw [hsum] at hg
  have hin := congrArg (fun v => inner ℝ v (l2One P)) hg
  simp only [inner_add_left, real_inner_smul_left, sum_inner, hC1, h11, mul_zero,
    Finset.sum_const_zero, inner_zero_left, mul_one, zero_add] at hin
  have hC0 : ∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) = 0 := by
    have e : g 0 • l2One P + (∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) +
        (∑ j : Fin p, g j.succ * μ) • l2One P) =
        ∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) +
          (g 0 + ∑ j : Fin p, g j.succ * μ) • l2One P := by
      rw [add_smul]
      abel
    rw [e, hin, zero_smul, add_zero] at hg
    exact hg
  have hs : ∀ j : Fin p, g j.succ = 0 := hli (fun j => g j.succ) hC0
  intro a
  refine Fin.cases ?_ (fun j => hs j) a
  simp only [hs, zero_mul, Finset.sum_const_zero, add_zero] at hin
  exact hin

/-- Hansen, **Theorem 14.28** (p. 479): if `Y_t` is strictly stationary, not purely
deterministic (every projection error (14.18) nonzero) and `E Y_t² < ∞`, then for every `p`
`Q = E[X_tX_t'] > 0`, so the AR(p) projection coefficient (14.46) is identified. -/
theorem theorem_14_28 {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ) :
    (sigmaXX P (arRegX p Y)).PosDef := by
  set h := covstat_of_stationary hY hst hL
  rw [ts_sigmaXX_gram h p]
  exact Matrix.posDef_gram_of_linearIndependent
    (ts_regL2_linearIndependent h p (ts_linearIndependent_lags h hnd p))

/-- The AR(p) regression data `(Y_t, X_t)` are jointly strictly stationary and ergodic when
`Y_t` is (Hansen, p. 480, via Theorems 14.2 and 14.5). -/
theorem ts_ar_stat_erg {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (p : ℕ) :
    IsStrictlyStationary P (fun t ω => (arRegY Y t ω, arRegX p Y t ω)) ∧
      IsErgodicProc P (fun t ω => (arRegY Y t ω, arRegX p Y t ω)) := by
  set F : (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin (p + 1)) := fun z =>
    (z 0, WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => z ((j : ℕ) + 1)))
  have hF : Measurable F := by
    refine (measurable_pi_apply 0).prodMk ((WithLp.measurable_toLp 2 _).comp ?_)
    refine Measurable.of_eval fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply _
  obtain ⟨h1, h2⟩ := theorem_14_5 hY hst herg hF
  have hmeas : ∀ t, Measurable fun ω => F (pastPath (procPath Y ω) t) := fun t =>
    hF.comp (measurable_pi_iff.2 fun j => hY _)
  have e : (fun (t : ℕ) ω => (arRegY Y t ω, arRegX p Y t ω)) =
      fun (t : ℕ) ω => F (pastPath (procPath Y ω) t) := by
    funext t ω
    simp only [F, arRegY, arRegX, pastPath, procPath]
    congr 2
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simp only [Fin.cons_succ]
    congr 1
    push_cast
    ring
  rw [e]
  exact ⟨stat_restrict hmeas h1, erg_restrict h2⟩

/-- The AR(p) regressors are square integrable when `Y_t` is. -/
theorem ts_arRegX_memLp {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P) (p : ℕ) :
    MemLp (arRegX p Y 0) 2 P := by
  have hc := covstat_of_stationary hY hst hL
  refine MemLp.of_eval_piLp fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [ts_arRegX_zero]
    exact memLp_const 1
  · simp only [ts_arRegX_succ]
    exact hc.1 _

/-- Hansen, **Theorem 14.29** (p. 480): if `Y_t` is strictly stationary, ergodic, not purely
deterministic and `E Y_t² < ∞`, then for every `p` the least squares AR(p) coefficients converge
in probability to the projection coefficients (14.46), and
`σ̂² = n⁻¹ Σ ê_t² →p σ² = E e_t²`. -/
theorem theorem_14_29 {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ) :
    TendstoInMeasure P (olsB (arRegY Y) (arRegX p Y)) atTop
        (fun _ => projCoef P (arRegY Y) (arRegX p Y)) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          (arRegY Y t ω - inner ℝ (arRegX p Y t ω) (olsB (arRegY Y) (arRegX p Y) n ω)) ^ 2)
        atTop (fun _ => ∫ ω, olsErr (arRegY Y) (arRegX p Y)
          (projCoef P (arRegY Y) (arRegX p Y)) 0 ω ^ 2 ∂P) := by
  obtain ⟨hs, he⟩ := ts_ar_stat_erg hY hst herg p
  have hy : ∀ t, Measurable (arRegY Y t) := fun t => hY _
  have hx : ∀ t, Measurable (arRegX p Y t) := fun t => by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact hY _
  have hy2 : MemLp (arRegY Y 0) 2 P := hL
  have hx2 := ts_arRegX_memLp hY hst hL p
  have hQ := theorem_14_28 hY hst hL hnd p
  have hA := ts_olsAssumptions hy hx hs he hy2 hx2 hQ
  have hcons := prop_2_1_a hA
  exact ⟨hcons, ols_review_2_3_5 hy hx hs he hx2 hA.g_int
    ((setup_err_memLp hy2 hx2 _).integrable_sq) hcons⟩

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Moving averages, identification and the exercises of Hansen Chapter 14 (pp. 464–479, 508–510)

Bruce E. Hansen, *Econometrics* (2022).

* p. 465: MA(q) autocorrelations `ρ(k) = Σ_{j=0}^{q−k} θ_{j+k}θ_j / Σ_{j=0}^q θ_j²`, `ρ(k) = 0`
  for `k > q` (`eq_maq_rho`), from F5's `eq_6_1_2`; **Exercise 14.6** `ρ(1) = θ/(1 + θ²)`.
* **Exercise 14.7** (corrected): for an MA(∞), `ρ(k) = Σ_j θ_{j+k}θ_j / Σ_j θ_j²` with both
  sums to `∞` (`exercise_14_7`, from F5's `prop_6_1_b`); the printed denominator `Σ_{j=0}^q`
  gives another value (`exercise_14_7_printed_false`).
* p. 478, identification: `θ` and `1/θ` give the same MA(1) autocorrelation (`ma1_rho_inv`,
  with `θ = 1/2`, `ω = 2`: `2/5`, `ma1_rho_example`); inverting a factor of an MA(2) leaves
  `ρ(1)`, `ρ(2)` unchanged (`ma2_rho_inv`); with `α = −θ` the ARMA(1,1) reduces to `Y_t = e_t`
  (`arma11_cancel`).
* **Exercise 14.10**: as printed (`Y_{t−1}` twice) the model is an AR(1) in `α₁ + α₂`, whose
  `b₂ = (α₁ + α₂)²` differs from the AR(2) answer `α₁² + α₂` (`exercise_14_10_printed`).
* **Exercise 14.11**: `α(L)(μ + u_t) = α(1)μ + α(L)u_t`, so the two models coincide with
  `α₀ = α(1)μ`, `μ = α₀/α(1)` (`exercise_14_11`, `exercise_14_11_mu`).
* **Exercise 14.12**: `β(L)α(L)` has order `p + q` (`exercise_14_12`); that applying `β(L)` to
  `α(L)Y_t = u_t` gives `(βα)(L)Y_t = e_t` is F5's `eq_6_1_13`.
* **Exercise 14.13(b)–(c)**: the MA(1) coefficient `ψ` of `e_t + u_t + θu_{t−1}` solves
  `ψ/(1 + ψ²) = θ/(2 + θ²)` (`exercise_14_13_b`); for `θ = 1`, `ψ = (3 − √5)/2`
  (`exercise_14_13_c`).
* **Exercise 14.16**: the moments `(μ, σ_Y², κ = 3σ_Y⁴)` of a Gaussian AR(1) do not identify
  `(α₀, α₁, σ²)` (`exercise_14_16`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The MA(q) process `Y_t = μ + θ₀e_t + θ₁e_{t−1} + ⋯ + θ_qe_{t−q}` (Hansen, p. 465). -/
noncomputable def maqProc (μ : ℝ) (θ : ℕ → ℝ) (q : ℕ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  μ + ∑ k ∈ Finset.range (q + 1), θ k * ε (t - k) ω

/-- Hansen, p. 465: MA(q) autocovariances `γ(k) = σ² Σ_{j=0}^{q−k} θ_{j+k}θ_j`, `0` for
`k > q` (F5's `eq_6_1_2`). -/
theorem eq_maq_autocov {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (μ : ℝ) (θ : ℕ → ℝ) (q k : ℕ) :
    autocov P (maqProc μ θ q ε) k =
      if k ≤ q then autocov P ε 0 * ∑ j ∈ Finset.range (q - k + 1), θ (k + j) * θ j else 0 := by
  have h := eq_6_1_2 hwn μ θ q 0 k
  simp only [zero_add] at h
  exact h

/-- Hansen, p. 465: MA(q) autocorrelations `ρ(k) = Σ_{j=0}^{q−k} θ_{j+k}θ_j / Σ_{j=0}^q θ_j²`
(`k ≤ q`), `ρ(k) = 0` (`k > q`), when `σ² > 0`. -/
theorem eq_maq_rho {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0) (μ : ℝ)
    (θ : ℕ → ℝ) (q k : ℕ) :
    autocorr P (maqProc μ θ q ε) k =
      if k ≤ q then (∑ j ∈ Finset.range (q - k + 1), θ (k + j) * θ j) /
        ∑ j ∈ Finset.range (q + 1), θ j ^ 2 else 0 := by
  have h0 := eq_maq_autocov hwn μ θ q 0
  rw [Nat.cast_zero] at h0
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, zero_add] at h0
  rw [autocorr, eq_maq_autocov hwn μ θ q k, h0]
  split_ifs with hk
  · simp only [sq]
    rw [mul_div_mul_left _ _ hσ]
  · simp

/-- Hansen, **Exercise 14.6** (p. 508): the MA(1) `Y_t = μ + e_t + θe_{t−1}` has
`ρ(1) = θ/(1 + θ²)`. -/
theorem exercise_14_6 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0)
    (μ θ : ℝ) :
    autocorr P (maqProc μ (fun k => if k = 0 then 1 else θ) 1 ε) 1 = θ / (1 + θ ^ 2) := by
  have h := eq_maq_rho hwn hσ μ (fun k => if k = 0 then 1 else θ) 1 1
  rw [Nat.cast_one] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- Hansen, **Exercise 14.7** (p. 508), corrected: an MA(∞) `Y_t = μ + Σ_j θ_je_{t−j}` with
absolutely summable `θ_j` has `ρ(k) = Σ_{j=0}^∞ θ_{j+k}θ_j / Σ_{j=0}^∞ θ_j²` (F5's
`prop_6_1_b`). -/
theorem exercise_14_7 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0)
    {θ : ℕ → ℝ} (hθ : Summable fun j => |θ j|) (μ : ℝ) (k : ℕ) :
    autocorr P (maInf P μ θ ε hwn.1.1) k = (∑' j, θ (k + j) * θ j) / ∑' j, θ j ^ 2 := by
  have h := (prop_6_1_b hwn hθ μ).2
  have h0 := h 0
  rw [Nat.cast_zero] at h0
  rw [autocorr, h k, h0]
  simp only [zero_add, sq]
  rw [mul_div_mul_left _ _ hσ]

/-- Hansen, Exercise 14.7 as printed (denominator `Σ_{j=0}^q θ_j²`) gives a different value:
for `θ_j = 2^{−j}` the MA(∞) has `ρ(1) = 1/2`, while the printed formula with `q = 0` gives
`2/3`. -/
theorem exercise_14_7_printed_false :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) / (∑' j : ℕ, ((1 / 2 : ℝ) ^ j) ^ 2) = 1 / 2 ∧
      (∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) /
        (∑ j ∈ Finset.range (0 + 1), ((1 / 2 : ℝ) ^ j) ^ 2) = 2 / 3 := by
  have hnum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j = 2 / 3 := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) =
        fun j => (1 / 2 : ℝ) * (1 / 4) ^ j := by
      funext j
      rw [pow_add, pow_one, mul_assoc, ← mul_pow]
      norm_num
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hden : ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) ^ 2 = 4 / 3 := by
    have e : (fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ 2) = fun j => (1 / 4 : ℝ) ^ j := by
      funext j
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hnum, hden]
  norm_num

/-- Hansen, p. 478: the MA(1) coefficients `θ` and `ω = 1/θ` give the same first
autocorrelation `ρ(1) = θ/(1 + θ²)`. -/
theorem ma1_rho_inv {θ : ℝ} (hθ : θ ≠ 0) : (1 / θ) / (1 + (1 / θ) ^ 2) = θ / (1 + θ ^ 2) := by
  have h1 : 0 < 1 + θ ^ 2 := by positivity
  field_simp
  ring

/-- Hansen, p. 478: `θ = 1/2` and `ω = 2` each yield `ρ(1) = 2/5`. -/
theorem ma1_rho_example : (1 / 2 : ℝ) / (1 + (1 / 2) ^ 2) = 2 / 5 ∧ (2 : ℝ) / (1 + 2 ^ 2) = 2 / 5 :=
  ⟨by norm_num, by norm_num⟩

/-- Hansen, p. 478: in the MA(2) `θ(z) = (1 − β₁z)(1 − β₂z)` (`θ₁ = −(β₁ + β₂)`, `θ₂ = β₁β₂`),
replacing `β₁` by `1/β₁` leaves `ρ(1) = (θ₁ + θ₁θ₂)/(1 + θ₁² + θ₂²)` and
`ρ(2) = θ₂/(1 + θ₁² + θ₂²)` unchanged. -/
theorem ma2_rho_inv {β₁ : ℝ} (β₂ : ℝ) (hβ : β₁ ≠ 0) :
    (-(1 / β₁ + β₂) + -(1 / β₁ + β₂) * (β₂ / β₁)) /
        (1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2) =
      (-(β₁ + β₂) + -(β₁ + β₂) * (β₁ * β₂)) / (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) ∧
    (β₂ / β₁) / (1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2) =
      (β₁ * β₂) / (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) := by
  have hD : 0 < 1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2 := by positivity
  have hD' : 1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2 =
      (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) / β₁ ^ 2 := by
    field_simp
    ring
  constructor
  · rw [hD']
    field_simp
    ring
  · rw [hD']
    field_simp

/-- Hansen, p. 479: with `α = −θ` the ARMA(1,1) `Y_t = αY_{t−1} + e_t + θe_{t−1}` is solved by
`Y_t = e_t` (cancelling roots). -/
theorem arma11_cancel (θ : ℝ) (e : ℤ → ℝ) (t : ℤ) : e t = -θ * e (t - 1) + e t + θ * e (t - 1) := by
  ring

/-- Hansen, **Exercise 14.10** (p. 508), as printed: `Y_t = α₁Y_{t−1} + α₂Y_{t−1} + e_t` is the
AR(1) with coefficient `α₁ + α₂`, whose `b₂ = (α₁ + α₂)²`; with `α₁ = α₂ = 1` this is `4`, not
the AR(2) value `α₁² + α₂ = 2` of `exercise_14_10_a`. -/
theorem exercise_14_10_printed :
    filtInv (arLag 1 fun _ => (1 : ℝ) + 1) 2 = 4 ∧
      filtInv (arLag 2 (ar2Coef 1 1)) 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [eq_6_1_20]
    norm_num
  · rw [(exercise_14_10_a 1 1).2.1]
    norm_num

/-- Hansen, **Exercise 14.11** (p. 509): for `Y_t = μ + u_t`,
`α(L)Y_t = α(1)μ + α(L)u_t`, so `α(L)Y_t = α₀ + e_t` and `{Y_t = μ + u_t, α(L)u_t = e_t}` are the
same model when `α₀ = α(1)μ`. -/
theorem exercise_14_11 (p : ℕ) (φ : ℕ → ℝ) (μ : ℝ) (u : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range (p + 1), arLag p φ i * (μ + u (t - i)) =
      (∑ i ∈ Finset.range (p + 1), arLag p φ i) * μ +
        ∑ i ∈ Finset.range (p + 1), arLag p φ i * u (t - i) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Hansen, **Exercise 14.11** (p. 509): `μ = α₀/α(1)` (when `α(1) ≠ 0`, e.g. for a stable
polynomial, F5's `arma_phi_one_ne_zero`). -/
theorem exercise_14_11_mu {a1 α₀ : ℝ} (h : a1 ≠ 0) : a1 * (α₀ / a1) = α₀ := by
  field_simp

/-- Hansen, **Exercise 14.12** (p. 509): the product of lag polynomials of orders `p` and `q`
(nonzero leading coefficients) has order `p + q`. -/
theorem exercise_14_12 {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (B * A).natDegree = B.natDegree + A.natDegree :=
  Polynomial.natDegree_mul hB hA

/-- Hansen, **Exercise 14.13(b)** (p. 509): for `θ ≠ 0` the invertible MA(1) coefficient
`ψ = ((2 + θ²) − √((2 + θ²)² − 4θ²))/(2θ)` solves `ψ/(1 + ψ²) = θ/(2 + θ²)`, the first
autocorrelation of `Y_t = e_t + u_t + θu_{t−1}` (`γ(0) = 2 + θ²`, `γ(1) = θ`). -/
theorem exercise_14_13_b {θ : ℝ} (hθ : θ ≠ 0) :
    ((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ) /
        (1 + (((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ)) ^ 2) =
      θ / (2 + θ ^ 2) := by
  have key : ∀ A s : ℝ, s ^ 2 = A ^ 2 - 4 * θ ^ 2 →
      θ * ((A - s) / (2 * θ)) ^ 2 - A * ((A - s) / (2 * θ)) + θ = 0 := by
    intro A s hs
    have e : θ * ((A - s) / (2 * θ)) ^ 2 - A * ((A - s) / (2 * θ)) + θ =
        (s ^ 2 - A ^ 2 + 4 * θ ^ 2) / (4 * θ) := by
      field_simp
      ring
    rw [e, hs]
    ring
  have hD : 0 ≤ (2 + θ ^ 2) ^ 2 - 4 * θ ^ 2 := by
    nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1)]
  have hq := key (2 + θ ^ 2) (√((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) (Real.sq_sqrt hD)
  generalize ((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ) = ψ at hq ⊢
  have h1 : 0 < 1 + ψ ^ 2 := by positivity
  have hA0 : (0 : ℝ) < 2 + θ ^ 2 := by positivity
  rw [div_eq_div_iff h1.ne' hA0.ne']
  linear_combination -hq

/-- Hansen, **Exercise 14.13(c)** (p. 509): for `θ = 1`, `ψ = (3 − √5)/2`, which satisfies
`ψ/(1 + ψ²) = 1/3` and `0 < ψ < 1` (invertible). -/
theorem exercise_14_13_c :
    (3 - √5) / 2 / (1 + ((3 - √5) / 2) ^ 2) = (1 : ℝ) / (2 + 1 ^ 2) ∧
      0 < (3 - √5) / 2 ∧ (3 - √5) / 2 < (1 : ℝ) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith, by linarith⟩
  have hpos : 0 < 1 + ((3 - √5) / 2) ^ 2 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  nlinarith

/-- Hansen, **Exercise 14.16** (p. 510): the moment map of the Gaussian AR(1)
`(α₀, α₁, σ²) ↦ (μ, σ_Y², κ) = (α₀/(1 − α₁), σ²/(1 − α₁²), 3σ_Y⁴)` is not injective: the third
moment equation is implied by the second, so `(0, 0, 1)` and `(0, 1/2, 3/4)` give the same
moments and GMM on these three moments does not identify the parameters. -/
theorem exercise_14_16 :
    let m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
      (v.1 / (1 - v.2.1), v.2.2 / (1 - v.2.1 ^ 2), 3 * (v.2.2 / (1 - v.2.1 ^ 2)) ^ 2)
    m (0, 0, 1) = m (0, 1 / 2, 3 / 4) ∧ ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ≠ (0, 1 / 2, 3 / 4) := by
  refine ⟨?_, ?_⟩
  · simp only [Prod.mk.injEq]
    norm_num
  · simp only [ne_eq, Prod.mk.injEq]
    norm_num

end Hansen.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity: instances for the mixing CLT and the AR(p) theorems (Hansen Ch 14)

Bruce E. Hansen, *Econometrics* (2022), Chapter 14. The hypotheses of the mixing theorems and
of Theorems 14.28–14.29 are jointly satisfiable:

* an independent process has summable `α(ℓ)^e` for every `e > 0` (`mix_summable_iid`);
* the i.i.d. `N(0, 1)` process on `ℤ` (F5's `as_gaussian_iid`) satisfies every hypothesis of
  Theorem 14.15 with `r = 3` (`theorem_14_15_instance`), and is not purely deterministic: its
  projection errors are the (nonzero) centred values themselves (`inst_gaussian_projErr`), so
  Theorems 14.28–14.29 apply to it (`theorem_14_29_instance`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For mutually independent `X_t`, `Σ_ℓ α(ℓ)^e < ∞` for every `e > 0` (only `α(0)` is
nonzero, Theorem 14.14). -/
theorem mix_summable_iid {E : Type*} [MeasurableSpace E] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {e : ℝ} (he : 0 < e) :
    Summable fun ℓ : ℕ => alphaMix P X ℓ ^ e := by
  refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ => ?_
  have h1 : 1 ≤ ℓ := by
    rw [Finset.mem_singleton] at hℓ
    omega
  rw [theorem_14_14_alpha hX hind h1, Real.zero_rpow he.ne']

/-- The law of the standard Gaussian i.i.d. process on `ℤ`. -/
noncomputable abbrev instGauss : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The coordinate process `u_t(ω) = ω_t`. -/
def instU (t : ℤ) (ω : ℤ → ℝ) : ℝ := ω t

/-- The Gaussian i.i.d. process has every moment. -/
theorem inst_memLp (r : ℝ) : MemLp (instU 0) (ENNReal.ofReal r) instGauss := by
  have hmp : MeasurePreserving (fun ω : ℤ → ℝ => ω 0) instGauss (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ 0
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal r) ENNReal.ofReal_ne_top
  rw [← hmp.map_eq] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1 h

/-- Hansen, Theorem 14.15, non-vacuity: the i.i.d. `N(0, 1)` process on `ℤ` is measurable,
strictly stationary, mean zero, has `E|u|³ < ∞` and `Σ_ℓ α(ℓ)^{1/2−1/3} < ∞`. -/
theorem theorem_14_15_instance :
    (∀ t, Measurable (instU t)) ∧ IsStrictlyStationary instGauss instU ∧
      ∫ ω, instU 0 ω ∂instGauss = 0 ∧ MemLp (instU 0) (ENNReal.ofReal 3) instGauss ∧
      Summable fun ℓ : ℕ => alphaMix instGauss instU ℓ ^ (1 / 2 - 1 / 3 : ℝ) := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hwn, -⟩ := as_gaussian_whiteNoise
  exact ⟨hm, (as_iid_int hm hind hid).1, hwn.2.1 0, inst_memLp 3,
    mix_summable_iid hm hind (by norm_num)⟩

/-- The Gaussian i.i.d. process is not purely deterministic: each centred value is orthogonal
to the closed span of its past, so it is its own projection error, which is nonzero. -/
theorem inst_gaussian_projErr (h : IsCovStationary instGauss instU) (t : ℤ) :
    projErr (centLift instGauss instU h.1) t ≠ 0 := by
  obtain ⟨hwn0, h10⟩ := as_gaussian_whiteNoise
  have hwn : IsWhiteNoise instGauss instU := hwn0
  have h1 : autocov instGauss instU 0 = 1 := h10
  set V := centLift instGauss instU h.1 with hV
  have := proj_complete V t
  have horth : V t ∈ (pastSpan V t)ᗮ := by
    have hsub : (Submodule.span ℝ (V '' Set.Iio t)) ≤ (Submodule.span ℝ {V t})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      have hts : t - s ≠ 0 := by
        have := Set.mem_Iio.1 hs
        omega
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [hV, linproc_gram h, hwn.2.2 _ hts]
    have hcl : pastSpan V t ≤ (Submodule.span ℝ {V t})ᗮ :=
      Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := hcl hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]
    exact this
  have hp : (pastSpan V t).starProjection (V t) = 0 :=
    by rw [Submodule.starProjection_apply_eq_zero_iff]; exact horth
  unfold projErr
  rw [hp, sub_zero]
  intro h0
  have hn := linproc_norm_centLift h t
  rw [← hV, h0, norm_zero, h1, Real.sqrt_one] at hn
  exact zero_ne_one hn

/-- Hansen, Theorems 14.28–14.29, non-vacuity: the i.i.d. `N(0, 1)` process satisfies their
hypotheses (strictly stationary, ergodic, square integrable, not purely deterministic). -/
theorem theorem_14_29_instance :
    ∃ (hm : ∀ t, Measurable (instU t)) (hst : IsStrictlyStationary instGauss instU)
      (hL : MemLp (instU 0) 2 instGauss),
      IsErgodicProc instGauss instU ∧
        ∀ t, projErr (centLift instGauss instU (covstat_of_stationary hm hst hL).1) t ≠ 0 := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hst, herg⟩ := as_iid_int hm hind hid
  have hL : MemLp (instU 0) 2 instGauss := by simpa using inst_memLp 2
  exact ⟨hm, hst, hL, herg, inst_gaussian_projErr (covstat_of_stationary hm hst hL)⟩

end Hansen.TimeSeries

set_option linter.style.longLine false
#print axioms Hansen.TimeSeries.mixDisc
#print axioms Hansen.TimeSeries.mix_disc_le_one
#print axioms Hansen.TimeSeries.IsAlphaBound
#print axioms Hansen.TimeSeries.mix_isAlphaBound_symm
#print axioms Hansen.TimeSeries.mix_isAlphaBound_mono
#print axioms Hansen.TimeSeries.pastSigma
#print axioms Hansen.TimeSeries.futSigma
#print axioms Hansen.TimeSeries.mix_measurable_past
#print axioms Hansen.TimeSeries.mix_measurable_fut
#print axioms Hansen.TimeSeries.mix_pastSigma_le
#print axioms Hansen.TimeSeries.mix_futSigma_le
#print axioms Hansen.TimeSeries.alphaMix
#print axioms Hansen.TimeSeries.mix_le_alphaMix
#print axioms Hansen.TimeSeries.mix_isAlphaBound_alphaMix
#print axioms Hansen.TimeSeries.mix_alphaMix_nonneg
#print axioms Hansen.TimeSeries.mix_alphaMix_le
#print axioms Hansen.TimeSeries.mix_alphaMix_le_one
#print axioms Hansen.TimeSeries.IsStrongMixing
#print axioms Hansen.TimeSeries.theorem_14_14_alpha
#print axioms Hansen.TimeSeries.theorem_14_14_mixing
#print axioms Hansen.TimeSeries.mixWindow
#print axioms Hansen.TimeSeries.mix_window_past
#print axioms Hansen.TimeSeries.mix_window_fut
#print axioms Hansen.TimeSeries.theorem_14_12
#print axioms Hansen.TimeSeries.theorem_14_12_summable
#print axioms Hansen.TimeSeries.theorem_14_12_rate
#print axioms Hansen.TimeSeries.mixCov
#print axioms Hansen.TimeSeries.mix_cov_comm
#print axioms Hansen.TimeSeries.mixSign
#print axioms Hansen.TimeSeries.mix_abs_sign_le
#print axioms Hansen.TimeSeries.mix_sign_mul_self
#print axioms Hansen.TimeSeries.mix_sign_measurable
#print axioms Hansen.TimeSeries.mix_integral_mul_condExp
#print axioms Hansen.TimeSeries.mix_integral_abs_condExp
#print axioms Hansen.TimeSeries.mix_abs_cov_le_condExp
#print axioms Hansen.TimeSeries.mix_integral_mul_centred
#print axioms Hansen.TimeSeries.mix_cov_sign_le
#print axioms Hansen.TimeSeries.mix_cov_bdd_le
#print axioms Hansen.TimeSeries.mixNorm
#print axioms Hansen.TimeSeries.mix_norm_nonneg
#print axioms Hansen.TimeSeries.mix_integrable_abs_rpow
#print axioms Hansen.TimeSeries.mix_cov_add_right
#print axioms Hansen.TimeSeries.mix_abs_cov_le_L1
#print axioms Hansen.TimeSeries.mix_tail_le
#print axioms Hansen.TimeSeries.mix_trunc_algebra
#print axioms Hansen.TimeSeries.mix_cov_bdd_Lr
#print axioms Hansen.TimeSeries.mix_memLp_abs
#print axioms Hansen.TimeSeries.mix_integral_abs_le_norm
#print axioms Hansen.TimeSeries.mix_tail_rpow_le
#print axioms Hansen.TimeSeries.mix_cov_Lr_Lq_pos
#print axioms Hansen.TimeSeries.mix_cov_eq_zero_of_norm
#print axioms Hansen.TimeSeries.mix_cov_Lr_Lq
#print axioms Hansen.TimeSeries.mix_condExp_L1
#print axioms Hansen.TimeSeries.mix_condExp_L2
#print axioms Hansen.TimeSeries.mix_cyl_past
#print axioms Hansen.TimeSeries.mix_cyl_fut
#print axioms Hansen.TimeSeries.mix_ergodic
#print axioms Hansen.TimeSeries.theorem_14_14
#print axioms Hansen.TimeSeries.mix_fst_past
#print axioms Hansen.TimeSeries.mix_snd_fut
#print axioms Hansen.TimeSeries.theorem_14_13_1
#print axioms Hansen.TimeSeries.theorem_14_13_2
#print axioms Hansen.TimeSeries.theorem_14_13_3
#print axioms Hansen.TimeSeries.mix_norm_stationary
#print axioms Hansen.TimeSeries.eq_14_17_bound
#print axioms Hansen.TimeSeries.eq_14_17
#print axioms Hansen.TimeSeries.mix_gordinInfo_le
#print axioms Hansen.TimeSeries.mix_strongMixing_of_summable
#print axioms Hansen.TimeSeries.mix_gordin_bound
#print axioms Hansen.TimeSeries.mix_sqrt_sub_le
#print axioms Hansen.TimeSeries.theorem_14_15
#print axioms Hansen.TimeSeries.ar2Coef
#print axioms Hansen.TimeSeries.eq_14_33_det
#print axioms Hansen.TimeSeries.ar2_triangle_of_roots
#print axioms Hansen.TimeSeries.ar2_roots_of_triangle
#print axioms Hansen.TimeSeries.theorem_14_22_iff
#print axioms Hansen.TimeSeries.ar2_sum
#print axioms Hansen.TimeSeries.ar2_isStableAR_iff
#print axioms Hansen.TimeSeries.theorem_14_22
#print axioms Hansen.TimeSeries.eq_14_32_stationary
#print axioms Hansen.TimeSeries.samuelson_real_iff
#print axioms Hansen.TimeSeries.samuelson_real_printed_false
#print axioms Hansen.TimeSeries.exercise_14_9_a
#print axioms Hansen.TimeSeries.exercise_14_10_a
#print axioms Hansen.TimeSeries.trend_sum_eq
#print axioms Hansen.TimeSeries.trend_lower
#print axioms Hansen.TimeSeries.trend_upper
#print axioms Hansen.TimeSeries.theorem_14_36
#print axioms Hansen.TimeSeries.theorem_14_36_one
#print axioms Hansen.TimeSeries.theorem_14_36_two
#print axioms Hansen.TimeSeries.ts_olsAssumptions
#print axioms Hansen.TimeSeries.theorem_14_35
#print axioms Hansen.TimeSeries.ts_g_memLp_two
#print axioms Hansen.TimeSeries.theorem_14_35_mds
#print axioms Hansen.TimeSeries.arRegX
#print axioms Hansen.TimeSeries.arRegY
#print axioms Hansen.TimeSeries.ts_arRegX_zero
#print axioms Hansen.TimeSeries.ts_arRegX_succ
#print axioms Hansen.TimeSeries.ts_linearIndependent_lags
#print axioms Hansen.TimeSeries.tsRegL2
#print axioms Hansen.TimeSeries.ts_regL2_ae
#print axioms Hansen.TimeSeries.ts_sigmaXX_gram
#print axioms Hansen.TimeSeries.ts_regL2_linearIndependent
#print axioms Hansen.TimeSeries.theorem_14_28
#print axioms Hansen.TimeSeries.ts_ar_stat_erg
#print axioms Hansen.TimeSeries.ts_arRegX_memLp
#print axioms Hansen.TimeSeries.theorem_14_29
#print axioms Hansen.TimeSeries.maqProc
#print axioms Hansen.TimeSeries.eq_maq_autocov
#print axioms Hansen.TimeSeries.eq_maq_rho
#print axioms Hansen.TimeSeries.exercise_14_6
#print axioms Hansen.TimeSeries.exercise_14_7
#print axioms Hansen.TimeSeries.exercise_14_7_printed_false
#print axioms Hansen.TimeSeries.ma1_rho_inv
#print axioms Hansen.TimeSeries.ma1_rho_example
#print axioms Hansen.TimeSeries.ma2_rho_inv
#print axioms Hansen.TimeSeries.arma11_cancel
#print axioms Hansen.TimeSeries.exercise_14_10_printed
#print axioms Hansen.TimeSeries.exercise_14_11
#print axioms Hansen.TimeSeries.exercise_14_11_mu
#print axioms Hansen.TimeSeries.exercise_14_12
#print axioms Hansen.TimeSeries.exercise_14_13_b
#print axioms Hansen.TimeSeries.exercise_14_13_c
#print axioms Hansen.TimeSeries.exercise_14_16
#print axioms Hansen.TimeSeries.mix_summable_iid
#print axioms Hansen.TimeSeries.instGauss
#print axioms Hansen.TimeSeries.instU
#print axioms Hansen.TimeSeries.inst_memLp
#print axioms Hansen.TimeSeries.theorem_14_15_instance
#print axioms Hansen.TimeSeries.inst_gaussian_projErr
#print axioms Hansen.TimeSeries.theorem_14_29_instance
