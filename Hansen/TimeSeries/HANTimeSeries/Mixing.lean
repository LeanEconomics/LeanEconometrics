/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic
import EMFErgodicStationary.Ergodic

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
