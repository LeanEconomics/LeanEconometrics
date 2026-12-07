/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMEstimators.Examples
import EMFExtremumEstimators.Instances

/-!
# Consistency and the uniform law of large numbers (Hansen §§22.4–22.5, 22.9)

Hansen, *Econometrics* (2022), §§22.4–22.5, pp. 762–765, and the proof of Theorem 22.1 in §22.9,
pp. 768–769. The theorems are proved once in F6 (`Econometrics.ExtremumEstimators`, proposal
decision 1); this module states them under Hansen's names and adds what F6 does not cover.

* **Definition 22.1** (`def_22_1`): uniform convergence in probability, F6's `UnifTendstoInProb`
  (outer measure, no measurability of the supremum), equals `sup_Θ |Sₙ − S| →p 0` whenever the
  suprema are finite.
* **Theorem 22.1** (`theorem_22_1`) and the first step of its proof (`theorem_22_1_step1`):
  corollaries of F6. Condition 2 as printed, `inf_{‖θ−θ₀‖≥ε} S(θ) > S(θ₀)`, is F6's
  `IsWellSeparatedMin` when `S` is bounded below on `Θ` (`theorem_22_1_cond2_iff`).
* p. 764, "the assumption excludes the possibility that `lim S(θⱼ) = S(θ₀)` for some sequence
  `θⱼ` not converging to `θ₀`": for a minimiser `θ₀` this characterises condition 2
  (`wellSeparated_iff_seq`). Uniqueness of the minimiser alone does not suffice on a
  non-compact `Θ` (`identified_not_wellSeparated`: `S(θ) = θ²/(1 + θ⁴)` on `ℝ`).
* Figure 22.1(a), p. 763: pointwise convergence is not enough. `fig_22_1a`: continuous
  criteria `Sₙ` on `Θ = [0, 1]` converge pointwise to `S(θ) = θ²` (identified at `θ₀ = 0`), yet
  every minimiser of `Sₙ` converges to `1`.
* **Theorem 22.2** (ULLN, `theorem_22_2`), its envelope remark (`theorem_22_2_envelope`: the
  envelope gives `E|ρ| < ∞`) and its time-series extension (p. 765, `theorem_22_2_ergodic`);
  **Theorem 22.3** (`theorem_22_3`) and its time-series version (`theorem_22_3_ergodic`), with a
  non-vacuity instance (`theorem_22_3_instance`, i.i.d. fair coin tosses, `ρ = 2(Y − θ)²`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ErgodicStationary (IsStrictlyStationary IsErgodicProc)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin UnifTendstoInProb
  IsWellSeparatedMin)

/-! ### Definition 22.1 and Theorem 22.1 -/

/-- **Definition 22.1** (Hansen, p. 763): `Sₙ(θ)` converges in probability to `S(θ)` uniformly
over `Θ` iff `sup_{θ∈Θ} |Sₙ(θ) − S(θ)| →p 0` (for nonempty `Θ` with finite suprema; F6
`UnifTendstoInProb`, `unif_iff_sup`). -/
theorem def_22_1 {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} (hne : Θ.Nonempty)
    (hbdd : ∀ n ω, BddAbove ((fun θ => |S n ω θ - S₀ θ|) '' Θ)) :
    UnifTendstoInProb P S S₀ Θ ↔
      TendstoInMeasure P (fun n ω => sSup ((fun θ => |S n ω θ - S₀ θ|) '' Θ)) atTop
        (fun _ => 0) :=
  Econometrics.ExtremumEstimators.unif_iff_sup hne hbdd

/-- Hansen, proof of Theorem 22.1, first step (p. 768): `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup |Sₙ − S|`, so
`S(θ̂) →p S(θ₀)` (F6 `theorem_22_1_step1`). Hansen writes `S(θ̂) →p S(θ)`; the limit is `S(θ₀)`. -/
theorem theorem_22_1_step1 {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (hmin₀ : IsMinOn S₀ Θ θ₀) (hunif : UnifTendstoInProb P S S₀ Θ) {θh : ℕ → Ω → T}
    (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P (fun n ω => S₀ (θh n ω)) atTop (fun _ => S₀ θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_1_step1 hθ₀ hmin₀ hunif hθh

/-- **Theorem 22.1** (Hansen, p. 764): if (1) `Sₙ(θ)` converges in probability to `S(θ)`
uniformly over `Θ` and (2) `θ₀` uniquely minimises `S` in the well-separated sense, then every
m-estimator satisfies `θ̂ →p θ₀` (F6 `theorem_22_1`; Hansen's proof, pp. 768–769). -/
theorem theorem_22_1 {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hunif : UnifTendstoInProb P S S₀ Θ) (hsep : IsWellSeparatedMin S₀ Θ θ₀) {θh : ℕ → Ω → T}
    (hθh : IsMEstimatorMin S Θ θh) : TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_1 hunif hsep hθh

/-- Hansen, Theorem 22.1, condition 2 as printed (p. 764): for `S` bounded below on `Θ`, the
well-separated minimum is `inf_{θ∈Θ, ‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` for every `ε > 0` whose set is
nonempty (on an empty set the infimum is `+∞` and the condition holds trivially). -/
theorem theorem_22_1_cond2_iff {T : Type*} [MetricSpace T] {S : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hbdd : BddBelow (S '' Θ)) :
    IsWellSeparatedMin S Θ θ₀ ↔ θ₀ ∈ Θ ∧ ∀ ε > 0, (Θ ∩ {θ | ε ≤ dist θ θ₀}).Nonempty →
      S θ₀ < sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun ε hε hne => ?_⟩
    obtain ⟨η, hη, hgap⟩ := h ε hε
    have : S θ₀ + η ≤ sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) :=
      le_csInf (hne.image S) (by
        rintro _ ⟨θ, ⟨hθ, hd⟩, rfl⟩
        exact hgap θ hθ hd)
    linarith
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun ε hε => ?_⟩
    rcases (Θ ∩ {θ | ε ≤ dist θ θ₀}).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun θ hθ hd => ?_⟩
      have hm : θ ∈ Θ ∩ {θ | ε ≤ dist θ θ₀} := ⟨hθ, hd⟩
      rw [he] at hm
      exact absurd hm (Set.notMem_empty θ)
    · refine ⟨sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) - S θ₀, sub_pos.2 (h ε hε hne),
        fun θ hθ hd => ?_⟩
      have := csInf_le (hbdd.mono (Set.image_mono Set.inter_subset_left))
        (Set.mem_image_of_mem S (⟨hθ, hd⟩ : θ ∈ Θ ∩ {θ | ε ≤ dist θ θ₀}))
      linarith

/-- Hansen, p. 764: Theorem 22.1's condition 2 "excludes the possibility that
`lim_j S(θⱼ) = S(θ₀)` for some sequence `θⱼ ∈ Θ` not converging to `θ₀`". For a minimiser
`θ₀ ∈ Θ` of `S` on `Θ` the two are equivalent. -/
theorem wellSeparated_iff_seq {T : Type*} [MetricSpace T] {S : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hθ₀ : θ₀ ∈ Θ) (hmin : IsMinOn S Θ θ₀) :
    IsWellSeparatedMin S Θ θ₀ ↔ ∀ θs : ℕ → T, (∀ j, θs j ∈ Θ) →
      Tendsto (fun j => S (θs j)) atTop (𝓝 (S θ₀)) → Tendsto θs atTop (𝓝 θ₀) := by
  constructor
  · rintro ⟨-, h⟩ θs hΘ hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hgap⟩ := h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim η hη
    refine ⟨N, fun j hj => ?_⟩
    by_contra hd
    have h1 := hgap (θs j) (hΘ j) (not_lt.1 hd)
    have h2 := hN j hj
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  · intro h
    refine ⟨hθ₀, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    choose θs hΘ hd hS using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun j => S (θs j)) atTop (𝓝 (S θ₀)) := by
      have hup : Tendsto (fun j : ℕ => S θ₀ + 1 / ((j : ℝ) + 1)) atTop (𝓝 (S θ₀)) := by
        have h := (tendsto_const_nhds (x := S θ₀)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun j => isMinOn_iff.1 hmin _ (hΘ j)) fun j => (hS j).le
    have := Metric.tendsto_atTop.1 (h θs hΘ hlim) ε hε
    obtain ⟨N, hN⟩ := this
    exact absurd (hN N le_rfl) (not_lt.2 (hd N))

/-- Hansen, p. 764 (why condition 2 is needed): a unique minimiser need not be well separated
on a non-compact `Θ`: `S(θ) = θ²/(1 + θ⁴)` on `ℝ` is uniquely minimised at `0`, but
`S(θ) → 0 = S(0)` as `θ → ∞`. -/
theorem identified_not_wellSeparated :
    IsIdentifiedBy (fun θ : ℝ => θ ^ 2 / (1 + θ ^ 4)) Set.univ 0 ∧
      ¬ IsWellSeparatedMin (fun θ : ℝ => θ ^ 2 / (1 + θ ^ 4)) Set.univ 0 := by
  refine ⟨⟨Set.mem_univ _, fun θ _ hne => ?_⟩, fun hsep => ?_⟩
  · have : 0 < θ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · obtain ⟨-, h⟩ := hsep
    obtain ⟨η, hη, hgap⟩ := h 1 one_pos
    set θ : ℝ := 1 / η + 1 with hθ
    have hθ1 : 1 ≤ θ := by
      have : 0 < 1 / η := by positivity
      linarith
    have hd : 1 ≤ dist θ 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      exact hθ1
    have h1 := hgap θ (Set.mem_univ _) hd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add] at h1
    have hpos : 0 < θ := by linarith
    have hS : θ ^ 2 / (1 + θ ^ 4) ≤ 1 / θ := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [pow_pos hpos 3]
    have hηθ : 1 / θ < η := by
      rw [div_lt_iff₀ hpos]
      have : η * (1 / η) = 1 := by field_simp
      nlinarith
    linarith

/-! ### Figure 22.1(a): pointwise convergence is not enough -/

/-- The centre `cₙ = 1 − 1/(n + 2)` of the dip in Figure 22.1(a). -/
noncomputable def fig1aCenter (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- A criterion as in Hansen's Figure 22.1(a) (p. 763):
`Sₙ(θ) = θ² − 2 max(0, 1 − 2(n + 2)|θ − cₙ|)`, the limit `θ²` with a dip of depth `2` and
width `1/(n + 2)` moving to the right end of `[0, 1]`. -/
noncomputable def fig1aS (n : ℕ) (θ : ℝ) : ℝ :=
  θ ^ 2 - 2 * max 0 (1 - 2 * ((n : ℝ) + 2) * |θ - fig1aCenter n|)

/-- Hansen, Figure 22.1(a) and §22.4 (p. 763): "`Sₙ(θ)` converges to `S(θ)` for each `θ` but the
minimiser `θ̂ₙ` does not converge to `θ₀`". The continuous criteria `fig1aS n` converge pointwise
to `S(θ) = θ²`, which `θ₀ = 0` uniquely minimises on `Θ = [0, 1]`, yet every minimiser of `Sₙ` on
`[0, 1]` converges to `1`. -/
theorem fig_22_1a :
    (∀ n, Continuous (fig1aS n)) ∧ (∀ θ, Tendsto (fun n => fig1aS n θ) atTop (𝓝 (θ ^ 2))) ∧
      IsIdentifiedBy (fun θ : ℝ => θ ^ 2) (Set.Icc 0 1) 0 ∧
      ∀ θh : ℕ → ℝ, (∀ n, θh n ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fig1aS n) (Set.Icc 0 1) (θh n)) →
        Tendsto θh atTop (𝓝 1) := by
  have hn2 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  refine ⟨fun n => by unfold fig1aS; fun_prop, fun θ => ?_, ⟨⟨le_rfl, zero_le_one⟩,
    fun θ _ hne => by simpa using pow_pos (abs_pos.2 hne) 2⟩, fun θh hθh => ?_⟩
  · -- pointwise: the dip eventually misses `θ`
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 * ((n : ℝ) + 2) * |θ - fig1aCenter n| := by
      by_cases h1 : θ = 1
      · refine Eventually.of_forall fun n => ?_
        rw [h1, fig1aCenter, sub_sub_cancel, abs_of_pos (by positivity)]
        have := hn2 n
        field_simp
        linarith
      · have hd : 0 < |θ - 1| := abs_pos.2 (sub_ne_zero.2 h1)
        obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * |θ - 1|))
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hbig : 3 / 2 ≤ ((n : ℝ) + 2) * |θ - 1| := by
          rw [div_lt_iff₀ (by positivity)] at hN
          nlinarith
        have htri : |θ - 1| - 1 / ((n : ℝ) + 2) ≤ |θ - fig1aCenter n| := by
          have := abs_sub_abs_le_abs_sub (θ - 1) (θ - fig1aCenter n)
          have e : θ - 1 - (θ - fig1aCenter n) = -(1 / ((n : ℝ) + 2)) := by
            simp only [fig1aCenter]
            ring
          have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
          rw [e, abs_neg, abs_of_pos h0] at this
          linarith
        have h2 : 2 * ((n : ℝ) + 2) * (|θ - 1| - 1 / ((n : ℝ) + 2)) =
            2 * (((n : ℝ) + 2) * |θ - 1|) - 2 := by
          have := hn2 n
          field_simp
        nlinarith [hn2 n]
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
    simp only [fig1aS]
    rw [max_eq_left (by linarith)]
    ring
  · -- every minimiser lies in the dip
    have hin : ∀ n, |θh n - fig1aCenter n| < 1 / (2 * ((n : ℝ) + 2)) := by
      intro n
      obtain ⟨hmem, hmin⟩ := hθh n
      have hc : fig1aCenter n ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        have h0 : 0 < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
        constructor <;> simp only [fig1aCenter] <;> linarith
      have hle := isMinOn_iff.1 hmin _ hc
      have hval : fig1aS n (fig1aCenter n) ≤ 1 - 2 := by
        simp only [fig1aS, sub_self, abs_zero, mul_zero, sub_zero]
        rw [max_eq_right zero_le_one]
        have := hc.2
        nlinarith [hc.1]
      by_contra hfar
      push Not at hfar
      have hz : 1 - 2 * ((n : ℝ) + 2) * |θh n - fig1aCenter n| ≤ 0 := by
        rw [div_le_iff₀ (by have := hn2 n; positivity)] at hfar
        linarith
      have : fig1aS n (θh n) = θh n ^ 2 := by
        simp only [fig1aS]
        rw [max_eq_left hz]
        ring
      nlinarith [sq_nonneg (θh n)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hsmall : 2 / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (hn2 n)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have h1 := hin n
    rw [Real.dist_eq]
    have e : θh n - 1 = (θh n - fig1aCenter n) - 1 / ((n : ℝ) + 2) := by
      simp only [fig1aCenter]
      ring
    rw [e]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
    have h2 : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (hn2 n) (by linarith [hn2 n])
    calc |θh n - fig1aCenter n - 1 / ((n : ℝ) + 2)|
        ≤ |θh n - fig1aCenter n| + |1 / ((n : ℝ) + 2)| := abs_sub _ _
      _ < 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by
          rw [abs_of_pos hpos]
          linarith
      _ = 2 / ((n : ℝ) + 2) := by ring
      _ < ε := hsmall

/-! ### Theorems 22.2–22.3 -/

/-- **Theorem 22.2** (uniform law of large numbers; Hansen, p. 764): (1) i.i.d. observations,
(2) `ρ(Y, X, θ)` continuous in `θ ∈ Θ` with probability one, (3) `|ρ| ≤ G` with `E G < ∞`,
(4) `Θ` compact (and `ρ(·; θ)` measurable) give `sup_Θ |Sₙ(θ) − S(θ)| →p 0` (F6
`theorem_22_2`, from the ergodic-stationary `ulln_ae`). -/
theorem theorem_22_2 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ}
    {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ :=
  Econometrics.ExtremumEstimators.theorem_22_2 hW hc hGi hdom hΘ hm

/-- Hansen, p. 764 (after Theorem 22.2): "Assumption 3 is a slight strengthening of the
finite-expectation condition `E|ρ(Y, X, θ)| < ∞`": an integrable envelope gives it. -/
theorem theorem_22_2_envelope {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {W₀ : Ω → E} (hW : Measurable W₀) {ρ : E → T → ℝ} {Θ : Set T} {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W₀ ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w) {θ : T}
    (hθ : θ ∈ Θ) (hm : Measurable fun w => ρ w θ) : Integrable (fun ω => ρ (W₀ ω) θ) P :=
  hGi.mono' (hm.comp hW).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact hdom _ θ hθ)

/-- Hansen, p. 765: "The ULLN extends to time series": for ergodic stationary observations the
conclusion of Theorem 22.2 holds (almost surely, and in probability), and `S` is continuous on
`Θ` (F6 `ulln_ae`, through F5's ergodic theorem). -/
theorem theorem_22_2_ergodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘ : IsCompact Θ) {ρ : E → (Fin p → ℝ) → ℝ} (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ)
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ :=
  let h := Econometrics.ExtremumEstimators.ulln_ae hW hst herg hΘ hm hc hGi hdom
  ⟨h.2.1, h.2.2⟩

/-- **Theorem 22.3** (Hansen, p. 765): under (1) i.i.d. observations, (2) continuity of
`ρ(Y, X, ·)` on `Θ` with probability one, (3) an integrable envelope, (4) compact `Θ` and
(5) `θ₀` the unique minimiser of `S(θ) = E ρ(Y, X, θ)` (with `ρ(·; θ)` measurable), every
m-estimator satisfies `θ̂ →p θ₀` (F6 `theorem_22_3`). -/
theorem theorem_22_3 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ}
    {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_3 hW hc hGi hdom hΘ hm hid.1 hid.2 hθh

/-- Hansen, p. 765, Theorem 22.3 for time series: the same conclusion for ergodic stationary
observations (F6 `mest_consistency_min`). -/
theorem theorem_22_3_ergodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {ρ : E → (Fin p → ℝ) → ℝ} (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.mest_consistency_min hW hst herg hc hGi hdom hΘ hm hid.1
    hid.2 hθh

open Econometrics.ExtremumEstimators (instP instW instM instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 22.3** (`theorem_22_3`): i.i.d. fair coin tosses `Y ∈ {0, 1}` with
`ρ(Y, θ) = 2(Y − θ)²` on `Θ = [0, 1]` (`S(θ) = (1 − θ)² + θ²`, identified at `θ₀ = 1/2`); a
measurable m-estimator exists and it is consistent. -/
theorem theorem_22_3_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh ∧
      TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, -⟩ := Econometrics.ExtremumEstimators.inst_mest
  have hmin : IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh := by
    rw [Econometrics.ExtremumEstimators.isMEstimatorMin_iff]
    have e : (fun n ω θ => -mObjective (fun w θ => -instM w θ) instW n ω θ) =
        mObjective instM instW := by
      funext n ω θ
      rw [Econometrics.ExtremumEstimators.mObjective_neg, neg_neg]
    rw [e]
    exact hθh
  refine ⟨hP, θh, hm, hmin, theorem_22_3 Econometrics.ExtremumEstimators.inst_randomSample
    (ae_of_all _ fun w => by
      unfold instM
      fun_prop) (G := fun _ => 2) (integrable_const _)
    (fun w θ hθ => by
      rw [abs_neg]
      exact Econometrics.ExtremumEstimators.inst_bound hθ)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun θ _ => measurable_of_countable _)
    ⟨Econometrics.ExtremumEstimators.inst_θ₀_mem, fun θ hθ hne => ?_⟩ hmin⟩
  simp only [integral_neg, Econometrics.ExtremumEstimators.inst_popM, neg_neg]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h =>
    hne (Econometrics.ExtremumEstimators.inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

end Hansen.MEstimators
