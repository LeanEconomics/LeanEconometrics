/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.MaximumLikelihood
import StructuralEstimation.GMConsistency

/-!
# Consistency of GMM (Hayashi §7.2, pp. 467–469; Hansen §13.25, p. 432)

The GMM estimator `θ̂ = argmax_Θ −½ gₙ(θ)' Ŵ gₙ(θ)` (Hayashi (7.1.3)) is an extremum estimator,
and Proposition 7.1 applies.

* `gmm_unif` (Hayashi p. 467, citing Newey and McFadden 1994, p. 2132: "it is not hard to show
  that the condition is satisfied if `gₙ(·)` converges uniformly to `E[g(w_t; ·)]`"): if
  `gₙ → g` uniformly in probability on a compact `Θ` with `g` continuous, and `Ŵ →p W`, then
  `Qₙ → Q₀ = −½ g'Wg` uniformly in probability (Miao's perturbation bound
  `gm_quadForm_perturb`).
* `gmm_core`: uniform convergence and a well-separated maximum of `Q₀` from the vector uniform
  law (Lemma 7.2) whenever `g(θ)'Wg(θ) > 0` for `θ ≠ θ₀` and `E g(w_t; θ₀) = 0`.
* `prop_7_7` (**Proposition 7.7**, Hayashi p. 467): consistency of GMM with compact `Θ`;
  `prop_7_7_exists`: a measurable GMM estimator exists when `Ŵ` is measurable. Hayashi assumes
  `Ŵ` symmetric; this is not needed.
* `review_7_2_8` (Review Question 7.2.8): with `W` only positive semidefinite, the identification
  condition is `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`, and GMM is then consistent
  (`review_7_2_8_consistency`).
* `prop_13_1_consistency` (Hansen, Proposition 13.1, p. 432, the consistency half, with the
  "general regularity conditions" supplied: i.i.d. data, compact `B`, continuity, dominance,
  identification, `Ŵ →p W > 0`): the minimiser of `J(β) = n gₙ'Ŵgₙ` is consistent.
* `miao_theorem_12_1_1`: Miao's Theorem 12.1.1 (DynamicProgramming `StructuralEstimation`) is an
  instance of Proposition 7.7 (the abstract theorem is proved here; Miao's GMM version follows).
* `gmm_instance`: non-vacuity, the mean of i.i.d. fair coin tosses estimated by GMM.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics
open Miao.StructuralEstimation
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Hayashi, p. 467 (Newey and McFadden 1994, p. 2132): if `Gₙ → g` uniformly in probability on
a compact `Θ`, with `g` continuous on `Θ`, and `Ŵₙ →p W` entrywise, then
`−½ Gₙ'ŴₙGₙ → −½ g'Wg` uniformly in probability on `Θ`. -/
theorem gmm_unif {P : Measure Ω} {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ)
    {G : ℕ → Ω → (Fin p → ℝ) → Fin K → ℝ} {g : (Fin p → ℝ) → Fin K → ℝ}
    (hg : ContinuousOn g Θ) (hG : UnifTendstoInProb P G g Θ)
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j)) :
    UnifTendstoInProb P (fun n ω θ => -(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ))
      (fun θ => -(1 / 2) * gm_quadForm W (g θ)) Θ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hΘ.exists_bound_of_continuousOn hg
  set B := max C 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hgB : ∀ θ ∈ Θ, ∀ i, |g θ i| ≤ B := fun θ hθ i =>
    ((norm_le_pi_norm (g θ) i).trans (hC θ hθ)).trans (le_max_left _ _)
  set Kc := ∑ i, ∑ j, 3 * (|W i j| + 1) * (B + 1) ^ 2 with hKdef
  have hK : 0 ≤ Kc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  set ρ := min 1 (ε / (Kc + 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρK : ρ * Kc < 2 * ε := by
    have h1 : ρ ≤ ε / (Kc + 1) := min_le_right _ _
    have h2 : ρ * Kc ≤ ε / (Kc + 1) * Kc := mul_le_mul_of_nonneg_right h1 hK
    have h3 : ε / (Kc + 1) * Kc < 2 * ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsum := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => tendstoInMeasure_iff_dist.1 (hW i j) ρ hρ0
  have hlim := (hG ρ hρ0).add hsum
  simp only [Finset.sum_const_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have hsub : {ω | ∃ θ ∈ Θ, ε ≤ dist (-(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ))
      (-(1 / 2) * gm_quadForm W (g θ))} ⊆ {ω | ∃ θ ∈ Θ, ρ ≤ dist (G n ω θ) (g θ)} ∪
      ⋃ i, ⋃ j, {ω | ρ ≤ dist (Wh n ω i j) (W i j)} := by
    intro ω hω
    obtain ⟨θ, hθ, hle⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_and,
      not_le] at hcon
    obtain ⟨hcG, hcW⟩ := hcon
    have hGi : ∀ i, |G n ω θ i - g θ i| ≤ ρ := fun i => by
      have := (dist_le_pi_dist (G n ω θ) (g θ) i).trans (hcG θ hθ).le
      rwa [Real.dist_eq] at this
    have hWij : ∀ i j, |Wh n ω i j - W i j| ≤ ρ := fun i j => by
      have := (hcW i j).le
      rwa [Real.dist_eq] at this
    have hb := gm_quadForm_perturb hρ0.le hρ1 hB (hgB θ hθ) hGi hWij
    rw [Real.dist_eq] at hle
    have e : -(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ) - -(1 / 2) * gm_quadForm W (g θ) =
        -(1 / 2) * (gm_quadForm (Wh n ω) (G n ω θ) - gm_quadForm W (g θ)) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measure_iUnion_fintype_le P _).trans
    (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le P _)

/-- The GMM core: under the conditions of Proposition 7.7, with identification in the form
`E g(θ)' W E g(θ) > 0` for `θ ≠ θ₀`, the GMM objective converges uniformly in probability to
`Q₀(θ) = −½ E g(θ)' W E g(θ)`, which has a well-separated maximum at `θ₀`. -/
theorem gmm_core {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hdom : Assumption_12_1_7 P X g Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (horth : gm_popMoment P X g θ₀ = 0) {W : Matrix (Fin K) (Fin K) ℝ}
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → 0 < gm_quadForm W (gm_popMoment P X g θ))
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j)) :
    UnifTendstoInProb P (gmmObjective X g Wh)
      (fun θ => -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ)) Θ ∧
    IsWellSeparatedMax (fun θ => -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ)) Θ θ₀ := by
  obtain ⟨hunifg, hcont⟩ := lemma_7_2_vec hX hst herg hΘ hc hm hdom
  refine ⟨gmm_unif hΘ hcont hunifg hWh, ?_⟩
  refine wellSeparatedMax_of_compact hΘ
    (continuousOn_const.mul ((gm_continuous_quadForm W).comp_continuousOn hcont)) hθ₀
    fun θ hθ hne => ?_
  change -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ) <
    -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ₀)
  rw [horth, gm_quadForm_zero, mul_zero]
  have := hid θ hθ hne
  linarith

/-- **Proposition 7.7** (consistency of GMM with compact parameter space; Hayashi, p. 467). Let
`{w_t}` be ergodic stationary and `θ̂` a GMM estimator, maximising `−½ gₙ(θ)'Ŵgₙ(θ)` over `Θ`,
where `Ŵ →p W` (entrywise) with `W` symmetric positive definite. Suppose the model is correctly
specified, `E g(w_t; θ₀) = 0` with `θ₀ ∈ Θ`, and (i) `Θ ⊆ ℝ^p` is compact, (ii) `g(w_t; θ)` is
continuous in `θ` for all `w_t`, (iii) measurable in `w_t` for all `θ ∈ Θ`, (a) `E g(w_t; θ) ≠ 0`
for all `θ ≠ θ₀` in `Θ`, (b) `E sup_Θ ‖g(w_t; θ)‖ < ∞` (envelope form, Miao's
`Assumption_12_1_7`). Then `θ̂ →p θ₀`. -/
theorem prop_7_7 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (horth : gm_popMoment P X g θ₀ = 0) (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → gm_popMoment P X g θ ≠ 0) (hdom : Assumption_12_1_7 P X g Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hunif, hsep⟩ := gmm_core hX hst herg hΘ hc hm hdom hθ₀ horth
    (fun θ hθ hne => gm_quadForm_pos hW (hid θ hθ hne)) hWh
  exact theorem_22_1_max hunif hsep hθh

/-- Hayashi, Proposition 7.7 with Lemma 7.1 (p. 468, "so `θ̂` is a well-defined random variable
by Lemma 7.1"): if moreover the weighting matrices `Ŵ` are measurable, a measurable GMM estimator
exists. -/
theorem prop_7_7_exists {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) {p K : ℕ}
    {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} (hWm : ∀ n i j, Measurable fun ω => Wh n ω i j)
    (hne : Θ.Nonempty) (hΘ : IsCompact Θ) (hc : ∀ w, ContinuousOn (g w) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ) :
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (gmmObjective X g Wh) Θ θh := by
  have h := fun n => lemma_7_1 (Q := gmmObjective X g Wh n) hΘ hne
    (fun ω => continuousOn_const.mul ((gm_continuous_quadForm _).comp_continuousOn
      (gm_continuousOn_sampleMoment hc n ω)))
    (fun θ hθ => by
      unfold gmmObjective gm_quadForm gm_sampleMoment
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => ?_)
      have hgi : ∀ k, Measurable fun ω =>
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, g (X t ω) θ k := fun k =>
        measurable_const.mul (Finset.measurable_sum _ fun t _ =>
          (measurable_pi_iff.1 (hm θ hθ) k).comp (hX t))
      exact ((hgi i).mul (hWm n i j)).mul (hgi j))
  choose θh hmeas hmax using h
  exact ⟨θh, hmeas, hmax⟩

/-- Hayashi, Review Question 7.2.8 (p. 469), GMM identification with singular `W`: if `W` is
only positive semidefinite, `E g(w_t; θ₀) = 0` and `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`, then
`Q₀(θ) = −½ E g(θ)' W E g(θ)` has a unique maximum at `θ₀`. -/
theorem review_7_2_8 {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : (Fin p → ℝ) → Fin K → ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosSemidef) {θ₀ : Fin p → ℝ} (h0 : g θ₀ = 0)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → W.mulVec (g θ) ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → -(1 / 2) * gm_quadForm W (g θ) < -(1 / 2) * gm_quadForm W (g θ₀) := by
  intro θ hθ hne
  rw [h0, gm_quadForm_zero, mul_zero]
  have hnn : 0 ≤ gm_quadForm W (g θ) := by
    rw [gm_quadForm_eq]
    simpa using hW.dotProduct_mulVec_nonneg (g θ)
  have hne0 : gm_quadForm W (g θ) ≠ 0 := by
    rw [gm_quadForm_eq]
    intro h
    have := hW.dotProduct_mulVec_zero_iff (x := g θ)
    simp only [star_trivial] at this
    exact hid θ hθ hne (this.1 h)
  have := lt_of_le_of_ne hnn (Ne.symm hne0)
  linarith

/-- Hayashi, Review Question 7.2.8 (p. 469): Proposition 7.7 with `W` positive semidefinite and
the identification condition `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`. -/
theorem review_7_2_8_consistency {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosSemidef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (horth : gm_popMoment P X g θ₀ = 0) (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → W.mulVec (gm_popMoment P X g θ) ≠ 0)
    (hdom : Assumption_12_1_7 P X g Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hpos : ∀ θ ∈ Θ, θ ≠ θ₀ → 0 < gm_quadForm W (gm_popMoment P X g θ) := by
    intro θ hθ hne
    have := review_7_2_8 hW horth hid θ hθ hne
    rw [horth, gm_quadForm_zero, mul_zero] at this
    linarith
  obtain ⟨hunif, hsep⟩ := gmm_core hX hst herg hΘ hc hm hdom hθ₀ horth hpos hWh
  exact theorem_22_1_max hunif hsep hθh

/-- Hansen, **Proposition 13.1** (p. 432), consistency half, with the "general regularity
conditions" supplied: for i.i.d. observations, a compact parameter space `B`, `g(w; β)`
continuous in `β` and measurable in `w`, `E sup_B ‖g‖ < ∞`, `E g(β) = 0` iff `β = β₀`, and
`Ŵ →p W > 0`, every minimiser `β̂` of `J(β) = n gₙ(β)'Ŵgₙ(β)` satisfies `β̂ →p β₀`. (The
distributional half is pass 2.) -/
theorem prop_13_1_consistency {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hrs : RandomSample P X) {p K : ℕ} {B : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {β₀ : Fin p → ℝ} (hβ₀ : β₀ ∈ B) (hB : IsCompact B) (hc : ∀ w, ContinuousOn (g w) B)
    (hm : ∀ β ∈ B, Measurable fun w => g w β)
    (hid : ∀ β ∈ B, gm_popMoment P X g β = 0 ↔ β = β₀) (hdom : Assumption_12_1_7 P X g B)
    {βh : ℕ → Ω → (Fin p → ℝ)}
    (hβh : ∀ n ω, βh n ω ∈ B ∧ IsMinOn (hansenJ X g Wh n ω) B (βh n ω)) :
    TendstoInMeasure P βh atTop (fun _ => β₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  obtain ⟨hunif, hsep⟩ := gmm_core hrs.measurable hst herg hB hc hm hdom hβ₀
    ((hid β₀ hβ₀).2 rfl) (fun β hβ hne => gm_quadForm_pos hW fun h0 => hne ((hid β hβ).1 h0))
    hWh
  exact cons_eventually (N := 1) hunif hsep fun n hn ω =>
    ⟨(hβh n ω).1, (hansenJ_isMinOn_iff X g Wh hn ω B _).1 (hβh n ω).2⟩

/-- Miao's **Theorem 12.1.1** (consistency of GMM, DynamicProgramming `StructuralEstimation`) as
an instance of Hayashi's Proposition 7.7: under Miao's Assumptions 12.1.1–12.1.7, a minimiser of
Miao's `Q_T = g_T'W_Tg_T` maximises Hayashi's `−½ g_T'W_Tg_T`, so it is consistent. -/
theorem miao_theorem_12_1_1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hst : IsStationary P X) (herg : IsErgodicProcess P X)
    {k q : ℕ} {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {θ₀ : Fin k → ℝ} (hθ₀ : θ₀ ∈ Θ)
    {h : E → (Fin k → ℝ) → Fin q → ℝ} (hm : ∀ θ ∈ Θ, Measurable fun x => h x θ)
    (hc : ∀ x, ContinuousOn (h x) Θ) (hid : Assumption_12_1_3 P X h Θ θ₀)
    (hdom : Assumption_12_1_7 P X h Θ)
    {WT : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ} {W : Matrix (Fin q) (Fin q) ℝ}
    (hA4 : Assumption_12_1_4 P WT W)
    {θh : ℕ → Ω → Fin k → ℝ} (hθh : ∀ T ω, θh T ω ∈ Θ)
    (hmin : ∀ T ω, ∀ θ ∈ Θ, gm_objective X h WT T ω (θh T ω) ≤ gm_objective X h WT T ω θ) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hst' : IsStrictlyStationary P X := (isStrictlyStationary_iff_isStationary hX).2 hst
  have herg' : IsErgodicProc P X := (erg_iff_isErgodicProcess hX hst').2 herg
  obtain ⟨-, hW, hWT⟩ := hA4
  refine prop_7_7 hX hst' herg' hW hWT hθ₀ ((hid θ₀ hθ₀).2 rfl) hΘ hc hm
    (fun θ hθ hne h0 => hne ((hid θ hθ).1 h0)) hdom fun T ω => ⟨hθh T ω, ?_⟩
  rw [gmmObjective_isMaxOn_iff, isMinOn_iff]
  exact hmin T ω

/-! ### Non-vacuity -/

/-- Under the fair-coin law, `E f(y, x) = (f(1, ·) + f(0, ·))/2`. -/
theorem mlb_integral (f : Bool × Unit → ℝ) :
    ∫ w, f w ∂mlbLaw = (f (true, ()) + f (false, ())) / 2 := by
  have := mlb_isProbabilityMeasure
  rw [integral_fintype Integrable.of_finite]
  simp [mlbLaw, Measure.real, Fintype.sum_prod_type]
  ring

/-- The moment function `g(w; θ) = y − θ` for the mean of a coin toss (`K = p = 1`). -/
noncomputable def gmmCoin (w : Bool × Unit) (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => (if w.1 then 1 else 0) - θ 0

/-- Non-vacuity of Proposition 7.7: the mean `θ₀ = 1/2` of i.i.d. fair coin tosses, estimated by
GMM with `g(w; θ) = y − θ`, `Ŵ = W = 1` and `Θ = [0, 1]`, satisfies all its hypotheses. -/
theorem gmm_instance :
    ∃ (P : Measure (ℕ → Bool × Unit)) (X : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P X ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (gmmObjective X gmmCoin fun _ _ => 1)
          (Set.univ.pi fun _ => Set.Icc 0 1) θh →
        TendstoInMeasure P θh atTop (fun _ => mlbθ₀) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set X : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, X, inferInstance, hrs, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1 with hΘ
  have hmem : ∀ θ ∈ Θ, 0 ≤ θ 0 ∧ θ 0 ≤ 1 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hpop : ∀ θ, gm_popMoment P X gmmCoin θ = fun _ => 1 / 2 - θ 0 := by
    intro θ
    funext i
    simp only [gm_popMoment]
    have e := integral_map (μ := P) (hrs.measurable 0).aemeasurable
      (measurable_of_countable fun w : Bool × Unit => gmmCoin w θ i).aestronglyMeasurable
    rw [← e, (hsf 0).map_eq, mlb_integral]
    simp only [gmmCoin, ↓reduceIte, Bool.false_eq_true]
    ring
  have hθ₀ : mlbθ₀ ∈ Θ := fun i _ => by
    simp only [mlbθ₀, Set.mem_Icc]
    constructor <;> norm_num
  refine prop_7_7 (P := P) (X := X) (Θ := Θ) (g := gmmCoin) (Wh := fun _ _ => 1) (W := 1)
    (θ₀ := mlbθ₀) (fun t => measurable_pi_apply t) hst herg Matrix.PosDef.one
    (fun i j => tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)) hθ₀ ?_
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_)
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne h0 => ?_) ?_ hθh
  · rw [hpop]
    funext i
    simp [mlbθ₀]
  · refine continuousOn_pi.2 fun i => ?_
    exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · rw [hpop] at h0
    have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
    exact hne (funext fun i => by rw [Subsingleton.elim i 0]; simp [mlbθ₀]; linarith)
  · refine ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => ?_⟩
    obtain ⟨h0, h1⟩ := hmem θ hθ
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold gmmCoin
    split_ifs <;> constructor <;> linarith

end Econometrics.ExtremumEstimators
