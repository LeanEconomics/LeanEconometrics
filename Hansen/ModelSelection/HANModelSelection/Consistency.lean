/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.CDF
import EMFAsymptotics.StochasticOrder
import EMFSamplingDistributions.CriticalValues
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Consistent selection (Hansen, §28.12)

Hansen, *Econometrics* (2022), §28.12, pp. 883–885 (Definitions 28.1–28.3, Theorems 28.6–28.8)
and the proofs on p. 916.

**Setting.** A finite set `ι` of models with `K m` parameters, maximised log likelihoods
`ℓₙ(m)` (random, indexed by the sample size `n`), a penalty `c(n, K)`, the information
criterion `ICₙ(m) = −2ℓₙ(m) + c(n, K_m)` and any selection `M̂ₙ` minimising it. For two models
the likelihood ratio statistic is `LR = 2(ℓₙ(m₂) − ℓₙ(m₁))`. Hansen's "standard regularity
conditions for maximum likelihood estimation" enter through what his proofs use: for a false
`M₁` and a true `M₂`, `n⁻¹LR →p` a positive constant (twice the KLIC gap); for nested true
models, `LR →d χ²_r` (Wilks, F6 `prop_7_11`) or just `LR = O_p(1)`.

Proved:
* Definitions 28.1–28.3 (`SelectionConsistent`, `OverSelects`, `ParsimoniousConsistent`);
* `ic_beaten_false`: a false model is beaten by a true one with probability tending to one
  when `c(n, K) = o(n)` — Hansen's proof of Theorem 28.6 corrected: the step "for any `α > 0`,
  `n^{−1+α}(c(n, K₁) − c(n, K₂)) → 0`" does not follow from `c = o(n)`
  (`theorem_28_6_proof_step_false`, `c(n, K) = Kn/log n`), the argument works with `α = 0`;
* **Theorem 28.6** (`theorem_28_6`) via the finite union bound `ic_select_union`;
* **Theorem 28.7** (`theorem_28_7`): for nested true models with `LR →d χ²_r` and bounded
  penalty gap (`c = O(1)`), the larger model is selected with probability bounded away from
  zero; the printed `B = limsup(c(n, K₁) − c(n, K₂))` must be `limsup(c(n, K₂) − c(n, K₁))`
  (`theorem_28_7_proof_printed_false`);
* **Theorem 28.8** (`ic_beaten_overfit`, `theorem_28_8`): with `c(n, K₂) − c(n, K₁) → ∞` and
  `LR = O_p(1)` the over-parameterised model is beaten, and selection is consistent for
  parsimonious models.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
  Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- **Definition 28.1** (Hansen, p. 883): a selection rule `M̂ₙ` is model selection consistent
for the set `T` of true models if `P[M̂ₙ ∈ T] → 1`. -/
def SelectionConsistent (P : Measure Ω) (Mhat : ℕ → Ω → ι) (T : Set ι) : Prop :=
  Tendsto (fun N => P {ω | Mhat N ω ∈ T}) atTop (𝓝 1)

/-- **Definition 28.2** (Hansen, p. 884): the rule asymptotically over-selects `M₂` (when the
smaller nested `M₁` is true) if `liminf P[M̂ₙ = M₂] > 0`, i.e. `P[M̂ₙ = M₂]` is eventually
bounded below by a positive constant. -/
def OverSelects (P : Measure Ω) (Mhat : ℕ → Ω → ι) (M₂ : ι) : Prop :=
  ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ P {ω | Mhat N ω = M₂}

/-- **Definition 28.3** (Hansen, p. 885): the rule is consistent for parsimonious models (the
set `M₀` of true models with the fewest parameters) if `P[M̂ₙ ∈ M₀] → 1`. -/
def ParsimoniousConsistent (P : Measure Ω) (Mhat : ℕ → Ω → ι) (M₀ : Set ι) : Prop :=
  Tendsto (fun N => P {ω | Mhat N ω ∈ M₀}) atTop (𝓝 1)

/-- The finite union bound behind Theorems 28.6 and 28.8: if every model outside `S` is beaten
(`IC(m') < IC(m)`) by some model with probability tending to one, then a minimiser of `IC`
lies in `S` with probability tending to one. -/
theorem ic_select_union [Finite ι] {P : Measure Ω} (IC : ℕ → Ω → ι → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, IC N ω (Mhat N ω) ≤ IC N ω m) (S : Set ι)
    (hbeat : ∀ m ∉ S, ∃ m', Tendsto (fun N => P {ω | IC N ω m ≤ IC N ω m'}) atTop (𝓝 0)) :
    Tendsto (fun N => P {ω | Mhat N ω ∉ S}) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite ι
  choose g hg using hbeat
  have hsub : ∀ N, {ω | Mhat N ω ∉ S} ⊆
      ⋃ m : {m // m ∉ S}, {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω
    exact Set.mem_iUnion.2 ⟨⟨Mhat N ω, hω⟩, hmin N ω _⟩
  have hle : ∀ N, P {ω | Mhat N ω ∉ S} ≤
      ∑ m : {m // m ∉ S}, P {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)} := fun N =>
    (measure_mono (hsub N)).trans (measure_iUnion_fintype_le _ _)
  have hsum : Tendsto (fun N => ∑ m : {m // m ∉ S}, P {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset {m // m ∉ S})
      (fun m _ => hg m.1 m.2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    hle

/-- Hansen, proof of Theorem 28.6, p. 916 (corrected, `α = 0`): for a false model `m₁` and a
true model `m₂`, if `n⁻¹LR →p g > 0` and `(c(n, K₂) − c(n, K₁))/n → 0`, then
`P[IC(m₁) ≤ IC(m₂)] → 0`. -/
theorem ic_beaten_false {P : Measure Ω} (ell₁ ell₂ : ℕ → Ω → ℝ) (c₁ c₂ : ℕ → ℝ) {g : ℝ}
    (hg : 0 < g)
    (hLR : TendstoInMeasure P (fun N ω => 2 * (ell₂ N ω - ell₁ N ω) / N) atTop fun _ => g)
    (hc : Tendsto (fun N : ℕ => (c₂ N - c₁ N) / N) atTop (𝓝 0)) :
    Tendsto (fun N => P {ω | -2 * ell₁ N ω + c₁ N ≤ -2 * ell₂ N ω + c₂ N}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hLR
  have hev : ∀ᶠ N : ℕ in atTop, (c₂ N - c₁ N) / N < g / 2 ∧ 0 < N := by
    refine ((hc.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < g / 2)))).and ?_
    exact eventually_gt_atTop 0
  have hle : ∀ᶠ N : ℕ in atTop, P {ω | -2 * ell₁ N ω + c₁ N ≤ -2 * ell₂ N ω + c₂ N} ≤
      P {ω | g / 2 ≤ dist (2 * (ell₂ N ω - ell₁ N ω) / N) g} := by
    filter_upwards [hev] with N hN
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.2
    have h1 : 2 * (ell₂ N ω - ell₁ N ω) / N ≤ (c₂ N - c₁ N) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    rw [Real.dist_eq, abs_of_neg (by linarith [hN.1])]
    linarith [hN.1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hLR (g / 2) (by linarith)) (Eventually.of_forall fun N => zero_le) hle

/-- **Theorem 28.6** (Hansen, p. 884): selection by `IC = −2ℓₙ + c(n, K)` is model selection
consistent if `c(n, K) = o(n)`, given, for every false model `m₁`, a true model `m₂` whose
likelihood ratio satisfies `n⁻¹LR →p g > 0` (the misspecification input of the proof). The
conclusion is `P[M̂ₙ ∉ T] → 0`, and Definition 28.1 when the events are measurable. -/
theorem theorem_28_6 [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] (ell : ℕ → Ω → ι → ℝ)
    (K : ι → ℕ) (c : ℕ → ℕ → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, -2 * ell N ω (Mhat N ω) + c N (K (Mhat N ω)) ≤ -2 * ell N ω m + c N (K m))
    (hc : ∀ q, Tendsto (fun N : ℕ => c N q / N) atTop (𝓝 0)) (T : Set ι)
    (hfalse : ∀ m₁ ∉ T, ∃ m₂ ∈ T, ∃ g : ℝ, 0 < g ∧ TendstoInMeasure P
      (fun N ω => 2 * (ell N ω m₂ - ell N ω m₁) / N) atTop fun _ => g)
    (hmeas : ∀ N, MeasurableSet {ω | Mhat N ω ∈ T}) :
    Tendsto (fun N => P {ω | Mhat N ω ∉ T}) atTop (𝓝 0) ∧ SelectionConsistent P Mhat T := by
  have h0 : Tendsto (fun N => P {ω | Mhat N ω ∉ T}) atTop (𝓝 0) := by
    refine ic_select_union (fun N ω m => -2 * ell N ω m + c N (K m)) Mhat hmin T ?_
    intro m₁ hm₁
    obtain ⟨m₂, -, g, hg, hLR⟩ := hfalse m₁ hm₁
    refine ⟨m₂, ic_beaten_false (fun N ω => ell N ω m₁) (fun N ω => ell N ω m₂)
      (fun N => c N (K m₁)) (fun N => c N (K m₂)) hg hLR ?_⟩
    have := (hc (K m₂)).sub (hc (K m₁))
    simpa [sub_div] using this
  refine ⟨h0, ?_⟩
  have hc' : ∀ N, P {ω | Mhat N ω ∈ T} = 1 - P {ω | Mhat N ω ∉ T} := by
    intro N
    have : {ω | Mhat N ω ∉ T} = {ω | Mhat N ω ∈ T}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (hmeas N), ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  unfold SelectionConsistent
  simp_rw [hc']
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)

/-- Hansen, proof of Theorem 28.6, p. 916: the printed step "for any `α > 0`,
`n^{−1+α}(c(n, K₁) − c(n, K₂)) → 0`" does not follow from `c(n, K) = o(n)`: with
`c(n, K) = Kn/log n` (which is `o(n)`), `K₁ = 1`, `K₂ = 2`, `α = 1`, the sequence is
`−n/log n`, which does not tend to `0`. -/
theorem theorem_28_6_proof_step_false :
    (∀ q : ℕ, Tendsto (fun N : ℕ => (q * N / Real.log N : ℝ) / N) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun N : ℕ => (N : ℝ) ^ ((-1 : ℝ) + 1) *
        ((1 : ℝ) * N / Real.log N - 2 * N / Real.log N)) atTop (𝓝 0) := by
  constructor
  · intro q
    have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => (q : ℝ) * (Real.log N)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (q : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · intro h
    have e : ∀ N : ℕ, (N : ℝ) ^ ((-1 : ℝ) + 1) * ((1 : ℝ) * N / Real.log N - 2 * N / Real.log N)
        = -((N : ℝ) / Real.log N) := by
      intro N; rw [show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]; ring
    simp_rw [e] at h
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) / Real.log N) atTop (𝓝 0) := by
      simpa using h.neg
    -- but `n/log n ≥ √n/2 → ∞`
    have hge : ∀ᶠ N : ℕ in atTop, Real.sqrt N / 2 ≤ (N : ℝ) / Real.log N := by
      filter_upwards [eventually_gt_atTop 1] with N hN
      have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
      have hlogpos : 0 < Real.log N := Real.log_pos hN1
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
      have hlog : Real.log N ≤ 2 * Real.sqrt N := by
        have h := Real.log_le_sub_one_of_pos hs0
        have : Real.log N = 2 * Real.log (Real.sqrt N) := by
          rw [← Real.log_rpow hs0, Real.rpow_two, Real.sq_sqrt (by linarith)]
        linarith
      rw [le_div_iff₀ hlogpos]
      nlinarith
    have htop : Tendsto (fun N : ℕ => Real.sqrt N / 2) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    have := tendsto_atTop_mono' atTop hge htop
    exact not_tendsto_atTop_of_tendsto_nhds h2 this

/-- **Theorem 28.7** (Hansen, p. 884; proof p. 916, corrected): for nested true models
`M₁ ⊂ M₂` (with `r = K₂ − K₁ > 0`), if `LR = 2(ℓₙ(m₂) − ℓₙ(m₁)) →d χ²_r` and the penalty gap
is bounded, `c(n, K₂) − c(n, K₁) ≤ B` eventually (`c = O(1)`, `B = limsup(c(n, K₂) − c(n, K₁))`),
then `M₂` is selected (`LR > c(n, K₂) − c(n, K₁)`) with probability eventually at least
`δ > 0`: IC selection over-selects. -/
theorem theorem_28_7 {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (LR : ℕ → Ω → ℝ) (hLRm : ∀ N, Measurable (LR N))
    {Z : Ω' → ℝ} {r : ℕ} (hr : 0 < r) (hZ : HasLaw Z (chiSq r) P')
    (hconv : TendstoInDistribution LR atTop Z (fun _ => P) P') (gap : ℕ → ℝ) {B : ℝ}
    (hB : ∀ᶠ N in atTop, gap N ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ P.real {ω | gap N < LR N ω} := by
  have := chisq_isProbabilityMeasure hr
  have hcdf : ∀ v, P'.real {ω | Z ω ≤ v} = cdf (chiSq r) v := by
    intro v
    rw [cdf_eq_real, ← hZ.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
    rfl
  have hlim := (cdf_tendstoInDistribution_iff (fun N => (hLRm N).aemeasurable)
    hZ.aemeasurable).1 hconv B (by simp_rw [hcdf]; exact (cv_chiSq_continuous hr).continuousAt)
  rw [hcdf] at hlim
  have hlt : cdf (chiSq r) B < 1 := by
    have h1 := cv_chiSq_cdf_lt hr (x := max B 0 + 1) (y := B) (by positivity)
      (by linarith [le_max_left B 0])
    have h2 : cdf (chiSq r) (max B 0 + 1) ≤ 1 := cdf_le_one _ _
    linarith
  set δ := (1 - cdf (chiSq r) B) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨δ, hδ0, ?_⟩
  have hev : ∀ᶠ N in atTop, P.real {ω | LR N ω ≤ B} < cdf (chiSq r) B + δ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, hB] with N hN hBN
  have hcomp : P.real {ω | B < LR N ω} = 1 - P.real {ω | LR N ω ≤ B} := by
    have : {ω | B < LR N ω} = {ω | LR N ω ≤ B}ᶜ := by ext ω; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_le (hLRm N) measurable_const)]
  have hmono : P.real {ω | B < LR N ω} ≤ P.real {ω | gap N < LR N ω} :=
    measureReal_mono fun ω (hω : B < LR N ω) => lt_of_le_of_lt hBN hω
  linarith

/-- Hansen, proof of Theorem 28.7, p. 916: with the printed `B = limsup(c(n, K₁) − c(n, K₂))`
the step `P[LR > c(n, K₂) − c(n, K₁)] ≥ P[LR > B]` fails. For AIC (`c = 2K`, `r = 1`) the
printed `B` is `−2`; with `LR ≡ 0` (any law concentrated at zero) the left side is
`P[0 > 2] = 0` and the right side `P[0 > −2] = 1`. -/
theorem theorem_28_7_proof_printed_false {P : Measure Ω} [IsProbabilityMeasure P] :
    ¬ (P.real {ω | (2 : ℝ) * 1 < (fun _ => (0 : ℝ)) ω} ≥
      P.real {ω | (2 * 0 - 2 * 1 : ℝ) < (fun _ => (0 : ℝ)) ω}) := by
  norm_num

/-- Hansen, proof of Theorem 28.8, p. 916: for nested true models `m₁ ⊂ m₂`, if
`LR = 2(ℓₙ(m₂) − ℓₙ(m₁)) = O_p(1)` and `c(n, K₂) − c(n, K₁) → ∞` ((28.16)), then
`P[IC(m₂) ≤ IC(m₁)] → 0`. -/
theorem ic_beaten_overfit {P : Measure Ω} (ell₁ ell₂ : ℕ → Ω → ℝ) (c₁ c₂ : ℕ → ℝ)
    (hLR : IsOpOne P fun N ω => 2 * (ell₂ N ω - ell₁ N ω))
    (hc : Tendsto (fun N => c₂ N - c₁ N) atTop atTop) :
    Tendsto (fun N => P {ω | -2 * ell₂ N ω + c₂ N ≤ -2 * ell₁ N ω + c₁ N}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hLR ε hε
  filter_upwards [hM, hc.eventually_gt_atTop M] with N hN hcN
  refine le_trans (measure_mono fun ω hω => ?_) hN
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **Theorem 28.8** (Hansen, p. 885): selection by `IC` is consistent for parsimonious models
if `c(n, K) = o(n)` and `c(n, K₂) − c(n, K₁) → ∞` for `K₂ > K₁` ((28.16)), given the inputs of
Theorem 28.6 for false models and, for every over-parameterised true model `m ∈ T \ M₀`, a
parsimonious model `m₀ ∈ M₀` with `K_{m₀} < K_m` and `LR = 2(ℓₙ(m) − ℓₙ(m₀)) = O_p(1)`. -/
theorem theorem_28_8 [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (ell : ℕ → Ω → ι → ℝ) (K : ι → ℕ) (c : ℕ → ℕ → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, -2 * ell N ω (Mhat N ω) + c N (K (Mhat N ω)) ≤ -2 * ell N ω m + c N (K m))
    (hc : ∀ q, Tendsto (fun N : ℕ => c N q / N) atTop (𝓝 0))
    (hgap : ∀ q₁ q₂, q₁ < q₂ → Tendsto (fun N => c N q₂ - c N q₁) atTop atTop)
    (T M₀ : Set ι)
    (hfalse : ∀ m₁ ∉ T, ∃ m₂ ∈ T, ∃ g : ℝ, 0 < g ∧ TendstoInMeasure P
      (fun N ω => 2 * (ell N ω m₂ - ell N ω m₁) / N) atTop fun _ => g)
    (hover : ∀ m ∈ T, m ∉ M₀ → ∃ m₀ ∈ M₀, K m₀ < K m ∧
      IsOpOne P fun N ω => 2 * (ell N ω m - ell N ω m₀))
    (hmeas : ∀ N, MeasurableSet {ω | Mhat N ω ∈ M₀}) :
    ParsimoniousConsistent P Mhat M₀ := by
  have h0 : Tendsto (fun N => P {ω | Mhat N ω ∉ M₀}) atTop (𝓝 0) := by
    refine ic_select_union (fun N ω m => -2 * ell N ω m + c N (K m)) Mhat hmin M₀ ?_
    intro m hm
    by_cases hT : m ∈ T
    · obtain ⟨m₀, -, hK, hLR⟩ := hover m hT hm
      exact ⟨m₀, ic_beaten_overfit (fun N ω => ell N ω m₀) (fun N ω => ell N ω m)
        (fun N => c N (K m₀)) (fun N => c N (K m)) hLR (hgap _ _ hK)⟩
    · obtain ⟨m₂, -, g, hg, hLR⟩ := hfalse m hT
      refine ⟨m₂, ic_beaten_false (fun N ω => ell N ω m) (fun N ω => ell N ω m₂)
        (fun N => c N (K m)) (fun N => c N (K m₂)) hg hLR ?_⟩
      have := (hc (K m₂)).sub (hc (K m))
      simpa [sub_div] using this
  have hc' : ∀ N, P {ω | Mhat N ω ∈ M₀} = 1 - P {ω | Mhat N ω ∉ M₀} := by
    intro N
    have : {ω | Mhat N ω ∉ M₀} = {ω | Mhat N ω ∈ M₀}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (hmeas N), ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  unfold ParsimoniousConsistent
  simp_rw [hc']
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)

/-- Hansen, p. 885: BIC satisfies (28.16), `c(n, K₂) − c(n, K₁) = (K₂ − K₁)log n → ∞`, and
`c(n, K) = K log n = o(n)`. -/
theorem ic_bic_conditions :
    (∀ q₁ q₂ : ℕ, q₁ < q₂ →
      Tendsto (fun N : ℕ => (q₂ : ℝ) * Real.log N - q₁ * Real.log N) atTop atTop) ∧
    ∀ q : ℕ, Tendsto (fun N : ℕ => (q : ℝ) * Real.log N / N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
  · have hpos : (0 : ℝ) < q₂ - q₁ := by
      have : (q₁ : ℝ) < q₂ := by exact_mod_cast h
      linarith
    have := hlog.const_mul_atTop hpos
    refine this.congr fun N => ?_
    ring
  · have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (q : ℝ)
    simp only [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp [Function.comp, mul_div_assoc]

/-- Non-vacuity of Theorem 28.6: two models, the true `M₂` (log likelihood `n`) and the false
`M₁` (log likelihood `0`), zero penalty; every hypothesis holds and the minimiser `M̂ₙ = M₂`
is model selection consistent. -/
theorem theorem_28_6_instance :
    SelectionConsistent (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => true) {true} := by
  have h := theorem_28_6 (P := Measure.dirac ()) (fun N _ b => if b then (N : ℝ) else 0)
    (fun _ => 0) (fun _ _ => 0) (fun _ _ => true) ?_ ?_ {true} ?_ ?_
  · exact h.2
  · intro N ω m; cases m <;> simp
  · intro q; simp
  · intro m₁ hm₁
    have hf : m₁ = false := by simpa using hm₁
    subst hf
    refine ⟨true, rfl, 2, two_pos, ?_⟩
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have : {x : Unit | ε ≤ dist (2 * ((if true = true then (N : ℝ) else 0) -
        if false = true then (N : ℝ) else 0) / N) 2} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simp [hN', hε]
    rw [this, measure_empty]
  · intro N; exact MeasurableSet.of_discrete

/-- Non-vacuity of Theorem 28.7: on the `χ²₁` probability space, `LRₙ = Z ~ χ²₁` for every `n`
and AIC's penalty gap `2`; the larger model is selected with probability eventually at least
some `δ > 0`. -/
theorem theorem_28_7_instance :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ (chiSq 1).real {x | (fun _ : ℕ => (2 : ℝ)) N <
      (fun (_ : ℕ) (x : ℝ) => x) N x} := by
  have := chisq_isProbabilityMeasure (k := 1) one_pos
  refine theorem_28_7 (P := chiSq 1) (P' := chiSq 1) (fun _ x => x) (fun _ => measurable_id)
    one_pos (HasLaw.id) ?_ (fun _ => 2) (Eventually.of_forall fun _ => le_rfl)
  exact ⟨fun _ => aemeasurable_id, aemeasurable_id, by simpa using tendsto_const_nhds⟩

/-- Non-vacuity of Theorem 28.8: two true nested models with equal fit (`ℓ = 0`), `K = 1, 2`,
and the BIC penalty `K log n`; every hypothesis holds and BIC selects the parsimonious model. -/
theorem theorem_28_8_instance :
    ParsimoniousConsistent (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => false) {false} := by
  obtain ⟨hgap, hc⟩ := ic_bic_conditions
  refine theorem_28_8 (P := Measure.dirac ()) (fun _ _ _ => 0) (fun b => if b then 2 else 1)
    (fun N q => q * Real.log N) (fun _ _ => false) ?_ hc ?_ {false, true} {false} ?_ ?_ ?_
  · intro N ω m
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    cases m
    · simp
    · simp; linarith
  · intro q₁ q₂ h; simpa [sub_mul] using hgap q₁ q₂ h
  · intro m₁ hm₁; cases m₁ <;> simp at hm₁
  · intro m _ hm
    have hm' : m = true := by simpa using hm
    subst hm'
    refine ⟨false, rfl, by simp, fun ε hε => ⟨0, Eventually.of_forall fun N => ?_⟩⟩
    simp
  · intro N; exact MeasurableSet.of_discrete

end Hansen.ModelSelection
