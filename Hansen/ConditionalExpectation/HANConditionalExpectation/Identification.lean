/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.CEF

/-!
# Existence of the conditional expectation, and identification

Hansen, *Econometrics* (2022), §§2.31–2.32, pp. 54–56.

Proved:
* **Theorem 2.13**: if `E|Y| < ∞` there is a measurable `m` with
  `E[1{X ∈ 𝒳}Y] = E[1{X ∈ 𝒳}m(X)]` for every measurable `𝒳` ((2.57)), and `m` is unique almost
  everywhere for the law of `X` (from Mathlib's conditional expectation and Doob–Dynkin);
* Definition 2.10 (`IsIdentifiedOn`) and **Theorem 2.14**: the CEF is identified almost
  everywhere: two pairs `(Y, X)`, `(Y′, X′)` with the same joint law have CEFs that agree almost
  everywhere; the mean is identified on `E|Y| < ∞`;
* censoring (§2.32): the law of `Y* = min(Y, τ)` is `F*(u) = F(u)` for `u < τ` and `1` for
  `u ≥ τ` (the printed `u ≤ τ` overlaps and is false at `u = τ`:
  `censored_cdf_printed_false`); the mean is not identified from the censored law
  (`censored_mean_not_identified`) unless `P[Y > τ] = 0`; the quantiles `q_α` with
  `α ≤ P[Y ≤ τ]` are identified (`censored_quantile_identified`).

The parametric identification of `(μ, σ²)` from a censored normal law is not formalised (see
the source map).
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {E : Type*} [mE : MeasurableSpace E]

/-- **Theorem 2.13** (Hansen, p. 54, existence): if `E|Y| < ∞` then the CEF `m` satisfies
`E[1{X ∈ 𝒳}Y] = E[1{X ∈ 𝒳}m(X)]` for every measurable set `𝒳` ((2.57)). -/
theorem theorem_2_13_exists [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Integrable Y P) {A : Set E} (hA : MeasurableSet A) :
    ∫ ω, (X ⁻¹' A).indicator Y ω ∂P =
      ∫ ω, (X ⁻¹' A).indicator (fun ω => cefFn P X Y (X ω)) ω ∂P := by
  have hs : MeasurableSet[mE.comap X] (X ⁻¹' A) := ⟨A, hA, rfl⟩
  rw [integral_indicator (hX hA), integral_indicator (hX hA)]
  have h := setIntegral_condExp hX.comap_le hY hs
  rw [← h]
  congr 1
  funext ω
  exact congrFun (cef_eq_cefFn_comp P X Y) ω

/-- **Theorem 2.13** (Hansen, p. 54, uniqueness): if `h` also satisfies (2.57) (with `h(X)`
integrable), then `m = h` on a set `S` with `P[X ∈ S] = 1`. -/
theorem theorem_2_13_unique [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Integrable Y P) {h : E → ℝ} (hh : StronglyMeasurable h)
    (hhi : Integrable (fun ω => h (X ω)) P)
    (heq : ∀ A : Set E, MeasurableSet A →
      ∫ ω, (X ⁻¹' A).indicator Y ω ∂P = ∫ ω, (X ⁻¹' A).indicator (fun ω => h (X ω)) ω ∂P) :
    ∀ᵐ x ∂P.map X, cefFn P X Y x = h x := by
  have hce : (fun ω => h (X ω)) =ᵐ[P] P[Y | mE.comap X] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hY
      (fun s _ _ => hhi.integrableOn) (fun s hs _ => ?_)
      (cef_comp_stronglyMeasurable X hh).aestronglyMeasurable
    obtain ⟨A, hA, rfl⟩ := hs
    have := heq A hA
    rw [integral_indicator (hX hA), integral_indicator (hX hA)] at this
    exact this.symm
  have hm := cef_eq_cefFn_comp P X Y
  unfold cef at hm
  rw [hm] at hce
  rw [ae_map_iff hX.aemeasurable (measurableSet_eq_fun
    (cefFn_stronglyMeasurable P X Y).measurable hh.measurable)]
  filter_upwards [hce] with ω hω
  exact hω.symm

/-- Hansen, Definition 2.10, p. 55: a parameter `θ` is identified on a set `𝓕` of structures
when it is uniquely determined by the distribution of the observed data (`law`): structures in
`𝓕` with the same distribution have the same `θ`. -/
def IsIdentifiedOn {S D V : Type*} (law : S → D) (θ : S → V) (𝓕 : Set S) : Prop :=
  ∀ a ∈ 𝓕, ∀ b ∈ 𝓕, law a = law b → θ a = θ b

/-- Hansen, §2.32, p. 55: the expectation `μ = E[Y]` is identified on `{F : E|Y| < ∞}`: random
variables with the same law have the same mean. -/
theorem mean_identified :
    IsIdentifiedOn (fun Y : Ω → ℝ => P.map Y) (fun Y => ∫ ω, Y ω ∂P)
      {Y | Measurable Y ∧ Integrable Y P} := by
  intro Y hY Y' hY' hlaw
  have h1 : ∫ ω, Y ω ∂P = ∫ y, y ∂(P.map Y) := (integral_map hY.1.aemeasurable
    aestronglyMeasurable_id).symm
  have h2 : ∫ ω, Y' ω ∂P = ∫ y, y ∂(P.map Y') := (integral_map hY'.1.aemeasurable
    aestronglyMeasurable_id).symm
  simp only at hlaw
  change ∫ ω, Y ω ∂P = ∫ ω, Y' ω ∂P
  rw [h1, h2, hlaw]

/-- **Theorem 2.14** (Hansen, p. 55, identification of the conditional expectation): if
`E|Y| < ∞`, the CEF is identified almost everywhere: if `(Y, X)` on `(Ω, P)` and `(Y′, X′)` on
`(Ω′, P′)` have the same joint law, their CEFs `m` and `m′` agree almost everywhere for the law
of `X`. -/
theorem theorem_2_14 [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → E} {Y : Ω → ℝ} {X' : Ω' → E}
    {Y' : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X')
    (hY' : Measurable Y') (hYi : Integrable Y P)
    (hlaw : P.map (fun ω => (Y ω, X ω)) = P'.map (fun ω => (Y' ω, X' ω))) :
    ∀ᵐ x ∂P.map X, cefFn P X Y x = cefFn P' X' Y' x := by
  set m' := cefFn P' X' Y'
  have hm' : StronglyMeasurable m' := cefFn_stronglyMeasurable P' X' Y'
  have hXlaw : P.map X = P'.map X' := by
    have h1 : P.map X = (P.map fun ω => (Y ω, X ω)).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hY.prodMk hX)]; rfl
    have h2 : P'.map X' = (P'.map fun ω => (Y' ω, X' ω)).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hY'.prodMk hX')]; rfl
    rw [h1, h2, hlaw]
  have hYi' : Integrable Y' P' := by
    have h1 : Integrable (fun p : ℝ × E => p.1) (P.map fun ω => (Y ω, X ω)) :=
      (integrable_map_measure measurable_fst.aestronglyMeasurable
        (hY.prodMk hX).aemeasurable).mpr hYi
    rw [hlaw] at h1
    exact (integrable_map_measure measurable_fst.aestronglyMeasurable
      (hY'.prodMk hX').aemeasurable).mp h1
  -- `m′(X′)` is integrable, hence so is `m′(X)`
  have hm'i : Integrable m' (P.map X) := by
    rw [hXlaw]
    have h := integrable_condExp (μ := P') (m := mE.comap X') (f := Y')
    have hcm := cef_eq_cefFn_comp P' X' Y'
    unfold cef at hcm
    rw [hcm] at h
    exact (integrable_map_measure hm'.aestronglyMeasurable hX'.aemeasurable).mpr h
  have hm'X : Integrable (fun ω => m' (X ω)) P :=
    (integrable_map_measure hm'.aestronglyMeasurable hX.aemeasurable).mp hm'i
  refine theorem_2_13_unique hX hYi hm' hm'X fun A hA => ?_
  -- (2.57) for `m′` transfers through the joint law
  have hl : ∫ ω, (X ⁻¹' A).indicator Y ω ∂P = ∫ p, (Prod.snd ⁻¹' A).indicator Prod.fst p
      ∂(P.map fun ω => (Y ω, X ω)) := by
    rw [integral_map (hY.prodMk hX).aemeasurable
      ((measurable_fst.indicator (measurable_snd hA)).aestronglyMeasurable)]
    rfl
  have hl' : ∫ ω, (X' ⁻¹' A).indicator Y' ω ∂P' = ∫ p, (Prod.snd ⁻¹' A).indicator Prod.fst p
      ∂(P'.map fun ω => (Y' ω, X' ω)) := by
    rw [integral_map (hY'.prodMk hX').aemeasurable
      ((measurable_fst.indicator (measurable_snd hA)).aestronglyMeasurable)]
    rfl
  have hr : ∫ ω, (X ⁻¹' A).indicator (fun ω => m' (X ω)) ω ∂P = ∫ x, A.indicator m' x ∂P.map X := by
    rw [integral_map hX.aemeasurable (hm'.measurable.indicator hA).aestronglyMeasurable]
    rfl
  have hr' : ∫ ω, (X' ⁻¹' A).indicator (fun ω => m' (X' ω)) ω ∂P' =
      ∫ x, A.indicator m' x ∂P'.map X' := by
    rw [integral_map hX'.aemeasurable (hm'.measurable.indicator hA).aestronglyMeasurable]
    rfl
  rw [hl, hlaw, ← hl', theorem_2_13_exists hX' hYi' hA, hr', ← hXlaw, ← hr]

/-- Hansen, §2.32, p. 55: the distribution function `F(u) = P[Y ≤ u]`. -/
noncomputable def cdfY (P : Measure Ω) (Y : Ω → ℝ) (u : ℝ) : ℝ :=
  P.real {ω | Y ω ≤ u}

/-- Hansen, §2.32, p. 55: the censored variable `Y* = min(Y, τ)` (top-coding at `τ`). -/
def censor (τ : ℝ) (Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => min (Y ω) τ

/-- Hansen, §2.32, p. 55: the censored distribution `F*(u) = F(u)` for `u < τ` and `F*(u) = 1`
for `u ≥ τ` (corrected: the text writes `u ≤ τ` in the first case). -/
theorem censored_cdf [IsProbabilityMeasure P] (τ : ℝ) (Y : Ω → ℝ) (u : ℝ) :
    cdfY P (censor τ Y) u = if u < τ then cdfY P Y u else 1 := by
  unfold cdfY censor
  split_ifs with hu
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, min_le_iff]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (not_le.mpr hu)
    · exact Or.inl
  · have : {ω | min (Y ω) τ ≤ u} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (min_le_right _ _).trans (not_lt.mp hu)
    rw [this]
    simp

/-- Hansen, §2.32, p. 55: the printed `F*(u) = F(u)` "for `u ≤ τ`" is false at `u = τ`: for
`Y = τ + 1`, `F*(τ) = 1` while `F(τ) = 0`. -/
theorem censored_cdf_printed_false [IsProbabilityMeasure P] (τ : ℝ) :
    cdfY P (censor τ (fun _ => τ + 1)) τ ≠ cdfY P (fun _ => τ + 1) τ := by
  rw [censored_cdf]
  simp only [lt_irrefl, ↓reduceIte]
  unfold cdfY
  have : {ω : Ω | τ + 1 ≤ τ} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith
  rw [this]
  simp

/-- Hansen, §2.32, p. 56: the mean is not identified from the censored distribution: if
`P[Y > τ] > 0`, then `Y′ = Y + 1{Y > τ}` has the same censored variable `min(Y′, τ) = min(Y, τ)`
but a different mean, `E[Y′] = E[Y] + P[Y > τ]`. -/
theorem censored_mean_not_identified [IsProbabilityMeasure P] {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY : Integrable Y P) (τ : ℝ) (hpos : 0 < P.real {ω | τ < Y ω}) :
    censor τ (fun ω => Y ω + {ω | τ < Y ω}.indicator (fun _ => (1 : ℝ)) ω) = censor τ Y ∧
      ∫ ω, (Y ω + {ω | τ < Y ω}.indicator (fun _ => (1 : ℝ)) ω) ∂P ≠ ∫ ω, Y ω ∂P := by
  have hs : MeasurableSet {ω | τ < Y ω} := measurableSet_lt measurable_const hYm
  refine ⟨?_, ?_⟩
  · funext ω
    unfold censor
    change min (Y ω + {ω | τ < Y ω}.indicator (fun _ => (1 : ℝ)) ω) τ = min (Y ω) τ
    by_cases h : τ < Y ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ < Y ω} from h), min_eq_right (by linarith),
        min_eq_right h.le]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ < Y ω} from h), add_zero]
  · have hI : ∫ ω, {ω | τ < Y ω}.indicator (fun _ => (1 : ℝ)) ω ∂P =
        P.real {ω | τ < Y ω} := by
      rw [integral_indicator hs, setIntegral_const]
      simp
    rw [integral_add hY ((integrable_const (1 : ℝ)).indicator hs), hI]
    intro h
    linarith

/-- Hansen, §2.32, p. 56: without censoring (`P[Y > τ] = 0`; the text writes `P[Y ≥ τ] = 0`)
the mean is that of the censored variable. -/
theorem censored_mean_no_censoring [IsProbabilityMeasure P] {Y : Ω → ℝ} (τ : ℝ)
    (h0 : ∀ᵐ ω ∂P, Y ω ≤ τ) : ∫ ω, censor τ Y ω ∂P = ∫ ω, Y ω ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω hω
  exact min_eq_left hω

/-- Hansen, §2.32, p. 56: the `α`-quantile `q_α = inf{u : F(u) ≥ α}`. -/
noncomputable def quantileY (P : Measure Ω) (Y : Ω → ℝ) (α : ℝ) : ℝ :=
  sInf {u | α ≤ cdfY P Y u}

/-- Hansen, §2.32, p. 56: the quantiles `q_α` of `F` with `α ≤ P[Y ≤ τ]` are identified from the
censored distribution: `q_α(F*) = q_α(F)` (nonparametric identification). -/
theorem censored_quantile_identified [IsProbabilityMeasure P] {Y : Ω → ℝ} (τ : ℝ) {α : ℝ}
    (hα : α ≤ cdfY P Y τ) :
    quantileY P (censor τ Y) α = quantileY P Y α := by
  unfold quantileY
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, censored_cdf]
  split_ifs with hu
  · rfl
  · have hτu : τ ≤ u := not_lt.mp hu
    have hmono : cdfY P Y τ ≤ cdfY P Y u := by
      unfold cdfY
      exact measureReal_mono (fun ω (h : Y ω ≤ τ) => (show Y ω ≤ u from h.trans hτu))
    have hle1 : cdfY P Y τ ≤ 1 := by
      unfold cdfY
      exact measureReal_le_one
    constructor
    · intro _; linarith
    · intro _; linarith

end Hansen.ConditionalExpectation
