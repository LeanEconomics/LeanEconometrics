/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.PiSystem

/-!
# Conditional expectations and independent information

Shared infrastructure (Foundations F3) for the random-sample conditioning steps of Hayashi,
*Econometrics* (2000), (1.1.15), p. 12, Review Question 1.1.2, p. 13, Analytical Exercise 4.3(b),
p. 311, Analytical Exercise 5.1(c), and Hansen, *Econometrics* (2022), (4.4), p. 100, and the
derivation of (4.8), p. 102.

Mathlib provides `condExp_indep_eq`: `E[f | m₂] = E[f]` when `f` is measurable for a σ-algebra
independent of `m₂`. The books need the conditional version:

* **adding independent information does not change a conditional expectation**: if `f` is
  measurable for `m_f` and `m_f ∨ m₁` is independent of `m₂`, then
  `E[f | m₁ ∨ m₂] = E[f | m₁]` almost surely (`cei_condExp_sup_indep_eq`), for `f` with values in
  any Banach space (scalars, vectors, matrices with a complete norm). The proof checks the
  defining set integrals on the π-system `{a ∩ b : a ∈ m₁, b ∈ m₂}`, where they factor by
  independence (`cei_setIntegral_inter`), and extends to `m₁ ∨ m₂` by Dynkin's π-λ theorem;
* **random samples**: for independent observations `Dᵢ` and conditioning variables
  `Xᵢ = φᵢ(Dᵢ)`, any integrable function `h` of `Dᵢ` has
  `E[h | X₁, …, Xₙ] = E[h | Xᵢ]` (`cei_condExp_sample`; with further independent information,
  `cei_condExp_sample_sup`), and for `i ≠ j` and functions `U` of `Dᵢ`, `V` of `Dⱼ`,
  `E[UV | X₁, …, Xₙ] = E[U | Xᵢ] E[V | Xⱼ]` (`cei_condExp_mul_sample`, Hayashi's RQ 1.1.2);
* the error moments of a random sample (`cei_sample_errors`): if `E[εᵢ | Xᵢ] = 0` then
  `E[εᵢ | X] = 0`, `E[εᵢεⱼ | X] = 0` for `i ≠ j` and `E[εᵢ² | X] = E[εᵢ² | Xᵢ]`, so the
  conditional second-moment matrix is diagonal; and the vector form (`cei_sample_errors_vec`)
  for errors `εᵢₘ`, `m` an equation index: `E[εᵢₘ εⱼₕ | X] = 0` for `i ≠ j` and
  `E[εᵢₘ εᵢₕ | X] = E[εᵢₘ εᵢₕ | Xᵢ]`;
* non-vacuity: coordinates of a product probability measure are an independent family
  (`cei_instance`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter

/-- The intersections `a ∩ b`, `a ∈ m₁`, `b ∈ m₂`, form a π-system. -/
theorem cei_isPiSystem_inter {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem {s | ∃ a b, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] b ∧ s = a ∩ b} := by
  rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ _
  exact ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', Set.inter_inter_inter_comm a b a' b'⟩

/-- The intersections `a ∩ b`, `a ∈ m₁`, `b ∈ m₂`, generate `m₁ ∨ m₂`. -/
theorem cei_sup_eq_generateFrom {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s | ∃ a b, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] b ∧ s = a ∩ b} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · intro a ha
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨a, Set.univ, ha, @MeasurableSet.univ Ω m₂, (Set.inter_univ a).symm⟩
  · intro b hb
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, b, @MeasurableSet.univ Ω m₁, hb, (Set.univ_inter b).symm⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact (le_sup_left (a := m₁) (b := m₂) a ha).inter (le_sup_right (a := m₁) (b := m₂) b hb)

/-- The factorisation behind the conditional independence lemma: if `m_f ∨ m₁` is independent
of `m₂` and `k` is `m_f ∨ m₁`-measurable and integrable, then for `a ∈ m₁`, `b ∈ m₂`,
`∫_{a ∩ b} k = P(b) ∫_a k`. -/
theorem cei_setIntegral_inter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mf m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmf : mf ≤ mΩ) (hle₁ : m₁ ≤ mΩ) (hle₂ : m₂ ≤ mΩ) (hindp : Indep (mf ⊔ m₁) m₂ μ)
    {k : Ω → E} (hk : StronglyMeasurable[mf ⊔ m₁] k) (hki : Integrable k μ)
    {a b : Set Ω} (ha : MeasurableSet[m₁] a) (hb : MeasurableSet[m₂] b) :
    ∫ x in a ∩ b, k x ∂μ = μ.real b • ∫ x in a, k x ∂μ := by
  have ha' : MeasurableSet a := hle₁ a ha
  have hsm : StronglyMeasurable[mf ⊔ m₁] (a.indicator k) :=
    hk.indicator (le_sup_right (a := mf) (b := m₁) a ha)
  have hce := condExp_indep_eq (sup_le hmf hle₁) hle₂ hsm hindp
  rw [Set.inter_comm, ← setIntegral_indicator ha',
    ← setIntegral_condExp hle₂ (hki.indicator ha') hb,
    integral_congr_ae (ae_restrict_of_ae hce), setIntegral_const, integral_indicator ha']

/-- **Conditional independence lemma** (used in Hayashi, (1.1.15), p. 12, RQ 1.1.2, Analytical
Exercises 4.3(b) and 5.1(c); Hansen, (4.4), p. 100, and (4.8), p. 102). If `f` is integrable and
`m_f`-measurable and `m_f ∨ m₁` is independent of `m₂`, then conditioning on the additional
information `m₂` does not change the conditional expectation:
`E[f | m₁ ∨ m₂] = E[f | m₁]` almost surely. -/
theorem cei_condExp_sup_indep_eq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mf m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmf : mf ≤ mΩ) (hle₁ : m₁ ≤ mΩ) (hle₂ : m₂ ≤ mΩ) {f : Ω → E}
    (hf : StronglyMeasurable[mf] f) (hfi : Integrable f μ) (hindp : Indep (mf ⊔ m₁) m₂ μ) :
    μ[f | m₁ ⊔ m₂] =ᵐ[μ] μ[f | m₁] := by
  have hle : m₁ ⊔ m₂ ≤ mΩ := sup_le hle₁ hle₂
  have hgi : Integrable (μ[f | m₁]) μ := integrable_condExp
  have hgsm : StronglyMeasurable[m₁] (μ[f | m₁]) := stronglyMeasurable_condExp
  have hkey : ∀ s, MeasurableSet[m₁ ⊔ m₂] s →
      ∫ x in s, (μ[f | m₁]) x ∂μ = ∫ x in s, f x ∂μ := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (m := m₁ ⊔ m₂)
      (C := fun s _ => ∫ x in s, (μ[f | m₁]) x ∂μ = ∫ x in s, f x ∂μ)
      (cei_sup_eq_generateFrom m₁ m₂) (cei_isPiSystem_inter m₁ m₂) ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      rw [cei_setIntegral_inter hmf hle₁ hle₂ hindp (hgsm.mono le_sup_right) hgi ha hb,
        cei_setIntegral_inter hmf hle₁ hle₂ hindp (hf.mono le_sup_left) hfi ha hb,
        setIntegral_condExp hle₁ hfi ha]
    · intro t htm iht
      rw [setIntegral_compl (hle t htm) hgi, setIntegral_compl (hle t htm) hfi, iht,
        integral_condExp hle₁]
    · intro u hd hum ihu
      rw [integral_iUnion (fun i => hle _ (hum i)) hd hgi.integrableOn,
        integral_iUnion (fun i => hle _ (hum i)) hd hfi.integrableOn]
      exact tsum_congr ihu
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hgi.integrableOn)
    (fun s hs _ => hkey s hs)
    ((hgsm.mono (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable (μ := μ))).symm

/-- Random samples with further independent information: let the observations `Dₖ` be
independent, and the conditioning variables `Xₖ` functions of `Dₖ` (`σ(Xₖ) ≤ σ(Dₖ)`). For a
σ-algebra `m₂` generated by the other observations (`m₂ ≤ ⋁_{k ≠ i} σ(Dₖ)`) and an integrable
function `h` of `Dᵢ`, `E[h | σ(Xᵢ) ∨ m₂] = E[h | Xᵢ]`. -/
theorem cei_condExp_sample_sup {Ω E ι β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ι → Ω → γ}
    {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) (i : ι)
    (hm₂ : m₂ ≤ ⨆ (k) (_ : k ≠ i), mγ.comap (D k)) {h : Ω → E}
    (hh : StronglyMeasurable[mγ.comap (D i)] h) (hhi : Integrable h μ) :
    μ[h | mβ.comap (X i) ⊔ m₂] =ᵐ[μ] μ[h | mβ.comap (X i)] := by
  have hle : ∀ k, mγ.comap (D k) ≤ mΩ := fun k => (hD k).comap_le
  have hii : iIndep (fun k => mγ.comap (D k)) μ := (iIndepFun_iff_iIndep _ D μ).1 hind
  have h0 := indep_iSup_of_disjoint hle hii (S := {i}) (T := {i}ᶜ) disjoint_compl_right
  have hL : mγ.comap (D i) ⊔ mβ.comap (X i) ≤ ⨆ k ∈ ({i} : Set ι), mγ.comap (D k) :=
    (sup_le le_rfl (hXD i)).trans (le_iSup₂_of_le i (Set.mem_singleton i) le_rfl)
  have hR : m₂ ≤ ⨆ k ∈ ({i}ᶜ : Set ι), mγ.comap (D k) :=
    hm₂.trans (iSup₂_le fun k hk => le_iSup₂_of_le k (Set.mem_compl_singleton_iff.2 hk) le_rfl)
  exact cei_condExp_sup_indep_eq (hle i) ((hXD i).trans (hle i))
    (hm₂.trans (iSup₂_le fun k _ => hle k)) hh hhi
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left h0 hL) hR)

/-- Hayashi, (1.1.15), p. 12, first two lines, and Hansen, (4.4), p. 100, first equality: for
independent observations `Dₖ` with conditioning variables `Xₖ` functions of `Dₖ`, any integrable
function `h` of `Dᵢ` has `E[h | X₁, …, Xₙ] = E[h | Xᵢ]` almost surely (with `h = Yᵢ`,
`E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ]`; with `h = εᵢ²`, `E[εᵢ² | X] = E[εᵢ² | Xᵢ]`). `h` may be
vector- or matrix-valued. -/
theorem cei_condExp_sample {Ω E ι β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ι → Ω → γ}
    {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) (i : ι) {h : Ω → E}
    (hh : StronglyMeasurable[mγ.comap (D i)] h) (hhi : Integrable h μ) :
    μ[h | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[h | mβ.comap (X i)] := by
  rw [iSup_split_single (fun k => mβ.comap (X k)) i]
  exact cei_condExp_sample_sup hD hind hXD i (iSup₂_mono fun k _ => hXD k) hh hhi

/-- Integrable functions of two different observations of an independent sample are
independent, so their product is integrable. -/
theorem cei_integrable_mul_sample {Ω ι γ : Type*} {mγ : MeasurableSpace γ}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Ω → γ} (hind : iIndepFun D μ)
    {i j : ι} (hij : i ≠ j) {U V : Ω → ℝ} (hU : Measurable[mγ.comap (D i)] U)
    (hV : Measurable[mγ.comap (D j)] V) (hUi : Integrable U μ) (hVi : Integrable V μ) :
    IndepFun U V μ ∧ Integrable (U * V) μ := by
  have hDij := (IndepFun_iff_Indep (D i) (D j) μ).1 (hind.indepFun hij)
  have hUV : IndepFun U V μ := (IndepFun_iff_Indep U V μ).2
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right hDij hV.comap_le) hU.comap_le)
  exact ⟨hUV, hUV.integrable_mul hUi hVi⟩

/-- **Hayashi, Review Question 1.1.2** (p. 13): the last equality of (1.1.15), and Hansen's
factorisation on p. 102. For independent observations `Dₖ` with conditioning variables `Xₖ`
functions of `Dₖ`, `i ≠ j`, and integrable functions `U` of `Dᵢ` and `V` of `Dⱼ`:
`E[UV | X₁, …, Xₙ] = E[U | Xᵢ] E[V | Xⱼ]` almost surely. The proof is the book's hint:
`E[UV | X] = E[V E(U | X, Dⱼ) | X]` and `E(U | X, Dⱼ) = E(U | Xᵢ)`. -/
theorem cei_condExp_mul_sample {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {i j : ι} (hij : i ≠ j) {U V : Ω → ℝ}
    (hU : StronglyMeasurable[mγ.comap (D i)] U) (hV : StronglyMeasurable[mγ.comap (D j)] V)
    (hUi : Integrable U μ) (hVi : Integrable V μ) :
    μ[U * V | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[U | mβ.comap (X i)] * μ[V | mβ.comap (X j)] := by
  have hle : ∀ k, mγ.comap (D k) ≤ mΩ := fun k => (hD k).comap_le
  have hX : (⨆ k, mβ.comap (X k)) ≤ mΩ := iSup_le fun k => (hXD k).trans (hle k)
  have hG : (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j) ≤ mΩ := sup_le hX (hle j)
  have hVU : Integrable (V * U) μ :=
    (cei_integrable_mul_sample hind hij.symm hV.measurable hU.measurable hVi hUi).2
  -- Step 1: `E[U | X, Dⱼ] = E[U | Xᵢ]`.
  have e : (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j) =
      mβ.comap (X i) ⊔ ((⨆ (k) (_ : k ≠ i), mβ.comap (X k)) ⊔ mγ.comap (D j)) := by
    rw [iSup_split_single (fun k => mβ.comap (X k)) i, sup_assoc]
  have h1 : μ[U | (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)] =ᵐ[μ] μ[U | mβ.comap (X i)] := by
    rw [e]
    exact cei_condExp_sample_sup hD hind hXD i
      (sup_le (iSup₂_mono fun k _ => hXD k) (le_iSup₂_of_le j hij.symm le_rfl)) hU hUi
  -- Step 2: pull `V` out of `E[VU | X, Dⱼ]`.
  have h2 : μ[V * U | (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)] =ᵐ[μ]
      V * μ[U | mβ.comap (X i)] :=
    (condExp_mul_of_stronglyMeasurable_left
      (hV.mono (le_sup_right : mγ.comap (D j) ≤ (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)))
      hVU hUi).trans
      (EventuallyEq.rfl.mul h1)
  -- Step 3: the tower property and a second pull-out.
  have hgX : StronglyMeasurable[⨆ k, mβ.comap (X k)] (μ[U | mβ.comap (X i)]) :=
    stronglyMeasurable_condExp.mono (le_iSup (fun k => mβ.comap (X k)) i)
  have hgD : Measurable[mγ.comap (D i)] (μ[U | mβ.comap (X i)]) :=
    (stronglyMeasurable_condExp.mono (hXD i)).measurable
  have hgV : Integrable (μ[U | mβ.comap (X i)] * V) μ :=
    (cei_integrable_mul_sample hind hij hgD hV.measurable integrable_condExp hVi).2
  have h3 : μ[μ[U | mβ.comap (X i)] * V | ⨆ k, mβ.comap (X k)] =ᵐ[μ]
      μ[U | mβ.comap (X i)] * μ[V | ⨆ k, mβ.comap (X k)] :=
    condExp_mul_of_stronglyMeasurable_left hgX hgV hVi
  have h4 := cei_condExp_sample hD hind hXD j hV hVi
  rw [mul_comm U V]
  refine (condExp_condExp_of_le le_sup_left hG).symm.trans ?_
  refine (condExp_congr_ae h2).trans ?_
  rw [mul_comm V]
  exact h3.trans (EventuallyEq.rfl.mul h4)

/-- Hayashi, (1.1.15)–(1.1.17), p. 12, and Hansen, (4.8), p. 102: the error moments of a random
sample. For independent observations `Dₖ`, conditioning variables `Xₖ` functions of `Dₖ`, and
errors `εₖ` functions of `Dₖ` with `E[εₖ | Xₖ] = 0` and `εₖ²` integrable:
`E[εᵢ | X] = 0`, `E[εᵢεⱼ | X] = 0` for `i ≠ j`, and `E[εᵢ² | X] = E[εᵢ² | Xᵢ]` (`= σ²(Xᵢ)`),
so `E[εε' | X] = diag(E[εᵢ² | Xᵢ])`. -/
theorem cei_sample_errors {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {ε : ι → Ω → ℝ}
    (hε : ∀ k, StronglyMeasurable[mγ.comap (D k)] (ε k)) (hεi : ∀ k, Integrable (ε k) μ)
    (hε2 : ∀ k, Integrable (ε k * ε k) μ) (hmean : ∀ k, μ[ε k | mβ.comap (X k)] =ᵐ[μ] 0) :
    (∀ i, μ[ε i | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i j, i ≠ j → μ[ε i * ε j | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i, μ[ε i * ε i | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[ε i * ε i | mβ.comap (X i)]) := by
  refine ⟨fun i => (cei_condExp_sample hD hind hXD i (hε i) (hεi i)).trans (hmean i),
    fun i j hij => ?_, fun i => cei_condExp_sample hD hind hXD i ((hε i).mul (hε i)) (hε2 i)⟩
  refine (cei_condExp_mul_sample hD hind hXD hij (hε i) (hε j) (hεi i) (hεi j)).trans ?_
  filter_upwards [hmean i] with ω hω
  simp [Pi.mul_apply, hω]

/-- The vector form of `cei_sample_errors` (Hayashi, Analytical Exercise 4.3(b), p. 311, and
Analytical Exercise 5.1(c)): errors `εₖₘ`, `m` an equation or period index, functions of the
observation `Dₖ`, with `E[εₖₘ | Xₖ] = 0` and `εₖₘεₖₕ` integrable. Then `E[εᵢₘ | X] = 0`,
`E[εᵢₘεⱼₕ | X] = 0` for `i ≠ j`, and `E[εᵢₘεᵢₕ | X] = E[εᵢₘεᵢₕ | Xᵢ]`. -/
theorem cei_sample_errors_vec {Ω ι κ β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {ε : ι → κ → Ω → ℝ}
    (hε : ∀ k m, StronglyMeasurable[mγ.comap (D k)] (ε k m))
    (hεi : ∀ k m, Integrable (ε k m) μ) (hε2 : ∀ k m h, Integrable (ε k m * ε k h) μ)
    (hmean : ∀ k m, μ[ε k m | mβ.comap (X k)] =ᵐ[μ] 0) :
    (∀ i m, μ[ε i m | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i j m h, i ≠ j → μ[ε i m * ε j h | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i m h, μ[ε i m * ε i h | ⨆ k, mβ.comap (X k)] =ᵐ[μ]
        μ[ε i m * ε i h | mβ.comap (X i)]) := by
  refine ⟨fun i m => (cei_condExp_sample hD hind hXD i (hε i m) (hεi i m)).trans (hmean i m),
    fun i j m h hij => ?_,
    fun i m h => cei_condExp_sample hD hind hXD i ((hε i m).mul (hε i h)) (hε2 i m h)⟩
  refine (cei_condExp_mul_sample hD hind hXD hij (hε i m) (hε j h) (hεi i m)
    (hεi j h)).trans ?_
  filter_upwards [hmean i m] with ω hω
  simp [Pi.mul_apply, hω]

/-- Non-vacuity of the random-sample hypotheses: under a product probability measure the
coordinates `Dₖ(ω) = ωₖ` are measurable and independent, and any measurable `Xₖ = φ(Dₖ)` has
`σ(Xₖ) ≤ σ(Dₖ)`. -/
theorem cei_instance {ι β γ : Type*} [Fintype ι] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] (ν : Measure γ) [IsProbabilityMeasure ν] {φ : γ → β}
    (hφ : Measurable φ) :
    (∀ k, Measurable fun ω : ι → γ => ω k) ∧
      iIndepFun (fun k (ω : ι → γ) => ω k) (Measure.pi fun _ => ν) ∧
      ∀ k, mβ.comap (fun ω : ι → γ => φ (ω k)) ≤ mγ.comap (fun ω : ι → γ => ω k) :=
  ⟨fun k => measurable_pi_apply k,
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id),
    fun _ => (hφ.comp (Measurable.of_comap_le le_rfl)).comap_le⟩

end Econometrics.SamplingDistributions
