/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Modes
import StructuralEstimation.GMProbability
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Continuous mapping theorems (Hansen §6.5, p. 158; Hayashi §2.1, p. 92)

* `theorem_6_6` (= Hayashi Lemma 2.3(a), `lemma_2_3_a`): if `Zₙ →p c` and `g` is continuous at
  `c` then `g(Zₙ) →p g(c)`; only continuity at the point is assumed. This is Miao's
  `gm_tendstoInMeasure_comp` (StructuralEstimation), restated.
* Hayashi's arithmetic consequences (p. 92): sums, products, quotients
  (`cmt_plim_add`, `cmt_plim_mul`, `cmt_plim_div`).
* Random matrices converge in probability element by element (`PlimMat`); the continuous mapping
  theorem for matrices (`cmt_plimMat_comp`), products (`cmt_plimMat_mul`, `cmt_plimMat_mulVec`) and
  the
  inverse at an invertible limit (`cmt_continuousAt_matrix_inv`, `cmt_plimMat_inv`: Hayashi p. 92,
  "`Yₙ⁻¹ →p Γ⁻¹` provided `Γ` is invertible").
* `theorem_6_7`: Hansen's continuous mapping theorem in distribution, for a measurable `g` whose
  set of discontinuity points `D_g` has `P[Z ∈ D_g] = 0` (portmanteau: `closure(g⁻¹F) ⊆
  g⁻¹F ∪ D_g` for closed `F`); `lemma_2_3_b`: Hayashi Lemma 2.3(b) (continuous `g`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Theorem 6.6** (Hansen, p. 158), the continuous mapping theorem: if `Zₙ →p c` and `g` is
continuous at `c` then `g(Zₙ) →p g(c)` (proved as Miao's `gm_tendstoInMeasure_comp`). -/
theorem theorem_6_6 {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → E} {c : E} (hZ : TendstoInMeasure P Z atTop (fun _ => c)) {g : E → F}
    (hg : ContinuousAt g c) :
    TendstoInMeasure P (fun n ω => g (Z n ω)) atTop (fun _ => g c) :=
  Miao.StructuralEstimation.gm_tendstoInMeasure_comp hZ hg

/-- Hayashi, **Lemma 2.3 (a)** (p. 92): `zₙ →p α` and `a(·)` continuous give
`a(zₙ) →p a(α)`, i.e. `plim a(zₙ) = a(plim zₙ)` (continuity at `α` suffices). -/
theorem lemma_2_3_a {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → E} {α : E} (hZ : TendstoInMeasure P Z atTop (fun _ => α)) {a : E → F}
    (ha : Continuous a) :
    TendstoInMeasure P (fun n ω => a (Z n ω)) atTop (fun _ => a α) :=
  theorem_6_6 hZ ha.continuousAt

/-- Joint convergence in probability of a pair to a constant (Miao's `gm_tendstoInMeasure_prod`,
restated). -/
theorem cmt_plim_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {β : E} {γ : F}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => (X n ω, Y n ω)) atTop (fun _ => (β, γ)) :=
  Miao.StructuralEstimation.gm_tendstoInMeasure_prod hX hY

/-- Hansen, Theorem 6.6 (p. 158) for a pair: if `Xₙ →p β`, `Yₙ →p γ` and `g` is continuous at
`(β, γ)` then `g(Xₙ, Yₙ) →p g(β, γ)`. -/
theorem theorem_6_6_pair {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    [PseudoMetricSpace G] {P : Measure Ω} {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {β : E} {γ : F}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ))
    {g : E × F → G} (hg : ContinuousAt g (β, γ)) :
    TendstoInMeasure P (fun n ω => g (X n ω, Y n ω)) atTop (fun _ => g (β, γ)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have hU : g ⁻¹' Metric.ball (g (β, γ)) ε ∈ 𝓝 β ×ˢ 𝓝 γ := by
    rw [← nhds_prod_eq]
    exact hg (Metric.ball_mem_nhds _ hε)
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 hU
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.1 ht₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.1 ht₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | δ₁ ≤ dist (X n ω) β} + P {ω | δ₂ ≤ dist (Y n ω) γ})
    (by simpa using (hX δ₁ hδ₁).add (hY δ₂ hδ₂)) (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
  have hmem : (X n ω, Y n ω) ∈ t₁ ×ˢ t₂ :=
    ⟨hb₁ (Metric.mem_ball.2 hn.1), hb₂ (Metric.mem_ball.2 hn.2)⟩
  have := Metric.mem_ball.1 (hsub hmem)
  exact absurd (show ε ≤ dist (g (X n ω, Y n ω)) (g (β, γ)) from hω) (not_le.2 this)

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ` give
`xₙ + yₙ →p β + γ`. -/
theorem cmt_plim_add {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω} {X Y : ℕ → Ω → E}
    {β γ : E} (hX : TendstoInMeasure P X atTop (fun _ => β))
    (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun _ => β + γ) :=
  have h := theorem_6_6_pair (g := fun p : E × E => p.1 + p.2) hX hY
    (continuous_fst.add continuous_snd).continuousAt
  h

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ` give `xₙyₙ →p βγ`
(real scalars). -/
theorem cmt_plim_mul {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {β γ : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ)) :
    TendstoInMeasure P (fun n ω => X n ω * Y n ω) atTop (fun _ => β * γ) :=
  have h := theorem_6_6_pair (g := fun p : ℝ × ℝ => p.1 * p.2) hX hY
    (continuous_fst.mul continuous_snd).continuousAt
  h

/-- Hayashi, p. 92 (consequence of Lemma 2.3(a)): `xₙ →p β`, `yₙ →p γ`, `γ ≠ 0` give
`xₙ/yₙ →p β/γ`. -/
theorem cmt_plim_div {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {β γ : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => β)) (hY : TendstoInMeasure P Y atTop (fun _ => γ))
    (hγ : γ ≠ 0) :
    TendstoInMeasure P (fun n ω => X n ω / Y n ω) atTop (fun _ => β / γ) :=
  have h := theorem_6_6_pair (g := fun p : ℝ × ℝ => p.1 / p.2) hX hY
    (continuousAt_fst.div continuousAt_snd hγ)
  h

/-- Hayashi, p. 89: a sequence of random matrices converges in probability to a constant
matrix if every element does. -/
def PlimMat {ι κ : Type*} (P : Measure Ω) (A : ℕ → Ω → Matrix ι κ ℝ) (A₀ : Matrix ι κ ℝ) :
    Prop :=
  ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun _ => A₀ i j)

/-- `PlimMat` is convergence in probability in the product metric of `ι → κ → ℝ`. -/
theorem cmt_plimMat_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} :
    PlimMat P A A₀ ↔ TendstoInMeasure P (fun n ω => (Matrix.of.symm (A n ω) : ι → κ → ℝ))
      atTop (fun _ => Matrix.of.symm A₀) :=
  (modes_tendstoInMeasure_matrix_iff (A' := fun _ => A₀)).symm

/-- Hayashi, Lemma 2.3(a) for random matrices (p. 92): if `Aₙ →p A₀` and `g` is continuous at
`A₀` then `g(Aₙ) →p g(A₀)`. -/
theorem cmt_plimMat_comp {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    {P : Measure Ω} {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    {g : Matrix ι κ ℝ → Matrix ι' κ' ℝ} (hg : ContinuousAt g A₀) :
    PlimMat P (fun n ω => g (A n ω)) (g A₀) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite κ'
  rw [cmt_plimMat_iff] at hA ⊢
  exact theorem_6_6 (g := fun v : ι → κ → ℝ => Matrix.of.symm (g (Matrix.of v))) hA hg

/-- Hayashi, Lemma 2.3(a) for two random matrices jointly (p. 92): if `Aₙ →p A₀`, `Bₙ →p B₀`
and `g` is continuous at `(A₀, B₀)` then `g(Aₙ, Bₙ) →p g(A₀, B₀)`. -/
theorem cmt_plimMat_comp₂ {ι κ ι' κ' ι'' κ'' : Type*} [Finite ι] [Finite κ] [Finite ι']
    [Finite κ'] [Finite ι''] [Finite κ''] {P : Measure Ω} {A : ℕ → Ω → Matrix ι κ ℝ}
    {A₀ : Matrix ι κ ℝ} {B : ℕ → Ω → Matrix ι' κ' ℝ} {B₀ : Matrix ι' κ' ℝ}
    (hA : PlimMat P A A₀) (hB : PlimMat P B B₀)
    {g : Matrix ι κ ℝ × Matrix ι' κ' ℝ → Matrix ι'' κ'' ℝ} (hg : ContinuousAt g (A₀, B₀)) :
    PlimMat P (fun n ω => g (A n ω, B n ω)) (g (A₀, B₀)) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite κ'
  have := Fintype.ofFinite ι''
  have := Fintype.ofFinite κ''
  have hA' : TendstoInMeasure P (fun n ω => (Matrix.of.symm (A n ω) : ι → κ → ℝ)) atTop
      (fun _ => Matrix.of.symm A₀) := cmt_plimMat_iff.1 hA
  have hB' : TendstoInMeasure P (fun n ω => (Matrix.of.symm (B n ω) : ι' → κ' → ℝ)) atTop
      (fun _ => Matrix.of.symm B₀) := cmt_plimMat_iff.1 hB
  have hg' : ContinuousAt (fun p : (ι → κ → ℝ) × (ι' → κ' → ℝ) =>
      (Matrix.of.symm (g (Matrix.of p.1, Matrix.of p.2)) : ι'' → κ'' → ℝ))
      (Matrix.of.symm A₀, Matrix.of.symm B₀) := hg
  exact cmt_plimMat_iff.2 (theorem_6_6_pair hA' hB' hg')

/-- Hayashi, p. 92 (Lemma 2.3(a)): `Aₙ →p A`, `Bₙ →p B` give `AₙBₙ →p AB`. -/
theorem cmt_plimMat_mul {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} {B : ℕ → Ω → Matrix κ μ ℝ}
    {B₀ : Matrix κ μ ℝ} (hA : PlimMat P A A₀) (hB : PlimMat P B B₀) :
    PlimMat P (fun n ω => A n ω * B n ω) (A₀ * B₀) := by
  have h := cmt_plimMat_comp₂ hA hB (g := fun p => p.1 * p.2)
    (continuous_fst.matrix_mul continuous_snd).continuousAt
  exact h

/-- Hayashi, p. 92 (Lemma 2.3(a)): `Aₙ →p A`, `xₙ →p x` give `Aₙxₙ →p Ax` (the vectors as
one-column matrices). -/
theorem cmt_plimMat_mulVec {ι κ : Type*} [Finite ι] [Fintype κ] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} {x : ℕ → Ω → Matrix κ Unit ℝ}
    {x₀ : Matrix κ Unit ℝ} (hA : PlimMat P A A₀) (hx : PlimMat P x x₀) :
    PlimMat P (fun n ω => A n ω * x n ω) (A₀ * x₀) :=
  cmt_plimMat_mul hA hx

/-- Matrix inversion is continuous at an invertible matrix (`A⁻¹ = (det A)⁻¹ adj A`), for any
finite index type (the `Fin k` case is Miao's `gm_continuousAt_inv`). -/
theorem cmt_continuousAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : N.det ≠ 0) :
    ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) N := by
  have h : (fun A : Matrix ι ι ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuousAt_inv₀ hN).comp (continuous_id.matrix_det).continuousAt).smul
    (continuous_id.matrix_adjugate).continuousAt

/-- Hayashi, p. 92: `Yₙ →p Γ` with `Γ` invertible gives `Yₙ⁻¹ →p Γ⁻¹` (the plim of the
inverses is the inverse of the plim; used for `S_xx⁻¹` and `Q̂_XX⁻¹`). -/
theorem cmt_plimMat_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {Y : ℕ → Ω → Matrix ι ι ℝ} {Γ : Matrix ι ι ℝ} (hY : PlimMat P Y Γ) (hΓ : Γ.det ≠ 0) :
    PlimMat P (fun n ω => (Y n ω)⁻¹) Γ⁻¹ :=
  cmt_plimMat_comp hY (cmt_continuousAt_matrix_inv hΓ)

/-- Hayashi, **Lemma 2.3 (b)** (p. 92): `zₙ →d z` and `a(·)` continuous give `a(zₙ) →d a(z)`
(Mathlib `TendstoInDistribution.continuous_comp`). -/
theorem lemma_2_3_b {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    {a : E → F} (ha : Continuous a) :
    TendstoInDistribution (fun n ω => a (Z n ω)) atTop (fun ω => a (Z' ω)) (fun _ => P) P' :=
  h.continuous_comp ha

/-- A point of the closure of `g⁻¹F` (`F` closed) at which `g` is continuous lies in `g⁻¹F`. -/
theorem cmt_closure_preimage_subset {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : E → F} {S : Set F} (hS : IsClosed S) :
    closure (g ⁻¹' S) ⊆ g ⁻¹' S ∪ {x | ¬ContinuousAt g x} := by
  intro x hx
  by_cases hc : ContinuousAt g x
  · left
    exact hS.closure_subset (closure_mono (Set.image_preimage_subset g S)
      (hc.continuousWithinAt.mem_closure_image hx))
  · exact Or.inr hc

/-- **Theorem 6.7** (Hansen, p. 158), the continuous mapping theorem in distribution: if
`Zₙ →d Z` and `g` is measurable with set of discontinuity points `D_g` such that
`P[Z ∈ D_g] = 0`, then `g(Zₙ) →d g(Z)`. -/
theorem theorem_6_7 {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → E}
    {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') {g : E → F}
    (hg : Measurable g) (hD : P' (Z' ⁻¹' {x | ¬ContinuousAt g x}) = 0) :
    TendstoInDistribution (fun n ω => g (Z n ω)) atTop (fun ω => g (Z' ω)) (fun _ => P) P' := by
  refine ⟨fun n => hg.comp_aemeasurable (h.forall_aemeasurable n),
    hg.comp_aemeasurable h.aemeasurable_limit, ?_⟩
  refine tendsto_of_forall_isClosed_limsup_le' fun S hS => ?_
  simp only [ProbabilityMeasure.coe_mk]
  have hcl : IsClosed (closure (g ⁻¹' S)) := isClosed_closure
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hcl
  simp only [ProbabilityMeasure.coe_mk] at hport
  have hle : ∀ n, (P.map fun ω => g (Z n ω)) S ≤ (P.map (Z n)) (closure (g ⁻¹' S)) := by
    intro n
    have hm : AEMeasurable (fun ω => g (Z n ω)) P := hg.comp_aemeasurable (h.forall_aemeasurable n)
    rw [Measure.map_apply_of_aemeasurable hm hS.measurableSet,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)
      hcl.measurableSet]
    exact measure_mono fun ω hω => subset_closure hω
  calc limsup (fun n => (P.map fun ω => g (Z n ω)) S) atTop
      ≤ limsup (fun n => (P.map (Z n)) (closure (g ⁻¹' S))) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ ≤ (P'.map Z') (closure (g ⁻¹' S)) := hport
    _ = P' (Z' ⁻¹' closure (g ⁻¹' S)) :=
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit hcl.measurableSet
    _ ≤ P' (Z' ⁻¹' (g ⁻¹' S) ∪ Z' ⁻¹' {x | ¬ContinuousAt g x}) :=
        measure_mono fun ω hω => cmt_closure_preimage_subset hS hω
    _ ≤ P' (Z' ⁻¹' (g ⁻¹' S)) + P' (Z' ⁻¹' {x | ¬ContinuousAt g x}) := measure_union_le _ _
    _ = (P'.map fun ω => g (Z' ω)) S := by
        have hm : AEMeasurable (fun ω => g (Z' ω)) P' := hg.comp_aemeasurable h.aemeasurable_limit
        rw [hD, add_zero, Measure.map_apply_of_aemeasurable hm hS.measurableSet]
        rfl

end Econometrics.Asymptotics
