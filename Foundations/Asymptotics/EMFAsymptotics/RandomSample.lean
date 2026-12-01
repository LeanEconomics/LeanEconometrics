/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Random samples (Hansen §1.5, p. 5; Hayashi §2.1, p. 95)

The one notion of an i.i.d. sample used by every later project of the library. A random sample
is an infinite sequence `X : ℕ → Ω → E` of measurable random elements on one probability space
which are mutually independent (`iIndepFun`) and identically distributed (`IdentDistrib` with
`X 0`). This is exactly the hypothesis shape of Mathlib's strong law (`strong_law_ae`) and
central limit theorem; a sample of size `n` is the prefix `X 0, …, X (n - 1)`, so Hansen's
indices `i = 1, …, n` are shifted by one.

* `IsSampleFrom`: Hansen's Definition 1.1 (identically distributed with law `F`).
* `RandomSample`: Hansen's Definition 1.2 (mutually independent and identically distributed),
  with `RandomSample.isSampleFrom` and the pairwise independence used by the strong law.
* `RandomSample.comp`: measurable functions of a random sample form a random sample (used for
  `h(Yᵢ)` in Hansen Theorem 6.2 and for the products `XᵢXᵢ'` of sample second moments).
* `randomSample_coord`: non-vacuity: for every probability law `μ` the coordinate process on
  the infinite product `Measure.infinitePi (fun _ ↦ μ)` is a random sample from `μ`, so every
  law (Gaussian, bounded, …) has a random sample.
* `sampleMean`: the sample mean `n⁻¹ ∑_{i<n} Xᵢ` in a real normed space.
-/

universe u

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Finset

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- **Definition 1.1** (Hansen, p. 5). The variables `Xᵢ` are a *sample from the distribution
`F`* if they are identically distributed with distribution `F`. -/
def IsSampleFrom (P : Measure Ω) (X : ℕ → Ω → E) (F : Measure E) : Prop :=
  ∀ i, HasLaw (X i) F P

/-- **Definition 1.2** (Hansen, p. 5; Hayashi, p. 95, "i.i.d."). The variables `Xᵢ` are a
*random sample* if they are measurable, mutually independent and identically distributed. -/
structure RandomSample (P : Measure Ω) (X : ℕ → Ω → E) : Prop where
  /-- Each observation is a measurable random element. -/
  measurable : ∀ i, Measurable (X i)
  /-- The observations are mutually independent. -/
  indep : iIndepFun X P
  /-- The observations are identically distributed. -/
  identDistrib : ∀ i, IdentDistrib (X i) (X 0) P P

/-- Hansen, Definition 1.2, p. 5: a random sample is a sample from the law of its first
observation (Definition 1.1). -/
theorem RandomSample.isSampleFrom {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) :
    IsSampleFrom P X (P.map (X 0)) := fun i =>
  ⟨(hX.measurable i).aemeasurable, (hX.identDistrib i).map_eq⟩

/-- Hansen, Definition 1.2, p. 5: the observations of a random sample are pairwise independent
(the hypothesis of Mathlib's strong law). -/
theorem RandomSample.pairwise_indep {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) :
    Pairwise (fun i j => X i ⟂ᵢ[P] X j) := fun _ _ hij => hX.indep.indepFun hij

/-- Hansen, §6.3, p. 157: measurable transformations `h(Xᵢ)` of a random sample form a random
sample. -/
theorem RandomSample.comp {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) {f : E → F}
    (hf : Measurable f) : RandomSample P (fun i ω => f (X i ω)) where
  measurable i := hf.comp (hX.measurable i)
  indep := hX.indep.comp (fun _ => f) fun _ => hf
  identDistrib i := (hX.identDistrib i).comp hf

/-- Hansen, Definition 1.2, p. 5: every observation of a random sample has the law of the
first. -/
theorem RandomSample.map_eq {P : Measure Ω} {X : ℕ → Ω → E} (hX : RandomSample P X) (i : ℕ) :
    P.map (X i) = P.map (X 0) :=
  (hX.identDistrib i).map_eq

/-- Hansen, Definitions 1.1–1.2, p. 5 (non-vacuity): for any probability law `μ`, the coordinate
process `ω ↦ ω i` on the infinite product `∏ μ` is a random sample from `μ`. -/
theorem randomSample_coord (μ : Measure E) [IsProbabilityMeasure μ] :
    RandomSample (Measure.infinitePi fun _ : ℕ => μ) (fun i ω => ω i) ∧
      IsSampleFrom (Measure.infinitePi fun _ : ℕ => μ) (fun i ω => ω i) μ := by
  have hlaw : ∀ i, HasLaw (fun ω : ℕ → E => ω i) μ (Measure.infinitePi fun _ : ℕ => μ) :=
    fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  refine ⟨⟨fun i => measurable_pi_apply i, ?_, fun i => ?_⟩, hlaw⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (x : E) => x)
      fun _ => measurable_id
  · exact ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩

/-- Hansen, Definition 1.2, p. 5: every probability law has a random sample. -/
theorem randomSample_exists {G : Type u} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → G),
      IsProbabilityMeasure P ∧ RandomSample P X ∧ IsSampleFrom P X μ :=
  ⟨ℕ → G, inferInstance, Measure.infinitePi fun _ : ℕ => μ, fun i ω => ω i, inferInstance,
    randomSample_coord μ⟩

/-- Hansen, §6.3, p. 157: the sample mean `n⁻¹ ∑_{i<n} Xᵢ` (the observations `X 0, …, X (n-1)`
are Hansen's `Y₁, …, Yₙ`). -/
noncomputable def sampleMean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (X : ℕ → Ω → G) (n : ℕ) (ω : Ω) : G :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω

/-- Hansen, §6.3, p. 157: the sample mean of a random sample is a measurable random element. -/
theorem randomSample_measurable_sampleMean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {X : ℕ → Ω → G}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (sampleMean X n) :=
  (Finset.measurable_fun_sum _ fun i _ => hX i).const_smul _

end Econometrics.Asymptotics
