/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Modes
import Mathlib.Probability.StrongLaw

/-!
# Laws of large numbers (Hansen §6.3, p. 157; Hayashi §2.1, pp. 95–96)

From Mathlib's strong law `strong_law_ae` (Etemadi's proof, for Banach-space-valued
observations with a finite first moment) for the `RandomSample` structure.

* `lln_slln`: Kolmogorov's second strong law (Hayashi p. 95), for random vectors (Hayashi p. 96,
  "element by element") and in any real Banach space: `Ȳₙ → E Y` almost surely.
* `theorem_6_1`: Hansen's weak law (vector, `E‖Y‖ < ∞`): `Ȳₙ →p E Y`.
* `theorem_6_2`: the weak and strong laws for `h(Yᵢ)`, `h` measurable with `E‖h(Y)‖ < ∞`.
* `lln_Lp`: the `Lʳ` law, `E‖Ȳₙ − E Y‖ʳ → 0` when `E‖Y‖ʳ < ∞`, `1 ≤ r < ∞` (Mathlib
  `strong_law_Lp`).
* `IsConsistent`: Hansen Definition 6.3 and Hayashi p. 94 (`θ̂ₙ →p θ`).
* `sampleMeanMat`, `lln_matrix`: matrix sample means `n⁻¹ ∑ M(Xᵢ) → E M(X)` element by element,
  a.s. and in probability; `lln_second_moment`: the sample second-moment matrix
  `n⁻¹ ∑ XᵢXᵢ' → E[XX']` under `E‖X‖² < ∞` (the `Q̂_XX → Q_XX` step of Hansen Thm 7.1 and
  Hayashi Prop 2.1), and `lln_cross_moment` for `n⁻¹ ∑ XᵢYᵢ'`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Hayashi, **Kolmogorov's second strong law of large numbers** (p. 95), for random elements of
any real Banach space (so for random vectors, "element by element", p. 96): if `Yᵢ` is a random
sample with `E‖Y‖ < ∞` then `Ȳₙ → E Y` almost surely. -/
theorem lln_slln {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y)
    (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean Y n ω) atTop (𝓝 (∫ ω, Y 0 ω ∂P)) :=
  strong_law_ae Y hint hY.pairwise_indep hY.identDistrib

omit [CompleteSpace E] in
/-- The sample mean of a random sample is a.e. strongly measurable. -/
theorem lln_aestronglyMeasurable_sampleMean [SecondCountableTopology E] {P : Measure Ω}
    {Y : ℕ → Ω → E} (hY : RandomSample P Y) (n : ℕ) :
    AEStronglyMeasurable (sampleMean Y n) P :=
  (randomSample_measurable_sampleMean hY.measurable n).aestronglyMeasurable

/-- **Theorem 6.1** (Hansen, p. 157), the weak law of large numbers: if `Yᵢ ∈ ℝᵏ` (here: any
separable real Banach space) are i.i.d. with `E‖Y‖ < ∞`, then `Ȳₙ →p E Y`. -/
theorem theorem_6_1 [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    TendstoInMeasure P (sampleMean Y) atTop (fun _ => ∫ ω, Y 0 ω ∂P) :=
  tendstoInMeasure_of_tendsto_ae (lln_aestronglyMeasurable_sampleMean hY) (lln_slln hY hint)

/-- **Theorem 6.2** (Hansen, p. 157): if `Yᵢ` are i.i.d., `h` is measurable and
`E‖h(Y)‖ < ∞`, then `μ̂ = n⁻¹ ∑ h(Yᵢ) →p μ = E h(Y)`, and also almost surely. -/
theorem theorem_6_2 {F : Type*} [MeasurableSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → F}
    (hY : RandomSample P Y) {h : F → G} (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y 0 ω)) P) :
    TendstoInMeasure P (sampleMean fun i ω => h (Y i ω)) atTop
        (fun _ => ∫ ω, h (Y 0 ω) ∂P) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun i ω => h (Y i ω)) n ω) atTop
        (𝓝 (∫ ω, h (Y 0 ω) ∂P)) :=
  ⟨theorem_6_1 (hY.comp hh) hint, lln_slln (hY.comp hh) hint⟩

/-- Hansen, §6.3: the `Lʳ` law of large numbers, `E‖Ȳₙ − E Y‖ʳ → 0` for a random sample with
`E‖Y‖ʳ < ∞`, `1 ≤ r < ∞` (Mathlib `strong_law_Lp`). -/
theorem lln_Lp {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : RandomSample P Y) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞) (hL : MemLp (Y 0) r P) :
    Tendsto (fun n => eLpNorm (fun ω => sampleMean Y n ω - ∫ ω, Y 0 ω ∂P) r P) atTop (𝓝 0) :=
  strong_law_Lp hr hr' Y hL hY.pairwise_indep hY.identDistrib

/-- **Definition 6.3** (Hansen, p. 157; Hayashi, p. 94): an estimator `θ̂ₙ` of `θ` is
*consistent* if `θ̂ₙ →p θ`. -/
def IsConsistent {G : Type*} [PseudoMetricSpace G] (P : Measure Ω) (θhat : ℕ → Ω → G) (θ : G) :
    Prop :=
  TendstoInMeasure P θhat atTop (fun _ => θ)

/-- Hansen, §6.3: the sample mean `n⁻¹ ∑_{i<n} Mᵢ` of a sequence of random matrices. -/
noncomputable def sampleMeanMat {ι κ : Type*} (M : ℕ → Ω → Matrix ι κ ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι κ ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, M i ω

omit [MeasurableSpace Ω] in
/-- The `(j, k)` entry of a matrix sample mean is the sample mean of the `(j, k)` entries. -/
theorem lln_sampleMeanMat_apply {ι κ : Type*} (M : ℕ → Ω → Matrix ι κ ℝ) (n : ℕ) (ω : Ω)
    (j : ι) (k : κ) :
    sampleMeanMat M n ω j k = sampleMean (fun i ω => M i ω j k) n ω := by
  simp [sampleMeanMat, sampleMean, Matrix.sum_apply]

/-- Hansen, Theorem 6.2 for matrices (p. 157): for a random sample `Xᵢ` and a matrix-valued
`M` with measurable integrable entries, `n⁻¹ ∑ M(Xᵢ) → E M(X)` element by element, almost
surely and in probability. -/
theorem lln_matrix {F : Type*} [MeasurableSpace F] {ι κ : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → F} (hX : RandomSample P X) {M : F → Matrix ι κ ℝ}
    (hM : ∀ j k, Measurable fun x => M x j k)
    (hint : ∀ j k, Integrable (fun ω => M (X 0 ω) j k) P) (j : ι) (k : κ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat (fun i ω => M (X i ω)) n ω j k) atTop
        (𝓝 (∫ ω, M (X 0 ω) j k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat (fun i ω => M (X i ω)) n ω j k) atTop
        (fun _ => ∫ ω, M (X 0 ω) j k ∂P) := by
  have h := theorem_6_2 hX (hM j k) (hint j k)
  simp_rw [lln_sampleMeanMat_apply]
  exact ⟨h.2, h.1⟩

/-- The coordinates of a random vector with `E‖X‖² < ∞` are square integrable. -/
theorem lln_memLp_two_coord {ι : Type*} [Fintype ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (j : ι) : MemLp (fun ω => X ω j) 2 P := by
  have hc : LipschitzWith 1 fun x : EuclideanSpace ℝ ι => x j :=
    (LipschitzWith.eval j).comp (PiLp.lipschitzWith_ofLp 2 _) |>.weaken (by simp)
  exact hc.comp_memLp (by simp) hX

/-- Hansen, §7.2 (the step `Q̂_XY →p Q_XY`, Theorem 7.1) and Hayashi, Proposition 2.1: for a
random sample of pairs `(Xᵢ, Yᵢ)` with `E‖X‖² < ∞` and `E‖Y‖² < ∞`, the sample cross-moment
matrix `n⁻¹ ∑ XᵢYᵢ'` converges to `E[XY']` element by element, a.s. and in probability. -/
theorem lln_cross_moment {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ}
    (hW : RandomSample P W) (hX : MemLp (fun ω => (W 0 ω).1) 2 P)
    (hY : MemLp (fun ω => (W 0 ω).2) 2 P) (j : ι) (k : κ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun i ω => Matrix.vecMulVec ((W i ω).1 : ι → ℝ) ((W i ω).2 : κ → ℝ)) n ω j k) atTop
        (𝓝 (∫ ω, (W 0 ω).1 j * (W 0 ω).2 k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun i ω => Matrix.vecMulVec ((W i ω).1 : ι → ℝ) ((W i ω).2 : κ → ℝ)) n ω j k) atTop
        (fun _ => ∫ ω, (W 0 ω).1 j * (W 0 ω).2 k ∂P) := by
  have hM : ∀ j k, Measurable fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      Matrix.vecMulVec (x.1 : ι → ℝ) (x.2 : κ → ℝ) j k := by
    intro j k
    simp only [Matrix.vecMulVec_apply]
    exact ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_fst)).mul ((measurable_pi_apply k).comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_snd))
  have hint : ∀ j k, Integrable (fun ω => Matrix.vecMulVec ((W 0 ω).1 : ι → ℝ)
      ((W 0 ω).2 : κ → ℝ) j k) P := by
    intro j k
    simp only [Matrix.vecMulVec_apply]
    exact (lln_memLp_two_coord hX j).integrable_mul (lln_memLp_two_coord hY k)
  have h := lln_matrix hW hM hint j k
  simpa only [Matrix.vecMulVec_apply] using h

/-- Hansen, §7.2 (`Q̂_XX →p Q_XX`, Theorem 7.1) and Hayashi, Proposition 2.1 (`S_xx → Σ_xx`):
for a random sample `Xᵢ ∈ ℝ^ι` with `E‖X‖² < ∞`, the sample second-moment matrix
`n⁻¹ ∑ XᵢXᵢ'` converges to `E[XX']` element by element, almost surely and in probability. -/
theorem lln_second_moment {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : RandomSample P X) (hL : MemLp (X 0) 2 P)
    (j k : ι) :
    (∀ᵐ ω ∂P, Tendsto (fun n => sampleMeanMat
        (fun i ω => Matrix.vecMulVec (X i ω : ι → ℝ) (X i ω : ι → ℝ)) n ω j k) atTop
        (𝓝 (∫ ω, X 0 ω j * X 0 ω k ∂P))) ∧
      TendstoInMeasure P (fun n ω => sampleMeanMat
        (fun i ω => Matrix.vecMulVec (X i ω : ι → ℝ) (X i ω : ι → ℝ)) n ω j k) atTop
        (fun _ => ∫ ω, X 0 ω j * X 0 ω k ∂P) :=
  lln_cross_moment (W := fun i ω => (X i ω, X i ω))
    (hX.comp (f := fun x => (x, x)) (measurable_id.prodMk measurable_id)) hL hL j k

end Econometrics.Asymptotics
