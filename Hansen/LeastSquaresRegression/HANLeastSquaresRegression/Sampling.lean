/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Moments
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic

/-!
# Random sampling, the sample mean and the linear regression model

Hansen, *Econometrics* (2022), §§4.2–4.4, pp. 98–100 (Assumptions 4.1–4.3, Definition 4.1, the
sample mean), and §4.7, p. 103 (the dummy-regressor example).

Proved:
* **Assumption 4.1** (i.i.d. sampling, `Assumption41`) with the product-measure instance;
  **Definition 4.1** (`IsUnbiasedEst`);
* §4.3: for i.i.d. observations with mean `μ` and variance `σ²`, `E[Ȳ] = μ` and
  `var[Ȳ] = σ²/n` (`smp_sample_mean`);
* Assumptions 4.2–4.3 are used in the fixed-`X` form of `Moments` (`E[e] = 0`, `var[e] = D`,
  Hayashi's `ErrorMoments` with `V = I` for 4.3), as in Hayashi's Chapter 1; their moment part is
  Hansen's Chapter 2 `Assumption21`;
* §4.7: with a single dummy regressor, `P[Σ Dᵢ = 0] = (1 − p)ⁿ > 0`, so `β̂ = ΣDᵢYᵢ/ΣDᵢ` is
  undefined with positive probability (`smp_dummy_undefined`, with a product Bernoulli instance).
**Theorem 4.3** (Kinal 1980) is deferred under proposal decision 6 (it is cited, not proved, by
Hansen); see `docs/source-map.md`.
-/

namespace Hansen.LeastSquaresRegression

open MeasureTheory ProbabilityTheory Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n : Type*} [Fintype n]

/-- Hansen, **Assumption 4.1** (p. 98): the observations `Zᵢ = (Yᵢ, Xᵢ)` are independent and
identically distributed, with common law `F` (Hansen's Assumption 3.1 plus independence). -/
def Assumption41 {E : Type*} [MeasurableSpace E] (P : Measure Ω) (Z : n → Ω → E)
    (F : Measure E) : Prop :=
  iIndepFun Z P ∧ Assumption31 P Z F

omit [Fintype n] in
/-- Non-vacuity of Assumption 4.1: the coordinates of the product space `(Eⁿ, Fⁿ)` are i.i.d.
with law `F`. -/
theorem smp_assumption41_instance [Fintype n] {E : Type*} [MeasurableSpace E] (F : Measure E)
    [IsProbabilityMeasure F] :
    Assumption41 (Measure.pi fun _ : n => F) (fun i (ω : n → E) => ω i) F := by
  refine ⟨?_, fun i => ?_⟩
  · simpa using iIndepFun_pi (μ := fun _ : n => F) (X := fun _ (x : E) => x)
      (fun _ => aemeasurable_id)
  · exact (measurePreserving_eval (fun _ : n => F) i).map_eq

/-- Hansen, **Definition 4.1** (p. 99): an estimator `θ̂` of `θ` is unbiased if `E[θ̂] = θ`. -/
def IsUnbiasedEst (P : Measure Ω) (θhat : Ω → ℝ) (θ : ℝ) : Prop :=
  ∫ ω, θhat ω ∂P = θ

/-- Hansen, §4.3, p. 99: for observations with a common mean `μ`, a common variance `σ²` and
pairwise independent (in particular, under Assumption 4.1), the sample mean
`Ȳ = n⁻¹ΣYᵢ` is unbiased for `μ` (Definition 4.1) and `var[Ȳ] = σ²/n`. -/
theorem smp_sample_mean [IsProbabilityMeasure P] [Nonempty n] {Y : n → Ω → ℝ}
    (hL : ∀ i, MemLp (Y i) 2 P) (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) {μ σ2 : ℝ}
    (hμ : ∀ i, ∫ ω, Y i ω ∂P = μ) (hσ : ∀ i, variance (Y i) P = σ2) :
    IsUnbiasedEst P (fun ω => (∑ i, Y i ω) / Fintype.card n) μ ∧
      variance (fun ω => (∑ i, Y i ω) / Fintype.card n) P = σ2 / Fintype.card n := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · rw [IsUnbiasedEst, integral_div, integral_finsetSum _ fun i _ =>
      (hL i).integrable one_le_two]
    simp only [hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · have hsum : variance (∑ i, Y i) P = ∑ i, variance (Y i) P :=
      IndepFun.variance_sum (fun i _ => hL i) fun i _ j _ hij => hind hij
    have e : (fun ω => (∑ i, Y i ω) / Fintype.card n) =
        fun ω => (Fintype.card n : ℝ)⁻¹ * (∑ i, Y i) ω := by
      funext ω
      rw [Finset.sum_apply, div_eq_inv_mul]
    rw [e, variance_const_mul, hsum]
    simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- Hansen, §4.7, p. 103: with a single dummy regressor `Dᵢ ∈ {0, 1}`, `P[Dᵢ = 1] = p < 1`, and
independent observations, `P[Σᵢ Dᵢ = 0] = (1 − p)ⁿ > 0`: the estimator
`β̂ = ΣDᵢYᵢ/ΣDᵢ` is undefined with positive probability, so it has no finite moments. -/
theorem smp_dummy_undefined [IsProbabilityMeasure P] {D : n → Ω → ℝ} (hind : iIndepFun D P)
    (h01 : ∀ i ω, D i ω = 0 ∨ D i ω = 1) {p : ℝ} (hp : p < 1)
    (hlaw : ∀ i, P (D i ⁻¹' {0}) = ENNReal.ofReal (1 - p)) :
    P {ω | ∑ i, D i ω = 0} = ENNReal.ofReal (1 - p) ^ Fintype.card n ∧
      0 < P {ω | ∑ i, D i ω = 0} := by
  classical
  have hset : {ω | ∑ i, D i ω = 0} = ⋂ i ∈ (Finset.univ : Finset n), D i ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_univ, forall_const]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rcases h01 i ω with h | h <;> simp [h]]
    simp
  have hprod := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {0})
    (fun _ _ => measurableSet_singleton 0)
  have h1 : P {ω | ∑ i, D i ω = 0} = ENNReal.ofReal (1 - p) ^ Fintype.card n := by
    rw [hset, hprod]
    simp [hlaw]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) _

/-- The Bernoulli law `P[D = 1] = p`, `P[D = 0] = 1 − p` on `ℝ`. -/
noncomputable def smpBernoulli (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

omit [Fintype n] in
/-- Non-vacuity of `smp_dummy_undefined`: on the product of `n` Bernoulli laws with
`0 ≤ p ≤ 1`, the indicators `Dᵢ = 1{ωᵢ = 1}` are independent, `{0, 1}`-valued, with
`P[Dᵢ = 0] = 1 − p`. -/
theorem smp_dummy_instance [Fintype n] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (smpBernoulli p) ∧
      iIndepFun (fun i (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0)
        (Measure.pi fun _ : n => smpBernoulli p) ∧
      (∀ i (ω : n → ℝ), (if ω i = 1 then (1 : ℝ) else 0) = 0 ∨
        (if ω i = 1 then (1 : ℝ) else 0) = 1) ∧
      ∀ i, (Measure.pi fun _ : n => smpBernoulli p)
        ((fun (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0) ⁻¹' {0}) =
          ENNReal.ofReal (1 - p) := by
  have hB : IsProbabilityMeasure (smpBernoulli p) := by
    constructor
    simp only [smpBernoulli, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  refine ⟨hB, ?_, fun i ω => by split_ifs <;> simp, fun i => ?_⟩
  · have hmeas : Measurable fun x : ℝ => if x = 1 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    exact iIndepFun_pi (μ := fun _ : n => smpBernoulli p)
      (X := fun _ (x : ℝ) => if x = 1 then (1 : ℝ) else 0) fun _ => hmeas.aemeasurable
  · have hpre : (fun (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0) ⁻¹' {0} =
        (fun ω : n → ℝ => ω i) ⁻¹' {1}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      split_ifs with h <;> simp [h]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1).compl,
      (measurePreserving_eval (fun _ : n => smpBernoulli p) i).map_eq]
    simp [smpBernoulli, Measure.dirac_apply']

end Hansen.LeastSquaresRegression
