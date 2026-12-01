/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Rademacher

/-!
# The Rademacher law and the inequalities for Rademacher variables

Hansen (2022), Appendix B.4, pp. 983–984: the Rademacher law `P[ε = 1] = P[ε = -1] = 1/2`, and
(B.43), (B.45), (B.46) for independent Rademacher random variables.

* `rademacher = ½(δ₁ + δ₋₁)` is a probability measure (`rademacher_isProbabilityMeasure`) with
  `P[ε = ±1] = 1/2` (`rademacher_singleton_one`, `rademacher_singleton_neg_one`),
  `E f(ε) = (f(1) + f(-1))/2` (`rademacher_integral`) and moment generating function
  `cosh t` (`rademacher_mgf`).
* For independent Rademacher `εᵢ`, `E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f`
  (`rademacher_integral_eq_radAvg`); independent Rademacher variables exist
  (`rademacher_pi_instance`).
* Hence the exponential inequality (`eq_B_43`), Khintchine's inequality (`eq_B_45`) and the
  maximal Khintchine inequality (`eq_B_46`) for random variables, from their sign-average forms
  in `EMFInequalities.Rademacher`.
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

/-- Hansen, §B.4, p. 983: the **Rademacher law** `P[ε = 1] = P[ε = -1] = 1/2`, as the measure
`½(δ₁ + δ₋₁)` on `ℝ`. -/
noncomputable def rademacher : Measure ℝ :=
  (2 : ENNReal)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

/-- The Rademacher law of a measurable set. -/
theorem rademacher_apply {S : Set ℝ} (hS : MeasurableSet S) :
    rademacher S = (2 : ENNReal)⁻¹ * (S.indicator 1 1 + S.indicator 1 (-1)) := by
  simp [rademacher, Measure.dirac_apply' _ hS, mul_add]

/-- The Rademacher law is a probability measure. -/
theorem rademacher_isProbabilityMeasure : IsProbabilityMeasure rademacher := by
  constructor
  rw [rademacher_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- `P[ε = 1] = 1/2`. -/
theorem rademacher_singleton_one : rademacher {1} = (2 : ENNReal)⁻¹ := by
  rw [rademacher_apply (measurableSet_singleton 1)]
  simp [Set.indicator_apply]
  norm_num

/-- `P[ε = -1] = 1/2`. -/
theorem rademacher_singleton_neg_one : rademacher {-1} = (2 : ENNReal)⁻¹ := by
  rw [rademacher_apply (measurableSet_singleton (-1))]
  simp [Set.indicator_apply]
  norm_num

/-- A Rademacher variable takes only the values `±1`. -/
theorem rademacher_compl : rademacher {x | ¬(x = 1 ∨ x = -1)} = 0 := by
  have hS : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  rw [rademacher_apply hS]
  simp

/-- `E f(ε) = (f(1) + f(-1))/2` for a Rademacher `ε`. -/
theorem rademacher_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacher = (f 1 + f (-1)) / 2 := by
  rw [rademacher, integral_smul_measure, integral_add_measure
    (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top), integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The moment generating function of the Rademacher law is `cosh t`. -/
theorem rademacher_mgf (t : ℝ) : mgf id rademacher t = cosh t := by
  rw [mgf, rademacher_integral, cosh_eq]
  simp only [id, mul_one, mul_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For independent Rademacher variables `ε = (ε₁, …, εₙ)`,
`E f(ε) = 2⁻ⁿ ∑_{s ∈ {±1}ⁿ} f(s)` for every `f : ℝⁿ → ℝ`: the vector `ε` is uniform on the sign
vectors. -/
theorem rademacher_integral_eq_radAvg {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ)
    (hm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, HasLaw (ε i) rademacher μ)
    (f : (ι → ℝ) → ℝ) :
    ∫ ω, f (fun i => ε i ω) ∂μ = radAvg (fun s => f (fun i => radSign (s i))) := by
  have := hε.isProbabilityMeasure
  set A : (ι → Bool) → Set Ω := fun s => ⋂ i, ε i ⁻¹' {radSign (s i)} with hA
  have hAm : ∀ s, MeasurableSet (A s) := fun s =>
    MeasurableSet.iInter fun i => hm i (measurableSet_singleton _)
  have hpt1 : ∀ i (c : ℝ), μ (ε i ⁻¹' {c}) = rademacher {c} := fun i c => by
    rw [← (hlaw i).map_eq, Measure.map_apply (hm i) (measurableSet_singleton c)]
  have hhalf : ∀ b : Bool, rademacher {radSign b} = (2 : ENNReal)⁻¹ := fun b => by
    cases b
    · simpa [radSign] using rademacher_singleton_neg_one
    · simpa [radSign] using rademacher_singleton_one
  have hμA : ∀ s, μ.real (A s) = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun s => by
    rw [measureReal_def, hA, hε.meas_iInter fun i => ⟨{radSign (s i)},
      measurableSet_singleton _, rfl⟩]
    simp only [hpt1, hhalf, prod_const, card_univ, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_pow]
  -- almost surely every `εᵢ = ±1`
  have hae : ∀ᵐ ω ∂μ, ∀ i, ε i ω = 1 ∨ ε i ω = -1 := by
    rw [ae_all_iff]
    intro i
    have hS : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
    rw [ae_iff]
    have := Measure.map_apply (μ := μ) (hm i) hS
    rw [(hlaw i).map_eq, rademacher_compl] at this
    exact this.symm
  have hrep : ∀ᵐ ω ∂μ, f (fun i => ε i ω) =
      ∑ s, f (fun i => radSign (s i)) * (A s).indicator 1 ω := by
    filter_upwards [hae] with ω hω
    set s0 : ι → Bool := fun i => decide (ε i ω = 1)
    have hs0 : ∀ i, radSign (s0 i) = ε i ω := fun i => by
      rcases hω i with h | h
      · simp [s0, radSign, h]
      · simp [s0, radSign, h]; norm_num
    have hmem : ∀ s, ω ∈ A s ↔ s = s0 := fun s => by
      simp only [hA, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext i
        simp only [s0, h i]
        cases s i <;> norm_num [radSign]
      · rintro rfl i
        exact (hs0 i).symm
    rw [sum_eq_single s0]
    · rw [Set.indicator_of_mem ((hmem s0).mpr rfl), Pi.one_apply, mul_one]
      congr 1; funext i; exact (hs0 i).symm
    · intro s _ hs
      rw [Set.indicator_of_notMem (fun h => hs ((hmem s).mp h)), mul_zero]
    · intro h; exact absurd (mem_univ s0) h
  rw [integral_congr_ae hrep, integral_finsetSum _ fun s _ =>
    ((integrable_const 1).indicator (hAm s)).const_mul _]
  simp only [integral_const_mul, integral_indicator_one (hAm _), hμA, radAvg, mul_sum]
  exact sum_congr rfl fun s _ => mul_comm _ _

omit [DecidableEq ι] in
/-- Independent Rademacher variables exist: the coordinates under the product of Rademacher
laws. -/
theorem rademacher_pi_instance :
    iIndepFun (fun i (x : ι → ℝ) => x i) (Measure.pi fun _ : ι => rademacher) ∧
      ∀ i, HasLaw (fun x : ι → ℝ => x i) rademacher (Measure.pi fun _ : ι => rademacher) := by
  have := rademacher_isProbabilityMeasure
  refine ⟨?_, fun i => ⟨(measurable_pi_apply i).aemeasurable, ?_⟩⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · exact (measurePreserving_eval (fun _ : ι => rademacher) i).map_eq

omit [DecidableEq ι] in
/-- Hansen, (B.43), p. 983, **exponential inequality**: for independent Rademacher `εᵢ` and any
constants `aᵢ`, `E exp(∑ aᵢεᵢ) ≤ exp(∑ aᵢ²/2)`. -/
theorem eq_B_43 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) :
    ∫ ω, exp (∑ i, a i * ε i ω) ∂μ ≤ exp ((∑ i, a i ^ 2) / 2) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw (fun x => exp (∑ i, a i * x i))]
  exact radAvg_exp_le a

omit [DecidableEq ι] in
/-- Hansen, (B.45), p. 984, **Khintchine's inequality**: for independent Rademacher `εᵢ`, any
`r > 0` and real `aᵢ`, `E|∑ aᵢεᵢ|^r ≤ K_r (∑ aᵢ²)^{r/2}`, with `K_r = 1` for `r ≤ 2` and the
explicit `K_r = 2(r/e)^{r/2}` for `r > 2` (`khintchineConst`; departure from the book's
`2^{r/2}Γ((r+1)/2)/π^{1/2}`, see docs/corrections.md). -/
theorem eq_B_45 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ ω, |∑ i, a i * ε i ω| ^ r ∂μ ≤ khintchineConst r * (∑ i, a i ^ 2) ^ (r / 2) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw (fun x => |∑ i, a i * x i| ^ r)]
  exact radAvg_khintchine a hr

omit [DecidableEq ι] in
/-- Hansen, (B.45), p. 984, the case `r ≤ 2` with the book's constant `K_r = 1`. -/
theorem eq_B_45_le_two {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ∫ ω, |∑ i, a i * ε i ω| ^ r ∂μ ≤ (∑ i, a i ^ 2) ^ (r / 2) := by
  classical
  have h := eq_B_45 hε hm hlaw a hr
  simpa [khintchineConst, hr2] using h

omit [DecidableEq ι] in
/-- Hansen, (B.46), p. 984, **maximal Khintchine inequality**: for independent Rademacher `εᵢ`,
`J ≥ 2` and real `aⱼᵢ`, `E maxⱼ |∑ᵢ aⱼᵢεᵢ| ≤ 2(log J)^{1/2} maxⱼ (∑ᵢ aⱼᵢ²)^{1/2}`. -/
theorem eq_B_46 {ε : ι → Ω → ℝ} (hε : iIndepFun ε μ) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, HasLaw (ε i) rademacher μ) {J : ℕ} (hJ : 2 ≤ J) (a : Fin J → ι → ℝ) :
    ∫ ω, univ.sup' (rad_fin_nonempty hJ) (fun j => |∑ i, a j i * ε i ω|) ∂μ ≤
      2 * Real.sqrt (Real.log J) *
        univ.sup' (rad_fin_nonempty hJ) (fun j => Real.sqrt (∑ i, a j i ^ 2)) := by
  classical
  rw [rademacher_integral_eq_radAvg hε hm hlaw
    (fun x => univ.sup' (rad_fin_nonempty hJ) (fun j => |∑ i, a j i * x i|))]
  exact radAvg_max_khintchine hJ a

end Econometrics.Inequalities
