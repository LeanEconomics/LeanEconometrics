/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Symmetrization

/-!
# Bernstein's inequality

Hansen (2022), (B.40)–(B.41), p. 983, with the proofs of §B.5, pp. 989–990.

For independent, mean-zero `Xᵢ` with `|Xᵢ| ≤ M` and `∑ E Xᵢ² ≤ σ²`:

* the one-sided bound (B.54) `P[∑ Xᵢ ≥ ε] ≤ exp(-ε²/(4σ² + 4Mε))` (`bernstein_upper`),
  by Chernoff's bound with `t = ε/(2σ² + 2Mε)` as in the book;
* the two-sided bound (B.40) `P[|∑ Xᵢ| > ε] ≤ 2 exp(-ε²/(4σ² + 4Mε))` (`eq_B_40`), adding
  (B.58) for `-Xᵢ`;
* for independent random vectors with coordinates bounded by `M` and
  `maxⱼ ∑ᵢ E Xⱼᵢ² ≤ σ²`, (B.41) `P[‖∑ Xᵢ‖ > ε] ≤ 2m exp(-ε²/(4m²σ² + 4mMε))` (`eq_B_41`), by
  (B.9), Boole and (B.40) as in the book.

The book takes `σ² = ∑ E Xᵢ²` (scalar) and `σ² = maxⱼ ∑ᵢ E Xⱼᵢ²` (vector); the statements here
allow any upper bound `σ²`, which contains the book's case. The moment generating function step
uses `e^y ≤ 1 + y + y²` for `|y| ≤ 1` (here `|tXᵢ| ≤ tM ≤ 1/2`) instead of the book's power
series bound (B.55)–(B.56); it gives the same `E exp(tXᵢ) ≤ exp(σᵢ²εt/(2σ²))`.

The book's proof of (B.40) ends with `exp(-ε²/(4σ² + 4Mε/3))`; with its own choice of `t` the
value is `exp(-ε²/(4σ² + 4Mε))`, as (B.54) and (B.40) state (docs/corrections.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι]

/-- `e^y ≤ 1 + y + y²` for `|y| ≤ 1`. -/
theorem bernstein_exp_le {y : ℝ} (hy : |y| ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have h := abs_exp_sub_one_sub_id_le hy
  linarith [le_abs_self (exp y - 1 - y)]

/-- Hansen, (B.54), p. 989: for independent, mean-zero `Xᵢ` with `|Xᵢ| ≤ M` and
`∑ E Xᵢ² ≤ σ²`, `P[∑ Xᵢ ≥ ε] ≤ exp(-ε²/(4σ² + 4Mε))` for `ε > 0`. -/
theorem bernstein_upper {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    {σ2 : ℝ} (hσ : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ i, X i ω} ≤ exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
  have := hX.isProbabilityMeasure
  have hsq0 : ∀ i, 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := fun i => integral_nonneg fun ω => sq_nonneg _
  have hσ0 : 0 ≤ σ2 := (sum_nonneg fun i _ => hsq0 i).trans hσ
  set D := 2 * σ2 + 2 * M * ε with hD
  rcases (show 0 ≤ D by positivity).eq_or_lt with hD0 | hDpos
  · -- degenerate case `σ² = M = 0`: the bound is `1`
    have : 4 * σ2 + 4 * M * ε = 0 := by linarith
    rw [this, div_zero, neg_zero, exp_zero]
    exact measureReal_le_one
  set t := ε / D with ht
  have ht0 : 0 < t := div_pos hε hDpos
  have htD : t * D = ε := by rw [ht]; field_simp
  have htM : t * M ≤ 1 / 2 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h, mul_zero]; norm_num
    · rw [ht, div_mul_eq_mul_div, div_le_iff₀ hDpos]; nlinarith
  have htσ : 2 * t * σ2 ≤ ε := by
    calc 2 * t * σ2 ≤ t * D := by
          rw [hD]; nlinarith [mul_nonneg (mul_nonneg ht0.le hM0) hε.le]
      _ = ε := htD
  -- integrability of the bounded variables
  have hbdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M := fun i => by simpa using hM i
  have hXi : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm i).aestronglyMeasurable M (hbdd i)
  have hX2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i =>
    Integrable.of_bound ((hXm i).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hM i] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hexp : ∀ i, Integrable (fun ω => exp (t * X i ω)) μ := fun i =>
    Integrable.of_bound ((measurable_const.mul (hXm i)).exp).aestronglyMeasurable (exp (t * M))
      (by
        filter_upwards [hM i] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht0.le)
  -- the moment generating function of each summand
  have hmgf : ∀ i, mgf (X i) μ t ≤ exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) := by
    intro i
    have hpt : ∀ᵐ ω ∂μ, exp (t * X i ω) ≤ 1 + t * X i ω + t ^ 2 * X i ω ^ 2 := by
      filter_upwards [hM i] with ω hω
      have : |t * X i ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht0]
        nlinarith [abs_nonneg (X i ω)]
      have := bernstein_exp_le this
      nlinarith
    calc mgf (X i) μ t = ∫ ω, exp (t * X i ω) ∂μ := rfl
      _ ≤ ∫ ω, (1 + t * X i ω + t ^ 2 * X i ω ^ 2) ∂μ :=
          integral_mono_ae (hexp i) (((integrable_const 1).add ((hXi i).const_mul t)).add
            ((hX2 i).const_mul _)) hpt
      _ = 1 + t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
          have e1 : ∫ ω, (1 + t * X i ω + t ^ 2 * X i ω ^ 2) ∂μ =
              ∫ ω, (1 + t * X i ω) ∂μ + ∫ ω, t ^ 2 * X i ω ^ 2 ∂μ :=
            integral_add ((integrable_const 1).add ((hXi i).const_mul t)) ((hX2 i).const_mul _)
          have e2 : ∫ ω, (1 + t * X i ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, t * X i ω ∂μ :=
            integral_add (integrable_const 1) ((hXi i).const_mul t)
          rw [e1, e2, integral_const_mul, integral_const_mul, hX0]
          simp
      _ ≤ exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) := by
          linarith [add_one_le_exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ)]
  have hsum_mgf : mgf (∑ i, X i) μ t ≤ exp (t ^ 2 * σ2) := by
    rw [hX.mgf_sum hXm]
    calc ∏ i, mgf (X i) μ t ≤ ∏ i, exp (t ^ 2 * ∫ ω, X i ω ^ 2 ∂μ) :=
          prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => hmgf i)
      _ = exp (t ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂μ) := by rw [← exp_sum, mul_sum]
      _ ≤ exp (t ^ 2 * σ2) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ (sq_nonneg _))
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, X i) ε ht0.le (by
    simpa only [Finset.sum_apply] using hX.integrable_exp_mul_sum hXm (s := univ)
      (fun i _ => hexp i))
  have hset : {ω | ε ≤ (∑ i, X i) ω} = {ω | ε ≤ ∑ i, X i ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset] at hch
  refine hch.trans ?_
  calc exp (-t * ε) * mgf (∑ i, X i) μ t ≤ exp (-t * ε) * exp (t ^ 2 * σ2) :=
        mul_le_mul_of_nonneg_left hsum_mgf (exp_pos _).le
    _ = exp (-t * ε + t ^ 2 * σ2) := by rw [← exp_add]
    _ ≤ exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
        apply exp_le_exp.mpr
        have h4 : 4 * σ2 + 4 * M * ε = 2 * D := by rw [hD]; ring
        have : ε ^ 2 / (4 * σ2 + 4 * M * ε) = t * ε / 2 := by
          rw [h4, ht]; field_simp
        rw [this]
        nlinarith

/-- Hansen, (B.40), p. 983, **Bernstein's inequality**: for independent `Xᵢ` with `E Xᵢ = 0`,
`|Xᵢ| ≤ M < ∞` and `σ² ≥ ∑ E Xᵢ²` (the book: `σ² = ∑ E Xᵢ²`), for all `ε > 0`,
`P[|∑ Xᵢ| > ε] ≤ 2 exp(-ε²/(4σ² + 4Mε))`. -/
theorem eq_B_40 {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {M : ℝ} (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    {σ2 : ℝ} (hσ : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |∑ i, X i ω|} ≤ 2 * exp (-(ε ^ 2 / (4 * σ2 + 4 * M * ε))) := by
  have := hX.isProbabilityMeasure
  by_cases hM0 : 0 ≤ M
  · have h1 := bernstein_upper hX hXm hX0 hM0 hM hσ hε
    have hY : iIndepFun (fun i ω => -X i ω) μ :=
      hX.comp (fun _ x => -x) (fun _ => measurable_neg)
    have h2 := bernstein_upper hY (fun i => (hXm i).neg) (fun i => by rw [integral_neg, hX0,
      neg_zero]) hM0 (fun i => by simpa using hM i) (by simpa using hσ) hε
    have hsub : {ω | ε < |∑ i, X i ω|} ⊆ {ω | ε ≤ ∑ i, X i ω} ∪ {ω | ε ≤ ∑ i, -X i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω.le with h | h
      · right; linarith
      · left; exact h
    calc μ.real {ω | ε < |∑ i, X i ω|}
        ≤ μ.real ({ω | ε ≤ ∑ i, X i ω} ∪ {ω | ε ≤ ∑ i, -X i ω}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real {ω | ε ≤ ∑ i, X i ω} + μ.real {ω | ε ≤ ∑ i, -X i ω} := measureReal_union_le _ _
      _ ≤ _ := by linarith
  · -- `M < 0` is only possible with no summands
    push Not at hM0
    have hι : IsEmpty ι := by
      refine ⟨fun i => ?_⟩
      obtain ⟨ω, hω⟩ := (hM i).exists
      linarith [abs_nonneg (X i ω)]
    have : {ω | ε < |∑ i, X i ω|} = ∅ := by
      ext ω; simp [Finset.univ_eq_empty, not_lt.mpr hε.le]
    rw [this, measureReal_empty]
    positivity

/-- Hansen, (B.41), p. 983, **Bernstein's inequality for vectors**: for independent random
vectors `Xᵢ = (X₁ᵢ, …, Xₘᵢ)'` with `E Xᵢ = 0`, `|Xⱼᵢ| ≤ M < ∞` and `σ² ≥ maxⱼ ∑ᵢ E Xⱼᵢ²`, for all
`ε > 0`, `P[‖∑ Xᵢ‖ > ε] ≤ 2m exp(-ε²/(4m²σ² + 4mMε))`. -/
theorem eq_B_41 {m : ℕ} (hm : 0 < m) {X : ι → Ω → Fin m → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {M : ℝ}
    (hM : ∀ i j, ∀ᵐ ω ∂μ, |X i ω j| ≤ M) {σ2 : ℝ}
    (hσ : ∀ j, ∑ i, ∫ ω, X i ω j ^ 2 ∂μ ≤ σ2) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < vnorm (∑ i, X i ω)} ≤
      2 * m * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
  have := hX.isProbabilityMeasure
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcomp : ∀ j : Fin m, iIndepFun (fun i ω => X i ω j) μ := fun j =>
    hX.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)
  have hsub : {ω | ε < vnorm (∑ i, X i ω)} ⊆ ⋃ j ∈ (univ : Finset (Fin m)),
      {ω | ε / m < |∑ i, X i ω j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ, exists_true_left] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h9 := eq_B_9 (∑ i, X i ω)
    have : ∑ j, |(∑ i, X i ω) j| ≤ ∑ _j : Fin m, ε / m := sum_le_sum fun j _ => by
      simpa [Finset.sum_apply] using hcon j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hmR.ne'] at this
    linarith
  have hj : ∀ j : Fin m, μ.real {ω | ε / m < |∑ i, X i ω j|} ≤
      2 * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
    intro j
    have h := eq_B_40 (hcomp j) (fun i => (measurable_pi_apply j).comp (hXm i)) (hX0 · j)
      (hM · j) (hσ j) (div_pos hε hmR)
    refine h.trans (le_of_eq ?_)
    congr 3
    field_simp
  calc μ.real {ω | ε < vnorm (∑ i, X i ω)}
      ≤ μ.real (⋃ j ∈ (univ : Finset (Fin m)), {ω | ε / m < |∑ i, X i ω j|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (univ : Finset (Fin m)), μ.real {ω | ε / m < |∑ i, X i ω j|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin m, 2 * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) :=
        sum_le_sum fun j _ => hj j
    _ = 2 * m * exp (-(ε ^ 2 / (4 * m ^ 2 * σ2 + 4 * m * M * ε))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Hansen, proof of (B.40), p. 990: with `t = ε/(2σ² + 2Mε)`, `εt/2 = ε²/(4σ² + 4Mε)`, the
exponent of (B.54). -/
theorem bernstein_exponent (σ2 M ε : ℝ) :
    ε * (ε / (2 * σ2 + 2 * M * ε)) / 2 = ε ^ 2 / (4 * σ2 + 4 * M * ε) := by
  have h4 : 4 * σ2 + 4 * M * ε = 2 * (2 * σ2 + 2 * M * ε) := by ring
  rw [h4, mul_div_assoc', div_div, sq, mul_comm (2 * σ2 + 2 * M * ε) 2]

/-- Hansen, proof of (B.40), p. 990, as printed: `exp(-εt/2) = exp(-ε²/(4σ² + 4Mε/3))` is false;
at `σ² = M = ε = 1` the exponents are `1/8` and `3/16`. -/
theorem bernstein_printed_false : ¬ ∀ σ2 M ε : ℝ, 0 < σ2 → 0 < M → 0 < ε →
    ε * (ε / (2 * σ2 + 2 * M * ε)) / 2 = ε ^ 2 / (4 * σ2 + 4 * M * ε / 3) := by
  intro h
  have := h 1 1 1 one_pos one_pos one_pos
  norm_num at this

end Econometrics.Inequalities
