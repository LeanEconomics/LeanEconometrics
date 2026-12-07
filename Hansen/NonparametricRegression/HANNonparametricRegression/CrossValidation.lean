/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Cross-validation is unbiased for the IMSE (Theorem 19.7)

Hansen, *Econometrics* (2022), §19.12, Theorem 19.7 (p. 686) and its proof (p. 702).

The sample `(Xᵢ, eᵢ)`, `i = 0, …, n` (`n + 1` observations), is i.i.d. with law `μ` on
`ℝ × ℝ`: the probability space is `∏ μ` on `Fin (n + 1) → ℝ × ℝ`, and `Yᵢ = m(Xᵢ) + eᵢ`. A
nonparametric estimator is any measurable rule `est(s, x)` computed from a sample `s` of size
`n` (NW, LL and LP all qualify); the leave-one-out estimate at `Xᵢ` applies it to the other `n`
observations. With `E[e | X] = 0` (in the form `E[φ(X)e] = 0`) and a weight `w ≥ 0`,

`E[CV(h)] = σ² + IMSE_{n}` (`theorem_19_7`),

where `σ² = E[e²w(X)]` and `IMSE_n = E∫(est(s, x) − m(x))²w(x)dF(x)` is the integrated MSE of
the estimator from `n` observations (`imse`): the book's (19.12) with `n + 1` observations in
place of `n`. The proof is the book's: the cross term vanishes because the leave-one-out
estimate is independent of `(Xᵢ, eᵢ)` (`measurePreserving_piFinSuccAbove`), and the squared
estimation error integrates to the IMSE.
-/

open MeasureTheory Filter

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- The integrated mean squared error of an estimator from `n` observations,
`IMSE = E ∫ (est(s, x) − m(x))² w(x) dF(x)` (p. 685), with `F` the law of `X`. -/
noncomputable def imse (μ : Measure (ℝ × ℝ)) (est : (Fin n → ℝ × ℝ) → ℝ → ℝ) (m w : ℝ → ℝ) :
    ℝ :=
  ∫ s, ∫ z, (m z.1 - est s z.1) ^ 2 * w z.1 ∂μ ∂(Measure.pi fun _ : Fin n => μ)

/-- Hansen, (19.11), p. 685, for a generic estimator: the cross-validation criterion
`CV = (n + 1)⁻¹ Σᵢ (Yᵢ − est(sample without i, Xᵢ))² w(Xᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`. -/
noncomputable def cvGen (est : (Fin n → ℝ × ℝ) → ℝ → ℝ) (m w : ℝ → ℝ)
    (ω : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  (∑ i, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 *
    w (ω i).1) / (n + 1)

/-- The expectation of one leave-one-out term (proof of Theorem 19.7, (19.35)). -/
theorem cv_term (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (est : (Fin n → ℝ × ℝ) → ℝ → ℝ)
    (hest : Measurable fun p : (Fin n → ℝ × ℝ) × ℝ => est p.1 p.2) {m w : ℝ → ℝ}
    (hm : Measurable m) (hw : Measurable w) (hw0 : ∀ v, 0 ≤ w v)
    (hmean : ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : ℝ × ℝ => φ z.1 * z.2) μ →
      ∫ z, φ z.1 * z.2 ∂μ = 0)
    (he2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1) μ)
    (hest2 : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1) (μ.prod (Measure.pi fun _ : Fin n => μ)))
    (i : Fin (n + 1)) :
    ∫ ω, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 * w (ω i).1
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ z, z.2 ^ 2 * w z.1 ∂μ + imse μ est m w := by
  set ν := Measure.pi fun _ : Fin n => μ with hν
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  set G : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => (p.1.2 + m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1 with hG
  have hGm : Measurable G :=
    ((((measurable_fst.snd).add (hm.comp measurable_fst.fst)).sub
      (hest.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).mul
      (hw.comp measurable_fst.fst)
  have hcomp : ∫ ω, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 *
      w (ω i).1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ p, G p ∂(μ.prod ν) := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) G]
    rfl
  rw [hcomp]
  -- the three pieces
  set A : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun p => p.1.2 ^ 2 * w p.1.1 with hA
  set C : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1 with hC
  set D : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => 2 * (p.1.2 * ((m p.1.1 - est p.2 p.1.1) * w p.1.1)) with hD
  have hAi : Integrable A (μ.prod ν) := by
    have := he2.comp_fst (ν := ν)
    exact this
  have hDm : Measurable D := measurable_const.mul ((measurable_fst.snd).mul
    (((hm.comp measurable_fst.fst).sub (hest.comp (measurable_snd.prodMk
      measurable_fst.fst))).mul (hw.comp measurable_fst.fst)))
  have hDi : Integrable D (μ.prod ν) := by
    refine (hAi.add hest2).mono' hDm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hw' := hw0 p.1.1
    change |D p| ≤ A p + C p
    simp only [hD, hA, hC]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw', abs_two]
    nlinarith [mul_nonneg (sq_nonneg (|p.1.2| - |m p.1.1 - est p.2 p.1.1|)) hw', sq_abs p.1.2,
      sq_abs (m p.1.1 - est p.2 p.1.1)]
  have hsplit : G = fun p => A p + C p + D p := by
    funext p; simp only [hG, hA, hC, hD]; ring
  have hAC : Integrable (fun p => A p + C p) (μ.prod ν) := hAi.add hest2
  have hGs : ∫ p, G p ∂(μ.prod ν) = ∫ p, (A p + C p + D p) ∂(μ.prod ν) := by rw [hsplit]
  rw [hGs, integral_add hAC hDi, integral_add hAi hest2]
  have h1 : ∫ p, A p ∂(μ.prod ν) = ∫ z, z.2 ^ 2 * w z.1 ∂μ := by
    have := integral_fun_fst (μ := μ) (ν := ν) (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1)
    simpa [probReal_univ] using this
  have h2 : ∫ p, C p ∂(μ.prod ν) = imse μ est m w := by
    rw [imse, ← hν, integral_prod_symm _ hest2]
  have h3 : ∫ p, D p ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ hDi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hDi.prod_left_ae] with s hs
    have e : (fun z : ℝ × ℝ => D (z, s)) =
        fun z => 2 * ((fun v => (m v - est s v) * w v) z.1 * z.2) := by
      funext z; simp only [hD]; ring
    rw [e, integral_const_mul]
    rw [e] at hs
    have hφm : Measurable fun v => (m v - est s v) * w v :=
      (hm.sub (hest.comp (measurable_const.prodMk measurable_id))).mul hw
    rw [hmean _ hφm ((hs.const_mul (1 / 2)).congr (Eventually.of_forall fun z => by ring)),
      mul_zero]
    rfl
  rw [h1, h2, h3, add_zero]

/-- **Theorem 19.7** (Hansen, (19.12), p. 686): for an i.i.d. sample of `n + 1` observations,
`E[CV] = σ² + IMSE_n` with `σ² = E[e²w(X)]`. -/
theorem theorem_19_7 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (est : (Fin n → ℝ × ℝ) → ℝ → ℝ)
    (hest : Measurable fun p : (Fin n → ℝ × ℝ) × ℝ => est p.1 p.2) {m w : ℝ → ℝ}
    (hm : Measurable m) (hw : Measurable w) (hw0 : ∀ v, 0 ≤ w v)
    (hmean : ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : ℝ × ℝ => φ z.1 * z.2) μ →
      ∫ z, φ z.1 * z.2 ∂μ = 0)
    (he2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1) μ)
    (hest2 : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1) (μ.prod (Measure.pi fun _ : Fin n => μ))) :
    ∫ ω, cvGen est m w ω ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ z, z.2 ^ 2 * w z.1 ∂μ + imse μ est m w := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ
  have hmp := fun i => measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hint : ∀ i : Fin (n + 1), Integrable (fun ω : Fin (n + 1) → ℝ × ℝ =>
      ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 * w (ω i).1) P :=
    fun i => by
      have hAi : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => p.1.2 ^ 2 * w p.1.1)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) := he2.comp_fst _
      have hG : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
          (p.1.2 + m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
        refine ((hAi.add hest2).const_mul 2).mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (((((measurable_fst.snd).add (hm.comp measurable_fst.fst)).sub
            (hest.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).mul
            (hw.comp measurable_fst.fst)).aestronglyMeasurable
        · have hw' := hw0 p.1.1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw')]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (p.1.2 - (m p.1.1 - est p.2 p.1.1)), mul_nonneg
            (sq_nonneg (p.1.2 - (m p.1.1 - est p.2 p.1.1))) hw']
      rw [← (hmp i).map_eq] at hG
      exact hG.comp_measurable (hmp i).measurable
  unfold cvGen
  rw [integral_div, integral_finsetSum _ fun i _ => hint i]
  rw [Finset.sum_congr rfl fun i _ => cv_term μ est hest hm hw hw0 hmean he2 hest2 i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end Hansen.NonparametricRegression
