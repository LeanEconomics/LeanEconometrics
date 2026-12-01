/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.CLT
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The Lindeberg–Feller central limit theorem for triangular arrays (Hansen §6.4, p. 158;
Hayashi Appendix 2.A, p. 165)

Row `n` of a triangular array is a finite family `Xₙₖ` (`k` in a finite type `ιₙ`, e.g.
`Fin rₙ`) of independent, square-integrable, mean-zero real random variables under a probability
measure `Pₙ`. If the row variances `Σₖ E Xₙₖ²` converge to `v` and the **Lindeberg condition**
`Σₖ E[Xₙₖ² 1{|Xₙₖ| ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Xₙₖ →d N(0, v)`.

The proof is the classical characteristic-function argument (no martingale theory: the
martingale-array CLT of `LimitTheorems` needs one filtration across all rows and almost sure
hypotheses, which an array of independent rows does not supply).

* `lindeberg_norm_exp_remainder_le`: `|e^{iy} − 1 − iy + y²/2| ≤ 4|y|³` and `≤ 4y²`.
* `lindeberg_norm_prod_sub_prod_le`: `|Π aₖ − Π bₖ| ≤ Σ |aₖ − bₖ|` for `|aₖ|, |bₖ| ≤ 1`.
* `lindeberg_norm_charFun_sub_le`: for mean zero and variance `σ²`,
  `|φ(t) − (1 − t²σ²/2)| ≤ 4(|t|³ ε σ² + t² E[X² 1{|X| ≥ ε}])`.
* `lindeberg_variance_le`: `σ² ≤ ε² + E[X² 1{|X| ≥ ε}]` (so the Lindeberg condition makes the
  largest variance in a row negligible).
* `lindeberg_clt`: the Lindeberg–Feller theorem (any limit variance `v ≥ 0`, rows of any finite
  size, a different probability measure for each row).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second-order Taylor remainder of `e^{iy}`: `|e^{iy} − (1 + iy − y²/2)| ≤ 4|y|³` and
`≤ 4y²` for every real `y`. -/
theorem lindeberg_norm_exp_remainder_le (y : ℝ) :
    ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * |y| ^ 3 ∧
      ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * y ^ 2 := by
  have hnorm : ‖(y : ℂ) * I‖ = |y| := by simp
  rcases le_or_gt |y| 1 with hy | hy
  · have hb := Complex.exp_bound (x := (y : ℂ) * I) (by rw [hnorm]; exact hy) (n := 3)
      (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, ((y : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + y * I - ((y ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add, mul_pow,
        I_sq]
      push_cast
      ring
    rw [hsum, hnorm] at hb
    have h3 : |y| ^ 3 * (((3 : ℕ).succ : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) ≤
        |y| ^ 3 := by
      have : (((3 : ℕ).succ : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) ≤ 1 := by
        norm_num [Nat.factorial]
      exact mul_le_of_le_one_right (by positivity) this
    have hab : |y| ^ 3 ≤ y ^ 2 := by
      rw [← sq_abs y, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hy
    have h0 : 0 ≤ |y| ^ 3 := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h1 : ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖ ≤ 4 * y ^ 2 := by
      have hy2 : 1 ≤ y ^ 2 := by
        rw [← sq_abs]; nlinarith
      have hya : |y| ≤ y ^ 2 := by
        rw [← sq_abs]; nlinarith
      calc ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ))‖
          ≤ ‖Complex.exp (y * I)‖ + ‖(1 : ℂ)‖ + ‖(y : ℂ) * I‖ + ‖((y ^ 2 / 2 : ℝ) : ℂ)‖ := by
            have e : Complex.exp (y * I) - (1 + y * I - (y ^ 2 / 2 : ℝ)) =
                Complex.exp (y * I) - 1 - y * I + ((y ^ 2 / 2 : ℝ) : ℂ) := by ring
            rw [e]
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
            exact norm_sub_le _ _
        _ = 1 + 1 + |y| + y ^ 2 / 2 := by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one, hnorm, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)]
        _ ≤ 4 * y ^ 2 := by nlinarith
    refine ⟨h1.trans ?_, h1⟩
    have : y ^ 2 ≤ |y| ^ 3 := by
      rw [← sq_abs y, pow_succ]
      exact le_mul_of_one_le_right (by positivity) hy.le
    linarith

/-- `|Π aₖ − Π bₖ| ≤ Σ |aₖ − bₖ|` for complex numbers with `|aₖ|, |bₖ| ≤ 1`. -/
theorem lindeberg_norm_prod_sub_prod_le {κ : Type*} (s : Finset κ) (a b : κ → ℂ)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hA : ‖∏ k ∈ s, a k‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => ha k
    have e : a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k =
        (a j - b j) * ∏ k ∈ s, a k + b j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) := by ring
    rw [e]
    calc ‖(a j - b j) * ∏ k ∈ s, a k + b j * (∏ k ∈ s, a k - ∏ k ∈ s, b k)‖
        ≤ ‖a j - b j‖ * 1 + 1 * ∑ k ∈ s, ‖a k - b k‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; gcongr
          · rw [norm_mul]; gcongr; exact hb j
      _ = _ := by ring

/-- For `0 ≤ u ≤ 1`, `|(1 − u) − e^{−u}| ≤ u²`. -/
theorem lindeberg_abs_one_sub_sub_exp_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(1 - u) - Real.exp (-u)| ≤ u ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
  rw [abs_sub_comm, show Real.exp (-u) - (1 - u) = Real.exp (-u) - 1 - -u by ring]
  simpa using h

/-- The pointwise Lindeberg split: `|e^{ity} − 1 − ity + t²y²/2| ≤ 4(|t|³ ε y² + t² y² 1{|y| ≥ ε})`
for `ε > 0`. -/
theorem lindeberg_remainder_le_split (t y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖Complex.exp ((t * y : ℝ) * I) - (1 + (t * y : ℝ) * I - ((t * y) ^ 2 / 2 : ℝ))‖ ≤
      4 * (|t| ^ 3 * ε * y ^ 2 + t ^ 2 * {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) y) := by
  obtain ⟨h3, h2⟩ := lindeberg_norm_exp_remainder_le (t * y)
  have hA : 0 ≤ |t| ^ 3 * ε * y ^ 2 := by positivity
  by_cases hy : ε ≤ |y|
  · rw [Set.indicator_of_mem (show y ∈ {x : ℝ | ε ≤ |x|} from hy)]
    calc _ ≤ 4 * (t * y) ^ 2 := h2
      _ ≤ _ := by nlinarith
  · rw [Set.indicator_of_notMem (show y ∉ {x : ℝ | ε ≤ |x|} from hy), mul_zero, add_zero]
    refine h3.trans ?_
    have hy' : |y| ≤ ε := (not_le.1 hy).le
    rw [abs_mul, mul_pow, ← sq_abs y, show |y| ^ 3 = |y| * |y| ^ 2 by ring]
    have : |t| ^ 3 * (|y| * |y| ^ 2) ≤ |t| ^ 3 * (ε * |y| ^ 2) := by
      gcongr
    nlinarith

/-- Hansen, §6.4, p. 158 (the Taylor step of the Lindeberg CLT): for a square-integrable `X` with
mean zero and variance `σ² = E X²`, and any `ε > 0`,
`|φ_X(t) − (1 − t²σ²/2)| ≤ 4(|t|³ ε σ² + t² E[X² 1{|X| ≥ ε}])`. -/
theorem lindeberg_norm_charFun_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL2 : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ‖charFun (P.map X) t - ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ)‖ ≤
      4 * (|t| ^ 3 * ε * ∫ ω, X ω ^ 2 ∂P +
        t ^ 2 * ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω) ∂P) := by
  have hint1 : Integrable X P := hL2.integrable one_le_two
  have hint2 : Integrable (fun ω => X ω ^ 2) P := hL2.integrable_sq
  have hS : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint3 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) P := by
    have : (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) =
        (X ⁻¹' {x : ℝ | ε ≤ |x|}).indicator (fun ω => X ω ^ 2) := by
      funext ω; simp [Set.indicator]
    rw [this]
    exact hint2.indicator (hX hS)
  have hcont : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
  have hcf : charFun (P.map X) t = ∫ ω, Complex.exp ((t * X ω : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map hX.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext ω
    push_cast
    ring_nf
  set pol : Ω → ℂ := fun ω => 1 + (t * X ω : ℝ) * I - ((t * X ω) ^ 2 / 2 : ℝ) with hpol
  have hpolint : Integrable pol P := by
    refine ((integrable_const (1 : ℂ)).add ?_).sub ?_
    · exact ((hint1.const_mul t).ofReal (𝕜 := ℂ)).mul_const I
    · exact (((hint2.const_mul (t ^ 2 / 2)).congr (ae_of_all _ fun ω =>
        show t ^ 2 / 2 * X ω ^ 2 = (t * X ω) ^ 2 / 2 by ring)).ofReal (𝕜 := ℂ))
  have hpolval : ∫ ω, pol ω ∂P = ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ) := by
    have i1 : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) * I) P :=
      ((hint1.const_mul t).ofReal (𝕜 := ℂ)).mul_const I
    have i2 : Integrable (fun ω => (((t * X ω) ^ 2 / 2 : ℝ) : ℂ)) P :=
      (((hint2.const_mul (t ^ 2 / 2)).congr (ae_of_all _ fun ω =>
        show t ^ 2 / 2 * X ω ^ 2 = (t * X ω) ^ 2 / 2 by ring)).ofReal (𝕜 := ℂ))
    have i01 : Integrable (fun ω => 1 + ((t * X ω : ℝ) : ℂ) * I) P :=
      (integrable_const _).add i1
    simp only [hpol]
    rw [integral_sub i01 i2, integral_add (integrable_const _) i1,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_const,
      integral_const_mul]
    have e2 : ∫ ω, (t * X ω) ^ 2 / 2 ∂P = t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
      rw [integral_div, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    rw [h0, e2]
    simp
  have hexpint : Integrable (fun ω => Complex.exp ((t * X ω : ℝ) * I)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Complex.continuous_exp.comp ((continuous_ofReal.comp continuous_id).mul
        continuous_const)).comp_aestronglyMeasurable
        ((measurable_const.mul hX).aemeasurable.aestronglyMeasurable)
    · rw [Complex.norm_exp_ofReal_mul_I]
  rw [hcf, ← hpolval, ← integral_sub hexpint hpolint]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbint : Integrable (fun ω => 4 * (|t| ^ 3 * ε * X ω ^ 2 +
      t ^ 2 * {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω))) P :=
    ((hint2.const_mul _).add (hint3.const_mul _)).const_mul 4
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hbint
    (ae_of_all _ fun ω => lindeberg_remainder_le_split t (X ω) hε)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hint2.const_mul _) (hint3.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Hansen, §6.4, p. 158: under the Lindeberg truncation, a variance is at most
`ε² + E[X² 1{|X| ≥ ε}]`. -/
theorem lindeberg_variance_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL2 : MemLp X 2 P) (ε : ℝ) :
    ∫ ω, X ω ^ 2 ∂P ≤ ε ^ 2 + ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω) ∂P := by
  have hint2 : Integrable (fun ω => X ω ^ 2) P := hL2.integrable_sq
  have hS : MeasurableSet {x : ℝ | ε ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint3 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) P := by
    have : (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) =
        (X ⁻¹' {x : ℝ | ε ≤ |x|}).indicator (fun ω => X ω ^ 2) := by
      funext ω; simp [Set.indicator]
    rw [this]
    exact hint2.indicator (hX hS)
  calc ∫ ω, X ω ^ 2 ∂P
      ≤ ∫ ω, (ε ^ 2 + {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X ω)) ∂P := by
        refine integral_mono hint2 ((integrable_const _).add hint3) fun ω => ?_
        by_cases hy : ε ≤ |X ω|
        · rw [Set.indicator_of_mem (show X ω ∈ {x : ℝ | ε ≤ |x|} from hy)]
          nlinarith [sq_nonneg ε]
        · rw [Set.indicator_of_notMem (show X ω ∉ {x : ℝ | ε ≤ |x|} from hy), add_zero]
          rw [← sq_abs (X ω)]
          have h1 : |X ω| < ε := not_le.1 hy
          nlinarith [abs_nonneg (X ω)]
    _ = _ := by
        rw [integral_add (integrable_const _) hint3, integral_const]
        simp

/-- The deterministic core of the Lindeberg–Feller theorem: if `‖aₖ‖ ≤ 1`, `σₖ² ≥ 0`,
`‖aₖ − (1 − t²σₖ²/2)‖ ≤ 4(|t|³ ε σₖ² + t² ℓₖ)` and `σₖ² ≤ ε² + ℓ`,
`Σ ℓₖ = ℓ`, `t²(ε² + ℓ)/2 ≤ 1`, then
`|Π aₖ − e^{−t² Σσₖ²/2}| ≤ 4(|t|³ ε Σσₖ² + t² ℓ) + t²(ε² + ℓ)/2 · t² Σσₖ²/2`. -/
theorem lindeberg_prod_bound {κ : Type*} [Fintype κ] (a : κ → ℂ) (σ2 ℓ : κ → ℝ) (t ε : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hσ0 : ∀ k, 0 ≤ σ2 k)
    (hak : ∀ k, ‖a k - ((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ)‖ ≤ 4 * (|t| ^ 3 * ε * σ2 k + t ^ 2 * ℓ k))
    (hσℓ : ∀ k, σ2 k ≤ ε ^ 2 + ∑ j, ℓ j) (hm : t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 ≤ 1) :
    ‖∏ k, a k - ((Real.exp (-(t ^ 2 * (∑ k, σ2 k) / 2)) : ℝ) : ℂ)‖ ≤
      4 * (|t| ^ 3 * ε * ∑ k, σ2 k + t ^ 2 * ∑ k, ℓ k) +
        t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 * (t ^ 2 * (∑ k, σ2 k) / 2) := by
  set m := t ^ 2 * (ε ^ 2 + ∑ j, ℓ j) / 2 with hmdef
  set b : κ → ℂ := fun k => ((Real.exp (-(t ^ 2 * σ2 k / 2)) : ℝ) : ℂ) with hb
  have hu0 : ∀ k, 0 ≤ t ^ 2 * σ2 k / 2 := fun k => by have := hσ0 k; positivity
  have hum : ∀ k, t ^ 2 * σ2 k / 2 ≤ m := fun k => by
    rw [hmdef]
    have := hσℓ k
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    have := mul_le_mul_of_nonneg_left this ht
    linarith
  have hbn : ∀ k, ‖b k‖ ≤ 1 := fun k => by
    simp only [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [hu0 k])
  have hprod : ∏ k, b k = ((Real.exp (-(t ^ 2 * (∑ k, σ2 k) / 2)) : ℝ) : ℂ) := by
    simp only [hb]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  rw [← hprod]
  have hcb : ∀ k, ‖((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ) - b k‖ ≤ m * (t ^ 2 * σ2 k / 2) := fun k => by
    simp only [hb]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (lindeberg_abs_one_sub_sub_exp_le (hu0 k) ((hum k).trans hm)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hum k) (hu0 k)
  calc ‖∏ k, a k - ∏ k, b k‖ ≤ ∑ k, ‖a k - b k‖ :=
        lindeberg_norm_prod_sub_prod_le _ a b ha hbn
    _ ≤ ∑ k, (4 * (|t| ^ 3 * ε * σ2 k + t ^ 2 * ℓ k) + m * (t ^ 2 * σ2 k / 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ‖a k - b k‖ ≤ ‖a k - ((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ)‖ +
              ‖((1 - t ^ 2 * σ2 k / 2 : ℝ) : ℂ) - b k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := add_le_add (hak k) (hcb k)
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- **The Lindeberg–Feller central limit theorem** (Hansen, Theorem 6.4, p. 158, scalar case;
Hayashi, Appendix 2.A, p. 165). Let row `n` of a triangular array be independent real random
variables `Xₙₖ`, `k ∈ ιₙ` (a finite type), under a probability measure `Pₙ`, measurable, square
integrable, with `E Xₙₖ = 0`. If `Σₖ E Xₙₖ² → v` and the Lindeberg condition
`Σₖ E[Xₙₖ² 1{|Xₙₖ| ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Xₙₖ →d N(0, v)`. -/
theorem lindeberg_clt {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {P : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n k, Measurable (X n k)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n k, MemLp (X n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, X n k ω ∂(P n) = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∑ k, ∫ ω, X n k ω ^ 2 ∂(P n)) atTop (𝓝 v))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
      (X n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, X n k ω) atTop id P (gaussianReal 0 v.toNNReal) := by
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n =>
    Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Finset.measurable_sum _ fun k _ => hX n k).aemeasurable) aemeasurable_id
    fun t => ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have htarget : Complex.exp (t * ((0 : ℝ) : ℂ) * I - ((v.toNNReal : ℝ) : ℂ) * t ^ 2 / 2) =
      ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ hv0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [htarget]
  set s : ℕ → ℝ := fun n => ∑ k, ∫ ω, X n k ω ^ 2 ∂(P n) with hsdef
  set L : ℝ → ℕ → ℝ := fun ε n => ∑ k, ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
      (X n k ω) ∂(P n) with hLdef
  have hprod : ∀ n, charFun ((P n).map fun ω => ∑ k, X n k ω) t =
      ∏ k, charFun ((P n).map (X n k)) t := fun n => by
    rw [(hind n).charFun_map_fun_sum_eq_prod (fun k => (hX n k).aemeasurable),
      Finset.prod_apply]
  simp_rw [hprod]
  -- the bound for one row
  have hrow : ∀ n {ε : ℝ}, 0 < ε → t ^ 2 * (ε ^ 2 + L ε n) / 2 ≤ 1 →
      ‖∏ k, charFun ((P n).map (X n k)) t - ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)‖ ≤
        4 * (|t| ^ 3 * ε * s n + t ^ 2 * L ε n) +
          t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) := by
    intro n ε hε hm
    exact lindeberg_prod_bound (fun k => charFun ((P n).map (X n k)) t)
      (fun k => ∫ ω, X n k ω ^ 2 ∂(P n))
      (fun k => ∫ ω, {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (X n k ω) ∂(P n)) t ε
      (fun k => norm_charFun_le_one _) (fun k => integral_nonneg fun ω => sq_nonneg _)
      (fun k => lindeberg_norm_charFun_sub_le (hX n k) (hL2 n k) (h0 n k) t hε)
      (fun k => (lindeberg_variance_le (hX n k) (hL2 n k) ε).trans (add_le_add le_rfl
        (Finset.single_le_sum (f := fun j => ∫ ω, {x : ℝ | ε ≤ |x|}.indicator
          (fun x => x ^ 2) (X n j ω) ∂(P n)) (fun j _ => integral_nonneg fun ω =>
            Set.indicator_nonneg (fun x _ => sq_nonneg x) _) (Finset.mem_univ k)))) hm
  -- the Gaussian factor converges
  have hgauss : Tendsto (fun n => ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine (Real.continuous_exp.tendsto _).comp ?_
    exact (((hv.const_mul (t ^ 2)).div_const 2).neg)
  rw [Metric.tendsto_atTop]
  intro η hη
  set B := v + 1 with hB
  set K1 := 4 * |t| ^ 3 * B + t ^ 4 * B / 4 + 1 with hK1
  set K2 := 4 * t ^ 2 + t ^ 4 * B / 4 + 1 with hK2
  have hB0 : 0 < B := by linarith
  have hK1p : 0 < K1 := by positivity
  have hK2p : 0 < K2 := by positivity
  set ε := min (min 1 (1 / (t ^ 2 + 1))) (η / (4 * K1)) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεt : ε ≤ 1 / (t ^ 2 + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε ≤ η / (4 * K1) := min_le_right _ _
  set δ := min (1 / (t ^ 2 + 1)) (η / (4 * K2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hev1 : ∀ᶠ n in atTop, s n ≤ B := (hv.eventually (gt_mem_nhds (by linarith))).mono
    fun n h => h.le
  have hev2 : ∀ᶠ n in atTop, L ε n < δ := (hlin ε hε0).eventually (gt_mem_nhds hδ0)
  have hev3 : ∀ᶠ n in atTop, dist ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ)
      ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ) < η / 4 :=
    (Metric.tendsto_nhds.1 hgauss) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsB, hLδ, hG⟩ := hN n hn
  have hs0 : 0 ≤ s n := Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  have hL0 : 0 ≤ L ε n := Finset.sum_nonneg fun k _ =>
    integral_nonneg fun ω => Set.indicator_nonneg (fun x _ => sq_nonneg x) _
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have htε : t ^ 2 * ε ≤ 1 := by
    have h1 : t ^ 2 * ε ≤ t ^ 2 * (1 / (t ^ 2 + 1)) := mul_le_mul_of_nonneg_left hεt ht2
    have h2 : t ^ 2 * (1 / (t ^ 2 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have htL : t ^ 2 * L ε n ≤ 1 := by
    have h1 : t ^ 2 * L ε n ≤ t ^ 2 * (1 / (t ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (hLδ.le.trans (min_le_left _ _)) ht2
    have h2 : t ^ 2 * (1 / (t ^ 2 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have hm : t ^ 2 * (ε ^ 2 + L ε n) / 2 ≤ 1 := by nlinarith
  have hbound := hrow n hε0 hm
  rw [dist_eq_norm]
  have htri := norm_sub_le_norm_sub_add_norm_sub (∏ k, charFun ((P n).map (X n k)) t)
    ((Real.exp (-(t ^ 2 * s n / 2)) : ℝ) : ℂ) ((Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ)
  rw [dist_eq_norm] at hG
  -- the explicit bound is below `η / 4 + η / 4`
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have hpart1 : 4 * (|t| ^ 3 * ε * s n + t ^ 2 * L ε n) +
      t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) ≤ ε * K1 + L ε n * K2 := by
    have e1 : |t| ^ 3 * ε * s n ≤ |t| ^ 3 * ε * B := by
      have := mul_nonneg ht3 hε0.le
      exact mul_le_mul_of_nonneg_left hsB this
    have e2 : t ^ 2 * (ε ^ 2 + L ε n) / 2 * (t ^ 2 * s n / 2) ≤
        t ^ 4 * B / 4 * (ε + L ε n) := by
      have hsq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      have : t ^ 2 * (ε ^ 2 + L ε n) * (t ^ 2 * s n) ≤ t ^ 2 * (ε + L ε n) * (t ^ 2 * B) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left hsB ht2) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) ht2
      rw [hsq]
      nlinarith
    rw [hK1, hK2]
    nlinarith
  have hpart2 : ε * K1 + L ε n * K2 < η / 4 + η / 4 := by
    have a1 : ε * K1 ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_right hεη hK1p.le
      rw [div_mul_eq_mul_div, mul_comm 4 K1, ← div_div, mul_div_assoc, div_self hK1p.ne',
        mul_one] at this
      linarith
    have a2 : L ε n * K2 < η / 4 := by
      have hlt : L ε n < η / (4 * K2) := lt_of_lt_of_le hLδ (min_le_right _ _)
      have := mul_lt_mul_of_pos_right hlt hK2p
      rw [div_mul_eq_mul_div, mul_comm 4 K2, ← div_div, mul_div_assoc, div_self hK2p.ne',
        mul_one] at this
      linarith
    linarith
  linarith

end Econometrics.Asymptotics
