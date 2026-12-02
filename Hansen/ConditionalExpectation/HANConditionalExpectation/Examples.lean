/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.Applications
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Instances and counterexamples

Hansen, *Econometrics* (2022), Chapter 2: the concrete distributions the text uses, which also
show that the hypothesis bundles are satisfiable.

Proved:
* standard normal moments: `E[Z] = 0`, `E[Z²] = 1`, `E[Z³] = 0`, `E[Z⁴] > 1`, and `Z² ≠ 1`
  almost surely;
* **Assumption 2.1 holds for a jointly Gaussian `(Y, X)`** (`assumption21_gaussian`: `X = (Z₁, 1)`,
  `Y = Z₁ + Z₂`, independent standard normals), whose CEF is linear and equals the best linear
  predictor (`gaussian_cef_eq_blp`);
* §2.28 (p. 46–47): for `Y = X + X²`, `X ∼ N(0, 1)` (non-Gaussian `(Y, X)`, Assumption 2.1 holds),
  the best linear predictor is `X + 1`, the projection error `X² − 1` is uncorrelated with `X`
  but is not a CEF error, and the CEF `X + X²` differs from the best linear predictor
  (`nonlinear_cef_*`);
* §2.8 (pp. 23–24): `e = Xu` with `X, u` independent `N(0, 1)` is mean independent of `X` but
  not independent of `X` (`mean_indep_not_indep`), and is heteroskedastic, while `Y = X + u`
  is homoskedastic (instances of Definitions 2.3–2.4);
* Theorem 2.3 as printed is false: `E|g(X)| < ∞` does not make `E[g(X)Y]` finite
  (`theorem_2_3_printed_false`);
* §2.26: the regression fallacy (`regression_fallacy`); §2.24: the short and medium biases
  cannot be ranked (`ovb_cannot_rank`).
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory Matrix

/-- Powers of a standard normal variable are integrable. -/
theorem gauss_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal)
      (ENNReal.natCast_ne_top n)).integrable_norm_pow hn.ne'
    refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp [norm_pow]

/-- Powers of a standard normal variable are square integrable. -/
theorem gauss_memLp_pow (n : ℕ) : MemLp (fun x : ℝ => x ^ n) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine (gauss_integrable_pow (n * 2)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [pow_mul]

/-- `E[Z] = 0` for `Z ∼ N(0, 1)`. -/
theorem gauss_mean : ∫ x, x ∂(gaussianReal 0 1) = 0 :=
  integral_id_gaussianReal

/-- `E[Z²] = 1` for `Z ∼ N(0, 1)`. -/
theorem gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (by simpa using gauss_memLp_pow 1)] at h
  simp only [Pi.pow_apply] at h
  rw [gauss_mean] at h
  simpa using h

/-- `E[Z³] = 0` for `Z ∼ N(0, 1)` (symmetry). -/
theorem gauss_cube : ∫ x, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h : ∫ x, x ^ 3 ∂(gaussianReal 0 1) = ∫ x, (-x) ^ 3 ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ x, (-x) ^ 3 ∂(gaussianReal 0 1) = -∫ x, x ^ 3 ∂(gaussianReal 0 1) := by
    rw [← integral_neg]
    congr 1
    funext x
    ring
  linarith

/-- `Z² ≠ 1` almost surely for `Z ∼ N(0, 1)` (no atoms). -/
theorem gauss_ae_sq_ne_one : ∀ᵐ x ∂(gaussianReal 0 1), x ^ 2 ≠ 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hfin : ({-1, 1} : Set ℝ).Finite := by simp
  have h0 := hfin.measure_zero (gaussianReal 0 1)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [Set.mem_ofPred_eq, not_not] at hx
  have : (x - 1) * (x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · right; simp; linarith
  · left; linarith

/-- `Z ≠ 0` almost surely for `Z ∼ N(0, 1)`. -/
theorem gauss_ae_ne_zero : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [ae_iff]
  simp

/-- `E[Z⁴] > 1` for `Z ∼ N(0, 1)`: `Z²` is not almost surely constant. -/
theorem gauss_fourth_gt_one : 1 < ∫ x, x ^ 4 ∂(gaussianReal 0 1) := by
  have i4 := gauss_integrable_pow 4
  have i2 := gauss_integrable_pow 2
  have hq : ∫ x, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = ∫ x, x ^ 4 ∂(gaussianReal 0 1) - 1 := by
    have e : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
      funext x; ring
    have i : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) :=
      i4.sub (i2.const_mul 2)
    rw [e, integral_add i (integrable_const 1), integral_sub i4 (i2.const_mul 2),
      integral_const_mul, gauss_sq]
    simp
    ring
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ ∫ x, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := integral_nonneg fun _ => sq_nonneg _
  have h0 : ∫ x, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 0 := by linarith
  have hint : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
    ((gauss_memLp_pow 2).sub (memLp_const 1)).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
  have hbad : ∀ᵐ x ∂(gaussianReal 0 1), False := by
    filter_upwards [hae, gauss_ae_sq_ne_one] with x h1 h2
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h1
    exact h2 h1
  have := (ae_iff.mp hbad)
  simp at this

/-- `E[Z·Z] = 1` for `Z ∼ N(0, 1)`. -/
theorem gauss_mul_self : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  rw [← gauss_sq]
  congr 1
  funext x
  ring

/-- The coordinates of a product of probability measures are independent. -/
theorem prod_indepFun_fst_snd (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

/-- `E[f(Z₁)] = E[f(Z)]` on the product of two standard normal laws. -/
theorem prod_integral_fst (f : ℝ → ℝ) :
    ∫ ω, f ω.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) f (fun _ => 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h
  rw [h]
  simp [Measure.real]

/-- `E[g(Z₂)] = E[g(Z)]` on the product of two standard normal laws. -/
theorem prod_integral_snd (g : ℝ → ℝ) :
    ∫ ω, g ω.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = ∫ x, g x ∂(gaussianReal 0 1) := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun _ => 1) g
  simp only [one_mul, integral_const, smul_eq_mul] at h
  rw [h]
  simp [Measure.real]

/-- A function of the first coordinate of square-integrable law is square integrable on the
product. -/
theorem prod_memLp_fst {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    MemLp (fun ω : ℝ × ℝ => f ω.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  hf.comp_measurePreserving measurePreserving_fst

/-- A function of the second coordinate of square-integrable law is square integrable on the
product. -/
theorem prod_memLp_snd {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    MemLp (fun ω : ℝ × ℝ => f ω.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  hf.comp_measurePreserving measurePreserving_snd

/-- The regressors `X = (Z₁, 1)` of the Gaussian instance. -/
def gaussX (ω : ℝ × ℝ) : Fin 2 → ℝ := ![ω.1, 1]

/-- For `X = (Z₁, 1)`, `Q_XX = I`. -/
theorem gaussX_qXX : qXX ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qXX, gaussX, prod_integral_fst (fun x => x * x), prod_integral_fst (fun x => x),
      gauss_mul_self]

/-- **Assumption 2.1** (Hansen, p. 34) holds for a jointly Gaussian `(Y, X)`: `X = (Z₁, 1)` and
`Y = Z₁ + Z₂` with `Z₁, Z₂` independent standard normals. -/
theorem assumption21_gaussian :
    Assumption21 ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).add
      (prod_memLp_snd (by simpa using gauss_memLp_pow 1))
  · intro i
    fin_cases i
    · exact prod_memLp_fst (by simpa using gauss_memLp_pow 1)
    · simpa [gaussX] using memLp_const (1 : ℝ)
  · rw [gaussX_qXX]
    exact PosDef.one

/-- In the Gaussian instance the projection coefficient is `β = (1, 0)` and the best linear
predictor is `Z₁`. -/
theorem gaussian_blp :
    projCoef ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) = ![1, 0] ∧
      blp ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) =
        fun ω => ω.1 := by
  have hq : qXY ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) =
      ![1, 0] := by
    funext i
    have i1 : Integrable (fun ω : ℝ × ℝ => ω.1 * ω.1)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable_mul
        (prod_memLp_fst (by simpa using gauss_memLp_pow 1))
    have i2 : Integrable (fun ω : ℝ × ℝ => ω.1 * ω.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable_mul
        (prod_memLp_snd (by simpa using gauss_memLp_pow 1))
    have i3 : Integrable (fun ω : ℝ × ℝ => ω.1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable one_le_two
    have i4 : Integrable (fun ω : ℝ × ℝ => ω.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (prod_memLp_snd (by simpa using gauss_memLp_pow 1)).integrable one_le_two
    fin_cases i
    · simp only [qXY, gaussX, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_add]
      rw [integral_add i1 i2, prod_integral_fst (fun x => x * x), gauss_mul_self,
        integral_prod_mul (fun x => x) (fun x => x), gauss_mean]
      simp
    · simp only [qXY, gaussX, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul]
      rw [integral_add i3 i4, prod_integral_fst (fun x => x), prod_integral_snd (fun x => x),
        gauss_mean]
      simp
  have hβ : projCoef ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) =
      ![1, 0] := by
    rw [projCoef, gaussX_qXX, hq, inv_one, one_mulVec]
  refine ⟨hβ, ?_⟩
  funext ω
  simp [blp, hβ, gaussX, dotProduct, Fin.sum_univ_two]

/-- In the jointly Gaussian instance the CEF is linear and equals the best linear predictor:
`E[Y | X] = Z₁ = P[Y | X]`. -/
theorem gaussian_cef_eq_blp :
    cef ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) =ᵐ[
      (gaussianReal 0 1).prod (gaussianReal 0 1)]
      blp ((gaussianReal 0 1).prod (gaussianReal 0 1)) gaussX (fun ω => ω.1 + ω.2) := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hφ : Measurable (fun x : ℝ => (![x, 1] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun i => by
      fin_cases i
      exacts [measurable_id, measurable_const]
  have hXm : Measurable gaussX := hφ.comp measurable_fst
  have hind : IndepFun gaussX Prod.snd P :=
    (prod_indepFun_fst_snd _ _).comp (f := Prod.fst) (φ := fun x : ℝ => (![x, 1] : Fin 2 → ℝ))
      hφ measurable_id
  have h1 : StronglyMeasurable[MeasurableSpace.comap gaussX inferInstance] (fun ω : ℝ × ℝ => ω.1) :=
    cef_comp_stronglyMeasurable gaussX (g := fun v : Fin 2 → ℝ => v 0)
      (measurable_pi_apply 0).stronglyMeasurable
  have i3 : Integrable (fun ω : ℝ × ℝ => ω.1) P :=
    (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable one_le_two
  have i4 : Integrable (fun ω : ℝ × ℝ => ω.2) P :=
    (prod_memLp_snd (by simpa using gauss_memLp_pow 1)).integrable one_le_two
  have hc1 : P[fun ω : ℝ × ℝ => ω.1 | MeasurableSpace.comap gaussX inferInstance] =
      fun ω => ω.1 := condExp_of_stronglyMeasurable hXm.comap_le h1 i3
  have hc2 := indep_cef_mul hXm measurable_snd hind (f := fun _ => (1 : ℝ)) (g := fun x => x)
    stronglyMeasurable_const stronglyMeasurable_id (integrable_const 1) i4
  have hadd := condExp_add i3 i4 (MeasurableSpace.comap gaussX inferInstance) (μ := P)
  rw [(gaussian_blp).2]
  unfold cef at hc2 ⊢
  have e2 : (fun ω : ℝ × ℝ => (1 : ℝ) * ω.2) = fun ω => ω.2 := by funext ω; ring
  rw [e2] at hc2
  have e3 : (fun ω : ℝ × ℝ => ω.1 + ω.2) = (fun ω => ω.1) + fun ω => ω.2 := rfl
  rw [e3]
  filter_upwards [hadd, hc2] with ω ha hb
  rw [ha, Pi.add_apply, hc1, hb, prod_integral_snd (fun x => x), gauss_mean]
  simp

/-- The regressors `X = (Z, 1)` on the line, for §2.28. -/
def lineX (x : ℝ) : Fin 2 → ℝ := ![x, 1]

/-- `X = (Z, 1)` is measurable. -/
theorem lineX_measurable : Measurable lineX :=
  measurable_pi_iff.mpr fun i => by
    fin_cases i
    exacts [measurable_id, measurable_const]

/-- Hansen, §2.28, p. 46: for `X = (Z, 1)`, `Z ∼ N(0, 1)`, `Q_XX = I`. -/
theorem lineX_qXX : qXX (gaussianReal 0 1) lineX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qXX, lineX, gauss_mul_self]

/-- Hansen, §2.28, p. 46: `Y = X + X²` with `X ∼ N(0, 1)` satisfies Assumption 2.1 (a
non-Gaussian `(Y, X)`). -/
theorem nonlinear_cef_assumption21 :
    Assumption21 (gaussianReal 0 1) lineX (fun x => x + x ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa using gauss_memLp_pow 1 : MemLp (fun x : ℝ => x) 2 _).add (gauss_memLp_pow 2)
  · intro i
    fin_cases i
    · simpa [lineX] using gauss_memLp_pow 1
    · simpa [lineX] using memLp_const (1 : ℝ)
  · rw [lineX_qXX]
    exact PosDef.one

/-- Hansen, §2.28, p. 47: the linear projection of `Y = X + X²` on `(X, 1)` is `X + 1`
(coefficients `(1, 1)`), and the projection error is `e = X² − 1`. -/
theorem nonlinear_cef_blp :
    projCoef (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = ![1, 1] ∧
      blp (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = (fun x => x + 1) ∧
      projErr (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = fun x => x ^ 2 - 1 := by
  have i1 : Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) := by
    simpa [sq] using gauss_integrable_pow 2
  have i2 : Integrable (fun x : ℝ => x * x ^ 2) (gaussianReal 0 1) :=
    (gauss_integrable_pow 3).congr (Filter.Eventually.of_forall fun x => by ring)
  have hq : qXY (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = ![1, 1] := by
    funext i
    fin_cases i
    · simp only [qXY, lineX, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_add]
      rw [integral_add i1 i2, gauss_mul_self]
      have : ∫ x, x * x ^ 2 ∂(gaussianReal 0 1) = 0 := by
        have e : (fun x : ℝ => x * x ^ 2) = fun x => x ^ 3 := by funext x; ring
        rw [e, gauss_cube]
      rw [this]
      simp
    · simp only [qXY, lineX, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul]
      rw [integral_add (by simpa using gauss_integrable_pow 1) (gauss_integrable_pow 2),
        gauss_mean, gauss_sq]
      simp
  have hβ : projCoef (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = ![1, 1] := by
    rw [projCoef, lineX_qXX, hq, inv_one, one_mulVec]
  refine ⟨hβ, ?_, ?_⟩
  · funext x
    simp [blp, hβ, lineX, dotProduct, Fin.sum_univ_two]
  · funext x
    simp only [projErr, hβ, lineX, dotProduct, Fin.sum_univ_two]
    simp

/-- Hansen, §2.28, pp. 46–47: the CEF of `Y = X + X²` given `X` is `X + X²` itself. -/
theorem nonlinear_cef_cef :
    cef (gaussianReal 0 1) lineX (fun x => x + x ^ 2) = fun x => x + x ^ 2 := by
  have hg : StronglyMeasurable (fun v : Fin 2 → ℝ => v 0 + v 0 ^ 2) :=
    ((measurable_pi_apply 0).add ((measurable_pi_apply 0).pow_const 2)).stronglyMeasurable
  have hsm := cef_comp_stronglyMeasurable lineX hg
  have hi : Integrable (fun x : ℝ => x + x ^ 2) (gaussianReal 0 1) :=
    nonlinear_cef_assumption21.memLp_Y.integrable one_le_two
  exact condExp_of_stronglyMeasurable lineX_measurable.comap_le hsm hi

/-- Hansen, §2.28, p. 47: the projection error `e = X² − 1` is uncorrelated with the
regressors (`E[Xe] = 0`) yet is a deterministic function of `X`, so `E[e | X] = e ≠ 0`: a
projection error need not be a CEF error. -/
theorem nonlinear_cef_err :
    (∀ i, ∫ x, lineX x i * projErr (gaussianReal 0 1) lineX (fun x => x + x ^ 2) x
        ∂(gaussianReal 0 1) = 0) ∧
      ¬ (cef (gaussianReal 0 1) lineX (projErr (gaussianReal 0 1) lineX (fun x => x + x ^ 2))
        =ᵐ[gaussianReal 0 1] 0) := by
  refine ⟨(theorem_2_9_4 nonlinear_cef_assumption21).2, ?_⟩
  rw [nonlinear_cef_blp.2.2]
  have hg : StronglyMeasurable (fun v : Fin 2 → ℝ => v 0 ^ 2 - 1) :=
    (((measurable_pi_apply 0).pow_const 2).sub_const 1).stronglyMeasurable
  have hc : cef (gaussianReal 0 1) lineX (fun x => x ^ 2 - 1) = fun x => x ^ 2 - 1 :=
    condExp_of_stronglyMeasurable lineX_measurable.comap_le
      (cef_comp_stronglyMeasurable lineX hg)
      ((gauss_integrable_pow 2).sub (integrable_const 1))
  rw [hc]
  intro h
  have hbad : ∀ᵐ x ∂(gaussianReal 0 1), False := by
    filter_upwards [h, gauss_ae_sq_ne_one] with x h1 h2
    simp only [Pi.zero_apply, sub_eq_zero] at h1
    exact h2 h1
  have := ae_iff.mp hbad
  simp at this

/-- Hansen, §2.28, p. 46–47: the CEF `X + X²` and the best linear predictor `X + 1` differ
(on a set of probability one): the CEF is not the best linear predictor. -/
theorem nonlinear_cef_ne_blp :
    ¬ (cef (gaussianReal 0 1) lineX (fun x => x + x ^ 2) =ᵐ[gaussianReal 0 1]
      blp (gaussianReal 0 1) lineX (fun x => x + x ^ 2)) := by
  rw [nonlinear_cef_cef, nonlinear_cef_blp.2.1]
  intro h
  have hbad : ∀ᵐ x ∂(gaussianReal 0 1), False := by
    filter_upwards [h, gauss_ae_sq_ne_one] with x h1 h2
    exact h2 (by linarith)
  have := ae_iff.mp hbad
  simp at this

/-- Hansen, §2.8, pp. 23–24: with `X, u` independent `N(0, 1)` and `e = Xu`, `E[e | X] = 0`
(`e` is mean independent of `X`) but `e` is not independent of `X`. -/
theorem mean_indep_not_indep :
    cef ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst (fun ω => ω.1 * ω.2) =ᵐ[
        (gaussianReal 0 1).prod (gaussianReal 0 1)] 0 ∧
      ¬ IndepFun Prod.fst (fun ω : ℝ × ℝ => ω.1 * ω.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hind := prod_indepFun_fst_snd (gaussianReal 0 1) (gaussianReal 0 1)
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using gauss_integrable_pow 1
  refine ⟨?_, ?_⟩
  · have h := indep_cef_mul measurable_fst measurable_snd hind (f := fun x => x)
      (g := fun x => x) stronglyMeasurable_id stronglyMeasurable_id
      ((prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable one_le_two)
      ((prod_memLp_snd (by simpa using gauss_memLp_pow 1)).integrable one_le_two)
    filter_upwards [h] with ω hω
    rw [hω, prod_integral_snd (fun x => x), gauss_mean]
    simp
  · intro hdep
    have h2 := (hdep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
    have hm := h2.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)
    simp only [Function.comp_def, id] at hm
    have lhs : ∫ ω, (fun ω : ℝ × ℝ => ω.1 ^ 2 * (ω.1 * ω.2) ^ 2) ω ∂P =
        ∫ x, x ^ 4 ∂(gaussianReal 0 1) := by
      have e : (fun ω : ℝ × ℝ => ω.1 ^ 2 * (ω.1 * ω.2) ^ 2) =
          fun ω => ω.1 ^ 4 * ω.2 ^ 2 := by funext ω; ring
      rw [e, integral_prod_mul (fun x => x ^ 4) (fun x => x ^ 2), gauss_sq, mul_one]
    have r1 : ∫ ω, ω.1 ^ 2 ∂P = 1 := by rw [prod_integral_fst (fun x => x ^ 2), gauss_sq]
    have r2 : ∫ ω, (ω.1 * ω.2) ^ 2 ∂P = 1 := by
      have e : (fun ω : ℝ × ℝ => (ω.1 * ω.2) ^ 2) = fun ω => ω.1 ^ 2 * ω.2 ^ 2 := by
        funext ω; ring
      rw [e, integral_prod_mul (fun x => x ^ 2) (fun x => x ^ 2), gauss_sq, mul_one]
    have := gauss_fourth_gt_one
    have hm' : ∫ ω, ω.1 ^ 2 * (ω.1 * ω.2) ^ 2 ∂P =
        (∫ ω, ω.1 ^ 2 ∂P) * ∫ ω, (ω.1 * ω.2) ^ 2 ∂P := hm
    rw [show (∫ ω, ω.1 ^ 2 * (ω.1 * ω.2) ^ 2 ∂P) = ∫ x, x ^ 4 ∂(gaussianReal 0 1) from lhs,
      r1, r2] at hm'
    linarith

/-- On the product of two standard normal laws, `E[f(Z₁)g(Z₂) | Z₁] = f(Z₁)E[g(Z)]`. -/
theorem prod_cef_mul {f g : ℝ → ℝ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable f (gaussianReal 0 1)) (hgi : Integrable g (gaussianReal 0 1)) :
    cef ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst (fun ω => f ω.1 * g ω.2) =ᵐ[
      (gaussianReal 0 1).prod (gaussianReal 0 1)]
      fun ω => f ω.1 * ∫ x, g x ∂(gaussianReal 0 1) := by
  have h := indep_cef_mul measurable_fst measurable_snd
    (prod_indepFun_fst_snd (gaussianReal 0 1) (gaussianReal 0 1)) hf hg
    (((memLp_one_iff_integrable.mpr hfi).comp_measurePreserving measurePreserving_fst).integrable
      le_rfl)
    (((memLp_one_iff_integrable.mpr hgi).comp_measurePreserving measurePreserving_snd).integrable
      le_rfl)
  filter_upwards [h] with ω hω
  rw [hω, prod_integral_snd g]

/-- Hansen, Definition 2.4, p. 28 (an instance): the error `e = Xu` of §2.8 has conditional
variance `σ²(X) = X²`, which depends on `X`: it is heteroskedastic. -/
theorem heteroskedastic_instance :
    cvar ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst (fun ω => ω.1 * ω.2) =ᵐ[
        (gaussianReal 0 1).prod (gaussianReal 0 1)] (fun ω => ω.1 ^ 2) ∧
      IsHeteroskedastic ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst
        (fun ω => ω.1 * ω.2) := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h0 : P[fun ω : ℝ × ℝ => ω.1 * ω.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] 0 :=
    mean_indep_not_indep.1
  have h2 := prod_cef_mul (f := fun x => x ^ 2) (g := fun x => x ^ 2)
    (measurable_id.pow_const 2).stronglyMeasurable (measurable_id.pow_const 2).stronglyMeasurable
    (gauss_integrable_pow 2) (gauss_integrable_pow 2)
  have hsq : ((fun ω : ℝ × ℝ => ω.1 * ω.2) -
      P[fun ω : ℝ × ℝ => ω.1 * ω.2 | MeasurableSpace.comap Prod.fst inferInstance]) ^ 2 =ᵐ[P]
      fun ω => ω.1 ^ 2 * ω.2 ^ 2 := by
    filter_upwards [h0] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω, Pi.zero_apply, sub_zero]
    ring
  have hv : cvar P Prod.fst (fun ω => ω.1 * ω.2) =ᵐ[P] fun ω => ω.1 ^ 2 := by
    unfold cvar condVar
    unfold cef at h2
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap Prod.fst inferInstance) hsq, h2]
      with ω h1 h2
    rw [h1, h2, gauss_sq, mul_one]
  refine ⟨hv, ?_⟩
  rintro ⟨σ2, hσ⟩
  have hc : (fun ω : ℝ × ℝ => ω.1 ^ 2) =ᵐ[P] fun _ => σ2 := hv.symm.trans hσ
  have hint : ∫ ω, ω.1 ^ 2 ∂P = σ2 := by
    rw [integral_congr_ae hc]
    simp [Measure.real]
  rw [prod_integral_fst (fun x => x ^ 2), gauss_sq] at hint
  have hne : ∀ᵐ ω ∂P, ω.1 ^ 2 ≠ 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae gauss_ae_sq_ne_one
  have hbad : ∀ᵐ ω ∂P, False := by
    filter_upwards [hc, hne] with ω h1 h2
    exact h2 (h1.trans hint.symm)
  have := ae_iff.mp hbad
  simp at this

/-- Hansen, Definition 2.3, p. 28 (an instance): `Y = X + u` with `X, u` independent `N(0, 1)`
has `σ²(X) = 1`: the error is homoskedastic. -/
theorem homoskedastic_instance :
    IsHomoskedastic ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst (fun ω => ω.1 + ω.2) := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  refine ⟨1, ?_⟩
  have i1 : Integrable (fun ω : ℝ × ℝ => ω.1) P :=
    (prod_memLp_fst (by simpa using gauss_memLp_pow 1)).integrable one_le_two
  have i2 : Integrable (fun ω : ℝ × ℝ => ω.2) P :=
    (prod_memLp_snd (by simpa using gauss_memLp_pow 1)).integrable one_le_two
  have hc1 : P[fun ω : ℝ × ℝ => ω.1 | MeasurableSpace.comap Prod.fst inferInstance] =
      fun ω => ω.1 := condExp_of_stronglyMeasurable measurable_fst.comap_le
        (cef_comp_stronglyMeasurable Prod.fst stronglyMeasurable_id) i1
  have hc2 := prod_cef_mul (f := fun _ => 1) (g := fun x => x) stronglyMeasurable_const
    stronglyMeasurable_id (integrable_const 1) (by simpa using gauss_integrable_pow 1)
  have hadd := condExp_add i1 i2 (MeasurableSpace.comap Prod.fst inferInstance) (μ := P)
  have hmean : P[(fun ω : ℝ × ℝ => ω.1) + fun ω => ω.2 | MeasurableSpace.comap Prod.fst
      inferInstance] =ᵐ[P] fun ω => ω.1 := by
    unfold cef at hc2
    have e2 : (fun ω : ℝ × ℝ => (1 : ℝ) * ω.2) = fun ω => ω.2 := by funext ω; ring
    rw [e2] at hc2
    filter_upwards [hadd, hc2] with ω ha hb
    rw [ha, Pi.add_apply, hc1, hb, gauss_mean]
    simp
  have hsq : ((fun ω : ℝ × ℝ => ω.1 + ω.2) - P[fun ω : ℝ × ℝ => ω.1 + ω.2 |
      MeasurableSpace.comap Prod.fst inferInstance]) ^ 2 =ᵐ[P]
      fun ω => (fun _ => (1 : ℝ)) ω.1 * (fun x => x ^ 2) ω.2 := by
    filter_upwards [hmean] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply]
    rw [show (fun ω : ℝ × ℝ => ω.1 + ω.2) = (fun ω => ω.1) + fun ω => ω.2 from rfl, hω]
    simp
  have h2 := prod_cef_mul (f := fun _ => 1) (g := fun x => x ^ 2) stronglyMeasurable_const
    (measurable_id.pow_const 2).stronglyMeasurable (integrable_const 1) (gauss_integrable_pow 2)
  unfold cvar condVar
  unfold cef at h2
  filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap Prod.fst inferInstance) hsq, h2]
    with ω h1 h2
  rw [h1, h2, gauss_sq]
  simp

/-- Hansen, Theorem 2.3, p. 22, as printed, is false: `E|Y| < ∞` and `E|g(X)| < ∞` do not make
`g(X)Y` integrable. On `(0, 1)` with Lebesgue measure, `X = Y = U^{−1/2}` and `g(x) = x`:
`Y` and `g(X)` are integrable but `g(X)Y = U⁻¹` is not. -/
theorem theorem_2_3_printed_false :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      Integrable (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (volume.restrict (Set.Ioo 0 1)) ∧
      ¬ Integrable (fun x : ℝ => x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2))
        (volume.restrict (Set.Ioo 0 1)) := by
  refine ⟨⟨by simp [Real.volume_Ioo]⟩, ?_, ?_⟩
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  · intro h
    have heq : Set.EqOn (fun x : ℝ => x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2))
        (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
      intro x hx
      simp only
      rw [← Real.rpow_add hx.1]
      norm_num
    have h2 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo 0 1) :=
      (integrableOn_congr_fun heq measurableSet_Ioo).mp h
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h2
    norm_num at this

/-- Hansen, §2.26, p. 45 (the regression fallacy): `|β| < 1` does not imply `var[Y] < var[X]`.
For `X, Y` independent `N(0, 1)` the slope is `β = 0` while `var[Y] = var[X]`. -/
theorem regression_fallacy :
    cov[Prod.fst, Prod.snd; (gaussianReal 0 1).prod (gaussianReal 0 1)] /
        Var[Prod.fst; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 0 ∧
      Var[Prod.snd; (gaussianReal 0 1).prod (gaussianReal 0 1)] =
        Var[Prod.fst; (gaussianReal 0 1).prod (gaussianReal 0 1)] := by
  have h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    prod_memLp_fst (f := fun x => x) (by simpa using gauss_memLp_pow 1)
  have h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    prod_memLp_snd (f := fun x => x) (by simpa using gauss_memLp_pow 1)
  refine ⟨?_, ?_⟩
  · rw [(prod_indepFun_fst_snd _ _).covariance_eq_zero h1 h2, zero_div]
  · rw [variance_eq_sub h1, variance_eq_sub h2]
    simp only [Pi.pow_apply]
    rw [prod_integral_fst (fun x => x ^ 2), prod_integral_snd (fun x => x ^ 2),
      prod_integral_fst (fun x => x), prod_integral_snd (fun x => x)]

/-- The second-moment matrix `[3 1 1; 1 1 0; 1 0 1]` of `(X₁, X₂, X₃)` used in
`ovb_cannot_rank` is positive definite (it is `E[XX′]` for `X₂, X₃, Z` independent standard
normals and `X₁ = X₂ + X₃ + Z`). -/
theorem ovb_example_posDef : (!![3, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Fin.isValue, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, one_mul, cons_val, zero_mul,
      add_zero]
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext i; fin_cases i <;> simp [h])
    rcases this with h | h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1),
      sq_nonneg (x 0 + x 2), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Hansen, §2.24, p. 44: the biases of the short and medium regressions cannot be ranked. With
scalar regressors and the moments `Q₁₁ = 3`, `Q₁₂ = Q₁₃ = 1`, `Q₂₂ = Q₃₃ = 1`, `Q₂₃ = 0`
(positive definite, `ovb_example_posDef`), the short bias `Γ₁₂β₂ + Γ₁₃β₃` and the medium bias
`Γ₁₃·₂β₃` are `0` and `1/2` when `(β₂, β₃) = (−1, 1)`, and `1/3` and `0` when
`(β₂, β₃) = (1, 0)`. -/
theorem ovb_cannot_rank :
    let Q11 : ℝ := 3; let Q12 : ℝ := 1; let Q13 : ℝ := 1; let Q22 : ℝ := 1; let Q23 : ℝ := 0
    let shortBias := fun b₂ b₃ : ℝ => Q11⁻¹ * Q12 * b₂ + Q11⁻¹ * Q13 * b₃
    let mediumBias := fun b₃ : ℝ =>
      (Q11 - Q12 * Q22⁻¹ * Q12)⁻¹ * (Q13 - Q12 * Q22⁻¹ * Q23) * b₃
    (|shortBias (-1) 1| < |mediumBias 1|) ∧ (|mediumBias 0| < |shortBias 1 0|) := by
  norm_num

end Hansen.ConditionalExpectation
