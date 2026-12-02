/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.Examples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Exercises

Hansen, *Econometrics* (2022), §2.34, Exercises 2.1–2.22, pp. 58–60: the analytic content of
every exercise. Exercises 2.11–2.14 are "True or False"; the false ones get counterexamples.
Departures are in `docs/corrections.md` (Exercise 2.21's regressors are `X, X², X³`; in
Exercise 2.22 the omitted-variable bias is in the coefficient on `X₁`, not `X₂`).
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hansen, Exercise 2.1, p. 58, for nested information sets:
`E[E[E[Y | 𝓖₃] | 𝓖₂] | 𝓖₁] = E[Y | 𝓖₁]` when `𝓖₁ ⊆ 𝓖₂ ⊆ 𝓖₃`. -/
theorem exercise_2_1_sigma [IsProbabilityMeasure P] (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (h₃ : m₃ ≤ mΩ) (Y : Ω → ℝ) : P[P[P[Y | m₃] | m₂] | m₁] =ᵐ[P] P[Y | m₁] :=
  (condExp_congr_ae (condExp_condExp_of_le h₂₃ h₃)).trans
    (condExp_condExp_of_le h₁₂ (h₂₃.trans h₃))

/-- Hansen, Exercise 2.1, p. 58: `E[E[E[Y | X₁, X₂, X₃] | X₁, X₂] | X₁] = E[Y | X₁]`. -/
theorem exercise_2_1 [IsProbabilityMeasure P] {E₁ E₂ E₃ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] [MeasurableSpace E₃] {X₁ : Ω → E₁} {X₂ : Ω → E₂} {X₃ : Ω → E₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (Y : Ω → ℝ) :
    cef P X₁ (cef P (fun ω => (X₁ ω, X₂ ω))
      (cef P (fun ω => ((X₁ ω, X₂ ω), X₃ ω)) Y)) =ᵐ[P] cef P X₁ Y :=
  exercise_2_1_sigma (cef_comap_fst_le X₁ X₂) (cef_comap_fst_le _ X₃)
    ((hX₁.prodMk hX₂).prodMk hX₃).comap_le Y

/-- Hansen, Exercise 2.2, p. 58: if `E[Y | X] = a + bX` then `E[YX] = aE[X] + bE[X²]`. -/
theorem exercise_2_2 [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXm : Measurable X)
    (hX : MemLp X 2 P) (hY : Integrable Y P) (hXY : Integrable (fun ω => X ω * Y ω) P)
    {a b : ℝ} (hcef : cef P X Y =ᵐ[P] fun ω => a + b * X ω) :
    ∫ ω, Y ω * X ω ∂P = a * ∫ ω, X ω ∂P + b * ∫ ω, X ω ^ 2 ∂P := by
  have h := theorem_2_3 hXm (g := fun x => x) stronglyMeasurable_id hXY hY
  have e1 : ∫ ω, Y ω * X ω ∂P = ∫ ω, X ω * Y ω ∂P := by
    congr 1; funext ω; ring
  rw [e1, h, integral_congr_ae (hcef.mono fun ω hω => by simp only [hω] :
    (fun ω => X ω * cef P X Y ω) =ᵐ[P] fun ω => X ω * (a + b * X ω))]
  have e2 : (fun ω => X ω * (a + b * X ω)) = fun ω => a * X ω + b * X ω ^ 2 := by
    funext ω; ring
  rw [e2, integral_add ((hX.integrable one_le_two).const_mul a) (hX.integrable_sq.const_mul b),
    integral_const_mul, integral_const_mul]

/-- Hansen, Exercise 2.3, p. 58: Theorem 2.4.4 by the law of iterated expectations
(`theorem_2_4_4`). -/
theorem exercise_2_3 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P) {h : E → ℝ}
    (hh : StronglyMeasurable h) (hhe : Integrable (fun ω => h (X ω) * cefErr P X Y ω) P) :
    ∫ ω, h (X ω) * cefErr P X Y ω ∂P = 0 :=
  theorem_2_4_4 hX hY hh hhe

/-- Hansen, Exercise 2.4, p. 59: the joint probabilities `P[Y = y, X = x]` of the table. -/
def ex24Prob (y x : Fin 2) : ℚ :=
  ![![1 / 10, 2 / 10], ![4 / 10, 3 / 10]] y x

/-- Hansen, Exercise 2.4, p. 59: `E[Y | X = 0] = 4/5`, `E[Y | X = 1] = 3/5`; `E[Y² | X]` takes
the same values (`Y ∈ {0, 1}`); `var[Y | X = 0] = 4/25` and `var[Y | X = 1] = 6/25`. -/
theorem exercise_2_4 :
    (∑ y : Fin 2, ((y : ℕ) : ℚ) * ex24Prob y 0) / (∑ y, ex24Prob y 0) = 4 / 5 ∧
      (∑ y : Fin 2, ((y : ℕ) : ℚ) * ex24Prob y 1) / (∑ y, ex24Prob y 1) = 3 / 5 ∧
      (∑ y : Fin 2, ((y : ℕ) : ℚ) ^ 2 * ex24Prob y 0) / (∑ y, ex24Prob y 0) = 4 / 5 ∧
      (∑ y : Fin 2, ((y : ℕ) : ℚ) ^ 2 * ex24Prob y 1) / (∑ y, ex24Prob y 1) = 3 / 5 ∧
      (4 / 5 : ℚ) - (4 / 5) ^ 2 = 4 / 25 ∧ (3 / 5 : ℚ) - (3 / 5) ^ 2 = 6 / 25 := by
  simp only [Fin.sum_univ_two, ex24Prob]
  norm_num

/-- Hansen, Exercise 2.5, p. 59: `σ²(X)` is the best predictor of `e²` given `X`: for any
predictor `h(X)` (square integrable), the mean squared error `E[(e² − h(X))²]` is at least
`E[(e² − σ²(X))²]` (assuming `E[e⁴] < ∞`). -/
theorem exercise_2_5 [IsProbabilityMeasure P] {E : Type*} [mE : MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {Y : Ω → ℝ}
    (he4 : MemLp (fun ω => cefErr P X Y ω ^ 2) 2 P) {h : E → ℝ} (hh : StronglyMeasurable h)
    (hh2 : MemLp (fun ω => h (X ω)) 2 P) :
    ∫ ω, (cefErr P X Y ω ^ 2 - cvar P X Y ω) ^ 2 ∂P ≤
      ∫ ω, (cefErr P X Y ω ^ 2 - h (X ω)) ^ 2 ∂P :=
  theorem_2_7_sigma hX.comap_le he4 (cef_comp_stronglyMeasurable X hh) hh2

/-- Hansen, Exercise 2.6, p. 59: `var[Y] = var[m(X)] + σ²`. -/
theorem exercise_2_6 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    Var[Y; P] = Var[fun ω => cefFn P X Y (X ω); P] + ∫ ω, cefErr P X Y ω ^ 2 ∂P := by
  rw [theorem_2_8 hX hY, cef_sigma2_eq_integral_cvar hX, cef_eq_cefFn_comp]
  ring

/-- Hansen, Exercise 2.7, p. 59: `σ²(X) = E[Y² | X] − (E[Y | X])²`. -/
theorem exercise_2_7 [IsProbabilityMeasure P] {E : Type*} [mE : MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    cvar P X Y =ᵐ[P] fun ω => cef P X (fun ω => Y ω ^ 2) ω - cef P X Y ω ^ 2 :=
  condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hY

/-- Exercise 2.8 (hint): the Poisson mean, `Σₙ e^{−λ}λⁿ/n! · n = λ`. -/
theorem ex28_hasSum_mean (r : NNReal) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * (n : ℝ)) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Exercise 2.8 (hint): the second factorial moment, `Σₙ e^{−λ}λⁿ/n! · n(n − 1) = λ²`. -/
theorem ex28_hasSum_fact2 (r : NNReal) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * ((n : ℝ) * ((n : ℝ) - 1)))
      ((r : ℝ) ^ 2) := by
  have h0 : ∑ i ∈ Finset.range 2,
      Real.exp (-r) * r ^ i / i.factorial * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
    simp [Finset.sum_range_succ]
  rw [← hasSum_nat_add_iff' 2, h0, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2)
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- Exercise 2.8 (hint): a Poisson(`λ`) variable (valued in `ℝ`) has mean `λ`. -/
theorem ex28_mean (r : NNReal) : ∫ y, y ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = r := by
  rw [integral_map measurable_from_nat.aemeasurable measurable_id'.aestronglyMeasurable,
    integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (ex28_hasSum_mean r).tsum_eq

/-- Exercise 2.8 (hint): a Poisson(`λ`) variable has second moment `λ + λ²` (variance `λ`). -/
theorem ex28_sq (r : NNReal) :
    ∫ y, y ^ 2 ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = r + (r : ℝ) ^ 2 := by
  rw [integral_map measurable_from_nat.aemeasurable (by fun_prop), integral_poissonMeasure]
  simp only [smul_eq_mul]
  have h := (ex28_hasSum_mean r).add (ex28_hasSum_fact2 r)
  convert h.tsum_eq using 1
  congr 1
  funext n
  ring

/-- Hansen, Exercise 2.8, p. 59: if the conditional distribution of `Y` given `X = x` is Poisson
with mean `λ(x)` (e.g. `λ(x) = x′β`), then `E[Y | X] = λ(X)` and `var[Y | X] = λ(X)`. With
`λ(x) = x′β` this justifies the linear regression `Y = X′β + e` with `E[e | X] = 0`, whose error
is heteroskedastic, `var[e | X] = X′β`. -/
theorem exercise_2_8 [IsProbabilityMeasure P] {E : Type*} [mE : MeasurableSpace E] {X : Ω → E}
    {Y : Ω → ℝ} (hX : Measurable X) (hYm : Measurable Y) (hY : MemLp Y 2 P) {lam : E → NNReal}
    (hlaw : ∀ᵐ x ∂P.map X, condDistrib Y X P x = (poissonMeasure (lam x)).map (Nat.cast : ℕ → ℝ)) :
    cef P X Y =ᵐ[P] (fun ω => (lam (X ω) : ℝ)) ∧ cvar P X Y =ᵐ[P] fun ω => (lam (X ω) : ℝ) := by
  have hω := ae_of_ae_map hX.aemeasurable hlaw
  have h1 := condExp_ae_eq_integral_condDistrib' hX (hY.integrable one_le_two) (μ := P)
  have h2 := condExp_ae_eq_integral_condDistrib hX hYm.aemeasurable
    (f := fun y : ℝ => y ^ 2) (measurable_id.pow_const 2).stronglyMeasurable hY.integrable_sq
  have hmean : cef P X Y =ᵐ[P] fun ω => (lam (X ω) : ℝ) := by
    unfold cef
    filter_upwards [h1, hω] with ω ha hb
    rw [ha, hb, ex28_mean]
  refine ⟨hmean, ?_⟩
  have hv := condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hY
  have e2 : Y ^ 2 = fun a => Y a ^ 2 := rfl
  rw [e2] at hv
  unfold cvar
  unfold cef at hmean
  filter_upwards [hv, h2, hω, hmean] with ω ha hb hc hd
  rw [ha, Pi.sub_apply, hb, hc, ex28_sq, Pi.pow_apply, hd]
  ring

/-- Hansen, Exercise 2.9, p. 59: with `X₁ ∈ {0, 1}` and `X₂` categorical with categories
`A, B, C` (`0, 1, 2`), the CEF is the saturated linear regression
`β₁X₁ + β₂B + β₃C + β₄X₁B + β₅X₁C + β₆` in the dummies `B = 1{X₂ = B}`, `C = 1{X₂ = C}`, with
`β₆ = μ_{0A}`, `β₁ = μ_{1A} − μ_{0A}`, `β₂ = μ_{0B} − μ_{0A}`, `β₃ = μ_{0C} − μ_{0A}`,
`β₄ = μ_{1B} − μ_{0B} − μ_{1A} + μ_{0A}`, `β₅ = μ_{1C} − μ_{0C} − μ_{1A} + μ_{0A}`. -/
theorem exercise_2_9 (m : Fin 2 → Fin 3 → ℝ) (x₁ : Fin 2) (x₂ : Fin 3) :
    m x₁ x₂ = (m 1 0 - m 0 0) * (x₁ : ℝ) + (m 0 1 - m 0 0) * (if x₂ = 1 then 1 else 0) +
      (m 0 2 - m 0 0) * (if x₂ = 2 then 1 else 0) +
      (m 1 1 - m 0 1 - m 1 0 + m 0 0) * ((x₁ : ℝ) * (if x₂ = 1 then 1 else 0)) +
      (m 1 2 - m 0 2 - m 1 0 + m 0 0) * ((x₁ : ℝ) * (if x₂ = 2 then 1 else 0)) + m 0 0 := by
  fin_cases x₁ <;> fin_cases x₂ <;> simp <;> ring

/-- Hansen, Exercise 2.10, p. 59 (True): if `E[e | X] = 0` then `E[X²e] = 0` (whenever `X²e` is
integrable). -/
theorem exercise_2_10 [IsProbabilityMeasure P] {X e : Ω → ℝ} (hXm : Measurable X)
    (he : Integrable e P) (hce : cef P X e =ᵐ[P] 0)
    (hint : Integrable (fun ω => X ω ^ 2 * e ω) P) : ∫ ω, X ω ^ 2 * e ω ∂P = 0 := by
  rw [theorem_2_3 hXm (g := fun x => x ^ 2) (measurable_id.pow_const 2).stronglyMeasurable hint
    he]
  rw [integral_congr_ae (hce.mono fun ω hω => by simp only [Pi.zero_apply] at hω; simp [hω] :
    (fun ω => X ω ^ 2 * cef P X e ω) =ᵐ[P] fun _ => (0 : ℝ))]
  simp

/-- Hansen, Exercise 2.11, p. 59 (False): `E[Xe] = 0` does not imply `E[X²e] = 0`. With
`X ∼ N(0, 1)`, `Y = X²` and `β = 0` (so `e = X²`): `E[Xe] = E[X³] = 0` but
`E[X²e] = E[X⁴] > 1`. -/
theorem exercise_2_11 :
    ∫ x, x * x ^ 2 ∂(gaussianReal 0 1) = 0 ∧ ∫ x, x ^ 2 * x ^ 2 ∂(gaussianReal 0 1) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have e : (fun x : ℝ => x * x ^ 2) = fun x => x ^ 3 := by funext x; ring
    rw [e, gauss_cube]
  · have h := gauss_fourth_gt_one
    have e : (fun x : ℝ => x ^ 2 * x ^ 2) = fun x => x ^ 4 := by funext x; ring
    rw [e]
    linarith

/-- Hansen, Exercise 2.12, p. 59 (False): `E[e | X] = 0` does not imply that `e` is independent
of `X` (`e = Xu`, `mean_indep_not_indep`). -/
theorem exercise_2_12 :
    cef ((gaussianReal 0 1).prod (gaussianReal 0 1)) Prod.fst (fun ω => ω.1 * ω.2) =ᵐ[
        (gaussianReal 0 1).prod (gaussianReal 0 1)] 0 ∧
      ¬ IndepFun Prod.fst (fun ω : ℝ × ℝ => ω.1 * ω.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  mean_indep_not_indep

/-- Hansen, Exercise 2.13, p. 59 (False): `E[Xe] = 0` does not imply `E[e | X] = 0`: the
projection error `e = X² − 1` of `Y = X + X²` on `(X, 1)` (§2.28, `nonlinear_cef_err`). -/
theorem exercise_2_13 :
    (∀ i, ∫ x, lineX x i * projErr (gaussianReal 0 1) lineX (fun x => x + x ^ 2) x
        ∂(gaussianReal 0 1) = 0) ∧
      ¬ (cef (gaussianReal 0 1) lineX (projErr (gaussianReal 0 1) lineX (fun x => x + x ^ 2))
        =ᵐ[gaussianReal 0 1] 0) :=
  nonlinear_cef_err

/-- Exercise 2.14: the indicator `1{x > 0}`. -/
noncomputable def ex214pos (x : ℝ) : ℝ := (Set.Ioi (0 : ℝ)).indicator 1 x

/-- Exercise 2.14: the indicator `1{x ≤ 0}`. -/
noncomputable def ex214neg (x : ℝ) : ℝ := (Set.Iic (0 : ℝ)).indicator 1 x

/-- Exercise 2.14: the error `e = 1{X > 0}u + 1{X ≤ 0}uw` built from independent standard
normals `X`, `u`, `w` (`ω = (X, (u, w))`). -/
noncomputable def ex214e (ω : ℝ × (ℝ × ℝ)) : ℝ :=
  ex214pos ω.1 * ω.2.1 + ex214neg ω.1 * (ω.2.1 * ω.2.2)

theorem ex214_pos_add_neg (x : ℝ) : ex214pos x + ex214neg x = 1 := by
  by_cases h : 0 < x
  · simp [ex214pos, ex214neg, Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from h),
      Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from fun h' => absurd h' (not_le.mpr h))]
  · simp [ex214pos, ex214neg, Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from h),
      Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from not_lt.mp h)]

theorem ex214_pos_mul_neg (x : ℝ) : ex214pos x * ex214neg x = 0 := by
  by_cases h : 0 < x
  · simp [ex214neg, Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from
      fun h' => absurd h' (not_le.mpr h))]
  · simp [ex214pos, Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from h)]

theorem ex214_pos_sq (x : ℝ) : ex214pos x ^ 2 = ex214pos x := by
  have h1 := ex214_pos_add_neg x
  have h2 := ex214_pos_mul_neg x
  have : ex214neg x = 1 - ex214pos x := by linarith
  rw [this] at h2
  nlinarith

theorem ex214_neg_sq (x : ℝ) : ex214neg x ^ 2 = ex214neg x := by
  have h1 := ex214_pos_add_neg x
  have h2 := ex214_pos_mul_neg x
  have : ex214pos x = 1 - ex214neg x := by linarith
  rw [this] at h2
  nlinarith

theorem ex214_measurable : Measurable ex214pos ∧ Measurable ex214neg :=
  ⟨measurable_const.indicator measurableSet_Ioi, measurable_const.indicator measurableSet_Iic⟩

/-- Exercise 2.14: the law of `(u, w)`, two independent standard normals. -/
noncomputable abbrev ex214G : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Exercise 2.14: the law of `(X, (u, w))`, three independent standard normals. -/
noncomputable abbrev ex214P : Measure (ℝ × (ℝ × ℝ)) := (gaussianReal 0 1).prod ex214G

/-- Exercise 2.14: `E[g(X)h(u, w) | X] = g(X)E[h(u, w)]`. -/
theorem ex214_cef {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hfi : Integrable f (gaussianReal 0 1))
    (hgi : Integrable g ex214G) :
    cef ex214P Prod.fst (fun ω => f ω.1 * g ω.2) =ᵐ[ex214P]
      fun ω => f ω.1 * ∫ v, g v ∂ex214G := by
  have hind : IndepFun (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) Prod.snd ex214P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp
  have h := indep_cef_mul measurable_fst measurable_snd hind hf hg
    (((memLp_one_iff_integrable.mpr hfi).comp_measurePreserving measurePreserving_fst).integrable
      le_rfl)
    (((memLp_one_iff_integrable.mpr hgi).comp_measurePreserving measurePreserving_snd).integrable
      le_rfl)
  have hs : ∫ ω, g ω.2 ∂ex214P = ∫ v, g v ∂ex214G := by
    have := integral_prod_mul (μ := gaussianReal 0 1) (ν := ex214G) (fun _ => (1 : ℝ)) g
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at this
    exact this
  filter_upwards [h] with ω hω
  rw [hω, hs]

/-- Exercise 2.14: integrability of `v₁ᵃv₂ᵇ` under two independent standard normals. -/
theorem ex214_int (a b : ℕ) : Integrable (fun v : ℝ × ℝ => v.1 ^ a * v.2 ^ b) ex214G :=
  (gauss_integrable_pow a).mul_prod (gauss_integrable_pow b)

/-- Exercise 2.14: `E[v₁ᵃv₂ᵇ] = E[Zᵃ]E[Zᵇ]`. -/
theorem ex214_mom (a b : ℕ) :
    ∫ v : ℝ × ℝ, v.1 ^ a * v.2 ^ b ∂ex214G =
      (∫ x, x ^ a ∂(gaussianReal 0 1)) * ∫ x, x ^ b ∂(gaussianReal 0 1) :=
  integral_prod_mul (fun x => x ^ a) (fun x => x ^ b)

/-- Exercise 2.14: `E[Z⁰] = 1` and `E[Z¹] = 0`. -/
theorem ex214_low : ∫ x, x ^ 0 ∂(gaussianReal 0 1) = 1 ∧ ∫ x, x ^ 1 ∂(gaussianReal 0 1) = 0 := by
  refine ⟨by simp, ?_⟩
  simp only [pow_one]
  exact gauss_mean

/-- Hansen, Exercise 2.14, p. 59 (False): `E[e | X] = 0` and `E[e² | X] = σ²` do not imply that
`e` is independent of `X`. With `X, u, w` independent standard normals (law `ex214P`) and
`e = 1{X > 0}u + 1{X ≤ 0}uw`: `E[e | X] = 0`, `var[e | X] = 1`, but the conditional law of `e`
(its fourth moment, `E[u⁴]` or `E[u⁴]²`) depends on `X`. -/
theorem exercise_2_14 :
    cef ex214P Prod.fst ex214e =ᵐ[ex214P] 0 ∧ cvar ex214P Prod.fst ex214e =ᵐ[ex214P] 1 ∧
      ¬ IndepFun Prod.fst ex214e ex214P := by
  obtain ⟨hpm, hnm⟩ := ex214_measurable
  obtain ⟨m0, m1⟩ := ex214_low
  have m2 := gauss_sq
  have hpi : Integrable ex214pos (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hni : Integrable ex214neg (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have c1 := ex214_cef (f := ex214pos) (g := fun v => v.1 ^ 1 * v.2 ^ 0) hpm.stronglyMeasurable
    (by fun_prop) hpi (ex214_int 1 0)
  have c2 := ex214_cef (f := ex214neg) (g := fun v => v.1 ^ 1 * v.2 ^ 1) hnm.stronglyMeasurable
    (by fun_prop) hni (ex214_int 1 1)
  have d1 := ex214_cef (f := ex214pos) (g := fun v => v.1 ^ 2 * v.2 ^ 0) hpm.stronglyMeasurable
    (by fun_prop) hpi (ex214_int 2 0)
  have d2 := ex214_cef (f := ex214neg) (g := fun v => v.1 ^ 2 * v.2 ^ 2) hnm.stronglyMeasurable
    (by fun_prop) hni (ex214_int 2 2)
  rw [ex214_mom, m1, zero_mul] at c1
  rw [ex214_mom, m1, zero_mul] at c2
  rw [ex214_mom, m2, m0, mul_one] at d1
  rw [ex214_mom, m2, mul_one] at d2
  have ip : ∀ a b, Integrable (fun ω : ℝ × (ℝ × ℝ) => ex214pos ω.1 * (ω.2.1 ^ a * ω.2.2 ^ b))
      ex214P := fun a b => hpi.mul_prod (ex214_int a b)
  have iN : ∀ a b, Integrable (fun ω : ℝ × (ℝ × ℝ) => ex214neg ω.1 * (ω.2.1 ^ a * ω.2.2 ^ b))
      ex214P := fun a b => hni.mul_prod (ex214_int a b)
  have he : ex214e = (fun ω => ex214pos ω.1 * (ω.2.1 ^ 1 * ω.2.2 ^ 0)) +
      fun ω => ex214neg ω.1 * (ω.2.1 ^ 1 * ω.2.2 ^ 1) := by
    funext ω; simp [ex214e]
  have hmean : cef ex214P Prod.fst ex214e =ᵐ[ex214P] 0 := by
    have hadd := condExp_add (ip 1 0) (iN 1 1) (MeasurableSpace.comap Prod.fst inferInstance)
      (μ := ex214P)
    unfold cef at c1 c2 ⊢
    rw [he]
    filter_upwards [hadd, c1, c2] with ω ha h1 h2
    rw [ha, Pi.add_apply, h1, h2]
    simp
  refine ⟨hmean, ?_, ?_⟩
  · -- `E[e² | X] = 1`
    have hsq : (ex214e - ex214P[ex214e | MeasurableSpace.comap Prod.fst inferInstance]) ^ 2
        =ᵐ[ex214P] (fun ω => ex214pos ω.1 * (ω.2.1 ^ 2 * ω.2.2 ^ 0)) +
          fun ω => ex214neg ω.1 * (ω.2.1 ^ 2 * ω.2.2 ^ 2) := by
      have hmean' : ex214P[ex214e | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ex214P] 0 :=
        hmean
      filter_upwards [hmean'] with ω hω
      simp only [Pi.pow_apply, Pi.sub_apply, hω, Pi.zero_apply, sub_zero, Pi.add_apply, ex214e]
      have h1 := ex214_pos_sq ω.1
      have h2 := ex214_neg_sq ω.1
      have h3 := ex214_pos_mul_neg ω.1
      linear_combination (ω.2.1 ^ 2) * h1 + (ω.2.1 * ω.2.2) ^ 2 * h2 +
        (2 * ω.2.1 * (ω.2.1 * ω.2.2)) * h3
    have hadd := condExp_add (ip 2 0) (iN 2 2) (MeasurableSpace.comap Prod.fst inferInstance)
      (μ := ex214P)
    unfold cvar condVar
    unfold cef at d1 d2
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap Prod.fst inferInstance) hsq,
      hadd, d1, d2] with ω h0 ha h1 h2
    rw [h0, ha, Pi.add_apply, h1, h2, Pi.one_apply, mul_one, mul_one]
    exact ex214_pos_add_neg ω.1
  · -- dependence through the fourth moment
    intro hind
    have hem : Measurable ex214e :=
      ((hpm.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).add
        ((hnm.comp measurable_fst).mul
          ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)))
    have h2 := hind.comp hnm (measurable_id.pow_const 4)
    have hm := h2.integral_mul_eq_mul_integral (hnm.comp measurable_fst).aestronglyMeasurable
      (((measurable_id.pow_const 4).comp hem).aestronglyMeasurable)
    simp only [Function.comp_def, id, Pi.mul_apply] at hm
    have m4 := gauss_fourth_gt_one
    set μ4 := ∫ x, x ^ 4 ∂(gaussianReal 0 1)
    have hp : ∀ ω : ℝ × (ℝ × ℝ), ex214e ω ^ 4 =
        ex214pos ω.1 * (ω.2.1 ^ 4 * ω.2.2 ^ 0) + ex214neg ω.1 * (ω.2.1 ^ 4 * ω.2.2 ^ 4) := by
      intro ω
      simp only [ex214e, pow_zero, mul_one]
      have hn : ex214neg ω.1 = 1 - ex214pos ω.1 := by linarith [ex214_pos_add_neg ω.1]
      have h1 := ex214_pos_sq ω.1
      rcases (show ex214pos ω.1 = 0 ∨ ex214pos ω.1 = 1 by
        have : ex214pos ω.1 * (ex214pos ω.1 - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)) with h | h <;> rw [hn, h] <;> ring
    have hl : ∫ ω, ex214neg ω.1 * ex214e ω ^ 4 ∂ex214P =
        (∫ x, ex214neg x ∂(gaussianReal 0 1)) * (μ4 * μ4) := by
      have e : (fun ω : ℝ × (ℝ × ℝ) => ex214neg ω.1 * ex214e ω ^ 4) =
          fun ω => ex214neg ω.1 * (ω.2.1 ^ 4 * ω.2.2 ^ 4) := by
        funext ω
        rw [hp ω]
        have h3 := ex214_pos_mul_neg ω.1
        have h4 := ex214_neg_sq ω.1
        linear_combination (ω.2.1 ^ 4 * ω.2.2 ^ 0) * h3 + (ω.2.1 ^ 4 * ω.2.2 ^ 4) * h4
      rw [e, integral_prod_mul ex214neg (fun v : ℝ × ℝ => v.1 ^ 4 * v.2 ^ 4), ex214_mom]
    have hr : ∫ ω, ex214e ω ^ 4 ∂ex214P = (∫ x, ex214pos x ∂(gaussianReal 0 1)) * μ4 +
        (∫ x, ex214neg x ∂(gaussianReal 0 1)) * (μ4 * μ4) := by
      simp only [hp]
      rw [integral_add (ip 4 0) (iN 4 4),
        integral_prod_mul ex214pos (fun v : ℝ × ℝ => v.1 ^ 4 * v.2 ^ 0),
        integral_prod_mul ex214neg (fun v : ℝ × ℝ => v.1 ^ 4 * v.2 ^ 4), ex214_mom, ex214_mom,
        m0, mul_one]
    have hn1 : ∫ ω, ex214neg ω.1 ∂ex214P = ∫ x, ex214neg x ∂(gaussianReal 0 1) := by
      have := integral_prod_mul (μ := gaussianReal 0 1) (ν := ex214G) ex214neg
        (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      exact this
    have hsum : (∫ x, ex214pos x ∂(gaussianReal 0 1)) + ∫ x, ex214neg x ∂(gaussianReal 0 1) =
        1 := by
      rw [← integral_add hpi hni]
      simp [ex214_pos_add_neg]
    -- both half-lines have positive probability
    have hac := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero
    have hpos : 0 < ∫ x, ex214pos x ∂(gaussianReal 0 1) := by
      simp only [ex214pos]
      rw [integral_indicator_one measurableSet_Ioi, measureReal_def]
      refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
      have := hac h0
      simp at this
    have hneg : 0 < ∫ x, ex214neg x ∂(gaussianReal 0 1) := by
      simp only [ex214neg]
      rw [integral_indicator_one measurableSet_Iic, measureReal_def]
      refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
      have := hac h0
      simp at this
    rw [hl, hr, hn1] at hm
    set p := ∫ x, ex214neg x ∂(gaussianReal 0 1)
    set q := ∫ x, ex214pos x ∂(gaussianReal 0 1)
    have hq : q = 1 - p := by linarith
    rw [hq] at hm hpos
    have key : p * (1 - p) * μ4 * (μ4 - 1) = 0 := by linear_combination hm
    have : p * (1 - p) * μ4 * (μ4 - 1) > 0 := by
      have h1 : 0 < p * (1 - p) := mul_pos hneg hpos
      have h2 : 0 < μ4 := by linarith
      have h3 : 0 < μ4 - 1 := by linarith
      positivity
    linarith

/-- Hansen, Exercise 2.15, p. 59: in the intercept-only model `Y = α + e` the best linear
predictor is `α = E[Y]`: `E[(Y − a)²] = var[Y] + (E[Y] − a)²` is minimised exactly there. -/
theorem exercise_2_15 [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (α : ℝ) :
    (∀ a, ∫ ω, (Y ω - α) ^ 2 ∂P ≤ ∫ ω, (Y ω - a) ^ 2 ∂P) ↔ α = ∫ ω, Y ω ∂P := by
  have key : ∀ a, ∫ ω, (Y ω - a) ^ 2 ∂P = Var[Y; P] + ((∫ ω, Y ω ∂P) - a) ^ 2 := by
    intro a
    have e : (fun ω => (Y ω - a) ^ 2) = fun ω => (Y ω - ∫ ω, Y ω ∂P) ^ 2 +
        (2 * ((∫ ω, Y ω ∂P) - a) * (Y ω - ∫ ω, Y ω ∂P) + ((∫ ω, Y ω ∂P) - a) ^ 2) := by
      funext ω; ring
    have hc : MemLp (fun ω => Y ω - ∫ ω, Y ω ∂P) 2 P := hY.sub (memLp_const _)
    have i1 : Integrable (fun ω => (Y ω - ∫ ω, Y ω ∂P) ^ 2) P := hc.integrable_sq
    have i2 : Integrable (fun ω => 2 * ((∫ ω, Y ω ∂P) - a) * (Y ω - ∫ ω, Y ω ∂P)) P :=
      (hc.integrable one_le_two).const_mul _
    have i23 : Integrable (fun ω => 2 * ((∫ ω, Y ω ∂P) - a) * (Y ω - ∫ ω, Y ω ∂P) +
        ((∫ ω, Y ω ∂P) - a) ^ 2) P := i2.add (integrable_const _)
    rw [e, integral_add i1 i23, integral_add i2 (integrable_const _), integral_const_mul,
      integral_sub (hY.integrable one_le_two) (integrable_const _),
      variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
    simp
  simp only [key]
  constructor
  · intro h
    have := h (∫ ω, Y ω ∂P)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at this
    have h2 : ((∫ ω, Y ω ∂P) - α) ^ 2 ≤ 0 := by linarith
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
    linarith
  · rintro rfl a
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [sq_nonneg ((∫ ω, Y ω ∂P) - a)]

/-- Hansen, Exercise 2.16, p. 59: the joint density `f(x, y) = (3/2)(x² + y²)` on `[0, 1]²`. -/
noncomputable def ex216f (x y : ℝ) : ℝ := 3 / 2 * (x ^ 2 + y ^ 2)

/-- Exercise 2.16: the marginal density `f_X(x) = ∫₀¹ f(x, y)dy = (3/2)x² + 1/2`. -/
theorem exercise_2_16_marginal (x : ℝ) :
    ∫ y in (0 : ℝ)..1, ex216f x y = 3 / 2 * x ^ 2 + 1 / 2 := by
  have e : (fun y : ℝ => ex216f x y) = fun y => 3 / 2 * x ^ 2 + 3 / 2 * y ^ 2 := by
    funext y; simp only [ex216f]; ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Exercise 2.16: `∫₀¹ y f(x, y)dy = (3/4)x² + 3/8`. -/
theorem exercise_2_16_first (x : ℝ) :
    ∫ y in (0 : ℝ)..1, y * ex216f x y = 3 / 4 * x ^ 2 + 3 / 8 := by
  have e : (fun y : ℝ => y * ex216f x y) = fun y => (3 / 2 * x ^ 2) * y + 3 / 2 * y ^ 3 := by
    funext y; simp only [ex216f]; ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- Hansen, Exercise 2.16, p. 59: the moments `E[1] = 1`, `E[X] = E[Y] = 5/8`, `E[X²] = 7/15`,
`E[XY] = 3/8` under the density `f`. -/
theorem exercise_2_16_moments :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ex216f x y = 1 ∧
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x * ex216f x y = 5 / 8 ∧
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, y * ex216f x y = 5 / 8 ∧
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ 2 * ex216f x y = 7 / 15 ∧
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x * y * ex216f x y = 3 / 8 := by
  simp only [exercise_2_16_marginal, exercise_2_16_first, intervalIntegral.integral_const_mul,
    mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    norm_num
  · have e : (fun x : ℝ => x * (3 / 2 * x ^ 2 + 1 / 2)) = fun x => 3 / 2 * x ^ 3 + 1 / 2 * x := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    norm_num
  · have e : (fun x : ℝ => x ^ 2 * (3 / 2 * x ^ 2 + 1 / 2)) =
        fun x => 3 / 2 * x ^ 4 + 1 / 2 * x ^ 2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  · have e : (fun x : ℝ => x * (3 / 4 * x ^ 2 + 3 / 8)) = fun x => 3 / 4 * x ^ 3 + 3 / 8 * x := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num

/-- Hansen, Exercise 2.16, p. 59: the best linear predictor `Y = α + βX + e` has
`β = cov(X, Y)/var[X] = (3/8 − (5/8)²)/(7/15 − (5/8)²) = −15/73` and
`α = E[Y] − βE[X] = 55/73` (Theorem 2.10), while the CEF is
`m(x) = ∫ y f(x, y)dy / ∫ f(x, y)dy = (6x² + 3)/(12x² + 4)` ((2.6)); they differ, e.g. at `x = 0`
(`m(0) = 3/4 ≠ 55/73`). -/
theorem exercise_2_16 :
    ((3 / 8 : ℝ) - 5 / 8 * (5 / 8)) / (7 / 15 - (5 / 8) ^ 2) = -15 / 73 ∧
      (5 / 8 : ℝ) - (-15 / 73) * (5 / 8) = 55 / 73 ∧
      (∀ x : ℝ, (∫ y in (0 : ℝ)..1, y * ex216f x y) / (∫ y in (0 : ℝ)..1, ex216f x y) =
        (6 * x ^ 2 + 3) / (12 * x ^ 2 + 4)) ∧
      (∫ y in (0 : ℝ)..1, y * ex216f 0 y) / (∫ y in (0 : ℝ)..1, ex216f 0 y) ≠
        55 / 73 + (-15 / 73) * 0 := by
  refine ⟨by norm_num, by norm_num, fun x => ?_, ?_⟩
  · rw [exercise_2_16_first, exercise_2_16_marginal]
    have h : (0 : ℝ) < 3 / 2 * x ^ 2 + 1 / 2 := by positivity
    have h2 : (0 : ℝ) < 12 * x ^ 2 + 4 := by positivity
    rw [div_eq_div_iff h.ne' h2.ne']
    ring
  · rw [exercise_2_16_first, exercise_2_16_marginal]
    norm_num

/-- Hansen, Exercise 2.17, p. 60: for `g(x, μ, σ²) = (x − μ, (x − μ)² − σ²)`,
`E[g(X, m, s)] = 0` if and only if `m = μ = E[X]` and `s = σ² = var[X]`. -/
theorem exercise_2_17 [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (m s : ℝ) :
    (∫ ω, (X ω - m) ∂P = 0 ∧ ∫ ω, ((X ω - m) ^ 2 - s) ∂P = 0) ↔
      m = ∫ ω, X ω ∂P ∧ s = Var[X; P] := by
  have i1 : Integrable X P := hX.integrable one_le_two
  have h1 : ∫ ω, (X ω - m) ∂P = (∫ ω, X ω ∂P) - m := by
    rw [integral_sub i1 (integrable_const _)]; simp
  have h2 : ∫ ω, ((X ω - m) ^ 2 - s) ∂P =
      Var[X; P] + ((∫ ω, X ω ∂P) - m) ^ 2 - s := by
    have hc : MemLp (fun ω => X ω - m) 2 P := hX.sub (memLp_const _)
    rw [integral_sub hc.integrable_sq (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
    have e : (fun ω => (X ω - m) ^ 2) = fun ω => (X ω - ∫ ω, X ω ∂P) ^ 2 +
        (2 * ((∫ ω, X ω ∂P) - m) * (X ω - ∫ ω, X ω ∂P) + ((∫ ω, X ω ∂P) - m) ^ 2) := by
      funext ω; ring
    have hc' : MemLp (fun ω => X ω - ∫ ω, X ω ∂P) 2 P := hX.sub (memLp_const _)
    have i2 : Integrable (fun ω => 2 * ((∫ ω, X ω ∂P) - m) * (X ω - ∫ ω, X ω ∂P)) P :=
      (hc'.integrable one_le_two).const_mul _
    have i23 : Integrable (fun ω => 2 * ((∫ ω, X ω ∂P) - m) * (X ω - ∫ ω, X ω ∂P) +
        ((∫ ω, X ω ∂P) - m) ^ 2) P := i2.add (integrable_const _)
    rw [e, integral_add hc'.integrable_sq i23, integral_add i2 (integrable_const _),
      integral_const_mul, integral_sub i1 (integrable_const _)]
    simp
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    have hm : m = ∫ ω, X ω ∂P := by linarith
    refine ⟨hm, ?_⟩
    rw [hm, sub_self] at hb
    linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- Hansen, Exercise 2.18(a), p. 60: if `X = (1, X₂, X₃)` with `X₃ = α₁ + α₂X₂`, then
`Q_XX = E[XX′]` is not invertible. -/
theorem exercise_2_18_a {X : Ω → Fin 3 → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    {α₁ α₂ : ℝ} (h1 : ∀ ω, X ω 0 = 1) (h3 : ∀ ω, X ω 2 = α₁ + α₂ * X ω 1) :
    (qXX P X).det = 0 := by
  refine exists_mulVec_eq_zero_iff.mp ⟨![α₁, α₂, -1], by simp, ?_⟩
  funext i
  rw [← lp_integral_mul_dot hX]
  have : ∀ ω, X ω ⬝ᵥ ![α₁, α₂, -1] = 0 := by
    intro ω
    simp [dotProduct, Fin.sum_univ_three, h1, h3]
    ring
  simp [this]

/-- Hansen, Exercise 2.18(b), p. 60: with `X = (1, X₂, α₁ + α₂X₂)` and `Z = (1, X₂)` (satisfying
Assumption 2.1), `X′b = Z′(b₀ + α₁b₂, b₁ + α₂b₂)`, so `b` minimises `E[(Y − X′b)²]` exactly when
`(b₀ + α₁b₂, b₁ + α₂b₂)` is the projection coefficient of `Y` on `Z`, and the best linear
predictor of `Y` given `X` is that given `Z`: `X′b = Z′(E[ZZ′])⁻¹E[ZY]`. -/
theorem exercise_2_18_b {X : Ω → Fin 3 → ℝ} {Y : Ω → ℝ} {α₁ α₂ : ℝ}
    (h1 : ∀ ω, X ω 0 = 1) (h3 : ∀ ω, X ω 2 = α₁ + α₂ * X ω 1)
    (hZ : Assumption21 P (fun ω => ![X ω 0, X ω 1]) Y) (b : Fin 3 → ℝ) :
    IsLinearProjCoef P X Y b ↔
      ![b 0 + α₁ * b 2, b 1 + α₂ * b 2] = projCoef P (fun ω => ![X ω 0, X ω 1]) Y := by
  set Z : Ω → Fin 2 → ℝ := fun ω => ![X ω 0, X ω 1]
  have hdot : ∀ (c : Fin 3 → ℝ) ω, X ω ⬝ᵥ c = Z ω ⬝ᵥ ![c 0 + α₁ * c 2, c 1 + α₂ * c 2] := by
    intro c ω
    simp [Z, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, h1, h3]
    ring
  have hS : ∀ c : Fin 3 → ℝ, mspe P X Y c = mspe P Z Y ![c 0 + α₁ * c 2, c 1 + α₂ * c 2] := by
    intro c
    unfold mspe
    simp only [hdot c]
  have hT : ∀ d : Fin 2 → ℝ, mspe P Z Y d = mspe P X Y ![d 0, d 1, 0] := by
    intro d
    rw [hS]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [← theorem_2_9_2 hZ]
  constructor
  · intro h d
    rw [← hS, hT]
    exact h _
  · intro h c
    rw [hS, hS]
    exact h _

/-- Hansen, Exercise 2.19, p. 60, (2.47)–(2.48): `argmin d(b) = (E[XX′])⁻¹E[Xm(X)] =
(E[XX′])⁻¹E[XY]` (`eq_2_46_48`). -/
theorem exercise_2_19 {k : Type*} [Fintype k] [DecidableEq k] [IsProbabilityMeasure P]
    {X : Ω → k → ℝ} (hXm : Measurable X) {Y : Ω → ℝ} (h : Assumption21 P X Y) (b : k → ℝ) :
    (∀ c, approxErr P X Y b ≤ approxErr P X Y c) ↔
      b = (qXX P X)⁻¹ *ᵥ qXY P X (cef P X Y) ∧ b = projCoef P X Y :=
  eq_2_46_48 hXm h b

/-- Hansen, Exercise 2.21(a), p. 60: for the short projection `Y = Xγ₁ + e` and the long
projection `Y = Xβ₁ + X²β₂ + u` (scalar `X`), `γ₁ = β₁` if and only if `E[X³]β₂ = 0`. -/
theorem exercise_2_21_a [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (h : Assumption21 P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 2)) Y) :
    projCoef P (fun ω (_ : Unit) => X ω) Y () =
        projCoef P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 2)) Y
          (Sum.inl ()) ↔
      (∫ ω, X ω * X ω ^ 2 ∂P) *
        projCoef P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 2)) Y
          (Sum.inr ()) = 0 := by
  have h1 := ovb_iff h
  have e1 : ∀ v w : Unit → ℝ, v = w ↔ v () = w () := fun v w =>
    ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  rw [e1, e1] at h1
  simpa [qXZ, mulVec, dotProduct] using h1

/-- Hansen, Exercise 2.21(b), p. 60: with the long projection `Y = Xθ₁ + X³θ₂ + v`, `γ₁ = θ₁` if
and only if `θ₂ = 0` (here `E[X⁴] > 0` by Assumption 2.1). -/
theorem exercise_2_21_b [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (h : Assumption21 P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 3)) Y) :
    projCoef P (fun ω (_ : Unit) => X ω) Y () =
        projCoef P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 3)) Y
          (Sum.inl ()) ↔
      projCoef P (catX (fun ω (_ : Unit) => X ω) (fun ω (_ : Unit) => X ω ^ 3)) Y
          (Sum.inr ()) = 0 := by
  have h1 := ovb_iff h
  have e1 : ∀ v w : Unit → ℝ, v = w ↔ v () = w () := fun v w =>
    ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  rw [e1, e1] at h1
  simp only [qXZ, mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    Function.comp_apply, Pi.zero_apply] at h1
  rw [h1]
  -- `E[X⁴] > 0`
  have hX := assumption21_left h h.memLp_Y
  have hq := hX.posDef.dotProduct_mulVec_pos (x := fun _ => (1 : ℝ)) (fun h0 => by
    simpa using congrFun h0 ())
  simp only [star_trivial, dotProduct, mulVec, qXX, Finset.univ_unique, Finset.sum_singleton,
    one_mul, mul_one] at hq
  have h4 : 0 < ∫ ω, X ω * X ω ^ 3 ∂P := by
    have e : (fun ω => X ω * X ω ^ 3) = fun ω => (X ω * X ω) ^ 2 := by funext ω; ring
    rw [e]
    have hi : Integrable (fun ω => (X ω * X ω) ^ 2) P := by
      rw [← e]
      exact (h.memLp_X (Sum.inl ())).integrable_mul (h.memLp_X (Sum.inr ()))
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h0.symm
    have : ∫ ω, X ω * X ω ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simpa using hω
    linarith
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · linarith
    · exact h'
  · intro h0
    rw [h0, mul_zero]

/-- Hansen, Exercise 2.22, p. 60: in the homoskedastic model `E[e | X₁, X₂] = 0`,
`E[e² | X₁, X₂] = σ²`, omitting `X₂` leaves the error `u = e + w` with
`w = (X₂ − E[X₂ | X₁])′β₂`, which is `σ(X₁, X₂)`-measurable with `E[w | X₁] = 0`. Then
`E[u | X₁] = 0` and `E[u² | X₁] = σ² + E[w² | X₁]`: the induced error is heteroskedastic
exactly when `E[w² | X₁] = β₂′var[X₂ | X₁]β₂` depends on `X₁` (and homoskedastic when it does
not). Stated for nested information sets `𝓖₁ = σ(X₁) ⊆ 𝓖₂ = σ(X₁, X₂)`. -/
theorem exercise_2_22 [IsProbabilityMeasure P] (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) {e w : Ω → ℝ}
    {σ2 : ℝ} (he : MemLp e 2 P) (hw : MemLp w 2 P) (hwm : StronglyMeasurable[m₂] w)
    (he0 : P[e | m₂] =ᵐ[P] 0) (he2 : P[fun ω => e ω ^ 2 | m₂] =ᵐ[P] fun _ => σ2)
    (hw0 : P[w | m₁] =ᵐ[P] 0) :
    P[fun ω => e ω + w ω | m₁] =ᵐ[P] 0 ∧
      P[fun ω => (e ω + w ω) ^ 2 | m₁] =ᵐ[P] fun ω => σ2 + P[fun ω => w ω ^ 2 | m₁] ω := by
  have h₁ : m₁ ≤ mΩ := h₁₂.trans h₂
  have ie : Integrable e P := he.integrable one_le_two
  have iw : Integrable w P := hw.integrable one_le_two
  have hee : P[e | m₁] =ᵐ[P] 0 := by
    have := (condExp_condExp_of_le h₁₂ h₂ (μ := P) (f := e)).symm
    refine this.trans ?_
    have h0 := condExp_congr_ae (m := m₁) he0
    rw [condExp_zero] at h0
    exact h0
  refine ⟨?_, ?_⟩
  · have hadd := condExp_add ie iw m₁ (μ := P)
    filter_upwards [hadd, hee, hw0] with ω h1 h2 h3
    rw [show (fun ω => e ω + w ω) = e + w from rfl, h1, Pi.add_apply, h2, h3]
    simp
  · have i1 : Integrable (fun ω => e ω ^ 2) P := he.integrable_sq
    have i2 : Integrable (fun ω => 2 * (e ω * w ω)) P := (he.integrable_mul hw).const_mul 2
    have i3 : Integrable (fun ω => w ω ^ 2) P := hw.integrable_sq
    have e1 : (fun ω => (e ω + w ω) ^ 2) =
        (fun ω => e ω ^ 2) + ((fun ω => 2 * (e ω * w ω)) + fun ω => w ω ^ 2) := by
      funext ω; simp only [Pi.add_apply]; ring
    have ha1 := condExp_add i1 (i2.add i3) m₁ (μ := P)
    have ha2 := condExp_add i2 i3 m₁ (μ := P)
    -- `E[e² | 𝓖₁] = σ²`
    have hs : P[fun ω => e ω ^ 2 | m₁] =ᵐ[P] fun _ => σ2 := by
      refine (condExp_condExp_of_le h₁₂ h₂ (μ := P)).symm.trans ?_
      have h0 := condExp_congr_ae (m := m₁) he2
      rw [condExp_const h₁] at h0
      exact h0
    -- `E[ew | 𝓖₁] = 0`
    have hcross : P[fun ω => 2 * (e ω * w ω) | m₁] =ᵐ[P] 0 := by
      have hm : P[fun ω => e ω * w ω | m₂] =ᵐ[P] 0 := by
        have hpull := condExp_mul_of_stronglyMeasurable_right hwm (he.integrable_mul hw) ie
        filter_upwards [hpull, he0] with ω h1 h2
        rw [show (fun ω => e ω * w ω) = e * w from rfl, h1, Pi.mul_apply, h2]
        simp
      have h1 : P[fun ω => e ω * w ω | m₁] =ᵐ[P] 0 := by
        refine (condExp_condExp_of_le h₁₂ h₂ (μ := P)).symm.trans ?_
        have h0 := condExp_congr_ae (m := m₁) hm
        rw [condExp_zero] at h0
        exact h0
      have h2 := condExp_smul (μ := P) (m := m₁) (2 : ℝ) (fun ω => e ω * w ω)
      filter_upwards [h2, h1] with ω ha hb
      rw [show (fun ω => 2 * (e ω * w ω)) = (2 : ℝ) • fun ω => e ω * w ω from rfl, ha,
        Pi.smul_apply, hb]
      simp
    rw [e1]
    filter_upwards [ha1, ha2, hs, hcross] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4]
    simp

end Hansen.ConditionalExpectation
