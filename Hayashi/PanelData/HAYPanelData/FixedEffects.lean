/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Within
import HAYFiniteSampleOLS.Partitioned
import HAYFiniteSampleOLS.Moments

/-!
# The fixed-effects estimator: finite-sample algebra

Hayashi, *Econometrics* (2000), §5.2, pp. 330–334, and Analytical Exercise 1, pp. 349–352.

A panel of `n` groups is indexed by an arbitrary finite type `N`, the periods by `ι`
(`M = card ι`). Group `i` has the `M × #β` regressor matrix `Fᵢ` and the dependent vector `yᵢ`.
The pooled sample (5.2.3) stacks the groups over the index `N × ι` (`pStack`, `vStack`).

Proved:
* (5.2.1)–(5.2.2): `Q` removes everything constant over `m`, in particular `1_M·αᵢ` and
  `1_M·bᵢ'γ` (`eq_5_2_1`); the transformed equations sum to zero (`fe_sum_transformed`);
* (5.2.4): the fixed-effects estimator `(ΣFᵢ'QFᵢ)⁻¹ΣFᵢ'Qyᵢ` (`feCoef`) is pooled OLS on the
  transformed sample (`eq_5_2_4`), and its sampling error is (5.2.5) (`eq_5_2_5`);
* (5.2.15): the SSR of the within regression (`feSSR`, `eq_5_2_15`); the `t`-value
  overstatement on p. 334 (`fe_tvalue_overstatement`);
* **Analytical Exercise 1** (fixed effects = LSDV): with `D = Iₙ ⊗ 1_M` (`lsdvD`),
  `M_D = Iₙ ⊗ Q` (`exercise_5_1_MD`); the `β`-block of OLS on `W = [D ⋮ F]` is the fixed-effects
  estimator (`exercise_5_1_a`, by Frisch–Waugh–Lovell, Chapter 1's `fwl_coef_y`); the dummy
  coefficients are `aᵢ = ȳᵢ − f̄ᵢ'β̂_FE` (`exercise_5_1_b`); the LSDV and within residuals, hence
  SSRs, coincide (`exercise_5_1_c_ssr`); and under the classical assumptions for (3) (fixed `W`,
  `E(η) = 0`, `Var(η) = σ²I`), `a`, `b` are unbiased with `Var(b) = σ²(ΣFᵢ'QFᵢ)⁻¹` and
  `SSR/(Mn − n − #β)` is unbiased for `σ²` (`exercise_5_1_c_unbiased`, `exercise_5_1_c_var`,
  `exercise_5_1_c_s2`), the finite-sample counterpart of (5.2.17).
-/

namespace Hayashi.PanelData

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {N ι p : Type*} [Fintype N] [Fintype ι] [Fintype p] [DecidableEq N] [DecidableEq ι]
  [DecidableEq p]

/-- Hayashi, (5.2.3), p. 330: the pooled `Mn × #β` matrix stacking `G₁, …, Gₙ`. -/
def pStack (G : N → Matrix ι p ℝ) : Matrix (N × ι) p ℝ := Matrix.of fun c a => G c.1 c.2 a

/-- Hayashi, (5.2.3), p. 330: the pooled `Mn`-vector stacking `v₁, …, vₙ`. -/
def vStack (v : N → ι → ℝ) : N × ι → ℝ := fun c => v c.1 c.2

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator `(ΣᵢFᵢ'QFᵢ)⁻¹ΣᵢFᵢ'Qyᵢ` (the sums
replace the sample means, whose factors `1/n` cancel). -/
noncomputable def feCoef (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) : p → ℝ :=
  (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ *ᵥ ∑ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ y i)

/-- Hayashi, **(5.2.15)**, p. 333: the SSR of the within regression at `b`,
`Σᵢ(ỹᵢ − F̃ᵢb)'(ỹᵢ − F̃ᵢb)`. -/
noncomputable def feSSR (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) (b : p → ℝ) : ℝ :=
  ∑ i, (withinQ ι *ᵥ y i - (withinQ ι * F i) *ᵥ b) ⬝ᵥ (withinQ ι *ᵥ y i - (withinQ ι * F i) *ᵥ b)

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'H` for stacked matrices is `ΣᵢGᵢ'Hᵢ`. -/
theorem fe_pStack_mul {r : Type*} (G : N → Matrix ι p ℝ) (H : N → Matrix ι r ℝ) [Fintype ι] :
    (pStack G)ᵀ * pStack H = ∑ i, (G i)ᵀ * H i := by
  ext a b
  simp [pStack, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'G` for the stacked matrix is `ΣᵢGᵢ'Gᵢ`. -/
theorem fe_pStack_gram (G : N → Matrix ι p ℝ) [Fintype ι] :
    (pStack G)ᵀ * pStack G = ∑ i, (G i)ᵀ * G i := by
  ext a b
  simp [pStack, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'v` for stacked `G` and `v` is `ΣᵢGᵢ'vᵢ`. -/
theorem fe_pStack_mulVec (G : N → Matrix ι p ℝ) (v : N → ι → ℝ) [Fintype ι] :
    (pStack G)ᵀ *ᵥ vStack v = ∑ i, (G i)ᵀ *ᵥ v i := by
  ext a
  simp [pStack, vStack, Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type]

omit [DecidableEq N] [DecidableEq p] [Fintype p] in
/-- `(QG)'(QG) = G'QG` and `(QG)'(Qv) = G'Qv`. -/
theorem fe_Q_gram (G : Matrix ι p ℝ) (v : ι → ℝ) :
    (withinQ ι * G)ᵀ * (withinQ ι * G) = Gᵀ * withinQ ι * G ∧
      (withinQ ι * G)ᵀ *ᵥ (withinQ ι *ᵥ v) = Gᵀ *ᵥ (withinQ ι *ᵥ v) := by
  constructor
  · rw [Matrix.transpose_mul, within_Q_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (withinQ ι), within_Q_idem, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, within_Q_transpose, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec v (withinQ ι) (withinQ ι), within_Q_idem]

omit [Fintype N] [DecidableEq N] [DecidableEq p] in
/-- Hayashi, **(5.2.1)–(5.2.2)**, p. 330: since `Q1_M = 0`, multiplying
`yᵢ = Fᵢβ + 1_M·cᵢ + ηᵢ` (with `cᵢ = bᵢ'γ + αᵢ`) by `Q` gives `ỹᵢ = F̃ᵢβ + η̃ᵢ`: the fixed effect
and the common regressors drop out. -/
theorem eq_5_2_1 [Nonempty ι] (F : Matrix ι p ℝ) (β : p → ℝ) (c : ℝ) (η : ι → ℝ) :
    withinQ ι *ᵥ (F *ᵥ β + (fun _ => c) + η) = (withinQ ι * F) *ᵥ β + withinQ ι *ᵥ η := by
  have h1 : withinQ ι *ᵥ (fun _ => c) = 0 :=
    (within_Q_mulVec_eq_zero_iff _).2 ⟨c, rfl⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, add_zero, Matrix.mulVec_mulVec]

omit [Fintype N] [DecidableEq N] [DecidableEq p] [Fintype p] in
/-- Hayashi, p. 334: the `M` transformed equations sum to zero, `1_M'ỹᵢ = 0` and `1_M'F̃ᵢ = 0'`,
so the effective pooled sample size is `Mn − n`. -/
theorem fe_sum_transformed [Nonempty ι] (F : Matrix ι p ℝ) (y : ι → ℝ) :
    ∑ m, (withinQ ι *ᵥ y) m = 0 ∧ (fun _ => (1 : ℝ)) ᵥ* (withinQ ι * F) = 0 := by
  refine ⟨?_, ?_⟩
  · have h : (fun _ => (1 : ℝ)) ⬝ᵥ (withinQ ι *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, within_vecMul_Q_one, zero_dotProduct]
    simpa [dotProduct] using h
  · rw [← Matrix.vecMul_vecMul, within_vecMul_Q_one, Matrix.zero_vecMul]

omit [DecidableEq N] in
/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator is OLS on the pooled transformed
sample `(ỹ, F̃)` of size `Mn`. -/
theorem eq_5_2_4 (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) :
    feCoef F y = olsCoef (pStack fun i => withinQ ι * F i) (vStack fun i => withinQ ι *ᵥ y i) := by
  rw [olsCoef, fe_pStack_gram, fe_pStack_mulVec, feCoef,
    Finset.sum_congr rfl fun i _ => (fe_Q_gram (F i) (y i)).1,
    Finset.sum_congr rfl fun i _ => (fe_Q_gram (F i) (y i)).2]

omit [DecidableEq N] in
/-- Hayashi, **(5.2.5)**, p. 331: with `yᵢ = Fᵢβ + 1_M·cᵢ + ηᵢ`, the sampling error is
`β̂_FE − β = (ΣFᵢ'QFᵢ)⁻¹ΣFᵢ'Qηᵢ` (when `ΣFᵢ'QFᵢ` is nonsingular). -/
theorem eq_5_2_5 [Nonempty ι] (F : N → Matrix ι p ℝ) (β : p → ℝ) (c : N → ℝ)
    (η : N → ι → ℝ) (hA : (∑ i, (F i)ᵀ * withinQ ι * F i).det ≠ 0) :
    feCoef F (fun i => F i *ᵥ β + (fun _ => c i) + η i) - β =
      (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ *ᵥ ∑ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ η i) := by
  have e : ∀ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ (F i *ᵥ β + (fun _ => c i) + η i)) =
      ((F i)ᵀ * withinQ ι * F i) *ᵥ β + (F i)ᵀ *ᵥ (withinQ ι *ᵥ η i) := fun i => by
    rw [eq_5_2_1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [feCoef]
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Matrix.sum_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  abel

omit [DecidableEq N] [DecidableEq p] in
/-- Hayashi, (5.2.15), p. 333: the within SSR is the SSR of the pooled regression of `ỹ` on
`F̃`. -/
theorem eq_5_2_15 (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) (b : p → ℝ) :
    feSSR F y b = ssr (pStack fun i => withinQ ι * F i) (vStack fun i => withinQ ι *ᵥ y i) b := by
  simp only [feSSR, ssr, dotProduct, Fintype.sum_prod_type, vStack, Pi.sub_apply]
  rfl

/-- Hayashi, p. 334: with `M = 3`, `n = 1000`, `#β = 5`, using `SSR/(Mn − #β)` instead of
`SSR/(Mn − n − #β)` overstates the `t`-values by the factor `√(2995/1995)`, "about 23%"
(in fact `22.5%`). -/
theorem fe_tvalue_overstatement :
    (3 * 1000 - 5 : ℝ) = 2995 ∧ (3 * 1000 - 1000 - 5 : ℝ) = 1995 ∧
      0.22 < Real.sqrt (2995 / 1995) - 1 ∧ Real.sqrt (2995 / 1995) - 1 < 0.23 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ### Analytical Exercise 1: fixed effects as LSDV -/

/-- Hayashi, Analytical Exercise 1, (2), p. 350: the `Mn × n` dummy matrix `D = Iₙ ⊗ 1_M`. -/
def lsdvD (N ι : Type*) [DecidableEq N] : Matrix (N × ι) N ℝ :=
  Matrix.of fun c j => if c.1 = j then 1 else 0

omit [Fintype N] [DecidableEq ι] [Fintype p] [DecidableEq p] in
/-- `D'D = M·Iₙ`. -/
theorem lsdv_gram [Fintype N] : (lsdvD N ι)ᵀ * lsdvD N ι = (Fintype.card ι : ℝ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [lsdvD, Matrix.mul_apply, Fintype.sum_prod_type]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [lsdvD, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h1 : c.1 = i
    · simp [h1, hij]
    · simp [h1]

omit [DecidableEq p] [Fintype p] in
omit [DecidableEq ι] in
/-- `D'D` is nonsingular when `M ≥ 1`. -/
theorem lsdv_gram_det [Nonempty ι] : ((lsdvD N ι)ᵀ * lsdvD N ι).det ≠ 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lsdv_gram, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hc

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, Analytical Exercise 1(a), p. 351: `M_D = I_Mn − D(D'D)⁻¹D' = Iₙ ⊗ Q`. -/
theorem exercise_5_1_MD [Nonempty ι] :
    annMat (lsdvD N ι) = Matrix.of fun c c' => if c.1 = c'.1 then withinQ ι c.2 c'.2 else 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinv : ((Fintype.card ι : ℝ) • (1 : Matrix N N ℝ))⁻¹ = (Fintype.card ι : ℝ)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul])
  rw [annMat, projMat, lsdv_gram, hinv]
  ext c c'
  by_cases h : c.1 = c'.1
  · by_cases h2 : c.2 = c'.2
    · have : c = c' := Prod.ext h h2
      subst this
      simp [lsdvD, Matrix.mul_apply, within_Q_apply]
    · have hne : c ≠ c' := fun he => h2 (congrArg Prod.snd he)
      simp [lsdvD, Matrix.mul_apply, within_Q_apply, hne, h, h2]
  · have hne : c ≠ c' := fun he => h (congrArg Prod.fst he)
    simp [lsdvD, Matrix.mul_apply, hne, h]

omit [DecidableEq p] in
omit [Fintype p] in
/-- `M_D` applied to stacked data is the within transformation group by group. -/
theorem lsdv_MD_stack [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) :
    annMat (lsdvD N ι) * pStack F = pStack (fun i => withinQ ι * F i) ∧
      annMat (lsdvD N ι) *ᵥ vStack y = vStack (fun i => withinQ ι *ᵥ y i) := by
  rw [exercise_5_1_MD]
  constructor
  · ext c a
    simp only [Matrix.mul_apply, Matrix.of_apply, pStack, Fintype.sum_prod_type, ite_mul,
      zero_mul]
    simp
  · ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vStack, Fintype.sum_prod_type,
      ite_mul, zero_mul]
    simp

/-- Hayashi, **Analytical Exercise 1(a)**, pp. 350–351: in the LSDV regression of `y` on
`W = [D ⋮ F]`, the last `#β` OLS coefficients are the fixed-effects estimator (5.2.4)
(Frisch–Waugh–Lovell: regress `M_Dy` on `M_DF`, and `M_D = Iₙ ⊗ Q`). -/
theorem exercise_5_1_a [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0) :
    (fun j => olsCoef (fromCols (lsdvD N ι) (pStack F)) (vStack y) (Sum.inr j)) = feCoef F y := by
  rw [(fwl _ _ lsdv_gram_det hW (vStack y)).1, (lsdv_MD_stack F y).1, (lsdv_MD_stack F y).2,
    eq_5_2_4]

/-- Hayashi, **Analytical Exercise 1(b)**, p. 351: the OLS estimate of the fixed effect is
`aᵢ = ȳᵢ − ((1/M)Σₘ fᵢₘ)'β̂_FE` (from the normal equations for `α`). -/
theorem exercise_5_1_b [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (i : N) :
    olsCoef (fromCols (lsdvD N ι) (pStack F)) (vStack y) (Sum.inl i) =
      (∑ m, y i m) / Fintype.card ι -
        (fun a => (∑ m, F i m a) / Fintype.card ι) ⬝ᵥ feCoef F y := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set W := fromCols (lsdvD N ι) (pStack F)
  set θ := olsCoef W (vStack y)
  have hne := (eq_1_2_3 W hW (vStack y)).2
  have hb : (fun j => θ (Sum.inr j)) = feCoef F y := exercise_5_1_a F y hW
  have hfit : ∀ m, (W *ᵥ θ) (i, m) = θ (Sum.inl i) + F i m ⬝ᵥ feCoef F y := fun m => by
    rw [← hb]
    simp [W, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lsdvD, pStack, Matrix.fromCols]
  have hD : ∀ r : N × ι → ℝ, (Wᵀ *ᵥ r) (Sum.inl i) = ∑ m, r (i, m) := fun r => by
    simp only [W, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lsdvD, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun m _ => by simp [hb])
      (by simp)]
    simp
  have hi := congrFun hne (Sum.inl i)
  rw [hD] at hi
  have hres : ∀ m, olsResid W (vStack y) (i, m) =
      y i m - (θ (Sum.inl i) + F i m ⬝ᵥ feCoef F y) := fun m => by
    rw [olsResid, Pi.sub_apply, hfit m]
    rfl
  simp only [hres, Pi.zero_apply] at hi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_eq_zero] at hi
  have hdot : (fun a => (∑ m, F i m a) / Fintype.card ι) ⬝ᵥ feCoef F y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ m, F i m ⬝ᵥ feCoef F y := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hdot]
  field_simp
  linarith

/-- Hayashi, **Analytical Exercise 1(c)**, p. 352: the SSR of the LSDV regression (3) is the
SSR (5.2.15) of the within regression at `β̂_FE` (the residuals coincide). -/
theorem exercise_5_1_c_ssr [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0) :
    olsResid (fromCols (lsdvD N ι) (pStack F)) (vStack y) ⬝ᵥ
        olsResid (fromCols (lsdvD N ι) (pStack F)) (vStack y) =
      feSSR F y (feCoef F y) := by
  rw [← (fwl _ _ lsdv_gram_det hW (vStack y)).2, (lsdv_MD_stack F y).1, (lsdv_MD_stack F y).2,
    eq_5_2_15, ssr, olsResid, ← eq_5_2_4]

omit [DecidableEq ι] in
/-- Hayashi, **Analytical Exercise 1(c)**, p. 352 (small-sample theory): if the LSDV regressors
`W` are treated as fixed with full column rank and `E(η) = 0`, the OLS estimators `(a, b)` of
`(α, β)` are unbiased. -/
theorem exercise_5_1_c_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} (hint : ∀ c, MeasureTheory.Integrable (fun ω => η ω c) P)
    (hmean : ∀ c, ∫ ω, η ω c ∂P = 0) :
    meanVec P (fun ω => olsCoef (fromCols (lsdvD N ι) (pStack F))
      (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω)) = θ :=
  prop_1_1_a _ hW θ hint hmean

/-- Hayashi, **Analytical Exercise 1(c)**, p. 352: under the classical assumptions for (3)
(fixed `W` of full column rank, `E(η) = 0`, `Var(η) = σ²I_Mn`), `Var(b) = σ²(ΣᵢFᵢ'QFᵢ)⁻¹`, `n`
times the usual pooled-OLS variance of (5.2.14). -/
theorem exercise_5_1_c_var [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (hA : (∑ i, (F i)ᵀ * withinQ ι * F i).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} {σ2 : ℝ} (hη : ErrorMoments (N × ι) P η σ2 1) :
    (varMat P (fun ω => olsCoef (fromCols (lsdvD N ι) (pStack F))
      (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω))).toBlocks₂₂ =
      σ2 • (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ := by
  have hgram : (pStack F)ᵀ * annMat (lsdvD N ι) * pStack F = ∑ i, (F i)ᵀ * withinQ ι * F i := by
    rw [Matrix.mul_assoc, (lsdv_MD_stack F (fun _ _ => 0)).1, fe_pStack_mul]
    simp only [Matrix.mul_assoc]
  rw [prop_1_1_b _ hW θ hη]
  have hblk := (idem_fwl_inv_block (lsdvD N ι) (pStack F) lsdv_gram_det (by rwa [hgram])).2
  rw [hgram] at hblk
  ext a b
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.smul_apply, ← hblk]

/-- Hayashi, **Analytical Exercise 1(c)** and (5.2.17), pp. 334, 352: under the classical
assumptions for (3), `SSR/(Mn − n − #β)` is unbiased for `σ²` (Chapter 1's Proposition 1.2
applied to the LSDV regression, which has `n + #β` regressors). -/
theorem exercise_5_1_c_s2 {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} {σ2 : ℝ} (hη : ErrorMoments (N × ι) P η σ2 1)
    (hnk : Fintype.card N + Fintype.card p < Fintype.card N * Fintype.card ι) :
    ∫ ω, olsS2 (fromCols (lsdvD N ι) (pStack F)) (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω)
      ∂P = σ2 ∧
    ((Fintype.card (N × ι) : ℝ) - Fintype.card (N ⊕ p) =
      Fintype.card ι * Fintype.card N - Fintype.card N - Fintype.card p) := by
  refine ⟨prop_1_2 _ hW θ hη (by simpa [Fintype.card_sum, Fintype.card_prod] using hnk), ?_⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
  ring

end Hayashi.PanelData
