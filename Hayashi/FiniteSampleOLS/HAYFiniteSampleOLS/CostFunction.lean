/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Moments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Returns to scale in electricity supply: the cost-function algebra

Hayashi, *Econometrics* (2000), §1.7, pp. 60–71: the Cobb–Douglas technology (1.7.1) and its
cost function (1.7.2)–(1.7.3), the regression parameters (1.7.5), linear homogeneity in factor
prices, restricted least squares by substitution (1.7.6), the average-cost form (1.7.4′), the
arithmetic of the reported statistics, and Review Questions 1.7.1–1.7.5. The empirical results
(Nerlove's data, (1.7.7)–(1.7.9), Figure 1.7) are not formalised; the printed `F` and `t` values
are checked against the printed inputs.

Proved, for any finite set of inputs (Hayashi has three):
* **duality** (Review Question 1.7.1): with `Q = A·∏ x_j^{α_j}` and `r = Σ α_j`, minimum cost is
  `TC = exp(μ + (1/r)log Q + Σ (α_j/r)log p_j)`, `μ = log r − (log A + Σ α_j log α_j)/r`
  (`cost_min_le`, `cost_min_attained`), which is (1.7.3) in logs and (1.7.2) in levels
  (`eq_1_7_2`);
* (1.7.5), homogeneity `β₃ + β₄ + β₅ = 1`, and the equivalence of linear homogeneity in prices with
  the coefficients summing to one (`eq_1_7_5_homog`, `cost_homog_iff`);
* Review Question 1.7.3: the technology parameters are recovered uniquely (`review_1_7_3`);
* Review Question 1.7.4: `Var(a + c'b) = c'Var(b)c` (`review_1_7_4`);
* (1.7.6) as restricted least squares by substitution and Review Question 1.7.5 (the restricted
  estimates do not depend on which price is the numeraire) (`eq_1_7_6`, `review_1_7_5`);
* (1.7.4′): subtracting `log Q` shifts its coefficient by `−1` and leaves residuals unchanged
  (`eq_1_7_4'`); Review Question 1.7.2 (change of units of output) (`review_1_7_2`);
* the printed `F = 0.57`, `t = −0.65` and `t = −16` match the printed inputs to the printed
  precision (`cost_printed_values`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Real

variable {ι : Type*} [Fintype ι]

/-- Hayashi, (1.7.3), p. 63: the intercept `μ = log[r·(A·∏ α_j^{α_j})^{−1/r}]` written in logs,
`μ = log r − (log A + Σ α_j log α_j)/r`, with `r = Σ α_j`. -/
noncomputable def costMu (A : ℝ) (α : ι → ℝ) : ℝ :=
  Real.log (∑ j, α j) - (Real.log A + ∑ j, α j * Real.log (α j)) / ∑ j, α j

/-- Hayashi, (1.7.2)–(1.7.3), p. 62: the Cobb–Douglas cost function
`TC = exp(μ + (1/r)log Q + Σ (α_j/r) log p_j)`. -/
noncomputable def costFn (A : ℝ) (α : ι → ℝ) (Q : ℝ) (p : ι → ℝ) : ℝ :=
  Real.exp (costMu A α + Real.log Q / ∑ j, α j + ∑ j, α j / (∑ i, α i) * Real.log (p j))

/-- Hayashi, Review Question 1.7.1, p. 70 (duality), the lower bound: if `A > 0`, `α_j > 0`,
`p_j > 0`, and the inputs `x_j > 0` produce `Q` (with `A > 0`)
(`log Q = log A + Σ α_j log x_j`, i.e. (1.7.1)),
then their cost is at least `TC`: `Σ p_j x_j ≥ costFn A α Q p` (weighted AM–GM, i.e. Jensen for
the concave logarithm). -/
theorem cost_min_le [Nonempty ι] {A Q : ℝ} {α p x : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hp : ∀ j, 0 < p j) (hx : ∀ j, 0 < x j)
    (hQ : Real.log Q = Real.log A + ∑ j, α j * Real.log (x j)) :
    costFn A α Q p ≤ ∑ j, p j * x j := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  set w : ι → ℝ := fun j => α j / r with hw
  set z : ι → ℝ := fun j => p j * x j / w j with hz
  have hwpos : ∀ j, 0 < w j := fun j => div_pos (hα j) hrpos
  have hzpos : ∀ j, 0 < z j := fun j => div_pos (mul_pos (hp j) (hx j)) (hwpos j)
  have hw1 : ∑ j, w j = 1 := by rw [hw, ← Finset.sum_div, div_self hrpos.ne']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := w) (p := z)
    (fun j _ => (hwpos j).le) hw1 (fun j _ => Set.mem_Ioi.mpr (hzpos j))
  have hsum : ∑ j, w j • z j = ∑ j, p j * x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, hz]; field_simp [(hwpos j).ne']
  rw [hsum] at hJ
  have hlog : ∑ j, w j • Real.log (z j) = costMu A α + Real.log Q / r +
      ∑ j, α j / r * Real.log (p j) := by
    simp only [smul_eq_mul, hz, hw]
    have e : ∀ j, α j / r * Real.log (p j * x j / (α j / r)) = α j / r * Real.log (p j) +
        α j * Real.log (x j) / r + α j / r * Real.log r - α j * Real.log (α j) / r := by
      intro j
      rw [Real.log_div (mul_pos (hp j) (hx j)).ne' (div_pos (hα j) hrpos).ne',
        Real.log_mul (hp j).ne' (hx j).ne', Real.log_div (hα j).ne' hrpos.ne']
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_mul]
    rw [costMu, hQ, ← hr, div_self hrpos.ne']
    ring
  rw [hlog] at hJ
  rw [costFn, ← hr]
  calc Real.exp (costMu A α + Real.log Q / r + ∑ j, α j / r * Real.log (p j))
      ≤ Real.exp (Real.log (∑ j, p j * x j)) := Real.exp_le_exp.mpr hJ
    _ = ∑ j, p j * x j := Real.exp_log (Finset.sum_pos (fun j _ => mul_pos (hp j) (hx j))
          Finset.univ_nonempty)

/-- Hayashi, Review Question 1.7.1, p. 70 (duality), attainment: the inputs
`x_j = (α_j/r)·TC/p_j` produce `Q` and cost exactly `TC`, so `TC` is the minimum cost. -/
theorem cost_min_attained [Nonempty ι] {A Q : ℝ} {α p : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hp : ∀ j, 0 < p j) :
    (∀ j, 0 < α j / (∑ i, α i) * costFn A α Q p / p j) ∧
      Real.log Q = Real.log A + ∑ j, α j * Real.log (α j / (∑ i, α i) * costFn A α Q p / p j) ∧
      ∑ j, p j * (α j / (∑ i, α i) * costFn A α Q p / p j) = costFn A α Q p := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  have hC : 0 < costFn A α Q p := Real.exp_pos _
  refine ⟨fun j => div_pos (mul_pos (div_pos (hα j) hrpos) hC) (hp j), ?_, ?_⟩
  · have e : ∀ j, α j * Real.log (α j / r * costFn A α Q p / p j) = α j * Real.log (α j) -
        α j * Real.log r + α j * Real.log (costFn A α Q p) - α j * Real.log (p j) := by
      intro j
      rw [Real.log_div (mul_pos (div_pos (hα j) hrpos) hC).ne' (hp j).ne',
        Real.log_mul (div_pos (hα j) hrpos).ne' hC.ne', Real.log_div (hα j).ne' hrpos.ne']
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hr]
    rw [costFn, Real.log_exp, costMu, ← hr]
    have hsum : r * ∑ j, α j / r * Real.log (p j) = ∑ j, α j * Real.log (p j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h2 : r * (Real.log r - (Real.log A + ∑ j, α j * Real.log (α j)) / r + Real.log Q / r +
        ∑ j, α j / r * Real.log (p j)) = r * Real.log r - (Real.log A +
          ∑ j, α j * Real.log (α j)) + Real.log Q + ∑ j, α j * Real.log (p j) := by
      rw [mul_add, mul_add, hsum]
      field_simp
    rw [h2]
    ring
  · have e : ∀ j, p j * (α j / r * costFn A α Q p / p j) = α j / r * costFn A α Q p := fun j => by
      field_simp [(hp j).ne']
    simp only [e, ← Finset.sum_mul, ← Finset.sum_div, ← hr, div_self hrpos.ne', one_mul]

/-- Hayashi, (1.7.2), p. 62: in levels the cost function is
`TC = r·(A·∏ α_j^{α_j})^{−1/r}·Q^{1/r}·∏ p_j^{α_j/r}`. -/
theorem eq_1_7_2 [Nonempty ι] {A Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) {α p : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hp : ∀ j, 0 < p j) :
    costFn A α Q p = (∑ j, α j) * (A * ∏ j, α j ^ α j) ^ (-1 / ∑ j, α j) *
      Q ^ (1 / ∑ j, α j) * ∏ j, p j ^ (α j / ∑ i, α i) := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  have hprod : 0 < ∏ j, α j ^ α j := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hα j) _
  rw [Real.rpow_def_of_pos (mul_pos hA hprod), Real.rpow_def_of_pos hQ,
    Real.log_mul hA.ne' hprod.ne', Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hα j) _).ne')]
  have hpp : ∏ j, p j ^ (α j / r) = Real.exp (∑ j, α j / r * Real.log (p j)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.rpow_def_of_pos (hp j), mul_comm]
  have hR : ∀ X1 X2 X3 : ℝ, r * Real.exp X1 * Real.exp X2 * Real.exp X3 =
      Real.exp (Real.log r + X1 + X2 + X3) := fun X1 X2 X3 => by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hrpos]
  rw [hpp, hR, costFn, costMu, ← hr]
  congr 1
  simp only [Real.log_rpow (hα _)]
  field_simp
  ring

/-- Hayashi, (1.7.5), p. 63, and p. 65: the regression coefficients of the log cost function are
`β₂ = 1/r` and `β_{2+j} = α_j/r`; the price coefficients sum to one. -/
theorem eq_1_7_5_homog [Nonempty ι] {α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    ∑ j, α j / (∑ i, α i) = 1 := by
  have hrpos : 0 < ∑ i, α i := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  rw [← Finset.sum_div, div_self hrpos.ne']

/-- Hayashi, p. 65: a log-linear cost function `TC(p) = exp(c + Σ b_j log p_j)` is linearly
homogeneous in factor prices (`TC(λp) = λ·TC(p)` for all `λ > 0`) if and only if the price
coefficients sum to one. -/
theorem cost_homog_iff (c : ℝ) (b p : ι → ℝ) (hp : ∀ j, 0 < p j) :
    (∀ lam : ℝ, 0 < lam → Real.exp (c + ∑ j, b j * Real.log (lam * p j)) =
      lam * Real.exp (c + ∑ j, b j * Real.log (p j))) ↔ ∑ j, b j = 1 := by
  have key : ∀ lam : ℝ, 0 < lam → c + ∑ j, b j * Real.log (lam * p j) =
      (c + ∑ j, b j * Real.log (p j)) + (∑ j, b j) * Real.log lam := fun lam hl => by
    simp only [Real.log_mul hl.ne' (hp _).ne', mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [key 2 two_pos, Real.exp_add] at h2
    have hpos := Real.exp_pos (c + ∑ j, b j * Real.log (p j))
    have h3 : Real.exp ((∑ j, b j) * Real.log 2) = 2 :=
      mul_left_cancel₀ hpos.ne' (h2.trans (mul_comm _ _))
    have h4 := congrArg Real.log h3
    rw [Real.log_exp] at h4
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    exact mul_right_cancel₀ hl2 (h4.trans (one_mul _).symm)
  · intro h lam hl
    rw [key lam hl, h, one_mul, Real.exp_add, Real.exp_log hl, mul_comm]

/-- Hayashi, Review Question 1.7.3, p. 70: the technology parameters `(α₁, α₂, α₃)` are determined
uniquely by `(β₂, β₃, β₄)` and `r = α₁ + α₂ + α₃`: `r = 1/β₂`, `α₁ = β₃/β₂`, `α₂ = β₄/β₂`,
`α₃ = (1 − β₃ − β₄)/β₂` (without using `β₅ = α₃/r`); `μ = β₁` then determines `A`. -/
theorem review_1_7_3 {α₁ α₂ α₃ : ℝ} (hr : 0 < α₁ + α₂ + α₃) :
    let β₂ := 1 / (α₁ + α₂ + α₃)
    let β₃ := α₁ / (α₁ + α₂ + α₃)
    let β₄ := α₂ / (α₁ + α₂ + α₃)
    α₁ + α₂ + α₃ = 1 / β₂ ∧ α₁ = β₃ / β₂ ∧ α₂ = β₄ / β₂ ∧ α₃ = (1 - β₃ - β₄) / β₂ := by
  intro β₂ β₃ β₄
  simp only [β₂, β₃, β₄]
  refine ⟨by field_simp, by field_simp, by field_simp, ?_⟩
  field_simp
  ring

/-- Hayashi, Review Question 1.7.4, p. 70: for an affine function `a + c'b` of an estimator `b`
with finite second moments, `Var(a + c'b) = c'Var(b)c` (so the standard error of the restricted
estimate `b₅ = 1 − b₃ − b₄` comes from the restricted `Var(b | X)`). -/
theorem review_1_7_4 {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {k : Type*} [Fintype k] {b : Ω → k → ℝ}
    (hb : ∀ i, MeasureTheory.MemLp (fun ω => b ω i) 2 P) (a : ℝ) (c : k → ℝ) :
    ProbabilityTheory.variance (fun ω => a + c ⬝ᵥ b ω) P = c ⬝ᵥ (varMat P b *ᵥ c) := by
  have hS : MeasureTheory.MemLp (fun ω => ∑ i, c i * b ω i) 2 P :=
    MeasureTheory.memLp_finsetSum _ fun i _ => (hb i).const_mul (c i)
  have hfun : (fun ω => a + c ⬝ᵥ b ω) = fun ω => a + ∑ i, c i * b ω i := rfl
  have hm : AEMeasurable (fun ω => a + ∑ i, c i * b ω i) P :=
    ((MeasureTheory.memLp_const a).add hS).aestronglyMeasurable.aemeasurable
  rw [hfun, ← ProbabilityTheory.covariance_self hm,
    ProbabilityTheory.covariance_const_add_left (hS.integrable one_le_two),
    ProbabilityTheory.covariance_const_add_right (hS.integrable one_le_two),
    ProbabilityTheory.covariance_fun_sum_fun_sum (X := fun i ω => c i * b ω i)
      (Y := fun i ω => c i * b ω i) (fun i => (hb i).const_mul _) (fun i => (hb i).const_mul _)]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right, dotProduct, mulVec, varMat, crossCov, of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The homogeneity restriction `β₃ + β₄ + β₅ = 1` of (1.7.4) as `Rβ = r`. -/
def costR : Matrix (Fin 1) (Fin 5) ℝ := !![0, 0, 1, 1, 1]

/-- The substitution `β = e₅ + Hγ` of (1.7.6) (price of fuel `p₃` as numeraire). -/
def costH : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, -1, -1]

/-- The substitution with the price of capital `p₂` as numeraire (Review Question 1.7.5). -/
def costH' : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, -1; 0, 0, 0, 1]

/-- `R(X'X)⁻¹R'` is nonsingular for the homogeneity restriction. -/
theorem cost_W {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (costR * (Xᵀ * X)⁻¹ * costRᵀ).det ≠ 0 := by
  refine rls_W_det_ne_zero X hX costR fun z hz => ?_
  have := congrFun hz 2
  ext i; fin_cases i
  simpa [costR, vecMul, dotProduct] using this

/-- A substitution `β = e_m + H γ` whose first four rows of `H` select `γ` is injective, so `XH`
has full column rank when `X` does. -/
theorem cost_XH {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (H : Matrix (Fin 5) (Fin 4) ℝ) (hH : ∀ γ : Fin 4 → ℝ, H *ᵥ γ = 0 → γ = 0) :
    ((X * H)ᵀ * (X * H)).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  rw [← mulVec_mulVec] at hd
  exact hH d (alg_mulVec_eq_zero X hX hd)

/-- Hayashi, (1.7.6), p. 65: the restricted least squares estimate of (1.7.4) under
`β₃ + β₄ + β₅ = 1` is obtained from the OLS regression of `log(TC/p₃)` on
`(1, log Q, log(p₁/p₃), log(p₂/p₃))`, i.e. of `y − x₅` on `XH`, as `β̂ = e₅ + H·b(XH, y − x₅)`;
in particular `β̂₅ = 1 − β̂₃ − β̂₄`. -/
theorem eq_1_7_6 {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) :
    rlsCoef X y costR ![1] = Pi.single 4 1 + costH *ᵥ olsCoef (X * costH) (y - X *ᵥ Pi.single 4 1)
      ∧ (∀ i, (X * costH) i = ![X i 0, X i 1, X i 2 - X i 4, X i 3 - X i 4]) ∧
      (∀ i, (y - X *ᵥ Pi.single 4 1) i = y i - X i 4) := by
  refine ⟨rls_eq_substitution X hX costR (cost_W X hX) y ![1] (Pi.single 4 1) costH ?_ ?_ ?_
    (cost_XH X hX costH ?_), fun i => ?_, fun i => ?_⟩
  · ext i; fin_cases i; simp [costR, mulVec, dotProduct, Fin.sum_univ_five]
  · ext i j; fin_cases i; fin_cases j <;> simp [costR, costH, mul_apply, Fin.sum_univ_five]
  · intro β hβ
    refine ⟨![β 0, β 1, β 2, β 3], ?_⟩
    have h := congrFun hβ 0
    simp [costR, mulVec, dotProduct, Fin.sum_univ_five] at h
    ext j; fin_cases j <;> simp [costH]
    all_goals linarith
  · intro γ hγ
    ext j
    have := congrFun hγ (Fin.castSucc j)
    fin_cases j <;> simpa [costH, mulVec, dotProduct, Fin.sum_univ_four] using this
  · ext j; fin_cases j <;> simp [costH, mul_apply, Fin.sum_univ_five] <;> ring
  · simp

/-- Hayashi, Review Question 1.7.5, p. 70: subtracting `log p₂` instead of `log p₃` gives a
different transformed regression but the same restricted estimates of `(β₁, …, β₅)` (and hence
the same `SSR`): both are the restricted least squares estimator. -/
theorem review_1_7_5 {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) :
    Pi.single 4 1 + costH *ᵥ olsCoef (X * costH) (y - X *ᵥ Pi.single 4 1) =
      Pi.single 3 1 + costH' *ᵥ olsCoef (X * costH') (y - X *ᵥ Pi.single 3 1) := by
  rw [← (eq_1_7_6 X hX y).1]
  refine rls_eq_substitution X hX costR (cost_W X hX) y ![1] (Pi.single 3 1) costH' ?_ ?_ ?_
    (cost_XH X hX costH' ?_)
  · ext i; fin_cases i; simp [costR, mulVec, dotProduct, Fin.sum_univ_five]
  · ext i j; fin_cases i; fin_cases j <;> simp [costR, costH', mul_apply, Fin.sum_univ_five]
  · intro β hβ
    refine ⟨![β 0, β 1, β 2, β 4], ?_⟩
    have h := congrFun hβ 0
    simp [costR, mulVec, dotProduct, Fin.sum_univ_five] at h
    ext j; fin_cases j <;> simp [costH']
    all_goals linarith
  · intro γ hγ
    ext j
    fin_cases j
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 0
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 1
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 2
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 4

/-- Hayashi, (1.7.4′), p. 67: regressing `log(TC/Q) = y − x_j` (here `x_j = log Q`) on the same
regressors shifts the coefficient of `log Q` by `−1` (`β₂ − 1`) and leaves the residuals, the
`SSR` and the standard errors unchanged; only `R²` changes, because the dependent variable
does. -/
theorem eq_1_7_4' {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (j : k) :
    olsCoef X (y - X *ᵥ Pi.single j 1) = olsCoef X y - Pi.single j 1 ∧
      olsResid X (y - X *ᵥ Pi.single j 1) = olsResid X y := by
  have h := alg_ols_add_mulVec X hX y (-Pi.single j 1)
  rw [mulVec_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

/-- Hayashi, Review Question 1.7.2, p. 70 (change of units): if column `i₁` of `X` is shifted by
`t` times column `i₀` (`log(Q/1000) = log Q − log 1000` with `i₀` the constant), i.e.
`X ↦ X(I + tE_{i₀i₁})`, the OLS coefficient on column `i₀` changes by `−t·b_{i₁}`, every other
coefficient is unchanged, and so are the residuals. -/
theorem review_1_7_2 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) {i₀ i₁ : k} (hi : i₀ ≠ i₁) (t : ℝ) :
    olsCoef (X * ((1 : Matrix k k ℝ) + t • Matrix.single i₀ i₁ (1 : ℝ))) y =
        olsCoef X y - (t * olsCoef X y i₁) • Pi.single i₀ 1 ∧
      olsResid (X * ((1 : Matrix k k ℝ) + t • Matrix.single i₀ i₁ (1 : ℝ))) y = olsResid X y := by
  set G : Matrix k k ℝ := 1 + t • Matrix.single i₀ i₁ 1 with hG
  have hE : Matrix.single i₀ i₁ (1 : ℝ) * Matrix.single i₀ i₁ 1 = 0 := by
    rw [Matrix.single_mul_single_of_ne (h := hi.symm)]
  have hGinv : G⁻¹ = 1 - t • Matrix.single i₀ i₁ 1 := by
    apply inv_eq_left_inv
    rw [hG]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hE, smul_zero]
    abel
  have hGd : G.det ≠ 0 := by
    have : G⁻¹ * G = 1 := by
      rw [hGinv, hG]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hE, smul_zero]
      abel
    exact (isUnit_iff_ne_zero.mp (isUnit_det_of_left_inverse this))
  obtain ⟨h1, h2⟩ := alg_ols_mul_right X hX G hGd y
  refine ⟨?_, h2⟩
  rw [h1, hGinv, sub_mulVec, one_mulVec, smul_mulVec, single_mulVec_eq, smul_smul, one_mul]

/-- Hayashi, pp. 22, 66–67: the printed statistics agree with the printed inputs to the printed
precision: `K/n = 2/13 ≈ 0.154`; `F = ((21.640 − 21.552)/1)/(21.552/(145 − 5)) ≈ 0.57`; the
`t`-ratio `−0.22/0.34 ≈ −0.65`; the returns to scale `1/0.72 ≈ 1.4`; and the `t`-ratio
`(0.72 − 1)/0.017 ≈ −16` (it is `−16.47`, printed rounded to an integer). -/
theorem cost_printed_values :
    |(2 : ℝ) / 13 - 0.154| < 0.0005 ∧
    |((21.640 - 21.552) / 1) / (21.552 / (145 - 5)) - (0.57 : ℝ)| < 0.005 ∧
    |(-0.22 : ℝ) / 0.34 - (-0.65)| < 0.005 ∧ |(1 : ℝ) / 0.72 - 1.4| < 0.05 ∧
    |((0.72 : ℝ) - 1) / 0.017 - (-16)| < 0.5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end Hayashi.FiniteSampleOLS
