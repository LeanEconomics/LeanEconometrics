/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Norms
import HAYFiniteSampleOLS.Moments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Regression trees, bagging and random forests (Hansen, §§29.15–29.18)

Hansen, *Econometrics* (2022), §29.15, pp. 938–940, §29.16, pp. 940–942, §29.17, pp. 942–943,
§29.18, pp. 943–944.

Proved:
* the regression sample split (p. 939): on each branch the least-squares intercept is the branch
  mean, `Σ_{i∈A}(Yᵢ − μ)² = Σ_{i∈A}(Yᵢ − Ȳ_A)² + |A|(μ − Ȳ_A)²`, so for a given split `(d, γ)`
  the NLLS criterion is minimised at the two branch means (`tree_mean_decomp`, `splitSSE`,
  `tree_split_min`); the pruning criterion `C = Σêᵢ² + αN` (`pruneCrit`);
* bagging (p. 942): the probability that a given observation is absent from a nonparametric
  bootstrap sample of size `n` is `(1 − 1/n)ⁿ → e⁻¹ ≈ 0.37`, so a bootstrap sample contains about
  `63%` of the observations (`bag_oob_count`, `bag_oob_tendsto`, `bag_oob_bounds`); the bagging
  estimator and the infinitesimal-jackknife variance estimator (29.18) (`bagEst`, `ijVar`);
* random forests (p. 942): for `B` estimators with common variance `σ²` and pairwise correlation
  `ρ`, the variance of their average is `ρσ² + (1 − ρ)σ²/B`, which tends to `ρσ²` (not zero) as
  `B → ∞`: decorrelation reduces the variance of the bootstrap average
  (`forest_var_mean`, `forest_var_tendsto`).

Not formalised: the CART growth and pruning algorithms, honest trees, the Wager–Athey asymptotic
normality of random forests and the consistency of the infinitesimal jackknife (cited by Hansen
without proof), stacking (= Jackknife Model Averaging, Hansen Ch 28 `avg_jma`). The bagging
example's `E[θ̂_pms] = θ(1 − F₃(c, θ²))` rests on Bock's identity (28.38), which is open in the
Ch 28 project (see the source map).
-/

namespace Hansen.MachineLearning

open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS

/-- Hansen, p. 939: the branch mean `Ȳ_A`. -/
noncomputable def branchMean {n : Type*} (Y : n → ℝ) (A : Finset n) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ i ∈ A, Y i

/-- Hansen, p. 939: on a branch `A` the sum of squared errors of an intercept `μ` is
`Σ_{i∈A}(Yᵢ − μ)² = Σ_{i∈A}(Yᵢ − Ȳ_A)² + |A|(μ − Ȳ_A)²`; the branch mean is the least-squares
estimate of the regression function on the branch. -/
theorem tree_mean_decomp {n : Type*} (Y : n → ℝ) {A : Finset n} (hA : A.Nonempty) (μ : ℝ) :
    ∑ i ∈ A, (Y i - μ) ^ 2 =
      ∑ i ∈ A, (Y i - branchMean Y A) ^ 2 + A.card * (μ - branchMean Y A) ^ 2 := by
  set m := branchMean Y A
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hsum : ∑ i ∈ A, Y i = A.card * m := by
    simp only [m, branchMean]; field_simp
  have e : ∀ i ∈ A, (Y i - μ) ^ 2 = (Y i - m) ^ 2 + 2 * (m - μ) * (Y i - m) + (μ - m) ^ 2 :=
    fun i _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum,
    sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]
  ring

/-- Hansen, p. 939: the NLLS criterion of the regression sample split
`Y = μ₁1{X_d ≤ γ} + μ₂1{X_d > γ} + e` for a regressor `x = X_d` and threshold `γ`. -/
noncomputable def splitSSE {n : Type*} [Fintype n] (x Y : n → ℝ) (γ μ₁ μ₂ : ℝ) : ℝ :=
  ∑ i, (Y i - (if x i ≤ γ then μ₁ else μ₂)) ^ 2

/-- Hansen, p. 939: for a given split `(d, γ)` with both branches non-empty, the NLLS criterion
is minimised by the two branch means. -/
theorem tree_split_min {n : Type*} [Fintype n] (x Y : n → ℝ) (γ : ℝ)
    (h1 : (univ.filter fun i => x i ≤ γ).Nonempty)
    (h2 : (univ.filter fun i => ¬ x i ≤ γ).Nonempty) (μ₁ μ₂ : ℝ) :
    splitSSE x Y γ (branchMean Y (univ.filter fun i => x i ≤ γ))
        (branchMean Y (univ.filter fun i => ¬ x i ≤ γ)) ≤ splitSSE x Y γ μ₁ μ₂ := by
  have split : ∀ a b : ℝ, splitSSE x Y γ a b =
      ∑ i ∈ univ.filter (fun i => x i ≤ γ), (Y i - a) ^ 2 +
        ∑ i ∈ univ.filter (fun i => ¬ x i ≤ γ), (Y i - b) ^ 2 := by
    intro a b
    rw [splitSSE, ← sum_filter_add_sum_filter_not univ (fun i => x i ≤ γ)]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
    · exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
  rw [split, split, tree_mean_decomp Y h1 μ₁, tree_mean_decomp Y h2 μ₂,
    tree_mean_decomp Y h1, tree_mean_decomp Y h2]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (univ.filter fun i => x i ≤ γ).card)
    (sq_nonneg (μ₁ - branchMean Y (univ.filter fun i => x i ≤ γ)))
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (univ.filter fun i => ¬ x i ≤ γ).card)
    (sq_nonneg (μ₂ - branchMean Y (univ.filter fun i => ¬ x i ≤ γ)))
  linarith

/-- Hansen, p. 939: the Mallows-type pruning criterion `C = Σᵢ êᵢ² + αN` for a tree with `N`
leaves. -/
def pruneCrit {n : Type*} [Fintype n] (resid : n → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ i, resid i ^ 2 + α * N

/-- Hansen, p. 940: the bagging estimator `m̂_bag(x) = B⁻¹Σ_b m̂*_b(x)` (also the random-forest
average `m̂_rf`, p. 943). -/
noncomputable def bagEst {B : ℕ} (mb : Fin B → ℝ) : ℝ := (B : ℝ)⁻¹ * ∑ b, mb b

/-- Hansen, (29.18), p. 942: the infinitesimal-jackknife variance estimator
`V̂ₙ(x) = Σᵢ (B⁻¹Σ_b (N_{ib} − N̄ᵢ)(m̂*_b(x) − m̂_bag(x)))²`, `N_{ib}` the number of times
observation `i` appears in bootstrap sample `b`. -/
noncomputable def ijVar {n : Type*} [Fintype n] {B : ℕ} (Nib : n → Fin B → ℝ)
    (mb : Fin B → ℝ) : ℝ :=
  ∑ i, ((B : ℝ)⁻¹ * ∑ b, (Nib i b - bagEst (Nib i)) * (mb b - bagEst mb)) ^ 2

/-- Hansen, p. 942: of the `nⁿ` equally likely nonparametric bootstrap samples (draws
`Fin n → Fin n`), exactly `(n − 1)ⁿ` omit a given observation `i`. -/
theorem bag_oob_count (n : ℕ) (i : Fin n) :
    (univ.filter fun f : Fin n → Fin n => ∀ k, f k ≠ i).card = (n - 1) ^ n := by
  have h : (univ.filter fun f : Fin n → Fin n => ∀ k, f k ≠ i) =
      Fintype.piFinset fun _ => univ.erase i := by
    ext f; simp
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Hansen, p. 942: the probability `(1 − 1/n)ⁿ` that an observation is left out of a bootstrap
sample tends to `e⁻¹` (indexing by `n + 1` observations, `n ≥ 0`). -/
theorem bag_oob_tendsto :
    Tendsto (fun n : ℕ => ((univ.filter fun f : Fin (n + 1) → Fin (n + 1) => ∀ k, f k ≠ 0).card
      : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1)) atTop (𝓝 (Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, bag_oob_count, Nat.add_sub_cancel]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- Hansen, p. 942: `e⁻¹ ≈ 0.37` and `1 − e⁻¹ ≈ 0.63`: about 37% of the observations are left out
of a bootstrap sample and about 63% are present. -/
theorem bag_oob_bounds :
    0.36 < Real.exp (-1) ∧ Real.exp (-1) < 0.37 ∧ 0.63 < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 0.64 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have a1 : 0.36 < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  have a2 : (Real.exp 1)⁻¹ < 0.37 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  rw [he]
  refine ⟨a1, a2, by linarith, by linarith⟩

/-- Hansen, p. 942: if `B` estimators have common variance `σ²` and pairwise correlation `ρ`
(`var = σ²((1 − ρ)I + ρ11')`), their average has variance `ρσ² + (1 − ρ)σ²/B`. -/
theorem forest_var_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ} (hB : 0 < B) {m : Ω → Fin B → ℝ} (hL : ∀ b, MemLp (fun ω => m ω b) 2 P)
    {σ2 ρ : ℝ}
    (hV : varMat P m =
      σ2 • ((1 - ρ) • (1 : Matrix (Fin B) (Fin B) ℝ) + ρ • Matrix.of fun _ _ => 1)) :
    varMat P (fun ω => fun _ : Unit => bagEst (m ω)) () () = ρ * σ2 + (1 - ρ) * σ2 / B := by
  set A : Matrix Unit (Fin B) ℝ := Matrix.of fun _ _ => (B : ℝ)⁻¹
  have hfun : (fun ω => fun _ : Unit => bagEst (m ω)) = fun ω => 0 + A *ᵥ m ω := by
    funext ω u
    simp [A, bagEst, mulVec, dotProduct, mul_sum]
  rw [hfun, moments_varMat_affine hL, hV]
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [A, Matrix.mul_apply, transpose_apply, of_apply, Matrix.smul_apply, Matrix.add_apply,
    one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, p. 942: as `B → ∞` the variance of the average of correlated bootstrap estimators
tends to `ρσ²`, not to zero. -/
theorem forest_var_tendsto (σ2 ρ : ℝ) :
    Tendsto (fun B : ℕ => ρ * σ2 + (1 - ρ) * σ2 / B) atTop (𝓝 (ρ * σ2)) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat ((1 - ρ) * σ2)
  simpa using tendsto_const_nhds.add h

end Hansen.MachineLearning
