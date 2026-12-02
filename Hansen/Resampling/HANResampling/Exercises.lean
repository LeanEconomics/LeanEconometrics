/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Jackknife
import HANResampling.Intervals

/-!
# Exercises of Chapter 10 and the simulation estimators (Hansen §§10.7–10.8, 10.32, pp. 265–304)

* (10.7): the simulation bootstrap variance `V̂^boot = (B − 1)⁻¹ Σ (θ̂*_b − θ̄*)(θ̂*_b − θ̄*)'`
  (`bootVar`); sample quantiles of the `B` bootstrap draws (`IsSampleQuantile`), their
  equivariance under increasing transformations (`ex_quantile_strictMono`), hence the percentile
  interval (10.8) is transformation-respecting (p. 267).
* Exercise 10.1 (`exercise_10_1`), 10.2 (`exercise_10_2`), 10.4 (`exercise_10_4`), 10.5
  (`exercise_10_5`; as printed false for `c < 0`: `exercise_10_5_printed_false`), 10.6
  (`exercise_10_6`), 10.11 (`exercise_10_11`), 10.12 (`exercise_10_12`), 10.13
  (`exercise_10_13`, which also shows that the percentile-t interval is translation preserving,
  contrary to p. 284).
-/

namespace Hansen.Resampling

open Matrix Finset Hayashi.FiniteSampleOLS

variable {k : Type*} [Fintype k]

/-! ### Jackknife and bootstrap variances of linear functions -/

omit [Fintype k] in
/-- Hansen, Exercise 10.1, p. 301: the jackknife variance of the `r`-th sample moment
`μ̂ᵣ = n⁻¹ Σ Yᵢʳ` is `(n(n − 1))⁻¹ Σ (μ̂ᵣ − Yᵢʳ)²` (it is the jackknife of a sample mean,
(10.3)). -/
theorem exercise_10_1 {n : ℕ} (hn : n ≠ 0) (Y : Fin (n + 1) → ℝ) (r : ℕ) :
    jackVar n (looMean n fun i (_ : Unit) => Y i ^ r) () () =
      (((n : ℝ) + 1) * n)⁻¹ * ∑ i, (((n : ℝ) + 1)⁻¹ * ∑ j, Y j ^ r - Y i ^ r) ^ 2 := by
  rw [eq_10_3 hn]
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.sub_apply, jackMean,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sq]

/-- `(Cv)(Cw)' = C(vw')C'`. -/
theorem ex_vecMulVec_mulVec {q : Type*} (C : Matrix q k ℝ) (v w : k → ℝ) :
    vecMulVec (C *ᵥ v) (C *ᵥ w) = C * vecMulVec v w * Cᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Hansen, Exercise 10.2, p. 301: the jackknife variance of `θ̂ = a + Cβ̂` is
`C V̂^jack_β C'`. -/
theorem exercise_10_2 {q : Type*} (n : ℕ) (β : Fin (n + 1) → k → ℝ)
    (a : q → ℝ) (C : Matrix q k ℝ) :
    jackVar n (fun i => a + C *ᵥ β i) = C * jackVar n β * Cᵀ := by
  have hmean : jackMean n (fun i => a + C *ᵥ β i) = a + C *ᵥ jackMean n β := by
    simp only [jackMean, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
      smul_add, ← Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  simp only [jackVar, hmean, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ex_vecMulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-- **(10.7)** (Hansen, p. 265): the bootstrap estimator of variance from `B` bootstrap draws,
`V̂^boot = (B − 1)⁻¹ Σ_b (θ̂*(b) − θ̄*)(θ̂*(b) − θ̄*)'`, `θ̄* = B⁻¹ Σ_b θ̂*(b)`. -/
noncomputable def bootVar {B : Type*} [Fintype B] (θ : B → k → ℝ) : Matrix k k ℝ :=
  ((Fintype.card B : ℝ) - 1)⁻¹ • ∑ b, vecMulVec (θ b - (Fintype.card B : ℝ)⁻¹ • ∑ c, θ c)
    (θ b - (Fintype.card B : ℝ)⁻¹ • ∑ c, θ c)

/-- Hansen, Exercise 10.4, p. 301: the bootstrap variance of `θ̂ = a + Cβ̂` is
`C V̂^boot_β C'`. -/
theorem exercise_10_4 {q B : Type*} [Fintype B] (β : B → k → ℝ)
    (a : q → ℝ) (C : Matrix q k ℝ) :
    bootVar (fun b => a + C *ᵥ β b) = C * bootVar β * Cᵀ := by
  by_cases hB : (Fintype.card B : ℝ) = 0
  · have : IsEmpty B := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hB)
    simp [bootVar]
  have hmean : (Fintype.card B : ℝ)⁻¹ • ∑ c, (a + C *ᵥ β c) =
      a + C *ᵥ ((Fintype.card B : ℝ)⁻¹ • ∑ c, β c) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, smul_add,
      ← Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB, one_smul]
  simp only [bootVar, hmean, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ex_vecMulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-! ### Sample quantiles and the percentile interval -/

/-- A sample `α`-quantile of the `B` bootstrap draws `x_b`: at least `αB` draws are `≤ q` and at
most `αB` draws are `< q` (Hansen, p. 267, "the number such that `nα` bootstrap estimates are
smaller than `q*_α`"). -/
def IsSampleQuantile {B : Type*} [Fintype B] (x : B → ℝ) (α q : ℝ) : Prop :=
  α * Fintype.card B ≤ (univ.filter fun b => x b ≤ q).card ∧
    ((univ.filter fun b => x b < q).card : ℝ) ≤ α * Fintype.card B

/-- Hansen, p. 267 (quantile equivariance): for a strictly increasing `g`, `g(q)` is an
`α`-quantile of `g(x_b)` whenever `q` is an `α`-quantile of `x_b`; hence the percentile interval
is transformation-respecting. -/
theorem ex_quantile_strictMono {B : Type*} [Fintype B] {x : B → ℝ} {α q : ℝ}
    (h : IsSampleQuantile x α q) {g : ℝ → ℝ} (hg : StrictMono g) :
    IsSampleQuantile (fun b => g (x b)) α (g q) := by
  simp only [IsSampleQuantile, hg.le_iff_le, hg.lt_iff_lt]
  exact h

/-- Hansen, Exercise 10.5, p. 301: if the percentile interval for `β` is `[L, U]` (sample
quantiles of the draws `β̂*_b`), then for `c > 0` the percentile interval for `a + cβ` is
`[a + cL, a + cU]`. -/
theorem exercise_10_5 {B : Type*} [Fintype B] {x : B → ℝ} {α L U : ℝ}
    (hL : IsSampleQuantile x (α / 2) L) (hU : IsSampleQuantile x (1 - α / 2) U) (a : ℝ) {c : ℝ}
    (hc : 0 < c) :
    IsSampleQuantile (fun b => a + c * x b) (α / 2) (a + c * L) ∧
      IsSampleQuantile (fun b => a + c * x b) (1 - α / 2) (a + c * U) := by
  have hg : StrictMono fun t : ℝ => a + c * t := fun s t hst => by
    simp only
    nlinarith
  exact ⟨ex_quantile_strictMono hL hg, ex_quantile_strictMono hU hg⟩

/-- Hansen, Exercises 10.5 and 10.13, as printed, fail for `c < 0`: then `[a + cL, a + cU]` is
empty whenever `L < U` (the endpoints swap). -/
theorem exercise_10_5_printed_false {a c L U : ℝ} (hc : c < 0) (hLU : L < U) :
    Set.Icc (a + c * L) (a + c * U) = ∅ :=
  Set.Icc_eq_empty (not_le.mpr (by nlinarith))

/-- Hansen, Exercise 10.6, p. 301: with `T* = (θ̂* − θ̂)/s(θ̂)` (the original standard error
`s > 0`), the interval `[θ̂ + s q*_{α/2}(T*), θ̂ + s q*_{1−α/2}(T*)]` is the percentile interval:
`q` is an `α`-quantile of the `T*_b` iff `θ̂ + sq` is an `α`-quantile of the `θ̂*_b`. -/
theorem exercise_10_6 {B : Type*} [Fintype B] (θstar : B → ℝ) (θhat : ℝ) {s : ℝ} (hs : 0 < s)
    (α q : ℝ) :
    IsSampleQuantile (fun b => (θstar b - θhat) / s) α q ↔
      IsSampleQuantile θstar α (θhat + s * q) := by
  have hg : StrictMono fun t : ℝ => θhat + s * t := fun u v huv => by
    simp only
    nlinarith
  constructor
  · intro h
    have h2 := ex_quantile_strictMono h hg
    simp only [mul_div_cancel₀ _ hs.ne', add_sub_cancel] at h2
    exact h2
  · intro h
    have hg' : StrictMono fun t : ℝ => (t - θhat) / s := fun u v huv => by
      simp only
      exact div_lt_div_of_pos_right (by linarith) hs
    have h2 := ex_quantile_strictMono h hg'
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne'] at h2
    exact h2

/-- Hansen, Exercise 10.11, p. 302: the bootstrap that draws pairs `(Xᵢ, êᵢ)` and sets
`Y* = X*'β̂ + e*` reproduces the drawn observation's `Yᵢ`, because `Xᵢ'β̂ + êᵢ = Yᵢ`; it is the
nonparametric (pairs) bootstrap. -/
theorem exercise_10_11 [DecidableEq k] {m : Type*} [Fintype m] (X : Matrix m k ℝ) (y : m → ℝ)
    (i : m) :
    (X *ᵥ olsCoef X y) i + olsResid X y i = y i := by
  simp [olsResid]

/-- Hansen, Exercise 10.12, p. 302: `p* = B⁻¹ Σ 1{θ̂*_b ≤ θ̂}` (10.22) is invariant under a strictly
increasing transformation `g`, and so is `z₀ = Φ⁻¹(p*)` (10.23), a function of `p*`. -/
theorem exercise_10_12 {B : Type*} [Fintype B] (θstar : B → ℝ) (θhat : ℝ) {g : ℝ → ℝ}
    (hg : StrictMono g) (Φinv : ℝ → ℝ) :
    ((univ.filter fun b => g (θstar b) ≤ g θhat).card : ℝ) / Fintype.card B =
        ((univ.filter fun b => θstar b ≤ θhat).card : ℝ) / Fintype.card B ∧
      Φinv (((univ.filter fun b => g (θstar b) ≤ g θhat).card : ℝ) / Fintype.card B) =
        Φinv (((univ.filter fun b => θstar b ≤ θhat).card : ℝ) / Fintype.card B) := by
  simp only [hg.le_iff_le, and_self]

/-- Hansen, Exercise 10.13, p. 302 (corrected: for `c > 0`; printed `a + bL`): the
percentile-t interval `[θ̂ − s q*_{1−α/2}, θ̂ − s q*_{α/2}]` for `a + cβ` is `[a + cL, a + cU]`:
the bootstrap t-ratios are unchanged (`T* = (cβ̂* − cβ̂)/(c s*)`) and the standard error scales
by `c`. In particular the percentile-t interval is translation preserving (`c = 1`), contrary to
Hansen, p. 284. -/
theorem exercise_10_13 (βhat βstar sstar s qlo qhi a : ℝ) {c : ℝ} (hc : 0 < c) :
    ((a + c * βstar) - (a + c * βhat)) / (c * sstar) = (βstar - βhat) / sstar ∧
      (a + c * βhat) - (c * s) * qhi = a + c * (βhat - s * qhi) ∧
      (a + c * βhat) - (c * s) * qlo = a + c * (βhat - s * qlo) := by
  refine ⟨?_, by ring, by ring⟩
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hc.ne']

end Hansen.Resampling
