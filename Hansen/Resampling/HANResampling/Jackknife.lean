/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Leverage
import HANLeastSquaresRegression.CovarianceEstimation

/-!
# The jackknife (Hansen §§10.3, 10.5, pp. 258–263)

For a sample of size `n + 1` (Hansen's `n`, so his `n − 1` is our `n`):

* (10.1): Tukey's jackknife variance `V̂^jack = ((n − 1)/n) Σ (θ̂₍₋ᵢ₎ − θ̄)(θ̂₍₋ᵢ₎ − θ̄)'`
  (`jackVar`, with `jackMean` the mean of the leave-one-out estimators).
* (10.2)–(10.3): for the sample mean, `Ȳ₍₋ᵢ₎ = (n/(n − 1))Ȳ − Yᵢ/(n − 1)` (`eq_10_2`), the
  leave-one-out estimators average to `Ȳ` and `Ȳ₍₋ᵢ₎ − Ȳ = (Ȳ − Yᵢ)/(n − 1)` (`jack_mean_looMean`,
  `jack_looMean_sub`), and the jackknife variance is the conventional estimator
  `(n(n − 1))⁻¹ Σ (Ȳ − Yᵢ)(Ȳ − Yᵢ)'` (`eq_10_3`).
* (10.4)–(10.5): for least squares, with the leave-one-out formula (10.4) of Chapter 3
  (`theorem_3_7`), `V̂^jack_β = ((n − 1)/n)V̂^HC3 − (n − 1)(X'X)⁻¹μ̃μ̃'(X'X)⁻¹`, `μ̃ = n⁻¹ Σ Xᵢẽᵢ`,
  exactly (`eq_10_5`; HC3 is Chapter 4's `covHC3`).
* The delete-cluster jackknife (§10.5) is the same formula over clusters (`jackVar` with the
  delete-cluster estimators); its asymptotic equivalence with the cluster-robust estimator is
  asserted, not proved, in the book.
-/

namespace Hansen.Resampling

open Matrix Finset Hayashi.FiniteSampleOLS Hansen.LeastSquaresAlgebra
  Hansen.LeastSquaresRegression

variable {k : Type*} [Fintype k]

/-- The mean `θ̄ = n⁻¹ Σ θ̂₍₋ᵢ₎` of `n + 1` leave-one-out estimators. -/
noncomputable def jackMean (n : ℕ) (θ : Fin (n + 1) → k → ℝ) : k → ℝ :=
  ((n : ℝ) + 1)⁻¹ • ∑ i, θ i

/-- **(10.1)** (Hansen, p. 258): Tukey's jackknife estimator of variance
`V̂^jack = ((n − 1)/n) Σ (θ̂₍₋ᵢ₎ − θ̄)(θ̂₍₋ᵢ₎ − θ̄)'` (sample size `n + 1`). -/
noncomputable def jackVar (n : ℕ) (θ : Fin (n + 1) → k → ℝ) : Matrix k k ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) • ∑ i, vecMulVec (θ i - jackMean n θ) (θ i - jackMean n θ)

/-- The leave-one-out sample mean `Ȳ₍₋ᵢ₎ = (n − 1)⁻¹ Σ_{j ≠ i} Yⱼ`. -/
noncomputable def looMean (n : ℕ) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) : k → ℝ :=
  (n : ℝ)⁻¹ • ∑ j ∈ univ.erase i, y j

omit [Fintype k] in
/-- **(10.2)** (Hansen, p. 259): `Ȳ₍₋ᵢ₎ = (n/(n − 1))Ȳ − Yᵢ/(n − 1)`. -/
theorem eq_10_2 {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) :
    looMean n y i = (((n : ℝ) + 1) / n) • jackMean n y - (n : ℝ)⁻¹ • y i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [looMean, jackMean, Finset.sum_erase_eq_sub (mem_univ i), smul_sub, smul_smul]
  congr 1
  field_simp

omit [Fintype k] in
/-- Hansen, p. 259: the leave-one-out means average to `Ȳ`. -/
theorem jack_mean_looMean {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) :
    jackMean n (looMean n y) = jackMean n y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [jackMean, looMean, Finset.sum_erase_eq_sub (mem_univ _), ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_smul,
    smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
  congr 1
  push_cast
  field_simp
  ring

omit [Fintype k] in
/-- Hansen, p. 259: `Ȳ₍₋ᵢ₎ − Ȳ = (Ȳ − Yᵢ)/(n − 1)`. -/
theorem jack_looMean_sub {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) :
    looMean n y i - jackMean n (looMean n y) = (n : ℝ)⁻¹ • (jackMean n y - y i) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by
    field_simp
    ring
  rw [jack_mean_looMean hn, eq_10_2 hn, smul_sub, sub_right_comm]
  congr 1
  rw [← h1, sub_smul, one_smul]

omit [Fintype k] in
/-- `(cv)(cw)' = c²vw'`. -/
theorem jack_vecMulVec_smul (c : ℝ) (v w : k → ℝ) :
    vecMulVec (c • v) (c • w) = (c * c) • vecMulVec v w := by
  ext p q
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

omit [Fintype k] in
/-- **(10.3)** (Hansen, p. 259): the jackknife variance of the sample mean is the conventional
estimator `(n(n − 1))⁻¹ Σ (Ȳ − Yᵢ)(Ȳ − Yᵢ)'`. -/
theorem eq_10_3 {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) :
    jackVar n (looMean n y) = (((n : ℝ) + 1) * n)⁻¹ •
      ∑ i, vecMulVec (jackMean n y - y i) (jackMean n y - y i) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [jackVar, jack_looMean_sub hn, jack_vecMulVec_smul, ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp

omit [Fintype k] in
/-- `Σ (ā − aᵢ)(ā − aᵢ)' = Σ aᵢaᵢ' − n āā'`. -/
theorem jack_centered_sum (n : ℕ) (a : Fin (n + 1) → k → ℝ) :
    ∑ i, vecMulVec (jackMean n a - a i) (jackMean n a - a i) =
      ∑ i, vecMulVec (a i) (a i) - ((n : ℝ) + 1) • vecMulVec (jackMean n a) (jackMean n a) := by
  have hs : ∀ p, ∑ i, a i p = ((n : ℝ) + 1) * jackMean n a p := fun p => by
    simp only [jackMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    field_simp
  ext p q
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply,
    smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable [DecidableEq k]

omit [DecidableEq k] in
/-- `(Gv)(Gv)' = Gvv'G` for symmetric `G`. -/
theorem jack_vecMulVec_mulVec {G : Matrix k k ℝ} (hG : Gᵀ = G) (v : k → ℝ) :
    vecMulVec (G *ᵥ v) (G *ᵥ v) = G * vecMulVec v v * G := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hG]

/-- **(10.5)** (Hansen, p. 259): the jackknife variance of the least squares estimator is
exactly `((n − 1)/n)V̂^HC3 − (n − 1)(X'X)⁻¹μ̃μ̃'(X'X)⁻¹`, `μ̃ = n⁻¹ Σ Xᵢẽᵢ` (sample size `n + 1`;
every leverage below one, so that (10.4), Chapter 3's `theorem_3_7`, applies). -/
theorem eq_10_5 {n : ℕ} (X : Matrix (Fin (n + 1)) k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : Fin (n + 1) → ℝ) (hlt : ∀ i, leverage X i < 1) :
    jackVar n (looCoef X y) = ((n : ℝ) / ((n : ℝ) + 1)) • covHC3 X y -
      (n : ℝ) • ((Xᵀ * X)⁻¹ * vecMulVec (jackMean n fun i => looResid X y i • X i)
        (jackMean n fun i => looResid X y i • X i) * (Xᵀ * X)⁻¹) := by
  set G := (Xᵀ * X)⁻¹ with hGdef
  have hG : Gᵀ = G := cov_gram_inv_transpose X
  set μ := jackMean n fun i => looResid X y i • X i with hμ
  set a : Fin (n + 1) → k → ℝ := fun i => G *ᵥ (looResid X y i • X i) with ha
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hθ : ∀ i, looCoef X y i = olsCoef X y - a i := fun i => by
    rw [(theorem_3_7 X hX y i (hlt i)).1, ha]
    simp only [Matrix.mulVec_smul, hGdef]
  have ham : jackMean n a = G *ᵥ μ := by
    simp only [jackMean, ha, hμ, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hmean : jackMean n (looCoef X y) = olsCoef X y - jackMean n a := by
    simp only [jackMean, hθ, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hN, one_smul]
  have hdiff : ∀ i, looCoef X y i - jackMean n (looCoef X y) = jackMean n a - a i := fun i => by
    rw [hθ, hmean]
    abel
  have hsq : ∑ i, vecMulVec (a i) (a i) = covHC3 X y := by
    rw [(eq_4_38_4_39 X hX y hlt).2, covSandwich, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change vecMulVec (G *ᵥ (looResid X y i • X i)) (G *ᵥ (looResid X y i • X i)) =
      G * (looResid X y i ^ 2 • vecMulVec (X i) (X i)) * G
    rw [Matrix.mulVec_smul, jack_vecMulVec_smul, jack_vecMulVec_mulVec hG, Matrix.mul_smul,
      Matrix.smul_mul, sq]
  simp only [jackVar, hdiff]
  rw [jack_centered_sum, hsq, ham, jack_vecMulVec_mulVec hG, smul_sub, smul_smul]
  congr 2
  field_simp

end Hansen.Resampling
