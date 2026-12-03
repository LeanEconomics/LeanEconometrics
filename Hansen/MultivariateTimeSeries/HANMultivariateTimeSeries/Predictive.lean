/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.VAR

/-!
# Predictive regressions and local projections (Hansen §§15.14, 15.16–15.17, pp. 522–527,
and the proof of Theorem 15.12, pp. 544–545)

Bruce E. Hansen, *Econometrics* (2022).

* The companion (state-space) form of a VAR(p) path (`pred_companion_step`, Exercise 15.7): the
  stacked vector `ξ_t = (Y_t, …, Y_{t−p+1})` satisfies `ξ_t = c + Fξ_{t−1} + E_t`, and by
  iteration `ξ_{t+h} = Σ_{k<h} F^k(c + E_{t+h−k}) + F^hξ_t` (`pred_companion_iter`).
* Hansen, **Theorem 15.12** (p. 522) (`theorem_15_12`): if `Y_t` is a VAR(p) path then
  `Y_{t+h} = b_0 + B_1Y_t + ⋯ + B_pY_{t−p+1} + u_t` with `b_0 = (Σ_{k<h}Θ_k)a_0`,
  `B_j` the `(1, j)` block of `F^h`, and `u_t = Σ_{k=0}^{h−1} Θ_k e_{t+h−k}` a moving average of
  order `h − 1` in the innovations; the leading coefficient is `B_1 = Θ_h = IRF(h)`
  (`pred_B_zero`). If the future innovations are uncorrelated with the regressors
  (`E e_s = 0`, `E e_{a,s}Y_{b,r} = 0` for `r < s`), `u_t` is orthogonal to
  `(1, Y_t, …, Y_{t−p+1})` (`theorem_15_12_orth`), so `(b_0, B_1, …, B_p)` solve the normal
  equations of the `h`-step predictive regression; with `Q > 0` they are the projection
  coefficients (Hayashi's `eq_2_9_6`, `pred_proj_unique`).
* §15.16 local projections: the population value of the local-projection estimator
  `IRF(h) = B̂_1` is `Θ_h` (`pred_local_projection`).
* §15.17 regression on residuals (Chang–Sakata): `Y_{t+h} = μ + Θ_he_t + v_{t+h}` with
  `v_{t+h} = Σ_{ℓ<h}Θ_ℓe_{t+h−ℓ} + Σ_{ℓ>h}Θ_ℓe_{t+h−ℓ}` (`pred_chang_sakata`).

**Correction (proof of Theorem 15.12, p. 545).** After the first substitution the coefficient of
`Y_{t+h−p−1}` is printed `A_pA_p`; it is `A_1A_p` (`pred_two_last`, the two-step coefficients
`pred_two`; counterexample `pred_two_printed_false`). The errors are printed `A_1e_{t−1} + e_t`
where `A_1e_{t+h−1} + e_{t+h}` is meant (the timing of `theorem_15_12`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Companion form of a VAR(p) path -/

/-- Exercise 15.7 / §15.7: the stacked vector `ξ_t = (Y_t, Y_{t−1}, …, Y_{t−q})` of a path. -/
def predStack (q : ℕ) (y : ℤ → ι → ℝ) (t : ℤ) : Fin (q + 1) × ι → ℝ :=
  fun r => y (t - (r.1 : ℕ)) r.2

/-- The first-block embedding `(v, 0, …, 0)` of `v ∈ ℝ^ι`. -/
def predTop (q : ℕ) (v : ι → ℝ) : Fin (q + 1) × ι → ℝ :=
  fun r => if (r.1 : ℕ) = 0 then v r.2 else 0

/-- Hansen, Exercise 15.7 (p. 546), the VAR(1) (companion) form of a VAR(p): if
`y_t = a_0 + Σ_{i=0}^{q} A_{i+1}y_{t−1−i} + e_t` then `ξ_t = (a_0, 0, …) + Fξ_{t−1} + (e_t, 0, …)`
with `F` the companion matrix (F5's `varCompanion`). -/
theorem pred_companion_step {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) :
    predStack q y t = predTop q a0 + varCompanion q Φ *ᵥ predStack q y (t - 1) +
      predTop q (e t) := by
  funext r
  obtain ⟨i, a⟩ := r
  simp only [Pi.add_apply, predTop, predStack]
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = 0 := Fin.ext hi
    simp only [hi, ↓reduceIte, Nat.cast_zero, sub_zero]
    rw [hvar t]
    simp only [Pi.add_apply]
    congr 2
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range (fun i => (Φ (i + 1) *ᵥ y (t - 1 - i)) a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [varCompanion, hi', predStack, Matrix.mulVec, dotProduct, sub_sub]
  · have hi' : i ≠ 0 := fun h => hi (by simp [h])
    simp only [hi, ↓reduceIte, zero_add, add_zero]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (q + 1))]
    · rw [Finset.sum_eq_single a]
      · simp only [varCompanion, Matrix.of_apply, hi, ↓reduceIte,
          show (i : ℕ) - 1 + 1 = i by omega, and_self, one_mul]
        congr 1
        push_cast [show 1 ≤ (i : ℕ) by omega]
        ring
      · intro c _ hc
        simp [varCompanion, hi', Ne.symm hc]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ ((k : ℕ) + 1 = i) := fun h => hk (Fin.ext (by simp only; omega))
      simp [varCompanion, hi', this]
    · simp

/-- Iterating the companion form: `ξ_{t+h} = Σ_{k<h} F^k(c + E_{t+h−k}) + F^hξ_t`. -/
theorem pred_companion_iter {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) (h : ℕ) :
    predStack q y (t + h) = ∑ k ∈ Finset.range h, (varCompanion q Φ ^ k) *ᵥ
      (predTop q a0 + predTop q (e (t + h - k))) + (varCompanion q Φ ^ h) *ᵥ predStack q y t := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := pred_companion_step hvar (t + (h + 1 : ℕ))
    rw [show t + ((h + 1 : ℕ) : ℤ) - 1 = t + h by push_cast; ring, ih] at hs
    rw [hs, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, pow_succ',
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_mulVec, ← pow_succ', Nat.cast_zero, sub_zero]
    have e1 : ∀ k ∈ Finset.range h, (varCompanion q Φ ^ (k + 1)) *ᵥ
        (predTop q a0 + predTop q (e (t + h - k))) = (varCompanion q Φ ^ (k + 1)) *ᵥ
        (predTop q a0 + predTop q (e (t + ((h + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) := by
      intro k _
      congr 4
      push_cast
      ring
    rw [Finset.sum_congr rfl e1]
    abel

/-- The `(1, j)` block of `F^h`: the coefficient `B_{j+1}` of `Y_{t−j}` in the `h`-step
predictive regression (15.12). -/
noncomputable def predB (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) (j : Fin (q + 1)) :
    Matrix ι ι ℝ :=
  Matrix.of fun a b => (varCompanion q Φ ^ h) (0, a) (j, b)

/-- Hansen, Theorem 15.12 (p. 522): the leading coefficient is `B_1 = Θ_h = IRF(h)`. -/
theorem pred_B_zero (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) : predB q Φ h 0 = varPsi q Φ h := by
  ext a b
  rfl

/-- The top block of `F^kv`. -/
theorem pred_top_pow (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (k : ℕ) (v : Fin (q + 1) × ι → ℝ)
    (a : ι) : ((varCompanion q Φ ^ k) *ᵥ v) (0, a) = ∑ j : Fin (q + 1), (predB q Φ k j *ᵥ
      fun b => v (j, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Hansen, **Theorem 15.12** (p. 522): for a VAR(p) path,
`Y_{t+h} = b_0 + Σ_{j=0}^{q} B_{j+1}Y_{t−j} + u_t` with `b_0 = (Σ_{k<h}Θ_k)a_0`,
`u_t = Σ_{k=0}^{h−1}Θ_ke_{t+h−k}` (an MA(h−1) in the innovations) and `B_1 = Θ_h`. -/
theorem theorem_15_12 {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) (h : ℕ) :
    y (t + h) = (∑ k ∈ Finset.range h, varPsi q Φ k) *ᵥ a0 +
      ∑ j : Fin (q + 1), predB q Φ h j *ᵥ y (t - (j : ℕ)) +
        ∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ∧
      predB q Φ h 0 = varPsi q Φ h := by
  refine ⟨?_, pred_B_zero q Φ h⟩
  funext a
  have hit := congrFun (pred_companion_iter hvar t h) (0, a)
  simp only [predStack, Fin.val_zero, Nat.cast_zero, sub_zero, Pi.add_apply,
    Finset.sum_apply] at hit
  rw [hit]
  have h1 : ∀ c ∈ Finset.range h, ((varCompanion q Φ ^ c) *ᵥ
      (predTop q a0 + predTop q (e (t + h - c)))) (0, a) =
      (varPsi q Φ c *ᵥ a0) a + (varPsi q Φ c *ᵥ e (t + h - c)) a := by
    intro c _
    rw [pred_top_pow, Fin.sum_univ_succ, pred_B_zero]
    simp [predTop, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, pred_top_pow]
  have h2 : ∑ j : Fin (q + 1), (predB q Φ h j *ᵥ fun b => predStack q y t (j, b)) a =
      ∑ j : Fin (q + 1), (predB q Φ h j *ᵥ y (t - (j : ℕ))) a := rfl
  rw [h2]
  simp only [Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply]
  ring

/-- The two-step coefficients (first substitution in the proof of Theorem 15.12, p. 545):
`B_{j+1} = A_1A_{j+1} + A_{j+2}` for `j < q`. -/
theorem pred_two (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : Fin (q + 1)) (hj : (j : ℕ) < q) :
    predB q Φ 2 j = Φ 1 * Φ ((j : ℕ) + 1) + Φ ((j : ℕ) + 2) := by
  ext a b
  simp only [predB, Matrix.of_apply, pow_two, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.add_apply]
  rw [Fin.sum_univ_succ]
  simp only [varCompanion, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
  congr 1
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin q)]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    have : (j : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext (by simp only; omega))
    simp [this]
  · simp

/-- The last two-step coefficient (proof of Theorem 15.12, p. 545): the coefficient of
`Y_{t+h−p−1}` after the first substitution is `A_1A_p`. -/
theorem pred_two_last (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) :
    predB q Φ 2 (Fin.last q) = Φ 1 * Φ (q + 1) := by
  ext a b
  simp only [predB, Matrix.of_apply, pow_two, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp only [varCompanion, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Fin.val_last]
  have hz : ∀ k : Fin q, ∑ c, Φ ((k : ℕ) + 1 + 1) a c *
      (if q + 1 = (k : ℕ) + 1 ∧ c = b then (1 : ℝ) else 0) = 0 := fun k =>
    Finset.sum_eq_zero fun c _ => by
      simp [show q ≠ (k : ℕ) by omega]
  simp only [hz, Finset.sum_const_zero, add_zero]

/-- Hansen prints the coefficient `A_pA_p` (p. 545); it is false: for `m = 1`, `p = 2`,
`A_1 = 1`, `A_2 = 2` the coefficient is `A_1A_2 = 2 ≠ 4 = A_2A_2`. -/
theorem pred_two_printed_false : ∃ Φ : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    predB 1 Φ 2 (Fin.last 1) ≠ Φ 2 * Φ 2 := by
  refine ⟨fun ℓ => !![if ℓ = 1 then (1 : ℝ) else 2], fun h => ?_⟩
  rw [pred_two_last] at h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  simp [Matrix.mul_apply] at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hansen, Theorem 15.12 (p. 522), projection: if the VAR(p) equation holds almost surely and the
innovations are mean zero and uncorrelated with the past (`E e_{a,s} = 0`,
`E e_{a,s}Y_{b,r} = 0` for `r < s`), the predictive-regression error
`u_t = Σ_{k<h}Θ_ke_{t+h−k}` has mean zero and is uncorrelated with the regressors
`Y_t, …, Y_{t−q}`: `(b_0, B_1, …, B_p)` satisfy the normal equations of (15.12). -/
theorem theorem_15_12_orth {Y e : ℤ → Ω → ι → ℝ} {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ)
    (he0 : ∀ s a, ∫ ω, e s ω a ∂P = 0)
    (heY : ∀ s r, r < s → ∀ a b, ∫ ω, e s ω a * Y r ω b ∂P = 0)
    (hint : ∀ s a, Integrable (fun ω => e s ω a) P)
    (hintY : ∀ s r a b, Integrable (fun ω => e s ω a * Y r ω b) P) (t : ℤ) (h : ℕ) (a : ι) :
    ∫ ω, (∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ω) a ∂P = 0 ∧
      ∀ (j : ℕ) (b : ι), ∫ ω, (∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ω) a *
        Y (t - j) ω b ∂P = 0 := by
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine ⟨?_, fun j b => ?_⟩
  · rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ =>
      (hint _ c).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_finsetSum _ fun c _ => (hint _ c).const_mul _]
    exact Finset.sum_eq_zero fun c _ => by rw [integral_const_mul, he0, mul_zero]
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => by
      simp only [mul_assoc]; exact (hintY _ _ c b).const_mul _]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [integral_finsetSum _ fun c _ => by
      simp only [mul_assoc]; exact (hintY _ _ c b).const_mul _]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, heY _ _ (by rw [Finset.mem_range] at hk; omega), mul_zero]

/-- Hansen, §15.16 (p. 525), local projections: the population coefficient of the leading
regressor `Y_t` in the `h`-step predictive regression of a VAR(p) is `Θ_h = IRF(h)`, the target
of the local-projection estimator `IRF(h) = B̂_1` (Jordà). -/
theorem pred_local_projection (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    predB q Φ h 0 = varPsi q Φ h ∧ varPsi q Φ h = maCoef (varLag q Φ) h :=
  ⟨pred_B_zero q Φ h, (ma_coef_eq_varPsi q Φ h).symm⟩

omit [DecidableEq ι] in
/-- Hansen, §15.17 (p. 526), the Chang–Sakata regression: in the Wold representation
`Y_{t+h} = μ + Θ_he_t + v_{t+h}` with
`v_{t+h} = Σ_{ℓ=0}^{h−1}Θ_ℓe_{t+h−ℓ} + Σ_{ℓ≥h+1}Θ_ℓe_{t+h−ℓ}`. -/
theorem pred_chang_sakata {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (t + h - ℓ)) :
    μ + ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + h - ℓ) = μ + Θ h *ᵥ e t +
      (∑ ℓ ∈ Finset.range h, Θ ℓ *ᵥ e (t + h - ℓ) +
        ∑' ℓ : ℕ, Θ (ℓ + (h + 1)) *ᵥ e (t + h - ((ℓ + (h + 1) : ℕ) : ℤ))) := by
  rw [← hS.sum_add_tsum_nat_add (h + 1), Finset.sum_range_succ]
  simp only [show (t + h - h : ℤ) = t by ring]
  abel

end Hansen.MultivariateTimeSeries
