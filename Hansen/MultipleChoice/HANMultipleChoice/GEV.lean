/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultipleChoice.Logit

/-!
# Theorem 26.1: GEV errors give multinomial logit (Hansen, §26.3 and §26.13, pp. 831–832, 849–850)

The analytic content of McFadden's Theorem 26.1 for every dissimilarity parameter `τ > 0`.

* `gevS τ ε = Σ_ℓ exp(−ε_ℓ/τ)` and the partial derivative
  `F_j(ε) = ∂F/∂ε_j = exp(−S^τ) S^{τ−1} exp(−ε_j/τ)` of the GEV distribution function (26.3)
  (`gevPartial`, `gev_hasDerivAt`, `gev_partial_nonneg`, `gev_partial_continuous`).
* `eq_26_27_gev`: the integral (26.27) `∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv` with
  `μ_{jℓ} = m_j − m_ℓ` equals `exp(m_j/τ)/Σ_ℓ exp(m_ℓ/τ)`, by the computation on p. 850 and
  AKMM's `ev_integral`; `theorem_26_1` states it for `m_ℓ = X'β_ℓ`.
* `theorem_26_1_scale`: the response probabilities are the multinomial logit with coefficients
  `β_j/τ`; `theorem_26_1_tau_not_identified`: `(τ, β)` and `(τ', (τ'/τ)β)` give the same
  probabilities, so `τ` is not identified.
* Properties of (26.3) as a distribution function: values in `(0, 1)` (`gevCDF_pos`,
  `gevCDF_lt_one`), monotone in each argument (`gevCDF_mono`).

The passage from the integral (26.27) to `P[Y = j]` for a random vector with distribution
function (26.3) is `ChoiceFromCDF`; the existence of a probability law on `ℝ^J` with
distribution function (26.3) for `τ < 1` is not constructed here (see the source map).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- The inner sum `S(ε) = Σ_ℓ exp(−ε_ℓ/τ)` of (26.3). -/
noncomputable def gevS {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) : ℝ :=
  ∑ ℓ, Real.exp (-ε ℓ / τ)

/-- Hansen, p. 849: the partial derivative `F_j(ε) = ∂F(ε)/∂ε_j`
`= exp(−S^τ) S^{τ−1} exp(−ε_j/τ)` of the GEV distribution function (26.3). -/
noncomputable def gevPartial {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (-gevS τ ε ^ τ) * gevS τ ε ^ (τ - 1) * Real.exp (-ε j / τ)

/-- `S(ε) > 0`. -/
theorem gevS_pos {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (ε : ι → ℝ) : 0 < gevS τ ε :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- (26.3) in terms of `S`: `F(ε) = exp(−S(ε)^τ)`. -/
theorem gevCDF_eq {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) :
    gevCDF τ ε = Real.exp (-gevS τ ε ^ τ) := rfl

/-- The GEV distribution function (26.3) is positive. -/
theorem gevCDF_pos {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) : 0 < gevCDF τ ε :=
  Real.exp_pos _

/-- The GEV distribution function (26.3) is below one. -/
theorem gevCDF_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (ε : ι → ℝ) :
    gevCDF τ ε < 1 := by
  rw [gevCDF_eq, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact Real.rpow_pos_of_pos (gevS_pos τ ε) τ

/-- The GEV distribution function (26.3) is nondecreasing in each argument (`τ > 0`). -/
theorem gevCDF_mono {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ) {ε ε' : ι → ℝ}
    (h : ε ≤ ε') : gevCDF τ ε ≤ gevCDF τ ε' := by
  rw [gevCDF_eq, gevCDF_eq, Real.exp_le_exp, neg_le_neg_iff]
  refine Real.rpow_le_rpow (sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_ hτ.le
  refine sum_le_sum fun ℓ _ => Real.exp_le_exp.2 ?_
  exact div_le_div_of_nonneg_right (neg_le_neg (h ℓ)) hτ.le

/-- The partial derivative `F_j` is nonnegative. -/
theorem gev_partial_nonneg {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) (j : ι) :
    0 ≤ gevPartial τ ε j := by
  unfold gevPartial
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (Real.exp_pos _).le
  exact Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _

/-- The partial derivative `F_j` is continuous on `ℝ^J`. -/
theorem gev_partial_continuous {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (j : ι) :
    Continuous fun ε : ι → ℝ => gevPartial τ ε j := by
  unfold gevPartial
  have hS : Continuous fun ε : ι → ℝ => gevS τ ε := by unfold gevS; fun_prop
  refine ((Real.continuous_exp.comp ((hS.rpow_const fun ε => Or.inl (gevS_pos τ ε).ne').neg)).mul
    (hS.rpow_const fun ε => Or.inl (gevS_pos τ ε).ne')).mul ?_
  fun_prop

/-- `S` along the `j`-th coordinate: `S(ε with ε_j = t) = exp(−t/τ) + Σ_{ℓ ≠ j} exp(−ε_ℓ/τ)`. -/
theorem gevS_update {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (ε : ι → ℝ) (j : ι)
    (t : ℝ) :
    gevS τ (Function.update ε j t) =
      Real.exp (-t / τ) + ∑ ℓ ∈ univ.erase j, Real.exp (-ε ℓ / τ) := by
  unfold gevS
  rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  exact sum_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (ne_of_mem_erase hℓ)]

/-- **Hansen, p. 849**: `F_j = ∂F/∂ε_j`: the GEV distribution function (26.3) has partial
derivative `gevPartial τ ε j` in its `j`-th argument (`τ > 0`). -/
theorem gev_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (ε : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevCDF τ (Function.update ε j t)) (gevPartial τ ε j) (ε j) := by
  have hne : Nonempty ι := ⟨j⟩
  set C := ∑ ℓ ∈ univ.erase j, Real.exp (-ε ℓ / τ)
  have hfun : (fun t => gevCDF τ (Function.update ε j t)) =
      fun t => Real.exp (-(Real.exp (-t / τ) + C) ^ τ) := by
    funext t; rw [gevCDF_eq, gevS_update]
  have hSε : Real.exp (-ε j / τ) + C = gevS τ ε := by
    rw [← gevS_update, Function.update_eq_self]
  have hpos : 0 < Real.exp (-ε j / τ) + C := hSε ▸ gevS_pos τ ε
  have h1 : HasDerivAt (fun t => Real.exp (-t / τ) + C)
      (Real.exp (-ε j / τ) * (-1 / τ)) (ε j) := by
    have : HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) (ε j) := by
      simpa using ((hasDerivAt_id (ε j)).neg).div_const τ
    exact this.exp.add_const C
  have h2 := (h1.rpow_const (p := τ) (Or.inl hpos.ne')).neg.exp
  rw [hfun]
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply]
  unfold gevPartial
  rw [← hSε]
  field_simp

/-- **Hansen, (26.27) and p. 850** for the GEV distribution (26.3): with
`μ_{jℓ} = m_j − m_ℓ`, `∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv = exp(m_j/τ)/Σ_ℓ exp(m_ℓ/τ)`
for every `τ > 0`. -/
theorem eq_26_27_gev {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ) (m : ι → ℝ) (j : ι) :
    ∫ v, gevPartial τ (fun ℓ => v + (m j - m ℓ)) j = logitProb (fun ℓ => m ℓ / τ) j := by
  have hne : Nonempty ι := ⟨j⟩
  set A := ∑ ℓ, Real.exp ((m ℓ - m j) / τ) with hA
  have hApos : 0 < A := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hc : 0 < A ^ τ := Real.rpow_pos_of_pos hApos τ
  have hS : ∀ v, gevS τ (fun ℓ => v + (m j - m ℓ)) = Real.exp (-v / τ) * A := by
    intro v
    unfold gevS
    rw [hA, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hpt : ∀ v, gevPartial τ (fun ℓ => v + (m j - m ℓ)) j =
      A ^ (τ - 1) * (Real.exp (-v) * Real.exp (-(A ^ τ * Real.exp (-v)))) := by
    intro v
    unfold gevPartial
    rw [hS, Real.mul_rpow (Real.exp_pos _).le hApos.le,
      Real.mul_rpow (Real.exp_pos _).le hApos.le, ← Real.exp_mul, ← Real.exp_mul]
    beta_reduce
    rw [sub_self, add_zero]
    have e1 : -v / τ * τ = -v := by field_simp
    rw [e1]
    have e2 : Real.exp (-v / τ * (τ - 1)) * Real.exp (-v / τ) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring_nf
    calc Real.exp (-(Real.exp (-v) * A ^ τ)) * (Real.exp (-v / τ * (τ - 1)) * A ^ (τ - 1)) *
          Real.exp (-v / τ)
        = A ^ (τ - 1) * ((Real.exp (-v / τ * (τ - 1)) * Real.exp (-v / τ)) *
          Real.exp (-(A ^ τ * Real.exp (-v)))) := by ring_nf
      _ = _ := by rw [e2]
  simp only [hpt]
  rw [integral_const_mul, ev_integral hc]
  unfold logitProb
  rw [Real.rpow_sub_one hApos.ne']
  have h1 : A ^ τ / A * (1 / A ^ τ) = 1 / A := by field_simp
  rw [h1]
  change _ = Real.exp (m j / τ) / ∑ ℓ, Real.exp (m ℓ / τ)
  have hA' : A = (∑ ℓ, Real.exp (m ℓ / τ)) / Real.exp (m j / τ) := by
    rw [hA, sum_div]
    exact sum_congr rfl fun ℓ _ => by rw [← Real.exp_sub]; congr 1; ring
  rw [hA', one_div, inv_div]

/-- **Theorem 26.1** (Hansen, p. 831; proof pp. 849–850): with `U_j* = X'β_j + ε_j` and GEV
errors (26.3), the integral (26.27) that gives `P[Y = j]` equals
`exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`, for every `τ > 0` (so for `0 < τ ≤ 1`). The identification of
(26.27) with `P[Y = j]` for a law with distribution function (26.3) is
`theorem_26_1_law`. -/
theorem theorem_26_1 {ι : Type*} [Fintype ι] {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (β : ι → Fin k → ℝ) (X : Fin k → ℝ) (j : ι) :
    ∫ v, gevPartial τ (fun ℓ => v + (X ⬝ᵥ β j - X ⬝ᵥ β ℓ)) j =
      Real.exp (X ⬝ᵥ β j / τ) / ∑ ℓ, Real.exp (X ⬝ᵥ β ℓ / τ) :=
  eq_26_27_gev hτ (fun ℓ => X ⬝ᵥ β ℓ) j

/-- Hansen, p. 832: the response probabilities of Theorem 26.1 are the multinomial logit (26.2)
with coefficients `β*_j = β_j/τ`. -/
theorem theorem_26_1_scale {ι : Type*} [Fintype ι] {k : ℕ} {τ : ℝ} (β : ι → Fin k → ℝ)
    (X : Fin k → ℝ) (j : ι) :
    logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j = mlogitP (fun ℓ => τ⁻¹ • β ℓ) X j := by
  unfold mlogitP
  congr 1
  funext ℓ
  rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- Hansen, p. 832: the dissimilarity parameter is not identified: `(τ, β)` and
`(τ', (τ'/τ)β)` give the same response probabilities. -/
theorem theorem_26_1_tau_not_identified {ι : Type*} [Fintype ι] {k : ℕ} {τ τ' : ℝ}
    (hτ : 0 < τ) (hτ' : 0 < τ') (β : ι → Fin k → ℝ) (X : Fin k → ℝ) (j : ι) :
    logitProb (fun ℓ => X ⬝ᵥ ((τ' / τ) • β ℓ) / τ') j = logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j := by
  congr 1
  funext ℓ
  rw [dotProduct_smul, smul_eq_mul]
  field_simp

end Hansen.MultipleChoice
