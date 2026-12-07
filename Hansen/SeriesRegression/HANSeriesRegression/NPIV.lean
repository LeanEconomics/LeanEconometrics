/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonparametric instrumental variables (§§20.26–20.29)

Hansen, *Econometrics* (2022), §20.26 (pp. 731–732), §20.27 (pp. 732–733), §20.28
(pp. 733–734) and §20.29 (pp. 734–735).

* (20.36) and p. 732: with `X = Z + u`, `u` independent of `Z`, the reduced form of `X^j` on
  powers of `Z` has coefficients `E[(z + u)^j] = Σ_{k ≤ j} C(j, k) E[u^{j−k}] z^k`
  (`npiv_moment_expand`); the coefficient matrix is lower triangular with unit diagonal, hence
  nonsingular for every `K = L` (`npiv_gamma_lowerTriangular`, `npiv_gamma_det`), and for
  `K = 3`, `E u = 0`, `E u² = σ²` it is `[[1,0,0],[0,1,0],[3σ²,0,1]]` (`npiv_gamma_three`).
* Proposition 20.1: for an integral operator `(Tδ)(z) = ∫ δ(x) f(x | z) dx`, `m` is identified
  (the unique solution of (20.37) in the class of functions for which the integrals exist) iff
  completeness holds (`prop_20_1`).
* The non-identification example: with `f(x | z) = 1/2` on `[z − 1, z + 1]` every 2-periodic `δ`
  integrating to zero on `[−1, 1]` satisfies (20.38) (`npiv_periodic_null`, footnote 10), in
  particular `δ(x) = sin(πx)` (`npiv_sin_pi_null`), so completeness fails
  (`npiv_not_complete`). The printed `δ(x) = sin(x/π)` is wrong: at `z = 1` the integral is
  `π(1 − cos(2/π)) > 0` (`npiv_sin_div_pi_printed_false`). `R² = 0.75` (`npiv_rsq`).
* (20.39): with `K = n^{1/(2r+2s+1)}` both terms of `K^{−s} + K^r (K/n)^{1/2}` equal
  `n^{−s/(2r+2s+1)}` (`npiv_rate_balance`); for `r > 0` the exponents are below the
  series-regression ones (`npiv_rate_slower`).
* §20.29: in `Y = m(X₁) + β₂X₂ + e`, `E[e | X₁] = 0`, every `β₂` is consistent with the moment
  condition for a suitable `m` (`npiv_partially_linear_not_identified`).
-/

open MeasureTheory intervalIntegral Real

namespace Hansen.SeriesRegression

/-- Hansen, (20.36) and p. 732: for `X = z + u`, `E[X^j] = Σ_{k ≤ j} C(j, k) E[u^{j−k}] z^k`
(the reduced-form coefficients of `X^j` on `1, z, …, z^j`). -/
theorem npiv_moment_expand {ν : Measure ℝ} (j : ℕ)
    (hint : ∀ k ≤ j, Integrable (fun u : ℝ => u ^ k) ν) (z : ℝ) :
    ∫ u, (z + u) ^ j ∂ν =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (∫ u, u ^ (j - k) ∂ν) * z ^ k := by
  have e : (fun u : ℝ => (z + u) ^ j) =
      fun u => ∑ k ∈ Finset.range (j + 1), z ^ k * u ^ (j - k) * (j.choose k : ℝ) := by
    funext u; rw [add_pow]
  rw [e, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [show (fun u : ℝ => z ^ k * u ^ (j - k) * (j.choose k : ℝ)) =
      fun u => (z ^ k * (j.choose k : ℝ)) * u ^ (j - k) by funext u; ring,
      MeasureTheory.integral_const_mul]
    ring
  · intro k hk
    exact ((hint (j - k) (Nat.sub_le j k)).const_mul (z ^ k)).mul_const _

/-- Hansen, (20.36), p. 732: the reduced-form coefficient matrix of `(X, X², …, X^K)` on
`(Z, Z², …, Z^K)` (intercepts ignored), entry `(j, k)` = `C(j+1, k+1) μ_{j−k}` for `k ≤ j`,
where `μ_i = E u^i`. -/
noncomputable def npivGamma (K : ℕ) (μ : ℕ → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  fun j k => if (k : ℕ) ≤ j then (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℝ) * μ (j - k) else 0

/-- Hansen, p. 732: the coefficient matrix is lower triangular. -/
theorem npiv_gamma_lowerTriangular (K : ℕ) (μ : ℕ → ℝ) : (npivGamma K μ).BlockTriangular
    OrderDual.toDual := by
  intro j k hjk
  have : ¬ ((k : ℕ) ≤ j) := by
    intro h
    exact (not_lt.mpr (Fin.le_iff_val_le_val.mpr h)) hjk
  simp [npivGamma, this]

/-- Hansen, p. 732: "lower triangular and full rank ... for any values of `K = L`": with
`μ₀ = 1` the diagonal is one, so `det Γ = 1`. -/
theorem npiv_gamma_det (K : ℕ) {μ : ℕ → ℝ} (hμ : μ 0 = 1) : (npivGamma K μ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (npiv_gamma_lowerTriangular K μ)]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [npivGamma, hμ]

/-- Hansen, p. 732: for `K = 3`, `E u = 0`, `E u² = σ²`, the coefficient matrix is
`[[1, 0, 0], [0, 1, 0], [3σ², 0, 1]]`. -/
theorem npiv_gamma_three {μ : ℕ → ℝ} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (σ2 : ℝ) (h2 : μ 2 = σ2) :
    npivGamma 3 μ = !![1, 0, 0; 0, 1, 0; 3 * σ2, 0, 1] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [npivGamma, h0, h1, h2, Nat.choose]

/-- Hansen, (20.37)–(20.38), p. 732: the integral operator `(Tδ)(z) = ∫ δ(x) f(x | z) dx`. -/
noncomputable def npivOp (f : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x, δ x * f x z

/-- Hansen, p. 732: the class of functions for which every integral in (20.37) exists. -/
def NpivClass (f : ℝ → ℝ → ℝ) : Set (ℝ → ℝ) :=
  {δ | ∀ z, Integrable (fun x => δ x * f x z)}

/-- **Proposition 20.1** (Hansen, p. 733): `m` is identified by (20.37) within the class of
functions for which the integrals exist — any two solutions with the same reduced form `μ(z)`
coincide — if and only if completeness holds: `∫ δ(x) f(x | z) dx = 0` for all `z` implies
`δ = 0`. -/
theorem prop_20_1 (f : ℝ → ℝ → ℝ) :
    (∀ m₁ ∈ NpivClass f, ∀ m₂ ∈ NpivClass f, npivOp f m₁ = npivOp f m₂ → m₁ = m₂) ↔
      (∀ δ ∈ NpivClass f, npivOp f δ = 0 → δ = 0) := by
  constructor
  · intro h δ hδ h0
    have hz : (0 : ℝ → ℝ) ∈ NpivClass f := fun z => by simp
    exact h δ hδ 0 hz (by rw [h0]; funext z; simp [npivOp])
  · intro h m₁ h₁ m₂ h₂ heq
    have hsub : (m₁ - m₂) ∈ NpivClass f := fun z => by
      exact ((h₁ z).sub (h₂ z)).congr (Filter.Eventually.of_forall fun x => by simp [sub_mul])
    have h0 : npivOp f (m₁ - m₂) = 0 := by
      funext z
      have := congrFun heq z
      simp only [npivOp, Pi.sub_apply, sub_mul, Pi.zero_apply] at this ⊢
      rw [integral_sub (h₁ z) (h₂ z), this, sub_self]
    exact sub_eq_zero.mp (h _ hsub h0)

/-- Hansen, p. 733: the reduced-form conditional density of `X = Z + u`, `u ∼ U[−1, 1]`,
`f(x | z) = 1/2` on `[z − 1, z + 1]`. -/
noncomputable def npivUnifDens (x z : ℝ) : ℝ :=
  (Set.Icc (z - 1) (z + 1)).indicator (fun _ => (1 : ℝ) / 2) x

/-- Hansen, p. 733: for this density, `(Tδ)(z) = (1/2) ∫_{z−1}^{z+1} δ`. -/
theorem npiv_op_unif (δ : ℝ → ℝ) (z : ℝ) :
    npivOp npivUnifDens δ z = (1 / 2) * ∫ x in (z - 1)..(z + 1), δ x := by
  have hle : z - 1 ≤ z + 1 := by linarith
  rw [npivOp, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Icc (z - 1) (z + 1)
  · simp [npivUnifDens, hx, mul_comm]
  · simp [npivUnifDens, hx]

/-- Hansen, p. 733, footnote 10: every `2`-periodic `δ` that integrates to zero on `[−1, 1]`
satisfies (20.38) for the uniform reduced form. -/
theorem npiv_periodic_null {δ : ℝ → ℝ} (hper : Function.Periodic δ 2)
    (h0 : ∫ x in (-1 : ℝ)..1, δ x = 0) (z : ℝ) : npivOp npivUnifDens δ z = 0 := by
  rw [npiv_op_unif]
  have := hper.intervalIntegral_add_eq (z - 1) (-1)
  rw [show z - 1 + 2 = z + 1 by ring, show (-1 : ℝ) + 2 = 1 by ring] at this
  rw [this, h0, mul_zero]

/-- Hansen, p. 733 (corrected): `δ(x) = sin(πx)` integrates to zero over every interval of
length `2`, so it satisfies (20.38). -/
theorem npiv_sin_pi_null (z : ℝ) : npivOp npivUnifDens (fun x => Real.sin (Real.pi * x)) z = 0 := by
  rw [npiv_op_unif]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hpi
    (a := z - 1) (b := z + 1)
  rw [h, integral_sin]
  have e1 : Real.pi * (z + 1) = Real.pi * (z - 1) + 2 * Real.pi := by ring
  rw [e1, Real.cos_add_two_pi]
  ring

/-- Hansen, p. 733 (corrected): completeness fails for the uniform reduced form, so `m` is not
identified: `δ(x) = sin(πx)` is a nonzero solution of (20.38) in the class. -/
theorem npiv_not_complete :
    ¬ ∀ δ ∈ NpivClass npivUnifDens, npivOp npivUnifDens δ = 0 → δ = 0 := by
  intro h
  have hcl : (fun x => Real.sin (Real.pi * x)) ∈ NpivClass npivUnifDens := by
    intro z
    have hc : Continuous fun x => Real.sin (Real.pi * x) := by fun_prop
    have heq : (fun x => Real.sin (Real.pi * x) * npivUnifDens x z) =
        (Set.Icc (z - 1) (z + 1)).indicator fun x => Real.sin (Real.pi * x) * (1 / 2) := by
      funext x
      by_cases hx : x ∈ Set.Icc (z - 1) (z + 1) <;> simp [npivUnifDens, hx]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (hc.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have := congrFun (h _ hcl (funext npiv_sin_pi_null)) (1 / 2)
  simp only [Pi.zero_apply] at this
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at this
  norm_num at this

/-- Hansen, p. 733 (misprint): the printed `δ(x) = sin(x/π)` does not satisfy (20.38): at
`z = 1`, `∫₀² sin(x/π) dx = π(1 − cos(2/π)) > 0`. -/
theorem npiv_sin_div_pi_printed_false :
    npivOp npivUnifDens (fun x => Real.sin (x / Real.pi)) 1 ≠ 0 := by
  rw [npiv_op_unif]
  have hpi : Real.pi⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hpi
    (a := 1 - 1) (b := 1 + 1)
  have e : (fun x => Real.sin (x / Real.pi)) = fun x => Real.sin (Real.pi⁻¹ * x) := by
    funext x; rw [div_eq_inv_mul]
  rw [e, h, integral_sin]
  have h2 : Real.pi⁻¹ * (1 + 1) = 2 / Real.pi := by ring
  have h0 : Real.pi⁻¹ * (1 - 1) = 0 := by ring
  rw [h2, h0, Real.cos_zero, inv_inv]
  have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hlt : 2 / Real.pi < Real.pi := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.two_le_pi]
  have hc : Real.cos (2 / Real.pi) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hpos
  have : 0 < Real.pi * (1 - Real.cos (2 / Real.pi)) :=
    mul_pos Real.pi_pos (by linarith)
  intro h'
  rw [smul_eq_mul] at h'
  nlinarith

/-- Hansen, p. 733: with `var Z = 1` and `u ∼ U[−1, 1]` (`var u = ∫_{−1}^{1} u²/2 = 1/3`), the
reduced form has `R² = var Z / (var Z + var u) = 0.75`. -/
theorem npiv_rsq : (∫ u in (-1 : ℝ)..1, u ^ 2 / 2) = 1 / 3 ∧
    (1 : ℝ) / (1 + (∫ u in (-1 : ℝ)..1, u ^ 2 / 2)) = 0.75 := by
  have h : (∫ u in (-1 : ℝ)..1, u ^ 2 / 2) = 1 / 3 := by
    rw [intervalIntegral.integral_div, integral_pow]; norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- Hansen, (20.39), pp. 733–734: with `K = n^{1/(2r+2s+1)}`, the bias `K^{−s}` and the standard
deviation `K^r (K/n)^{1/2}` are both `n^{−s/(2r+2s+1)}`. -/
theorem npiv_rate_balance {n r s : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let K := n ^ (1 / (2 * r + 2 * s + 1))
    K ^ (-s) = n ^ (-s / (2 * r + 2 * s + 1)) ∧
      K ^ r * (K / n) ^ ((1 : ℝ) / 2) = n ^ (-s / (2 * r + 2 * s + 1)) := by
  intro K
  have hd : 0 < 2 * r + 2 * s + 1 := by linarith
  have hK : 0 < K := Real.rpow_pos_of_pos hn _
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul hn.le]; congr 1; field_simp
  · rw [Real.div_rpow hK.le hn.le, ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le,
      mul_div_assoc', ← Real.rpow_add hn, ← Real.rpow_sub hn]
    congr 1
    field_simp
    ring

/-- Hansen, §20.28, p. 734: for `r > 0` the NPIV rates `K ∼ n^{1/(2r+5)}` and `n^{−2/(2r+5)}`
(`s = 2`) are slower than the series-regression rates `n^{1/5}` and `n^{−2/5}`. -/
theorem npiv_rate_slower {r : ℝ} (hr : 0 < r) :
    1 / (2 * r + 2 * 2 + 1) < 1 / 5 ∧ 2 / (2 * r + 2 * 2 + 1) < 2 / 5 := by
  constructor <;> apply div_lt_div_of_pos_left <;> linarith

/-- Hansen, (20.41), p. 735: `Y = m(X₁) + β₂X₂ + e` with `E[e | X₁] = 0` is not identified: the
moment condition `m(x₁) + β₂ E[X₂ | X₁ = x₁] = E[Y | X₁ = x₁]` has a solution `m` for every
`β₂`. -/
theorem npiv_partially_linear_not_identified (EY EX2 : ℝ → ℝ) (β₂ : ℝ) :
    ∃ m : ℝ → ℝ, ∀ x₁, m x₁ + β₂ * EX2 x₁ = EY x₁ :=
  ⟨fun x₁ => EY x₁ - β₂ * EX2 x₁, fun x₁ => by ring⟩

end Hansen.SeriesRegression
