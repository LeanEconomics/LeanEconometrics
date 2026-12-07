/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NumericalMethods.NILegendre
import NumericalMethods.NILaguerre
import NumericalMethods.NIHermite
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import HANSeriesRegression.Basics

/-!
# Orthogonal polynomials (§20.4)

Hansen, *Econometrics* (2022), §20.4, pp. 710–711.

**Legendre** (`orth_legendre`, the book's formula `2^{−j} Σ_ℓ C(j, ℓ)²(x − 1)^{j−ℓ}(x + 1)^ℓ`):
it equals Miao's Rodrigues polynomial `Miao.NumericalMethods.ni_legendre` (Leibniz's rule,
`orth_legendre_eq_ni`); the first four (`orth_legendre_zero` … `_three`); the recurrence
`(j + 1)p_{j+1} = (2j + 1)x pⱼ − j p_{j−1}` (`orth_legendre_bonnet`, `orth_legendre_recurrence`,
from `p′_{n+1} = X p′ₙ + (n + 1)pₙ` and `p′_{n+2} = (2n + 3)p_{n+1} + p′ₙ`); `pⱼ(1) = 1`,
`pⱼ(−1) = (−1)ʲ`; orthogonality on `[−1, 1]` (uniform density; from Miao's
`ni_legendre_orthogonal_low`) and `∫_{−1}^{1} pⱼ² = 2/(2j + 1)` (`orth_legendre_sq_integral`);
Legendre's equation and `|pⱼ(x)| ≤ 1` on `[−1, 1]` (`orth_legendre_abs_le_one`, via the monotone
function `pⱼ² + (1 − x²)p′ⱼ²/(j(j + 1))`); the reparametrisation `X*_K = A_K X_K` with `A_K` lower
triangular with positive diagonal (`orth_legendreMatrix_mulVec`, `orth_legendreMatrix_det_pos`),
so `span{p₀, …, p_{K−1}} = span{1, …, x^{K−1}}`.

**Laguerre** (`orth_laguerre`, the book's `Σ_ℓ C(j, ℓ)(−x)^ℓ/ℓ!`): equal to Miao's Rodrigues
polynomial `ni_laguerre` (binomial expansion of `(D − 1)ⁿ`, `orth_laguerre_eq_ni`); the first
four; the recurrence `(j + 1)p_{j+1} = (2j + 1 − x)pⱼ − j p_{j−1}`; orthogonality on `[0, ∞)`
with weight `e^{−x}` (Miao's `ni_laguerre_orthogonal`).

**Hermite** (probabilists', `orth_hermite` = Mathlib's `Polynomial.hermite`): the first four; the
recurrence `p_{j+1} = x pⱼ − j p_{j−1}`; orthogonality under the standard normal
(`orth_hermite_orthogonal`, from Miao's physicists' `ni_hermite_orthogonal_low` via
`Hₙ(y) = 2^{n/2} Heₙ(√2 y)`); the explicit formula from Mathlib's `coeff_hermite_explicit`.

Departure (printed error, p. 711): the explicit Hermite formula is printed with `x^{ℓ−2j}`; the
exponent must be `j − 2ℓ` (`orth_hermite_formula`); as printed it fails at `j = 2`, `x = 2`
(`orth_hermite_formula_printed_false`: `−1/16 ≠ 3`). Orthogonality is stated as
`∫ pᵢpⱼ w = 0` with the book's weight `w` (for Legendre `w = 1` on `[−1, 1]`, i.e. the uniform
density up to the factor `1/2`). Sample orthogonalisation (R's `poly`) is not formalised.
-/

open Matrix Polynomial

namespace Hansen.SeriesRegression

open Miao.NumericalMethods

/-- Hansen, §20.4, p. 710: the Legendre polynomial
`p_j(x) = 2^{−j} Σ_{ℓ=0}^{j} C(j, ℓ)² (x − 1)^{j−ℓ} (x + 1)^ℓ`. -/
noncomputable def orth_legendre (j : ℕ) : ℝ[X] :=
  C ((2 : ℝ)⁻¹ ^ j) * ∑ l ∈ Finset.range (j + 1),
    C ((j.choose l : ℝ) ^ 2) * (X - 1) ^ (j - l) * (X + 1) ^ l

/-- Hansen, §20.4, p. 710: the book's formula is Rodrigues' Legendre polynomial
`((−1)ʲ/(2ʲ j!)) Dʲ(1 − X²)ʲ` of Miao (`Miao.NumericalMethods.ni_legendre`), by Leibniz's rule
applied to `(1 − X²)ʲ = (−1)ʲ (X + 1)ʲ (X − 1)ʲ`. -/
theorem orth_legendre_eq_ni (n : ℕ) : orth_legendre n = ni_legendre n := by
  have hfac : ((n.factorial : ℝ)) ≠ 0 := by positivity
  have h1 : (1 - X ^ 2 : ℝ[X]) = C (-1) * ((X + C 1) * (X - C 1)) := by
    simp only [map_neg, map_one]; ring
  have hL := iterate_derivative_mul (n := n) ((X + C (1 : ℝ)) ^ n) ((X - C 1) ^ n)
  simp only [ni_legendre, ni_legendreGen]
  rw [h1, mul_pow, mul_pow (X + C 1), ← C_pow, iterate_derivative_C_mul, hL, orth_legendre,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iterate_derivative_X_add_pow, iterate_derivative_X_sub_pow, Nat.sub_sub_self hk']
  have key : ((n.choose k : ℝ) * (n.descFactorial (n - k) : ℝ) * (n.descFactorial k : ℝ)) =
      n.factorial * (n.choose k : ℝ) ^ 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hk']
    rw [← Nat.choose_mul_factorial_mul_factorial hk']
    push_cast
    ring
  simp only [nsmul_eq_mul, map_one]
  rw [← C_eq_natCast, ← C_eq_natCast, ← C_eq_natCast]
  have e : C ((-1 : ℝ) ^ n / (2 ^ n * n.factorial)) * (C ((-1) ^ n) *
      (C (n.choose k : ℝ) * (C (n.descFactorial (n - k) : ℝ) * (X + 1) ^ k *
        (C (n.descFactorial k : ℝ) * (X - 1) ^ (n - k))))) =
      C ((-1 : ℝ) ^ n / (2 ^ n * n.factorial) * (-1) ^ n *
        ((n.choose k : ℝ) * (n.descFactorial (n - k) : ℝ) * (n.descFactorial k : ℝ))) *
        ((X - 1) ^ (n - k) * (X + 1) ^ k) := by
    simp only [map_mul]; ring
  rw [e, key]
  have e2 : C ((2 : ℝ)⁻¹ ^ n) * (C ((n.choose k : ℝ) ^ 2) * (X - 1) ^ (n - k) * (X + 1) ^ k) =
      C ((2 : ℝ)⁻¹ ^ n * (n.choose k : ℝ) ^ 2) * ((X - 1) ^ (n - k) * (X + 1) ^ k) := by
    simp only [map_mul]; ring
  rw [e2]
  congr 2
  field_simp
  have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have h3 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ((1 : ℝ) / 2) ^ n * (n.choose k : ℝ) ^ 2 * 2 ^ n
      = (((1 : ℝ) / 2) ^ n * 2 ^ n) * (n.choose k : ℝ) ^ 2 := by ring
    _ = (n.choose k : ℝ) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 := by rw [h2, h3]; ring
    _ = _ := by ring

/-- Hansen, §20.4, p. 710: `p_j(1) = 1`. -/
theorem orth_legendre_eval_one (j : ℕ) : (orth_legendre j).eval 1 = 1 := by
  simp only [orth_legendre, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single j]
  · simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_pow, one_mul]
    rw [← mul_pow]; norm_num
  · intro l hl hlj
    have : 0 < j - l := by have := Finset.mem_range.mp hl; omega
    simp [zero_pow this.ne']
  · intro h; simp at h

/-- Hansen, §20.4, p. 710: `p_j(−1) = (−1)ʲ`. -/
theorem orth_legendre_eval_neg_one (j : ℕ) : (orth_legendre j).eval (-1) = (-1) ^ j := by
  simp only [orth_legendre, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add,
    eval_X, eval_one]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, Nat.cast_one, one_pow, one_mul,
      mul_one]
    rw [← mul_pow]; norm_num
  · intro l _ hl0
    simp [zero_pow hl0]
  · intro h; simp at h

/-- Hansen, §20.4, p. 710 (proof step): `D^{m+2}((1 − X²)g) = (1 − X²)D^{m+2}g
− 2(m + 2)X D^{m+1}g − (m + 2)(m + 1)D^m g` (Leibniz's rule with a quadratic factor). -/
theorem orth_iterate_derivative_gen_mul (m : ℕ) (g : ℝ[X]) :
    derivative^[m + 2] ((1 - X ^ 2) * g) = (1 - X ^ 2) * derivative^[m + 2] g
      - 2 * ((m : ℝ[X]) + 2) * X * derivative^[m + 1] g
      - ((m : ℝ[X]) + 2) * ((m : ℝ[X]) + 1) * derivative^[m] g := by
  induction m with
  | zero =>
    simp [Function.iterate_succ_apply', derivative_mul]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Function.iterate_succ_apply', ih]
    simp only [Function.iterate_succ_apply', derivative_mul, derivative_sub, derivative_one,
      derivative_X_pow, derivative_X, derivative_add, derivative_natCast, derivative_ofNat,
      Nat.cast_add, Nat.cast_one]
    simp only [map_ofNat, Nat.cast_ofNat]
    ring

/-- Hansen, §20.4, p. 710 (proof step): `D(1 − X²)^{n+1} = −2(n + 1)(1 − X²)ⁿ X`. -/
theorem orth_derivative_gen_succ (n : ℕ) :
    derivative ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)) =
      C (-2 * ((n : ℝ) + 1)) * ((1 - X ^ 2) ^ n * X) := by
  rw [derivative_pow_succ]
  simp only [derivative_sub, derivative_one, derivative_X_pow, map_mul, map_neg, map_add,
    map_natCast, map_one, map_ofNat, Nat.cast_ofNat]
  ring

/-- Hansen, §20.4, p. 710 (proof step): `D²(1 − X²)^{n+2} = 4(n + 2)(n + 1)(1 − X²)ⁿ
− 2(n + 2)(2n + 3)(1 − X²)^{n+1}`. -/
theorem orth_derivative_two_gen (n : ℕ) :
    derivative (derivative ((1 - X ^ 2 : ℝ[X]) ^ (n + 2))) =
      C (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * (1 - X ^ 2) ^ n
        - C (2 * ((n : ℝ) + 2) * (2 * n + 3)) * (1 - X ^ 2) ^ (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, orth_derivative_gen_succ, derivative_C_mul,
    derivative_mul, orth_derivative_gen_succ]
  simp only [derivative_X, pow_succ, map_mul, map_neg, map_add, map_natCast, map_one, map_ofNat]
  push_cast
  ring

/-- Hansen, §20.4, p. 710 (proof step): with `Rₙ = Dⁿ(1 − X²)ⁿ`,
`D R_{n+1} = −2(n + 1)(X D Rₙ + (n + 1)Rₙ)`. -/
theorem orth_gen_deriv_A (n : ℕ) :
    derivative (derivative (derivative^[n] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)))) =
      C (-2 * ((n : ℝ) + 1)) * (derivative (derivative^[n] ((1 - X ^ 2) ^ n)) * X
        + ((n : ℝ[X]) + 1) * derivative^[n] ((1 - X ^ 2) ^ n)) := by
  have h := congrArg (derivative^[n + 1]) (orth_derivative_gen_succ n)
  simp only [iterate_derivative_C_mul, iterate_derivative_mul_X, Nat.add_sub_cancel,
    nsmul_eq_mul] at h
  simp only [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h ⊢
  push_cast at h ⊢
  linear_combination h

/-- Hansen, §20.4, p. 710 (proof step): `D R_{n+2} = (n + 2)(4(n + 1) D Rₙ
− 2(2n + 3) R_{n+1})` with `Rₙ = Dⁿ(1 − X²)ⁿ`. -/
theorem orth_gen_deriv_B (n : ℕ) :
    derivative (derivative^[n + 2] ((1 - X ^ 2 : ℝ[X]) ^ (n + 2))) =
      C (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * derivative^[n + 1] ((1 - X ^ 2) ^ n)
        - C (2 * ((n : ℝ) + 2) * (2 * n + 3)) * derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1)) := by
  have h := congrArg (derivative^[n + 1]) (orth_derivative_two_gen n)
  simp only [iterate_derivative_sub, iterate_derivative_C_mul] at h
  rw [← h, ← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply,
    ← Function.iterate_succ_apply]

/-- Hansen, §20.4, p. 710 (proof step): the Legendre differential equation for
`R_{n+1} = D^{n+1}(1 − X²)^{n+1}`: `(1 − X²)R″ − 2X R′ + (n + 1)(n + 2)R = 0`. -/
theorem orth_gen_ode (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (derivative^[n + 1] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1))))
      - 2 * X * derivative (derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1)))
      + ((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2) * derivative^[n + 1] ((1 - X ^ 2) ^ (n + 1))
      = 0 := by
  have h1 : (1 - X ^ 2 : ℝ[X]) * derivative ((1 - X ^ 2) ^ (n + 1)) =
      C (-2 * ((n : ℝ) + 1)) * ((1 - X ^ 2) ^ (n + 1) * X) := by
    rw [orth_derivative_gen_succ, pow_succ]; ring
  have h2 := congrArg (derivative^[n + 2]) h1
  rw [orth_iterate_derivative_gen_mul, iterate_derivative_C_mul, iterate_derivative_mul_X]
    at h2
  simp only [← Function.iterate_succ_apply, nsmul_eq_mul, show n + 2 - 1 = n + 1 from rfl]
    at h2
  simp only [Function.iterate_succ_apply'] at h2 ⊢
  push_cast at h2 ⊢
  simp only [map_mul, map_neg, map_add, map_natCast, map_one, map_ofNat] at h2
  linear_combination h2

/-- Hansen, §20.4, p. 710 (proof step): `p′_{n+1} = X p′ₙ + (n + 1)pₙ`. -/
theorem orth_legendre_deriv_succ (n : ℕ) :
    derivative (orth_legendre (n + 1)) =
      X * derivative (orth_legendre n) + ((n : ℝ[X]) + 1) * orth_legendre n := by
  simp only [orth_legendre_eq_ni, ni_legendre, ni_legendreGen, derivative_C_mul]
  have h := orth_gen_deriv_A n
  simp only [Function.iterate_succ_apply'] at h ⊢
  rw [h]
  have hc : (-1 : ℝ) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) * (-2 * ((n : ℝ) + 1))
      = (-1) ^ n / (2 ^ n * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have hC := congrArg C hc
  rw [map_mul] at hC
  linear_combination (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n)) * X
    + ((n : ℝ[X]) + 1) * (⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n)) * hC

/-- Hansen, §20.4, p. 710 (proof step): `p′_{n+2} = (2n + 3)p_{n+1} + p′ₙ`. -/
theorem orth_legendre_deriv_succ_succ (n : ℕ) :
    derivative (orth_legendre (n + 2)) =
      (2 * (n : ℝ[X]) + 3) * orth_legendre (n + 1) + derivative (orth_legendre n) := by
  simp only [orth_legendre_eq_ni, ni_legendre, ni_legendreGen, derivative_C_mul]
  rw [orth_gen_deriv_B n]
  simp only [Function.iterate_succ_apply']
  have hc1 : (-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ)) *
      (4 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) = (-1) ^ n / (2 ^ n * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have hc2 : (-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ)) *
      (2 * ((n : ℝ) + 2) * (2 * n + 3)) =
        -((2 * (n : ℝ) + 3) * ((-1) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)))) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have hC1 := congrArg C hc1
  rw [map_mul] at hC1
  have hC2 : C ((-1 : ℝ) ^ (n + 2) / (2 ^ (n + 2) * ((n + 2).factorial : ℝ))) *
      C (2 * ((n : ℝ) + 2) * (2 * n + 3)) = -((2 * (n : ℝ[X]) + 3) *
        C ((-1) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)))) := by
    rw [← map_mul, hc2, map_neg, map_mul]
    simp only [map_add, map_mul, map_natCast, map_ofNat]
  linear_combination (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ n))) * hC1
    - (derivative ((⇑derivative)^[n] ((1 - X ^ 2 : ℝ[X]) ^ (n + 1)))) * hC2

/-- Hansen, §20.4, p. 710: the recurrence `(n + 2)p_{n+2} = (2n + 3)X p_{n+1} − (n + 1)pₙ`
(the book's `(j + 1)p_{j+1} = (2j + 1)x pⱼ − j p_{j−1}` with `j = n + 1`; see
`orth_legendre_recurrence`). -/
theorem orth_legendre_bonnet (n : ℕ) :
    ((n : ℝ[X]) + 2) * orth_legendre (n + 2) =
      (2 * (n : ℝ[X]) + 3) * X * orth_legendre (n + 1) - ((n : ℝ[X]) + 1) * orth_legendre n := by
  set F : ℝ[X] := ((n : ℝ[X]) + 2) * orth_legendre (n + 2) -
    ((2 * (n : ℝ[X]) + 3) * X * orth_legendre (n + 1) - ((n : ℝ[X]) + 1) * orth_legendre n)
    with hF
  have hA := orth_legendre_deriv_succ (n + 1)
  have hB := orth_legendre_deriv_succ_succ n
  have hD : derivative F = 0 := by
    rw [hF]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast,
      derivative_ofNat, derivative_X, derivative_one]
    push_cast at hA
    linear_combination (2 * (n : ℝ[X]) + 3) * hA - ((n : ℝ[X]) + 1) * hB
  have h1 : F.eval 1 = 0 := by
    rw [hF]
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one,
      orth_legendre_eval_one]
    ring
  have hC := eq_C_of_derivative_eq_zero hD
  have h0 : F = 0 := by
    rw [hC] at h1 ⊢
    rw [eval_C] at h1
    rw [h1, map_zero]
  exact sub_eq_zero.mp h0

/-- Hansen, §20.4, p. 710: the recurrence `(j + 1)p_{j+1}(x) = (2j + 1)x pⱼ(x) − j p_{j−1}(x)`
for `j ≥ 1`. -/
theorem orth_legendre_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((j : ℝ) + 1) * (orth_legendre (j + 1)).eval x =
      (2 * (j : ℝ) + 1) * x * (orth_legendre j).eval x - j * (orth_legendre (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := congrArg (eval x) (orth_legendre_bonnet n)
  simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination h

/-- Hansen, §20.4, p. 710: `p₀(x) = 1`. -/
theorem orth_legendre_zero : orth_legendre 0 = 1 := by
  simp [orth_legendre]

/-- Hansen, §20.4, p. 710: `p₁(x) = x`. -/
theorem orth_legendre_one : orth_legendre 1 = X := by
  refine Polynomial.funext fun x => ?_
  simp [orth_legendre, Finset.sum_range_succ]
  ring

/-- Hansen, §20.4, p. 710: `p₂(x) = (3x² − 1)/2`. -/
theorem orth_legendre_two (x : ℝ) : (orth_legendre 2).eval x = (3 * x ^ 2 - 1) / 2 := by
  simp [orth_legendre, Finset.sum_range_succ, Nat.choose]
  ring

/-- Hansen, §20.4, p. 710: `p₃(x) = (5x³ − 3x)/2`. -/
theorem orth_legendre_three (x : ℝ) : (orth_legendre 3).eval x = (5 * x ^ 3 - 3 * x) / 2 := by
  simp [orth_legendre, Finset.sum_range_succ, Nat.choose]
  ring

/-- Hansen, §20.4, p. 710 (proof step): Legendre's differential equation
`(1 − X²)p″ₙ − 2X p′ₙ + n(n + 1)pₙ = 0`. -/
theorem orth_legendre_ode (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (orth_legendre n)) - 2 * X * derivative (orth_legendre n)
      + (n : ℝ[X]) * ((n : ℝ[X]) + 1) * orth_legendre n = 0 := by
  rcases n with _ | n
  · simp [orth_legendre_zero]
  · rw [orth_legendre_eq_ni]
    simp only [ni_legendre, ni_legendreGen, derivative_C_mul]
    have h := orth_gen_ode n
    push_cast
    linear_combination C ((-1 : ℝ) ^ (n + 1) / (2 ^ (n + 1) * ((n + 1).factorial : ℝ))) * h

/-- Hansen, §20.4, p. 710 (proof step): for `n ≥ 1`, the polynomial
`Fₙ = pₙ² + (1 − X²)p′ₙ²/(n(n + 1))` has derivative `2X p′ₙ²/(n(n + 1))`. -/
theorem orth_legendre_energy_deriv (n : ℕ) :
    derivative (orth_legendre (n + 1) ^ 2 + C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (1 - X ^ 2) * derivative (orth_legendre (n + 1)) ^ 2) =
      2 * C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * X * derivative (orth_legendre (n + 1)) ^ 2 := by
  have hode := orth_legendre_ode (n + 1)
  have hk : C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) =
      1 := by
    have : (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) = C (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
    rw [this, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_sub,
    derivative_one, derivative_X]
  push_cast at hode ⊢
  simp only [map_ofNat, pow_one]
  linear_combination (2 * C (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
    derivative (orth_legendre (n + 1))) * hode
    - (2 * orth_legendre (n + 1) * derivative (orth_legendre (n + 1))) * hk

/-- Hansen, §20.4, p. 710: `|pⱼ(x)| ≤ 1` on `[−1, 1]` (the function
`pⱼ² + (1 − x²)p′ⱼ²/(j(j + 1))` decreases on `[−1, 0]`, increases on `[0, 1]`, and equals `1`
at `±1`). -/
theorem orth_legendre_abs_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(orth_legendre j).eval x| ≤ 1 := by
  rcases j with _ | n
  · simp [orth_legendre_zero]
  set P := orth_legendre (n + 1) with hP
  set c : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  set F : ℝ[X] := P ^ 2 + C c * (1 - X ^ 2) * derivative P ^ 2 with hF
  have hDF : derivative F = 2 * C c * X * derivative P ^ 2 := orth_legendre_energy_deriv n
  have hderiv : ∀ y, deriv (fun t => F.eval t) y = 2 * c * y * ((derivative P).eval y) ^ 2 := by
    intro y
    rw [Polynomial.deriv, hDF]
    simp
  have hF1 : F.eval 1 = 1 := by
    simp [hF, hP, orth_legendre_eval_one]
  have hFm1 : F.eval (-1) = 1 := by
    simp only [hF, hP, eval_add, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X,
      orth_legendre_eval_neg_one]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hle : P.eval x ^ 2 ≤ F.eval x := by
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have : 0 ≤ c * (1 - x ^ 2) * (derivative P).eval x ^ 2 := by positivity
    simp only [hF, eval_add, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    linarith
  have hFx : F.eval x ≤ 1 := by
    rcases le_total 0 x with h0 | h0
    · have hmono : MonotoneOn (fun t => F.eval t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [hderiv]
        have := hy.1.le
        positivity
      have := hmono ⟨h0, hx.2⟩ ⟨zero_le_one, le_rfl⟩ hx.2
      simpa [hF1] using this
    · have hanti : AntitoneOn (fun t => F.eval t) (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [hderiv]
        have h2 : 0 ≤ 2 * c * ((derivative P).eval y) ^ 2 := by positivity
        nlinarith [hy.2]
      have := hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, h0⟩ hx.1
      simpa [hFm1] using this
  rw [← sq_le_one_iff_abs_le_one]
  linarith

/-- Hansen, §20.4, p. 710: `pⱼ` is a polynomial of degree at most `j`. -/
theorem orth_legendre_natDegree_le (n : ℕ) : (orth_legendre n).natDegree ≤ n := by
  rw [orth_legendre_eq_ni]; exact ni_legendre_natDegree_le n

/-- Hansen, §20.4, p. 710: `∫_{−1}^{1} q pₙ = 0` for every polynomial `q` of degree `< n`
(Miao's `ni_legendre_orthogonal_low`). -/
theorem orth_legendre_integral_mul_low (q : ℝ[X]) {n : ℕ} (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (orth_legendre n).eval x = 0 := by
  rw [orth_legendre_eq_ni]; exact ni_legendre_orthogonal_low n q hq

/-- Hansen, §20.4, p. 710: the Legendre polynomials are orthogonal on `[−1, 1]` with respect to
the uniform density, `∫_{−1}^{1} pᵢ pⱼ = 0` for `i ≠ j` (Miao's `ni_legendre_orthogonal`). -/
theorem orth_legendre_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (-1 : ℝ)..1, (orth_legendre i).eval x * (orth_legendre j).eval x = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact orth_legendre_integral_mul_low _ ((orth_legendre_natDegree_le i).trans_lt h)
  · rw [← orth_legendre_integral_mul_low _ ((orth_legendre_natDegree_le j).trans_lt h)]
    exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

/-- Hansen, §20.4, p. 710 (proof step): with `Nⱼ = ∫_{−1}^{1} pⱼ²`,
`(2n + 5)N_{n+2} = (2n + 3)N_{n+1}`. -/
theorem orth_legendre_norm_step (n : ℕ) :
    (2 * (n : ℝ) + 5) * ∫ x in (-1 : ℝ)..1, (orth_legendre (n + 2)).eval x ^ 2 =
      (2 * (n : ℝ) + 3) * ∫ x in (-1 : ℝ)..1, (orth_legendre (n + 1)).eval x ^ 2 := by
  set P0 := orth_legendre n
  set P1 := orth_legendre (n + 1)
  set P2 := orth_legendre (n + 2)
  set P3 := orth_legendre (n + 3)
  have hb0 : ∀ x : ℝ, ((n : ℝ) + 2) * P2.eval x =
      (2 * (n : ℝ) + 3) * x * P1.eval x - ((n : ℝ) + 1) * P0.eval x := by
    intro x
    have h := congrArg (eval x) (orth_legendre_bonnet n)
    simpa only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] using h
  have hb1 : ∀ x : ℝ, ((n : ℝ) + 3) * P3.eval x =
      (2 * (n : ℝ) + 5) * x * P2.eval x - ((n : ℝ) + 2) * P1.eval x := by
    intro x
    have h := congrArg (eval x) (orth_legendre_bonnet (n + 1))
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
    push_cast at h
    linear_combination h
  have i02 : ∫ x in (-1 : ℝ)..1, P0.eval x * P2.eval x = 0 :=
    orth_legendre_orthogonal (by omega)
  have i31 : ∫ x in (-1 : ℝ)..1, P3.eval x * P1.eval x = 0 :=
    orth_legendre_orthogonal (by omega)
  have k1 : ((n : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, P2.eval x ^ 2 =
      (2 * (n : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, x * P1.eval x * P2.eval x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have e : ∀ x : ℝ, ((n : ℝ) + 2) * P2.eval x ^ 2 = (2 * (n : ℝ) + 3) *
        (x * P1.eval x * P2.eval x) - ((n : ℝ) + 1) * (P0.eval x * P2.eval x) := by
      intro x; linear_combination P2.eval x * hb0 x
    simp_rw [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i02, mul_zero, sub_zero]
    · exact (continuous_const.mul ((continuous_id.mul P1.continuous).mul
        P2.continuous)).intervalIntegrable _ _
    · exact (continuous_const.mul (P0.continuous.mul P2.continuous)).intervalIntegrable _ _
  have k2 : ((n : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, P1.eval x ^ 2 =
      (2 * (n : ℝ) + 5) * (∫ x in (-1 : ℝ)..1, x * P1.eval x * P2.eval x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have e : ∀ x : ℝ, ((n : ℝ) + 2) * P1.eval x ^ 2 = (2 * (n : ℝ) + 5) *
        (x * P1.eval x * P2.eval x) - ((n : ℝ) + 3) * (P3.eval x * P1.eval x) := by
      intro x; linear_combination P1.eval x * hb1 x
    simp_rw [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i31, mul_zero, sub_zero]
    · exact (continuous_const.mul ((continuous_id.mul P1.continuous).mul
        P2.continuous)).intervalIntegrable _ _
    · exact (continuous_const.mul (P3.continuous.mul P1.continuous)).intervalIntegrable _ _
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  apply mul_left_cancel₀ hn.ne'
  linear_combination (2 * (n : ℝ) + 5) * k1 - (2 * (n : ℝ) + 3) * k2

/-- Hansen, §20.4, p. 710: `∫_{−1}^{1} pⱼ² = 2/(2j + 1)`. -/
theorem orth_legendre_sq_integral (j : ℕ) :
    ∫ x in (-1 : ℝ)..1, (orth_legendre j).eval x ^ 2 = 2 / (2 * (j : ℝ) + 1) := by
  have hsucc : ∀ m : ℕ, ∫ x in (-1 : ℝ)..1, (orth_legendre (m + 1)).eval x ^ 2 =
      2 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, orth_legendre_one, eval_X, integral_pow]
      norm_num
    | succ m ih =>
      have h := orth_legendre_norm_step m
      rw [ih] at h
      have h5 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
      rw [show m + 1 + 1 = m + 2 from rfl]
      apply mul_left_cancel₀ h5.ne'
      rw [h]
      push_cast
      field_simp
      ring
  rcases j with _ | m
  · simp [orth_legendre_zero]; norm_num
  · exact hsucc m

/-- Hansen, §20.4, p. 710: the coefficient of `xʲ` in `pⱼ` is positive (so `pⱼ` has degree
exactly `j`); by the recurrence, `(n + 2)c_{n+2} = (2n + 3)c_{n+1}`. -/
theorem orth_legendre_coeff_self_pos (n : ℕ) : 0 < (orth_legendre n).coeff n := by
  have step : ∀ m : ℕ, ((m : ℝ) + 2) * (orth_legendre (m + 2)).coeff (m + 2) =
      (2 * (m : ℝ) + 3) * (orth_legendre (m + 1)).coeff (m + 1) := by
    intro m
    have hB : C ((m : ℝ) + 2) * orth_legendre (m + 2) = C (2 * (m : ℝ) + 3) *
        (X * orth_legendre (m + 1)) - C ((m : ℝ) + 1) * orth_legendre m := by
      have h := orth_legendre_bonnet m
      simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]
      linear_combination h
    have h := congrArg (fun p => coeff p (m + 2)) hB
    simp only [coeff_sub, coeff_C_mul, show m + 2 = (m + 1) + 1 from rfl, coeff_X_mul] at h
    rw [coeff_eq_zero_of_natDegree_lt ((orth_legendre_natDegree_le m).trans_lt (by omega)),
      mul_zero, sub_zero] at h
    exact h
  have two : ∀ m : ℕ, 0 < (orth_legendre m).coeff m ∧
      0 < (orth_legendre (m + 1)).coeff (m + 1) := by
    intro m
    induction m with
    | zero => simp [orth_legendre_zero, orth_legendre_one]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h := step m
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have : 0 < ((m : ℝ) + 2) * (orth_legendre (m + 2)).coeff (m + 2) := by
        rw [h]; exact mul_pos (by positivity) ih.2
      exact pos_of_mul_pos_right this hm.le
  exact (two n).1

/-- Hansen, §20.4, p. 710: the matrix `A_K` of Legendre coefficients,
`(A_K)_{jℓ} = coeff of xˡ in pⱼ`, so that `X*_K(x) = A_K X_K(x)`. -/
noncomputable def orth_legendreMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun j l => (orth_legendre j).coeff l

/-- Hansen, §20.4, p. 710: the Legendre regressors are a linear transformation of the power
basis, `(p₀(x), …, p_{K−1}(x))′ = A_K X_K(x)`. -/
theorem orth_legendreMatrix_mulVec (K : ℕ) (x : ℝ) :
    orth_legendreMatrix K *ᵥ powerBasis K x = fun j : Fin K => (orth_legendre j).eval x := by
  funext j
  have hdeg : (orth_legendre j).natDegree < K :=
    (orth_legendre_natDegree_le j).trans_lt j.isLt
  rw [eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun l => (orth_legendre j).coeff l * x ^ l) K]
  simp only [Matrix.mulVec, dotProduct, orth_legendreMatrix, powerBasis]

/-- Hansen, §20.4, p. 710: `A_K` is lower triangular. -/
theorem orth_legendreMatrix_lowerTriangular (K : ℕ) :
    (orth_legendreMatrix K).IsLowerTriangular := by
  intro j l hjl
  exact coeff_eq_zero_of_natDegree_lt ((orth_legendre_natDegree_le j).trans_lt hjl)

/-- Hansen, §20.4, p. 710: `A_K` is invertible (lower triangular with positive diagonal), so
`span{p₀, …, p_{K−1}} = span{1, x, …, x^{K−1}}` and the Legendre regressors give the same series
regression as the power basis. -/
theorem orth_legendreMatrix_det_pos (K : ℕ) : 0 < (orth_legendreMatrix K).det := by
  rw [Matrix.det_of_isLowerTriangular _ (orth_legendreMatrix_lowerTriangular K)]
  exact Finset.prod_pos fun j _ => orth_legendre_coeff_self_pos j

/-- Hansen, §20.4, p. 711: the (probabilists') Hermite polynomial `pⱼ = Heⱼ`, Mathlib's
`Polynomial.hermite` mapped to `ℝ` (`He₀ = 1`, `He_{n+1} = X Heₙ − He′ₙ`). -/
noncomputable def orth_hermite (j : ℕ) : ℝ[X] :=
  (hermite j).map (Int.castRingHom ℝ)

/-- Hansen, §20.4, p. 711 (proof step): `He_{n+1} = X Heₙ − He′ₙ` (Mathlib's `hermite_succ`). -/
theorem orth_hermite_succ (n : ℕ) :
    orth_hermite (n + 1) = X * orth_hermite n - derivative (orth_hermite n) := by
  simp only [orth_hermite, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
    derivative_map]

/-- Hansen, §20.4, p. 711: `p₀(x) = 1`. -/
theorem orth_hermite_zero : orth_hermite 0 = 1 := by
  simp [orth_hermite]

/-- Hansen, §20.4, p. 711: `p₁(x) = x`. -/
theorem orth_hermite_one : orth_hermite 1 = X := by
  rw [orth_hermite_succ, orth_hermite_zero]; simp

/-- Hansen, §20.4, p. 711: `p₂(x) = x² − 1`. -/
theorem orth_hermite_two : orth_hermite 2 = X ^ 2 - 1 := by
  rw [orth_hermite_succ, orth_hermite_one, derivative_X]; ring

/-- Hansen, §20.4, p. 711: `p₃(x) = x³ − 3x`. -/
theorem orth_hermite_three : orth_hermite 3 = X ^ 3 - 3 * X := by
  rw [orth_hermite_succ, orth_hermite_two]
  simp only [derivative_sub, derivative_X_pow, derivative_one, Nat.cast_ofNat, map_ofNat]
  ring

/-- Hansen, §20.4, p. 711 (proof step): `He′_{n+1} = (n + 1)Heₙ`. -/
theorem orth_hermite_derivative (n : ℕ) :
    derivative (orth_hermite (n + 1)) = ((n : ℝ[X]) + 1) * orth_hermite n := by
  induction n with
  | zero => simp [orth_hermite_one, orth_hermite_zero]
  | succ n ih =>
    rw [orth_hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
      orth_hermite_succ n]
    simp only [derivative_mul, derivative_add, derivative_natCast, derivative_one, zero_mul,
      zero_add, add_zero]
    push_cast
    ring

/-- Hansen, §20.4, p. 711: the recurrence `p_{n+2} = X p_{n+1} − (n + 1)pₙ`. -/
theorem orth_hermite_recurrence_succ (n : ℕ) :
    orth_hermite (n + 2) = X * orth_hermite (n + 1) - ((n : ℝ[X]) + 1) * orth_hermite n := by
  rw [orth_hermite_succ (n + 1), orth_hermite_derivative]

/-- Hansen, §20.4, p. 711: the recurrence `p_{j+1}(x) = x pⱼ(x) − j p_{j−1}(x)` for `j ≥ 1`. -/
theorem orth_hermite_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    (orth_hermite (j + 1)).eval x =
      x * (orth_hermite j).eval x - j * (orth_hermite (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [orth_hermite_recurrence_succ n]
  simp only [eval_sub, eval_mul, eval_X, eval_add, eval_natCast, eval_one, Nat.add_sub_cancel]
  push_cast
  ring

/-- Hansen, §20.4, p. 711 (proof step): Miao's physicists' Hermite polynomials satisfy
`H_{n+1} = 2X Hₙ − H′ₙ`. -/
theorem orth_ni_hermite_succ (n : ℕ) :
    ni_hermite (n + 1) = 2 * X * ni_hermite n - derivative (ni_hermite n) := by
  simp only [ni_hermite, Function.iterate_succ_apply', ni_hermOp, derivative_C_mul, pow_succ,
    map_mul, map_neg, map_one]
  ring

/-- Hansen, §20.4, p. 711 (proof step): physicists' and probabilists' Hermite polynomials are
related by `Hₙ(y) = 2^{n/2} Heₙ(√2 y)` (Miao's `ni_hermite` against Mathlib's `hermite`). -/
theorem orth_ni_hermite_eq (n : ℕ) :
    ni_hermite n = C (√2 ^ n) * (orth_hermite n).comp (C √2 * X) := by
  have hs : (C √2 : ℝ[X]) * C √2 = 2 := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  induction n with
  | zero => simp [ni_hermite_zero, orth_hermite_zero]
  | succ n ih =>
    rw [orth_ni_hermite_succ, ih, orth_hermite_succ]
    simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, sub_comp, mul_comp,
      X_comp, zero_mul, zero_add, mul_one, pow_succ, map_mul]
    linear_combination (-(X * C (√2 ^ n) * (orth_hermite n).comp (C √2 * X))) * hs

/-- Hansen, §20.4, p. 711 (proof step): `∫ Hᵢ Hⱼ e^{−y²} dy = 0` for `i ≠ j` (Miao's
`ni_hermite_orthogonal_low`). -/
theorem orth_ni_hermite_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ y, (ni_hermite i).eval y * (ni_hermite j).eval y * Real.exp (-y ^ 2) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ni_hermite_orthogonal_low j _ ((ni_hermite_natDegree_le i).trans_lt h)
  · rw [← ni_hermite_orthogonal_low i _ ((ni_hermite_natDegree_le j).trans_lt h)]
    congr 1
    funext y
    ring

/-- Hansen, §20.4, p. 711: the Hermite polynomials are orthogonal with respect to the standard
normal density, `E[pᵢ(Z)pⱼ(Z)] = 0` for `Z ∼ N(0, 1)` and `i ≠ j` (from Miao's
`ni_hermite_orthogonal_low` after the substitution `x = √2 y`). -/
theorem orth_hermite_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x, (orth_hermite i).eval x * (orth_hermite j).eval x ∂(ProbabilityTheory.gaussianReal 0 1)
      = 0 := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  set g : ℝ → ℝ := fun x => (orth_hermite i).eval x * (orth_hermite j).eval x *
    Real.exp (-x ^ 2 / 2)
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ y, g (√2 * y) = (√2 ^ i * √2 ^ j)⁻¹ *
      ((ni_hermite i).eval y * (ni_hermite j).eval y * Real.exp (-y ^ 2)) := by
    intro y
    simp only [g, orth_ni_hermite_eq, eval_mul, eval_C, eval_comp, eval_X]
    have e : -(√2 * y) ^ 2 / 2 = -y ^ 2 := by rw [mul_pow, hs2]; ring
    rw [e]
    field_simp
  have hJ : ∫ x, g x = 0 := by
    have h := MeasureTheory.Measure.integral_comp_mul_left g √2
    simp only [key] at h
    rw [MeasureTheory.integral_const_mul, orth_ni_hermite_orthogonal hij, mul_zero] at h
    have hne : |(√2)⁻¹| ≠ 0 := by positivity
    exact (smul_eq_zero.mp h.symm).resolve_left hne
  have e : (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x •
      ((orth_hermite i).eval x * (orth_hermite j).eval x)) =
      fun x => (√(2 * Real.pi))⁻¹ * g x := by
    funext x
    simp only [ProbabilityTheory.gaussianPDFReal, g, smul_eq_mul, NNReal.coe_one, mul_one,
      sub_zero]
    ring
  rw [e, MeasureTheory.integral_const_mul, hJ, mul_zero]

/-- Hansen, §20.4, p. 711 (proof step): `(2m)! = 2^m m! (2m − 1)‼`. -/
theorem orth_factorial_two_mul (m : ℕ) :
    ((2 * m).factorial : ℝ) = 2 ^ m * m.factorial * (2 * m - 1).doubleFactorial := by
  rcases m with _ | n
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    ring

/-- Hansen, §20.4, p. 711 (corrected): the explicit formula
`pⱼ(x) = j! Σ_{ℓ=0}^{⌊j/2⌋} (−1/2)^ℓ x^{j−2ℓ}/(ℓ!(j − 2ℓ)!)` (the book prints the exponent as
`ℓ − 2j`; see `orth_hermite_formula_printed_false`), from Mathlib's `coeff_hermite_explicit`. -/
theorem orth_hermite_formula (j : ℕ) (x : ℝ) :
    (orth_hermite j).eval x = j.factorial * ∑ l ∈ Finset.range (j / 2 + 1),
      (-1 / 2 : ℝ) ^ l * x ^ (j - 2 * l) / (l.factorial * (j - 2 * l).factorial) := by
  have hpoly : orth_hermite j = ∑ l ∈ Finset.range (j / 2 + 1),
      C ((j.factorial : ℝ) * (-1 / 2 : ℝ) ^ l / (l.factorial * (j - 2 * l).factorial)) *
        X ^ (j - 2 * l) := by
    ext k
    simp only [orth_hermite, coeff_map, eq_intCast, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k ≤ j ∧ Even (j - k)
    · obtain ⟨hkj, m, hm⟩ := hk
      have hj : j = 2 * m + k := by omega
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        subst hj
        rw [show 2 * m + k - 2 * m = k by omega, coeff_hermite_explicit]
        have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + k) (k := k) (by omega)
        rw [show 2 * m + k - k = 2 * m by omega] at hc
        have hc' : ((2 * m + k).factorial : ℝ) =
            ((2 * m + k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * m).factorial : ℝ) := by
          rw [← hc]; push_cast; ring
        rw [hc', orth_factorial_two_mul]
        push_cast
        have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
        have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        have h3 : (2 : ℝ) ^ m * (-(1 / 2)) ^ m = (-1) ^ m := by rw [← mul_pow]; norm_num
        linear_combination (-((2 * m + k).choose k : ℝ)) * h3
      · intro l hl hlm
        have := Finset.mem_range.mp hl
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · intro hm'
        exact absurd (Finset.mem_range.mpr (by omega)) hm'
    · have hz : (hermite j).coeff k = 0 := by
        rcases Nat.lt_or_ge j k with hjk | hkj
        · exact coeff_hermite_of_lt hjk
        · apply coeff_hermite_of_odd_add
          have : ¬ Even (j - k) := fun h => hk ⟨hkj, h⟩
          rw [Nat.not_even_iff_odd] at this
          obtain ⟨r, hr⟩ := this
          exact ⟨r + k, by omega⟩
      rw [hz, Int.cast_zero]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      have hl' := Finset.mem_range.mp hl
      refine ite_eq_right_of_eq_false _ _ (eq_false fun hkl => ?_)
      exact hk ⟨by omega, ⟨l, by omega⟩⟩
  rw [hpoly]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Hansen, §20.4, p. 711, the formula as printed:
`j! Σ_{ℓ=0}^{⌊j/2⌋} (−1/2)^ℓ x^{ℓ−2j}/(ℓ!(j − 2ℓ)!)` (integer powers). -/
noncomputable def orth_hermite_printed (j : ℕ) (x : ℝ) : ℝ :=
  j.factorial * ∑ l ∈ Finset.range (j / 2 + 1),
    (-1 / 2 : ℝ) ^ l * x ^ ((l : ℤ) - 2 * j) / (l.factorial * (j - 2 * l).factorial)

/-- Hansen, §20.4, p. 711 (printed error): the printed Hermite formula is false; at `j = 2`,
`x = 2` it gives `−1/16`, while `p₂(2) = 2² − 1 = 3`. -/
theorem orth_hermite_formula_printed_false :
    orth_hermite_printed 2 2 = -1 / 16 ∧ (orth_hermite 2).eval 2 = 3 ∧
      orth_hermite_printed 2 2 ≠ (orth_hermite 2).eval 2 := by
  have h1 : orth_hermite_printed 2 2 = -1 / 16 := by
    simp [orth_hermite_printed, Finset.sum_range_succ]
    norm_num
  have h2 : (orth_hermite 2).eval 2 = 3 := by
    rw [orth_hermite_two]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Hansen, §20.4, p. 711: the Laguerre polynomial `pⱼ(x) = Σ_{ℓ=0}^{j} C(j, ℓ)(−x)^ℓ/ℓ!`
(coefficient form; see `orth_laguerre_eval`). -/
noncomputable def orth_laguerre (j : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (j + 1), C ((j.choose l : ℝ) * (-1) ^ l / l.factorial) * X ^ l

/-- Hansen, §20.4, p. 711: `pⱼ(x) = Σ_{ℓ=0}^{j} C(j, ℓ)(−x)^ℓ/ℓ!`. -/
theorem orth_laguerre_eval (j : ℕ) (x : ℝ) :
    (orth_laguerre j).eval x = ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (-x) ^ l /
      l.factorial := by
  simp only [orth_laguerre, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun l _ => by rw [neg_pow]; ring

/-- Hansen, §20.4, p. 711 (proof step): the coefficient of `xᵏ` in `pⱼ` is
`C(j, k)(−1)ᵏ/k!`. -/
theorem orth_laguerre_coeff (j k : ℕ) :
    (orth_laguerre j).coeff k = (j.choose k : ℝ) * (-1) ^ k / k.factorial := by
  simp only [orth_laguerre, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]
    simp

/-- Hansen, §20.4, p. 711 (proof step): `X p′_{n+1} = (n + 1)(p_{n+1} − pₙ)`. -/
theorem orth_laguerre_X_deriv (n : ℕ) :
    X * derivative (orth_laguerre (n + 1)) =
      ((n : ℝ[X]) + 1) * (orth_laguerre (n + 1) - orth_laguerre n) := by
  ext k
  rcases k with _ | k
  · simp [orth_laguerre_coeff]
  · rw [coeff_X_mul, coeff_derivative, show ((n : ℝ[X]) + 1) = C ((n : ℝ) + 1) by simp,
      coeff_C_mul, coeff_sub, orth_laguerre_coeff, orth_laguerre_coeff]
    have h1' : ((n : ℝ) + 1) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h2' : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    linear_combination (-((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))) * h1'
      - (((n : ℝ) + 1) * (-1) ^ (k + 1) / ((k + 1).factorial : ℝ)) * h2'

/-- Hansen, §20.4, p. 711 (proof step): `p′_{n+1} = p′ₙ − pₙ`. -/
theorem orth_laguerre_deriv_succ (n : ℕ) :
    derivative (orth_laguerre (n + 1)) = derivative (orth_laguerre n) - orth_laguerre n := by
  ext k
  rw [coeff_sub, coeff_derivative, coeff_derivative, orth_laguerre_coeff, orth_laguerre_coeff,
    orth_laguerre_coeff]
  have h2 : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  rw [h2, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [pow_succ]
  ring

/-- Hansen, §20.4, p. 711: the recurrence `(n + 2)p_{n+2} = (2n + 3 − X)p_{n+1} − (n + 1)pₙ`
(the book's `(j + 1)p_{j+1} = (2j + 1 − x)pⱼ − j p_{j−1}` with `j = n + 1`). -/
theorem orth_laguerre_recurrence_succ (n : ℕ) :
    ((n : ℝ[X]) + 2) * orth_laguerre (n + 2) =
      (2 * (n : ℝ[X]) + 3 - X) * orth_laguerre (n + 1) - ((n : ℝ[X]) + 1) * orth_laguerre n := by
  have hi1 := orth_laguerre_X_deriv (n + 1)
  have hi0 := orth_laguerre_X_deriv n
  have hii := orth_laguerre_deriv_succ (n + 1)
  push_cast at hi1
  linear_combination -hi1 + hi0 + X * hii

/-- Hansen, §20.4, p. 711: the recurrence `(j + 1)p_{j+1}(x) = (2j + 1 − x)pⱼ(x) − j p_{j−1}(x)`
for `j ≥ 1`. -/
theorem orth_laguerre_recurrence {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ((j : ℝ) + 1) * (orth_laguerre (j + 1)).eval x =
      (2 * (j : ℝ) + 1 - x) * (orth_laguerre j).eval x - j * (orth_laguerre (j - 1)).eval x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := congrArg (eval x) (orth_laguerre_recurrence_succ n)
  simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at h
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination h

/-- Hansen, §20.4, p. 711: `p₀ = 1`, `p₁(x) = 1 − x`. -/
theorem orth_laguerre_zero_one : orth_laguerre 0 = 1 ∧ orth_laguerre 1 = 1 - X := by
  constructor
  · simp [orth_laguerre]
  · simp [orth_laguerre, Finset.sum_range_succ]
    ring

/-- Hansen, §20.4, p. 711: `p₂(x) = (x² − 4x + 2)/2`. -/
theorem orth_laguerre_two (x : ℝ) : (orth_laguerre 2).eval x = (x ^ 2 - 4 * x + 2) / 2 := by
  simp [orth_laguerre_eval, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

/-- Hansen, §20.4, p. 711: `p₃(x) = (−x³ + 9x² − 18x + 6)/6`. -/
theorem orth_laguerre_three (x : ℝ) :
    (orth_laguerre 3).eval x = (-x ^ 3 + 9 * x ^ 2 - 18 * x + 6) / 6 := by
  simp [orth_laguerre_eval, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  ring

/-- Hansen, §20.4, p. 711 (proof step): `(D − 1)ⁿ q = Σ_m C(n, m)(−1)^{n−m} Dᵐ q`
(binomial expansion of commuting operators), for Miao's operator `ni_lagOp = D − 1`. -/
theorem orth_lagOp_iterate (n : ℕ) (q : ℝ[X]) :
    ni_lagOp^[n] q = ∑ m ∈ Finset.range (n + 1),
      C ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ)) * derivative^[m] q := by
  set T : Module.End ℝ ℝ[X] := (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])
  set U : Module.End ℝ ℝ[X] := algebraMap ℝ (Module.End ℝ ℝ[X]) (-1)
  have hT : ⇑(T + U) = ni_lagOp := by
    funext p
    simp only [T, U, ni_lagOp, LinearMap.add_apply, Module.algebraMap_end_apply, neg_smul,
      one_smul, sub_eq_add_neg]
  have hc : Commute T U := (Algebra.commutes (-1 : ℝ) T).symm
  rw [← hT, ← Module.End.coe_pow, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, ← map_natCast (algebraMap ℝ (Module.End ℝ ℝ[X])), mul_assoc, ← map_mul,
    Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.map_smul, Module.End.pow_apply,
    smul_eq_C_mul]

/-- Hansen, §20.4, p. 711: the book's Laguerre polynomial is Rodrigues' Laguerre polynomial
`(1/n!) (D − 1)ⁿ Xⁿ` of Miao (`Miao.NumericalMethods.ni_laguerre`). -/
theorem orth_laguerre_eq_ni (n : ℕ) : orth_laguerre n = ni_laguerre n := by
  rw [ni_laguerre, orth_lagOp_iterate]
  simp only [iterate_derivative_X_pow_eq_smul, smul_eq_C_mul]
  rw [← Finset.sum_range_reflect, Finset.mul_sum, orth_laguerre]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show n + 1 - 1 - l = n - l by omega, Nat.sub_sub_self hl', Nat.choose_symm hl']
  have hd := Nat.factorial_mul_descFactorial (n := n) (k := n - l) (by omega)
  rw [Nat.sub_sub_self hl'] at hd
  have hd' : (n.descFactorial (n - l) : ℝ) = n.factorial / l.factorial := by
    rw [← hd]; push_cast; field_simp
  rw [hd']
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [← mul_assoc, ← map_mul]
  congr 2
  field_simp

/-- Hansen, §20.4, p. 711: the Laguerre polynomials are orthogonal with respect to the
exponential density on `[0, ∞)`, `∫_0^∞ pᵢ pⱼ e^{−x} dx = 0` for `i ≠ j` (Miao's
`ni_laguerre_orthogonal`). -/
theorem orth_laguerre_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ∫ x in Set.Ioi (0 : ℝ), (orth_laguerre i).eval x * (orth_laguerre j).eval x *
      Real.exp (-x) = 0 := by
  simp only [orth_laguerre_eq_ni]
  exact ni_laguerre_orthogonal i j hij

end Hansen.SeriesRegression
