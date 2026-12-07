/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The noncentral chi-square density series (Hansen, §28.32, Theorems 28.16–28.17)

Hansen, *Econometrics* (2022), pp. 918–919: the Poisson-mixture formula (28.37) for the
noncentral chi-square density, Theorem 28.16, and the series used in the proof of Theorem 28.17
(Bock's identities).

Proved:
* the `χ²_r` density formula `f_r(x) = x^{r/2−1}e^{−x/2}/(2^{r/2}Γ(r/2))` (`chiDens`; Hansen
  calls it "the `χ²_K` density", read `χ²_r`), the step `f_{r+2}(x) = (x/r)f_r(x)`
  (`nc_chiDens_succ`) and the bound `f_{K+2i}(x) ≤ f_K(x)xⁱ/i!` (`nc_chiDens_le`);
* (28.37) as a convergent series (`ncDens`, `nc_summable`);
* **Theorem 28.16**: `f_K(x, λ) = (K/x)f_{K+2}(x, λ) + (λ/x)f_{K+4}(x, λ)` (`theorem_28_16`);
* the series in the proof of Theorem 28.17, corrected:
  `eˣ − e⁻ˣ = √π x Σᵢ (x²/4)ⁱ/(i!Γ(i + 3/2))` (`theorem_28_17_series`, via Legendre's
  duplication formula `i!Γ(i + 3/2) = √π(2i + 1)!/2^{2i+1}`, `nc_legendre`); the printed
  `(x²/2)ⁱ` series is `√2 sinh(√2 x) ≠ eˣ − e⁻ˣ` for `x > 0`, e.g. at `x = 1.3`
  (`theorem_28_17_series_printed_false`).

That (28.37) is the density of the noncentral law `χ²_K(λ)` of F3 (`ncChiSq`), Bock's identities
(28.38)–(28.39) and Theorem 28.10 built on them are not formalised (see the source map).
-/

namespace Hansen.ModelSelection

open Real Nat

/-- Hansen, p. 918: the `χ²_r` density `f_r(x) = x^{r/2−1}e^{−x/2}/(2^{r/2}Γ(r/2))` (`x > 0`). -/
noncomputable def chiDens (r : ℕ) (x : ℝ) : ℝ :=
  x ^ ((r : ℝ) / 2 - 1) * Real.exp (-x / 2) / (2 ^ ((r : ℝ) / 2) * Real.Gamma ((r : ℝ) / 2))

/-- The Poisson weights `e^{−λ/2}(λ/2)ⁱ/i!`. -/
noncomputable def poisW (lam : ℝ) (i : ℕ) : ℝ := Real.exp (-lam / 2) * (lam / 2) ^ i / i !

/-- Hansen, (28.37), p. 918: the noncentral chi-square density
`f_K(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{K+2i}(x)`. -/
noncomputable def ncDens (K : ℕ) (lam x : ℝ) : ℝ := ∑' i, poisW lam i * chiDens (K + 2 * i) x

theorem nc_chiDens_pos {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) : 0 < chiDens r x := by
  unfold chiDens
  have : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have := Real.Gamma_pos_of_pos this
  positivity

/-- `f_{r+2}(x) = (x/r)f_r(x)` for `r ≥ 1`, `x > 0`. -/
theorem nc_chiDens_succ {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    chiDens (r + 2) x = x / r * chiDens r x := by
  unfold chiDens
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : ((r + 2 : ℕ) : ℝ) / 2 - 1 = ((r : ℝ) / 2 - 1) + 1 := by push_cast; ring
  have e2 : ((r + 2 : ℕ) : ℝ) / 2 = (r : ℝ) / 2 + 1 := by push_cast; ring
  rw [e1, e2, Real.rpow_add hx, Real.rpow_one, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.Gamma_add_one (by positivity)]
  have hG : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : (0 : ℝ) < 2 ^ ((r : ℝ) / 2) := by positivity
  field_simp

/-- `f_{K+2i}(x) ≤ f_K(x)xⁱ/i!` (`K ≥ 1`, `x > 0`): the terms of (28.37) are dominated by an
exponential series. -/
theorem nc_chiDens_le {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    chiDens (K + 2 * i) x ≤ chiDens K x * x ^ i / i ! := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos : 0 < K + 2 * i := by omega
    rw [show K + 2 * (i + 1) = (K + 2 * i) + 2 by ring, nc_chiDens_succ hpos hx]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKi : ((i : ℝ) + 1) ≤ ((K + 2 * i : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : x / ((K + 2 * i : ℕ) : ℝ) ≤ x / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hKi
    have h0 : 0 ≤ chiDens (K + 2 * i) x := (nc_chiDens_pos hpos hx).le
    calc x / ((K + 2 * i : ℕ) : ℝ) * chiDens (K + 2 * i) x
        ≤ x / ((i : ℝ) + 1) * (chiDens K x * x ^ i / i !) :=
          mul_le_mul hdiv ih h0 (by positivity)
      _ = chiDens K x * x ^ (i + 1) / (i + 1)! := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- The series (28.37) converges (`K ≥ 1`, `x > 0`, `λ ≥ 0`). -/
theorem nc_summable {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    Summable fun i => poisW lam i * chiDens (K + 2 * i) x := by
  have hexp : Summable fun i : ℕ => chiDens K x * x ^ i / i ! := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial x).mul_left (chiDens K x)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hexp
  · exact mul_nonneg (by unfold poisW; positivity) (nc_chiDens_pos (by omega) hx).le
  · have hp : poisW lam i ≤ 1 := by
      unfold poisW
      have h1 : (lam / 2) ^ i / i ! ≤ Real.exp (lam / 2) := by
        have := Real.pow_div_factorial_le_exp (x := lam / 2) (by positivity) i
        exact this
      rw [mul_div_assoc]
      calc Real.exp (-lam / 2) * ((lam / 2) ^ i / i !) ≤ Real.exp (-lam / 2) * Real.exp (lam / 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc poisW lam i * chiDens (K + 2 * i) x ≤ 1 * chiDens (K + 2 * i) x :=
          mul_le_mul_of_nonneg_right hp (nc_chiDens_pos (by omega) hx).le
      _ ≤ chiDens K x * x ^ i / i ! := by rw [one_mul]; exact nc_chiDens_le hK hx i

/-- **Theorem 28.16** (Hansen, p. 918): the noncentral chi-square density (28.37) obeys
`f_K(x, λ) = (K/x)f_{K+2}(x, λ) + (λ/x)f_{K+4}(x, λ)` (`K ≥ 1`, `x > 0`, `λ ≥ 0`). -/
theorem theorem_28_16 {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    ncDens K lam x = K / x * ncDens (K + 2) lam x + lam / x * ncDens (K + 4) lam x := by
  have s2 := nc_summable (K := K + 2) (by omega) hl hx
  have s4 := nc_summable (K := K + 4) (by omega) hl hx
  -- termwise: p_i f_{K+2i} = (K/x) p_i f_{K+2+2i} + (1/x)(2i p_i) f_{K+2+2i}
  have hterm : ∀ i, poisW lam i * chiDens (K + 2 * i) x =
      K / x * (poisW lam i * chiDens (K + 2 + 2 * i) x) +
        1 / x * ((2 * i) * poisW lam i * chiDens (K + 2 + 2 * i) x) := by
    intro i
    have hpos : 0 < K + 2 * i := by omega
    rw [show K + 2 + 2 * i = (K + 2 * i) + 2 by ring, nc_chiDens_succ hpos hx]
    push_cast
    field_simp
  -- the shifted Poisson identity: 2i pᵢ = λ p_{i−1}
  have hshift : ∀ i, (2 * ((i + 1 : ℕ) : ℝ)) * poisW lam (i + 1) * chiDens (K + 2 + 2 * (i + 1)) x
      = lam * (poisW lam i * chiDens (K + 4 + 2 * i) x) := by
    intro i
    rw [show K + 2 + 2 * (i + 1) = K + 4 + 2 * i by ring]
    unfold poisW
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have sB : Summable fun i : ℕ => (2 * (i : ℝ)) * poisW lam i * chiDens (K + 2 + 2 * i) x := by
    rw [← summable_nat_add_iff 1]
    refine (s4.mul_left lam).congr fun i => ?_
    rw [hshift i]
  have hB : ∑' i : ℕ, (2 * (i : ℝ)) * poisW lam i * chiDens (K + 2 + 2 * i) x =
      lam * ncDens (K + 4) lam x := by
    rw [sB.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [ncDens, ← tsum_mul_left]
    exact tsum_congr fun i => hshift i
  unfold ncDens
  simp_rw [hterm]
  rw [(s2.mul_left _).tsum_add (sB.mul_left _), tsum_mul_left, tsum_mul_left]
  simp only [ncDens] at hB
  rw [hB]
  ring

/-- Legendre's duplication formula in the form used on p. 919:
`i!Γ(i + 3/2) = √π(2i + 1)!/2^{2i+1}`. -/
theorem nc_legendre (i : ℕ) :
    (i ! : ℝ) * Real.Gamma (i + 3 / 2) = √Real.pi * (2 * i + 1)! / 2 ^ (2 * i + 1) := by
  have h := Real.Gamma_mul_Gamma_add_half ((i : ℝ) + 1)
  rw [show ((i : ℝ) + 1) + 1 / 2 = i + 3 / 2 by ring, Real.Gamma_nat_eq_factorial] at h
  rw [show (2 : ℝ) * ((i : ℝ) + 1) = ((2 * i + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  rw [h]
  have e : (2 : ℝ) ^ (1 - (((2 * i + 1 : ℕ) : ℝ) + 1)) = (2 ^ (2 * i + 1))⁻¹ := by
    rw [show (1 : ℝ) - (((2 * i + 1 : ℕ) : ℝ) + 1) = -((2 * i + 1 : ℕ) : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [e]
  ring

/-- The `i`-th term of the corrected series: `√π x (x²/4)ⁱ/(i!Γ(i + 3/2)) = 2x^{2i+1}/(2i + 1)!`. -/
theorem nc_series_term (x : ℝ) (i : ℕ) :
    √Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) =
      2 * (x ^ (2 * i + 1) / (2 * i + 1)!) := by
  rw [nc_legendre]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hf : (0 : ℝ) < (2 * i + 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_pow, show (4 : ℝ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
  field_simp
  ring

/-- Hansen, proof of Theorem 28.17, p. 919 (corrected): `eˣ − e⁻ˣ = √π x Σᵢ (x²/4)ⁱ/(i!Γ(i + 3/2))`
for every real `x`. -/
theorem theorem_28_17_series (x : ℝ) :
    HasSum (fun i : ℕ => √Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))))
      (Real.exp x - Real.exp (-x)) := by
  simp_rw [nc_series_term]
  have h := (Real.hasSum_sinh x).mul_left 2
  rw [Real.sinh_eq] at h
  convert h using 1
  ring

/-- Hansen, p. 919: the printed series `√π x Σᵢ (x²/2)ⁱ/(i!Γ(i + 3/2))` is `√2 sinh(√2 x)`, which
differs from `eˣ − e⁻ˣ = 2 sinh x` for `x > 0` (the printed series is strictly larger); at
`x = 1.3` the values are `4.3331` and `3.3968`. -/
theorem theorem_28_17_series_printed_false {x : ℝ} (hx : 0 < x) :
    Real.exp x - Real.exp (-x) <
      ∑' i : ℕ, √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) := by
  have hc := (theorem_28_17_series x)
  have hterm : ∀ i : ℕ, √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) =
      2 ^ i * (√Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2)))) := by
    intro i
    rw [div_pow, div_pow, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
    have hG : 0 < Real.Gamma (i + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hf : (0 : ℝ) < i ! := by exact_mod_cast Nat.factorial_pos _
    field_simp
  -- summability of the printed series: it is `√2 sinh(√2 x)`'s series
  have hs : Summable fun i : ℕ =>
      √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) := by
    have h2 := (Real.hasSum_sinh (√2 * x)).summable.mul_left √2
    refine h2.congr fun i => ?_
    rw [hterm, nc_series_term]
    have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hss : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [mul_pow, pow_succ, pow_mul, hs2]
    linear_combination (2 ^ i * (x ^ (2 * i + 1) / (2 * i + 1)!)) * hss
  rw [← hc.tsum_eq]
  refine Summable.tsum_lt_tsum (i := 1) (fun i => ?_) ?_ hc.summable hs
  · rw [hterm, nc_series_term]
    have : 0 ≤ 2 * (x ^ (2 * i + 1) / (2 * i + 1)!) := by positivity
    exact le_mul_of_one_le_left this (one_le_pow₀ (by norm_num))
  · rw [hterm, nc_series_term]
    have : 0 < 2 * (x ^ (2 * 1 + 1) / (2 * 1 + 1)!) := by positivity
    simp only [pow_one]
    linarith

/-- Hansen, p. 919, the numerical check at `x = 1.3`: the printed series exceeds
`e^{1.3} − e^{−1.3}`. -/
theorem theorem_28_17_series_printed_false_at :
    Real.exp 1.3 - Real.exp (-1.3) <
      ∑' i : ℕ, √Real.pi * 1.3 * (((1.3 : ℝ) ^ 2 / 2) ^ i /
        ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) :=
  theorem_28_17_series_printed_false (by norm_num)

end Hansen.ModelSelection
