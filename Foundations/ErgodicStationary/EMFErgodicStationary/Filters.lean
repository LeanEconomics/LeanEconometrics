/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Roots

/-!
# Filters, lag polynomials and their inverses (Hayashi §6.1, pp. 369–375; Hansen §§14.17,
14.22, 14.25, 14.27, pp. 463–476)

A filter `a(L) = a₀ + a₁L + a₂L² + ⋯` is a real sequence `a : ℕ → ℝ`; the product of filters is
the convolution (6.1.12), which is the multiplication of formal power series
(`PowerSeries.mk a`). This module is deterministic; applying filters to processes is
`LinearProcess`.

* `filtConv`: Hayashi's convolution (6.1.12) `δ_j = Σ_{k+l=j} a_k b_l` (`filt_coeff_mul`), which
  is commutative (Hayashi p. 371, `filt_conv_comm`) and absolutely summable for absolutely
  summable inputs with `Σ δ_j = (Σ a_j)(Σ b_j)` (Hayashi p. 371, citing Fuller;
  `filt_summable_conv`, `filt_tsum_conv`).
* `filtInv`: the inverse filter (6.1.14), defined whenever `a₀ ≠ 0` (`eq_6_1_14`), commuting
  with `a` (`eq_6_1_15a`), with (6.1.15b) (`eq_6_1_15b`) and uniqueness (`filt_inv_unique`);
  `(1 − L)⁻¹ = 1 + L + L² + ⋯` is not absolutely summable (`filt_inv_one_sub_lag`), and
  `(1 − φL)⁻¹ = Σ φʲ Lʲ` ((6.1.20), Review Question 6.1.6, Hansen (14.30): `eq_6_1_20`).
* AR lag polynomials `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` (`arLag`, `arPoly`): the equations (6.1.16)
  for `ψ(L) = φ(L)⁻¹` (`eq_6_1_16`) and the homogeneous difference equation (6.1.17) for
  `j ≥ p` (`eq_6_1_17`, Hansen's recursion for the impulse responses, p. 475); the stability
  condition (6.1.18) (`IsStableAR`) and its equivalent (6.1.18') for the reversed polynomial
  (`eq_6_1_18'`).
* Hansen, **Theorem 14.24** (p. 475): if every root of `α(z)` has `|r| > 1` and `λ` bounds every
  `|r⁻¹|`, then `|b_j| ≤ (j + 1)^p λ^j` for the coefficients of `α(z)⁻¹` (`theorem_14_24`, from
  `filt_inv_coeff_bound` for any real polynomial with `α(0) = 1`), with `Σ|b_j| < ∞`. The proof
  factors `α(z) = Π_ℓ (1 − λ_ℓ z)` over `ℂ`, inverts each factor as a geometric series and bounds
  the coefficients of the product by induction on the number of factors; it gives Hansen's
  bound directly, without the binomial coefficient step.
* Hayashi, **Proposition 6.3** (p. 374) and (6.1.19): under the stability condition there are
  `A > 0` and `0 < b < 1` with `|ψ_j| < A bʲ`, so `ψ` is absolutely summable (`prop_6_3`); the
  lemma of Analytical Exercise 4(c) (`exercise_6_4_c`); the ARMA filter `φ(L)⁻¹θ(L)`
  (Hayashi Prop 6.5(a), Hansen Thm 14.25) is geometrically bounded too (`filt_arma_geom`,
  `filt_arma_bound`).
* The AR(1) illustration after Proposition 6.3 sets "`A = 1.1` and `b = φ`"; `b` must be `|φ|`
  (`filt_ar1_geom`, `filt_ar1_b_neg`; correction in `docs/corrections.md`).
-/

namespace Econometrics.ErgodicStationary

open Filter Topology

/-! ### Convolution and inverses -/

/-- Hayashi, (6.1.12), p. 370: the convolution `δ_j = α₀β_j + α₁β_{j−1} + ⋯ + α_jβ₀` of two
sequences, the coefficients of the product filter `δ(L) = α(L)β(L)`. -/
noncomputable def filtConv (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ kl ∈ Finset.antidiagonal j, a kl.1 * b kl.2

/-- The unit filter `1` (`δ₀ = 1`, `δ_j = 0` for `j ≥ 1`). -/
def filtOne (j : ℕ) : ℝ := if j = 0 then 1 else 0

/-- Hayashi, (6.1.14), p. 371: the coefficients of the inverse filter `α(L)⁻¹` (the inverse of
the formal power series; it is the inverse filter when `α₀ ≠ 0`, `eq_6_1_14`). -/
noncomputable def filtInv (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j (PowerSeries.mk a)⁻¹

/-- The product of filters is the product of power series. -/
theorem filt_coeff_mul (a b : ℕ → ℝ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.mk a * PowerSeries.mk b) = filtConv a b j := by
  simp [filtConv, PowerSeries.coeff_mul]

/-- The filter of a convolution is the product of the filters. -/
theorem filt_mk_conv (a b : ℕ → ℝ) :
    PowerSeries.mk (filtConv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext j
  rw [PowerSeries.coeff_mk, filt_coeff_mul]

/-- The unit filter is the power series `1`. -/
theorem filt_mk_one : PowerSeries.mk filtOne = 1 := by
  ext j
  simp [filtOne, PowerSeries.coeff_one]

/-- Hayashi, p. 371: filters are commutative, `α(L)β(L) = β(L)α(L)`. -/
theorem filt_conv_comm (a b : ℕ → ℝ) : filtConv a b = filtConv b a := by
  funext j
  rw [← filt_coeff_mul, mul_comm, filt_coeff_mul]

/-- Products of filters are associative. -/
theorem filt_conv_assoc (a b c : ℕ → ℝ) :
    filtConv (filtConv a b) c = filtConv a (filtConv b c) := by
  funext j
  rw [← filt_coeff_mul, filt_mk_conv, ← filt_coeff_mul, filt_mk_conv, mul_assoc]

/-- Hayashi, p. 371 (citing Fuller, p. 30): the convolution of two absolutely summable
sequences is absolutely summable. -/
theorem filt_summable_conv {a b : ℕ → ℝ} (ha : Summable fun j => |a j|)
    (hb : Summable fun j => |b j|) : Summable fun j => |filtConv a b j| := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := a) (g := b)
    (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)
  simpa [Real.norm_eq_abs, filtConv] using h

/-- The sum of the coefficients of a product filter, `δ(1) = α(1)β(1)`. -/
theorem filt_tsum_conv {a b : ℕ → ℝ} (ha : Summable fun j => |a j|)
    (hb : Summable fun j => |b j|) : ∑' j, filtConv a b j = (∑' j, a j) * ∑' j, b j := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)]
  rfl

/-- Hayashi, (6.1.14), p. 371: if `α₀ ≠ 0`, `α(L)α(L)⁻¹ = 1`. -/
theorem eq_6_1_14 {a : ℕ → ℝ} (ha : a 0 ≠ 0) : filtConv a (filtInv a) = filtOne := by
  funext j
  have h := PowerSeries.mul_inv_cancel (PowerSeries.mk a) (by simpa using ha)
  rw [← filt_coeff_mul]
  have e : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
    ext n
    simp [filtInv]
  rw [e, h, ← filt_mk_one, PowerSeries.coeff_mk]

/-- Hayashi, (6.1.15a), p. 372: inverses are commutative, `α(L)⁻¹α(L) = 1`. -/
theorem eq_6_1_15a {a : ℕ → ℝ} (ha : a 0 ≠ 0) : filtConv (filtInv a) a = filtOne := by
  rw [filt_conv_comm, eq_6_1_14 ha]

/-- The inverse filter as a power series. -/
theorem filt_mk_inv (a : ℕ → ℝ) : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
  ext n
  simp [filtInv]

/-- Uniqueness of the inverse: if `α(L)β(L) = 1` then `β(L) = α(L)⁻¹`. -/
theorem filt_inv_unique {a b : ℕ → ℝ} (h : filtConv a b = filtOne) : b = filtInv a := by
  have h1 : PowerSeries.mk a * PowerSeries.mk b = 1 := by
    rw [← filt_mk_conv, h, filt_mk_one]
  have ha : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h2 : PowerSeries.mk b = (PowerSeries.mk a)⁻¹ := by
    rw [← one_mul (PowerSeries.mk b), ← PowerSeries.inv_mul_cancel _ ha, mul_assoc, h1,
      mul_one]
  funext j
  rw [← PowerSeries.coeff_mk j b, h2]
  rfl

/-- Hayashi, (6.1.15b), p. 372 (Review Question 6.1.3): if `α₀ ≠ 0` and `β₀ ≠ 0`, then
`α(L)β(L) = δ(L)` iff `β(L) = α(L)⁻¹δ(L)`, iff `α(L) = δ(L)β(L)⁻¹`. -/
theorem eq_6_1_15b {a b d : ℕ → ℝ} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    (filtConv a b = d ↔ b = filtConv (filtInv a) d) ∧
      (filtConv a b = d ↔ a = filtConv d (filtInv b)) := by
  have ha' : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by simpa using ha
  have hb' : PowerSeries.constantCoeff (PowerSeries.mk b) ≠ 0 := by simpa using hb
  have key : ∀ u v : ℕ → ℝ, (u = v ↔ PowerSeries.mk u = PowerSeries.mk v) := by
    intro u v
    constructor
    · rintro rfl
      rfl
    · intro h
      funext j
      rw [← PowerSeries.coeff_mk j u, h, PowerSeries.coeff_mk]
  rw [key, key b, key a, filt_mk_conv, filt_mk_conv, filt_mk_conv, filt_mk_inv, filt_mk_inv]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← h, ← mul_assoc, PowerSeries.inv_mul_cancel _ ha', one_mul]
  · rw [h, ← mul_assoc, PowerSeries.mul_inv_cancel _ ha', one_mul]
  · rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ hb', mul_one]
  · rw [h, mul_assoc, PowerSeries.inv_mul_cancel _ hb', mul_one]

/-- `(1 − cX) Σ cⁿXⁿ = 1` in any commutative ring. -/
theorem filt_one_sub_mul_geom {R : Type*} [CommRing R] (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp [PowerSeries.coeff_one]
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp [pow_succ']

/-! ### AR lag polynomials -/

/-- The coefficients of the AR lag polynomial `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` (Hayashi (6.1.18),
p. 373; Hansen (14.39), p. 474). -/
def arLag (p : ℕ) (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ p then -φ j else 0

/-- The AR polynomial `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p` (Hayashi (6.1.18); Hansen (14.39)). -/
noncomputable def arPoly (p : ℕ) (φ : ℕ → ℝ) : Polynomial ℝ :=
  1 - ∑ i ∈ Finset.Icc 1 p, Polynomial.C (φ i) * Polynomial.X ^ i

/-- Hayashi, (6.1.18), p. 373 (the stability condition) and Hansen, p. 474 (the stationarity
condition): every root of `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p` lies outside the unit circle. -/
def IsStableAR (p : ℕ) (φ : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → 1 < ‖z‖

/-- The coefficients of `arPoly` are `arLag`. -/
theorem filt_arPoly_coeff (p : ℕ) (φ : ℕ → ℝ) (j : ℕ) : (arPoly p φ).coeff j = arLag p φ j := by
  simp only [arPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, arLag]
  rw [Finset.sum_ite_eq]
  by_cases h0 : j = 0
  · subst h0
    simp
  · have h0' : (0 : ℕ) ≠ j := fun h => h0 h.symm
    by_cases hp : j ≤ p
    · have hm : j ∈ Finset.Icc 1 p := Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, hp⟩
      simp [h0, hp, hm]
    · have hm : j ∉ Finset.Icc 1 p := fun h => hp (Finset.mem_Icc.1 h).2
      simp [h0, hp, hm]

/-- The AR polynomial evaluated at a complex number. -/
theorem filt_arPoly_eval (p : ℕ) (φ : ℕ → ℝ) (z : ℂ) :
    ((arPoly p φ).map Complex.ofRealHom).eval z = 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i := by
  simp [arPoly, Polynomial.map_sub, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- The AR polynomial has degree at most `p`. -/
theorem filt_arPoly_natDegree (p : ℕ) (φ : ℕ → ℝ) : (arPoly p φ).natDegree ≤ p := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [filt_arPoly_coeff, arLag]
  have h1 : N ≠ 0 := by omega
  have h2 : ¬ N ≤ p := by omega
  simp [h1, h2]

/-- Hayashi, (6.1.16), p. 373: the coefficients of `ψ(L) = φ(L)⁻¹` solve the system
`φ(L)ψ(L) = 1`, which gives `ψ₀ = 1`, `ψ₁ = φ₁`, `ψ₂ = φ₂ + φ₁²`, etc. -/
theorem eq_6_1_16 (p : ℕ) (φ : ℕ → ℝ) :
    filtConv (arLag p φ) (filtInv (arLag p φ)) = filtOne ∧ filtInv (arLag p φ) 0 = 1 ∧
      (1 ≤ p → filtInv (arLag p φ) 1 = φ 1) ∧
      (2 ≤ p → filtInv (arLag p φ) 2 = φ 2 + φ 1 ^ 2) := by
  have h0 : arLag p φ 0 ≠ 0 := by simp [arLag]
  have hc := eq_6_1_14 h0
  set ψ := filtInv (arLag p φ) with hψ
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  simp only [filtConv, filtOne, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero] at e0 e1 e2
  simp only [arLag] at e0 e1 e2
  have h0' : ψ 0 = 1 := by simpa using e0
  refine ⟨hc, h0', fun hp => ?_, fun hp => ?_⟩
  · have hp1 : (1 : ℕ) ≤ p := hp
    have e1' : ψ 1 + -φ 1 * ψ 0 = 0 := by simpa [hp1] using e1
    rw [h0'] at e1'
    linarith
  · have hp1 : (1 : ℕ) ≤ p := by omega
    have hp2 : (2 : ℕ) ≤ p := hp
    have e1' : ψ 1 + -φ 1 * ψ 0 = 0 := by simpa [hp1] using e1
    have e2' : ψ 2 + -φ 1 * ψ 1 + -φ 2 * ψ 0 = 0 := by simpa [hp1, hp2, add_assoc] using e2
    rw [h0'] at e1' e2'
    have h1' : ψ 1 = φ 1 := by linarith
    rw [h1'] at e2'
    linear_combination e2'

/-- Hayashi, (6.1.17), p. 373, and Hansen's recursion for the impulse responses (p. 475): for
`j ≥ p` (and `j ≥ 1`) the coefficients of `ψ(L) = φ(L)⁻¹` follow the homogeneous difference equation
`ψ_j = φ₁ψ_{j−1} + ⋯ + φ_pψ_{j−p}` (here `i + 1` runs over `1, …, p`). -/
theorem eq_6_1_17 (p : ℕ) (φ : ℕ → ℝ) {j : ℕ} (hj : p ≤ j) (hj0 : j ≠ 0) :
    filtInv (arLag p φ) j =
      ∑ i ∈ Finset.range p, φ (i + 1) * filtInv (arLag p φ) (j - (i + 1)) := by
  have h0 : arLag p φ 0 ≠ 0 := by simp [arLag]
  set ψ := filtInv (arLag p φ) with hψ
  have hc := congrFun (eq_6_1_14 h0) j
  rw [filtConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hsub : ∑ k ∈ Finset.range (j + 1), arLag p φ k * ψ (j - k) =
      ∑ k ∈ Finset.range (p + 1), arLag p φ k * ψ (j - k) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    have : ¬ k < p + 1 := fun h => hk (Finset.mem_range.2 h)
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]
  rw [hsub, Finset.sum_range_succ'] at hc
  have hrest : ∑ k ∈ Finset.range p, arLag p φ (k + 1) * ψ (j - (k + 1)) =
      -∑ i ∈ Finset.range p, φ (i + 1) * ψ (j - (i + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    simp [arLag, show k + 1 ≤ p by omega]
  rw [hrest] at hc
  simp only [filtOne, hj0, ↓reduceIte, arLag, Nat.sub_zero, one_mul] at hc
  linarith

/-- The geometric inverse as a filter identity: `(1 − φL)(1 + φL + φ²L² + ⋯) = 1`. -/
theorem filt_conv_ar1_geom (φ : ℝ) : filtConv (arLag 1 fun _ => φ) (fun j => φ ^ j) = filtOne := by
  have e : PowerSeries.mk (arLag 1 fun _ => φ) = 1 - PowerSeries.C φ * PowerSeries.X := by
    ext n
    rcases n with _ | _ | n
    · simp [arLag]
    · simp [arLag, PowerSeries.coeff_one]
    · rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp [arLag]
  funext j
  rw [← filt_coeff_mul, e, filt_one_sub_mul_geom, ← filt_mk_one, PowerSeries.coeff_mk]

/-- Hayashi, (6.1.20), p. 374, Review Question 6.1.6, and Hansen (14.30), p. 469:
`(1 − φL)⁻¹ = 1 + φL + φ²L² + ⋯`. -/
theorem eq_6_1_20 (φ : ℝ) : filtInv (arLag 1 fun _ => φ) = fun j => φ ^ j :=
  (filt_inv_unique (filt_conv_ar1_geom φ)).symm

/-- Hayashi, p. 372: the inverse of `1 − L` is `1 + L + L² + ⋯`, whose coefficients are not
absolutely summable ("an inverse filter may not be absolutely summable"). -/
theorem filt_inv_one_sub_lag :
    filtInv (arLag 1 fun _ => 1) = (fun _ => 1) ∧
      ¬ Summable fun j => |filtInv (arLag 1 fun _ => (1 : ℝ)) j| := by
  have h := eq_6_1_20 1
  simp only [one_pow] at h
  refine ⟨h, fun hs => ?_⟩
  rw [h] at hs
  have := hs.tendsto_atTop_zero
  simp only [abs_one] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-! ### Stability and the reversed polynomial -/

/-- Hayashi, (6.1.18'), p. 374: for `φ_p ≠ 0`, the stability condition (6.1.18) (roots of
`φ(z)` outside the unit circle) is equivalent to: every root of
`z^p − φ₁z^{p−1} − ⋯ − φ_{p−1}z − φ_p` lies inside the unit circle. -/
theorem eq_6_1_18' {p : ℕ} {φ : ℕ → ℝ} (hp : φ p ≠ 0) :
    IsStableAR p φ ↔ ∀ z : ℂ, z ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ (p - i) = 0 →
      ‖z‖ < 1 := by
  have key : ∀ z : ℂ, z ≠ 0 → z ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ (p - i) =
      z ^ p * (1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z⁻¹ ^ i) := by
    intro z hz
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Icc.1 hi).2
    rw [inv_pow, mul_left_comm, pow_sub₀ _ hz hi']
  constructor
  · intro hs z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0
        simp at hz
      · have : ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * (0 : ℂ) ^ (p - i) = φ p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro b hb hbp
            have := (Finset.mem_Icc.1 hb).2
            rw [zero_pow (by omega), mul_zero]
          · intro h
            exact absurd (Finset.mem_Icc.2 ⟨h0, le_rfl⟩) h
        rw [this, zero_pow h0.ne', zero_sub, neg_eq_zero] at hz
        exact hp (by exact_mod_cast hz)
    rw [key z hz0] at hz
    have h2 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz0)
    have h3 := hs z⁻¹ h2
    rw [norm_inv] at h3
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have := (one_lt_inv₀ hpos).1 h3
    exact this
  · intro hs z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * (0 : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [zero_pow (by have := (Finset.mem_Icc.1 hi).1; omega), mul_zero]
      rw [this, sub_zero] at hz
      exact one_ne_zero hz
    have hz' : z⁻¹ ^ p - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z⁻¹ ^ (p - i) = 0 := by
      rw [key z⁻¹ (inv_ne_zero hz0), inv_inv, hz, mul_zero]
    have h3 := hs z⁻¹ hz'
    rw [norm_inv] at h3
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact (inv_lt_one₀ hpos).1 h3

/-! ### Hansen's coefficient bound (Theorem 14.24) -/

/-- The coefficients of `Π_{μ ∈ s} (1 + μz + μ²z² + ⋯)` are bounded by `(j + 1)^{|s|} λ^j` when
every `|μ| ≤ λ`. -/
theorem filt_coeff_prod_geom_le (s : Multiset ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : ∀ μ ∈ s, ‖μ‖ ≤ lam) (j : ℕ) :
    ‖PowerSeries.coeff j (s.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖ ≤
      ((j : ℝ) + 1) ^ Multiset.card s * lam ^ j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, PowerSeries.coeff_one, Multiset.card_zero,
      pow_zero, one_mul]
    split_ifs with h
    · subst h
      simp
    · simpa using pow_nonneg hlam j
  | cons μ t ih =>
    have hμ : ‖μ‖ ≤ lam := hs μ (Multiset.mem_cons_self μ t)
    have ht : ∀ ν ∈ t, ‖ν‖ ≤ lam := fun ν hν => hs ν (Multiset.mem_cons_of_mem hν)
    rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_mul, Multiset.card_cons]
    calc ‖∑ kl ∈ Finset.antidiagonal j, PowerSeries.coeff kl.1 (PowerSeries.mk fun n => μ ^ n) *
          PowerSeries.coeff kl.2 (t.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖
        ≤ ∑ kl ∈ Finset.antidiagonal j, ((j : ℝ) + 1) ^ Multiset.card t * lam ^ j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl => ?_)
          have hkl' := Finset.mem_antidiagonal.1 hkl
          rw [norm_mul, PowerSeries.coeff_mk, norm_pow]
          have h1 := ih ht kl.2
          have h2 : ((kl.2 : ℝ) + 1) ^ Multiset.card t ≤ ((j : ℝ) + 1) ^ Multiset.card t := by
            gcongr
            exact_mod_cast (show kl.2 ≤ j by omega)
          calc ‖μ‖ ^ kl.1 * ‖PowerSeries.coeff kl.2
                (t.map fun μ => PowerSeries.mk fun n => μ ^ n).prod‖
              ≤ lam ^ kl.1 * (((kl.2 : ℝ) + 1) ^ Multiset.card t * lam ^ kl.2) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμ _) h1 (norm_nonneg _)
                  (pow_nonneg hlam _)
            _ ≤ lam ^ kl.1 * (((j : ℝ) + 1) ^ Multiset.card t * lam ^ kl.2) := by
                gcongr
            _ = ((j : ℝ) + 1) ^ Multiset.card t * lam ^ j := by
                rw [← hkl', pow_add]
                ring
      _ = ((j : ℝ) + 1) ^ (Multiset.card t + 1) * lam ^ j := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
          push_cast
          ring

/-- A product of linear factors with nonzero roots, normalised to constant term `1`:
`Π (X − r) = (Π (−r)) Π (1 − r⁻¹X)`. -/
theorem filt_prod_X_sub_C (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod =
      Polynomial.C (s.map fun r => -r).prod *
        ((s.map fun r => r⁻¹).map fun μ => 1 - Polynomial.C μ * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    have hr : r ≠ 0 := hs r (Multiset.mem_cons_self r t)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Polynomial.C_mul]
    have e : Polynomial.X - Polynomial.C r =
        Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr,
        Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [e]
    ring

/-- Hansen, Theorem 14.24 (p. 475), for any real polynomial `α` with `α(0) = 1`: if `λ ≥ 0`
bounds `|r⁻¹|` for every complex root `r` of `α`, the coefficients `b_j` of `α(z)⁻¹` satisfy
`|b_j| ≤ (j + 1)^{deg α} λ^j`. -/
theorem filt_inv_coeff_bound {a : Polynomial ℝ} (ha : a.coeff 0 = 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (hroots : ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → ‖z‖⁻¹ ≤ lam) (j : ℕ) :
    |filtInv (fun n => a.coeff n) j| ≤ ((j : ℝ) + 1) ^ a.natDegree * lam ^ j := by
  set α := a.map Complex.ofRealHom with hαdef
  have hα0 : α.coeff 0 = 1 := by simp [hαdef, ha]
  have hroot0 : ∀ r ∈ α.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have h := (Polynomial.mem_roots'.1 hr).2
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hα0] at h
    exact one_ne_zero h
  have hcard : Multiset.card α.roots = α.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfact := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [filt_prod_X_sub_C _ hroot0] at hfact
  set Q := ((α.roots.map fun r => r⁻¹).map fun μ => 1 - Polynomial.C μ * Polynomial.X).prod
    with hQ
  have hQ0 : Q.eval 0 = 1 := by
    rw [hQ, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hαQ : α = Q := by
    have hc : α.leadingCoeff * (α.roots.map fun r => -r).prod = 1 := by
      have := congrArg (Polynomial.eval 0) hfact
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        hQ0, mul_one, ← Polynomial.coeff_zero_eq_eval_zero, hα0] at this
      exact this
    rw [← hfact, ← mul_assoc, ← Polynomial.C_mul, hc, Polynomial.C_1, one_mul]
  -- power series
  set G : PowerSeries ℂ :=
    ((α.roots.map fun r => r⁻¹).map fun μ => PowerSeries.mk fun n => μ ^ n).prod with hG
  have hQG : (Q : PowerSeries ℂ) * G = 1 := by
    have hcoe : (Q : PowerSeries ℂ) =
        ((α.roots.map fun r => r⁻¹).map fun μ =>
          (1 - PowerSeries.C μ * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [hQ]
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun μ _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hcoe, hG, ← Multiset.prod_map_mul]
    rw [Multiset.prod_eq_one]
    intro x hx
    obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.1 hx
    exact filt_one_sub_mul_geom μ
  -- the real inverse mapped to `ℂ`
  set b : ℕ → ℝ := fun n => a.coeff n with hb
  have hb0 : PowerSeries.constantCoeff (PowerSeries.mk b) ≠ 0 := by simp [hb, ha]
  have hmap : PowerSeries.map Complex.ofRealHom (PowerSeries.mk b) = (α : PowerSeries ℂ) := by
    ext n
    simp [hb, hαdef, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hM : (α : PowerSeries ℂ) * PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ = 1 := by
    rw [← hmap, ← map_mul, PowerSeries.mul_inv_cancel _ hb0, map_one]
  have hMG : PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ = G := by
    rw [hαQ] at hM
    calc PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹
        = (G * (Q : PowerSeries ℂ)) * PowerSeries.map Complex.ofRealHom (PowerSeries.mk b)⁻¹ := by
          rw [mul_comm G, hQG, one_mul]
      _ = G := by rw [mul_assoc, hM, mul_one]
  have hcoef : ((filtInv b j : ℝ) : ℂ) = PowerSeries.coeff j G := by
    rw [← hMG, PowerSeries.coeff_map]
    rfl
  have hbound := filt_coeff_prod_geom_le (α.roots.map fun r => r⁻¹) hlam (by
    intro μ hμ
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hμ
    rw [norm_inv]
    exact hroots r (Polynomial.mem_roots'.1 hr).2) j
  rw [← hG, ← hcoef, Complex.norm_real, Real.norm_eq_abs, Multiset.card_map, hcard,
    hαdef, Polynomial.natDegree_map] at hbound
  exact hbound

/-- A polynomial with `α(0) = 1` whose complex roots all lie outside the unit circle has a
`λ < 1` bounding every `|r⁻¹|` (Hansen's `λ = max_j |r_j⁻¹|`, p. 475). -/
theorem filt_exists_lam {a : Polynomial ℝ} (ha : a.coeff 0 = 1)
    (hroots : ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → ‖z‖⁻¹ ≤ lam := by
  classical
  set α := a.map Complex.ofRealHom with hαdef
  have hα : α ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff 0) h
    simp [hαdef, ha] at this
  set S : Finset ℝ := α.roots.toFinset.image fun r => ‖r‖⁻¹ with hS
  have hS1 : ∀ x ∈ S, x < 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    have h1 := hroots r (Polynomial.mem_roots hα |>.1 (Multiset.mem_toFinset.1 hr))
    exact inv_lt_one_of_one_lt₀ h1
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, le_rfl, one_pos, fun z hz => ?_⟩
    have : ‖z‖⁻¹ ∈ S := Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hα).2 hz), rfl⟩
    rw [hE] at this
    simp at this
  · refine ⟨max 0 (S.max' hne), le_max_left _ _, max_lt one_pos (hS1 _ (S.max'_mem hne)),
      fun z hz => ?_⟩
    have : ‖z‖⁻¹ ∈ S := Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hα).2 hz), rfl⟩
    exact (S.le_max' _ this).trans (le_max_right _ _)

/-- `(j + 1)^p λ^j` is bounded by a geometric sequence `A bʲ` for any `b > λ ≥ 0`. -/
theorem filt_pow_mul_lt_geom {lam b : ℝ} (hlam : 0 ≤ lam) (hlb : lam < b) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, ((j : ℝ) + 1) ^ p * lam ^ j < A * b ^ j := by
  have hb : 0 < b := hlam.trans_lt hlb
  set r := lam / b with hr
  have hr0 : 0 ≤ r := div_nonneg hlam hb.le
  have hr1 : |r| < 1 := by
    rw [abs_of_nonneg hr0, div_lt_one hb]
    exact hlb
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one p hr1).bddAbove_range
  have hM' : ∀ j : ℕ, (j : ℝ) ^ p * r ^ j ≤ M := fun j => hM ⟨j, rfl⟩
  refine ⟨2 ^ (p - 1) * (M + 1) + 1, by
    have : 0 ≤ M := (by simpa using hM' 0 : (0 : ℝ) ^ p * 1 ≤ M) |>.trans' (by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp
      · simp [zero_pow h.ne'])
    positivity, fun j => ?_⟩
  have hrj : r ^ j ≤ 1 := pow_le_one₀ hr0 (le_of_lt (by simpa [abs_of_nonneg hr0] using hr1))
  have hadd : ((j : ℝ) + 1) ^ p ≤ 2 ^ (p - 1) * ((j : ℝ) ^ p + 1 ^ p) :=
    add_pow_le (Nat.cast_nonneg j) zero_le_one p
  have hlamj : lam ^ j = r ^ j * b ^ j := by
    rw [hr, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  rw [hlamj, ← mul_assoc]
  have hbj : 0 < b ^ j := pow_pos hb j
  refine mul_lt_mul_of_pos_right ?_ hbj
  calc ((j : ℝ) + 1) ^ p * r ^ j ≤ 2 ^ (p - 1) * ((j : ℝ) ^ p + 1) * r ^ j := by
        rw [one_pow] at hadd
        exact mul_le_mul_of_nonneg_right hadd (pow_nonneg hr0 j)
    _ = 2 ^ (p - 1) * ((j : ℝ) ^ p * r ^ j + r ^ j) := by ring
    _ ≤ 2 ^ (p - 1) * (M + 1) := by
        gcongr
        · exact hM' j
    _ < 2 ^ (p - 1) * (M + 1) + 1 := lt_add_one _

/-- Hayashi, Analytical Exercise 4(c), p. 432: for `0 ≤ δ < 1` and `n ∈ ℕ` there are `A` and `b`
with `δ < b < 1` and `jⁿ δʲ < A bʲ` for all `j`. -/
theorem exercise_6_4_c {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    ∃ A b : ℝ, δ < b ∧ b < 1 ∧ ∀ j : ℕ, (j : ℝ) ^ n * δ ^ j < A * b ^ j := by
  obtain ⟨A, -, hA⟩ := filt_pow_mul_lt_geom h0 (show δ < (δ + 1) / 2 by linarith) n
  refine ⟨A, (δ + 1) / 2, by linarith, by linarith, fun j => ?_⟩
  refine lt_of_le_of_lt ?_ (hA j)
  gcongr
  linarith

/-- Hansen, **Theorem 14.24** (p. 475): if all roots `r` of the autoregressive polynomial
`α(z) = 1 − α₁z − ⋯ − α_pz^p` satisfy `|r| > 1`, then with `λ = max |r⁻¹| < 1` the
coefficients of `b(z) = α(z)⁻¹` satisfy `|b_j| ≤ (j + 1)^p λ^j` and `Σ|b_j| < ∞`. (The bound
holds for every `λ ≥ 0` dominating the `|r⁻¹|`, `filt_inv_coeff_bound`.) -/
theorem theorem_14_24 {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      (∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → ‖z‖⁻¹ ≤ lam) ∧
      (∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j) ∧
      Summable fun j => |filtInv (arLag p φ) j| := by
  have ha : (arPoly p φ).coeff 0 = 1 := by rw [filt_arPoly_coeff]; simp [arLag]
  have hco : (fun n => (arPoly p φ).coeff n) = arLag p φ := funext (filt_arPoly_coeff p φ)
  obtain ⟨lam, h0, h1, hl⟩ := filt_exists_lam ha (fun z hz => hst z (by
    rwa [filt_arPoly_eval] at hz))
  have hbd : ∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j := by
    intro j
    have h := filt_inv_coeff_bound ha h0 hl j
    rw [hco] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 j))
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (filt_arPoly_natDegree p φ)
  refine ⟨lam, h0, h1, fun z hz => hl z (by rwa [filt_arPoly_eval]), hbd, ?_⟩
  obtain ⟨A, -, hA⟩ := filt_pow_mul_lt_geom h0 (show lam < (lam + 1) / 2 by linarith) p
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => (hbd j).trans (hA j).le)
    ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left A)

/-- Hayashi, **Proposition 6.3** (p. 374) and (6.1.19): if `φ(z) = 1 − φ₁z − ⋯ − φ_pz^p`
satisfies the stability condition, the coefficients of `ψ(L) = φ(L)⁻¹` satisfy `|ψ_j| < A bʲ`
for some `A > 0` and `0 < b < 1`, and hence are absolutely summable. -/
theorem prop_6_3 {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ b < 1 ∧ (∀ j : ℕ, |filtInv (arLag p φ) j| < A * b ^ j) ∧
      Summable fun j => |filtInv (arLag p φ) j| := by
  obtain ⟨lam, h0, h1, -, hbd, hsum⟩ := theorem_14_24 hst
  obtain ⟨A, hA0, hA⟩ := filt_pow_mul_lt_geom h0 (show lam < (lam + 1) / 2 by linarith) p
  exact ⟨A, (lam + 1) / 2, hA0, by linarith, by linarith,
    fun j => (hbd j).trans_lt (hA j), hsum⟩

/-! ### ARMA filters -/

/-- The coefficients of the MA lag polynomial `θ(L) = 1 + θ₁L + ⋯ + θ_qL^q` (Hayashi (6.2.9),
p. 380; Hansen (14.43), p. 476). -/
def maLag (q : ℕ) (θ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ q then θ j else 0

/-- A geometrically bounded filter times a filter of finite length is geometrically bounded:
if `|a_j| ≤ A bʲ` and `c_j = 0` for `j > q`, then `|(a c)_j| ≤ A (Σ_{i ≤ q} |c_i| b^{−i}) bʲ`. -/
theorem filt_conv_geom_bound {a c : ℕ → ℝ} {A b : ℝ} (hb : 0 < b)
    (ha : ∀ j, |a j| ≤ A * b ^ j) {q : ℕ} (hc : ∀ j, q < j → c j = 0) (j : ℕ) :
    |filtConv a c j| ≤ A * (∑ i ∈ Finset.range (q + 1), |c i| * (b ^ i)⁻¹) * b ^ j := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg (a 0)).trans (ha 0)
    simpa using this
  set g : ℕ → ℝ := fun l => |c l| * (b ^ l)⁻¹ with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (by positivity))
  calc |filtConv a c j| ≤ ∑ kl ∈ Finset.antidiagonal j, |a kl.1| * |c kl.2| := by
        rw [filtConv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ kl ∈ Finset.antidiagonal j, A * b ^ j * g kl.2 := by
        refine Finset.sum_le_sum fun kl hkl => ?_
        have hkl' := Finset.mem_antidiagonal.1 hkl
        have e : A * b ^ j * g kl.2 = A * b ^ kl.1 * |c kl.2| := by
          simp only [hg, ← hkl', pow_add]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)
    _ = A * b ^ j * ∑ l ∈ Finset.range (j + 1), g l := by
        rw [← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        congr 1
        exact Finset.sum_range_reflect g (j + 1)
    _ ≤ A * b ^ j * ∑ l ∈ Finset.range (q + 1), g l := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ l ∈ Finset.range (j + 1), g l ≤ ∑ l ∈ Finset.range (max j q + 1), g l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.2 (by omega)) fun l _ _ => hg0 l
          _ = ∑ l ∈ Finset.range (q + 1), g l := by
              symm
              refine Finset.sum_subset (Finset.range_subset_range.2 (by omega))
                fun l _ hl => ?_
              have : q < l := by
                have := Finset.mem_range.not.1 hl
                omega
              simp [hg, hc l this]
    _ = A * (∑ i ∈ Finset.range (q + 1), |c i| * (b ^ i)⁻¹) * b ^ j := by ring

/-- Hayashi, **Proposition 6.5(a)** (p. 381), the coefficient part: under the stability condition
the coefficients of `ψ(L) = φ(L)⁻¹θ(L)` are bounded by a geometrically declining sequence and
are absolutely summable. -/
theorem filt_arma_geom {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) :
    ∃ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ b < 1 ∧
      (∀ j : ℕ, |filtConv (filtInv (arLag p φ)) (maLag q θ) j| ≤ A * b ^ j) ∧
      Summable fun j => |filtConv (filtInv (arLag p φ)) (maLag q θ) j| := by
  obtain ⟨A, b, hA, hb0, hb1, hbd, -⟩ := prop_6_3 hst
  have hc : ∀ j, q < j → maLag q θ j = 0 := fun j hj => by
    simp [maLag, show j ≠ 0 by omega, show ¬ j ≤ q by omega]
  set A' := A * ∑ i ∈ Finset.range (q + 1), |maLag q θ i| * (b ^ i)⁻¹ with hA'
  have hbd' := filt_conv_geom_bound hb0 (fun j => (hbd j).le) hc
  refine ⟨A', b, by positivity, hb0, hb1, hbd', ?_⟩
  exact Summable.of_nonneg_of_le (fun j => abs_nonneg _) hbd'
    ((summable_geometric_of_lt_one hb0.le hb1).mul_left A')

/-- Hansen, **Theorem 14.25** (p. 476), the coefficient part: for an ARMA(p, q) with the roots
of `α(z)` outside the unit circle and `0 < λ` bounding their inverses, the coefficients of
`b(z) = α(z)⁻¹θ(z)` satisfy `|b_j| ≤ C (j + 1)^p λ^j`, i.e. `b_j = O(j^p λ^j)`, and are
absolutely summable. -/
theorem filt_arma_bound {p q : ℕ} {φ θ : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hroots : ∀ z : ℂ, 1 - ∑ i ∈ Finset.Icc 1 p, (φ i : ℂ) * z ^ i = 0 → ‖z‖⁻¹ ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |filtConv (filtInv (arLag p φ)) (maLag q θ) j| ≤ C * (((j : ℝ) + 1) ^ p * lam ^ j) := by
  have ha : (arPoly p φ).coeff 0 = 1 := by rw [filt_arPoly_coeff]; simp [arLag]
  have hco : (fun n => (arPoly p φ).coeff n) = arLag p φ := funext (filt_arPoly_coeff p φ)
  have hbd : ∀ j : ℕ, |filtInv (arLag p φ) j| ≤ ((j : ℝ) + 1) ^ p * lam ^ j := by
    intro j
    have h := filt_inv_coeff_bound ha hlam.le (fun z hz => hroots z (by
      rwa [filt_arPoly_eval] at hz)) j
    rw [hco] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.le j))
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (filt_arPoly_natDegree p φ)
  set C := ∑ i ∈ Finset.range (q + 1), |maLag q θ i| * (lam ^ i)⁻¹ with hC
  refine ⟨C, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
    (inv_nonneg.2 (pow_nonneg hlam.le _)), fun j => ?_⟩
  have hc : ∀ l, q < l → maLag q θ l = 0 := fun l hl => by
    simp [maLag, show l ≠ 0 by omega, show ¬ l ≤ q by omega]
  set g : ℕ → ℝ := fun l => |maLag q θ l| * (lam ^ l)⁻¹ with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l =>
    mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_nonneg hlam.le _))
  calc |filtConv (filtInv (arLag p φ)) (maLag q θ) j|
      ≤ ∑ kl ∈ Finset.antidiagonal j, |filtInv (arLag p φ) kl.1| * |maLag q θ kl.2| := by
        rw [filtConv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ kl ∈ Finset.antidiagonal j, ((j : ℝ) + 1) ^ p * lam ^ j * g kl.2 := by
        refine Finset.sum_le_sum fun kl hkl => ?_
        have hkl' := Finset.mem_antidiagonal.1 hkl
        have e : ((j : ℝ) + 1) ^ p * lam ^ j * g kl.2 =
            ((j : ℝ) + 1) ^ p * lam ^ kl.1 * |maLag q θ kl.2| := by
          simp only [hg, ← hkl', pow_add]
          field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_right ((hbd _).trans ?_) (abs_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.le _)
        gcongr
        exact_mod_cast (show kl.1 ≤ j by omega)
    _ = ((j : ℝ) + 1) ^ p * lam ^ j * ∑ l ∈ Finset.range (j + 1), g l := by
        rw [← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        congr 1
        exact Finset.sum_range_reflect g (j + 1)
    _ ≤ ((j : ℝ) + 1) ^ p * lam ^ j * C := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ l ∈ Finset.range (j + 1), g l ≤ ∑ l ∈ Finset.range (max j q + 1), g l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.2 (by omega)) fun l _ _ => hg0 l
          _ = C := by
              symm
              refine Finset.sum_subset (Finset.range_subset_range.2 (by omega))
                fun l _ hl => ?_
              have : q < l := by
                have := Finset.mem_range.not.1 hl
                omega
              simp [hc l this]
    _ = C * (((j : ℝ) + 1) ^ p * lam ^ j) := by ring

/-! ### The AR(1) illustration -/

/-- Hayashi, p. 374 (corrected): for `0 < |φ| < 1`, `A = 1.1` and `b = |φ|` give
`0 < b < 1` and `|φʲ| < A bʲ`. -/
theorem filt_ar1_geom {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < 1) :
    0 < |φ| ∧ |φ| < 1 ∧ ∀ j : ℕ, |φ ^ j| < 1.1 * |φ| ^ j := by
  refine ⟨abs_pos.2 h0, h1, fun j => ?_⟩
  rw [abs_pow]
  have : 0 < |φ| ^ j := pow_pos (abs_pos.2 h0) j
  linarith

/-- Hayashi, p. 374: the printed choice `b = φ` violates `0 < b` when `φ < 0` (e.g.
`φ = −1/2`, which satisfies the stability condition `|φ| < 1`). -/
theorem filt_ar1_b_neg : |(-1 / 2 : ℝ)| < 1 ∧ ¬ (0 < (-1 / 2 : ℝ)) := by
  norm_num [abs_of_neg]

end Econometrics.ErgodicStationary
