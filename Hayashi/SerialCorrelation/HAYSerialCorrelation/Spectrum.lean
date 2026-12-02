/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.ARMA
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The autocovariance-generating function and the spectrum

Hayashi, *Econometrics* (2000), §6.2, pp. 383–385, (6.2.14)–(6.2.20), Proposition 6.6 and
Review Questions 6.2.6–6.2.7 (p. 386).

* (6.2.14): the autocovariance-generating function `g(z) = Σ_{j∈ℤ} γ_jz^j` (`acgf`), for
  absolutely summable `γ` well defined on `|z| = 1` (`acgf_summable`); (6.2.15): `g(1) = Σγ_j`.
* (6.2.17): the spectrum `s(ω) = g(e^{−iω})/(2π)` (`spec`). Review Question 6.2.7: it is real,
  `2πs(ω) = γ₀ + 2Σ_{j≥1}γ_j cos(jω)` (`review_6_2_7`).
* (6.2.18): MA(1), `g(z) = σ²(1 + θz)(1 + θz⁻¹)` (`eq_6_2_18`).
* **Proposition 6.6** (cited by the book to Fuller), (6.2.20): for absolutely summable `h` and
  `γ`, the autocovariances `γ^Y_j = Σ_kΣ_l h_kh_lγ_{j−k+l}` of `y_t = h(L)x_t` (F5
  `exercise_6_3_b`) have `g_Y(z) = h(z)g_X(z)h(z⁻¹)` on `|z| = 1` (`prop_6_6`; for processes
  `prop_6_6_proc`), proved by reindexing the absolutely convergent triple series
  `Σ_{k,m,l} h_kz^k·γ_mz^m·h_lz^{−l}` with `j = m + k − l`. (6.2.19): with white noise `x`,
  `g_Y(z) = σ²h(z)h(z⁻¹)` (`eq_6_2_19`).
* Review Question 6.2.6: `s_Y(ω) = h(e^{−iω})s_X(ω)h(e^{iω})` (`review_6_2_6`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary Complex

/-- Hayashi, **(6.2.14)**, p. 383: the autocovariance-generating function
`g(z) = Σ_{j=−∞}^{∞} γ_jz^j`. -/
noncomputable def acgf (γ : ℤ → ℝ) (z : ℂ) : ℂ := ∑' j : ℤ, (γ j : ℂ) * z ^ j

/-- The filter as a function, `h(z) = Σ_k h_kz^k`. -/
noncomputable def filtFun (h : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k : ℕ, (h k : ℂ) * z ^ k

/-- Hayashi, **(6.2.17)**, p. 384: the spectrum `s(ω) = g(e^{−iω})/(2π)`. -/
noncomputable def spec (γ : ℤ → ℝ) (ω : ℝ) : ℂ := acgf γ (exp (-(ω * I))) / (2 * Real.pi)

/-- Hayashi, p. 383: on the unit circle the series (6.2.14) converges absolutely. -/
theorem acgf_summable {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable fun j : ℤ => ‖(γ j : ℂ) * z ^ j‖ := by
  refine hγ.congr fun j => ?_
  rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Hayashi, **(6.2.15)**, p. 383: `g(1) = Σ_j γ_j`. -/
theorem eq_6_2_15 (γ : ℤ → ℝ) : acgf γ 1 = ((∑' j : ℤ, γ j : ℝ) : ℂ) := by
  simp [acgf, Complex.ofReal_tsum]

/-- Hayashi, **Proposition 6.6**, (6.2.20) (p. 385): if `h` and `γ` are absolutely summable,
the autocovariance-generating function of `γ^Y_j = Σ_kΣ_l h_kh_lγ_{j−k+l}` is
`g_Y(z) = h(z)g_X(z)h(z⁻¹)` for `|z| = 1`. -/
theorem prop_6_6 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {h : ℕ → ℝ}
    (hh : Summable fun k => |h k|) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * γ (j - k + l)) z =
      filtFun h z * acgf γ z * filtFun h z⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  set A : ℕ → ℂ := fun k => (h k : ℂ) * z ^ k
  set B : ℕ → ℂ := fun l => (h l : ℂ) * z⁻¹ ^ l
  set C : ℤ → ℂ := fun m => (γ m : ℂ) * z ^ m
  have nA : Summable fun k => ‖A k‖ := hh.congr fun k => by
    simp [A, hz]
  have nB : Summable fun l => ‖B l‖ := hh.congr fun l => by
    simp [B, hz]
  have nC : Summable fun m => ‖C m‖ := (acgf_summable hγ hz).congr fun m => rfl
  have nAC : Summable fun p : ℕ × ℤ => ‖A p.1 * C p.2‖ := nA.mul_norm nC
  have nACB : Summable fun q : (ℕ × ℤ) × ℕ => ‖A q.1.1 * C q.1.2 * B q.2‖ :=
    (nAC.mul_norm nB).of_nonneg_of_le (fun _ => norm_nonneg _) fun q => le_rfl
  -- the product as a triple sum
  have hprod : filtFun h z * acgf γ z * filtFun h z⁻¹ =
      ∑' q : (ℕ × ℤ) × ℕ, A q.1.1 * C q.1.2 * B q.2 := by
    rw [show filtFun h z = ∑' k, A k from rfl, show acgf γ z = ∑' m, C m from rfl,
      show filtFun h z⁻¹ = ∑' l, B l from rfl, tsum_mul_tsum_of_summable_norm nA nC,
      tsum_mul_tsum_of_summable_norm nAC nB]
  -- reindexing `(j, k, l) ↦ ((k, j − k + l), l)`
  let e : ℤ × (ℕ × ℕ) ≃ (ℕ × ℤ) × ℕ :=
    { toFun := fun p => ((p.2.1, p.1 - p.2.1 + p.2.2), p.2.2)
      invFun := fun q => (q.1.2 + q.1.1 - q.2, (q.1.1, q.2))
      left_inv := fun p => by
        obtain ⟨j, k, l⟩ := p
        simp only [Prod.mk.injEq, and_true]
        ring
      right_inv := fun q => by
        obtain ⟨⟨k, m⟩, l⟩ := q
        simp only [Prod.mk.injEq, and_true, true_and]
        ring }
  set F : ℤ × (ℕ × ℕ) → ℂ := fun p => A p.2.1 * C (p.1 - p.2.1 + p.2.2) * B p.2.2
  have hFe : F = (fun q : (ℕ × ℤ) × ℕ => A q.1.1 * C q.1.2 * B q.2) ∘ e := rfl
  have hFs : Summable F := by
    rw [hFe]
    exact e.summable_iff.2 nACB.of_norm
  have htri : ∑' q : (ℕ × ℤ) × ℕ, A q.1.1 * C q.1.2 * B q.2 = ∑' p, F p := by
    rw [hFe]
    exact (e.tsum_eq (fun q : (ℕ × ℤ) × ℕ => A q.1.1 * C q.1.2 * B q.2)).symm
  have hzp : ∀ (j : ℤ) (k l : ℕ), z ^ k * z ^ (j - k + l) * z⁻¹ ^ l = z ^ j := by
    intro j k l
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
    congr 1
    ring
  have hFval : ∀ (j : ℤ) (k l : ℕ),
      F (j, (k, l)) = ((h k * h l * γ (j - k + l) : ℝ) : ℂ) * z ^ j := by
    intro j k l
    simp only [F, A, B, C]
    rw [← hzp j k l]
    push_cast
    ring
  rw [hprod, htri, acgf, Summable.tsum_prod' hFs (fun j => hFs.prod_factor j)]
  refine tsum_congr fun j => ?_
  have hj := hFs.prod_factor j
  rw [Summable.tsum_prod' hj (fun k => hj.prod_factor k), Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  exact tsum_congr fun l => (hFval j k l).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Proposition 6.6**, (6.2.20), for processes: if `{x_t}` is covariance stationary
with absolutely summable autocovariances and `h` is absolutely summable, the filtered series
`y_t = h(L)x_t` has `g_Y(z) = h(z)g_X(z)h(z⁻¹)` on `|z| = 1`. -/
theorem prop_6_6_proc {x : ℤ → Ω → ℝ} (hx : IsCovStationary P x)
    (hγ : Summable fun j => |autocov P x j|) {h : ℕ → ℝ} (hh : Summable fun k => |h k|)
    {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P h x hx.1)) z = filtFun h z * acgf (autocov P x) z *
      filtFun h z⁻¹ := by
  have e : autocov P (filterProc P h x hx.1) =
      fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * autocov P x (j - k + l) :=
    funext fun j => exercise_6_3_b hx hh j
  rw [e, prop_6_6 hγ hh hz]

omit [IsProbabilityMeasure P] in
/-- The generating function of white noise is the constant `σ²` (p. 384). -/
theorem acgf_whiteNoise {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (z : ℂ) :
    acgf (autocov P ε) z = (autocov P ε 0 : ℂ) := by
  rw [acgf, tsum_eq_single 0 fun j hj => by rw [hwn.2.2 j hj]; simp]
  simp

/-- Hayashi, **(6.2.19)**, p. 385: for white noise `ε` and absolutely summable `ψ`, the
MA(∞) process `ψ(L)ε_t` has `g_Y(z) = σ²ψ(z)ψ(z⁻¹)` on `|z| = 1`. -/
theorem eq_6_2_19 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {ψ : ℕ → ℝ}
    (hψ : Summable fun k => |ψ k|) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P ψ ε hwn.1.1)) z =
      (autocov P ε 0 : ℂ) * filtFun ψ z * filtFun ψ z⁻¹ := by
  have hγ : Summable fun j => |autocov P ε j| := by
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    rw [hwn.2.2 j (by simpa using hj), abs_zero]
  rw [prop_6_6_proc hwn.1 hγ hψ hz, acgf_whiteNoise hwn]
  ring

/-- Hayashi, **(6.2.18)**, p. 384: for MA(1), `γ₀ = (1 + θ²)σ²`, `γ_{±1} = θσ²`, `γ_j = 0`
otherwise, `g(z) = σ²(1 + θz)(1 + θz⁻¹)` (`z ≠ 0`). -/
theorem eq_6_2_18 {θ σ2 : ℝ} {z : ℂ} (hz : z ≠ 0) :
    acgf (fun j => if j = 0 then (1 + θ ^ 2) * σ2 else if j = 1 ∨ j = -1 then θ * σ2 else 0) z
      = σ2 * (1 + θ * z) * (1 + θ * z⁻¹) := by
  rw [acgf, tsum_eq_sum (s := {-1, 0, 1}) fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2.1, hj.2.2]]
  simp [Finset.sum_insert, zpow_neg]
  field_simp
  ring

/-- Hayashi, **Review Question 6.2.6** (p. 386): `s_Y(ω) = h(e^{−iω})s_X(ω)h(e^{iω})`. -/
theorem review_6_2_6 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) {h : ℕ → ℝ}
    (hh : Summable fun k => |h k|) (ω : ℝ) :
    spec (fun j => ∑' k : ℕ, ∑' l : ℕ, h k * h l * γ (j - k + l)) ω =
      filtFun h (exp (-(ω * I))) * spec γ ω * filtFun h (exp (ω * I)) := by
  have hz : ‖exp (-(ω * I))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [spec, spec, prop_6_6 hγ hh hz, ← Complex.exp_neg, neg_neg]
  ring

/-- Hayashi, **Review Question 6.2.7** (p. 386): the spectrum is real valued:
`2πs(ω) = g(e^{−iω}) = γ₀ + 2Σ_{j≥1}γ_j cos(jω)` for symmetric, absolutely summable `γ`. -/
theorem review_6_2_7 {γ : ℤ → ℝ} (hγ : Summable fun j => |γ j|) (hsym : ∀ j, γ (-j) = γ j)
    (ω : ℝ) :
    acgf γ (exp (-(ω * I))) =
      ((γ 0 + 2 * ∑' n : ℕ, γ (n + 1) * Real.cos ((n + 1) * ω) : ℝ) : ℂ) := by
  set z := exp (-(ω * I))
  have hz : ‖z‖ = 1 := by
    simp only [z, Complex.norm_exp]
    simp
  have hs := (acgf_summable hγ hz).of_norm
  have hpow : ∀ n : ℕ, z ^ ((n : ℤ) + 1) + z ^ (-((n : ℤ) + 1)) =
      2 * Real.cos ((n + 1) * ω) := fun n => by
    have e1 : z ^ ((n : ℤ) + 1) = exp (-(((n : ℝ) + 1) * ω : ℝ) * I) := by
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : z ^ (-((n : ℤ) + 1)) = exp ((((n : ℝ) + 1) * ω : ℝ) * I) := by
      rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [e1, e2, Complex.ofReal_cos, Complex.two_cos]
    push_cast
    ring_nf
  have h1 : Summable fun n : ℕ => (γ n : ℂ) * z ^ (n : ℤ) :=
    hs.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hinj : Function.Injective fun n : ℕ => -((n : ℤ) + 1) := fun a b h => by
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at h
    exact h
  have h2 : Summable fun n : ℕ => (γ (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1)) :=
    hs.comp_injective hinj
  rw [acgf, tsum_of_nat_of_neg_add_one (f := fun j : ℤ => (γ j : ℂ) * z ^ j) h1 h2,
    h1.tsum_eq_zero_add]
  have h3 : Summable fun n : ℕ => (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) := by
    have := (summable_nat_add_iff 1).2 h1
    simpa using this
  have e : ∀ n : ℕ, (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) +
      (γ (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1)) =
      ((2 * (γ ((n : ℤ) + 1) * Real.cos ((n + 1) * ω)) : ℝ) : ℂ) := fun n => by
    rw [hsym, ← mul_add, hpow]
    push_cast
    ring
  have e0 : (fun n : ℕ => (γ ((n + 1 : ℕ) : ℤ) : ℂ) * z ^ (((n + 1 : ℕ) : ℤ))) =
      fun n : ℕ => (γ ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1) := by
    funext n
    push_cast
    rfl
  rw [e0, Nat.cast_zero, zpow_zero, mul_one, add_assoc, ← h3.tsum_add h2, tsum_congr e,
    ← Complex.ofReal_tsum, tsum_mul_left]
  push_cast
  ring

/-- Hayashi, p. 385: on the unit circle, `ψ(z)φ(z) = θ(z)` for the ARMA coefficients
`ψ = φ(L)⁻¹θ(L)` (the Cauchy product of the absolutely convergent series). -/
theorem spec_arma_filtFun {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    filtFun (armaCoeff p q φ θ) z * filtFun (arLag p φ) z = filtFun (maLag q θ) z := by
  have n1 : Summable fun k => ‖(armaCoeff p q φ θ k : ℂ) * z ^ k‖ :=
    (arma_summable_coeff (q := q) (θ := θ) hst).congr fun k => by simp [hz]
  have ha : Summable fun k => |arLag p φ k| := arma_summable_of_finite (N := p + 1) fun k hk => by
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]
  have n2 : Summable fun k => ‖(arLag p φ k : ℂ) * z ^ k‖ := ha.congr fun k => by simp [hz]
  rw [filtFun, filtFun, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2, filtFun]
  refine tsum_congr fun n => ?_
  have hc := congrFun (arma_conv_arLag_coeff p q φ θ) n
  rw [filt_conv_comm, filtConv] at hc
  rw [← hc]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
  ring

/-- Hayashi, **(6.2.21)–(6.2.22)**, p. 385: for the stationary ARMA(p, q) MA(∞) process
`ψ(L)ε_t`, `g_Y(z)φ(z)φ(z⁻¹) = σ²θ(z)θ(z⁻¹)` on `|z| = 1`, i.e.
`g_Y(z) = σ²θ(z)θ(z⁻¹)/(φ(z)φ(z⁻¹))`; AR(p) is `q = 0` (`θ = 1`). -/
theorem eq_6_2_22 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) {z : ℂ} (hz : ‖z‖ = 1) :
    acgf (autocov P (filterProc P (armaCoeff p q φ θ) ε hwn.1.1)) z *
        (filtFun (arLag p φ) z * filtFun (arLag p φ) z⁻¹) =
      (autocov P ε 0 : ℂ) * filtFun (maLag q θ) z * filtFun (maLag q θ) z⁻¹ := by
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  rw [eq_6_2_19 hwn (arma_summable_coeff hst) hz, ← spec_arma_filtFun hst hz,
    ← spec_arma_filtFun hst hzi]
  ring

end Hayashi.SerialCorrelation
