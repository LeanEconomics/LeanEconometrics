/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.VAR
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Johansen's likelihood in VAR and VECM form

Hayashi, *Econometrics* (2000), §10.2, pp. 640–641, (10.2.33)–(10.2.38). The (average,
conditional) Gaussian log likelihood of the VAR (10.2.13) is
`Q_T = −(n/2)log(2π) + (1/2)log|Ω⁻¹| − (1/2T) Σ_t (y_t − Π'x_t)'Ω⁻¹(y_t − Π'x_t)` (10.2.33)
(`johansenQ`, a function of the residuals). With `ζ₀ = −Φ(1)` (10.2.35):

* the VAR residual `y_t − α* − Φ₁y_{t−1} − ⋯ − Φ_py_{t−p}` equals the VECM residual
  `Δy_t − α* − ζ₀y_{t−1} − ζ₁Δy_{t−1} − ⋯ − ζ_{p−1}Δy_{t−p+1}` (10.2.36)
  (`eq_10_2_36`), so (10.2.33) and (10.2.37) are the same function (`eq_10_2_37`);
* (10.2.35) and (10.2.24) are a one-to-one mapping: `Φ_s = ζ_s − ζ_{s−1}` (`s ≥ 2`) and
  `Φ₁ = I + ζ₀ + ζ₁` recover the VAR coefficients (`eq_10_2_35_recover`);
* the reduced rank condition is `ζ₀ = −BA'` (`eq_10_2_35_reduced`).

The maximisation (reduced-rank regression, canonical correlations) and the asymptotics of the
likelihood-ratio rank test are not derived in the book and are not formalised.
-/

namespace Hayashi.Cointegration

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hayashi, **(10.2.33)**, p. 640: the average log likelihood as a function of `Ω` and the
residuals `r_t`, `t = 1, …, T`. -/
noncomputable def johansenQ (T : ℕ) (Ω : Matrix ι ι ℝ) (r : ℤ → ι → ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log (Ω⁻¹).det -
    1 / (2 * T) * ∑ t ∈ range T, r ((t : ℤ) + 1) ⬝ᵥ (Ω⁻¹ *ᵥ r ((t : ℤ) + 1))

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.36)**, p. 641: the VAR residual equals the VECM residual with
`ζ₀ = −Φ(1)`. -/
theorem eq_10_2_36 (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) [DecidableEq ι] (αs : ι → ℝ)
    (y : ℤ → ι → ℝ) (t : ℤ) :
    y t - (αs + ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j)) =
      (y t - y (t - 1)) - (αs + (-varOne p Φc) *ᵥ y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (y (t - s) - y (t - s - 1))) := by
  rw [vecm_identity p Φc (fun j => y (t - j))]
  simp only [Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub]
  rw [varOne, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Hayashi, **(10.2.37)**, p. 641: the log likelihood written with the VECM parameters equals
(10.2.33). -/
theorem eq_10_2_37 (T p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (αs : ι → ℝ) (Ω : Matrix ι ι ℝ)
    (y : ℤ → ι → ℝ) :
    johansenQ T Ω (fun t => y t - (αs + ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j))) =
      johansenQ T Ω (fun t => (y t - y (t - 1)) - (αs + (-varOne p Φc) *ᵥ y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (y (t - s) - y (t - s - 1)))) := by
  congr 1
  funext t
  exact eq_10_2_36 p Φc αs y t

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, **(10.2.35)** with (10.2.24), p. 641: the VECM coefficients determine the VAR
coefficients: `Φ_s = ζ_s − ζ_{s−1}` for `2 ≤ s ≤ p` and `Φ₁ = I + ζ₀ + ζ₁`, where
`ζ₀ = −Φ(1)` (and `ζ_p = 0`). -/
theorem eq_10_2_35_recover [DecidableEq ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) :
    (∀ s, 2 ≤ s → s ≤ p → Φc s = vecmZeta p Φc s - vecmZeta p Φc (s - 1)) ∧
      (1 ≤ p → Φc 1 = 1 + (-varOne p Φc) + vecmZeta p Φc 1) ∧ vecmZeta p Φc p = 0 := by
  have hstep : ∀ s, 1 ≤ s → s ≤ p → vecmZeta p Φc (s - 1) = -Φc s + vecmZeta p Φc s := by
    intro s hs1 hsp
    rw [vecmZeta, vecmZeta, show s - 1 + 1 = s by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show s < p + 1 by omega), neg_add]
  refine ⟨fun s hs2 hsp => ?_, fun hp => ?_, by simp [vecmZeta]⟩
  · rw [hstep s (by omega) hsp]; abel
  · have h0 := hstep 1 le_rfl hp
    simp only [Nat.sub_self] at h0
    have hv : -varOne p Φc = -1 + -vecmZeta p Φc 0 := by
      rw [varOne, vecmZeta, zero_add]; abel
    rw [hv, h0]; abel

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, p. 641: the reduced rank condition in VECM form is `ζ₀ = −BA'`. -/
theorem eq_10_2_35_reduced [DecidableEq ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {h : Type*}
    [Fintype h] (A B : Matrix ι h ℝ) :
    -varOne p Φc = -(B * Aᵀ) ↔ varOne p Φc = B * Aᵀ := neg_inj

end Hayashi.Cointegration
