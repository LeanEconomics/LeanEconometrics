/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateRegression.ReducedRank
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Johansen's VECM estimator and the likelihood ratio for the cointegration rank

Hansen, *Econometrics* (2022), §16.20, pp. 586–588, and §16.21, pp. 588–589.

Theorem 16.21 is Hansen's Theorem 11.7 (reduced rank regression, `HANMultivariateRegression`)
applied to the VECM (16.23) with `Ỹ = Û₀` (residuals of `ΔY_t`) and `X̃ = Û₁` (residuals of
`Y_{t−1}`) from the regressions on the lagged differences and the intercept (the
Frisch–Waugh–Lovell concentration step is not restated, as in Hansen Ch 11):

* the book's normalisation `β'(Û₁'Û₁/n)β = I_r` corresponds to Ch 11's `G'Û₁'Û₁G = I_r` under
  `β = √n G` (`joh_normalisation`, using the scale invariance `joh_rrS_smul`,
  `joh_rrLogLik_smul`), and the `1/n`-scaled eigenproblem has the same eigenvalues
  (`joh_geneig_scale`);
* the MLE of `β` minimises `det Σ̂(β)` with minimum `det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`
  (`theorem_16_21_min`), attained at `√n` times the first `r` generalised eigenvectors
  (`theorem_16_21_argmin`), and the maximised log likelihood is
  `ℓₙ(r) = −(nm/2)(log(2π) + 1) − (n/2) log det(Û₀'Û₀/n) − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)`
  (`theorem_16_21_loglik`); instance `joh_instance`;
* the printed `ℓₙ(r)` (p. 586) has the constant `(m/2)(n log(2π) − 1)` of Theorem 11.7
  (`theorem_16_21_printed_const_false`) and `det` in place of `log det`
  (`theorem_16_21_printed_det_false`);
* the MLE of `α, Γ₁, …, a` by least squares given `β̂` is not restated (Hansen Ch 11);
* §16.21: `LR(r) = 2(ℓₙ(m) − ℓₙ(r)) = −nΣⱼ₌ᵣ₊₁ᵐ log(1 − λ̂ⱼ)` (`joh_LR`), nonnegative
  (`joh_LR_nonneg`); the approximation `−n log(1 − λ) ≃ nλ` of p. 597,
  `0 ≤ −log(1 − x) − x ≤ x²/(1 − x)` (`joh_log_approx`). Theorem 16.22 (the limit) is not here.
-/

namespace Hansen.NonStationaryTimeSeries

open Matrix Hansen.MultivariateRegression Econometrics.MatrixAlgebra

/-! ### Scale invariance of the concentrated likelihood -/

/-- `nΣ̂(cβ) = nΣ̂(β)` for a scalar `c ≠ 0` (when `β'Û₁'Û₁β` is nonsingular): the reduced-rank
likelihood depends on `β` only through its column space. -/
theorem joh_rrS_smul {n k p : Type*} [Fintype n] [Fintype k] {r : ℕ}
    (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) {c : ℝ} (hc : c ≠ 0)
    (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) : rrS Xt Yt (c • G) = rrS Xt Yt G := by
  have hN : ((c • G)ᵀ * (Xtᵀ * Xt) * (c • G))⁻¹ = (c * c)⁻¹ • (Gᵀ * (Xtᵀ * Xt) * G)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [nonsing_inv_mul _ (Ne.isUnit hG)]
    rw [mul_inv_cancel₀ (mul_ne_zero hc hc), one_smul]
  rw [rrS, rrS, hN]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  convert one_smul ℝ _ using 2
  field_simp

/-- `ℓ̃ₙ(cβ) = ℓ̃ₙ(β)` for a scalar `c ≠ 0`. -/
theorem joh_rrLogLik_smul {n k p : Type*} [Fintype n] [Fintype k] [Fintype p] [DecidableEq p]
    {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) {c : ℝ}
    (hc : c ≠ 0) (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) :
    rrLogLik Xt Yt (c • G) = rrLogLik Xt Yt G := by
  rw [rrLogLik, rrLogLik, joh_rrS_smul Xt Yt G hc hG]

/-- Hansen's normalisation `β'(Û₁'Û₁/n)β = I_r` (Theorem 16.21, p. 586) versus Hansen Ch 11's
`G'Û₁'Û₁G = I_r`: they correspond under `β = √n G`, and any function of `β` invariant under
nonzero scalings (`nΣ̂`, `ℓ̃ₙ`) takes the same set of values over both. -/
theorem joh_normalisation {n k : Type*} [Fintype n] [Nonempty n] [Fintype k] {r : ℕ}
    (Xt : Matrix n k ℝ) (f : Matrix k (Fin r) ℝ → ℝ)
    (hf : ∀ (G : Matrix k (Fin r) ℝ) (c : ℝ), c ≠ 0 → (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0 →
      f (c • G) = f G) :
    {v | ∃ β : Matrix k (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (Xtᵀ * Xt)) * β = 1 ∧ v = f β} =
      {v | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ v = f G} := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set c := Real.sqrt (Fintype.card n)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hcc : c * c = Fintype.card n := Real.mul_self_sqrt hn.le
  ext v
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have hβ' : βᵀ * (Xtᵀ * Xt) * β = (Fintype.card n : ℝ) • 1 := by
      rw [← hβ]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hdet : (βᵀ * (Xtᵀ * Xt) * β).det ≠ 0 := by
      rw [hβ', det_smul, det_one, mul_one]; exact pow_ne_zero _ hn.ne'
    refine ⟨c⁻¹ • β, ?_, ?_⟩
    · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hβ']
      rw [← mul_assoc, ← mul_inv, hcc, inv_mul_cancel₀ hn.ne', one_smul]
    · rw [hf β c⁻¹ (inv_ne_zero hc) hdet]
  · rintro ⟨G, hG, rfl⟩
    refine ⟨c • G, ?_, ?_⟩
    · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG]
      rw [show c * ((Fintype.card n : ℝ)⁻¹ * c) = 1 by
        rw [mul_left_comm, hcc, inv_mul_cancel₀ hn.ne'], one_smul]
    · rw [hf G c hc (by rw [hG, det_one]; exact one_ne_zero)]

/-! ### Theorem 16.21 -/

/-- Hansen, **Theorem 16.21** (p. 586), the MLE of `β`, as a corollary of Hansen's Theorem 11.7
(`theorem_11_7_min`): with `Û₀` (`n × m`) and `Û₁` (`n × m`) the residuals of `ΔY_t` and
`Y_{t−1}` on the lagged differences and the intercept, over `β` (`m × r`) normalised by
`β'(Û₁'Û₁/n)β = I_r` the least value of `det(nΣ̂(β))`,
`nΣ̂(β) = Û₀'Û₀ − Û₀'Û₁β(β'Û₁'Û₁β)⁻¹β'Û₁'Û₀`, is `det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`, with
`λ̂₁ ≥ λ̂₂ ≥ ⋯` the generalised eigenvalues of `Û₁'Û₀(Û₀'Û₀)⁻¹Û₀'Û₁` with respect to `Û₁'Û₁`
(the same as for Hansen's `1/n`-scaled pair, `joh_geneig_scale`). -/
theorem theorem_16_21_min {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι] [DecidableEq ι]
    (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).det ≠ 0) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    IsLeast {q | ∃ β : Matrix ι (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * β = 1 ∧ q = (rrS U1 U0 β).det}
      ((U0ᵀ * U0).det * ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
        (1 - genEig hX (rr_A_isHermitian U1 U0) j)) := by
  classical
  rw [joh_normalisation U1 (fun β => (rrS U1 U0 β).det)
    (fun G c hc hG => by simp only [joh_rrS_smul U1 U0 G hc hG])]
  exact theorem_11_7_min U1 U0 hX hY hr

/-- Hansen, **Theorem 16.21** (p. 586), the maximised log likelihood (corollary of Hansen's
`theorem_11_7_loglik`): if `Û₁'Û₁ > 0`, `Û₀'Û₀ > 0` and `Û₁'M_{Û₀}Û₁ > 0`, the greatest value of the
concentrated Gaussian log likelihood `ℓ̃ₙ(β) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(β)` over
`β'(Û₁'Û₁/n)β = I_r` is
`ℓₙ(r) = −(nm/2)(log(2π) + 1) − (n/2) log det(Û₀'Û₀/n) − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)`.
The book prints the constant `(m/2)(n log(2π) − 1)` (as in Theorem 11.7) and `det` for `log det`
(`theorem_16_21_printed_const_false`, `theorem_16_21_printed_det_false`). -/
theorem theorem_16_21_loglik {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι]
    [DecidableEq ι] (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).PosDef)
    (hBA : (U1ᵀ * U1 - rrA U1 U0).PosDef) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    IsGreatest {v | ∃ β : Matrix ι (Fin r) ℝ,
        βᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * β = 1 ∧ v = rrLogLik U1 U0 β}
      (-((Fintype.card n : ℝ) * Fintype.card ι / 2) * (Real.log (2 * Real.pi) + 1) -
        (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0)).det) -
        (Fintype.card n : ℝ) / 2 * ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
            Real.log (1 - genEig hX (rr_A_isHermitian U1 U0) j)) := by
  classical
  rw [joh_normalisation U1 (rrLogLik U1 U0) (fun G c hc hG => joh_rrLogLik_smul U1 U0 G hc hG)]
  exact theorem_11_7_loglik U1 U0 hX hY hBA hr

/-- Hansen, **Theorem 16.21** (p. 586), the argmin: `β̂ = √n·Ĝ`, with `Ĝ` the generalised
eigenvectors of the `r` largest `λ̂ⱼ` normalised by `Ĝ'Û₁'Û₁Ĝ = I_r` (Hansen's
`theorem_11_7_argmin`), satisfies the book's normalisation `β̂'(Û₁'Û₁/n)β̂ = I_r` and attains
`det(nΣ̂(β̂)) = det(Û₀'Û₀)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`. -/
theorem theorem_16_21_argmin {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι]
    [DecidableEq ι] (U0 U1 : Matrix n ι ℝ) (hX : (U1ᵀ * U1).PosDef) (hY : (U0ᵀ * U0).det ≠ 0)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    let βhat := Real.sqrt (Fintype.card n) • (genVecMat hX (rr_A_isHermitian U1 U0)).submatrix id
      (fun j : Fin r => eigenIdx ι (Fin.castLE hr j))
    βhatᵀ * ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) * βhat = 1 ∧
      (rrS U1 U0 βhat).det = (U0ᵀ * U0).det * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (Fintype.card ι) => (j : ℕ) < r),
          (1 - genEig hX (rr_A_isHermitian U1 U0) j) := by
  classical
  intro βhat
  obtain ⟨hG, hdet⟩ := theorem_11_7_argmin U1 U0 hX hY hr
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : Real.sqrt (Fintype.card n) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hcc : Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n) = Fintype.card n :=
    Real.mul_self_sqrt hn.le
  refine ⟨?_, ?_⟩
  · simp only [βhat, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG]
    rw [show Real.sqrt (Fintype.card n) * ((Fintype.card n : ℝ)⁻¹ *
        Real.sqrt (Fintype.card n)) = 1 by
      rw [mul_left_comm, hcc, inv_mul_cancel₀ hn.ne'], one_smul]
  · simp only [βhat]
    rw [joh_rrS_smul U1 U0 _ hc (by rw [hG, det_one]; exact one_ne_zero)]
    exact hdet

/-- Hansen, Theorem 16.21 (p. 586): the book's `1/n`-scaled matrices
`(Û₁'Û₀/n)(Û₀'Û₀/n)⁻¹(Û₀'Û₁/n) = (1/n)Û₁'Û₀(Û₀'Û₀)⁻¹Û₀'Û₁` and `Û₁'Û₁/n` have the same generalised
eigenvalues and eigenvectors as the unscaled pair of Theorem 11.7. -/
theorem joh_geneig_scale {n ι : Type*} [Fintype n] [Nonempty n] [Fintype ι] [DecidableEq ι]
    (U0 U1 : Matrix n ι ℝ) (hY : (U0ᵀ * U0).det ≠ 0) (v : ι → ℝ) (lam : ℝ) :
    ((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U0)) * ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0))⁻¹ *
        ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U1)) = (Fintype.card n : ℝ)⁻¹ • rrA U1 U0 ∧
      ((((Fintype.card n : ℝ)⁻¹ • rrA U1 U0) *ᵥ v =
          lam • (((Fintype.card n : ℝ)⁻¹ • (U1ᵀ * U1)) *ᵥ v)) ↔
        rrA U1 U0 *ᵥ v = lam • ((U1ᵀ * U1) *ᵥ v)) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hinv : ((Fintype.card n : ℝ)⁻¹ • (U0ᵀ * U0))⁻¹ = (Fintype.card n : ℝ) • (U0ᵀ * U0)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul,
      nonsing_inv_mul _ (Ne.isUnit hY)]
  refine ⟨?_, ?_⟩
  · rw [hinv, rrA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  · rw [smul_mulVec, smul_mulVec, smul_comm lam]
    constructor
    · intro h
      have h2 := congrArg (fun w => (Fintype.card n : ℝ) • w) h
      simpa only [smul_smul, mul_inv_cancel₀ hn.ne', mul_inv_cancel_left₀ hn.ne', one_smul]
        using h2
    · intro h; rw [h]

/-- `Û₀ = (1, 0)'` (`n = 2`, `m = 1`). -/
def joh_U0 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `Û₁ = (0, 1)'`. -/
def joh_U1 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The hypotheses of Theorem 16.21 are jointly satisfiable: `n = 2`, `m = 1`, `Û₀ = (1, 0)'`,
`Û₁ = (0, 1)'` give `Û₁'Û₁ = Û₀'Û₀ = 1 > 0` and `Û₁'Û₀ = 0`, so `Û₁'M_{Û₀}Û₁ = 1 > 0`. -/
theorem joh_instance :
    (joh_U1ᵀ * joh_U1).PosDef ∧ (joh_U0ᵀ * joh_U0).PosDef ∧
      (joh_U1ᵀ * joh_U1 - rrA joh_U1 joh_U0).PosDef := by
  have h1 : joh_U1ᵀ * joh_U1 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U1, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : joh_U0ᵀ * joh_U0 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U0, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : joh_U1ᵀ * joh_U0 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [joh_U0, joh_U1, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : rrA joh_U1 joh_U0 = 0 := by
    rw [rrA, h3, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, hA, sub_zero]
  exact ⟨PosDef.one, PosDef.one, PosDef.one⟩

/-- Hansen, Theorem 16.21 (p. 586), **printed constant refuted**: the book's constant
`(m/2)(n log(2π) − 1)` repeats the misprint of Theorem 11.7; the correct constant is
`−(nm/2)(log(2π) + 1)` (Hansen's `theorem_11_7_printed_const_false`). -/
theorem theorem_16_21_printed_const_false :
    ¬ ∀ nn mm : ℝ, mm / 2 * (nn * Real.log (2 * Real.pi) - 1) =
      -(nn * mm / 2) * (Real.log (2 * Real.pi) + 1) :=
  theorem_11_7_printed_const_false

/-- Hansen, Theorem 16.21 (p. 586), **printed `det` refuted**: the book writes
`−(n/2) det(Û₀'Û₀/n)` for `−(n/2) log det(Û₀'Û₀/n)`; the two differ by more than a constant
(at `n = 2`: no `c` has `−d = c − log d` for all `d > 0`). -/
theorem theorem_16_21_printed_det_false :
    ¬ ∃ c : ℝ, ∀ d : ℝ, 0 < d → -(2 / 2 * d) = c - 2 / 2 * Real.log d := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_pos
  have he := hc (Real.exp 1) (Real.exp_pos 1)
  rw [Real.log_one] at h1
  rw [Real.log_exp] at he
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-! ### §16.21: the likelihood ratio for the cointegration rank -/

/-- Hansen, §16.21 (p. 588), the likelihood ratio for `H(r)` against `H(m)`: with
`ℓₙ(r) = C − (n/2)Σⱼ₌₁ʳ log(1 − λ̂ⱼ)` (`theorem_16_21_loglik`),
`LR(r) = 2(ℓₙ(m) − ℓₙ(r)) = −nΣⱼ₌ᵣ₊₁ᵐ log(1 − λ̂ⱼ)`. -/
theorem joh_LR {m : ℕ} (C nn : ℝ) (lam : Fin m → ℝ) (r : ℕ) :
    2 * ((C - nn / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < m),
        Real.log (1 - lam j)) -
      (C - nn / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r),
        Real.log (1 - lam j))) =
      -nn * ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) := by
  have hall : Finset.univ.filter (fun j : Fin m => (j : ℕ) < m) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < r)]
  ring

/-- Hansen, §16.21 (p. 588): `LR(r) ≥ 0` when every `λ̂ⱼ ∈ [0, 1)`, so the test rejects `H(r)` for
large values. -/
theorem joh_LR_nonneg {m : ℕ} {nn : ℝ} (hn : 0 ≤ nn) (lam : Fin m → ℝ)
    (hlam : ∀ j, 0 ≤ lam j ∧ lam j < 1) (r : ℕ) :
    0 ≤ -nn * ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) := by
  have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (j : ℕ) < r), Real.log (1 - lam j) ≤ 0 :=
    Finset.sum_nonpos fun j _ =>
      Real.log_nonpos (by linarith [(hlam j).2]) (by linarith [(hlam j).1])
  nlinarith

/-- Hansen, p. 597 (proof of Theorem 16.22), the approximation `−n log(1 − λ) ≃ nλ`: for
`0 ≤ x < 1` (indeed for every `x < 1`), `0 ≤ −log(1 − x) − x ≤ x²/(1 − x)`. -/
theorem joh_log_approx {x : ℝ} (h1 : x < 1) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at h
    have e : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
      field_simp
      ring
    linarith

end Hansen.NonStationaryTimeSeries
