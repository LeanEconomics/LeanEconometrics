/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.MultivariateRegression
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Full-information maximum likelihood (Hayashi, §8.5, pp. 526–537)

The complete system `Γ₀y_t + B₀x_t = ε_t` (`M` equations, `M` endogenous, `K` predetermined),
`ε_t | x_t ~ N(0, Σ₀)`, in data-matrix form: row `t` of `YΓ' + XB'` is `(Γy_t + Bx_t)'`.

* `eq_8_5_9_11`: the reduced form `y = Π₀'x + v`, `Π₀' = −Γ₀⁻¹B₀`, `v = Γ₀⁻¹ε`;
  `fiml_predetermined`: `E(x_tv_t') = 0`; `eq_8_5_14`: Example 8.1's `Γ₀`, `B₀`.
* `eq_8_5_17`, `eq_8_5_18`, `eq_8_5_19`: the log likelihood of the reduced form (8.5.16) equals
  `−(M/2)log(2π) + ½log(|Γ|²) − ½log|Σ| − ½(Γy + Bx)'Σ⁻¹(Γy + Bx)`.
* `eq_8_5_21_step`: for fixed `(Γ, B)` the objective (8.5.20) is maximised uniquely by
  `Σ̂(δ) = (1/n)Σ(Γy_t + Bx_t)(Γy_t + Bx_t)'` ((8.5.21)–(8.5.22)); `eq_8_5_23`: the concentrated
  likelihood equals the multivariate-regression one at `Π' = −Γ⁻¹B`.
* `eq_8_5_25`: `LR = 2n[Qₙ*(Π̂) − Qₙ*(δ̂)] = n[log|Ω̂(−(Γ̂⁻¹B̂)')| − log|Ω̂(Π̂)|] ≥ 0`;
  `eq_8_5_26`: `KM − ΣLₘ = Σ(K − Lₘ)`.
* `fiml_invariant`, `eq_8_5_28`: invariance of the FIML likelihood to a renormalisation of the
  equations, and the one-to-one map (8.5.28).
* SUR as FIML with `Γ = I` (pp. 535–537): `eq_8_5_30`, `eq_8_5_31` (score), `eq_8_5_32`
  (`δ̂(Σ)` is the unique maximiser for fixed `Σ`), `eq_8_5_33` (limits of the iterated SUR
  procedure are fixed points; fixed points solve the first-order conditions).

Not formalised: Proposition 8.1(a)–(b) (consistency, asymptotic normality and the asymptotic
equivalence to 3SLS), which Hayashi states without proof, citing Amemiya (1985) and Hausman
(1975); the asymptotic `χ²` law of Proposition 8.1(c) (its degrees of freedom are `eq_8_5_26`).
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra MeasureTheory Filter Topology
open scoped Kronecker

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-! ### Structural and reduced forms -/

omit [DecidableEq K] in
/-- **Hayashi, (8.5.8)–(8.5.11)**, p. 529: if `Γ₀` is nonsingular, the structural form
`Γ₀y + B₀x = ε` solves to the reduced form `y = Π₀'x + v` with `Π₀' = −Γ₀⁻¹B₀`, `v = Γ₀⁻¹ε`. -/
theorem eq_8_5_9_11 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ) (y : M → ℝ)
    (x : K → ℝ) (ε : M → ℝ) (h : G *ᵥ y + B *ᵥ x = ε) :
    y = (-(G⁻¹ * B)) *ᵥ x + G⁻¹ *ᵥ ε := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  rw [← h, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, neg_mulVec,
    ← mulVec_mulVec]
  abel

omit [Fintype K] [DecidableEq K] in
/-- Hayashi, p. 530: from `E(x_tε_t') = 0` and (8.5.11), `E(x_tv_t') = 0`: all regressors of the
reduced form are predetermined. -/
theorem fiml_predetermined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → K → ℝ}
    {ε : Ω → M → ℝ} (G : Matrix M M ℝ) (hxe : ∀ k m, Integrable (fun ω => x ω k * ε ω m) P)
    (h0 : ∀ k m, ∫ ω, x ω k * ε ω m ∂P = 0) (k : K) (m : M) :
    ∫ ω, x ω k * (G⁻¹ *ᵥ ε ω) m ∂P = 0 := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => (hxe k j).const_mul (G⁻¹ m j) |>.congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show (fun ω => x ω k * (G⁻¹ m j * ε ω j)) = fun ω => G⁻¹ m j * (x ω k * ε ω j) from
    funext fun ω => by ring, integral_const_mul, h0, mul_zero]

/-- **Hayashi, (8.5.14)**, p. 530 (Example 8.1): with `y = (p, q)'`, `x = (1, a, w)'`,
`Γ₀ = [−γ₁₁ 1; −γ₂₁ 1]`, `B₀ = [−β₁₁ −β₁₂ 0; −β₂₁ 0 −β₂₂]`, the structural form `Γ₀y + B₀x = ε`
is the demand equation (8.5.4) and the supply equation (8.5.5). -/
theorem eq_8_5_14 (g11 g21 b11 b12 b21 b22 p q a w : ℝ) :
    (!![-g11, 1; -g21, 1] *ᵥ ![p, q] + !![-b11, -b12, 0; -b21, 0, -b22] *ᵥ ![1, a, w]) =
      ![q - (g11 * p + b11 + b12 * a), q - (g21 * p + b21 + b22 * w)] := by
  ext i
  fin_cases i <;> simp <;> ring

/-! ### The FIML likelihood -/

/-- Hayashi, (8.5.19), p. 531: the FIML log likelihood for observation `t`,
`−(M/2)log(2π) + ½log(|Γ|²) − ½log(|Σ|) − ½(Γy + Bx)'Σ⁻¹(Γy + Bx)`. -/
noncomputable def fimlLogF (y : M → ℝ) (x : K → ℝ) (G : Matrix M M ℝ) (B : Matrix M K ℝ)
    (S : Matrix M M ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2) * Real.log (G.det ^ 2) -
    (1 / 2) * Real.log S.det - (1 / 2) * ((G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)))

omit [Fintype K] [DecidableEq K] in
/-- Conjugation by `Γ` and `Γ⁻¹` cancel: `Γ⁻¹(ΓAΓ')(Γ⁻¹)' = A` and `Γ(Γ⁻¹A(Γ⁻¹)')Γ' = A`. -/
theorem fiml_conj {G : Matrix M M ℝ} (hG : G.det ≠ 0) (A : Matrix M M ℝ) :
    G⁻¹ * (G * A * Gᵀ) * (G⁻¹)ᵀ = A ∧ G * (G⁻¹ * A * (G⁻¹)ᵀ) * Gᵀ = A := by
  have hu := isUnit_iff_ne_zero.2 hG
  have h1 : Gᵀ * (G⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hu, transpose_one]
  have h2 : (G⁻¹)ᵀ * Gᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hu, transpose_one]
  constructor
  · simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.17)**, p. 531: `[y + Γ⁻¹Bx]'[Γ⁻¹Σ(Γ⁻¹)']⁻¹[y + Γ⁻¹Bx] =
[Γy + Bx]'Σ⁻¹[Γy + Bx]` for nonsingular `Γ`. -/
theorem eq_8_5_17 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (S : Matrix M M ℝ) (B : Matrix M K ℝ)
    (y : M → ℝ) (x : K → ℝ) :
    (y + (G⁻¹ * B) *ᵥ x) ⬝ᵥ ((G⁻¹ * S * (G⁻¹)ᵀ)⁻¹ *ᵥ (y + (G⁻¹ * B) *ᵥ x)) =
      (G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hGtu : IsUnit Gᵀ.det := by rw [det_transpose]; exact hGu
  have hinv : (G⁻¹ * S * (G⁻¹)ᵀ)⁻¹ = Gᵀ * S⁻¹ * G := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv,
      nonsing_inv_nonsing_inv _ hGtu, nonsing_inv_nonsing_inv _ hGu, Matrix.mul_assoc]
  set u := y + (G⁻¹ * B) *ᵥ x
  have hv : G *ᵥ u = G *ᵥ y + B *ᵥ x := by
    rw [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
  rw [hinv, show (Gᵀ * S⁻¹ * G) *ᵥ u = Gᵀ *ᵥ (S⁻¹ *ᵥ (G *ᵥ u)) by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc], dotProduct_mulVec, vecMul_transpose, hv]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.18)**, p. 531: `|Γ⁻¹Σ(Γ⁻¹)'| = |Σ|/|Γ|²`. -/
theorem eq_8_5_18 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (S : Matrix M M ℝ) :
    (G⁻¹ * S * (G⁻¹)ᵀ).det = S.det / G.det ^ 2 := by
  rw [det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

omit [DecidableEq K] in
/-- The reduced-form variance `Γ⁻¹Σ(Γ⁻¹)'` is positive definite when `Σ` is. -/
theorem fiml_omega_posDef {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) :
    (G⁻¹ * S * (G⁻¹)ᵀ).PosDef := by
  have h := hS.conjTranspose_mul_mul_same (B := (G⁻¹)ᵀ) ?_
  · rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  · refine mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr ?_)
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.2 (inv_ne_zero hG)

omit [DecidableEq K] in
/-- **Hayashi, (8.5.15)–(8.5.19)**, p. 531: the log likelihood (8.5.16) of the reduced form
`y | x ~ N(−Γ⁻¹Bx, Γ⁻¹Σ(Γ⁻¹)')`, i.e. §8.4's `mvrLogF` at `Π' = −Γ⁻¹B`, `Ω = Γ⁻¹Σ(Γ⁻¹)'`, equals
(8.5.19). -/
theorem eq_8_5_19 {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ)
    (y : M → ℝ) (x : K → ℝ) :
    mvrLogF y x (-(G⁻¹ * B))ᵀ (G⁻¹ * S * (G⁻¹)ᵀ) = fimlLogF y x G B S := by
  have hdet := hS.det_pos
  have hO := (fiml_omega_posDef hG hS).det_pos
  have hlog : Real.log (G⁻¹ * S * (G⁻¹)ᵀ)⁻¹.det =
      Real.log (G.det ^ 2) - Real.log S.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, eq_8_5_18 hG,
      Real.log_div hdet.ne' (pow_ne_zero 2 hG)]
    ring
  have hy : y - ((-(G⁻¹ * B))ᵀ)ᵀ *ᵥ x = y + (G⁻¹ * B) *ᵥ x := by
    rw [transpose_transpose, neg_mulVec, sub_neg_eq_add]
  rw [mvrLogF, hy, eq_8_5_17 hG, hlog, fimlLogF]
  ring

/-- Hayashi, (8.5.20), p. 532: the FIML objective `Qₙ(δ, Σ) = (1/n)Σ_t log f(y_t | x_t; δ, Σ)`,
with `(Γ, B)` the structural coefficients implied by `δ`. -/
noncomputable def fimlQ {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) (S : Matrix M M ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, fimlLogF (Y t) (X t) G B S

/-- Hayashi, (8.5.21), p. 532: `Σ̂(δ) = (1/n)Σ(Γy_t + Bx_t)(Γy_t + Bx_t)'`. -/
noncomputable def fimlSigmaHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) : Matrix M M ℝ :=
  (n : ℝ)⁻¹ • ((Y * Gᵀ + X * Bᵀ)ᵀ * (Y * Gᵀ + X * Bᵀ))

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.5.22)**, p. 532: the `(m, h)` element of `Σ̂(δ)` is
`(1/n)Σ_t (Γy_t + Bx_t)_m(Γy_t + Bx_t)_h` (with the normalisation of row `m`,
`(Γy_t + Bx_t)_m = y_tm − z_tm'δ_m`). -/
theorem eq_8_5_22 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) (m h : M) :
    fimlSigmaHat Y X G B m h =
      (n : ℝ)⁻¹ * ∑ t, (G *ᵥ Y t + B *ᵥ X t) m * (G *ᵥ Y t + B *ᵥ X t) h := by
  simp only [fimlSigmaHat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    Matrix.add_apply, Pi.add_apply, mulVec, dotProduct, mul_comm (G _ _), mul_comm (B _ _)]

omit [DecidableEq K] in
/-- `Σ̂(δ) = Γ Ω̂(Π) Γ'` with `Π' = −Γ⁻¹B` (§8.4's `Ω̂`). -/
theorem fiml_sigmaHat_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ) :
    fimlSigmaHat Y X G B = G * mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ * Gᵀ := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hE : Y * Gᵀ + X * Bᵀ = (Y - X * (-(G⁻¹ * B))ᵀ) * Gᵀ := by
    rw [transpose_neg, Matrix.mul_neg, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_assoc X,
      ← transpose_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
  rw [fimlSigmaHat, mvrOmegaHat, hE, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq K] in
/-- The FIML objective is the multivariate-regression objective of the implied reduced form. -/
theorem fiml_Q_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ) :
    fimlQ Y X G B S = mvrQ Y X (-(G⁻¹ * B))ᵀ (G⁻¹ * S * (G⁻¹)ᵀ) := by
  simp only [fimlQ, mvrQ, eq_8_5_19 hG hS]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.21)**, p. 532 (the first step): for given `δ` with `Σ̂(δ)` positive definite,
`Qₙ(δ, Σ)` is maximised over symmetric positive definite `Σ` uniquely by `Σ = Σ̂(δ)`. -/
theorem eq_8_5_21 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) {S : Matrix M M ℝ} (hS : S.PosDef) :
    fimlQ Y X G B S ≤ fimlQ Y X G B (fimlSigmaHat Y X G B) ∧
      (fimlQ Y X G B S = fimlQ Y X G B (fimlSigmaHat Y X G B) → S = fimlSigmaHat Y X G B) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hback : G⁻¹ * fimlSigmaHat Y X G B * (G⁻¹)ᵀ = mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ := by
    rw [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1]
  have hpdO := fiml_omega_posDef hG hpd
  rw [hback] at hpdO
  obtain ⟨h1, h2⟩ := eq_8_4_12_step1 hn Y X _ hpdO (fiml_omega_posDef hG hS)
  rw [fiml_Q_eq Y X hG hS, fiml_Q_eq Y X hG hpd, hback]
  refine ⟨h1, fun he => ?_⟩
  have h3 := h2 he
  rw [← hback] at h3
  have hc : ∀ A : Matrix M M ℝ, G * (G⁻¹ * A * (G⁻¹)ᵀ) * Gᵀ = A := fun A => (fiml_conj hG A).2
  rw [← hc S, h3, hc]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.23)**, p. 532: the FIML concentrated log likelihood
`Qₙ*(δ) = −(M/2)log(2π) − M/2 + ½log(|Γ|²) − ½log(|Σ̂(δ)|)
= −(M/2)log(2π) − M/2 − ½log|(1/n)Σ(y_t + Γ⁻¹Bx_t)(y_t + Γ⁻¹Bx_t)'|`, the multivariate
regression concentrated likelihood (8.4.13) at `Π' = −Γ⁻¹B`. -/
theorem eq_8_5_23 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) :
    fimlQ Y X G B (fimlSigmaHat Y X G B) = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
        (Fintype.card M : ℝ) / 2 + (1 / 2) * Real.log (G.det ^ 2) -
        (1 / 2) * Real.log (fimlSigmaHat Y X G B).det ∧
      fimlQ Y X G B (fimlSigmaHat Y X G B) = mvrQ Y X (-(G⁻¹ * B))ᵀ
        (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hback : G⁻¹ * fimlSigmaHat Y X G B * (G⁻¹)ᵀ = mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ := by
    rw [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1]
  have hpdO := fiml_omega_posDef hG hpd
  have e2 : fimlQ Y X G B (fimlSigmaHat Y X G B) = mvrQ Y X (-(G⁻¹ * B))ᵀ
      (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ) := by rw [fiml_Q_eq Y X hG hpd, hback]
  refine ⟨?_, e2⟩
  rw [hback] at hpdO
  rw [e2, eq_8_4_13 hn Y X _ hpdO, ← hback, eq_8_5_18 hG, Real.log_div hpd.det_pos.ne'
    (pow_ne_zero 2 hG)]
  ring

/-- **Hayashi, (8.5.24)–(8.5.25)**, p. 533: the likelihood ratio statistic for the
overidentifying restrictions `Γ₀Π₀' + B₀ = 0`,
`LR = 2n[Qₙ*(Π̂) − Qₙ*(δ̂)] = n[log|Ω̂(−(Γ̂⁻¹B̂)')| − log|Ω̂(Π̂)|]`, is nonnegative (`Π̂` maximises
the unrestricted concentrated likelihood). -/
theorem eq_8_5_25 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hpdU : (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) :
    2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
        fimlQ Y X G B (fimlSigmaHat Y X G B)) =
      n * (Real.log (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).det -
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det) ∧
      0 ≤ 2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
        fimlQ Y X G B (fimlSigmaHat Y X G B)) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hpdO : (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).PosDef := by
    have h := fiml_omega_posDef hG hpd
    rwa [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1] at h
  have e : 2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
      fimlQ Y X G B (fimlSigmaHat Y X G B)) =
      n * (Real.log (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).det -
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det) := by
    rw [(eq_8_5_23 hn Y X hG B hpd).2, eq_8_4_13 hn Y X _ hpdU, eq_8_4_13 hn Y X _ hpdO]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have := Real.log_le_log hpdU.det_pos (eq_8_4_14 Y X hX (-(G⁻¹ * B))ᵀ).1
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.5.26)**, p. 533: the number of overidentifying restrictions,
`KM − Σₘ Lₘ = Σₘ (K − Lₘ)`. -/
theorem eq_8_5_26 (L : M → ℤ) (k : ℤ) :
    k * Fintype.card M - ∑ m, L m = ∑ m, (k - L m) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [DecidableEq K] in
/-- Hayashi, p. 534 (invariance): renormalising the structural equations by a nonsingular `D`,
`(Γ, B, Σ) ↦ (DΓ, DB, DΣD')`, leaves the FIML log likelihood (8.5.19) unchanged, so the FIML
estimates of the new parameters are the transforms of the old ones (as for any ML estimator,
F6's `ml_invariant`). -/
theorem fiml_invariant {D G S : Matrix M M ℝ} (hD : D.det ≠ 0) (hG : G.det ≠ 0) (hS : S.det ≠ 0)
    (B : Matrix M K ℝ) (y : M → ℝ) (x : K → ℝ) :
    fimlLogF y x (D * G) (D * B) (D * S * Dᵀ) = fimlLogF y x G B S := by
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have he : (D * G) *ᵥ y + (D * B) *ᵥ x = D *ᵥ (G *ᵥ y + B *ᵥ x) := by
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
  have hinv : (D * S * Dᵀ)⁻¹ = (D⁻¹)ᵀ * S⁻¹ * D⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]
  have hq : ((D * G) *ᵥ y + (D * B) *ᵥ x) ⬝ᵥ ((D * S * Dᵀ)⁻¹ *ᵥ ((D * G) *ᵥ y + (D * B) *ᵥ x)) =
      (G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)) := by
    set e := G *ᵥ y + B *ᵥ x
    rw [he, hinv, show ((D⁻¹)ᵀ * S⁻¹ * D⁻¹) *ᵥ (D *ᵥ e) = (D⁻¹)ᵀ *ᵥ (S⁻¹ *ᵥ e) by
      simp only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hDu, Matrix.mul_one],
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ hDu, one_mulVec]
  rw [fimlLogF, fimlLogF, hq, det_mul, det_mul, det_mul, det_transpose]
  have hS' : S.det ≠ 0 := hS
  rw [show (D.det * G.det) ^ 2 = D.det ^ 2 * G.det ^ 2 by ring,
    show D.det * S.det * D.det = D.det ^ 2 * S.det by ring,
    Real.log_mul (pow_ne_zero 2 hD) (pow_ne_zero 2 hG),
    Real.log_mul (pow_ne_zero 2 hD) hS']
  ring

/-- **Hayashi, (8.5.27)–(8.5.28)**, p. 534: the reparameterised supply equation
`p = γ̃₂₁q + β̃₂₁ + β̃₂₂w` is the old one `q = γ₂₁p + β₂₁ + β₂₂w` divided by `γ₂₁`, and the map
`(γ₂₁, β₂₁, β₂₂) ↦ (1/γ₂₁, −β₂₁/γ₂₁, −β₂₂/γ₂₁)` is one-to-one on `γ₂₁ ≠ 0` (it is its own
inverse). -/
theorem eq_8_5_28 {g b1 b2 : ℝ} (hg : g ≠ 0) :
    (∀ p q w : ℝ, q = g * p + b1 + b2 * w ↔ p = 1 / g * q + -b1 / g + -b2 / g * w) ∧
      (1 / (1 / g), -(-b1 / g) / (1 / g), -(-b2 / g) / (1 / g)) = (g, b1, b2) := by
  refine ⟨fun p q w => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [h]
    field_simp
    ring
  · rw [h]
    field_simp
    ring
  · simp only [Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp, by field_simp⟩

/-! ### ML estimation of the SUR model (pp. 535–537) -/

/-- The stacked weighting matrix `Σ⁻¹ ⊗ Iₙ`, observations stacked equation by equation. -/
noncomputable def surW (n : ℕ) (S : Matrix M M ℝ) : Matrix (M × Fin n) (M × Fin n) ℝ :=
  S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

omit [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.30)**, p. 536: with the stacked residual `e = y − Zδ` (`e_{(m,t)}` the
residual of equation `m` at `t`), `Σ_t e_t'Σ⁻¹e_t = e'(Σ⁻¹ ⊗ Iₙ)e`. -/
theorem eq_8_5_30 [DecidableEq M] {n : ℕ} (S : Matrix M M ℝ) (e : M × Fin n → ℝ) :
    ∑ t, (fun m => e (m, t)) ⬝ᵥ (S⁻¹ *ᵥ fun m => e (m, t)) = e ⬝ᵥ (surW n S *ᵥ e) := by
  simp only [surW, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_ite, ite_mul]

/-- Hayashi, (8.5.29), p. 536: the SUR objective (FIML with `Γ = I`) in stacked form,
`−(M/2)log(2π) − ½log|Σ| − (1/(2n))(y − Zδ)'(Σ⁻¹ ⊗ Iₙ)(y − Zδ)`. -/
noncomputable def surQ {L : Type*} [Fintype L] (n : ℕ) (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) (S : Matrix M M ℝ) (δ : L → ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
    (2 * n : ℝ)⁻¹ * ((yv - Z *ᵥ δ) ⬝ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ)))

omit [Fintype K] [DecidableEq K] in
/-- `Σ⁻¹ ⊗ Iₙ` is symmetric when `Σ` is. -/
theorem surW_transpose {n : ℕ} {S : Matrix M M ℝ} (hS : Sᵀ = S) : (surW n S)ᵀ = surW n S := by
  rw [surW, ← kroneckerMap_transpose, transpose_nonsing_inv, hS, transpose_one]

omit [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.31)**, p. 536: the SUR score with respect to `δ`, along every direction `h`:
`∂Qₙ/∂δ = (1/n)Z'(Σ⁻¹ ⊗ Iₙ)(y − Zδ)` (for symmetric `Σ`). -/
theorem eq_8_5_31 {L : Type*} [Fintype L] {n : ℕ} (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) {S : Matrix M M ℝ} (hS : Sᵀ = S) (δ h : L → ℝ) :
    HasDerivAt (fun t : ℝ => surQ n yv Z S (δ + t • h))
      ((n : ℝ)⁻¹ * ((Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ))) ⬝ᵥ h)) 0 := by
  have e0 : ∀ t : ℝ, yv - Z *ᵥ (δ + t • h) = (yv - Z *ᵥ δ) - t • (Z *ᵥ h) := fun t => by
    rw [mulVec_add, mulVec_smul]
    abel
  set W := surW n S
  set r := yv - Z *ᵥ δ
  set u := Z *ᵥ h
  have hW : Wᵀ = W := surW_transpose hS
  have hsym : u ⬝ᵥ (W *ᵥ r) = r ⬝ᵥ (W *ᵥ u) := by
    rw [dotProduct_mulVec, ← hW, vecMul_transpose, hW, dotProduct_comm]
  have hexp : ∀ t : ℝ, (yv - Z *ᵥ (δ + t • h)) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ (δ + t • h))) =
      r ⬝ᵥ (W *ᵥ r) - 2 * t * (u ⬝ᵥ (W *ᵥ r)) + t ^ 2 * (u ⬝ᵥ (W *ᵥ u)) := fun t => by
    rw [e0, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
    simp only [smul_eq_mul]
    ring
  have hd : HasDerivAt (fun t : ℝ => -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (2 * n : ℝ)⁻¹ * (r ⬝ᵥ (W *ᵥ r) - 2 * t * (u ⬝ᵥ (W *ᵥ r)) +
        t ^ 2 * (u ⬝ᵥ (W *ᵥ u)))) ((n : ℝ)⁻¹ * (u ⬝ᵥ (W *ᵥ r))) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * (u ⬝ᵥ (W *ᵥ r)))).const_sub
      (r ⬝ᵥ (W *ᵥ r))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (u ⬝ᵥ (W *ᵥ u)))).const_mul
      (2 * n : ℝ)⁻¹
    have h2 := h1.const_sub (-((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det)
    convert h2 using 1
    · funext t
      simp only [id, Pi.add_apply]
      ring
    · by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · field_simp
        ring
  have e2 : (Zᵀ *ᵥ (W *ᵥ r)) ⬝ᵥ h = u ⬝ᵥ (W *ᵥ r) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  rw [e2]
  convert hd using 1
  funext t
  simp only [surQ, hexp, W, r, u]

/-- Hayashi, (8.5.32), p. 536: the SUR (GLS) estimator for given `Σ`,
`δ̂(Σ) = [Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ⁻¹ ⊗ Iₙ)y`. -/
noncomputable def surDelta {L : Type*} [Fintype L] [DecidableEq L] (n : ℕ) (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) (S : Matrix M M ℝ) : L → ℝ :=
  (Zᵀ * surW n S * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (surW n S *ᵥ yv))

omit [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.32)**, p. 536: if `Z'(Σ⁻¹ ⊗ Iₙ)Z` is nonsingular, `δ̂(Σ)` solves the first-order
condition `Z'(Σ⁻¹ ⊗ Iₙ)(y − Zδ) = 0`; it is the only solution; and for symmetric positive
definite `Σ` it maximises `Qₙ(·, Σ)`, uniquely. -/
theorem eq_8_5_32 {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) {S : Matrix M M ℝ} (hS : S.PosDef)
    (hZ : (Zᵀ * surW n S * Z).det ≠ 0) :
    Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ surDelta n yv Z S)) = 0 ∧
      (∀ δ, Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ)) = 0 → δ = surDelta n yv Z S) ∧
      ∀ δ, surQ n yv Z S δ ≤ surQ n yv Z S (surDelta n yv Z S) ∧
        (surQ n yv Z S δ = surQ n yv Z S (surDelta n yv Z S) → δ = surDelta n yv Z S) := by
  set W := surW n S
  set A := Zᵀ * W * Z
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hZ
  have hWpd : W.PosDef := hS.inv.kronecker PosDef.one
  have hW : Wᵀ = W := surW_transpose (by
    have := hS.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this)
  have hfoc : ∀ δ, Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ δ)) = Zᵀ *ᵥ (W *ᵥ yv) - A *ᵥ δ := fun δ => by
    simp only [A, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  have hd : surDelta n yv Z S = A⁻¹ *ᵥ (Zᵀ *ᵥ (W *ᵥ yv)) := rfl
  have hAA : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  have hA'A : ∀ v, A⁻¹ *ᵥ (A *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec]
  have h1 : Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ surDelta n yv Z S)) = 0 := by
    rw [hfoc, hd, hAA, sub_self]
  have h2 : ∀ δ, Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ δ)) = 0 → δ = surDelta n yv Z S := fun δ hδ => by
    rw [hfoc, sub_eq_zero] at hδ
    rw [hd, hδ, hA'A]
  refine ⟨h1, h2, fun δ => ?_⟩
  set d := surDelta n yv Z S
  -- the quadratic decomposition
  -- `(y − Zδ)'W(y − Zδ) = (y − Zδ̂)'W(y − Zδ̂) + (Z(δ̂ − δ))'W(Z(δ̂ − δ))`
  have hdec : (yv - Z *ᵥ δ) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ δ)) =
      (yv - Z *ᵥ d) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ d)) + (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) := by
    have e : yv - Z *ᵥ δ = (yv - Z *ᵥ d) + Z *ᵥ (d - δ) := by
      rw [mulVec_sub]
      abel
    have hcross : (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ d)) = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h1, zero_dotProduct]
    have hcross' : (yv - Z *ᵥ d) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]
      exact hcross
    rw [e, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross, hcross']
    ring
  have hq : 0 ≤ (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) := by
    have := hWpd.posSemidef.dotProduct_mulVec_nonneg (Z *ᵥ (d - δ))
    simpa using this
  have hn : (0 : ℝ) ≤ (2 * n : ℝ)⁻¹ := by positivity
  have hQ : ∀ δ', surQ n yv Z S δ' = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (2 * n : ℝ)⁻¹ * ((yv - Z *ᵥ δ') ⬝ᵥ (W *ᵥ (yv - Z *ᵥ δ'))) :=
    fun _ => rfl
  refine ⟨?_, fun he => ?_⟩
  · rw [hQ, hQ, hdec]
    nlinarith
  · by_cases hn0 : n = 0
    · subst hn0
      have hA0 : A = 0 := by
        ext i j
        simp [A, Matrix.mul_apply]
      have hL : IsEmpty L := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        apply hZ
        rw [hA0]
        exact det_zero
      funext l
      exact isEmptyElim l
    · rw [hQ, hQ, hdec] at he
      have hpos : (0 : ℝ) < (2 * n : ℝ)⁻¹ := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        positivity
      have h0 : (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) = 0 := by
        have := mul_eq_zero.1 (show (2 * n : ℝ)⁻¹ * ((Z *ᵥ (d - δ)) ⬝ᵥ
          (W *ᵥ (Z *ᵥ (d - δ)))) = 0 by linarith)
        exact this.resolve_left hpos.ne'
      have hz : Z *ᵥ (d - δ) = 0 := by
        by_contra hne
        have := hWpd.dotProduct_mulVec_pos hne
        simp only [star_trivial] at this
        linarith
      have hAd : A *ᵥ (d - δ) = 0 := by
        rw [show A = Zᵀ * W * Z from rfl, ← mulVec_mulVec, hz, mulVec_zero]
      have : d - δ = 0 := by
        rw [← one_mulVec (d - δ), ← nonsing_inv_mul _ hAu, ← mulVec_mulVec, hAd, mulVec_zero]
      exact (sub_eq_zero.1 this).symm

/-- Hayashi, (8.5.33), p. 536: the iterated SUR procedure
`δ^(j+1) = δ̂(Σ^(j))`, `Σ^(j+1) = Σ̂(δ^(j+1))`: "if this process converges, the limit is a solution
to the first-order conditions" — a limit of the iteration is a fixed point `δ* = δ̂(Σ*)`,
`Σ* = Σ̂(δ*)` when `δ̂` and `Σ̂` are continuous at the limit. -/
theorem eq_8_5_33 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [T2Space B] {F : B → A} {G : A → B} {a : ℕ → A} {b : ℕ → B} (ha : ∀ j, a (j + 1) = F (b j))
    (hb : ∀ j, b (j + 1) = G (a (j + 1))) {a₀ : A} {b₀ : B} (hla : Tendsto a atTop (𝓝 a₀))
    (hlb : Tendsto b atTop (𝓝 b₀)) (hF : ContinuousAt F b₀) (hG : ContinuousAt G a₀) :
    a₀ = F b₀ ∧ b₀ = G a₀ := by
  have h1 : Tendsto (fun j => a (j + 1)) atTop (𝓝 (F b₀)) := by
    simp only [ha]
    exact hF.tendsto.comp hlb
  have h2 : Tendsto (fun j => b (j + 1)) atTop (𝓝 (G a₀)) := by
    simp only [hb]
    exact hG.tendsto.comp ((tendsto_add_atTop_iff_nat 1).2 hla)
  exact ⟨tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hla) h1,
    tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hlb) h2⟩

end Hayashi.MaximumLikelihoodExamples
