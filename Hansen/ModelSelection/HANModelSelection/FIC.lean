/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The focused information criterion (Hansen, §28.14)

Hansen, *Econometrics* (2022), §28.14, pp. 887–889: the Claeskens–Hjort FIC for a scalar focus
`μ = g(θ)` under restrictions `r(θ) = 0`, its least-squares form, the adjusted FIC*
(28.19)–(28.20) and the two-model rule; the heuristic derivation on p. 889.

Proved:
* the FIC (`fic`), and the least-squares formula is the FIC with `V̂ = σ̂²(X'X)⁻¹` and the
  constrained least-squares estimator `β̃ = β̂ − (X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'β̂` (`fic_ls`);
* the restricted variance `V̂_μ̃ = G'(V − VR(R'VR)⁻¹R'V)G` and
  `V̂_μ̂ − V̂_μ̃ = (R'VG)'(R'VR)⁻¹(R'VG) ≥ 0` (`fic_var_diff`, `fic_var_diff_nonneg`);
* the adjusted focus `F* = n(F + 2 mse μ̂) = n(mse μ̃ + mse μ̂)` (`fic_adjusted_focus`) and
  FIC* (28.19) = (28.20) (`eq_28_19_28_20`);
* the two-model rule, corrected: comparing FIC* of the two models, the restricted model is
  selected iff `(μ̃ − μ̂)² + 2V̂_μ̃ < 2V̂_μ̂`, iff `(μ̃ − μ̂)²/(V̂_μ̂ − V̂_μ̃) < 2`
  (`fic_two_model_rule`); the printed condition `(μ̃ − μ̂)² + 2V̂_μ̃ < 0` is impossible
  (`fic_printed_rule_impossible`) and the printed ratio `(μ̃ − μ̂)²/V̂_μ̃ < 2` is not equivalent
  (`fic_printed_ratio_false`);
* the bias of the plug-in `B̂ = (μ̂ − μ̃)²`: `E[B̂] = (E[μ̂ − μ̃])² + var(μ̂ − μ̃)`
  (`fic_bias_plugin`), the step of the heuristic derivation on p. 889.
-/

namespace Hansen.ModelSelection

open Matrix MeasureTheory

variable {k q : Type*} [Fintype k] [Fintype q] [DecidableEq k] [DecidableEq q]

/-- Hansen, p. 887: the Claeskens–Hjort FIC `(μ̃ − μ̂)² − 2Ĝ'V̂R̂(R̂'V̂R̂)⁻¹R̂'V̂Ĝ`, with
`d = μ̃ − μ̂`. -/
noncomputable def fic (d : ℝ) (G : k → ℝ) (V : Matrix k k ℝ) (R : Matrix k q ℝ) : ℝ :=
  d ^ 2 - 2 * (G ⬝ᵥ ((V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ G))

/-- Hansen, p. 888: the restricted-model variance `V̂_μ̃ = G'(I − VR(R'VR)⁻¹R')VG`. -/
noncomputable def ficVarR (G : k → ℝ) (V : Matrix k k ℝ) (R : Matrix k q ℝ) : ℝ :=
  G ⬝ᵥ ((V - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ G)

omit [DecidableEq k] in
/-- Hansen, pp. 888–889: `V̂_μ̂ − V̂_μ̃ = G'VR(R'VR)⁻¹R'VG = (R'VG)'(R'VR)⁻¹(R'VG)` for a
symmetric `V`. -/
theorem fic_var_diff (G : k → ℝ) {V : Matrix k k ℝ} (hV : Vᵀ = V) (R : Matrix k q ℝ) :
    G ⬝ᵥ (V *ᵥ G) - ficVarR G V R =
      (Rᵀ *ᵥ (V *ᵥ G)) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ (V *ᵥ G))) := by
  rw [ficVarR, sub_mulVec, dotProduct_sub, sub_sub_cancel]
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec G V, ← mulVec_transpose, hV, dotProduct_mulVec _ R,
    ← mulVec_transpose]

omit [DecidableEq k] in
/-- Hansen, p. 889: restricting reduces the variance, `V̂_μ̂ − V̂_μ̃ ≥ 0`, for `V > 0` and `R` of
full column rank. -/
theorem fic_var_diff_nonneg (G : k → ℝ) {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : Function.Injective R.mulVec) : 0 ≤ G ⬝ᵥ (V *ᵥ G) - ficVarR G V R := by
  have hVt : Vᵀ = V := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  rw [fic_var_diff G hVt R]
  have hpd : (Rᵀ * V * R).PosDef := by
    have := hV.conjTranspose_mul_mul_same hR
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (Rᵀ *ᵥ (V *ᵥ G))
  simpa using this

omit [DecidableEq k] in
/-- Hansen, p. 888: the least-squares FIC
`(G'(X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'β̂)² − 2σ̂²G'(X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'(X'X)⁻¹G` is the FIC with
`V̂ = σ̂²(X'X)⁻¹` and `μ̃ − μ̂ = G'(β̃ − β̂)`, `β̃` the constrained least-squares estimator under
`R'β = 0`. Here `A = (X'X)⁻¹`. -/
theorem fic_ls (G : k → ℝ) (A : Matrix k k ℝ) (R : Matrix k q ℝ)
    (hRA : (Rᵀ * A * R).det ≠ 0) (bh : k → ℝ) {s2 : ℝ} (hs : s2 ≠ 0) :
    fic (G ⬝ᵥ ((bh - (A * R * (Rᵀ * A * R)⁻¹ * Rᵀ) *ᵥ bh) - bh)) G (s2 • A) R =
      (G ⬝ᵥ ((A * R * (Rᵀ * A * R)⁻¹ * Rᵀ) *ᵥ bh)) ^ 2 -
        2 * s2 * (G ⬝ᵥ ((A * R * (Rᵀ * A * R)⁻¹ * Rᵀ * A) *ᵥ G)) := by
  have := invertibleOfNonzero hs
  have hinv : (Rᵀ * (s2 • A) * R)⁻¹ = s2⁻¹ • (Rᵀ * A * R)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.inv_smul _ s2 (isUnit_iff_ne_zero.mpr hRA),
      invOf_eq_inv]
  have hmat : s2 • A * R * (Rᵀ * (s2 • A) * R)⁻¹ * Rᵀ * (s2 • A) =
      s2 • (A * R * (Rᵀ * A * R)⁻¹ * Rᵀ * A) := by
    rw [hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp
  rw [fic, hmat, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_sub_cancel_left,
    dotProduct_neg, neg_sq]
  ring

/-- Hansen, p. 888: the adjusted focus `F* = n(F + 2 mse μ̂) = n(mse μ̃ + mse μ̂)` with
`F = mse μ̃ − mse μ̂`. -/
theorem fic_adjusted_focus (n mt mh : ℝ) : n * ((mt - mh) + 2 * mh) = n * (mt + mh) := by ring

/-- Hansen, (28.19)–(28.20), p. 888: `FIC* = n(μ̃ − μ̂)² + 2nV̂_μ̃ = n(μ̃ − μ̂)² + 2ns(μ̃)²` with
the
standard error `s(μ̃) = V̂_μ̃^{1/2}` (`V̂_μ̃ ≥ 0`). -/
theorem eq_28_19_28_20 (n d Vt : ℝ) (hV : 0 ≤ Vt) :
    n * d ^ 2 + 2 * n * Vt = n * d ^ 2 + 2 * n * Real.sqrt Vt ^ 2 := by
  rw [Real.sq_sqrt hV]

/-- Hansen, p. 888 (corrected): comparing two models, the unrestricted one has
`FIC* = 2nV̂_μ̂` (there `μ̃ = μ̂`) and the restricted one `n(μ̃ − μ̂)² + 2nV̂_μ̃`. For `n > 0` FIC
selects the restricted model iff `(μ̃ − μ̂)² + 2V̂_μ̃ < 2V̂_μ̂`, and when `V̂_μ̂ > V̂_μ̃` iff
`(μ̃ − μ̂)²/(V̂_μ̂ − V̂_μ̃) < 2` — a squared t-ratio using the variance of the difference. -/
theorem fic_two_model_rule {n d Vt Vh : ℝ} (hn : 0 < n) :
    (n * d ^ 2 + 2 * n * Vt < n * (0 : ℝ) ^ 2 + 2 * n * Vh ↔ d ^ 2 + 2 * Vt < 2 * Vh) ∧
      (Vt < Vh → (d ^ 2 + 2 * Vt < 2 * Vh ↔ d ^ 2 / (Vh - Vt) < 2)) := by
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro hlt
    rw [div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith

/-- Hansen, p. 888: the printed rule "FIC selects the restricted model if
`(μ̃ − μ̂)² + 2V̂_μ̃ < 0`" can never hold (`V̂_μ̃ ≥ 0`). -/
theorem fic_printed_rule_impossible (d Vt : ℝ) (hV : 0 ≤ Vt) : ¬ (d ^ 2 + 2 * Vt < 0) := by
  intro h; nlinarith [sq_nonneg d]

/-- Hansen, p. 888: the printed "same as `(μ̃ − μ̂)²/V̂_μ̃ < 2`" is not the FIC choice: with
`μ̃ − μ̂ = 1`, `V̂_μ̃ = 1`, `V̂_μ̂ = 6/5` the printed ratio is `1 < 2` but FIC prefers the
unrestricted model (`1 + 2 > 12/5`). -/
theorem fic_printed_ratio_false :
    (1 : ℝ) ^ 2 / 1 < 2 ∧ ¬ ((1 : ℝ) ^ 2 + 2 * 1 < 2 * (6 / 5)) := by norm_num

/-- Hansen, p. 889: the plug-in `B̂ = (μ̂ − μ̃)²` is biased:
`E[B̂] = (E[μ̂ − μ̃])² + var(μ̂ − μ̃)` for a square-integrable difference `D = μ̂ − μ̃`. -/
theorem fic_bias_plugin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : Integrable D P) (hD2 : Integrable (fun ω => D ω ^ 2) P) :
    ∫ ω, D ω ^ 2 ∂P = (∫ ω, D ω ∂P) ^ 2 + ∫ ω, (D ω - ∫ ω', D ω' ∂P) ^ 2 ∂P := by
  set m := ∫ ω, D ω ∂P
  have hpt : ∀ ω, (D ω - m) ^ 2 = D ω ^ 2 - 2 * m * D ω + m ^ 2 := fun ω => by ring
  simp_rw [hpt]
  have i1 : Integrable (fun ω => D ω ^ 2 - 2 * m * D ω) P := hD2.sub (hD.const_mul _)
  rw [integral_add i1 (integrable_const _),
    integral_sub hD2 (hD.const_mul _), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

end Hansen.ModelSelection
