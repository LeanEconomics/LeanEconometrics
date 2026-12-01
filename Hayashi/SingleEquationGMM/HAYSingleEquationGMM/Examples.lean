/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Identification
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Endogeneity bias: the examples of §§3.1–3.2

Hayashi, *Econometrics* (2000), §3.1, pp. 186–193, and §3.2, pp. 193–198, with Review Questions
3.1.1–3.1.4 and 3.2.1–3.2.3. The population moments are Mathlib's `cov[X, Y; P]` and
`Var[X; P]` of square-integrable random variables; the "plim of the OLS estimate" of a slope is
the least squares projection coefficient `Cov(pᵢ, qᵢ)/Var(pᵢ)` (Chapter 2's Proposition 2.8,
footnote 1), so the bias formulas are identities between these moments.

Proved:
* Working's example: the reduced form (3.1.3) (`eq_3_1_3`), (3.1.4) (`eq_3_1_4`), (3.1.6)
  (`eq_3_1_6`), the endogeneity biases (3.1.7)–(3.1.8) (`eq_3_1_7`, `eq_3_1_8`) and (3.1.9) with
  the hint of **Review Question 3.1.3** (`review_3_1_3`); **Review Question 3.1.1** (without
  `Cov(uᵢ, vᵢ) = 0` price may be negatively correlated with the demand shifter,
  `review_3_1_1`); **Review Question 3.1.2** (the intercept is biased too, `review_3_1_2`);
* the observable supply shifter: (3.1.10a) and `Cov(xᵢ, pᵢ) = β₂Var(xᵢ)/(α₁ − β₁)`, (3.1.11)
  (`eq_3_1_11`), valid without `Cov(uᵢ, ζᵢ) = 0` (**Review Question 3.1.4**, `review_3_1_4`);
* Haavelmo's model (3.2.1)–(3.2.2) (`eq_3_2_2`);
* errors in variables (Friedman's permanent income hypothesis): `E(Yᵢuᵢ) = −kE(yᵢ²)` and (3.2.8)
  (`eq_3_2_8`), (3.2.9) (`eq_3_2_9`), **Review Question 3.2.1** (`review_3_2_1`);
* the production function: the labour demand (3.2.12) solves the first-order condition, its log
  form (3.2.14) (`eq_3_2_12`, `eq_3_2_14`), **Review Question 3.2.2** (`plim φ̂₁ = 1`,
  `review_3_2_2`) and **3.2.3** (`log Qᵢ` is an exact linear function of `log Lᵢ`,
  `review_3_2_3`);
* §3.9 (Griliches): the omitted variable bias (3.9.2)–(3.9.3) (`eq_3_9_3`), the errors-in-variables
  biases (3.9.6)–(3.9.7) with the positivity of `a_IQ` (`eq_3_9_7`), and **Review Question 3.9.2**
  (`review_3_9_2`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Cov(c + d(X − Y), Z) = d(Cov(X, Z) − Cov(Y, Z))`. -/
theorem endog_cov_lin {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (c d : ℝ) : cov[fun ω => c + d * (X ω - Y ω), Z; P] = d * (cov[X, Z; P] - cov[Y, Z; P]) := by
  have hi : Integrable (fun ω => d * (X ω - Y ω)) P :=
    ((hX.sub hY).const_mul d).integrable one_le_two
  calc cov[fun ω => c + d * (X ω - Y ω), Z; P] = cov[fun ω => d * (X ω - Y ω), Z; P] :=
        covariance_const_add_left (X := fun ω => d * (X ω - Y ω)) hi c
    _ = d * cov[fun ω => X ω - Y ω, Z; P] :=
        covariance_const_mul_left (X := fun ω => X ω - Y ω) d
    _ = d * (cov[X, Z; P] - cov[Y, Z; P]) := by rw [covariance_fun_sub_left hX hY hZ]

/-- `Cov(X, c + eX + U) = e·Var(X) + Cov(X, U)`. -/
theorem endog_cov_lin2 {X U : Ω → ℝ} (hX : MemLp X 2 P) (hU : MemLp U 2 P) (c e : ℝ) :
    cov[X, fun ω => c + e * X ω + U ω; P] = e * Var[X; P] + cov[X, U; P] := by
  have h1 : (fun ω => c + e * X ω + U ω) = fun ω => c + (e * X ω + U ω) := by
    funext ω; ring
  have hi : Integrable (fun ω => e * X ω + U ω) P :=
    ((hX.const_mul e).add hU).integrable one_le_two
  rw [h1]
  calc cov[X, fun ω => c + (e * X ω + U ω); P] = cov[X, fun ω => e * X ω + U ω; P] :=
        covariance_const_add_right (Y := fun ω => e * X ω + U ω) hi c
    _ = cov[X, fun ω => e * X ω; P] + cov[X, U; P] :=
        covariance_add_right hX (hX.const_mul e) hU
    _ = e * Var[X; P] + cov[X, U; P] := by
        rw [covariance_const_mul_right, covariance_self hX.aemeasurable]

/-- Hayashi, (3.1.3), p. 187: the reduced form `pᵢ = (β₀ − α₀)/(α₁ − β₁) + (vᵢ − uᵢ)/(α₁ − β₁)`
solves (3.1.2a)–(3.1.2b), with `qᵢ = (α₁β₀ − α₀β₁)/(α₁ − β₁) + (α₁vᵢ − β₁uᵢ)/(α₁ − β₁)`. -/
theorem eq_3_1_3 {a0 a1 b0 b1 : ℝ} (h : a1 ≠ b1) (u v : ℝ) :
    let p := (b0 - a0) / (a1 - b1) + (v - u) / (a1 - b1)
    a0 + a1 * p + u = b0 + b1 * p + v ∧
      a0 + a1 * p + u = (a1 * b0 - a0 * b1) / (a1 - b1) + (a1 * v - b1 * u) / (a1 - b1) := by
  intro p
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 h
  constructor <;> (simp only [p]; field_simp; ring)

/-- Hayashi, (3.1.4), p. 188: with `Cov(uᵢ, vᵢ) = 0`, `Cov(pᵢ, uᵢ) = −Var(uᵢ)/(α₁ − β₁)` and
`Cov(pᵢ, vᵢ) = Var(vᵢ)/(α₁ − β₁)`. -/
theorem eq_3_1_4 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (huv : cov[u, v; P] = 0)
    (a0 a1 b0 b1 : ℝ) :
    cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
        -Var[u; P] / (a1 - b1) ∧
      cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), v; P] =
        Var[v; P] / (a1 - b1) := by
  rw [endog_cov_lin hv hu hu, endog_cov_lin hv hu hv, covariance_comm v u, huv,
    covariance_self hu.aemeasurable, covariance_self hv.aemeasurable]
  constructor <;> ring

/-- Hayashi, (3.1.6), p. 188: from the demand equation, `Cov(pᵢ, qᵢ) = α₁Var(pᵢ) + Cov(pᵢ, uᵢ)`. -/
theorem eq_3_1_6 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (a0 a1 : ℝ) :
    cov[p, fun ω => a0 + a1 * p ω + u ω; P] = a1 * Var[p; P] + cov[p, u; P] :=
  endog_cov_lin2 hp hu a0 a1

/-- Hayashi, (3.1.7), p. 188: the asymptotic bias of OLS for the demand slope,
`Cov(pᵢ, qᵢ)/Var(pᵢ) − α₁ = Cov(pᵢ, uᵢ)/Var(pᵢ)`. -/
theorem eq_3_1_7 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (a0 a1 : ℝ)
    (hV : Var[p; P] ≠ 0) :
    cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] - a1 = cov[p, u; P] / Var[p; P] := by
  rw [eq_3_1_6 hp hu a0 a1]
  field_simp
  ring

/-- Hayashi, (3.1.8), p. 188: the same for the supply slope,
`Cov(pᵢ, qᵢ)/Var(pᵢ) − β₁ = Cov(pᵢ, vᵢ)/Var(pᵢ)`. -/
theorem eq_3_1_8 {p v : Ω → ℝ} (hp : MemLp p 2 P) (hv : MemLp v 2 P) (b0 b1 : ℝ)
    (hV : Var[p; P] ≠ 0) :
    cov[p, fun ω => b0 + b1 * p ω + v ω; P] / Var[p; P] - b1 = cov[p, v; P] / Var[p; P] :=
  eq_3_1_7 hp hv b0 b1 hV

/-- `Cov(c + d(X + Y), Z) = d(Cov(X, Z) + Cov(Y, Z))`. -/
theorem endog_cov_lin' {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (c d : ℝ) : cov[fun ω => c + d * (X ω + Y ω), Z; P] = d * (cov[X, Z; P] + cov[Y, Z; P]) := by
  have hi : Integrable (fun ω => d * (X ω + Y ω)) P :=
    ((hX.add hY).const_mul d).integrable one_le_two
  calc cov[fun ω => c + d * (X ω + Y ω), Z; P] = cov[fun ω => d * (X ω + Y ω), Z; P] :=
        covariance_const_add_left (X := fun ω => d * (X ω + Y ω)) hi c
    _ = d * cov[X + Y, Z; P] := covariance_const_mul_left (X := fun ω => X ω + Y ω) d
    _ = d * (cov[X, Z; P] + cov[Y, Z; P]) := by rw [covariance_add_left hX hY hZ]

/-- Hayashi, **Review Question 3.1.3** (p. 193) and (3.1.9), p. 189: with `Cov(uᵢ, vᵢ) = 0`
and `pᵢ` the reduced form (3.1.3a),
`Var(pᵢ) = (Var(vᵢ) + Var(uᵢ))/(α₁ − β₁)²`, `Cov(pᵢ, qᵢ) = (α₁Var(vᵢ) + β₁Var(uᵢ))/(α₁ − β₁)²`,
so the OLS slope converges to the weighted average
`(α₁Var(vᵢ) + β₁Var(uᵢ))/(Var(vᵢ) + Var(uᵢ))`. -/
theorem review_3_1_3 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (huv : cov[u, v; P] = 0)
    {a0 a1 b0 b1 : ℝ} (h : a1 ≠ b1) (p : Ω → ℝ)
    (hpdef : p = fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω)) :
    Var[p; P] = (Var[v; P] + Var[u; P]) / (a1 - b1) ^ 2 ∧
      cov[p, fun ω => a0 + a1 * p ω + u ω; P] =
        (a1 * Var[v; P] + b1 * Var[u; P]) / (a1 - b1) ^ 2 ∧
      (Var[v; P] + Var[u; P] ≠ 0 → cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] =
        (a1 * Var[v; P] + b1 * Var[u; P]) / (Var[v; P] + Var[u; P])) := by
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 h
  have hp : MemLp p 2 P := by
    have h1 : MemLp (fun ω => (a1 - b1)⁻¹ * (v ω - u ω)) 2 P := (hv.sub hu).const_mul _
    have h2 := (memLp_const (μ := P) (p := 2) ((b0 - a0) / (a1 - b1))).add h1
    rw [hpdef]
    exact h2
  obtain ⟨h1, h2⟩ := eq_3_1_4 hu hv huv a0 a1 b0 b1
  rw [← hpdef] at h1 h2
  have hpp : cov[p, p; P] = (a1 - b1)⁻¹ * (cov[v, p; P] - cov[u, p; P]) := by
    conv_lhs => arg 1; rw [hpdef]
    exact endog_cov_lin hv hu hp _ _
  have hVp : Var[p; P] = (Var[v; P] + Var[u; P]) / (a1 - b1) ^ 2 := by
    rw [← covariance_self hp.aemeasurable, hpp, covariance_comm v, covariance_comm u, h1, h2]
    field_simp
    ring
  have hpq : cov[p, fun ω => a0 + a1 * p ω + u ω; P] =
      (a1 * Var[v; P] + b1 * Var[u; P]) / (a1 - b1) ^ 2 := by
    rw [eq_3_1_6 hp hu, hVp, h1]
    field_simp
    ring
  refine ⟨hVp, hpq, fun hne => ?_⟩
  rw [hpq, hVp]
  field_simp

/-- Hayashi, **Review Question 3.1.1** (p. 192): without `Cov(uᵢ, vᵢ) = 0`,
`Cov(pᵢ, uᵢ) = (Cov(uᵢ, vᵢ) − Var(uᵢ))/(α₁ − β₁)`; it need not be positive when `α₁ < 0 < β₁`:
with `vᵢ = 2uᵢ` and `Var(uᵢ) > 0` it is negative. -/
theorem review_3_1_1 {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) (a0 a1 b0 b1 : ℝ) :
    cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
      (cov[u, v; P] - Var[u; P]) / (a1 - b1) ∧
    (v = (2 : ℝ) • u → 0 < Var[u; P] → a1 < 0 → 0 < b1 →
      cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] < 0) := by
  have e : cov[fun ω => (b0 - a0) / (a1 - b1) + (a1 - b1)⁻¹ * (v ω - u ω), u; P] =
      (cov[u, v; P] - Var[u; P]) / (a1 - b1) := by
    rw [endog_cov_lin hv hu hu, covariance_comm v u, covariance_self hu.aemeasurable]
    ring
  refine ⟨e, fun hvu hV ha hb => ?_⟩
  rw [e, hvu, covariance_smul_right, covariance_self hu.aemeasurable]
  have : a1 - b1 < 0 := by linarith
  exact div_neg_of_pos_of_neg (by linarith) this

/-- Hayashi, **Review Question 3.1.1**: the counterexample is not vacuous: in the model of
`Instance`, `uᵢ = εᵢ` has `Var(uᵢ) = 1 > 0`. -/
theorem review_3_1_1_instance :
    Var[fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1; ginstP] = 1 := by
  have := ginst_isProb
  have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) = ginstMono 1 0 0 0 := by
    funext ω; simp [ginstMono]
  have e1 : (ginstMono 1 0 0 0) ^ 2 = ginstMono 2 0 0 0 := by
    funext ω; simp [ginstMono]
  rw [e2, variance_eq_sub (ginst_memLp_mono 1 0 0 0), e1, ginst_integral_mono,
    ginst_integral_mono, ginst_m0, ginst_m1, ginst_m2]
  norm_num

/-- Hayashi, **Review Question 3.1.2** (p. 193): the intercept is biased too. With `E(uᵢ) = 0`,
`E(qᵢ) = α₀ + α₁E(pᵢ)`, and the plim of the OLS intercept,
`E(qᵢ) − [Cov(pᵢ, qᵢ)/Var(pᵢ)]E(pᵢ)`, differs from `α₀` by `−[Cov(pᵢ, uᵢ)/Var(pᵢ)]E(pᵢ)`. -/
theorem review_3_1_2 {p u : Ω → ℝ} (hp : MemLp p 2 P) (hu : MemLp u 2 P) (hu0 : ∫ ω, u ω ∂P = 0)
    (a0 a1 : ℝ) (hV : Var[p; P] ≠ 0) :
    (∫ ω, a0 + a1 * p ω + u ω ∂P) - cov[p, fun ω => a0 + a1 * p ω + u ω; P] / Var[p; P] *
        ∫ ω, p ω ∂P - a0 = -(cov[p, u; P] / Var[p; P]) * ∫ ω, p ω ∂P := by
  have hpi := hp.integrable one_le_two
  have hui := hu.integrable one_le_two
  have hE : ∫ ω, a0 + a1 * p ω + u ω ∂P = a0 + a1 * ∫ ω, p ω ∂P := by
    rw [integral_add (f := fun ω => a0 + a1 * p ω) ((integrable_const _).add (hpi.const_mul _))
      hui, integral_add (f := fun _ => a0) (integrable_const _) (hpi.const_mul _),
      integral_const_mul, hu0]
    simp
  rw [hE, eq_3_1_6 hp hu]
  field_simp
  ring

/-- Hayashi, (3.1.10a)–(3.1.11), p. 191, and **Review Question 3.1.4** (p. 193): with the
observable supply shifter, `pᵢ = c + (β₂xᵢ + ζᵢ − uᵢ)/(α₁ − β₁)`; if `Cov(xᵢ, ζᵢ) = Cov(xᵢ, uᵢ) = 0`
then `Cov(xᵢ, pᵢ) = β₂Var(xᵢ)/(α₁ − β₁)`, `Cov(xᵢ, qᵢ) = α₁Cov(xᵢ, pᵢ)` and, when
`Cov(xᵢ, pᵢ) ≠ 0`, `α₁ = Cov(xᵢ, qᵢ)/Cov(xᵢ, pᵢ)` (3.1.11) — without assuming
`Cov(uᵢ, ζᵢ) = 0`. -/
theorem eq_3_1_11 {x u ζ : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P) (hζ : MemLp ζ 2 P)
    (hxζ : cov[x, ζ; P] = 0) (hxu : cov[x, u; P] = 0) (c a0 a1 b1 b2 : ℝ) (p : Ω → ℝ)
    (hpdef : p = fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω)) :
    cov[x, p; P] = b2 * Var[x; P] / (a1 - b1) ∧
      cov[x, fun ω => a0 + a1 * p ω + u ω; P] = a1 * cov[x, p; P] ∧
      (cov[x, p; P] ≠ 0 → a1 = cov[x, fun ω => a0 + a1 * p ω + u ω; P] / cov[x, p; P]) := by
  have hX : MemLp (fun ω => b2 * x ω + ζ ω) 2 P := (hx.const_mul b2).add hζ
  have hp : MemLp p 2 P := by
    have h1 : MemLp (fun ω => (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω)) 2 P :=
      (hX.sub hu).const_mul _
    have h2 := (memLp_const (μ := P) (p := 2) c).add h1
    rw [hpdef]
    exact h2
  have hxp : cov[x, p; P] = b2 * Var[x; P] / (a1 - b1) := by
    rw [covariance_comm, hpdef, endog_cov_lin hX hu hx]
    have e1 : cov[fun ω => b2 * x ω + ζ ω, x; P] = b2 * Var[x; P] := by
      rw [show (fun ω => b2 * x ω + ζ ω) = (fun ω => b2 * x ω) + ζ from rfl,
        covariance_add_left (hx.const_mul b2) hζ hx, covariance_const_mul_left,
        covariance_self hx.aemeasurable, covariance_comm, hxζ, add_zero]
    rw [e1, covariance_comm, hxu]
    ring
  have hxq : cov[x, fun ω => a0 + a1 * p ω + u ω; P] = a1 * cov[x, p; P] := by
    have hi : Integrable (fun ω => a1 * p ω + u ω) P :=
      ((hp.const_mul a1).add hu).integrable one_le_two
    have e : (fun ω => a0 + a1 * p ω + u ω) = fun ω => a0 + (a1 * p ω + u ω) := by
      funext ω; ring
    rw [e, covariance_const_add_right (Y := fun ω => a1 * p ω + u ω) hi,
      show (fun ω => a1 * p ω + u ω) = (fun ω => a1 * p ω) + u from rfl,
      covariance_add_right hx (hp.const_mul a1) hu, covariance_const_mul_right, hxu, add_zero]
  refine ⟨hxp, hxq, fun hne => ?_⟩
  rw [hxq]
  field_simp

/-- Hayashi, (3.2.1)–(3.2.2), p. 194 (Haavelmo): with `Yᵢ = α₀/(1 − α₁) + (Iᵢ + uᵢ)/(1 − α₁)` and
`Cov(Iᵢ, uᵢ) = 0`, `Cov(Yᵢ, uᵢ) = Var(uᵢ)/(1 − α₁)`, `Cov(Iᵢ, Yᵢ) = Var(Iᵢ)/(1 − α₁)`, and the OLS
bias of the MPC is `Cov(Yᵢ, uᵢ)/Var(Yᵢ) = (1 − α₁)/(1 + Var(Iᵢ)/Var(uᵢ))`. -/
theorem eq_3_2_2 {I u : Ω → ℝ} (hI : MemLp I 2 P) (hu : MemLp u 2 P) (hIu : cov[I, u; P] = 0)
    {a0 a1 : ℝ} (ha : a1 ≠ 1) (Y : Ω → ℝ)
    (hYdef : Y = fun ω => a0 / (1 - a1) + (1 - a1)⁻¹ * (I ω + u ω)) (hVu : Var[u; P] ≠ 0)
    (hVIu : Var[I; P] + Var[u; P] ≠ 0) :
    cov[Y, u; P] = Var[u; P] / (1 - a1) ∧ cov[I, Y; P] = Var[I; P] / (1 - a1) ∧
      cov[Y, u; P] / Var[Y; P] = (1 - a1) / (1 + Var[I; P] / Var[u; P]) := by
  have h1 : (1 : ℝ) - a1 ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hY : MemLp Y 2 P := by
    have h2 : MemLp (fun ω => (1 - a1)⁻¹ * (I ω + u ω)) 2 P := (hI.add hu).const_mul _
    have h3 := (memLp_const (μ := P) (p := 2) (a0 / (1 - a1))).add h2
    rw [hYdef]
    exact h3
  have hYu : cov[Y, u; P] = Var[u; P] / (1 - a1) := by
    rw [hYdef, endog_cov_lin' hI hu hu, hIu, covariance_self hu.aemeasurable]
    field_simp
    ring
  have hIY : cov[I, Y; P] = Var[I; P] / (1 - a1) := by
    rw [covariance_comm, hYdef, endog_cov_lin' hI hu hI, covariance_comm u, hIu,
      covariance_self hI.aemeasurable]
    field_simp
    ring
  have hVY : Var[Y; P] = (Var[I; P] + Var[u; P]) / (1 - a1) ^ 2 := by
    rw [← covariance_self hY.aemeasurable]
    conv_lhs => arg 1; rw [hYdef]
    rw [endog_cov_lin' hI hu hY, hIY, covariance_comm u, hYu]
    field_simp
  refine ⟨hYu, hIY, ?_⟩
  have hVIu' : Var[u; P] + Var[I; P] ≠ 0 := by rwa [add_comm]
  rw [hYu, hVY, div_div_eq_mul_div, eq_div_iff (by
    rw [one_add_div hVu]; exact div_ne_zero hVIu' hVu), one_add_div hVu]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- Hayashi, (3.2.4)–(3.2.8), p. 195 (Friedman's permanent income hypothesis): with
`Cᵢ = kYᵢ* + cᵢ`, `Yᵢ = Yᵢ* + yᵢ`, `uᵢ = cᵢ − kyᵢ` and `E(Yᵢ*yᵢ) = E(Yᵢ*cᵢ) = E(cᵢyᵢ) = 0`,
`E(Yᵢuᵢ) = −kE(yᵢ²)` (measured income is endogenous), and the OLS slope (without intercept)
converges to `E(CᵢYᵢ)/E(Yᵢ²) = kE(Yᵢ*²)/(E(Yᵢ*²) + E(yᵢ²))`, which is `< k` when `k > 0` and
`E(yᵢ²) > 0`. -/
theorem eq_3_2_8 {Ys ys cs : Ω → ℝ} (hYs : MemLp Ys 2 P) (hys : MemLp ys 2 P) (hcs : MemLp cs 2 P)
    (h1 : ∫ ω, Ys ω * ys ω ∂P = 0) (h2 : ∫ ω, Ys ω * cs ω ∂P = 0)
    (h3 : ∫ ω, cs ω * ys ω ∂P = 0) (k : ℝ) :
    ∫ ω, (Ys ω + ys ω) * (cs ω - k * ys ω) ∂P = -k * ∫ ω, ys ω ^ 2 ∂P ∧
      ∫ ω, (k * Ys ω + cs ω) * (Ys ω + ys ω) ∂P = k * ∫ ω, Ys ω ^ 2 ∂P ∧
      ∫ ω, (Ys ω + ys ω) ^ 2 ∂P = ∫ ω, Ys ω ^ 2 ∂P + ∫ ω, ys ω ^ 2 ∂P ∧
      (0 < k → 0 < ∫ ω, ys ω ^ 2 ∂P →
        k * (∫ ω, Ys ω ^ 2 ∂P) / (∫ ω, Ys ω ^ 2 ∂P + ∫ ω, ys ω ^ 2 ∂P) < k) := by
  have i11 : Integrable (fun ω => Ys ω * Ys ω) P := hYs.integrable_mul hYs
  have i12 : Integrable (fun ω => Ys ω * ys ω) P := hYs.integrable_mul hys
  have i13 : Integrable (fun ω => Ys ω * cs ω) P := hYs.integrable_mul hcs
  have i22 : Integrable (fun ω => ys ω * ys ω) P := hys.integrable_mul hys
  have i32 : Integrable (fun ω => cs ω * ys ω) P := hcs.integrable_mul hys
  have k12 : Integrable (fun ω => k * (Ys ω * ys ω)) P := i12.const_mul k
  have k22 : Integrable (fun ω => k * (ys ω * ys ω)) P := i22.const_mul k
  have k11 : Integrable (fun ω => k * (Ys ω * Ys ω)) P := i11.const_mul k
  have t12 : Integrable (fun ω => 2 * (Ys ω * ys ω)) P := i12.const_mul 2
  have hsq : ∀ f : Ω → ℝ, (fun ω => f ω ^ 2) = fun ω => f ω * f ω := fun f => by
    funext ω; ring
  have hEY2 : 0 ≤ ∫ ω, Ys ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine ⟨?_, ?_, ?_, fun hk hy => ?_⟩
  · have e : (fun ω => (Ys ω + ys ω) * (cs ω - k * ys ω)) = fun ω =>
        Ys ω * cs ω - k * (Ys ω * ys ω) + cs ω * ys ω - k * (ys ω * ys ω) := by
      funext ω; ring
    have j1 : Integrable (fun ω => Ys ω * cs ω - k * (Ys ω * ys ω)) P := i13.sub k12
    have j2 : Integrable (fun ω => Ys ω * cs ω - k * (Ys ω * ys ω) + cs ω * ys ω) P :=
      j1.add i32
    rw [e, integral_sub j2 k22, integral_add j1 i32, integral_sub i13 k12,
      integral_const_mul, integral_const_mul, h1, h2, h3, hsq ys]
    ring
  · have e : (fun ω => (k * Ys ω + cs ω) * (Ys ω + ys ω)) = fun ω =>
        k * (Ys ω * Ys ω) + k * (Ys ω * ys ω) + Ys ω * cs ω + cs ω * ys ω := by
      funext ω; ring
    have j1 : Integrable (fun ω => k * (Ys ω * Ys ω) + k * (Ys ω * ys ω)) P := k11.add k12
    have j2 : Integrable (fun ω => k * (Ys ω * Ys ω) + k * (Ys ω * ys ω) + Ys ω * cs ω) P :=
      j1.add i13
    rw [e, integral_add j2 i32, integral_add j1 i13, integral_add k11 k12, integral_const_mul,
      integral_const_mul, h1, h2, h3, hsq Ys]
    ring
  · have e : (fun ω => (Ys ω + ys ω) ^ 2) = fun ω =>
        Ys ω * Ys ω + 2 * (Ys ω * ys ω) + ys ω * ys ω := by
      funext ω; ring
    have j1 : Integrable (fun ω => Ys ω * Ys ω + 2 * (Ys ω * ys ω)) P := i11.add t12
    rw [e, integral_add j1 i22, integral_add i11 t12, integral_const_mul, h1, hsq Ys, hsq ys]
    ring
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

omit [IsProbabilityMeasure P] in
/-- Hayashi, (3.2.9)–(3.2.10), pp. 195–196: if `E(xᵢuᵢ) = 0` and `E(xᵢYᵢ) ≠ 0`, then
`k = E(xᵢCᵢ)/E(xᵢYᵢ)` (with `xᵢ = 1`: `k = E(Cᵢ)/E(Yᵢ)`, Friedman's estimator). -/
theorem eq_3_2_9 {x Y u : Ω → ℝ} (hxY : Integrable (fun ω => x ω * Y ω) P)
    (hxu : Integrable (fun ω => x ω * u ω) P) (h0 : ∫ ω, x ω * u ω ∂P = 0) (k : ℝ)
    (hne : ∫ ω, x ω * Y ω ∂P ≠ 0) :
    k = (∫ ω, x ω * (k * Y ω + u ω) ∂P) / ∫ ω, x ω * Y ω ∂P := by
  have e : (fun ω => x ω * (k * Y ω + u ω)) = fun ω => k * (x ω * Y ω) + x ω * u ω := by
    funext ω; ring
  have j : Integrable (fun ω => k * (x ω * Y ω)) P := hxY.const_mul k
  rw [e, integral_add j hxu, integral_const_mul, h0, add_zero]
  field_simp

/-- Hayashi, **Review Question 3.2.1** (p. 197): in the regression of `Cᵢ` on a constant and
`Yᵢ`, the slope converges to `Cov(Cᵢ, Yᵢ)/Var(Yᵢ) = kVar(Yᵢ*)/(Var(Yᵢ*) + Var(yᵢ))` (with
`E(yᵢ) = E(cᵢ) = 0` and the orthogonality conditions (3.2.5)–(3.2.6)). -/
theorem review_3_2_1 {Ys ys cs : Ω → ℝ} (hYs : MemLp Ys 2 P) (hys : MemLp ys 2 P)
    (hcs : MemLp cs 2 P) (hy0 : ∫ ω, ys ω ∂P = 0) (hc0 : ∫ ω, cs ω ∂P = 0)
    (h1 : ∫ ω, Ys ω * ys ω ∂P = 0) (h2 : ∫ ω, cs ω * Ys ω ∂P = 0)
    (h3 : ∫ ω, cs ω * ys ω ∂P = 0) (k : ℝ) :
    cov[fun ω => k * Ys ω + cs ω, fun ω => Ys ω + ys ω; P] /
        Var[fun ω => Ys ω + ys ω; P] = k * Var[Ys; P] / (Var[Ys; P] + Var[ys; P]) := by
  have c1 : cov[Ys, ys; P] = 0 := by
    rw [covariance_eq_sub hYs hys]; simp [h1, hy0]
  have c2 : cov[cs, Ys; P] = 0 := by
    rw [covariance_eq_sub hcs hYs]; simp [h2, hc0]
  have c3 : cov[cs, ys; P] = 0 := by
    rw [covariance_eq_sub hcs hys]; simp [h3, hc0]
  have hS : MemLp (fun ω => Ys ω + ys ω) 2 P := hYs.add hys
  have hnum : cov[fun ω => k * Ys ω + cs ω, fun ω => Ys ω + ys ω; P] = k * Var[Ys; P] := by
    rw [show (fun ω => k * Ys ω + cs ω) = (fun ω => k * Ys ω) + cs from rfl,
      covariance_add_left (hYs.const_mul k) hcs hS, covariance_const_mul_left,
      show (fun ω => Ys ω + ys ω) = Ys + ys from rfl, covariance_add_right hYs hYs hys,
      covariance_add_right hcs hYs hys, c1, c2, c3, covariance_self hYs.aemeasurable]
    ring
  have hden : Var[fun ω => Ys ω + ys ω; P] = Var[Ys; P] + Var[ys; P] := by
    rw [← covariance_self hS.aemeasurable,
      show (fun ω => Ys ω + ys ω) = Ys + ys from rfl, covariance_add_left hYs hys (hYs.add hys),
      covariance_add_right hYs hYs hys, covariance_add_right hys hYs hys, covariance_comm ys,
      c1, covariance_self hYs.aemeasurable, covariance_self hys.aemeasurable]
    ring
  rw [hnum, hden]

/-- Hayashi, (3.2.12), p. 197: for `0 < φ₁ < 1` and positive prices, efficiency and `B`, the
labour input `Lᵢ = (w/p)^{1/(φ₁−1)}(AᵢBφ₁)^{1/(1−φ₁)}` satisfies the first-order condition
`p·Aᵢφ₁Lᵢ^{φ₁−1}B = w` of expected-profit maximisation. -/
theorem eq_3_2_12 {p w A B φ : ℝ} (hp : 0 < p) (hw : 0 < w) (hA : 0 < A) (hB : 0 < B)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    p * A * φ * ((w / p) ^ (1 / (φ - 1)) * (A * B * φ) ^ (1 / (1 - φ))) ^ (φ - 1) * B = w := by
  have hφ : φ - 1 ≠ 0 := by linarith
  have hφ' : 1 - φ ≠ 0 := by linarith
  have hABφ : 0 < A * B * φ := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hABφ.le]
  have e1 : 1 / (φ - 1) * (φ - 1) = 1 := by field_simp
  have e2 : 1 / (1 - φ) * (φ - 1) = -1 := by field_simp; ring
  rw [e1, e2, Real.rpow_one, Real.rpow_neg_one]
  field_simp

/-- Hayashi, (3.2.13)–(3.2.14), p. 197: with `Aᵢ = exp(φ₀ + uᵢ)`, the log labour demand is
`log Lᵢ = β₀ + uᵢ/(1 − φ₁)`, `β₀ = [log(w/p) − φ₀ − log(φ₁B)]/(φ₁ − 1)`. -/
theorem eq_3_2_14 {p w B φ φ0 u : ℝ} (hp : 0 < p) (hw : 0 < w) (hB : 0 < B) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) :
    Real.log ((w / p) ^ (1 / (φ - 1)) * (Real.exp (φ0 + u) * B * φ) ^ (1 / (1 - φ))) =
      (Real.log (w / p) - φ0 - Real.log (φ * B)) / (φ - 1) + u / (1 - φ) := by
  have hφ : φ - 1 ≠ 0 := by linarith
  have hφ' : 1 - φ ≠ 0 := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) hφ0.ne',
    Real.log_mul (by positivity) hB.ne', Real.log_exp, Real.log_mul hφ0.ne' hB.ne']
  field_simp
  ring

/-- Hayashi, **Review Question 3.2.2** (p. 197): if `log Qᵢ = φ₀ + φ₁log Lᵢ + vᵢ + uᵢ` and
`log Lᵢ = β₀ + uᵢ/(1 − φ₁)` (3.2.14), with `Cov(log Lᵢ, vᵢ) = 0`, then the OLS slope of `log Qᵢ`
on `log Lᵢ` converges to `Cov(log Lᵢ, log Qᵢ)/Var(log Lᵢ) = 1`. -/
theorem review_3_2_2 {lQ lL u v : Ω → ℝ} (hlL : MemLp lL 2 P) (hv : MemLp v 2 P)
    {φ0 φ1 β0 : ℝ} (hφ : φ1 ≠ 1) (hQ : ∀ ω, lQ ω = φ0 + φ1 * lL ω + v ω + u ω)
    (hL : ∀ ω, lL ω = β0 + u ω / (1 - φ1)) (hcov : cov[lL, v; P] = 0)
    (hV : Var[lL; P] ≠ 0) : cov[lL, lQ; P] / Var[lL; P] = 1 := by
  have h1 : (1 : ℝ) - φ1 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  have e : lQ = fun ω => (φ0 - (1 - φ1) * β0) + 1 * lL ω + v ω := by
    funext ω
    have hu : u ω = (1 - φ1) * (lL ω - β0) := by rw [hL ω]; field_simp; ring
    rw [hQ ω, hu]
    ring
  rw [e, endog_cov_lin2 hlL hv, hcov, add_zero, one_mul, div_self hV]

/-- Hayashi, **Review Question 3.2.3** (pp. 197–198): if the firm also observes `vᵢ`, the labour
demand becomes `log Lᵢ = β₀' + (uᵢ + vᵢ)/(1 − φ₁)` and then `log Qᵢ` is an exact linear function
of `log Lᵢ`: `log Qᵢ = [φ₀ − (1 − φ₁)β₀'] + log Lᵢ` (they are perfectly correlated). -/
theorem review_3_2_3 {φ0 φ1 β0 lL u v : ℝ} (hφ : φ1 ≠ 1)
    (hL : lL = β0 + (u + v) / (1 - φ1)) :
    φ0 + φ1 * lL + (v + u) = (φ0 - (1 - φ1) * β0) + lL := by
  have h1 : (1 : ℝ) - φ1 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  rw [hL]
  field_simp
  ring

/-- Hayashi, **Review Question 3.1.4** (p. 193): in the model (3.1.2a)–(3.1.2b′) with
`Cov(xᵢ, uᵢ) = Cov(xᵢ, ζᵢ) = Cov(uᵢ, ζᵢ) = 0`, price is endogenous in both equations:
`Cov(pᵢ, uᵢ) = −Var(uᵢ)/(α₁ − β₁)` and `Cov(pᵢ, ζᵢ) = Var(ζᵢ)/(α₁ − β₁)` (nonzero when the
variances are); the IV identity (3.1.11) does not need `Cov(uᵢ, ζᵢ) = 0` (`eq_3_1_11`). -/
theorem review_3_1_4 {x u ζ : Ω → ℝ} (hx : MemLp x 2 P) (hu : MemLp u 2 P) (hζ : MemLp ζ 2 P)
    (hxζ : cov[x, ζ; P] = 0) (hxu : cov[x, u; P] = 0) (huζ : cov[u, ζ; P] = 0)
    (c a1 b1 b2 : ℝ) :
    cov[fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω), u; P] = -Var[u; P] / (a1 - b1) ∧
      cov[fun ω => c + (a1 - b1)⁻¹ * ((b2 * x ω + ζ ω) - u ω), ζ; P] =
        Var[ζ; P] / (a1 - b1) := by
  have hX : MemLp (fun ω => b2 * x ω + ζ ω) 2 P := (hx.const_mul b2).add hζ
  have e : ∀ {Z : Ω → ℝ}, MemLp Z 2 P → cov[fun ω => b2 * x ω + ζ ω, Z; P] =
      b2 * cov[x, Z; P] + cov[ζ, Z; P] := fun {Z} hZ => by
    rw [show (fun ω => b2 * x ω + ζ ω) = (fun ω => b2 * x ω) + ζ from rfl,
      covariance_add_left (hx.const_mul b2) hζ hZ, covariance_const_mul_left]
  rw [endog_cov_lin hX hu hu, endog_cov_lin hX hu hζ, e hu, e hζ, hxu, hxζ, covariance_comm ζ u,
    huζ, covariance_self hu.aemeasurable, covariance_self hζ.aemeasurable]
  constructor <;> ring

/-- Hayashi, (3.9.2)–(3.9.3), p. 238 (omitted variable bias): if the projection coefficients
of `LWᵢ = α + βSᵢ + δ'hᵢ + γAᵢ + εᵢ` on the included regressors (variance matrix `V`,
nonsingular) are computed with `Cov(regressors, εᵢ) = 0`, they equal the structural ones plus
`γθ`, `θ = V⁻¹Cov(regressors, Aᵢ)` (the projection of `Aᵢ`): `plim β̂_OLS = β + γθ_S`. -/
theorem eq_3_9_3 {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℝ} (hV : V.det ≠ 0)
    (b cA : m → ℝ) (γ : ℝ) : V⁻¹ *ᵥ (V *ᵥ b + γ • cA) = b + γ • (V⁻¹ *ᵥ cA) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV),
    Matrix.one_mulVec, Matrix.mulVec_smul]

/-- Hayashi, (3.9.6)–(3.9.7), pp. 241–242 (errors in variables): with
`Cov(regressors, ηᵢ) = Var(ηᵢ)e` (`e` the indicator of `IQᵢ`), the projection coefficients of the
measurement error are `Var(ηᵢ)·a`, `a = V⁻¹e` (the `IQ` column of `V⁻¹`), so the OLS limits are
`β − γVar(ηᵢ)a_S` and `γ − γVar(ηᵢ)a_IQ` (3.9.7); `a_IQ` is a diagonal element of the inverse of a
positive definite variance matrix, hence positive: the ability coefficient is biased downward
(when `γ > 0`, `Var(ηᵢ) > 0`). -/
theorem eq_3_9_7 {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℝ} (hV : V.PosDef)
    (b : m → ℝ) (γ s2 : ℝ) (j : m) :
    V⁻¹ *ᵥ (V *ᵥ b - γ • (s2 • Pi.single j 1)) = b - (γ * s2) • (V⁻¹ *ᵥ Pi.single j 1) ∧
      0 < (V⁻¹ *ᵥ Pi.single j 1) j := by
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVu,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  · rw [Matrix.mulVec_single_one]
    exact hV.inv.diag_pos

omit [IsProbabilityMeasure P] in
/-- Hayashi, **Review Question 3.9.2** (p. 243): if `IQᵢ = φ + πAᵢ + ηᵢ` (`π ≠ 0`) instead of
(3.9.3), substituting gives `LWᵢ = (α − γφ/π) + βSᵢ + (γ/π)IQᵢ + δ'hᵢ + (εᵢ − (γ/π)ηᵢ)`, and the
new error is orthogonal to every instrument orthogonal to `εᵢ` and `ηᵢ`, so 2SLS of `β` is still
consistent (Proposition 3.9(a)). -/
theorem review_3_9_2 {α β γ φ π S A IQ hδ ε η : ℝ} (hπ : π ≠ 0) (hIQ : IQ = φ + π * A + η) :
    α + β * S + γ * A + hδ + ε = (α - γ * φ / π) + β * S + (γ / π) * IQ + hδ + (ε - (γ / π) * η)
      ∧ ∀ {x e n : Ω → ℝ}, Integrable (fun ω => x ω * e ω) P →
        Integrable (fun ω => x ω * n ω) P → ∫ ω, x ω * e ω ∂P = 0 →
        ∫ ω, x ω * n ω ∂P = 0 → ∫ ω, x ω * (e ω - (γ / π) * n ω) ∂P = 0 := by
  refine ⟨by rw [hIQ]; field_simp; ring, fun {x e n} he hn h1 h2 => ?_⟩
  have e1 : (fun ω => x ω * (e ω - (γ / π) * n ω)) =
      fun ω => x ω * e ω - (γ / π) * (x ω * n ω) := by funext ω; ring
  have j : Integrable (fun ω => (γ / π) * (x ω * n ω)) P := hn.const_mul _
  rw [e1, integral_sub he j, integral_const_mul, h1, h2]
  ring

end Hayashi.SingleEquationGMM
