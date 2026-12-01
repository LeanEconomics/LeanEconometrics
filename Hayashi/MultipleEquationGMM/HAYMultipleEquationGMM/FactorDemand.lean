/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.Beautify
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Application: interrelated factor demands (the translog cost function)

Hayashi, *Econometrics* (2000), §4.7, pp. 296–306, with Review Questions 4.7.1–4.7.4.

The translog cost function (4.7.1) is written in the logs `u = (log pⱼ)ⱼ` of the factor prices
(any finite set `J` of inputs) and `q = log Q` (`translog`).

* Footnote 9: the quadratic form only depends on the symmetric part (`footnote_9`).
* (4.7.3): the elasticity of cost with respect to output (`eq_4_7_3`).
* (4.7.5): the log derivative `∂log C/∂log pⱼ = (pⱼ/C)∂C/∂pⱼ` (`eq_4_7_5`); (4.7.6) and **Review
  Question 4.7.1**: `∂log C/∂log pⱼ = αⱼ + Σₖ γⱼₖlog pₖ + γⱼQ log Q` under symmetry (4.7.2), and
  `(γⱼₖ + γₖⱼ)/2` without it (`eq_4_7_6`, `review_4_7_1`).
* (4.7.8)–(4.7.9): the cost function's first and second partial derivatives in the prices and
  the substitution elasticities (`translog_dC`, `translog_d2C_ne`, `translog_d2C_eq`,
  `eq_4_7_9`), unity for the Cobb–Douglas case (`eq_4_7_9_cobbDouglas`).
* Footnotes 11–12: concavity (`footnote_11`, `footnote_12`, `footnote_12_eta`).
* Homogeneity (4.7.10) and **Review Question 4.7.2** (`review_4_7_2`, for `λ > 0`).
* (4.7.11)–(4.7.15): the restrictions, **Review Question 4.7.3** (`review_4_7_3`), the seven
  free parameters and `γ₃₃ = γ₁₁ + 2γ₁₂ + γ₂₂` (`factor_seven_free`), homogeneity imposed
  (`eq_4_7_15`), the singularity of `Σ` and `S` (`factor_sigma_singular`).
* (4.7.16)–(4.7.17): the common-coefficient format (`eq_4_7_17`).
* **Review Question 4.7.4** (`review_4_7_4`), with its hint's `y₁ + y₂ + y₃ = 0` corrected to
  `y₁ + y₂ + y₃ = 1` (the shares add up to one); the conclusions hold for any `y₁ + y₂ + y₃` in
  the column space of `X`.
-/

namespace Hayashi.MultipleEquationGMM

open Matrix Filter Topology Econometrics.MatrixAlgebra

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Hayashi, (4.7.1), p. 297: the translog cost function, as a function of the log prices
`u = (log pⱼ)ⱼ` and `q = log Q` (without the error term):
`log C = α₀ + Σⱼ αⱼuⱼ + ½ Σⱼ Σₖ γⱼₖuⱼuₖ + α_Q q + ½ γ_QQ q² + Σⱼ γⱼQ uⱼ q`. -/
noncomputable def translog (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (u : J → ℝ) (q : ℝ) : ℝ :=
  a0 + ∑ j, a j * u j + (1 / 2) * ∑ j, ∑ k, G j k * u j * u k + aQ * q +
    (1 / 2) * gQQ * q ^ 2 + ∑ j, gQ j * u j * q

omit [DecidableEq J] in
/-- Hayashi, footnote 9, p. 297: `x'Ax = x'[(A + A')/2]x`, so the matrix of the quadratic form
can be taken symmetric without loss of generality. -/
theorem footnote_9 (A : Matrix J J ℝ) (x : J → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (A + A.transpose)) *ᵥ x) := by
  have h : x ⬝ᵥ (A.transpose *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

omit [DecidableEq J] in
/-- Hayashi, (4.7.3), p. 297: `∂log C/∂log Q = α_Q + γ_QQ log Q + Σⱼ γⱼQ log pⱼ` (the reciprocal of
the degree of returns to scale). -/
theorem eq_4_7_3 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) :
    HasDerivAt (fun q => translog a0 aQ gQQ a G gQ u q) (aQ + gQQ * q + ∑ j, gQ j * u j) q := by
  unfold translog
  have h1 : HasDerivAt (fun q : ℝ => aQ * q) aQ q := by
    simpa using (hasDerivAt_id q).const_mul aQ
  have h2 : HasDerivAt (fun q : ℝ => 1 / 2 * gQQ * q ^ 2) (gQQ * q) q := by
    have := ((hasDerivAt_id q).mul (hasDerivAt_id q)).const_mul (1 / 2 * gQQ)
    convert this using 1
    · funext t; simp [sq]
    · simp; ring
  have h3 : HasDerivAt (fun q : ℝ => ∑ j, gQ j * u j * q) (∑ j, gQ j * u j) q := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j (q : ℝ) => gQ j * u j * q)
      (A' := fun j => gQ j * u j) fun j _ => by
        simpa using (hasDerivAt_id q).const_mul (gQ j * u j)
    exact this
  have := (((hasDerivAt_const q (a0 + ∑ j, a j * u j +
    (1 / 2) * ∑ j, ∑ k, G j k * u j * u k)).add h1).add h2).add h3
  convert this using 1
  ring

/-- The translog cost function along the `j`-th log price:
`log C(u + teⱼ) = log C(u) + t(αⱼ + Σₖ (γⱼₖ + γₖⱼ)/2·uₖ + γⱼQ q) + t²γⱼⱼ/2`. -/
theorem translog_line (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (j : J) (t : ℝ) :
    translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q = translog a0 aQ gQQ a G gQ u q +
      t * (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) + t ^ 2 * (G j j / 2) := by
  set e : J → ℝ := Pi.single j 1 with he
  have hs : ∀ f : J → ℝ, ∑ i, e i * f i = f j := fun f => by simp [he, Pi.single_apply]
  have e1 : ∑ i, a i * (u + t • e) i = ∑ i, a i * u i + t * a j := by
    have : ∀ i, a i * (u + t • e) i = a i * u i + t * (e i * a i) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have e3 : ∑ i, gQ i * (u + t • e) i * q = ∑ i, gQ i * u i * q + t * (gQ j * q) := by
    have : ∀ i, gQ i * (u + t • e) i * q = gQ i * u i * q + t * (e i * (gQ i * q)) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have e2 : ∑ i, ∑ k, G i k * (u + t • e) i * (u + t • e) k =
      ∑ i, ∑ k, G i k * u i * u k + t * (∑ k, G j k * u k + ∑ i, G i j * u i) +
        t ^ 2 * G j j := by
    have : ∀ i k, G i k * (u + t • e) i * (u + t • e) k = G i k * u i * u k +
        t * (e i * (G i k * u k)) + t * (e k * (G i k * u i)) + t ^ 2 * (e i * (e k * G i k)) :=
      fun i k => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    ring
  have e4 : ∑ k, (G j k + G k j) / 2 * u k =
      (1 / 2) * (∑ k, G j k * u k + ∑ i, G i j * u i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold translog
  rw [e1, e2, e3, e4]
  ring

/-- The derivative of a quadratic `A + tB + t²C`. -/
theorem factor_poly2_deriv (A B C t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => A + t * B + t ^ 2 * C) (B + 2 * t₀ * C) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ => t * B) B t₀ := by
    simpa using (hasDerivAt_id t₀).mul_const B
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * C) (2 * t₀ * C) t₀ := by
    have := ((hasDerivAt_id t₀).mul (hasDerivAt_id t₀)).mul_const C
    convert this using 1
    · funext t; simp [sq]
    · simp only [id_eq]; ring
  have := ((hasDerivAt_const t₀ A).add h1).add h2
  convert this using 1
  ring

/-- Hayashi, **(4.7.6)** and **Review Question 4.7.1** (p. 298, p. 307): the log partial
derivative of the translog cost function is
`∂log C/∂log pⱼ = αⱼ + Σₖ ½(γⱼₖ + γₖⱼ)log pₖ + γⱼQ log Q`;
with the symmetry (4.7.2) it is `αⱼ + Σₖ γⱼₖ log pₖ + γⱼQ log Q` (the symmetry is used exactly
there; without it the coefficient of `log pₖ` is `(γⱼₖ + γₖⱼ)/2`, p. 298). -/
theorem eq_4_7_6 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (j : J) :
    HasDerivAt (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q)
      (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) 0 ∧
    (G.transpose = G →
      a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q = a j + ∑ k, G j k * u k + gQ j * q) := by
  constructor
  · have h := factor_poly2_deriv (translog a0 aQ gQQ a G gQ u q)
      (a j + ∑ k, (G j k + G k j) / 2 * u k + gQ j * q) (G j j / 2) 0
    simp only [mul_zero, zero_mul, add_zero] at h
    have e : (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q) =
        fun t => translog a0 aQ gQQ a G gQ u q + t * (a j + ∑ k, (G j k + G k j) / 2 * u k +
          gQ j * q) + t ^ 2 * (G j j / 2) :=
      funext fun t => translog_line a0 aQ gQQ a G gQ u q j t
    rw [e]
    exact h
  · intro hG
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have : G k j = G j k := congrFun (congrFun hG j) k
    rw [this]
    ring

/-- Hayashi, (4.7.7), p. 298: the right-hand side of the `j`-th cost share equation,
`αⱼ + Σₖ γⱼₖ log pₖ + γⱼQ log Q`. -/
def translogShare (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ) (q : ℝ) (j : J) : ℝ :=
  a j + ∑ k, G j k * u k + gQ j * q

/-- Hayashi, **Review Question 4.7.1** (p. 307): with the symmetry (4.7.2), `∂log C/∂log pⱼ`
equals the share equation (4.7.7). -/
theorem review_4_7_1 (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (u : J → ℝ) (q : ℝ) (j : J) :
    HasDerivAt (fun t : ℝ => translog a0 aQ gQQ a G gQ (u + t • (Pi.single j 1 : J → ℝ)) q)
      (translogShare a G gQ u q j) 0 := by
  obtain ⟨h1, h2⟩ := eq_4_7_6 a0 aQ gQQ a G gQ u q j
  rw [h2 hG] at h1
  exact h1

/-- Hayashi, **(4.7.5)**, p. 298 (the chain rule behind it): if `C` is differentiable at
`p > 0` with `C(p) > 0`, then `∂log C/∂log p = (p/C)·∂C/∂p`. -/
theorem eq_4_7_5 {C : ℝ → ℝ} {c' p : ℝ} (hC : HasDerivAt C c' p) (hp : 0 < p) (hCp : 0 < C p) :
    HasDerivAt (fun v => Real.log (C (Real.exp v))) (p / C p * c') (Real.log p) := by
  have he : HasDerivAt Real.exp p (Real.log p) := by
    simpa [Real.exp_log hp] using Real.hasDerivAt_exp (Real.log p)
  have hC' : HasDerivAt C c' (Real.exp (Real.log p)) := by rwa [Real.exp_log hp]
  have hne : (C ∘ Real.exp) (Real.log p) ≠ 0 := by
    rw [Function.comp_apply, Real.exp_log hp]
    exact hCp.ne'
  have h := (hC'.comp (Real.log p) he).log hne
  convert h using 1
  · rfl
  rw [Function.comp_apply, Real.exp_log hp]
  ring

/-- The translog cost function after changing one log price: `log C(u with uₖ := v)`. -/
theorem translog_update (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (u : J → ℝ) (q : ℝ) (k : J) (v : ℝ) :
    translog a0 aQ gQQ a G gQ (Function.update u k v) q =
      translog a0 aQ gQQ a G gQ u q +
        (v - u k) * (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) +
        (v - u k) ^ 2 * (G k k / 2) := by
  have e : Function.update u k v = u + (v - u k) • (Pi.single k 1 : J → ℝ) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [e, translog_line]

/-- The translog cost function in the levels of the prices, `C(p) = exp(log C(log p))`. -/
noncomputable def translogC (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (p : J → ℝ) (q : ℝ) : ℝ :=
  Real.exp (translog a0 aQ gQQ a G gQ (fun i => Real.log (p i)) q)

/-- Hayashi, (4.7.4)–(4.7.7), p. 298 (Shephard's lemma read backwards): under symmetry, at
positive prices, `∂C/∂pₖ = C·sₖ/pₖ` with `sₖ` the share equation (4.7.7). -/
theorem translog_dC (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) (k : J) (hp : 0 < p k) :
    HasDerivAt (fun t : ℝ => translogC a0 aQ gQQ a G gQ (Function.update p k t) q)
      (translogC a0 aQ gQQ a G gQ p q *
        translogShare a G gQ (fun i => Real.log (p i)) q k / p k) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hu : ∀ t, (fun i => Real.log (Function.update p k t i)) = Function.update u k (Real.log t) :=
    fun t => by
      funext i
      by_cases hi : i = k
      · subst hi; simp [u]
      · simp [hi, u]
  have hpoly := factor_poly2_deriv (translog a0 aQ gQQ a G gQ u q)
    (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) (G k k / 2) (Real.log (p k) - u k)
  have hlin : HasDerivAt (fun t : ℝ => Real.log t - u k) (p k)⁻¹ (p k) := by
    simpa using (Real.hasDerivAt_log hp.ne').sub_const (u k)
  have hcomp := (hpoly.comp (p k) hlin).exp
  have hsym : a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q = translogShare a G gQ u q k :=
    (eq_4_7_6 a0 aQ gQQ a G gQ u q k).2 hG
  have hfun : (fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q) =
      fun t => Real.exp (translog a0 aQ gQQ a G gQ u q + (Real.log t - u k) *
        (a k + ∑ i, (G k i + G i k) / 2 * u i + gQ k * q) +
          (Real.log t - u k) ^ 2 * (G k k / 2)) := by
    funext t
    rw [translogC, hu, translog_update]
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hcomp using 1
  · rfl
  rw [Function.comp_apply, hz, hsym]
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, translogC]
  ring

omit [Fintype J] in
/-- Changing one coordinate is moving along that coordinate. -/
theorem factor_update_eq (u : J → ℝ) (k : J) (v : ℝ) :
    Function.update u k v = u + (v - u k) • (Pi.single k 1 : J → ℝ) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

/-- The share equation (4.7.7) after changing the `k`-th log price: `sⱼ` moves by `γⱼₖΔuₖ`. -/
theorem translogShare_update (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ) (q : ℝ)
    (j k : J) (v : ℝ) :
    translogShare a G gQ (Function.update u k v) q j =
      translogShare a G gQ u q j + G j k * (v - u k) := by
  rw [factor_update_eq, translogShare, translogShare]
  have : ∀ i, G j i * (u + (v - u k) • (Pi.single k 1 : J → ℝ)) i =
      G j i * u i + (v - u k) * ((Pi.single k 1 : J → ℝ) i * G j i) := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : ∑ i, (Pi.single k 1 : J → ℝ) i * G j i = G j k := by simp [Pi.single_apply]
  rw [hs]
  ring

/-- The first partial derivative `∂C/∂pⱼ = C·sⱼ/pⱼ` (Shephard's lemma, (4.7.4)–(4.7.7)). -/
noncomputable def translogDC (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ)
    (p : J → ℝ) (q : ℝ) (j : J) : ℝ :=
  translogC a0 aQ gQQ a G gQ p q * translogShare a G gQ (fun i => Real.log (p i)) q j / p j

omit [Fintype J] in
/-- The logs of updated prices are the updated logs. -/
theorem factor_log_update (p : J → ℝ) (k : J) (t : ℝ) :
    (fun i => Real.log (Function.update p k t i)) =
      Function.update (fun i => Real.log (p i)) k (Real.log t) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

/-- Hayashi, (4.7.8)–(4.7.9), the "routine calculus", cross partials: for `j ≠ k`, under symmetry
and at positive prices, `∂²C/∂pⱼ∂pₖ = C(sⱼsₖ + γⱼₖ)/(pⱼpₖ)`. -/
theorem translog_d2C_ne (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) {j k : J} (hjk : j ≠ k) (hp : 0 < p k) :
    HasDerivAt (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q j)
      (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q j *
        translogShare a G gQ (fun i => Real.log (p i)) q k + G j k) / (p j * p k)) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hC := translog_dC a0 aQ gQQ a hG gQ p q k hp
  have hS : HasDerivAt (fun t => translogShare a G gQ u q j + G j k * (Real.log t - u k))
      (G j k * (p k)⁻¹) (p k) := by
    have := ((Real.hasDerivAt_log hp.ne').sub_const (u k)).const_mul (G j k)
    exact this.const_add _
  have hprod := (hC.mul hS).mul_const (p j)⁻¹
  have hfun : (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q j) =
      fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q *
        (translogShare a G gQ u q j + G j k * (Real.log t - u k)) * (p j)⁻¹ := by
    funext t
    rw [translogDC, factor_log_update, translogShare_update, Function.update_of_ne hjk]
    ring
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hprod using 1
  simp only [Function.update_eq_self, hz, mul_zero, add_zero]
  rw [show u = fun i => Real.log (p i) from rfl]
  field_simp

/-- Hayashi, (4.7.8)–(4.7.9), own second partial: under symmetry, at positive prices,
`∂²C/∂pₖ² = C(sₖ² + γₖₖ − sₖ)/pₖ²`. -/
theorem translog_d2C_eq (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) (p : J → ℝ) (q : ℝ) (k : J) (hp : 0 < p k) :
    HasDerivAt (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q k)
      (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q k ^ 2 +
        G k k - translogShare a G gQ (fun i => Real.log (p i)) q k) / p k ^ 2) (p k) := by
  set u : J → ℝ := fun i => Real.log (p i)
  have hC := translog_dC a0 aQ gQQ a hG gQ p q k hp
  have hS : HasDerivAt (fun t => translogShare a G gQ u q k + G k k * (Real.log t - u k))
      (G k k * (p k)⁻¹) (p k) := by
    have := ((Real.hasDerivAt_log hp.ne').sub_const (u k)).const_mul (G k k)
    exact this.const_add _
  have hprod := (hC.mul hS).mul (hasDerivAt_inv hp.ne')
  have hfun : (fun t => translogDC a0 aQ gQQ a G gQ (Function.update p k t) q k) =
      fun t => translogC a0 aQ gQQ a G gQ (Function.update p k t) q *
        (translogShare a G gQ u q k + G k k * (Real.log t - u k)) * t⁻¹ := by
    funext t
    rw [translogDC, factor_log_update, translogShare_update, Function.update_self]
    ring
  rw [hfun]
  have hz : Real.log (p k) - u k = 0 := sub_self _
  convert hprod using 1
  simp only [Pi.mul_apply, Function.update_eq_self, hz, mul_zero, add_zero]
  rw [show u = fun i => Real.log (p i) from rfl]
  field_simp
  ring

/-- Hayashi, (4.7.9), p. 299, the substitution elasticities `ηⱼₖ`. -/
noncomputable def translogEta (G : Matrix J J ℝ) (s : J → ℝ) (j k : J) : ℝ :=
  if j = k then (G j j + s j ^ 2 - s j) / s j ^ 2 else (G j k + s j * s k) / (s j * s k)

/-- Hayashi, **(4.7.8)–(4.7.9)**, p. 299: with `C`, the first partials `Cⱼ = Csⱼ/pⱼ`
(`translog_dC`) and the second partials (`translog_d2C_ne`, `translog_d2C_eq`), the Hicks–Allen
elasticities `ηⱼₖ = C·Cⱼₖ/(CⱼCₖ)` are `(γⱼₖ + sⱼsₖ)/(sⱼsₖ)` for `j ≠ k` and
`(γⱼⱼ + sⱼ² − sⱼ)/sⱼ²` for `j = k` (nonzero shares, positive prices). -/
theorem eq_4_7_9 (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (p : J → ℝ)
    (q : ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∀ i, translogShare a G gQ (fun i => Real.log (p i)) q i ≠ 0) (j k : J) :
    (j ≠ k → translogC a0 aQ gQQ a G gQ p q *
        (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q j *
          translogShare a G gQ (fun i => Real.log (p i)) q k + G j k) / (p j * p k)) /
        (translogDC a0 aQ gQQ a G gQ p q j * translogDC a0 aQ gQQ a G gQ p q k) =
      translogEta G (translogShare a G gQ (fun i => Real.log (p i)) q) j k) ∧
    (translogC a0 aQ gQQ a G gQ p q *
        (translogC a0 aQ gQQ a G gQ p q * (translogShare a G gQ (fun i => Real.log (p i)) q k ^ 2 +
          G k k - translogShare a G gQ (fun i => Real.log (p i)) q k) / p k ^ 2) /
        (translogDC a0 aQ gQQ a G gQ p q k * translogDC a0 aQ gQQ a G gQ p q k) =
      translogEta G (translogShare a G gQ (fun i => Real.log (p i)) q) k k) := by
  have hC : translogC a0 aQ gQQ a G gQ p q ≠ 0 := (Real.exp_pos _).ne'
  have hpj := (hp j).ne'
  have hpk := (hp k).ne'
  have hsj := hs j
  have hsk := hs k
  refine ⟨fun hjk => ?_, ?_⟩
  · rw [translogEta, translogDC, translogDC]
    simp only [hjk, ↓reduceIte]
    field_simp
    ring
  · rw [translogEta, translogDC]
    simp only [↓reduceIte]
    field_simp
    ring

omit [Fintype J] in
/-- Hayashi, p. 299: for the log-linear (Cobb–Douglas) cost function (`γⱼₖ = 0`), the
substitution elasticities between different inputs are unity. -/
theorem eq_4_7_9_cobbDouglas (s : J → ℝ) (hs : ∀ i, s i ≠ 0) {j k : J} (hjk : j ≠ k) :
    translogEta (0 : Matrix J J ℝ) s j k = 1 := by
  rw [translogEta]
  simp only [hjk, ↓reduceIte, Matrix.zero_apply, zero_add]
  exact div_self (mul_ne_zero (hs j) (hs k))

/-! ### Concavity: footnotes 11 and 12 -/

/-- Hayashi, footnote 11, p. 299: with `V` the diagonal matrix of the (positive) `∂C/∂pⱼ`,
`(ηⱼₖ) = C·V⁻¹HV⁻¹`, and `V⁻¹HV⁻¹` is negative semidefinite if and only if `H` is. -/
theorem footnote_11 (H : Matrix J J ℝ) (v : J → ℝ) (hv : ∀ j, v j ≠ 0) :
    (-H).PosSemidef ↔
      (-(diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹))).PosSemidef := by
  have key : ∀ (w : J → ℝ) (M : Matrix J J ℝ), (-M).PosSemidef →
      (-(diagonal w * M * diagonal w)).PosSemidef := fun w M hM => by
    have := hM.conjTranspose_mul_mul_same (diagonal w)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
      Matrix.mul_neg, Matrix.neg_mul] using this
  constructor
  · exact key _ H
  · intro h
    have := key v _ h
    have e : diagonal v * (diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹)) *
        diagonal v = H := by
      have h1 : diagonal v * diagonal (fun j => (v j)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        exact mul_inv_cancel₀ (hv j)
      have h2 : diagonal (fun j => (v j)⁻¹) * diagonal v = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        exact inv_mul_cancel₀ (hv j)
      calc diagonal v * (diagonal (fun j => (v j)⁻¹) * H * diagonal (fun j => (v j)⁻¹)) *
            diagonal v
          = (diagonal v * diagonal (fun j => (v j)⁻¹)) * H *
              (diagonal (fun j => (v j)⁻¹) * diagonal v) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [e] at this
    exact this

/-- Hayashi, footnote 12, p. 300, the matrix form of (4.7.9): with positive shares,
`(ηⱼₖ) = S⁻¹[(γⱼₖ) + ss' − S]S⁻¹`, `S = diag(s)`. -/
theorem footnote_12_eta (G : Matrix J J ℝ) (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (j k : J) :
    translogEta G s j k = (diagonal (fun i => (s i)⁻¹) * (G + vecMulVec s s - diagonal s) *
      diagonal (fun i => (s i)⁻¹)) j k := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Matrix.diagonal_apply]
  rw [translogEta]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    field_simp [hs j]
  · simp only [hjk, ↓reduceIte, sub_zero]
    field_simp [hs j, hs k]

/-- `ss' − diag(s)` is negative semidefinite for a vector of shares (nonnegative, summing to
one): `x'(diag(s) − ss')x = Σ sⱼ(xⱼ − Σₖ sₖxₖ)² ≥ 0`. -/
theorem factor_shares_nsd (s : J → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∑ j, s j = 1) :
    (diagonal s - vecMulVec s s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [loewner_isHermitian_iff]
    rw [Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  · set m := ∑ k, s k * x k
    have hv : (vecMulVec s s) *ᵥ x = fun j => s j * m := by
      funext j
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e1 : star x ⬝ᵥ ((diagonal s - vecMulVec s s) *ᵥ x) = ∑ j, s j * x j ^ 2 - m ^ 2 := by
      have hd : diagonal s *ᵥ x = fun j => s j * x j := funext fun j => Matrix.mulVec_diagonal s x j
      rw [Matrix.sub_mulVec, hv, hd, star_trivial, dotProduct_sub]
      simp only [dotProduct]
      have h2 : ∑ j, x j * (s j * m) = m * m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      have h3 : ∑ j, x j * (s j * x j) = ∑ j, s j * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h3]
      ring
    have e2 : ∑ j, s j * (x j - m) ^ 2 = ∑ j, s j * x j ^ 2 - m ^ 2 := by
      have : ∀ j, s j * (x j - m) ^ 2 = s j * x j ^ 2 - 2 * m * (s j * x j) + m ^ 2 * s j :=
        fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1]
      ring
    rw [e1, ← e2]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hs0 j) (sq_nonneg _)

/-- Hayashi, footnote 12 and p. 300 (concavity): for `Γ = (γⱼₖ)` (and at least one
input), the matrix `Γ + ss' − S` of footnote 12 is negative semidefinite for every vector of
cost shares `s` (nonnegative, summing to one) if and only if `Γ` is negative semidefinite:
necessity at `s = (1, 0, …, 0)'`, where `ss' − S = 0`; sufficiency because `ss' − S` is
negative semidefinite. -/
theorem footnote_12 [Nonempty J] {Γ : Matrix J J ℝ} :
    (∀ s : J → ℝ, (∀ j, 0 ≤ s j) → ∑ j, s j = 1 →
        (-(Γ + vecMulVec s s - diagonal s)).PosSemidef) ↔ (-Γ).PosSemidef := by
  constructor
  · intro h
    obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
    have h1 := h (Pi.single j₀ 1) (fun j => by by_cases hj : j = j₀ <;> simp [hj]) (by simp)
    have e : vecMulVec (Pi.single j₀ (1 : ℝ)) (Pi.single j₀ 1) = diagonal (Pi.single j₀ 1) := by
      ext a c
      simp only [vecMulVec_apply, diagonal_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rwa [e, add_sub_cancel_right] at h1
  · intro hΓn s hs0 hs1
    have := hΓn.add (factor_shares_nsd s hs0 hs1)
    convert this using 1
    abel

/-! ### Homogeneity (4.7.10) and Review Question 4.7.2 -/

omit [DecidableEq J] in
/-- The translog cost function after scaling all prices by `λ = eᶜ`. -/
theorem translog_shift (a0 aQ gQQ : ℝ) (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q c : ℝ) :
    translog a0 aQ gQQ a G gQ (u + c • (fun _ => (1 : ℝ))) q = translog a0 aQ gQQ a G gQ u q +
      c * ∑ j, a j + c * ∑ j, (∑ k, (G j k + G k j) / 2) * u j +
      c ^ 2 * ((1 / 2) * ∑ j, ∑ k, G j k) + c * q * ∑ j, gQ j := by
  unfold translog
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  have e1 : ∑ j, a j * (u j + c) = ∑ j, a j * u j + c * ∑ j, a j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, gQ j * (u j + c) * q = ∑ j, gQ j * u j * q + c * q * ∑ j, gQ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ k, G j k * (u j + c) * (u k + c) = ∑ j, ∑ k, G j k * u j * u k +
      2 * (c * ∑ j, (∑ k, (G j k + G k j) / 2) * u j) + c ^ 2 * ∑ j, ∑ k, G j k := by
    have h1 : ∀ j k, G j k * (u j + c) * (u k + c) = G j k * u j * u k +
        c * (G j k * u j) + c * (G j k * u k) + c ^ 2 * G j k := fun j k => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ j, ∑ k, G j k * u k = ∑ j, ∑ k, G k j * u j := Finset.sum_comm
    rw [h2]
    have h3 : ∑ j, (∑ k, (G j k + G k j) / 2) * u j =
        (1 / 2) * (∑ j, ∑ k, G j k * u j + ∑ j, ∑ k, G k j * u j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3]
    ring
  rw [e1, e2, e3]
  ring

omit [DecidableEq J] in
/-- Hayashi, **(4.7.10)** and **Review Question 4.7.2** (p. 300, p. 307): with the symmetry
restrictions, the translog cost function is homogeneous of degree one in factor prices,
`log C(λp) = log λ + log C(p)` for all `λ > 0` (`c = log λ` ranges over `ℝ`), if and only if
`α₁ + ⋯ + α_J = 1`, every row of `(γⱼₖ)` sums to zero, and `Σⱼ γⱼQ = 0`. (The book's hint
quantifies over "any scalar `λ ≠ 0`"; the logarithms require `λ > 0`.) -/
theorem review_4_7_2 (a0 aQ gQQ : ℝ) (a : J → ℝ) {G : Matrix J J ℝ} (hG : G.transpose = G)
    (gQ : J → ℝ) :
    (∀ (c : ℝ) (u : J → ℝ) (q : ℝ),
        translog a0 aQ gQQ a G gQ (u + c • (fun _ => (1 : ℝ))) q =
          c + translog a0 aQ gQQ a G gQ u q) ↔
      (∑ j, a j = 1 ∧ (∀ j, ∑ k, G j k = 0) ∧ ∑ j, gQ j = 0) := by
  classical
  have hsym : ∀ j k, G k j = G j k := fun j k => congrFun (congrFun hG j) k
  have hrow : ∀ j, ∑ k, (G j k + G k j) / 2 = ∑ k, G j k := fun j =>
    Finset.sum_congr rfl fun k _ => by rw [hsym]; ring
  simp only [translog_shift, hrow]
  constructor
  · intro h
    have h0 := h 1 0 0
    have h2 := h 2 0 0
    have hq := h 1 0 1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul,
      one_pow] at h0 h2 hq
    have htot : ∑ j, ∑ k, G j k = 0 := by nlinarith
    have ha : ∑ j, a j = 1 := by nlinarith
    refine ⟨ha, fun j => ?_, by nlinarith⟩
    have hj := h 1 (Pi.single j 1) 0
    simp only [mul_zero, add_zero, one_mul, one_pow, ha, htot,
      Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_mul] at hj
    linarith
  · rintro ⟨ha, hrow0, hq⟩ c u q
    simp only [ha, hrow0, zero_mul, Finset.sum_const_zero, hq]
    ring

/-! ### The restrictions (4.7.11)–(4.7.17) -/

/-- Hayashi, **Review Question 4.7.3** (counting restrictions, p. 307; p. 302): with three
inputs, the adding-up restrictions (4.7.12) on the columns of `(γⱼₖ)`, two of the three
homogeneity restrictions (4.7.13) and one of the symmetry restrictions (4.7.14) imply the third
homogeneity restriction and the other two symmetry restrictions. -/
theorem review_4_7_3 (G : Matrix (Fin 3) (Fin 3) ℝ) (hadd : ∀ k, ∑ j, G j k = 0)
    (h0 : ∑ k, G 0 k = 0) (h1 : ∑ k, G 1 k = 0) (h01 : G 0 1 = G 1 0) :
    ∑ k, G 2 k = 0 ∧ G 0 2 = G 2 0 ∧ G 1 2 = G 2 1 := by
  have c0 := hadd 0
  have c1 := hadd 1
  have c2 := hadd 2
  simp only [Fin.sum_univ_three] at c0 c1 c2 h0 h1 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Hayashi, pp. 301–304: the fifteen parameters of the three share equations (4.7.11) satisfy
the adding-up (4.7.12), homogeneity (4.7.13) and symmetry (4.7.14) restrictions if and only if
they are given by the seven free parameters `(α₁, α₂, γ₁₁, γ₁₂, γ₂₂, γ₁Q, γ₂Q)`; in particular
`γ₃₃ = γ₁₁ + 2γ₁₂ + γ₂₂` (p. 303). -/
theorem factor_seven_free (a : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (gQ : Fin 3 → ℝ) :
    ((∑ j, a j = 1 ∧ (∀ k, ∑ j, G j k = 0) ∧ ∑ j, gQ j = 0) ∧ (∀ j, ∑ k, G j k = 0) ∧
        G.transpose = G) ↔
      ∃ a1 a2 g11 g12 g22 g1Q g2Q : ℝ, a = ![a1, a2, 1 - a1 - a2] ∧
        G = !![g11, g12, -g11 - g12; g12, g22, -g12 - g22;
          -g11 - g12, -g12 - g22, g11 + 2 * g12 + g22] ∧
        gQ = ![g1Q, g2Q, -g1Q - g2Q] := by
  constructor
  · rintro ⟨⟨ha, hcol, hq⟩, hrow, hsym⟩
    have s01 : G 1 0 = G 0 1 := congrFun (congrFun hsym 0) 1
    have r0 := hrow 0
    have r1 := hrow 1
    have r2 := hrow 2
    have c0 := hcol 0
    have c1 := hcol 1
    have c2 := hcol 2
    simp only [Fin.sum_univ_three] at ha hq r0 r1 r2 c0 c1 c2
    refine ⟨a 0, a 1, G 0 0, G 0 1, G 1 1, gQ 0, gQ 1, ?_, ?_, ?_⟩
    · funext j; fin_cases j <;> (simp; try linarith)
    · ext i j; fin_cases i <;> fin_cases j <;> (simp; try linarith)
    · funext j; fin_cases j <;> (simp; try linarith)
  · rintro ⟨a1, a2, g11, g12, g22, g1Q, g2Q, rfl, rfl, rfl⟩
    refine ⟨⟨?_, fun k => ?_, ?_⟩, fun j => ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · fin_cases k <;> (simp [Fin.sum_univ_three]; try ring)
    · simp [Fin.sum_univ_three]
    · fin_cases j <;> (simp [Fin.sum_univ_three]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hayashi, **(4.7.15)**, p. 302: under homogeneity (row `j` of `(γⱼₖ)` sums to zero) the
`j`-th share equation depends on the relative prices:
`Σₖ γⱼₖ log pₖ = γⱼ₁ log(p₁/p₃) + γⱼ₂ log(p₂/p₃)`. -/
theorem eq_4_7_15 (G : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) (hrow : ∑ k, G j k = 0)
    (u : Fin 3 → ℝ) : ∑ k, G j k * u k = G j 0 * (u 0 - u 2) + G j 1 * (u 1 - u 2) := by
  simp only [Fin.sum_univ_three] at hrow ⊢
  have : G j 2 = -G j 0 - G j 1 := by linarith
  rw [this]
  ring

omit [DecidableEq J] in
/-- Hayashi, p. 302: the shares add up to one and the coefficients satisfy the adding-up
restrictions (4.7.12), so the errors of the share equations sum to zero in every observation. -/
theorem factor_errors_sum_zero (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (u : J → ℝ)
    (q : ℝ) (sh e : J → ℝ) (hsh : ∑ j, sh j = 1) (ha : ∑ j, a j = 1)
    (hcol : ∀ k, ∑ j, G j k = 0) (hq : ∑ j, gQ j = 0)
    (he : ∀ j, sh j = translogShare a G gQ u q j + e j) : ∑ j, e j = 0 := by
  have h : ∑ j, sh j = ∑ j, translogShare a G gQ u q j + ∑ j, e j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => he j
  have hs : ∑ j, translogShare a G gQ u q j = 1 := by
    simp only [translogShare, Finset.sum_add_distrib, ha, ← Finset.sum_mul, hq, zero_mul,
      add_zero]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  linarith

/-- Hayashi, p. 302: if the errors sum to zero in every observation, the error covariance matrix
`Σ = (E(εⱼεₖ))` is singular (`Σ1 = 0`), and so is `S = Σ ⊗ E(xᵢxᵢ')`, in violation of
Assumption 4.5. -/
theorem factor_sigma_singular [Nonempty J] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {e : J → Ω → ℝ} (hint : ∀ j k,
      MeasureTheory.Integrable (fun ω => e j ω * e k ω) P) (hsum : ∀ ω, ∑ j, e j ω = 0)
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] (E : Matrix k k ℝ) :
    (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) *ᵥ (fun _ => 1) = 0 ∧
      (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P).det = 0 ∧
      (kronS (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) E).det = 0 := by
  have h1 : (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P) *ᵥ (fun _ => 1) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
    rw [← MeasureTheory.integral_finsetSum _ fun h _ => hint j h]
    simp [← Finset.mul_sum, hsum]
  have h2 : (Matrix.of fun j h => ∫ ω, e j ω * e h ω ∂P).det = 0 := by
    by_contra hne
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hne))
    have := hinj (h1.trans (Matrix.mulVec_zero _).symm)
    have := congrFun this (Classical.arbitrary J)
    simp at this
  refine ⟨h1, h2, ?_⟩
  rw [kronS_det, h2, zero_pow Fintype.card_ne_zero, zero_mul]

/-- Hayashi, **(4.7.16)–(4.7.17)**, p. 303: with `yᵢ = (s₁, s₂)'`,
`Zᵢ = [1 0 v₁ v₂ 0 log Q 0; 0 1 0 v₁ v₂ 0 log Q]` (`vⱼ = log(pⱼ/p₃)`) and
`δ = (α₁, α₂, γ₁₁, γ₁₂, γ₂₂, γ₁Q, γ₂Q)'`, `Zᵢδ` is the right-hand side of the two share equations
with homogeneity, adding-up and symmetry imposed: the restricted multivariate regression is the
random-effects estimation of a common-coefficient system. -/
theorem eq_4_7_17 (v1 v2 lq a1 a2 g11 g12 g22 g1Q g2Q : ℝ) :
    !![1, 0, v1, v2, 0, lq, 0; 0, 1, 0, v1, v2, 0, lq] *ᵥ ![a1, a2, g11, g12, g22, g1Q, g2Q] =
      ![a1 + g11 * v1 + g12 * v2 + g1Q * lq, a2 + g12 * v1 + g22 * v2 + g2Q * lq] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

omit [DecidableEq J] in
/-- Hayashi, p. 300 (monotonicity): "for any values of coefficients, we can always choose factor
prices and output so that [a share] is violated [negative]" — true as soon as the `j`-th share
equation has a nonzero slope (`γⱼₖ ≠ 0` for some `k`, or `γⱼQ ≠ 0`). -/
theorem factor_monotonicity_violated (a : J → ℝ) (G : Matrix J J ℝ) (gQ : J → ℝ) (j : J)
    (h : (∃ k, G j k ≠ 0) ∨ gQ j ≠ 0) :
    ∃ (u : J → ℝ) (q : ℝ), translogShare a G gQ u q j < 0 := by
  classical
  rcases h with ⟨k, hk⟩ | hq
  · refine ⟨fun i => if i = k then -(a j + 1) / G j k else 0, 0, ?_⟩
    simp only [translogShare, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    field_simp
    linarith
  · refine ⟨0, -(a j + 1) / gQ j, ?_⟩
    simp only [translogShare, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    linarith

omit [DecidableEq J] in
/-- Hayashi, p. 300 (monotonicity), the exception: for the log-linear (Cobb–Douglas) cost
function with nonnegative `αⱼ` (`γⱼₖ = 0`, `γⱼQ = 0`) every share is nonnegative at all prices
and outputs, so the unqualified claim "for any values of coefficients" fails. -/
theorem factor_monotonicity_cobbDouglas (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (u : J → ℝ) (q : ℝ)
    (j : J) : 0 ≤ translogShare a 0 0 u q j := by
  simp [translogShare, ha j]

/-! ### Review Question 4.7.4 -/

omit [DecidableEq J] in
/-- Hayashi, **Review Question 4.7.4** (OLS respects singularity, p. 307): with common regressors
`X` (`X'X` nonsingular) and dependent variables with `y₁ + y₂ + y₃ = Xc` (the hint prints
`= 0`; with cost shares the sum is the vector of ones, `Xc` for `c` the unit vector of the
constant), the equation-by-equation OLS estimates sum to `c` — the adding-up restrictions when
`c = e_const` — and the OLS residuals `My₁, My₂, My₃` sum to zero, so the estimated error
covariance matrix `Σ̂ = (1/n)((Myⱼ)'(Myₖ))` is singular. -/
theorem review_4_7_4 {nn K : Type*} [Fintype nn] [DecidableEq nn] [Fintype K] [DecidableEq K]
    (X : Matrix nn K ℝ) (hX : (X.transpose * X).det ≠ 0) (Y : J → nn → ℝ) (c : K → ℝ)
    (hY : ∑ j, Y j = X *ᵥ c) (r : ℝ) :
    ∑ j, (X.transpose * X)⁻¹ *ᵥ (X.transpose *ᵥ Y j) = c ∧
    ∑ j, annMat X *ᵥ Y j = 0 ∧
    (Matrix.of fun j h => r * ((annMat X *ᵥ Y j) ⬝ᵥ (annMat X *ᵥ Y h))) *ᵥ (fun _ => 1) = 0 := by
  have hu : IsUnit (X.transpose * X).det := isUnit_iff_ne_zero.2 hX
  have h1 : ∑ j, (X.transpose * X)⁻¹ *ᵥ (X.transpose *ᵥ Y j) = c := by
    rw [← Matrix.mulVec_sum, ← Matrix.mulVec_sum, hY, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have h2 : ∑ j, annMat X *ᵥ Y j = 0 := by
    rw [← Matrix.mulVec_sum, hY, Matrix.mulVec_mulVec, idem_annMat_mul_self X hX,
      Matrix.zero_mulVec]
  refine ⟨h1, h2, ?_⟩
  funext j
  change ∑ h, r * ((annMat X *ᵥ Y j) ⬝ᵥ (annMat X *ᵥ Y h)) * 1 = 0
  simp only [mul_one, ← Finset.mul_sum, ← dotProduct_sum, h2, dotProduct_zero, mul_zero]

end Hayashi.MultipleEquationGMM
