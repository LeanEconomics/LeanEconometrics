/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Constrained
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Hansen's Exercises 22.1–22.4 and Hayashi's Analytical Exercise 3 (f) (Hansen, p. 771;
Hayashi, pp. 503–504)

Hansen's exercises take `Y = X'θ + e` and the m-estimator with `ρ(Y, X, θ) = g(Y − X'θ)`.

* `exercise_22_2_a`: the score `ψ = ∂ρ/∂θ = −X g'(e)`, `e = Y − X'θ` (with `L_x θ = x'θ`,
  `hansenLin`); `exercise_22_2_b`: the Hessian entries `XᵢXⱼ g''(e)` and the outer product of the
  scores `XᵢXⱼ g'(e)²`, so that Theorem 22.4 (`theorem_22_4`) gives
  `V = (E[XX'g''(e)])⁻¹ E[XX'g'(e)²] (E[XX'g''(e)])⁻¹`.
* `exercise_22_2_center` and `exercise_22_3_counterexample`: as the survey notes, the exercises
  implicitly need `E[X g'(e)] = 0`. This is necessary for `θ₀` (the true `θ`) to be an interior
  minimiser of `S(θ) = E g(Y − X'θ)` (Hansen (22.3), `eq_22_3`); for `g(u) = u⁴/4`, `X = 1` and a
  mean-zero two-point `e` with `E e³ = 2`, `S'(θ₀) = −E e³ ≠ 0`, so the true value is not the
  pseudo-true value.
* `exercise_22_3`: `g(u) = u⁴/4` is `C^∞`, `g' = u³`, `g'' = 3u²`: `ψ = −Xe³`, `Q = 3E[XX'e²]`,
  `Ω = E[XX'e⁶]`.
* `exercise_22_4`: `g(u) = 1 − cos u` is `C^∞`, `g' = sin`, `g'' = cos`: `ψ = −X sin e`,
  `Q = E[XX' cos e]`, `Ω = E[XX' sin² e]`; `exercise_22_4_periodic`: `S` is `2π`-periodic in the
  direction of a coordinate with `X = 1`, so identification fails on a parameter space containing
  `θ₀` and `θ₀ + 2π`.
* `exercise_22_1`: with `ρ = −log f(Y − X'θ)` (`f > 0` differentiable), `ψ = X f'(e)/f(e)`; and
  `exercise_22_1_omega`: if `e` is independent of `X`,
  `E[XᵢXⱼ (f'/f)(e)²] = E[XᵢXⱼ] I_f`, `I_f = E[(f'/f)(e)²]`.
* `exercise_7_3_f`: Hayashi, Analytical Exercise 3(e)–(f): with `SSR_R ≥ SSR_U > 0`,
  `W = n(SSR_R − SSR_U)/SSR_U ≥ LR = n log(SSR_R/SSR_U) ≥ LM = n(SSR_R − SSR_U)/SSR_R`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology

/-- The linear functional `θ ↦ x'θ` on `ℝ^p`. -/
noncomputable def hansenLin {p : ℕ} (x : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

/-- `L_x θ = x'θ`. -/
theorem hansenLin_apply {p : ℕ} (x θ : Fin p → ℝ) : hansenLin x θ = x ⬝ᵥ θ := by
  simp [hansenLin, dotProduct]

/-- `θ ↦ y − x'θ` has derivative `−L_x`. -/
theorem hansen_hasFDerivAt_resid {p : ℕ} (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => y - x ⬝ᵥ θ) (-hansenLin x) θ := by
  have h : (fun θ : Fin p → ℝ => x ⬝ᵥ θ) = hansenLin x := by
    funext θ
    rw [hansenLin_apply]
  have := (hasFDerivAt_const y θ).sub ((hansenLin x).hasFDerivAt (x := θ))
  rw [← h, zero_sub] at this
  exact this

/-- Hansen, Exercise 22.2(a), p. 771: for `ρ(Y, X, θ) = g(Y − X'θ)` with `g` differentiable,
`ψ(Y, X, θ) = ∂ρ/∂θ = −X g'(Y − X'θ)`; its `i`-th coordinate is `−Xᵢ g'(e)`. -/
theorem exercise_22_2_a {p : ℕ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => g (y - x ⬝ᵥ θ)) (-g' (y - x ⬝ᵥ θ) • hansenLin x) θ ∧
      ∀ i, (-g' (y - x ⬝ᵥ θ) • hansenLin x) (Pi.single i 1) = -x i * g' (y - x ⬝ᵥ θ) := by
  refine ⟨?_, fun i => ?_⟩
  · have h := (hg (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ (hansen_hasFDerivAt_resid y x θ)
    rw [smul_neg, ← neg_smul] at h
    exact h
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercise 22.2(b), p. 771: with `g` twice differentiable, the score coordinate
`ψᵢ(θ) = −xᵢ g'(y − x'θ)` has derivative with entries `∂ψᵢ/∂θⱼ = xᵢxⱼ g''(e)` (the Hessian of
`ρ`, whose expectation is `Q = E[XX'g''(e)]`), and `ψᵢψⱼ = xᵢxⱼ g'(e)²` (whose expectation is
`Ω`); Theorem 22.4 (`theorem_22_4`) then gives `V = Q⁻¹ΩQ⁻¹`. -/
theorem exercise_22_2_b {p : ℕ} {g' g'' : ℝ → ℝ} (hg' : ∀ u, HasDerivAt g' (g'' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) (i j : Fin p) :
    HasFDerivAt (fun θ => -x i * g' (y - x ⬝ᵥ θ)) ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single j 1) =
        x i * x j * g'' (y - x ⬝ᵥ θ) ∧
      (-x i * g' (y - x ⬝ᵥ θ)) * (-x j * g' (y - x ⬝ᵥ θ)) =
        x i * x j * g' (y - x ⬝ᵥ θ) ^ 2 := by
  refine ⟨?_, ?_, by ring⟩
  · have h := ((hg' (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ
      (hansen_hasFDerivAt_resid y x θ)).const_mul (-x i)
    convert h using 1
    · rfl
    · simp only [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercises 22.2–22.4 (the implicit condition): if the true `θ₀` is an interior
minimiser of `S(θ) = E g(Y − X'θ)` (with the interchange of `eq_22_3`), then
`E[X g'(Y − X'θ₀)] = 0`. A corollary of `eq_22_3` with `ψ = −Xg'(e)`. -/
theorem exercise_22_2_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Y : Ω → ℝ} {X : Ω → Fin p → ℝ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun ω => g (Y ω - X ω ⬝ᵥ θ)) P)
    (hDm : AEStronglyMeasurable (fun ω => -g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) P)
    {b : Ω → ℝ} (hbi : Integrable b P)
    (hb : ∀ ω, ∀ θ ∈ Metric.ball θ₀ r, ‖-g' (Y ω - X ω ⬝ᵥ θ) • hansenLin (X ω)‖ ≤ b ω)
    (hmin : ∀ θ ∈ Metric.ball θ₀ r,
      ∫ ω, g (Y ω - X ω ⬝ᵥ θ₀) ∂P ≤ ∫ ω, g (Y ω - X ω ⬝ᵥ θ) ∂P) (i : Fin p) :
    ∫ ω, X ω i * g' (Y ω - X ω ⬝ᵥ θ₀) ∂P = 0 := by
  have h := eq_22_3 (W₀ := fun ω => (Y ω, X ω)) (ρf := fun w θ => g (w.1 - w.2 ⬝ᵥ θ))
    (Dρ := fun w θ => -g' (w.1 - w.2 ⬝ᵥ θ) • hansenLin w.2) hr hρi hDm hbi hb
    (fun w θ _ => (exercise_22_2_a hg w.1 w.2 θ).1) hmin i
  have e : (fun ω => (-g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) (Pi.single i 1)) =
      fun ω => -(X ω i * g' (Y ω - X ω ⬝ᵥ θ₀)) := by
    funext ω
    rw [(exercise_22_2_a hg (Y ω) (X ω) θ₀).2 i]
    ring
  simp only at h
  rw [e, integral_neg, neg_eq_zero] at h
  exact h

/-- Hansen, Exercise 22.3 (the implicit condition fails without symmetry): with
`g(u) = u⁴/4`, `X = 1` and `e` taking the values `2` and `−1` with probabilities `1/3` and `2/3`
(`E e = 0`, `E e³ = 2`), `S(θ) = E g(e − θ)` has `S'(0) = −E e³ = −2 ≠ 0`: the true `θ₀ = 0` is
not a minimiser of `S`, so `θ̂` is not consistent for it. -/
theorem exercise_22_3_counterexample :
    (1 / 3 : ℝ) * 2 + 2 / 3 * (-1) = 0 ∧
    HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) (-2) 0 ∧
    ¬ IsLocalMin (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) 0 := by
  have hd : HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4))
      (-2) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_sub 2).pow 4).div_const 4).const_mul (1 / 3 : ℝ)
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_sub (-1)).pow 4).div_const 4).const_mul
      (2 / 3 : ℝ)
    convert h1.add h2 using 1
    · rfl
    · norm_num
  refine ⟨by norm_num, hd, fun hmin => ?_⟩
  have := hmin.hasDerivAt_eq_zero hd
  norm_num at this

/-- Hansen, Exercise 22.3 (a)–(c), p. 771: `g(u) = u⁴/4` is infinitely differentiable (so
continuous, differentiable and twice differentiable), `g'(u) = u³`, `g''(u) = 3u²`; hence
`ψ = −Xe³`, `Q = 3E[XX'e²]` and `Ω = E[XX'e⁶]` (`exercise_22_2_b`). -/
theorem exercise_22_3 :
    ContDiff ℝ ⊤ (fun u : ℝ => u ^ 4 / 4) ∧ (∀ u : ℝ, HasDerivAt (fun u => u ^ 4 / 4) (u ^ 3) u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => u ^ 3) (3 * u ^ 2) u) ∧
      ∀ xi xj e : ℝ, (-xi * e ^ 3) * (-xj * e ^ 3) = xi * xj * e ^ 6 := by
  refine ⟨by fun_prop, fun u => ?_, fun u => ?_, fun _ _ _ => by ring⟩
  · convert (hasDerivAt_pow 4 u).div_const 4 using 1
    ring
  · simpa using hasDerivAt_pow 3 u

/-- Hansen, Exercise 22.4 (a)–(c), p. 771: `g(u) = 1 − cos u` is infinitely differentiable,
`g' = sin`, `g'' = cos`; hence `ψ = −X sin e`, `Q = E[XX' cos e]` and `Ω = E[XX' sin² e]`
(`exercise_22_2_b`). -/
theorem exercise_22_4 :
    ContDiff ℝ ⊤ (fun u : ℝ => 1 - Real.cos u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => 1 - Real.cos u) (Real.sin u) u) ∧
      (∀ u : ℝ, HasDerivAt Real.sin (Real.cos u) u) ∧
      ∀ xi xj e : ℝ, (-xi * Real.sin e) * (-xj * Real.sin e) = xi * xj * Real.sin e ^ 2 := by
  refine ⟨by fun_prop, fun u => ?_, Real.hasDerivAt_sin, fun _ _ _ => by ring⟩
  simpa using (Real.hasDerivAt_cos u).const_sub 1

/-- Hansen, Exercise 22.4: with `g(u) = 1 − cos u` the criterion is periodic: shifting `θ` by
`2π` along a coordinate on which `X = 1` leaves `ρ(Y, X, θ)` (hence `S(θ)`) unchanged, so `θ₀` is
not the unique minimiser on any `Θ` containing `θ₀` and `θ₀ + 2πeᵢ` (identification fails). -/
theorem exercise_22_4_periodic {p : ℕ} (y : ℝ) {x : Fin p → ℝ} {i : Fin p} (hxi : x i = 1)
    (θ : Fin p → ℝ) :
    1 - Real.cos (y - x ⬝ᵥ (θ + (2 * Real.pi) • Pi.single i 1)) = 1 - Real.cos (y - x ⬝ᵥ θ) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_single, hxi, smul_eq_mul, sub_add_eq_sub_sub]
  simp only [mul_one]
  rw [Real.cos_sub_two_pi]

/-- Hansen, Exercise 22.1 (b), p. 771: with `ρ(Y, X, θ) = −log f(Y − X'θ)` (`f > 0`
differentiable, the negative log likelihood of the location model), the score is
`ψ = X f'(e)/f(e)`; its `i`-th coordinate is `xᵢ f'(e)/f(e)`. -/
theorem exercise_22_1 {p : ℕ} {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => -Real.log (f (y - x ⬝ᵥ θ)))
      ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ∀ i, ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single i 1) =
        x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) := by
  refine ⟨?_, fun i => ?_⟩
  · have hl : ∀ u, HasDerivAt (fun u => -Real.log (f u)) (-(f' u / f u)) u := fun u =>
      ((hf u).log (hpos u).ne').neg
    have h := (hl (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ (hansen_hasFDerivAt_resid y x θ)
    rw [smul_neg, neg_smul, neg_neg] at h
    exact h
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercise 22.1 (c), p. 771: if the error `e` is independent of `X`, the score
variance factorises, `E[XᵢXⱼ (f'(e)/f(e))²] = E[XᵢXⱼ] I_f` with `I_f = E[(f'(e)/f(e))²]`
(so `Ω = E[XX'] I_f`; with the information equality `Q = Ω`, `V = (E[XX'] I_f)⁻¹`). -/
theorem exercise_22_1_omega {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hind : IndepFun X e P) (hX : Measurable X)
    (he : Measurable e) {h : ℝ → ℝ} (hh : Measurable h) (i j : Fin p) :
    ∫ ω, X ω i * X ω j * h (e ω) ^ 2 ∂P = (∫ ω, X ω i * X ω j ∂P) * ∫ ω, h (e ω) ^ 2 ∂P := by
  have hm : Measurable fun x : Fin p → ℝ => x i * x j := by fun_prop
  have hc := hind.comp (φ := fun x : Fin p → ℝ => x i * x j) (ψ := fun u => h u ^ 2)
    hm (hh.pow_const 2)
  exact hc.integral_fun_mul_eq_mul_integral (hm.comp hX).aestronglyMeasurable
    ((hh.pow_const 2).comp he).aestronglyMeasurable

/-- Hayashi, Analytical Exercise 3 (e)–(f), p. 504 (the inequality `W ≥ LR ≥ LM` for the linear
regression model): for `0 < SSR_U ≤ SSR_R`, with `W = n(SSR_R − SSR_U)/SSR_U`,
`LR = n log(SSR_R/SSR_U)` and `LM = n(SSR_R − SSR_U)/SSR_R` (the forms of part (e)),
`W ≥ LR ≥ LM`, from `x − 1 ≥ log x ≥ 1 − 1/x`. -/
theorem exercise_7_3_f {n SU SR : ℝ} (hn : 0 ≤ n) (hU : 0 < SU) (hUR : SU ≤ SR) :
    n * ((SR - SU) / SU) ≥ n * Real.log (SR / SU) ∧
      n * Real.log (SR / SU) ≥ n * ((SR - SU) / SR) := by
  have hR : 0 < SR := hU.trans_le hUR
  have hx : 0 < SR / SU := div_pos hR hU
  refine ⟨mul_le_mul_of_nonneg_left ?_ hn, mul_le_mul_of_nonneg_left ?_ hn⟩
  · have h := Real.log_le_sub_one_of_pos hx
    have e : SR / SU - 1 = (SR - SU) / SU := by field_simp
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos hx
    have e : 1 - (SR / SU)⁻¹ = (SR - SU) / SR := by field_simp
    linarith

/-- Hayashi, Analytical Exercise 3 (b), p. 503: at the ML estimate `σ̂² = SSR/n` the average
normal log likelihood is `−½ log(2π) − ½ − ½ log(SSR/n)`. -/
theorem exercise_7_3_b {n SSR : ℝ} (hn : 0 < n) (hS : 0 < SSR) :
    -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (SSR / n) -
        (1 / n) * (SSR / (2 * (SSR / n))) =
      -(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SSR / n) := by
  field_simp
  ring

/-- Hayashi, Analytical Exercise 3 (e), p. 504, the LR form: with `σ̂² = SSR_U/n`,
`σ̃² = SSR_R/n` (part (b)), `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃)) = n(log(SSR_R/n) − log(SSR_U/n))
= n log(SSR_R/SSR_U)`. -/
theorem exercise_7_3_e_LR {n SU SR : ℝ} (hn : 0 < n) (hU : 0 < SU) (hR : 0 < SR) :
    2 * n * ((-(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SU / n)) -
        (-(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SR / n))) =
      n * Real.log (SR / SU) := by
  rw [Real.log_div hR.ne' hn.ne', Real.log_div hU.ne' hn.ne', Real.log_div hR.ne' hU.ne']
  ring

end Econometrics.ExtremumEstimators
