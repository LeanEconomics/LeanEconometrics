/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMEstimators.Covariance
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exercises 22.1–22.4 (Hansen, p. 771)

Hansen, *Econometrics* (2022), §22.10, p. 771. The model is `Y = X'θ + e` and the m-estimator
has `ρ(Y, X, θ) = g(Y − X'θ)`. F6 proves the score and Hessian computations
(`Econometrics.ExtremumEstimators.exercise_22_*`); they are restated here, and the following are
new.

* `exercise_22_1_a` (Exercise 22.1(a), not formalised in F6): if `e` is independent of `X` and
  has density `f`, then `f(y − x'θ)` is the conditional density of `Y` given `X = x` (F6's
  `IsCondDensity`, with respect to Lebesgue measure).
* Exercise 22.1(c): `exercise_22_1_hessian` (`∂ψᵢ/∂θⱼ = xᵢxⱼ(f'² − f''f)/f²(e)`),
  `exercise_22_1_info` (`E[−(log f)''(e)] = E[(f'/f)²(e)] = I_f`, integrating `f''` to zero),
  `exercise_22_1_expect` (expectations under the density `f`) and `exercise_22_1_c`:
  `Q = Ω = I_f E[XX']`, so `V = Q⁻¹ΩQ⁻¹ = (E[XX'] I_f)⁻¹`.
* Exercise 22.2(b): `exercise_22_2_popJac`, `exercise_22_2_covMat` identify Theorem 22.4's
  `Q = E[XX'g''(e)]` and `Ω = E[XX'g'(e)²]` for `ρ = g(Y − X'θ)`.
* Exercise 22.3(c): `V = (1/9)(E[XX'e²])⁻¹E[XX'e⁶](E[XX'e²])⁻¹` (`exercise_22_3_V`, from
  `sandwich_smul`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal
open Econometrics.ExtremumEstimators (hansenLin hansenLin_apply IsCondDensity)
open Miao.StructuralEstimation (gm_popJac gm_covMat gm_jacobian)

/-! ### Exercise 22.1 -/

/-- Hansen, Exercise 22.1(a), p. 771: in `Y = X'θ + e` with `e` independent of `X` and `e` having
density `f` (with respect to Lebesgue measure), the conditional density of `Y` given `X = x` is
`f(y − x'θ)`: `E g(Y, X) = ∫∫ f(y − x'θ) g(y, x) dy dP_X(x)` for every measurable `g ≥ 0`. -/
theorem exercise_22_1_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hX : Measurable X) (he : Measurable e)
    (hind : IndepFun X e P) {f : ℝ → ℝ}
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) (hf : Measurable f)
    (θ : Fin p → ℝ) :
    IsCondDensity P (fun ω => (X ω ⬝ᵥ θ + e ω, X ω)) (P.map X) volume
      (fun w => f (w.1 - w.2 ⬝ᵥ θ)) := by
  intro g hg
  have hT : Measurable fun z : (Fin p → ℝ) × ℝ => (z.1 ⬝ᵥ θ + z.2, z.1) :=
    Continuous.measurable (by fun_prop)
  have hφ : Measurable fun z : (Fin p → ℝ) × ℝ => g (z.1 ⬝ᵥ θ + z.2, z.1) := hg.comp hT
  have h1 : ∫⁻ ω, g (X ω ⬝ᵥ θ + e ω, X ω) ∂P =
      ∫⁻ z, g (z.1 ⬝ᵥ θ + z.2, z.1) ∂(P.map fun ω => (X ω, e ω)) := by
    rw [lintegral_map hφ (hX.prodMk he)]
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable he.aemeasurable).1 hind,
    lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hfm : Measurable fun u => ENNReal.ofReal (f u) := ENNReal.measurable_ofReal.comp hf
  have hgx : Measurable fun y => g (x ⬝ᵥ θ + y, x) :=
    hg.comp (Continuous.measurable (by fun_prop))
  change ∫⁻ y, g (x ⬝ᵥ θ + y, x) ∂(P.map e) = _
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ hfm hgx]
  have h2 := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => ENNReal.ofReal (f (y - x ⬝ᵥ θ)) * g (y, x)) (x ⬝ᵥ θ)
  simp only [add_sub_cancel_left] at h2
  rw [← h2]
  rfl

/-- Hansen, Exercise 22.1(b), p. 771: `ρ(Y, X, θ) = −log f(Y − X'θ)` (the negative log of the
conditional density of part (a)) and `ψ(Y, X, θ) = X f'(e)/f(e)` (F6 `exercise_22_1`). -/
theorem exercise_22_1_b {p : ℕ} {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => -Real.log (f (y - x ⬝ᵥ θ)))
      ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ∀ i, ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single i 1) =
        x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) :=
  Econometrics.ExtremumEstimators.exercise_22_1 hf hpos y x θ

/-- Hansen, Exercise 22.1(c), p. 771, the Hessian: with `f` twice differentiable, the score
coordinate `ψᵢ = xᵢ f'(e)/f(e)` has derivative in direction `eⱼ` equal to
`xᵢxⱼ (f'(e)² − f''(e)f(e))/f(e)² = −xᵢxⱼ (log f)''(e)` (F6 `exercise_22_2_b` with
`g = −log f`). -/
theorem exercise_22_1_hessian {p : ℕ} {f f' f'' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ)
    (i j : Fin p) :
    HasFDerivAt (fun θ => x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)))
      ((x i * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
        f (y - x ⬝ᵥ θ) ^ 2)) • hansenLin x) θ ∧
      ((x i * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
        f (y - x ⬝ᵥ θ) ^ 2)) • hansenLin x) (Pi.single j 1) =
        x i * x j * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
          f (y - x ⬝ᵥ θ) ^ 2) := by
  have hg : ∀ u, HasDerivAt (fun u => -(f' u / f u)) ((f' u ^ 2 - f'' u * f u) / f u ^ 2) u := by
    intro u
    have h := ((hf' u).div (hf u) (hpos u).ne').neg
    convert h using 1
    ring
  obtain ⟨h1, h2, -⟩ := Econometrics.ExtremumEstimators.exercise_22_2_b hg y x θ i j
  refine ⟨h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => by simp), h2⟩

/-- Hansen, Exercise 22.1(c): the information identity for the error density,
`∫ (f'² − f''f)/f² · f = ∫ (f'/f)² f`, i.e. `E[−(log f)''(e)] = I_f = E[(f'(e)/f(e))²]`,
because `∫ f'' = 0` when `f'` and `f''` are integrable. -/
theorem exercise_22_1_info {f f' f'' : ℝ → ℝ} (hf' : ∀ u, HasDerivAt f' (f'' u) u)
    (hpos : ∀ u, 0 < f u) (hi1 : Integrable f') (hi2 : Integrable f'')
    (hI : Integrable fun u => f' u ^ 2 / f u) :
    ∫ u, (f' u ^ 2 - f'' u * f u) / f u ^ 2 * f u = ∫ u, (f' u / f u) ^ 2 * f u := by
  have e1 : (fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2 * f u) =
      fun u => f' u ^ 2 / f u - f'' u := by
    funext u
    have := (hpos u).ne'
    field_simp
  have e2 : (fun u => (f' u / f u) ^ 2 * f u) = fun u => f' u ^ 2 / f u := by
    funext u
    have := (hpos u).ne'
    field_simp
  rw [e1, e2, integral_sub hI hi2, integral_eq_zero_of_hasDerivAt_of_integrable hf' hi2 hi1,
    sub_zero]

/-- Hansen, Exercise 22.1(c): expectations of functions of `e` under its density `f`,
`E h(e) = ∫ h(u) f(u) du`. -/
theorem exercise_22_1_expect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → ℝ}
    (he : Measurable e) {f : ℝ → ℝ} (hf : Measurable f) (hpos : ∀ u, 0 ≤ f u)
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) {h : ℝ → ℝ}
    (hh : Measurable h) : ∫ ω, h (e ω) ∂P = ∫ u, h u * f u := by
  rw [← integral_map he.aemeasurable hh.aestronglyMeasurable, hlaw,
    integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (f u))
      (ENNReal.measurable_ofReal.comp hf)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ENNReal.toReal_ofReal (hpos u), smul_eq_mul, mul_comm]

/-- Hansen, Exercise 22.1(c), p. 771: with `e` independent of `X` and density `f`,
`Q = E[XX'(f'² − f''f)/f²(e)] = I_f E[XX']` and `Ω = E[XX'(f'/f)(e)²] = I_f E[XX']`, so `Q = Ω`
and, when `I_f E[XX']` is invertible, `V = Q⁻¹ΩQ⁻¹ = (E[XX'] I_f)⁻¹` (Theorem 22.4's ML case). -/
theorem exercise_22_1_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hind : IndepFun X e P) (hX : Measurable X)
    (he : Measurable e) {f f' f'' : ℝ → ℝ} (hfm : Measurable f) (hf'm : Measurable f')
    (hf''m : Measurable f'') (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hpos : ∀ u, 0 < f u)
    (hi1 : Integrable f') (hi2 : Integrable f'') (hI : Integrable fun u => f' u ^ 2 / f u)
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) :
    let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂P
    let If : ℝ := ∫ u, (f' u / f u) ^ 2 * f u
    let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j =>
      ∫ ω, X ω i * X ω j * ((f' (e ω) ^ 2 - f'' (e ω) * f (e ω)) / f (e ω) ^ 2) ∂P
    let Om : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j =>
      ∫ ω, X ω i * X ω j * (f' (e ω) / f (e ω)) ^ 2 ∂P
    Q = If • A ∧ Om = If • A ∧ (IsUnit (If • A).det → Q⁻¹ * Om * Q⁻¹ = (If • A)⁻¹) := by
  intro A If Q Om
  have hk : Measurable fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2 := by fun_prop
  have hr : Measurable fun u => f' u / f u := by fun_prop
  have hEk : ∫ ω, (f' (e ω) ^ 2 - f'' (e ω) * f (e ω)) / f (e ω) ^ 2 ∂P = If :=
    (exercise_22_1_expect he hfm (fun u => (hpos u).le) hlaw hk).trans
      (exercise_22_1_info hf' hpos hi1 hi2 hI)
  have hEr : ∫ ω, (f' (e ω) / f (e ω)) ^ 2 ∂P = If :=
    exercise_22_1_expect he hfm (fun u => (hpos u).le) hlaw (hr.pow_const 2)
  have hQ : Q = If • A := by
    ext i j
    have hm : Measurable fun x : Fin p → ℝ => x i * x j := by fun_prop
    have hc := hind.comp (φ := fun x : Fin p → ℝ => x i * x j)
      (ψ := fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2) hm hk
    have h := hc.integral_fun_mul_eq_mul_integral (hm.comp hX).aestronglyMeasurable
      (hk.comp he).aestronglyMeasurable
    simp only [Function.comp_def] at h
    simp only [Q, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h, hEk, mul_comm]
  have hO : Om = If • A := by
    ext i j
    have h := Econometrics.ExtremumEstimators.exercise_22_1_omega hind hX he hr i j
    simp only [Om, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h, hEr, mul_comm]
  refine ⟨hQ, hO, fun hdet => ?_⟩
  rw [hQ, hO]
  exact (theorem_22_4_ml hdet rfl).1

/-! ### Exercise 22.2 -/

/-- Hansen, Exercise 22.2(a), p. 771: `ρ(Y, X, θ) = g(Y − X'θ)` and `ψ(Y, X, θ) = −X g'(Y − X'θ)`
(F6 `exercise_22_2_a`). -/
theorem exercise_22_2_a {p : ℕ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => g (y - x ⬝ᵥ θ)) (-g' (y - x ⬝ᵥ θ) • hansenLin x) θ ∧
      ∀ i, (-g' (y - x ⬝ᵥ θ) • hansenLin x) (Pi.single i 1) = -x i * g' (y - x ⬝ᵥ θ) :=
  Econometrics.ExtremumEstimators.exercise_22_2_a hg y x θ

/-- Hansen, Exercise 22.2(b), p. 771: the Hessian entries `XᵢXⱼ g''(e)` and the outer product of
the scores `XᵢXⱼ g'(e)²` (F6 `exercise_22_2_b`); with Theorem 22.4,
`V = (E[XX'g''(e)])⁻¹ E[XX'g'(e)²] (E[XX'g''(e)])⁻¹`. -/
theorem exercise_22_2_b {p : ℕ} {g' g'' : ℝ → ℝ} (hg' : ∀ u, HasDerivAt g' (g'' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) (i j : Fin p) :
    HasFDerivAt (fun θ => -x i * g' (y - x ⬝ᵥ θ)) ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single j 1) =
        x i * x j * g'' (y - x ⬝ᵥ θ) ∧
      (-x i * g' (y - x ⬝ᵥ θ)) * (-x j * g' (y - x ⬝ᵥ θ)) =
        x i * x j * g' (y - x ⬝ᵥ θ) ^ 2 :=
  Econometrics.ExtremumEstimators.exercise_22_2_b hg' y x θ i j

/-- Hansen, Exercise 22.2(b): Theorem 22.4's `Q` (`gm_popJac` of the Hessian rows of
`ρ = g(Y − X'θ)`, observations `W = (Y, X)`) is `E[XX'g''(Y − X'θ)]`. -/
theorem exercise_22_2_popJac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {W : ℕ → Ω → ℝ × (Fin p → ℝ)} (g'' : ℝ → ℝ) (θ : Fin p → ℝ) :
    gm_popJac P W (fun w θ i => (w.2 i * g'' (w.1 - w.2 ⬝ᵥ θ)) • hansenLin w.2) θ =
      Matrix.of fun i j => ∫ ω, (W 0 ω).2 i * (W 0 ω).2 j *
        g'' ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ θ) ∂P := by
  ext i j
  simp only [gm_popJac, gm_jacobian, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, hansenLin_apply, dotProduct_single, mul_one,
    smul_eq_mul]
  ring

/-- Hansen, Exercise 22.2(b): Theorem 22.4's `Ω` (`gm_covMat` of the score `ψ = −X g'(e)`) is
`E[XX'g'(Y − X'θ)²]`. -/
theorem exercise_22_2_covMat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {W : ℕ → Ω → ℝ × (Fin p → ℝ)} (g' : ℝ → ℝ) (θ : Fin p → ℝ) :
    gm_covMat P W (fun w i => -w.2 i * g' (w.1 - w.2 ⬝ᵥ θ)) =
      Matrix.of fun i j => ∫ ω, (W 0 ω).2 i * (W 0 ω).2 j *
        g' ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ θ) ^ 2 ∂P := by
  ext i j
  simp only [gm_covMat, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  ring

/-- Hansen, Exercises 22.2–22.4 (the implicit condition; F6 `exercise_22_2_center`): if the true
`θ₀` is an interior minimiser of `S(θ) = E g(Y − X'θ)`, then `E[X g'(Y − X'θ₀)] = 0`. -/
theorem exercise_22_2_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Y : Ω → ℝ} {X : Ω → Fin p → ℝ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => g (Y ω - X ω ⬝ᵥ θ)) P)
    (hDm : AEStronglyMeasurable (fun ω => -g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) P)
    {b : Ω → ℝ} (hbi : Integrable b P)
    (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖-g' (Y ω - X ω ⬝ᵥ θ) • hansenLin (X ω)‖ ≤ b ω)
    (hmin : ∀ θ ∈ ball θ₀ r, ∫ ω, g (Y ω - X ω ⬝ᵥ θ₀) ∂P ≤ ∫ ω, g (Y ω - X ω ⬝ᵥ θ) ∂P)
    (i : Fin p) : ∫ ω, X ω i * g' (Y ω - X ω ⬝ᵥ θ₀) ∂P = 0 :=
  Econometrics.ExtremumEstimators.exercise_22_2_center hg hr hρi hDm hbi hb hmin i

/-! ### Exercises 22.3–22.4 -/

/-- Hansen, Exercise 22.3 (a)–(b), p. 771 (F6 `exercise_22_3`): `g(u) = u⁴/4` is infinitely
differentiable (so continuous, differentiable and twice differentiable), `g' = u³`, `g'' = 3u²`,
so `ψ = −Xe³`, the Hessian is `3XX'e²` and `ψψ' = XX'e⁶`. -/
theorem exercise_22_3 :
    ContDiff ℝ ⊤ (fun u : ℝ => u ^ 4 / 4) ∧ (∀ u : ℝ, HasDerivAt (fun u => u ^ 4 / 4) (u ^ 3) u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => u ^ 3) (3 * u ^ 2) u) ∧
      ∀ xi xj e : ℝ, (-xi * e ^ 3) * (-xj * e ^ 3) = xi * xj * e ^ 6 :=
  Econometrics.ExtremumEstimators.exercise_22_3

/-- The sandwich is invariant to rescaling the bread: `(cA)⁻¹ B (cA)⁻¹ = c⁻²A⁻¹BA⁻¹`. -/
theorem sandwich_smul {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) {c : ℝ}
    (hc : c ≠ 0) : (c • A)⁻¹ * B * (c • A)⁻¹ = (c ^ 2)⁻¹ • (A⁻¹ * B * A⁻¹) := by
  have h : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hA, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  rw [h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [sq, mul_inv]

/-- Hansen, Exercise 22.3 (c), p. 771: with `Q = 3E[XX'e²]` and `Ω = E[XX'e⁶]`,
`V = Q⁻¹ΩQ⁻¹ = (1/9)(E[XX'e²])⁻¹E[XX'e⁶](E[XX'e²])⁻¹` (when the true `θ` is the pseudo-true
value; see `exercise_22_3_counterexample`). -/
theorem exercise_22_3_V {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) :
    ((3 : ℝ) • A)⁻¹ * B * ((3 : ℝ) • A)⁻¹ = (1 / 9 : ℝ) • (A⁻¹ * B * A⁻¹) := by
  rw [sandwich_smul A B hA (by norm_num)]
  norm_num

/-- Hansen, Exercise 22.3 (the implicit centring fails; F6 `exercise_22_3_counterexample`):
with `X = 1` and `e ∈ {2, −1}` with probabilities `1/3, 2/3` (`E e = 0`, `E e³ = 2`),
`S(θ) = E(e − θ)⁴/4` has `S'(0) = −2`: the true `θ₀ = 0` does not minimise `S`. -/
theorem exercise_22_3_counterexample :
    (1 / 3 : ℝ) * 2 + 2 / 3 * (-1) = 0 ∧
    HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) (-2) 0 ∧
    ¬ IsLocalMin (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) 0 :=
  Econometrics.ExtremumEstimators.exercise_22_3_counterexample

/-- Hansen, Exercise 22.4 (a)–(c), p. 771 (F6 `exercise_22_4`): `g(u) = 1 − cos u` is infinitely
differentiable, `g' = sin`, `g'' = cos`: `ψ = −X sin e`, `Q = E[XX' cos e]`,
`Ω = E[XX' sin² e]`. -/
theorem exercise_22_4 :
    ContDiff ℝ ⊤ (fun u : ℝ => 1 - Real.cos u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => 1 - Real.cos u) (Real.sin u) u) ∧
      (∀ u : ℝ, HasDerivAt Real.sin (Real.cos u) u) ∧
      ∀ xi xj e : ℝ, (-xi * Real.sin e) * (-xj * Real.sin e) = xi * xj * Real.sin e ^ 2 :=
  Econometrics.ExtremumEstimators.exercise_22_4

/-- Hansen, Exercise 22.4 (identification fails; F6 `exercise_22_4_periodic`): `ρ` is
`2π`-periodic along a coordinate on which `X = 1`. -/
theorem exercise_22_4_periodic {p : ℕ} (y : ℝ) {x : Fin p → ℝ} {i : Fin p} (hxi : x i = 1)
    (θ : Fin p → ℝ) :
    1 - Real.cos (y - x ⬝ᵥ (θ + (2 * Real.pi) • Pi.single i 1)) = 1 - Real.cos (y - x ⬝ᵥ θ) :=
  Econometrics.ExtremumEstimators.exercise_22_4_periodic y hxi θ

end Hansen.MEstimators
