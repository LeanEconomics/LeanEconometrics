/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMEstimators.Consistency
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Asymptotic distribution of m-estimators (Hansen §§22.6–22.7, 22.9)

Hansen, *Econometrics* (2022), §§22.6–22.7, pp. 765–767, and the proof of Theorem 22.4 in §22.9,
pp. 769–770. Theorem 22.4 is proved once in F6 (`Econometrics.ExtremumEstimators.theorem_22_4`,
from Hayashi's Proposition 7.8; proposal decision 1).

* (22.1)–(22.2): the sample score is the average of the scores, `ψₙ(θ) = (1/n) Σ ψᵢ(θ)`
  (`eq_22_psi_n`); at an interior minimiser `0 = ψₙ(θ̂)` (`eq_22_foc`, footnote 2);
  `√n ψₙ(θ₀) = n^{-1/2} Σ ψᵢ` (`eq_22_2`).
* (22.3): `E ψ(Y, X, θ₀) = 0` (`eq_22_3`, F6).
* **Theorem 22.4** (`theorem_22_4`, F6) for i.i.d. data, with Assumption 4 (Lipschitz scores)
  replaced by a continuously differentiable score with dominated derivative (F6 corrections 27:
  Hansen's route through stochastic equicontinuity, PSE Theorem 18.5, is the deferred
  empirical-process step, proposal decision 6). Such a score satisfies Assumption 4 with
  `B(Y, X)` the derivative bound (`theorem_22_4_lipschitz`). Non-vacuity:
  `theorem_22_4_instance` (F6).
* p. 766, the ML case: `Q = Ω` gives `V = Q⁻¹ = Ω⁻¹` (`theorem_22_4_ml`); the information
  matrix equality itself (conditional form, F6 `exercise_7_2_b`) is `ml_information_equality`.
* Proof of Theorem 22.4 (pp. 769–770): footnote 3's row-wise mean value expansion
  (`footnote_3`, and `footnote_3_single_false`: one common mean value is false, F6
  `footnote_10`); the decomposition `√n ψ(θ̂) = −vₙ(θ₀) + rₙ` (`theorem_22_4_decomp`); and the
  step `rₙ = vₙ(θ₀) − vₙ(θ̂) = o_p(1)` from asymptotic equicontinuity (22.6) and consistency
  (22.7) (`theorem_22_4_rn`, with `IsAsympEquicontinuousAt` and the instance
  `isAsympEquicontinuousAt_location`). That (22.6) follows from Assumption 4 is PSE Theorem 18.5
  (deferred).
* **Theorems 22.5–22.6** (p. 767): deferred (proposal decision 6, empirical-process theory).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin)
open Miao.StructuralEstimation (gm_popJac gm_covMat gm_jacobian)

/-! ### (22.1)–(22.3) -/

/-- Hansen, §22.6, p. 765: `ψₙ(θ) = ∂Sₙ(θ)/∂θ = (1/n) Σ ψᵢ(θ)`: if each `ρ(x, ·)` has derivative
`Dρ x θ` at `θ`, then `Sₙ` has derivative `(1/n) Σ_{i<n} Dρ(Wᵢ, θ)` at `θ`. -/
theorem eq_22_psi_n {Ω E : Type*} {p : ℕ} {ρ : E → (Fin p → ℝ) → ℝ}
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {W : ℕ → Ω → E} (n : ℕ) (ω : Ω)
    {θ : Fin p → ℝ} (hd : ∀ x, HasFDerivAt (ρ x) (Dρ x θ) θ) :
    HasFDerivAt (mObjective ρ W n ω) ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dρ (W t ω) θ) θ :=
  (HasFDerivAt.fun_sum (u := Finset.range n) fun t _ => hd (W t ω)).const_mul ((n : ℝ)⁻¹)

/-- Hansen, §22.6 and footnote 2, p. 765: the first-order condition `0 = ψₙ(θ̂)` of the
m-estimator when `θ̂` is an interior point of `Θ` (here: `Θ` is a neighbourhood of `θ̂`). -/
theorem eq_22_foc {Ω E : Type*} {p : ℕ} {ρ : E → (Fin p → ℝ) → ℝ}
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {W : ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {Θ : Set (Fin p → ℝ)} {θh : Fin p → ℝ} (hd : ∀ x, HasFDerivAt (ρ x) (Dρ x θh) θh)
    (hint : Θ ∈ 𝓝 θh) (hmin : IsMinOn (mObjective ρ W n ω) Θ θh) :
    (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dρ (W t ω) θh = 0 :=
  (hmin.isLocalMin hint).hasFDerivAt_eq_zero (eq_22_psi_n n ω hd)

/-- Hansen, (22.2), p. 766: `√n ψₙ(θ₀) = n^{-1/2} Σ ψᵢ`, i.e.
`√n · ((1/n) Σ ψᵢ) = (√n)⁻¹ Σ ψᵢ` (for `n = 0` both sides are `0`). -/
theorem eq_22_2 {F : Type*} [AddCommGroup F] [Module ℝ F] (n : ℕ) (s : F) :
    Real.sqrt n • ((n : ℝ)⁻¹ • s) = (Real.sqrt n)⁻¹ • s := by
  rw [smul_smul]
  congr 1
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
    have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
    have hi : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by rw [← mul_inv, h2]
    rw [hi, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]

/-- Hansen, (22.3), p. 766: since `θ₀` minimises `S(θ) = E ρ(Y, X, θ)`, `0 = ψ(θ₀) = E ψ(Y, X, θ₀)`,
when `∂S/∂θ = E ψ` (an integrable bound on `‖ψ‖` near `θ₀`; F6 `eq_22_3`, corrections 27). -/
theorem eq_22_3 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₀ : Ω → E} {p : ℕ}
    {ρ : E → (Fin p → ℝ) → ℝ} {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ}
    {r : ℝ} (hr : 0 < r) (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρ (W₀ ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W₀ ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W₀ ω) θ‖ ≤ b ω)
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρ x) (Dρ x θ) θ)
    (hmin : ∀ θ ∈ ball θ₀ r, ∫ ω, ρ (W₀ ω) θ₀ ∂P ≤ ∫ ω, ρ (W₀ ω) θ ∂P) (i : Fin p) :
    ∫ ω, Dρ (W₀ ω) θ₀ (Pi.single i 1) ∂P = 0 :=
  Econometrics.ExtremumEstimators.eq_22_3 hr hρi hDm hbi hb hd hmin i

/-! ### Theorem 22.4 -/

/-- **Theorem 22.4** (Hansen, p. 766), for i.i.d. data (F6 `theorem_22_4`). For a measurable
m-estimator `θ̂` consistent for `θ₀` (Theorem 22.1), `θ₀` minimising `S` on `Θ` with
`B(θ₀, r) ⊆ Θ` (Assumption 5), (1) `E‖ψ(θ₀)‖² < ∞`, (2) `Q > 0`, and in place of Assumptions 3–4
a score `ψ = ∂ρ/∂θ` that is differentiable on the ball with Hessian entries continuous and
dominated on `B̄(θ₀, ρ₀)` and `‖ψ‖` dominated on the ball (Hansen's "sufficient condition for
Assumption 3"; F6 corrections 27):
`√n(θ̂ − θ₀) →d N(0, V)`, `V = Q⁻¹ΩQ⁻¹`, `Q = E[∂²ρ(θ₀)/∂θ∂θ']`, `Ω = E[ψψ']`. -/
theorem theorem_22_4 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {ρf : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsMEstimatorMin (mObjective ρf W) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hmin : ∀ θ ∈ Θ, ∫ ω, ρf (W 0 ω) θ₀ ∂P ≤ ∫ ω, ρf (W 0 ω) θ ∂P)
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρf x) (Dρ x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dρ x θ' (Pi.single i 1)) (D2ρ x θ i) θ)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρf (W 0 ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W 0 ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W 0 ω) θ‖ ≤ b ω)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρr : ρ₀ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2ρ x θ) i j) (closedBall θ₀ ρ₀))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, Measurable fun x => gm_jacobian (D2ρ x θ) i j)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, |gm_jacobian (D2ρ x θ) i j| ≤ d x)
    (hsm : Measurable fun x => fun i => Dρ x θ₀ (Pi.single i 1))
    (hL2 : ∀ i, MemLp (fun ω => Dρ (W 0 ω) θ₀ (Pi.single i 1)) 2 P)
    (hQ : (gm_popJac P W D2ρ θ₀).PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 ((gm_popJac P W D2ρ θ₀)⁻¹ *
        (gm_covMat P W fun x i => Dρ x θ₀ (Pi.single i 1)) * (gm_popJac P W D2ρ θ₀)⁻¹)) :=
  Econometrics.ExtremumEstimators.theorem_22_4 hW hθh hθm hcons hmin hr hball hd1 hd2 hρi hDm
    hbi hb hρ₀ hρr hHc hHm hdi hdom hsm hL2 hQ

open Econometrics.ExtremumEstimators (instP instW instM instDm instD2 instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 22.4** (`theorem_22_4`; F6 `theorem_22_4_instance`): i.i.d. fair coin
tosses with `ρ(Y, θ) = 2(Y − θ)²` on `Θ = [0, 1]` (`Q = Ω = 4`). -/
theorem theorem_22_4_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧
    IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      id (fun _ => instP) (multivariateGaussian 0
        ((gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹ *
          (gm_covMat instP instW fun x i => (-instDm x mlbθ₀) (Pi.single i 1)) *
          (gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹)) :=
  Econometrics.ExtremumEstimators.theorem_22_4_instance

/-- Hansen, p. 766 (Assumption 4 and the sufficient condition for Assumption 3): a score that is
differentiable on a ball `B(θ₀, r)` with derivative bounded by `B(Y, X)` there is Lipschitz on
the ball with constant `B(Y, X)`: `‖ψ(θ₁) − ψ(θ₂)‖ ≤ B ‖θ₁ − θ₂‖` (the mean value inequality).
So Theorem 22.4's smooth conditions give Assumption 4 whenever `E B² < ∞`. -/
theorem theorem_22_4_lipschitz {p : ℕ} {ψ : (Fin p → ℝ) → (Fin p → ℝ)}
    {Dψ : (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)} {θ₀ : Fin p → ℝ} {r B : ℝ}
    (hd : ∀ θ ∈ ball θ₀ r, HasFDerivAt ψ (Dψ θ) θ) (hB : ∀ θ ∈ ball θ₀ r, ‖Dψ θ‖ ≤ B)
    {θ₁ θ₂ : Fin p → ℝ} (h₁ : θ₁ ∈ ball θ₀ r) (h₂ : θ₂ ∈ ball θ₀ r) :
    ‖ψ θ₁ - ψ θ₂‖ ≤ B * ‖θ₁ - θ₂‖ :=
  (convex_ball θ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun θ hθ => (hd θ hθ).hasFDerivWithinAt) hB h₂ h₁

/-- Hansen, p. 766: "the leading case is correctly specified maximum likelihood estimation,
where `Q = Ω` so `V = Q⁻¹ = Ω⁻¹`": if `Q = Ω` is invertible, `Q⁻¹ΩQ⁻¹ = Q⁻¹ = Ω⁻¹`. -/
theorem theorem_22_4_ml {p : ℕ} {Q Om : Matrix (Fin p) (Fin p) ℝ} (hQ : IsUnit Q.det)
    (hQΩ : Q = Om) : Q⁻¹ * Om * Q⁻¹ = Q⁻¹ ∧ Q⁻¹ = Om⁻¹ := by
  subst hQΩ
  refine ⟨?_, rfl⟩
  rw [Matrix.nonsing_inv_mul Q hQ, Matrix.one_mul]

/-- Hansen, p. 766, the information matrix equality `Q = Ω` of correctly specified ML, in its
conditional form (F6 `exercise_7_2_b`, Hayashi Analytical Exercise 2(b)): for `ρ = −log f`,
`E[∂²ρ/∂θᵢ∂θⱼ | x] = −∫ Hᵢⱼ f dy` equals `E[ψᵢψⱼ | x] = ∫ sᵢsⱼ f dy` at `θ₀`, where
`s = ∂ log f/∂θ = Df/f` and `H = ∂s/∂θ'`, under integrable bounds on `Df` and `D²f` near `θ₀`. -/
theorem ml_information_equality {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2f : Y → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hpos : ∀ y θ, 0 < f y θ)
    (hdens : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = 1)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    (hD2m : ∀ i, ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => D2f y θ i) ν)
    {b b2 : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hb2i : Integrable b2 ν) (hb2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i, ‖D2f y θ i‖ ≤ b2 y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ)
    (hd2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1)) (D2f y θ i) θ) (i j : Fin p)
    (hss : Integrable (fun y => Df y θ₀ (Pi.single i 1) / f y θ₀ *
      (Df y θ₀ (Pi.single j 1) / f y θ₀) * f y θ₀) ν) :
    -∫ y, ((f y θ₀)⁻¹ • D2f y θ₀ i - (Df y θ₀ (Pi.single i 1) / f y θ₀ * (f y θ₀)⁻¹) •
        Df y θ₀) (Pi.single j 1) * f y θ₀ ∂ν =
      ∫ y, Df y θ₀ (Pi.single i 1) / f y θ₀ * (Df y θ₀ (Pi.single j 1) / f y θ₀) *
        f y θ₀ ∂ν :=
  Econometrics.ExtremumEstimators.exercise_7_2_b hr hpos hdens hDfm hD2m hbi hb hb2i hb2 hd hd2
    i j hss

/-! ### The proof of Theorem 22.4 (§22.9) -/

/-- Hansen, proof of Theorem 22.4 and footnote 3 (p. 770): the mean value expansion of a vector
function is done row by row, `h(x) = h(x₀) + H̄(x − x₀)` with row `i` of `H̄` evaluated at its own
intermediate point `x₀ + sᵢ(x − x₀)`, `sᵢ ∈ [0, 1]` (F6 `eq_7_3_5`). -/
theorem footnote_3 {p q : ℕ} {h : (Fin p → ℝ) → Fin q → ℝ}
    {Dh : (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ} {x₀ : Fin p → ℝ} {r : ℝ}
    (hd : ∀ θ ∈ ball x₀ r, ∀ i, HasFDerivAt (fun θ' => h θ' i) (Dh θ i) θ)
    {x : Fin p → ℝ} (hx : x ∈ ball x₀ r) :
    ∃ s : Fin q → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      h x = h x₀ + (Econometrics.ExtremumEstimators.mvJac Dh x₀ x s).mulVec (x - x₀) :=
  Econometrics.ExtremumEstimators.eq_7_3_5 hd hx

/-- Hansen, footnote 3 (p. 770): "the intermediate value varies by the rows" is necessary: one
common intermediate point is false for vector functions, e.g. `t ↦ (cos t, sin t)` on `[0, 2π]`
(F6 `footnote_10`, F4 `lemma_2_5_mvt_false`). -/
theorem footnote_3_single_false :
    (∀ y : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t)) (-Real.sin y, Real.cos y) y) ∧
      ¬ ∃ y : ℝ, (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) - (Real.cos 0, Real.sin 0) =
        (2 * Real.pi - 0) • (-Real.sin y, Real.cos y) :=
  Econometrics.ExtremumEstimators.footnote_10

/-- Hansen, proof of Theorem 22.4 (p. 770): with `vₙ(θ) = √n(ψₙ(θ) − ψ(θ))` and the sample
first-order condition `ψₙ(θ̂) = 0`, `√n ψ(θ̂) = −vₙ(θ̂) = −vₙ(θ₀) + rₙ`, `rₙ = vₙ(θ₀) − vₙ(θ̂)`. -/
theorem theorem_22_4_decomp {T F : Type*} [AddCommGroup F] [Module ℝ F] (ψn ψ : T → F) (n : ℕ)
    {θ₀ θh : T} (hfoc : ψn θh = 0) :
    Real.sqrt n • ψ θh = -(Real.sqrt n • (ψn θ₀ - ψ θ₀)) +
      (Real.sqrt n • (ψn θ₀ - ψ θ₀) - Real.sqrt n • (ψn θh - ψ θh)) := by
  rw [hfoc, zero_sub, smul_neg]
  abel

/-- Hansen, (22.6), p. 770 (PSE Definition 18.7): `vₙ` is *asymptotically equicontinuous* at
`θ₀`: for all `η, ε > 0` there is `δ > 0` with
`P{sup_{‖θ−θ₀‖≤δ} ‖vₙ(θ₀) − vₙ(θ)‖ > η} ≤ ε` for all large `n` (outer measure; equivalent, over
all `ε`, to Hansen's `lim sup_n P{…} ≤ ε`). -/
def IsAsympEquicontinuousAt {Ω T E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
    [PseudoMetricSpace E] (P : Measure Ω) (v : ℕ → Ω → T → E) (θ₀ : T) : Prop :=
  ∀ η > 0, ∀ ε : ENNReal, 0 < ε → ∃ δ > 0, ∀ᶠ n in atTop,
    P {ω | ∃ θ, dist θ θ₀ ≤ δ ∧ η < dist (v n ω θ₀) (v n ω θ)} ≤ ε

/-- Hansen, proof of Theorem 22.4 (p. 770), the final step: if `vₙ` is asymptotically
equicontinuous at `θ₀` (22.6) and `θ̂ →p θ₀` (22.7), then `rₙ = vₙ(θ₀) − vₙ(θ̂) = o_p(1)`:
`P(‖rₙ‖ ≥ η) ≤ P(sup_{‖θ−θ₀‖≤δ} ‖vₙ(θ₀) − vₙ(θ)‖ > η/2) + P(‖θ̂ − θ₀‖ ≥ δ) ≤ ε/2 + ε/2`. No
measurability of `θ̂` is needed. -/
theorem theorem_22_4_rn {Ω T E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
    [SeminormedAddCommGroup E] {P : Measure Ω} {v : ℕ → Ω → T → E} {θ₀ : T}
    (hv : IsAsympEquicontinuousAt P v θ₀) {θh : ℕ → Ω → T}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) :
    TendstoInMeasure P (fun n ω => v n ω θ₀ - v n ω (θh n ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hcons ⊢
  intro η hη
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hev⟩ := hv (η / 2) (half_pos hη) (ε / 2) hε2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  obtain ⟨N2, hN2⟩ := ENNReal.tendsto_atTop_zero.1 (hcons δ hδ) (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsub : {ω | η ≤ dist (v n ω θ₀ - v n ω (θh n ω)) 0} ⊆
      {ω | ∃ θ, dist θ θ₀ ≤ δ ∧ η / 2 < dist (v n ω θ₀) (v n ω θ)} ∪
        {ω | δ ≤ dist (θh n ω) θ₀} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dist_zero_right, ← dist_eq_norm] at hω
    by_cases hd : dist (θh n ω) θ₀ < δ
    · exact Or.inl ⟨θh n ω, hd.le, by linarith⟩
    · exact Or.inr (not_lt.1 hd)
  calc P {ω | η ≤ dist (v n ω θ₀ - v n ω (θh n ω)) 0}
      ≤ P {ω | ∃ θ, dist θ θ₀ ≤ δ ∧ η / 2 < dist (v n ω θ₀) (v n ω θ)} +
          P {ω | δ ≤ dist (θh n ω) θ₀} := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN1 n (le_of_max_le_left hn)) (hN2 n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

/-- Non-vacuity of (22.6) (`IsAsympEquicontinuousAt`): for the location model
`ρ(Y, θ) = (Y − θ)²` (OLS on an intercept) the empirical process of the scores
`vₙ(θ) = √n(ψₙ(θ) − ψ(θ))`, `ψ(Y, θ) = −2(Y − θ)`, `ψ(θ) = −2(μ − θ)`, does not depend on `θ`, so
it is asymptotically equicontinuous at every `θ₀`, whatever the data. -/
theorem isAsympEquicontinuousAt_location {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (μ θ₀ : ℝ) :
    IsAsympEquicontinuousAt P (fun n ω θ => Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, -2 * (Y t ω - θ) - -2 * (μ - θ))) θ₀ := by
  intro η hη ε hε
  refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
  have hconst : ∀ ω θ, Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, -2 * (Y t ω - θ) - -2 * (μ - θ)) =
      Real.sqrt n * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, -2 * (Y t ω - θ₀) - -2 * (μ - θ₀)) := by
    intro ω θ
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
      ring
  have hempty : {ω | ∃ θ, dist θ θ₀ ≤ 1 ∧ η < dist (Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, -2 * (Y t ω - θ₀) - -2 * (μ - θ₀)))
      (Real.sqrt n * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, -2 * (Y t ω - θ) - -2 * (μ - θ)))} =
      ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro θ _ h
    rw [hconst ω θ, dist_self] at h
    linarith
  rw [hempty, measure_empty]
  exact zero_le

end Hansen.MEstimators
