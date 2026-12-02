/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Algebra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Numerical optimization (Hayashi §7.5, pp. 497–500)

Newton–Raphson for M-estimators and Gauss–Newton for GMM, as algebraic facts about the quadratic
approximations the algorithms maximise, plus a local convergence theorem for Newton–Raphson.

* `noptQuad`, `noptNR`, `eq_7_5_3` ((7.5.1)–(7.5.3)): for a symmetric nonsingular `H`, the
  quadratic `Qₙ(θ̂_j) + s'(θ − θ̂_j) + ½(θ − θ̂_j)'H(θ − θ̂_j)` equals its value at
  `θ̂_{j+1} = θ̂_j − H⁻¹s` plus `½(θ − θ̂_{j+1})'H(θ − θ̂_{j+1})`; so `θ̂_{j+1}` maximises it when
  `H` is negative semidefinite (`eq_7_5_3_max`), uniquely when negative definite.
* `nopt_nr_gain` (Review Question 7.5.1): the predicted increase is `−½Δ'HΔ`,
  `Δ = θ̂_{j+1} − θ̂_j`; `nopt_concave_nsd`: a concave `Qₙ` has `v'Hv ≤ 0`.
* `eq_7_5_4` ((7.5.4)–(7.5.5)): `gₙ(θ̂_j) + Gₙ(θ̂_j)(θ − θ̂_j) = v_j − G_jθ`.
* `eq_7_5_6`: `(G_j'ŴG_j)⁻¹G_j'Ŵv_j` maximises `−½(v_j − G_jθ)'Ŵ(v_j − G_jθ)` (symmetric positive
  semidefinite `Ŵ`, `G_j'ŴG_j` nonsingular), by completing the square.
* `eq_7_5_7`: the Gauss–Newton step is `θ̂_j − [−G'ŴG]⁻¹[−G'Ŵgₙ(θ̂_j)]`.
* `nopt_gn_eq_nr` (p. 499): if `gₙ(θ) = a + Bθ` is linear, the gradient of
  `−½gₙ'Ŵgₙ` is `−B'Ŵgₙ(θ)`, its Hessian is `−B'ŴB` (`nopt_gmm_grad`, `nopt_gmm_hess`), and the
  Gauss–Newton step coincides with the Newton–Raphson step.
* `eq_7_5_9`, `eq_7_5_10` ((7.5.8)–(7.5.10)): equations nonlinear in parameters only.
* `nopt_gn_nls` (Review Question 7.5.2, (7.5.11)–(7.5.12)): Gauss–Newton for NLS is OLS on the
  linearised model (Hayashi Ch 1's `eq_1_2_1`).
* `nopt_newton_step`, `nopt_newton_converges`: local quadratic convergence of Newton's method
  for the first-order conditions `sₙ(θ) = 0` (Lipschitz Hessian, bounded inverse), in any real
  Banach space; non-vacuity `nopt_newton_instance`.

Departure: Hayashi states no convergence result ("the algorithm often converges quickly"); the
convergence theorem is an addition, for a root of the score.
-/

namespace Hayashi.ExtremumEstimators

open Matrix Filter Topology Hayashi.FiniteSampleOLS

variable {p K : ℕ}

/-! ### Newton–Raphson -/

/-- Hayashi, (7.5.1), p. 497: the second-order approximation of `Qₙ` around `θ̂_j`,
`Qₙ(θ̂_j) + sₙ(θ̂_j)'(θ − θ̂_j) + ½(θ − θ̂_j)'Hₙ(θ̂_j)(θ − θ̂_j)`. -/
noncomputable def noptQuad (Q : ℝ) (s : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (θj θ : Fin p → ℝ) : ℝ :=
  Q + s ⬝ᵥ (θ - θj) + (1 / 2) * ((θ - θj) ⬝ᵥ (H *ᵥ (θ - θj)))

/-- Hayashi, (7.5.3), p. 498: the Newton–Raphson step `θ̂_{j+1} = θ̂_j − [Hₙ(θ̂_j)]⁻¹sₙ(θ̂_j)`. -/
noncomputable def noptNR (s : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (θj : Fin p → ℝ) :
    Fin p → ℝ :=
  θj - H⁻¹ *ᵥ s

/-- For symmetric `H`, `u'Hv = v'Hu`. -/
theorem nopt_symm {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : Hᵀ = H) (u v : m → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]

/-- Expanding a quadratic form: `(u − D)'H(u − D) = u'Hu − 2D'Hu + D'HD` for symmetric `H`. -/
theorem nopt_expand {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : Hᵀ = H) (u D : m → ℝ) :
    (u - D) ⬝ᵥ (H *ᵥ (u - D)) = u ⬝ᵥ (H *ᵥ u) - 2 * (D ⬝ᵥ (H *ᵥ u)) + D ⬝ᵥ (H *ᵥ D) := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, nopt_symm hH u D]
  ring

/-- **Hayashi, (7.5.1)–(7.5.3)**, pp. 497–498: completing the square. For symmetric nonsingular
`H`, the quadratic approximation (7.5.1) equals its value at the Newton–Raphson point
`θ̂_{j+1}` plus `½(θ − θ̂_{j+1})'H(θ − θ̂_{j+1})`. -/
theorem eq_7_5_3 (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : Hᵀ = H)
    (hdet : H.det ≠ 0) (θj θ : Fin p → ℝ) :
    noptQuad Q s H θj θ = noptQuad Q s H θj (noptNR s H θj) +
      (1 / 2) * ((θ - noptNR s H θj) ⬝ᵥ (H *ᵥ (θ - noptNR s H θj))) := by
  set D := noptNR s H θj - θj with hD
  set u := θ - θj with hu
  have hs : s = -(H *ᵥ D) := by
    simp only [D, noptNR, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, neg_neg]
  have h1 : θ - noptNR s H θj = u - D := by simp only [u, D]; abel
  have e1 := nopt_expand hH u D
  have e2 : s ⬝ᵥ u = -(D ⬝ᵥ (H *ᵥ u)) := by
    rw [hs, neg_dotProduct, dotProduct_comm, nopt_symm hH]
  have e3 : s ⬝ᵥ D = -(D ⬝ᵥ (H *ᵥ D)) := by
    rw [hs, neg_dotProduct, dotProduct_comm]
  simp only [noptQuad]
  rw [← hu, h1, ← hD, e1, e2, e3]
  ring

/-- Hayashi, p. 498: if `H` is negative semidefinite, the Newton–Raphson point maximises the
quadratic approximation (7.5.1); if `H` is negative definite, it is the unique maximiser. -/
theorem eq_7_5_3_max (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : Hᵀ = H)
    (hdet : H.det ≠ 0) (θj : Fin p → ℝ) (hnsd : ∀ v, v ⬝ᵥ (H *ᵥ v) ≤ 0) :
    IsMaxOn (noptQuad Q s H θj) Set.univ (noptNR s H θj) ∧
      ((∀ v, v ≠ 0 → v ⬝ᵥ (H *ᵥ v) < 0) →
        ∀ θ, noptQuad Q s H θj θ = noptQuad Q s H θj (noptNR s H θj) → θ = noptNR s H θj) := by
  refine ⟨fun θ _ => ?_, fun hnd θ he => ?_⟩
  · rw [Set.mem_ofPred_eq, eq_7_5_3 Q s hH hdet θj θ]
    linarith [hnsd (θ - noptNR s H θj)]
  · rw [eq_7_5_3 Q s hH hdet θj θ] at he
    by_contra hne
    have := hnd _ (sub_ne_zero.2 hne)
    linarith

/-- Hayashi, Review Question 7.5.1 (p. 500), the hint: with the Newton–Raphson step
`Δ = θ̂_{j+1} − θ̂_j`, the predicted change `s'Δ + ½Δ'HΔ` equals `−½Δ'HΔ`, which is `≥ 0` when
`H` is negative semidefinite. -/
theorem nopt_nr_gain (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ}
    (hdet : H.det ≠ 0) (θj : Fin p → ℝ) :
    noptQuad Q s H θj (noptNR s H θj) - Q =
      -(1 / 2) * ((noptNR s H θj - θj) ⬝ᵥ (H *ᵥ (noptNR s H θj - θj))) := by
  set D := noptNR s H θj - θj with hD
  have hs : s = -(H *ᵥ D) := by
    simp only [D, noptNR, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, neg_neg]
  have e3 : s ⬝ᵥ D = -(D ⬝ᵥ (H *ᵥ D)) := by
    rw [hs, neg_dotProduct, dotProduct_comm]
  simp only [noptQuad]
  rw [← hD, e3]
  ring

/-- Hayashi, Review Question 7.5.1: if `Qₙ` is concave, its Hessian is negative semidefinite: for
every direction `v`, if the second derivative of `t ↦ Qₙ(θ + tv)` at `0` is `v'Hv`, then
`v'Hv ≤ 0` (a concave function of one variable has an antitone derivative). -/
theorem nopt_concave_nsd {Qn : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ Qn)
    (θ v : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ}
    (hd : Differentiable ℝ fun t : ℝ => Qn (θ + t • v))
    (h2 : HasDerivAt (deriv fun t : ℝ => Qn (θ + t • v)) (v ⬝ᵥ (H *ᵥ v)) 0) :
    v ⬝ᵥ (H *ᵥ v) ≤ 0 := by
  have hg : ConcaveOn ℝ Set.univ fun t : ℝ => Qn (θ + t • v) := by
    refine ⟨convex_univ, fun u _ w _ a b ha hb hab => ?_⟩
    have h1 := hc.2 (Set.mem_univ (θ + u • v)) (Set.mem_univ (θ + w • v)) ha hb hab
    have e : a • (θ + u • v) + b • (θ + w • v) = θ + (a • u + b • w) • v := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul]
      rfl
    rw [e] at h1
    exact h1
  have ha : Antitone (deriv fun t : ℝ => Qn (θ + t • v)) := by
    have := hg.antitoneOn_deriv fun t _ => hd t
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  rw [← h2.deriv]
  exact ha.deriv_nonpos

/-! ### Gauss–Newton -/

/-- **Hayashi, (7.5.4)–(7.5.5)**, p. 498: the linearisation of `gₙ` around `θ̂_j` is
`gₙ(θ̂_j) + Gₙ(θ̂_j)(θ − θ̂_j) = v_j − G_jθ` with `v_j = gₙ(θ̂_j) − Gₙ(θ̂_j)θ̂_j`,
`G_j = −Gₙ(θ̂_j)`. -/
theorem eq_7_5_4 (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ) (θj θ : Fin p → ℝ) :
    g + G *ᵥ (θ - θj) = (g - G *ᵥ θj) - (-G) *ᵥ θ := by
  rw [mulVec_sub, neg_mulVec]
  abel

/-- **Hayashi, (7.5.6)**, p. 498: for symmetric positive semidefinite `Ŵ` with `G_j'ŴG_j`
nonsingular, completing the square:
`(v − G_jθ)'Ŵ(v − G_jθ) = (v − G_jθ*)'Ŵ(v − G_jθ*) + (θ − θ*)'G_j'ŴG_j(θ − θ*)`,
`θ* = (G_j'ŴG_j)⁻¹G_j'Ŵv`; hence `θ*` (the linear GMM estimator) maximises
`−½(v − G_jθ)'Ŵ(v − G_jθ)`. -/
theorem eq_7_5_6 (v : Fin K → ℝ) (Gj : Matrix (Fin K) (Fin p) ℝ) {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) (hdet : (Gjᵀ * W * Gj).det ≠ 0)
    (θ : Fin p → ℝ) :
    (v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)) =
        (v - Gj *ᵥ ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v)))) ⬝ᵥ
          (W *ᵥ (v - Gj *ᵥ ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))))) +
        (θ - (Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))) ⬝ᵥ
          ((Gjᵀ * W * Gj) *ᵥ (θ - (Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v)))) ∧
      IsMaxOn (fun θ => -(1 / 2) * ((v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)))) Set.univ
        ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))) := by
  set A := Gjᵀ * W * Gj
  set θs := A⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))
  have hfoc : A *ᵥ θs = Gjᵀ *ᵥ (W *ᵥ v) := by
    simp only [θs, mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul]
  have hA : ∀ d : Fin p → ℝ, d ⬝ᵥ (A *ᵥ d) = (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (Gj *ᵥ d)) := fun d => by
    simp only [A, ← mulVec_mulVec, dotProduct_mulVec _ Gjᵀ, vecMul_transpose]
  have hcross : ∀ d : Fin p → ℝ,
      (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) = 0 := fun d => by
    have e1 : (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) = d ⬝ᵥ (Gjᵀ *ᵥ (W *ᵥ (v - Gj *ᵥ θs))) := by
      rw [dotProduct_mulVec d Gjᵀ, vecMul_transpose]
    rw [e1, mulVec_sub, mulVec_sub, ← hfoc]
    simp only [A, mulVec_mulVec, Matrix.mul_assoc, sub_self, dotProduct_zero]
  have hsq : ∀ θ, (v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)) =
      (v - Gj *ᵥ θs) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) + (θ - θs) ⬝ᵥ (A *ᵥ (θ - θs)) := by
    intro θ
    have e : v - Gj *ᵥ θ = (v - Gj *ᵥ θs) - Gj *ᵥ (θ - θs) := by
      rw [mulVec_sub]
      abel
    rw [e, nopt_expand hW, hcross, hA]
    ring
  refine ⟨hsq θ, fun θ _ => ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [hsq θ]
  have := hpsd (Gj *ᵥ (θ - θs))
  rw [← hA] at this
  nlinarith

/-- **Hayashi, (7.5.7)**, p. 499: substituting (7.5.5) into (7.5.6), the Gauss–Newton step is
`θ̂_{j+1} = θ̂_j − [−G'ŴG]⁻¹[−G'Ŵgₙ(θ̂_j)]` with `G = Gₙ(θ̂_j)`. -/
theorem eq_7_5_7 (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (hdet : (Gᵀ * W * G).det ≠ 0) (θj : Fin p → ℝ) :
    ((-G)ᵀ * W * (-G))⁻¹ *ᵥ ((-G)ᵀ *ᵥ (W *ᵥ (g - G *ᵥ θj))) =
      θj - (-(Gᵀ * W * G))⁻¹ *ᵥ (-(Gᵀ *ᵥ (W *ᵥ g))) := by
  have hu : IsUnit (Gᵀ * W * G).det := isUnit_iff_ne_zero.2 hdet
  have e1 : (-G)ᵀ * W * (-G) = Gᵀ * W * G := by
    simp [transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  have e2 : (-(Gᵀ * W * G))⁻¹ = -(Gᵀ * W * G)⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hu])
  have hθ : (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ θj))) = θj := by
    calc (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ θj)))
        = ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * G)) *ᵥ θj := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = θj := by rw [nonsing_inv_mul _ hu, one_mulVec]
  rw [e1, e2, transpose_neg, neg_mulVec, mulVec_neg, neg_mulVec, mulVec_neg, mulVec_sub,
    mulVec_sub, mulVec_sub, hθ]
  abel

/-- `(B'z)'h = (Bh)'z`. -/
theorem nopt_transpose {m : Type*} [Fintype m] (B : Matrix m (Fin p) ℝ) (z : m → ℝ)
    (h : Fin p → ℝ) : (Bᵀ *ᵥ z) ⬝ᵥ h = (B *ᵥ h) ⬝ᵥ z := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]

/-- The gradient of the GMM objective with linear moments: along `h`, the derivative of
`θ ↦ −½(a + Bθ)'Ŵ(a + Bθ)` (symmetric `Ŵ`) is `(−B'Ŵ(a + Bθ))'h`. -/
theorem nopt_gmm_grad (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / 2) * ((a + B *ᵥ (θ + t • h)) ⬝ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h)))))
      ((-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ h) 0 := by
  set u := a + B *ᵥ θ
  set c := B *ᵥ h
  have e : (fun t : ℝ => -(1 / 2) * ((a + B *ᵥ (θ + t • h)) ⬝ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) =
      fun t => -(1 / 2) * (u ⬝ᵥ (W *ᵥ u)) - t * (c ⬝ᵥ (W *ᵥ u)) -
        (1 / 2) * t ^ 2 * (c ⬝ᵥ (W *ᵥ c)) := by
    funext t
    have : a + B *ᵥ (θ + t • h) = u + t • c := by
      simp only [u, c, mulVec_add, mulVec_smul]
      abel
    rw [this]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, nopt_symm hW u c]
    ring
  rw [e]
  have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * (u ⬝ᵥ (W *ᵥ u)) - t * (c ⬝ᵥ (W *ᵥ u)) -
      (1 / 2) * t ^ 2 * (c ⬝ᵥ (W *ᵥ c))) (-(c ⬝ᵥ (W *ᵥ u))) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (c ⬝ᵥ (W *ᵥ u))).const_sub
      (-(1 / 2) * (u ⬝ᵥ (W *ᵥ u)))
    have h2 := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).mul_const
      (c ⬝ᵥ (W *ᵥ c))
    convert h1.sub h2 using 1
    · funext t
      simp
    · simp
  convert hd using 1
  rw [neg_dotProduct, nopt_transpose]

/-- The Hessian of the GMM objective with linear moments: along `h`, the derivative of the
directional gradient `θ ↦ (−B'Ŵ(a + Bθ))'k` is `h'(−B'ŴB)k`. -/
theorem nopt_gmm_hess (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h k : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) ⬝ᵥ k)
      (h ⬝ᵥ ((-(Bᵀ * W * B)) *ᵥ k)) 0 := by
  have e : (fun t : ℝ => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) ⬝ᵥ k) =
      fun t => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ k + t * ((-(Bᵀ *ᵥ (W *ᵥ (B *ᵥ h)))) ⬝ᵥ k) := by
    funext t
    simp only [mulVec_add, mulVec_smul, neg_add, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← smul_neg]
    ring
  rw [e]
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const ((-(Bᵀ *ᵥ (W *ᵥ (B *ᵥ h)))) ⬝ᵥ k)).const_add
    ((-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ k)
  convert hd using 1
  · simp
  · simp only [one_mul, neg_mulVec, neg_dotProduct, dotProduct_neg]
    rw [nopt_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm h, nopt_transpose,
      nopt_symm hW]

/-- **Hayashi, p. 499**: "if `gₙ` is linear, … the Gauss–Newton algorithm coincides with the
Newton–Raphson algorithm". For `gₙ(θ) = a + Bθ` and symmetric `Ŵ`, the gradient and Hessian of
`−½gₙ'Ŵgₙ` are `−B'Ŵgₙ(θ)` and `−B'ŴB` (`nopt_gmm_grad`, `nopt_gmm_hess`), and the
Newton–Raphson step (7.5.3) equals the Gauss–Newton step (7.5.6) with `v_j = gₙ(θ̂_j) − Bθ̂_j`,
`G_j = −B`. -/
theorem nopt_gn_eq_nr (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (hdet : (Bᵀ * W * B).det ≠ 0) (θj : Fin p → ℝ) :
    noptNR (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θj)))) (-(Bᵀ * W * B)) θj =
      ((-B)ᵀ * W * (-B))⁻¹ *ᵥ ((-B)ᵀ *ᵥ (W *ᵥ ((a + B *ᵥ θj) - B *ᵥ θj))) := by
  rw [eq_7_5_7 (a + B *ᵥ θj) B W hdet θj]
  rfl

/-- **Hayashi, (7.5.9)**, p. 499: for equations nonlinear in parameters only,
`a(y_t, z_t; θ) = a₀(y_t, z_t) + a₁(y_t, z_t)'α(θ)` ((7.5.8)),
`gₙ(θ) = (1/n)Σ a(y_t, z_t; θ)x_t = (1/n)Σ a₀x_t + [(1/n)Σ x_t a₁']α(θ)`. -/
theorem eq_7_5_9 {n q : ℕ} (x : Fin n → Fin K → ℝ) (a0 : Fin n → ℝ) (a1 : Fin n → Fin q → ℝ)
    (α : Fin q → ℝ) :
    (n : ℝ)⁻¹ • ∑ t, (a0 t + a1 t ⬝ᵥ α) • x t =
      (n : ℝ)⁻¹ • ∑ t, a0 t • x t + ((n : ℝ)⁻¹ • ∑ t, vecMulVec (x t) (a1 t)) *ᵥ α := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mulVec, dotProduct,
    vecMulVec, of_apply, Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Hayashi, (7.5.10)**, p. 499: `Gₙ(θ) = [(1/n)Σ x_t a₁']∂α(θ)/∂θ'`: if `α` has derivative
`A` at `θ`, then `θ ↦ c + Mα(θ)` has derivative `M ∘ A` (with `c = (1/n)Σ a₀x_t`,
`M = (1/n)Σ x_t a₁'`). -/
theorem eq_7_5_10 {q : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin K) (Fin q) ℝ)
    {α : (Fin p → ℝ) → Fin q → ℝ} {A : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)} {θ : Fin p → ℝ}
    (hα : HasFDerivAt α A θ) :
    HasFDerivAt (fun θ => c + M *ᵥ α θ)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp A) θ := by
  have hM := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).hasFDerivAt.comp θ hα
  have := hM.const_add c
  simpa using this

/-- **Hayashi, (7.5.11)**, p. 500: the linear approximation of `φ(x_t; θ)` around `θ̂_j`,
`φ(x_t; θ̂_j) + ∇φ'(θ − θ̂_j) = [φ(x_t; θ̂_j) − ∇φ'θ̂_j] + ∇φ'θ`. -/
theorem eq_7_5_11 (φj : ℝ) (dφ θj θ : Fin p → ℝ) :
    φj + dφ ⬝ᵥ (θ - θj) = (φj - dφ ⬝ᵥ θj) + dφ ⬝ᵥ θ := by
  rw [dotProduct_sub]
  ring

/-- **Hayashi, Review Question 7.5.2** ((7.5.12), p. 500): Gauss–Newton for NLS. With `D` the
`n × p` matrix with rows `∂φ(x_t; θ̂_j)/∂θ'` (`D'D` nonsingular) and `r_t = y_t − φ(x_t; θ̂_j)`,
the maximiser of the linearised objective `−(1/n)Σ[r_t − ∇φ_t'(θ − θ̂_j)]²` is
`θ̂_{j+1} = θ̂_j + [(1/n)Σ∇φ_t∇φ_t']⁻¹(1/n)Σ∇φ_t r_t` (OLS of `r` on `D`, Hayashi Ch 1). -/
theorem nopt_gn_nls {n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin p) ℝ) (hD : (Dᵀ * D).det ≠ 0)
    (r : Fin n → ℝ) (θj : Fin p → ℝ) :
    IsMaxOn (fun θ => -(n : ℝ)⁻¹ * ((r - D *ᵥ (θ - θj)) ⬝ᵥ (r - D *ᵥ (θ - θj)))) Set.univ
        (θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r))) ∧
      θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = θj + olsCoef D r := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ = (n : ℝ) • (Dᵀ * D)⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hn0,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD), one_smul])
  have heq : ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = olsCoef D r := by
    rw [hinv, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul, olsCoef]
  refine ⟨fun θ _ => ?_, by rw [heq]⟩
  simp only [Set.mem_ofPred_eq]
  rw [heq, add_sub_cancel_left]
  have := (eq_1_2_1 D hD r (θ - θj)).2
  simp only [ssr] at this
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  nlinarith

/-! ### Local convergence of Newton's method -/

/-- One Newton step for the first-order conditions `s(θ) = 0` (`s = sₙ`, the score of `Qₙ`,
`H = Hₙ` its derivative): if `s(r) = 0`, `s` has derivative `H(z)` on the segment `[r, x]`
with `‖H(z) − H(x)‖ ≤ L‖z − x‖` there, and `H⁻¹` is a bounded inverse of `H(x)`, then
`‖x − H(x)⁻¹s(x) − r‖ ≤ ‖H(x)⁻¹‖ L ‖x − r‖²`. -/
theorem nopt_newton_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → E}
    {H : E → E →L[ℝ] E} {r x : E} {L M : ℝ} (hL0 : 0 ≤ L) {Hinv : E →L[ℝ] E}
    (hs : ∀ z ∈ segment ℝ r x, HasFDerivAt s (H z) z)
    (hL : ∀ z ∈ segment ℝ r x, ‖H z - H x‖ ≤ L * ‖z - x‖) (hr : s r = 0)
    (hinv : ∀ v, Hinv (H x v) = v) (hM : ‖Hinv‖ ≤ M) :
    ‖(x - Hinv (s x)) - r‖ ≤ M * L * ‖x - r‖ ^ 2 := by
  set φ : E → E := fun z => s z - H x z
  have hφ : ∀ z ∈ segment ℝ r x, HasFDerivWithinAt φ (H z - H x) (segment ℝ r x) z :=
    fun z hz => ((hs z hz).sub (H x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ r x, ‖H z - H x‖ ≤ L * ‖x - r‖ := by
    intro z hz
    have h1 : ‖z - x‖ ≤ ‖r - x‖ := by
      rw [segment_symm] at hz
      exact norm_sub_le_of_mem_segment hz
    calc ‖H z - H x‖ ≤ L * ‖z - x‖ := hL z hz
      _ ≤ L * ‖x - r‖ := by rw [norm_sub_rev r x] at h1; exact mul_le_mul_of_nonneg_left h1 hL0
  have hmvt := (convex_segment r x).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hbound
    (left_mem_segment ℝ r x) (right_mem_segment ℝ r x)
  have e : x - Hinv (s x) - r = Hinv (H x (x - r) - (s x - s r)) := by
    rw [map_sub, hinv, hr, sub_zero]
    abel
  have e2 : H x (x - r) - (s x - s r) = -(φ x - φ r) := by
    simp only [φ, map_sub]
    abel
  rw [e, e2, map_neg, norm_neg]
  calc ‖Hinv (φ x - φ r)‖ ≤ ‖Hinv‖ * ‖φ x - φ r‖ := Hinv.le_opNorm _
    _ ≤ M * (L * ‖x - r‖ * ‖x - r‖) :=
        mul_le_mul hM hmvt (norm_nonneg _) ((norm_nonneg _).trans hM)
    _ = M * L * ‖x - r‖ ^ 2 := by ring

/-- **Local convergence of Newton–Raphson** (Hayashi, p. 498: "the algorithm often converges
quickly"; proved here for a root `r` of the score). Let `s(r) = 0`, let `s` have derivative
`H(z)` on the closed ball `B(r, δ)` with `H` `L`-Lipschitz there, and let the iterates
`x_{k+1} = x_k − H(x_k)⁻¹s(x_k)` use inverses bounded by `M` with `MLδ ≤ ½`. If `x₀ ∈ B(r, δ)`,
then `‖x_k − r‖ ≤ (½)^k δ`, the convergence is quadratic,
`‖x_{k+1} − r‖ ≤ ML‖x_k − r‖²`, and `x_k → r`. -/
theorem nopt_newton_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → E} {H : E → E →L[ℝ] E} {r : E} {δ L M : ℝ} (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hs : ∀ z ∈ Metric.closedBall r δ, HasFDerivAt s (H z) z)
    (hL : ∀ z ∈ Metric.closedBall r δ, ∀ w ∈ Metric.closedBall r δ,
      ‖H z - H w‖ ≤ L * ‖z - w‖)
    (hr : s r = 0) (hq : M * L * δ ≤ 1 / 2) {x : ℕ → E} {Hinv : ℕ → E →L[ℝ] E}
    (hx0 : x 0 ∈ Metric.closedBall r δ) (hstep : ∀ k, x (k + 1) = x k - Hinv k (s (x k)))
    (hinv : ∀ k v, Hinv k (H (x k) v) = v) (hM : ∀ k, ‖Hinv k‖ ≤ M) :
    (∀ k, ‖x k - r‖ ≤ (1 / 2) ^ k * δ) ∧
      (∀ k, ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2) ∧ Tendsto x atTop (𝓝 r) := by
  have hδ : 0 ≤ δ := by
    have := Metric.mem_closedBall.1 hx0
    exact dist_nonneg.trans this
  have hstep' : ∀ k, x k ∈ Metric.closedBall r δ →
      ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2 := by
    intro k hk
    have hseg : segment ℝ r (x k) ⊆ Metric.closedBall r δ :=
      (convex_closedBall r δ).segment_subset (Metric.mem_closedBall_self hδ) hk
    rw [hstep k]
    exact nopt_newton_step hL0 (fun z hz => hs z (hseg hz))
      (fun z hz => hL z (hseg hz) (x k) hk) hr (hinv k) (hM k)
  have hgeo : ∀ k, ‖x k - r‖ ≤ (1 / 2) ^ k * δ := by
    intro k
    induction k with
    | zero =>
      simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx0
    | succ k ih =>
      have hk : x k ∈ Metric.closedBall r δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ih.trans (mul_le_of_le_one_left hδ (pow_le_one₀ (by norm_num) (by norm_num)))
      have h1 := hstep' k hk
      have hn : ‖x k - r‖ ≤ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hk
        exact hk
      calc ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2 := h1
        _ ≤ M * L * δ * ‖x k - r‖ := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn (mul_nonneg hM0 hL0)) (norm_nonneg _)
        _ ≤ 1 / 2 * ((1 / 2) ^ k * δ) :=
          mul_le_mul hq ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2) ^ (k + 1) * δ := by ring
  refine ⟨hgeo, fun k => hstep' k ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hgeo k).trans (mul_le_of_le_one_left hδ (pow_le_one₀ (by norm_num) (by norm_num)))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) hgeo ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const δ
    simpa using this

/-- Non-vacuity of `nopt_newton_converges`: for `Qₙ(θ) = −θ²/2` on `ℝ` (score `s(θ) = −θ`,
Hessian `−1`, root `0`), Newton–Raphson from `θ₀ = 1` reaches `0` in one step, and all
hypotheses hold with `δ = 1`, `L = 0`, `M = 1`. -/
theorem nopt_newton_instance :
    ∃ (s : ℝ → ℝ) (H : ℝ → ℝ →L[ℝ] ℝ) (x : ℕ → ℝ) (Hinv : ℕ → ℝ →L[ℝ] ℝ),
      (∀ z ∈ Metric.closedBall (0 : ℝ) 1, HasFDerivAt s (H z) z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℝ) 1, ∀ w ∈ Metric.closedBall (0 : ℝ) 1,
        ‖H z - H w‖ ≤ 0 * ‖z - w‖) ∧ s 0 = 0 ∧ x 0 ∈ Metric.closedBall (0 : ℝ) 1 ∧
      (∀ k, x (k + 1) = x k - Hinv k (s (x k))) ∧ (∀ k v, Hinv k (H (x k) v) = v) ∧
      (∀ k, ‖Hinv k‖ ≤ 1) ∧ Tendsto x atTop (𝓝 0) := by
  refine ⟨fun z => -z, fun _ => -ContinuousLinearMap.id ℝ ℝ, fun k => if k = 0 then 1 else 0,
    fun _ => -ContinuousLinearMap.id ℝ ℝ, fun z _ => (hasFDerivAt_id z).neg,
    fun z _ w _ => by simp, by simp, by simp, fun k => ?_, fun k v => by simp, fun k => ?_, ?_⟩
  · simp
  · rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
    simp [Nat.one_le_iff_ne_zero.1 hk]

end Hayashi.ExtremumEstimators
