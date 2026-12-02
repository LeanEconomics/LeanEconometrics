/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Setup
import HAYSingleEquationGMM.Examples

/-!
# Endogeneity (Hansen §§12.2–12.4)

Hansen, *Econometrics* (2022), §§12.2–12.4, pp. 332–336.

* `eq_12_2`: in the structural equation `Y = X'β + e` the linear projection coefficient is
  `β* = E[XX']⁻¹E[XY] = β + E[XX']⁻¹E[Xe]`, so `β* = β` if and only if `E[Xe] = 0` (p. 332);
  the projection coefficient is what least squares estimates (Hansen Ch 7 `eq_7_2`).
* Measurement error (p. 333, `endo_measurement_error`): with `X = Z + u`, `v = e − u'β`,
  `E[Xv] = −βE[u²]` and `β* = β(1 − E[u²]/E[X²])` with `0 ≤ E[u²]/E[X²] < 1`
  (attenuation bias), from Hayashi's errors-in-variables identities (3.2.4)–(3.2.8)
  (`Hayashi.SingleEquationGMM.eq_3_2_8`).
* Supply and demand (pp. 334–335, `endo_supply_demand`): the equilibrium of
  `Q = −β₁P + e₁`, `Q = β₂P + e₂` is `P = (e₁ − e₂)/(β₁ + β₂)`,
  `Q = (β₂e₁ + β₁e₂)/(β₁ + β₂)`, and with `E[ee'] = I₂` the projection coefficient of `Q` on `P`
  is `(β₂ − β₁)/2` (the equal-weight case of Hayashi's (3.1.9), `review_3_1_3`).
* Figure 12.1(b) (`endo_figure_12_1b`): the four equilibria of `Q = P + ε₁`, `Q = 4 − P − ε₂`
  with Rademacher errors lie on a regression line of slope zero.
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k]

/-- Hansen, p. 332: the cross moment `E[Xe]` of the regressors and an error `e`. -/
noncomputable def endoQXe (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k) (e : Ω → ℝ) :
    EuclideanSpace ℝ k :=
  WithLp.toLp 2 fun a => ∫ ω, x 0 ω a * e ω ∂P

omit [DecidableEq k] in
/-- Hansen, p. 332: if `Y = X'β + e` then `E[XY] = E[XX']β + E[Xe]`. -/
theorem endo_qXY_eq {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {e : Ω → ℝ}
    {β : EuclideanSpace ℝ k} (hx : MemLp (x 0) 2 P) (he : MemLp e 2 P)
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω) :
    qXY P y x = mulVecE (sigmaXX P x) β + endoQXe P x e := by
  have hxa : ∀ b, MemLp (fun ω => x 0 ω b) 2 P := fun b => setup_coord_memLp hx b
  ext a
  have hfun : (fun ω => x 0 ω a * y 0 ω) =
      fun ω => (∑ b, x 0 ω a * x 0 ω b * β b) + x 0 ω a * e ω := by
    funext ω
    rw [hy ω, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  have hint : ∀ b, Integrable (fun ω => x 0 ω a * x 0 ω b * β b) P := fun b =>
    ((hxa a).integrable_mul (hxa b)).mul_const _
  have h2 : ∫ ω, x 0 ω a * y 0 ω ∂P =
      (∑ b, (∫ ω, x 0 ω a * x 0 ω b ∂P) * β b) + ∫ ω, x 0 ω a * e ω ∂P := by
    rw [hfun, integral_add (integrable_finsetSum _ fun b _ => hint b)
      (show Integrable (fun ω => x 0 ω a * e ω) P from (hxa a).integrable_mul he),
      integral_finsetSum _ fun b _ => hint b]
    congr 1
    exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _
  simp only [qXY, endoQXe, mulVecE, sigmaXX, PiLp.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  exact h2

/-- **Hansen, §12.2, p. 332**: in the structural equation `Y = X'β + e` (with `E‖X‖² < ∞`,
`E e² < ∞` and `E[XX']` nonsingular) the linear projection coefficient is
`β* = E[XX']⁻¹E[XY] = β + E[XX']⁻¹E[Xe]`; hence `β* = β` if and only if `E[Xe] = 0`
(endogeneity, (12.2), makes the projection coefficient differ from the structural one). -/
theorem eq_12_2 {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {e : Ω → ℝ}
    {β : EuclideanSpace ℝ k} (hx : MemLp (x 0) 2 P) (he : MemLp e 2 P)
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω) (hQ : (sigmaXX P x).det ≠ 0) :
    projCoef P y x = β + mulVecE (sigmaXX P x)⁻¹ (endoQXe P x e) ∧
      (projCoef P y x = β ↔ endoQXe P x e = 0) := by
  have hQu : IsUnit (sigmaXX P x).det := isUnit_iff_ne_zero.2 hQ
  have h1 : projCoef P y x = β + mulVecE (sigmaXX P x)⁻¹ (endoQXe P x e) := by
    rw [projCoef, endo_qXY_eq hx he hy]
    ext a
    simp only [mulVecE, PiLp.add_apply, WithLp.ofLp_add, WithLp.ofLp_toLp, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mulVec, Pi.add_apply]
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro h
    have h2 : mulVecE (sigmaXX P x)⁻¹ (endoQXe P x e) = 0 := by
      have := congrArg (fun v => v - β) h
      simpa using this
    have h3 := congrArg (mulVecE (sigmaXX P x)) h2
    ext a
    have h4 := congrFun (congrArg WithLp.ofLp h3) a
    simpa [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQu] using h4
  · intro h
    rw [h]
    ext a
    simp [mulVecE]

/-- **Hansen, §12.3, p. 333** (measurement error in the regressor, `k = 1`): `Y = Zβ + e`,
`X = Z + u`, with `Z`, `u`, `e` square integrable and mutually uncorrelated (classical
measurement error with `u` independent of `(Z, e)` and mean zero), `E[Z²] > 0`. Then the
error of `Y = Xβ + v`, `v = e − uβ`, satisfies `E[Xv] = −βE[u²]`; the projection coefficient is
`E[XY]/E[X²] = β(1 − E[u²]/E[X²])`; and `0 ≤ E[u²]/E[X²] < 1`, so the projection coefficient
shrinks `β` towards zero (attenuation bias). A corollary of Hayashi's errors-in-variables
identities (`Hayashi.SingleEquationGMM.eq_3_2_8`). -/
theorem endo_measurement_error {Z u e : Ω → ℝ} (hZ : MemLp Z 2 P) (hu : MemLp u 2 P)
    (he : MemLp e 2 P) (hZu : ∫ ω, Z ω * u ω ∂P = 0) (hZe : ∫ ω, Z ω * e ω ∂P = 0)
    (heu : ∫ ω, e ω * u ω ∂P = 0) (β : ℝ) (hZ2 : 0 < ∫ ω, Z ω ^ 2 ∂P) :
    ∫ ω, (Z ω + u ω) * (e ω - β * u ω) ∂P = -β * ∫ ω, u ω ^ 2 ∂P ∧
      (∫ ω, (Z ω + u ω) * (Z ω * β + e ω) ∂P) / ∫ ω, (Z ω + u ω) ^ 2 ∂P =
        β * (1 - (∫ ω, u ω ^ 2 ∂P) / ∫ ω, (Z ω + u ω) ^ 2 ∂P) ∧
      0 ≤ (∫ ω, u ω ^ 2 ∂P) / ∫ ω, (Z ω + u ω) ^ 2 ∂P ∧
      (∫ ω, u ω ^ 2 ∂P) / ∫ ω, (Z ω + u ω) ^ 2 ∂P < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := Hayashi.SingleEquationGMM.eq_3_2_8 hZ hu he hZu hZe heu β
  have hu2 : 0 ≤ ∫ ω, u ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hX2 : 0 < ∫ ω, (Z ω + u ω) ^ 2 ∂P := by rw [h3]; linarith
  have hXY : ∫ ω, (Z ω + u ω) * (Z ω * β + e ω) ∂P = β * ∫ ω, Z ω ^ 2 ∂P := by
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  refine ⟨h1, ?_, div_nonneg hu2 hX2.le, ?_⟩
  · rw [hXY, h3]
    field_simp
    ring
  · rw [div_lt_one hX2, h3]
    linarith

/-- **Hansen, §12.3, pp. 334–335** (supply and demand): if `Q = −β₁P + e₁` and `Q = β₂P + e₂`
with `β₁ + β₂ ≠ 0`, then `P = (e₁ − e₂)/(β₁ + β₂)` and `Q = (β₂e₁ + β₁e₂)/(β₁ + β₂)` (the
inversion of `[1 β₁; 1 −β₂]`), and these solve both equations. -/
theorem endo_supply_demand_solve {b1 b2 e1 e2 p q : ℝ} (hb : b1 + b2 ≠ 0) :
    (q = -b1 * p + e1 ∧ q = b2 * p + e2) ↔
      (p = (e1 - e2) / (b1 + b2) ∧ q = (b2 * e1 + b1 * e2) / (b1 + b2)) := by
  constructor
  · rintro ⟨hd, hs⟩
    have hp : p = (e1 - e2) / (b1 + b2) := by
      field_simp
      linarith
    refine ⟨hp, ?_⟩
    rw [hs, hp]
    field_simp
    ring
  · rintro ⟨hp, hq⟩
    subst hp hq
    constructor <;> field_simp <;> ring

/-- **Hansen, §12.3, p. 335** (simultaneous equations bias): in the supply–demand model with
`E[e] = 0`, `E[ee'] = I₂` (`E[e₁²] = E[e₂²] = 1`, `E[e₁e₂] = 0`) and `β₁ + β₂ ≠ 0`, the
projection coefficient of the equilibrium `Q` on the equilibrium `P` is
`E[PQ]/E[P²] = (β₂ − β₁)/2`, the average of the supply slope `β₂` and the demand slope `−β₁`
(the equal-variance case of Hayashi's (3.1.9), `Hayashi.SingleEquationGMM.review_3_1_3`). -/
theorem endo_supply_demand {e1 e2 : Ω → ℝ} (h1 : MemLp e1 2 P) (h2 : MemLp e2 2 P)
    (v1 : ∫ ω, e1 ω ^ 2 ∂P = 1) (v2 : ∫ ω, e2 ω ^ 2 ∂P = 1) (c12 : ∫ ω, e1 ω * e2 ω ∂P = 0)
    {b1 b2 : ℝ} (hb : b1 + b2 ≠ 0) :
    (∫ ω, (e1 ω - e2 ω) / (b1 + b2) * ((b2 * e1 ω + b1 * e2 ω) / (b1 + b2)) ∂P) /
        (∫ ω, ((e1 ω - e2 ω) / (b1 + b2)) ^ 2 ∂P) = (b2 - b1) / 2 := by
  have i11 : Integrable (fun ω => e1 ω * e1 ω) P := h1.integrable_mul h1
  have i12 : Integrable (fun ω => e1 ω * e2 ω) P := h1.integrable_mul h2
  have i22 : Integrable (fun ω => e2 ω * e2 ω) P := h2.integrable_mul h2
  have v1' : ∫ ω, e1 ω * e1 ω ∂P = 1 := by rw [← v1]; congr 1; funext ω; ring
  have v2' : ∫ ω, e2 ω * e2 ω ∂P = 1 := by rw [← v2]; congr 1; funext ω; ring
  set c := (b1 + b2)⁻¹ ^ 2 with hc
  have hnum : (fun ω => (e1 ω - e2 ω) / (b1 + b2) * ((b2 * e1 ω + b1 * e2 ω) / (b1 + b2))) =
      fun ω => c * (b2 * (e1 ω * e1 ω)) + c * ((b1 - b2) * (e1 ω * e2 ω)) +
        c * (-b1 * (e2 ω * e2 ω)) := by
    funext ω
    simp only [hc]
    field_simp
    ring
  have hden : (fun ω => ((e1 ω - e2 ω) / (b1 + b2)) ^ 2) =
      fun ω => c * (e1 ω * e1 ω) + c * (-2 * (e1 ω * e2 ω)) + c * (e2 ω * e2 ω) := by
    funext ω
    simp only [hc]
    field_simp
    ring
  have hc0 : c ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
  have j11 : Integrable (fun ω => c * (b2 * (e1 ω * e1 ω))) P := (i11.const_mul _).const_mul _
  have j12 : Integrable (fun ω => c * ((b1 - b2) * (e1 ω * e2 ω))) P :=
    (i12.const_mul _).const_mul _
  have j22 : Integrable (fun ω => c * (-b1 * (e2 ω * e2 ω))) P := (i22.const_mul _).const_mul _
  have k11 : Integrable (fun ω => c * (e1 ω * e1 ω)) P := i11.const_mul _
  have k12 : Integrable (fun ω => c * (-2 * (e1 ω * e2 ω))) P := (i12.const_mul _).const_mul _
  have k22 : Integrable (fun ω => c * (e2 ω * e2 ω)) P := i22.const_mul _
  rw [hnum, hden, integral_add (show Integrable (fun ω => c * (b2 * (e1 ω * e1 ω)) +
      c * ((b1 - b2) * (e1 ω * e2 ω))) P from j11.add j12) j22, integral_add j11 j12,
    integral_add (show Integrable (fun ω => c * (e1 ω * e1 ω) +
      c * (-2 * (e1 ω * e2 ω))) P from k11.add k12) k22, integral_add k11 k12]
  simp only [integral_const_mul, v1', v2', c12]
  field_simp
  ring

/-- The Rademacher errors `ε ∈ {+1, −1}` of Figure 12.1(b). -/
def endoSign : Fin 2 → ℝ := ![1, -1]

/-- **Hansen, Figure 12.1(b), p. 335**: with supply `Q = P + ε₁` and demand
`Q = 4 − P − ε₂` and Rademacher errors, the four equilibria are
`P = (4 − ε₁ − ε₂)/2`, `Q = (4 + ε₁ − ε₂)/2` (they solve both equations), and the least squares
line through the four equally likely points has slope zero:
`Σ(P − P̄)(Q − Q̄) = 0` with `Σ(P − P̄)² = 2 > 0`. -/
theorem endo_figure_12_1b :
    (∀ i j : Fin 2,
      (4 + endoSign i - endoSign j) / 2 = (4 - endoSign i - endoSign j) / 2 + endoSign i ∧
      (4 + endoSign i - endoSign j) / 2 = 4 - (4 - endoSign i - endoSign j) / 2 - endoSign j) ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      ((4 - endoSign i - endoSign j) / 2 - 2) * ((4 + endoSign i - endoSign j) / 2 - 2)) = 0 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ((4 - endoSign i - endoSign j) / 2 - 2) ^ 2) = 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (4 - endoSign i - endoSign j) / 2) / 4 = 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (4 + endoSign i - endoSign j) / 2) / 4 = 2 := by
  refine ⟨fun i j => ⟨by ring, by ring⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, endoSign] <;> norm_num

end Hansen.InstrumentalVariables
