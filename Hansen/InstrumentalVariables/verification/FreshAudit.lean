import HANAsymptoticLeastSquares.Setup
import HAYSingleEquationGMM.Examples
import HAYSingleEquationGMM.Instance
import HAYSingleEquationGMM.Identification
import HAYSingleEquationGMM.TwoSLS
import HANLeastSquaresAlgebra.Partitioned
import HANHypothesisTesting.TTests
import HAYMaximumLikelihoodExamples.LIML
import EMFMatrixAlgebra.GenEigen
import HAYSingleEquationGMM.Homoskedasticity
import HAYSingleEquationGMM.EstimatingS
import HAYSingleEquationGMM.Testing
import HANAsymptoticLeastSquares.Functions
import EMFMatrixAlgebra.Loewner
import HANNormalRegression.LikelihoodRatio
import HANNormalRegression.Distributions
import EMFMatrixAlgebra.Idempotent
import HAYSingleEquationGMM.CTest
import HANConditionalExpectation.Applications
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import HAYSingleEquationGMM.WeakIV
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Instruments, the reduced form and identification (Hansen §§12.5, 12.7–12.8)

Hansen, *Econometrics* (2022), §12.5, pp. 336–337, §12.7, pp. 339–340, §12.8, p. 340.

The data are the sequence `(Yᵢ, Xᵢ, Zᵢ)` of Hayashi's single-equation GMM project, in its
order: `Y` the dependent variable, `X ∈ ℝᵏ` the regressors (Hayashi's `zᵢ`), `Z ∈ ℝˡ` the
instruments (Hayashi's `xᵢ`), so that `E[ZX'] = sigmaXZ P Z X` and `E[ZZ'] = sigmaXX P Z`.

* **Definition 12.1** (`IsInstrument`): `E[Ze] = 0`, `E[ZZ'] > 0`, `rank E[ZX'] = k`; jointly
  satisfiable with an endogenous regressor, over-identified (`ident_instance_over`).
* The reduced form (12.10)–(12.17): with `X = (Z₁, Y₂)` and `Z = (Z₁, Z₂)`,
  `Γ̄ = [I Γ₁₂; 0 Γ₂₂]` (`gammaBar`), `E[ZZ']⁻¹E[ZX'] = Γ̄` (`ident_gammaBar_eq`), and
  `λ = E[ZZ']⁻¹E[ZY₁] = Γ̄β`, i.e. `λ₁ = β₁ + Γ₁₂β₂`, `λ₂ = Γ₂₂β₂` ((12.14)–(12.16),
  `eq_12_16`, `ident_lambda_eq`).
* Identification (§12.8): `β` is the unique solution of `λ = Γ̄β` iff `rank Γ̄ = k` (12.22)
  (`eq_12_22`, Hayashi's `ident_unique_iff`), iff `rank E[ZX'] = k` (12.23)
  (`ident_rank_eq`), iff `rank Γ₂₂ = k₂` (`ident_rank_gammaBar_iff`); the explicit solutions
  `β = (Γ̄'Γ̄)⁻¹Γ̄'λ`, `β₂ = (Γ₂₂'Γ₂₂)⁻¹Γ₂₂'λ₂`, `β₁ = λ₁ − Γ₁₂β₂`, and `β₂ = Γ₂₂⁻¹λ₂` when
  `ℓ₂ = k₂` (`ident_solution`, `ident_solution_just`); the order condition `ℓ ≥ k`
  (Hayashi `eq_3_3_5`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Definition 12.1 -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Definition 12.1** (p. 336): the `ℓ × 1` random vector `Z` is an instrumental
variable for `Y = X'β + e` if (12.5) `E[Ze] = 0`, (12.6) `E[ZZ'] > 0` and (12.7)
`rank E[ZX'] = k`, with `e = Y − X'β`. -/
structure IsInstrument : Prop where
  /-- (12.5): `E[Ze] = 0`. -/
  orth : ∀ a, ∫ ω, Z 0 ω a * olsErr y X β 0 ω ∂P = 0
  /-- (12.6): `E[ZZ'] > 0`. -/
  posDef : (sigmaXX P Z).PosDef
  /-- (12.7): `rank E[ZX'] = k`. -/
  rank : (sigmaXZ P Z X).rank = Fintype.card k

/-- `E[ZZ'] = I₂` in Hayashi's Gaussian design. -/
theorem ident_ginst_sigmaXX : sigmaXX ginstP ginstX = 1 := by
  have := ginst_isProb
  have h00 : ∫ ω, ginstX 0 ω 0 * ginstX 0 ω 0 ∂ginstP = 1 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstX 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  have h01 : ∫ ω, ginstX 0 ω 0 * ginstX 0 ω 1 ∂ginstP = 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 0 * ginstX 0 ω 1) = ginstMono 0 1 1 0 := by
      funext ω; simp [ginstX, ginstMono]
    rw [e, ginst_E, ginst_m0, ginst_m1]
    simp
  have h10 : ∫ ω, ginstX 0 ω 1 * ginstX 0 ω 0 ∂ginstP = 0 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstX 0 ω 0) = ginstMono 0 1 1 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m1]
    simp
  have h11 : ∫ ω, ginstX 0 ω 1 * ginstX 0 ω 1 ∂ginstP = 1 := by
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX 0 ω 1 * ginstX 0 ω 1) = ginstMono 0 0 2 0 := by
      funext ω; simp [ginstX, ginstMono]; ring
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  rw [← Matrix.one_fin_two.symm]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [sigmaXX, h00, h01, h10, h11]

/-- **Definition 12.1** is satisfiable with an endogenous regressor and `ℓ > k`: in Hayashi's
Gaussian design (`yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`, `Zᵢ = (ξᵢ, ζᵢ)`, `β = 0`) `Z` is an instrument
(`ℓ = 2 > k = 1`), while the regressor is endogenous: `E[Xe] = E[(ξ + ε)ε] = 1 ≠ 0`. -/
theorem ident_instance_over :
    IsInstrument ginstP ginstY ginstZ ginstX 0 ∧
      ∫ ω, ginstZ 0 ω 0 * olsErr ginstY ginstZ 0 0 ω ∂ginstP = 1 := by
  have := ginst_isProb
  obtain ⟨h, -, -, -⟩ := ginst_over
  refine ⟨⟨fun a => h.orthogonality 0 a, ?_, h.rank⟩, ?_⟩
  · rw [ident_ginst_sigmaXX]
    exact Matrix.PosDef.one
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstZ 0 ω 0 * olsErr ginstY ginstZ 0 0 ω) =
        fun ω => ginstMono 1 1 0 0 ω + ginstMono 2 0 0 0 ω := by
      funext ω; simp [ginstZ, ginst_err, ginstMono]; ring
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
      ginst_m0, ginst_m1, ginst_m2]
    norm_num

/-! ### The reduced form -/

variable {k₁ k₂ l₂ : Type*} [Fintype k₁] [Fintype k₂] [Fintype l₂] [DecidableEq k₁]
  [DecidableEq k₂] [DecidableEq l₂]

/-- Hansen, (12.16), p. 339: `Γ̄ = [I_{k₁} Γ₁₂; 0 Γ₂₂]`, rows indexed by `Z = (Z₁, Z₂)` and
columns by `X = (Z₁, Y₂)`. -/
def gammaBar (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) :
    Matrix (k₁ ⊕ l₂) (k₁ ⊕ k₂) ℝ :=
  fromBlocks 1 G12 0 G22

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- Hansen, (12.14)–(12.16), p. 339: `λ = Γ̄β` reads `λ₁ = β₁ + Γ₁₂β₂` and `λ₂ = Γ₂₂β₂`. -/
theorem eq_12_16 (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) :
    gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim (β₁ + G12 *ᵥ β₂) (G22 *ᵥ β₂) := by
  rw [gammaBar, fromBlocks_mulVec]
  simp [Function.comp_def]

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, (12.11) and (12.16), pp. 339–340: since `X₁ = Z₁`,
`E[ZX'] = [E[ZZ₁'], E[ZY₂']]`, and `E[ZZ']⁻¹E[ZX'] = Γ̄` with
`Γ = E[ZZ']⁻¹E[ZY₂'] = [Γ₁₂; Γ₂₂]`. -/
theorem ident_gammaBar_eq (Qzz : Matrix (k₁ ⊕ l₂) (k₁ ⊕ l₂) ℝ) (hQ : Qzz.det ≠ 0)
    (Qzy : Matrix (k₁ ⊕ l₂) k₂ ℝ) :
    Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy =
      gammaBar ((Qzz⁻¹ * Qzy).submatrix Sum.inl id) ((Qzz⁻¹ * Qzy).submatrix Sum.inr id) := by
  have hI : Qzz⁻¹ * Qzz = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ)
  ext i j
  rcases j with j | j
  · have h1 : (Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy) i (Sum.inl j) =
        (Qzz⁻¹ * Qzz) i (Sum.inl j) := by
      simp [Matrix.mul_apply, fromCols]
    rw [h1, hI]
    rcases i with i | i <;> simp [gammaBar, Matrix.one_apply]
  · have h1 : (Qzz⁻¹ * fromCols (Qzz.submatrix id Sum.inl) Qzy) i (Sum.inr j) =
        (Qzz⁻¹ * Qzy) i j := by
      simp [Matrix.mul_apply, fromCols]
    rw [h1]
    rcases i with i | i <;> simp [gammaBar]

omit [DecidableEq k₂] in
/-- Hansen, (12.13) and (12.16), pp. 339–340: with `E[ZY₁] = E[ZX']β` (that is, `E[Ze] = 0`),
the reduced-form coefficient `λ = E[ZZ']⁻¹E[ZY₁]` equals `Γ̄β`. -/
theorem ident_lambda_eq (Qzz : Matrix (k₁ ⊕ l₂) (k₁ ⊕ l₂) ℝ) (hQ : Qzz.det ≠ 0)
    (Qzy : Matrix (k₁ ⊕ l₂) k₂ ℝ) (β : k₁ ⊕ k₂ → ℝ) :
    Qzz⁻¹ *ᵥ (fromCols (Qzz.submatrix id Sum.inl) Qzy *ᵥ β) =
      gammaBar ((Qzz⁻¹ * Qzy).submatrix Sum.inl id) ((Qzz⁻¹ * Qzy).submatrix Sum.inr id) *ᵥ β := by
  rw [Matrix.mulVec_mulVec, ident_gammaBar_eq Qzz hQ Qzy]

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- `Γ̄v = 0` iff `v₁ + Γ₁₂v₂ = 0` and `Γ₂₂v₂ = 0`; hence `Γ̄` is injective iff `Γ₂₂` is. -/
theorem ident_gammaBar_injective_iff (G12 : Matrix k₁ k₂ ℝ)
    (G22 : Matrix l₂ k₂ ℝ) :
    Function.Injective (gammaBar G12 G22).mulVec ↔ Function.Injective G22.mulVec := by
  constructor
  · intro h u v huv
    have h1 := @h (Sum.elim (-(G12 *ᵥ u)) u) (Sum.elim (-(G12 *ᵥ v)) v) (by
      rw [eq_12_16, eq_12_16, huv]
      simp)
    funext j
    exact congrFun h1 (Sum.inr j)
  · intro h u v huv
    have hu : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by
      funext i; rcases i <;> rfl
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      funext i; rcases i <;> rfl
    rw [hu, hv, eq_12_16, eq_12_16] at huv
    have h2 : G22 *ᵥ (u ∘ Sum.inr) = G22 *ᵥ (v ∘ Sum.inr) := by
      funext j; exact congrFun huv (Sum.inr j)
    have h3 := h h2
    have h4 : u ∘ Sum.inl + G12 *ᵥ (u ∘ Sum.inr) = v ∘ Sum.inl + G12 *ᵥ (v ∘ Sum.inr) := by
      funext j; exact congrFun huv (Sum.inl j)
    rw [h3] at h4
    have h5 := add_right_cancel h4
    rw [hu, hv, h3, h5]

omit [Fintype l₂] [DecidableEq k₂] [DecidableEq l₂] in
/-- Hansen, p. 340: `rank Γ̄ = k` if and only if `rank Γ₂₂ = k₂` ("by the upper-diagonal
structure of `Γ̄`"): identification rests on `Γ₂₂`. -/
theorem ident_rank_gammaBar_iff [Finite l₂] (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ) :
    (gammaBar G12 G22).rank = Fintype.card (k₁ ⊕ k₂) ↔ G22.rank = Fintype.card k₂ := by
  rw [loewner_rank_eq_card_iff_injective, loewner_rank_eq_card_iff_injective,
    ident_gammaBar_injective_iff]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hansen, (12.22), p. 340: `β` is the unique solution of `λ = Γβ` if and only if
`rank Γ = k` (Hayashi's `ident_unique_iff`). -/
theorem eq_12_22 [Finite l] (G : Matrix l k ℝ) {β : k → ℝ} {lam : l → ℝ} (h : G *ᵥ β = lam) :
    (∀ b, G *ᵥ b = lam → b = β) ↔ G.rank = Fintype.card k :=
  ident_unique_iff G h

omit [DecidableEq k] in
/-- Hansen, (12.23), p. 340: with `E[ZZ']` nonsingular, `rank E[ZX'] = rank Γ` for
`Γ = E[ZZ']⁻¹E[ZX']`, so (12.22) and (12.23) are equivalent. -/
theorem ident_rank_eq (Qzz : Matrix l l ℝ) (hQ : Qzz.det ≠ 0)
    (Qzx : Matrix l k ℝ) : (Qzz⁻¹ * Qzx).rank = Qzx.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det _ _
    (by rw [Matrix.det_nonsing_inv]; exact (isUnit_iff_ne_zero.2 hQ).ringInverse)

omit [DecidableEq l] in
/-- Hansen, p. 340 (least squares on `λ = Γβ`): if `rank Γ = k` then `Γ'Γ` is nonsingular and
`β = (Γ'Γ)⁻¹Γ'λ`. -/
theorem ident_solution_ls (G : Matrix l k ℝ) (hG : G.rank = Fintype.card k) (β : k → ℝ) :
    (Gᵀ * G).det ≠ 0 ∧ (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ (G *ᵥ β)) = β := by
  have hd : (Gᵀ * G).det ≠ 0 := by
    rw [← basic_rank_eq_card_iff, rank_transpose_mul_self, hG]
  refine ⟨hd, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Gᵀ * G)⁻¹ Gᵀ G,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]

omit [DecidableEq l₂] in
/-- Hansen, p. 340: if `rank Γ₂₂ = k₂` and `λ = Γ̄β`, then `β₂ = (Γ₂₂'Γ₂₂)⁻¹Γ₂₂'λ₂` and
`β₁ = λ₁ − Γ₁₂β₂`. -/
theorem ident_solution (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix l₂ k₂ ℝ)
    (hG : G22.rank = Fintype.card k₂) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) (lam1 : k₁ → ℝ)
    (lam2 : l₂ → ℝ) (h : gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim lam1 lam2) :
    β₂ = (G22ᵀ * G22)⁻¹ *ᵥ (G22ᵀ *ᵥ lam2) ∧ β₁ = lam1 - G12 *ᵥ β₂ := by
  rw [eq_12_16] at h
  have h1 : β₁ + G12 *ᵥ β₂ = lam1 := by funext j; exact congrFun h (Sum.inl j)
  have h2 : G22 *ᵥ β₂ = lam2 := by funext j; exact congrFun h (Sum.inr j)
  refine ⟨?_, by rw [← h1]; abel⟩
  rw [← h2, (ident_solution_ls G22 hG β₂).2]

omit [DecidableEq k₁] [DecidableEq l₂] in
/-- Hansen, p. 340, the just-identified case `ℓ₂ = k₂`: `β₂ = Γ₂₂⁻¹λ₂`,
`β₁ = λ₁ − Γ₁₂Γ₂₂⁻¹λ₂`. -/
theorem ident_solution_just [DecidableEq k₁] (G12 : Matrix k₁ k₂ ℝ) (G22 : Matrix k₂ k₂ ℝ)
    (hG : G22.det ≠ 0) (β₁ : k₁ → ℝ) (β₂ : k₂ → ℝ) (lam1 : k₁ → ℝ) (lam2 : k₂ → ℝ)
    (h : gammaBar G12 G22 *ᵥ Sum.elim β₁ β₂ = Sum.elim lam1 lam2) :
    β₂ = G22⁻¹ *ᵥ lam2 ∧ β₁ = lam1 - G12 *ᵥ (G22⁻¹ *ᵥ lam2) := by
  rw [eq_12_16] at h
  have h1 : β₁ + G12 *ᵥ β₂ = lam1 := by funext j; exact congrFun h (Sum.inl j)
  have h2 : G22 *ᵥ β₂ = lam2 := by funext j; exact congrFun h (Sum.inr j)
  have hb : β₂ = G22⁻¹ *ᵥ lam2 := by
    rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG),
      Matrix.one_mulVec]
  refine ⟨hb, ?_⟩
  rw [← hb, ← h1]
  abel

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The IV and 2SLS estimators: algebra (Hansen §§12.9–12.12, 12.25)

Hansen, *Econometrics* (2022), §§12.9–12.12, pp. 341–347, and §12.25, pp. 363–364. Data
matrices: `Z` (`n × ℓ` instruments), `X` (`n × k` regressors), `y` (`n × 1`), for an arbitrary
finite observation type `m`. Projection and annihilator matrices are F1's `projMat`, `annMat`.

* The IV estimator `β̂_iv = (Z'X)⁻¹Z'Y` (12.24) (`ivData`, sample-moment form `eq_12_24`);
  indirect least squares `Γ̂⁻¹λ̂ = β̂_iv` (`est_ils_eq_iv`); `Z'ê = 0` (12.25) (`eq_12_25`).
* The demeaned representation (12.26) (`eq_12_26`): any solution `(β, α)` of the IV normal
  equations with an intercept has `α = Ȳ − X̄'β` and
  `Σ(Zᵢ − Z̄)(Xᵢ − X̄)'β = Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)`.
* The Wald estimator (12.28) equals the IV slope (`eq_12_28`), with Hansen's intermediate
  identity `Ȳ₁ − Ȳ = (1 − Z̄)(Ȳ₁ − Ȳ₀)` (`est_wald_step`).
* 2SLS (12.29)–(12.31) (`tslsData`): the reduced-form form `(Γ̂'Z'ZΓ̂)⁻¹Γ̂'Z'Y` (`eq_12_29`),
  the sample-moment (GMM) form (`est_tsls_gmm`, Hayashi `eq_3_8_3'`), the just-identified case
  `β̂_2sls = β̂_iv` (`est_tsls_just`, Hayashi `eq_3_4_4`), the IV and two-stage forms with
  `X̂ = P_ZX = ZΓ̂` (`est_fitted_eq`, Hayashi `eq_3_8_12`, `tsls_two_regressions`),
  `X̂₁ = Z₁` (Hayashi `tsls_predetermined`), the FWL form
  `β̂₂ = (Y₂'(P_Z − P₁)Y₂)⁻¹Y₂'(P_Z − P₁)Y₁` (`est_tsls_fwl`), `P_Z = P₁ + P₂` with
  `Z̃₂ = M₁Z₂` and (12.32) (`est_projMat_split`, `eq_12_32`), and `X̂'ê = 0`
  (`est_fitted_resid`).
* Clustered dependence (§12.25): `β̂_2sls − β = (X'P_ZX)⁻¹X'Z(Z'Z)⁻¹ Σ_g Z_g'e_g`
  (`est_cluster`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM
open Hansen.LeastSquaresAlgebra Econometrics.Asymptotics

variable {m k l : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype l]
  [DecidableEq l]

/-! ### The IV estimator -/

/-- Hansen, (12.24), p. 341: the IV estimator `β̂_iv = (Z'X)⁻¹Z'Y` (just identified, `ℓ = k`). -/
noncomputable def ivData (Z X : Matrix m k ℝ) (y : m → ℝ) : k → ℝ :=
  (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ y)

omit [DecidableEq m] in
/-- Hansen, (12.24), p. 341: the sample-moment form `((1/n)Σ ZᵢXᵢ')⁻¹((1/n)Σ ZᵢYᵢ)` equals
`(Z'X)⁻¹Z'Y` (any scaling `c ≠ 0`). -/
theorem eq_12_24 (Z X : Matrix m k ℝ) (y : m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • (Zᵀ * X))⁻¹ *ᵥ (c • (Zᵀ *ᵥ y)) = ivData Z X y := by
  rw [Hansen.HypothesisTesting.ttest_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ivData]

omit [DecidableEq m] in
/-- Hansen, p. 341 (indirect least squares): with `Γ̂ = (Z'Z)⁻¹Z'X` and `λ̂ = (Z'Z)⁻¹Z'Y`
((12.18)–(12.19)), `β̂_ils = Γ̂⁻¹λ̂ = (Z'X)⁻¹Z'Y = β̂_iv`, if `Z'Z` and `Z'X` are nonsingular. -/
theorem est_ils_eq_iv (Z X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0) :
    ((Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) = ivData Z X y := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hZu, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one, ivData]

omit [DecidableEq m] in
/-- Hansen, (12.25), p. 341: the IV residual `ê = Y − Xβ̂_iv` satisfies `Z'ê = 0`. -/
theorem eq_12_25 (Z X : Matrix m k ℝ) (y : m → ℝ) (hZX : (Zᵀ * X).det ≠ 0) :
    Zᵀ *ᵥ (y - X *ᵥ ivData Z X y) = 0 := by
  rw [Matrix.mulVec_sub, ivData, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hZX), Matrix.one_mulVec, sub_self]

omit [DecidableEq m] [DecidableEq k] in
/-- Hansen, (12.26), p. 343 (demeaned representation): if `(β, α)` solves the IV normal
equations of `Yᵢ = Xᵢ'β + α + eᵢ` with instruments `(1, Zᵢ)`,
`Σ(Yᵢ − Xᵢ'β − α) = 0` and `Σ Zᵢ(Yᵢ − Xᵢ'β − α) = 0`, then `α = Ȳ − X̄'β` and
`Σ(Zᵢ − Z̄)(Xᵢ − X̄)'β = Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)`; so when `Σ(Zᵢ − Z̄)(Xᵢ − X̄)'` is nonsingular,
`β̂_iv` is the demeaned formula (12.26). -/
theorem eq_12_26 [Nonempty m] (Z X : Matrix m k ℝ) (y : m → ℝ) (β : k → ℝ) (α : ℝ)
    (h1 : ∑ i, (y i - X i ⬝ᵥ β - α) = 0) (h2 : ∀ j, ∑ i, Z i j * (y i - X i ⬝ᵥ β - α) = 0) :
    α = (Fintype.card m : ℝ)⁻¹ * ∑ i, y i - (fun j => (Fintype.card m : ℝ)⁻¹ * ∑ i, X i j) ⬝ᵥ β ∧
      (Matrix.of fun j j' => ∑ i, (Z i j - (Fintype.card m : ℝ)⁻¹ * ∑ i', Z i' j) *
        (X i j' - (Fintype.card m : ℝ)⁻¹ * ∑ i', X i' j')) *ᵥ β =
      fun j => ∑ i, (Z i j - (Fintype.card m : ℝ)⁻¹ * ∑ i', Z i' j) *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i') := by
  set n : ℝ := (Fintype.card m : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have hsumX : ∑ i, X i ⬝ᵥ β = ∑ j, (∑ i, X i j) * β j := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  have ha : α = n⁻¹ * ∑ i, y i - (fun j => n⁻¹ * ∑ i, X i j) ⬝ᵥ β := by
    have e1 : ∑ i, (y i - X i ⬝ᵥ β - α) = ∑ i, y i - ∑ i, X i ⬝ᵥ β - n * α := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [e1] at h1
    have e2 : (fun j => n⁻¹ * ∑ i, X i j) ⬝ᵥ β = n⁻¹ * ∑ i, X i ⬝ᵥ β := by
      rw [hsumX, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    field_simp
    linarith
  refine ⟨ha, ?_⟩
  funext j
  have hres : ∀ i, y i - X i ⬝ᵥ β - α =
      (y i - n⁻¹ * ∑ i', y i') - ∑ j', (X i j' - n⁻¹ * ∑ i', X i' j') * β j' := by
    intro i
    rw [ha]
    simp only [dotProduct, Finset.sum_sub_distrib, sub_mul]
    ring
  set zb : ℝ := n⁻¹ * ∑ i', Z i' j with hzb
  set yb : ℝ := n⁻¹ * ∑ i', y i' with hyb
  have hcz : ∑ i, (Z i j - zb) * (y i - X i ⬝ᵥ β - α) = 0 := by
    have e : ∑ i, (Z i j - zb) * (y i - X i ⬝ᵥ β - α) =
        ∑ i, Z i j * (y i - X i ⬝ᵥ β - α) - zb * ∑ i, (y i - X i ⬝ᵥ β - α) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h2 j, h1, mul_zero, sub_zero]
  have key : ∑ i, (Z i j - zb) * (y i - yb) =
      ∑ i, (Z i j - zb) * ∑ j', (X i j' - n⁻¹ * ∑ i', X i' j') * β j' := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hcz]
    exact Finset.sum_congr rfl fun i _ => by rw [hres i]; ring
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [key]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzb, Finset.mul_sum (f := fun j' => (X i j' - n⁻¹ * ∑ i', X i' j') * β j')]
  exact Finset.sum_congr rfl fun j' _ => by ring

/-! ### The Wald estimator -/

omit [DecidableEq m] in
/-- Hansen, p. 344: with group means `Ȳ₁ = Σ ZᵢYᵢ/Σ Zᵢ`, `Ȳ₀ = Σ(1 − Zᵢ)Yᵢ/Σ(1 − Zᵢ)`,
`Σ(Zᵢ − Z̄)(Yᵢ − Ȳ) = n Z̄(1 − Z̄)(Ȳ₁ − Ȳ₀)`, and `Ȳ₁ − Ȳ = (1 − Z̄)(Ȳ₁ − Ȳ₀)`. -/
theorem est_wald_step [Nonempty m] (z y : m → ℝ) (h1 : ∑ i, z i ≠ 0)
    (h0 : ∑ i, (1 - z i) ≠ 0) :
    ∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i') =
      (∑ i, z i) * (∑ i, (1 - z i)) / Fintype.card m *
        ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) ∧
      (∑ i, z i * y i) / ∑ i, z i - (Fintype.card m : ℝ)⁻¹ * ∑ i, y i =
        (1 - (Fintype.card m : ℝ)⁻¹ * ∑ i, z i) *
          ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) := by
  set n : ℝ := (Fintype.card m : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have hsum1 : ∑ i, (1 - z i) = n - ∑ i, z i := by
    rw [Finset.sum_sub_distrib]; simp [hn]
  have hy : ∑ i, y i = ∑ i, z i * y i + ∑ i, (1 - z i) * y i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hcross : ∑ i, (z i - n⁻¹ * ∑ i', z i') * (y i - n⁻¹ * ∑ i', y i') =
      ∑ i, z i * y i - n⁻¹ * (∑ i, z i) * ∑ i, y i := by
    have e : ∀ i, (z i - n⁻¹ * ∑ i', z i') * (y i - n⁻¹ * ∑ i', y i') =
        z i * y i - (n⁻¹ * ∑ i', y i') * z i - (n⁻¹ * ∑ i', z i') * y i +
          (n⁻¹ * ∑ i', z i') * (n⁻¹ * ∑ i', y i') := fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]
    field_simp
    ring
  rw [hsum1] at h0 ⊢
  constructor
  · rw [hcross, hy]
    field_simp
    ring
  · rw [hy]
    field_simp
    ring

omit [DecidableEq m] in
/-- Hansen, (12.28), p. 344 (Wald estimator = IV): the IV slope of the intercept model with the
instrument `Z`, `Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)/Σ(Zᵢ − Z̄)(Xᵢ − X̄)` (from (12.26)), equals the ratio of
group-mean differences `(Ȳ₁ − Ȳ₀)/(X̄₁ − X̄₀)`, whenever both groups are nonempty in the sense
`Σ Zᵢ ≠ 0 ≠ Σ(1 − Zᵢ)` (for a dummy `Z` these are the group sizes). -/
theorem eq_12_28 [Nonempty m] (z x y : m → ℝ) (h1 : ∑ i, z i ≠ 0) (h0 : ∑ i, (1 - z i) ≠ 0) :
    (∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i')) /
      (∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (x i - (Fintype.card m : ℝ)⁻¹ * ∑ i', x i')) =
    ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) /
      ((∑ i, z i * x i) / ∑ i, z i - (∑ i, (1 - z i) * x i) / ∑ i, (1 - z i)) := by
  rw [(est_wald_step z y h1 h0).1, (est_wald_step z x h1 h0).1]
  have hn0 : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (∑ i, z i) * (∑ i, (1 - z i)) / Fintype.card m ≠ 0 :=
    div_ne_zero (mul_ne_zero h1 h0) hn0
  rw [mul_div_mul_left _ _ hc]

/-! ### Two-stage least squares -/

/-- Hansen, (12.31), p. 346: the 2SLS estimator `β̂_2sls = (X'P_ZX)⁻¹X'P_ZY`. -/
noncomputable def tslsData (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) : k → ℝ :=
  (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * projMat Z) *ᵥ y)

omit [DecidableEq m] in
/-- Hansen, (12.29), p. 345: with `Γ̂ = (Z'Z)⁻¹Z'X`, `(Γ̂'Z'ZΓ̂)⁻¹Γ̂'Z'Y =
(X'Z(Z'Z)⁻¹Z'X)⁻¹X'Z(Z'Z)⁻¹Z'Y`, which is `(X'P_ZX)⁻¹X'P_ZY`. -/
theorem eq_12_29 (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0) :
    (((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ * (Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))⁻¹ *ᵥ
        (((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ *ᵥ (Zᵀ *ᵥ y)) =
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y) ∧
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y) =
        tslsData Z X y := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hsym : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : ((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ = Xᵀ * Z * (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_mul, hsym, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hG : Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)) =
      Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [Matrix.mul_assoc (Xᵀ * Z * (Zᵀ * Z)⁻¹), ← Matrix.mul_assoc (Zᵀ * Z),
      Matrix.mul_nonsing_inv _ hZu, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [ht, hG]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [tslsData, projMat]
    simp only [Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hansen, (12.29), p. 345, sample-moment form: the GMM estimator with `Q̂_ZX = Z'X`,
`Ŵ = (Z'Z)⁻¹` and `Q̂_ZY = Z'Y` (Hayashi's `gmmCoef`) is `β̂_2sls` (Hayashi's (3.8.3′),
`eq_3_8_3'`). -/
theorem est_tsls_gmm (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) :
    (gmmCoef (Zᵀ * X) (Zᵀ * Z)⁻¹ (WithLp.toLp 2 (Zᵀ *ᵥ y))).ofLp = tslsData Z X y :=
  eq_3_8_3' Z X y

omit [DecidableEq m] in
/-- Hansen, p. 345: in the just-identified case (`ℓ = k`, `Z'X` and `Z'Z` nonsingular)
`β̂_2sls = β̂_iv` (Hayashi's `eq_3_4_4` with `eq_3_8_3'`). -/
theorem est_tsls_just (Z X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (hZX : (Zᵀ * X).det ≠ 0) : tslsData Z X y = ivData Z X y := by
  rw [← est_tsls_gmm, eq_3_4_4 _ _ hZX (by
    rw [Matrix.det_nonsing_inv]; exact (isUnit_iff_ne_zero.2 hZ).ringInverse.ne_zero)]
  simp [mulVecE, ivData, Matrix.mulVec_mulVec]

omit [DecidableEq m] in
/-- Hansen, p. 346: the fitted values `X̂ = P_ZX = ZΓ̂`, and `β̂_2sls = (X̂'X)⁻¹X̂'Y`
(IV with instrument `X̂`, Hayashi's (3.8.12)) `= (X̂'X̂)⁻¹X̂'Y` (least squares of `Y` on `X̂`,
Hayashi's `tsls_two_regressions`). -/
theorem est_fitted_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) :
    projMat Z * X = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)) ∧
      ((projMat Z * X)ᵀ * X)⁻¹ *ᵥ ((projMat Z * X)ᵀ *ᵥ y) = tslsData Z X y ∧
      olsCoef (projMat Z * X) y = tslsData Z X y := by
  refine ⟨by simp only [projMat, Matrix.mul_assoc], eq_3_8_12 Z X y, ?_⟩
  rw [olsCoef]
  exact tsls_two_regressions Z hZ X y

omit [DecidableEq m] in
/-- Hansen, p. 346: the 2SLS residual is orthogonal to the fitted values, `X̂'ê = 0`, when
`X'P_ZX` is nonsingular. -/
theorem est_fitted_resid (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ)
    (hX : (Xᵀ * projMat Z * X).det ≠ 0) :
    (projMat Z * X)ᵀ *ᵥ (y - X *ᵥ tslsData Z X y) = 0 := by
  have hPt : (projMat Z * X)ᵀ = Xᵀ * projMat Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose]
  rw [hPt, Matrix.mulVec_sub, tslsData, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mulVec, sub_self]

omit [DecidableEq m] in
/-- `P_ZP₁ = P₁ = P₁P_Z` when `Z₁ = ZS` lies in the column space of `Z`. -/
theorem est_projMat_nested {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (Z : Matrix m l ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) :
    projMat Z * projMat (Z * S) = projMat (Z * S) ∧
      projMat (Z * S) * projMat Z = projMat (Z * S) := by
  have hPZ : projMat Z * (Z * S) = Z * S := tsls_predetermined Z hZ S
  have h1 : projMat Z * projMat (Z * S) = projMat (Z * S) := by
    have e : projMat (Z * S) = (Z * S) * (((Z * S)ᵀ * (Z * S))⁻¹ * (Z * S)ᵀ) := by
      rw [projMat, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, hPZ]
  refine ⟨h1, ?_⟩
  have h := congrArg transpose h1
  rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose] at h

omit [DecidableEq m] in
/-- Hansen, p. 346 (the fourth representation, FWL): with `X = [Z₁, Y₂]`, `Z₁ = ZS` included
among the instruments, the coefficient on the endogenous regressors is
`β̂₂ = (Y₂'(P_Z − P₁)Y₂)⁻¹Y₂'(P_Z − P₁)Y₁`, since `X̂ = [Z₁, P_ZY₂]` and
`P_Z(I − P₁)P_Z = P_Z − P₁` (Hansen Ch 3's `prt_coef_inr`). -/
theorem est_tsls_fwl {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (Y2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols (Z * S) (projMat Z * Y2))ᵀ * fromCols (Z * S) (projMat Z * Y2)).det ≠ 0) :
    (fun j => tslsData Z (fromCols (Z * S) Y2) y (Sum.inr j)) =
      (Y2ᵀ * (projMat Z - projMat (Z * S)) * Y2)⁻¹ *ᵥ
        ((Y2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y) := by
  classical
  obtain ⟨hPP1, hP1P⟩ := est_projMat_nested Z hZ S
  have hPZ : projMat Z * (Z * S) = Z * S := tsls_predetermined Z hZ S
  have hfit : projMat Z * fromCols (Z * S) Y2 = fromCols (Z * S) (projMat Z * Y2) := by
    rw [Matrix.mul_fromCols, hPZ]
  have h1 := (est_fitted_eq Z (fromCols (Z * S) Y2) y hZ).2.2
  rw [hfit] at h1
  rw [← h1]
  have h2 := prt_coef_inr (Z * S) (projMat Z * Y2) hX y
  rw [h2]
  have hPt : (projMat Z * Y2)ᵀ = Y2ᵀ * projMat Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose]
  have hPi : projMat Z * projMat Z = projMat Z := idem_projMat_idempotent Z hZ
  have e1 : Y2ᵀ * projMat Z * annMat (Z * S) = Y2ᵀ * (projMat Z - projMat (Z * S)) := by
    rw [annMat, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hPP1]
  have e2 : Y2ᵀ * projMat Z * annMat (Z * S) * (projMat Z * Y2) =
      Y2ᵀ * (projMat Z - projMat (Z * S)) * Y2 := by
    rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc Y2ᵀ, Matrix.sub_mul, hPi, hP1P]
  rw [hPt, e2, e1]

/-! ### The fifth representation (12.32) -/

omit [DecidableEq m] in
/-- A symmetric `Q` with `QZ = Z` whose columns lie in the column space of `Z` is `P_Z`. -/
theorem est_projMat_char {l' : Type*} [Fintype l'] [DecidableEq l'] (Z : Matrix m l' ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (Q : Matrix m m ℝ) (hQt : Qᵀ = Q) (hQZ : Q * Z = Z)
    (B : Matrix l' m ℝ) (hQB : Q = Z * B) : Q = projMat Z := by
  have hu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have h1 : projMat Z * Q = Q := by
    rw [hQB, projMat, show Z * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * B) = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) * B by
      simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have h2 : Q * projMat Z = projMat Z := by
    rw [projMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQZ]
  calc Q = Qᵀ := hQt.symm
    _ = (projMat Z * Q)ᵀ := by rw [h1]
    _ = Q * projMat Z := by rw [transpose_mul, hQt, idem_projMat_transpose]
    _ = projMat Z := h2

/-- Hansen, p. 346 (the fifth representation): with `Z = [Z₁, Z₂]` and `Z̃₂ = M₁Z₂`, the columns of
`Z₁` and `Z̃₂` span the column space of `Z` and are orthogonal, so `P_Z = P₁ + P₂`,
`P₂ = Z̃₂(Z̃₂'Z̃₂)⁻¹Z̃₂'`. -/
theorem est_projMat_split {k₁ l₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype l₂]
    [DecidableEq l₂] (Z1 : Matrix m k₁ ℝ) (Z2 : Matrix m l₂ ℝ) (h1 : (Z1ᵀ * Z1).det ≠ 0)
    (h2 : ((annMat Z1 * Z2)ᵀ * (annMat Z1 * Z2)).det ≠ 0)
    (hZ : ((fromCols Z1 Z2)ᵀ * fromCols Z1 Z2).det ≠ 0) :
    projMat (fromCols Z1 Z2) = projMat Z1 + projMat (annMat Z1 * Z2) := by
  set Zt := annMat Z1 * Z2 with hZt
  have hu1 : IsUnit (Z1ᵀ * Z1).det := isUnit_iff_ne_zero.2 h1
  have hu2 : IsUnit (Ztᵀ * Zt).det := isUnit_iff_ne_zero.2 h2
  have hZtt : Ztᵀ = Z2ᵀ * annMat Z1 := by rw [hZt, transpose_mul, idem_annMat_transpose]
  have hZtZ1 : Ztᵀ * Z1 = 0 := by
    rw [hZtt, Matrix.mul_assoc, idem_annMat_mul_self Z1 h1, Matrix.mul_zero]
  have hZtZ2 : Ztᵀ * Z2 = Ztᵀ * Zt := by
    rw [hZtt, hZt, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat Z1),
      idem_annMat_idempotent Z1 h1]
  have hE1 : fromCols Z1 Z2 * fromRows (1 : Matrix k₁ k₁ ℝ) 0 = Z1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hE2 : fromCols Z1 Z2 * fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ) =
      Zt := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, hZt, annMat, projMat,
      Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hPZt : projMat Zt * Z2 = Zt := by
    rw [projMat, Matrix.mul_assoc, hZtZ2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2,
      Matrix.mul_one]
  symm
  refine est_projMat_char (fromCols Z1 Z2) hZ _ ?_ ?_
    (fromRows (1 : Matrix k₁ k₁ ℝ) 0 * ((Z1ᵀ * Z1)⁻¹ * Z1ᵀ) +
      fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ) * ((Ztᵀ * Zt)⁻¹ * Ztᵀ)) ?_
  · rw [transpose_add, idem_projMat_transpose, idem_projMat_transpose]
  · rw [Matrix.mul_fromCols, Matrix.add_mul, Matrix.add_mul, idem_projMat_mul_self Z1 h1, hPZt]
    congr 1
    · rw [projMat, Matrix.mul_assoc, hZtZ1, Matrix.mul_zero, add_zero]
    · rw [hZt, annMat, Matrix.sub_mul, Matrix.one_mul]
      abel
  · rw [Matrix.mul_add, ← Matrix.mul_assoc (fromCols Z1 Z2) (fromRows (1 : Matrix k₁ k₁ ℝ) 0),
      ← Matrix.mul_assoc (fromCols Z1 Z2)
        (fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ)), hE1, hE2, projMat,
      projMat, Matrix.mul_assoc Z1, Matrix.mul_assoc Zt]

/-- Hansen, **(12.32)**, p. 346: with `X = [Z₁, Y₂]`, `Z = [Z₁, Z₂]`, the 2SLS coefficient on
`Y₂` is `β̂₂ = (Y₂'P₂Y₂)⁻¹Y₂'P₂Y₁`, `P₂` the projection onto `Z̃₂ = M₁Z₂` (`P_Z − P₁ = P₂`). -/
theorem eq_12_32 {k₁ l₂ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype l₂]
    [DecidableEq l₂] [Fintype k₂] [DecidableEq k₂] (Z1 : Matrix m k₁ ℝ) (Z2 : Matrix m l₂ ℝ)
    (h1 : (Z1ᵀ * Z1).det ≠ 0) (h2 : ((annMat Z1 * Z2)ᵀ * (annMat Z1 * Z2)).det ≠ 0)
    (hZ : ((fromCols Z1 Z2)ᵀ * fromCols Z1 Z2).det ≠ 0) (Y2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols Z1 (projMat (fromCols Z1 Z2) * Y2))ᵀ *
      fromCols Z1 (projMat (fromCols Z1 Z2) * Y2)).det ≠ 0) :
    (fun j => tslsData (fromCols Z1 Z2) (fromCols Z1 Y2) y (Sum.inr j)) =
      (Y2ᵀ * projMat (annMat Z1 * Z2) * Y2)⁻¹ *ᵥ
        ((Y2ᵀ * projMat (annMat Z1 * Z2)) *ᵥ y) := by
  have hS : fromCols Z1 Z2 * fromRows (1 : Matrix k₁ k₁ ℝ) 0 = Z1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h := est_tsls_fwl (fromCols Z1 Z2) hZ (fromRows (1 : Matrix k₁ k₁ ℝ) 0) Y2 y
    (by rwa [hS])
  rw [hS] at h
  rw [h, est_projMat_split Z1 Z2 h1 h2 hZ, add_sub_cancel_left]

/-! ### Clustered dependence -/

omit [DecidableEq m] in
/-- Hansen, §12.25, p. 363: with `Y = Xβ + e`, `β̂_2sls − β = (X'P_ZX)⁻¹X'Z(Z'Z)⁻¹Z'e` (when
`X'P_ZX` is nonsingular), and for clusters `g = c(i)`, `Z'e = Σ_g Z_g'e_g`, the sum of the
within-cluster scores (the basis of the cluster-robust covariance estimator). -/
theorem est_cluster {G : Type*} [Fintype G] [DecidableEq G] (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (β : k → ℝ) (e : m → ℝ)
    (hX : (Xᵀ * projMat Z * X).det ≠ 0) (c : m → G) :
    tslsData Z X (X *ᵥ β + e) - β =
        (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹) *ᵥ (Zᵀ *ᵥ e)) ∧
      Zᵀ *ᵥ e = ∑ g, fun j => ∑ i ∈ Finset.univ.filter (fun i => c i = g), Z i j * e i := by
  have hu : IsUnit (Xᵀ * projMat Z * X).det := isUnit_iff_ne_zero.2 hX
  refine ⟨?_, ?_⟩
  · have hA : (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * projMat Z) *ᵥ (X *ᵥ β)) = β := by
      rw [Matrix.mulVec_mulVec (M := Xᵀ * projMat Z) (N := X), Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [tslsData, Matrix.mulVec_add, Matrix.mulVec_add, hA, add_sub_cancel_left]
    congr 1
    rw [Matrix.mulVec_mulVec]
    simp only [projMat, Matrix.mul_assoc]
  · funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply]
    exact (Finset.sum_fiberwise Finset.univ c fun i => Z i j * e i).symm

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Limited information maximum likelihood (Hansen §12.13)

Hansen, *Econometrics* (2022), §12.13, pp. 347–349. Data: `Y₁ = y` (`n × 1`), the endogenous
regressors `Y₂` (`n × k₂`), the instruments `Z` (`n × ℓ`) with the included exogenous
regressors `Z₁ = ZS` among them, `X = [Z₁, Y₂]`, `Ỹ = [Y₁, Y₂]` (`limlYt`). `M₁ = I − P_{Z₁}`
and `M_Z = I − P_Z` are F1's `annMat`.

The variance ratio `γ'Ỹ'M₁Ỹγ/γ'Ỹ'M_ZỸγ` and its minimum `κ̂` (12.36) are Hayashi's
(8.6.10) (`Hayashi.MaximumLikelihoodExamples.limlK`); the `k`-class estimator (12.37) is
Hayashi's (8.6.9) (`kClass`, with `κ = 0` least squares and `κ = 1` 2SLS: `kclass_ols`,
`kclass_tsls`); `κ̂ ≥ 1` and `κ̂ = 1` in the just-identified case are Hayashi's
`liml_k_ge_one`, `liml_just_identified` (restated as `liml_kappa_ge_one`).

Proved here (new):
* the minimum is attained, at the generalised eigenvector of `Ỹ'M₁Ỹ` with respect to
  `Ỹ'M_ZỸ` of the smallest generalised eigenvalue, which is `κ̂` (`liml_attained`, from F1's
  generalised Rayleigh principle `geneig_rayleigh_min`);
* the first-order condition (12.38): at any minimiser `γ̂ = (1, −β̂₂')'`,
  `Y₂'(M₁ − κ̂M_Z)(Y₁ − Y₂β̂₂) = 0` (`eq_12_38`); in fact `(Ỹ'M₁Ỹ − κ̂Ỹ'M_ZỸ)γ̂ = 0`
  (`liml_kernel`), because `Ỹ'M₁Ỹ − κ̂Ỹ'M_ZỸ` is positive semidefinite;
* (12.37): with `β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), the LIML estimator `(β̂₁, β̂₂)` is the
  `k`-class estimator with `κ = κ̂` (`eq_12_37`, `liml_eq_kclass`). This is the identity
  Hayashi (p. 541) cites to Davidson–MacKinnon and which the Hayashi project left open;
* the IV form with instrument `X̃ = (I − κ̂M_Z)X = [Z₁, Y₂ − κ̂Û₂]`, `Û₂ = M_ZY₂`
  (`liml_iv_form`), and the form `(X'P_ZX − μ̂X'M_ZX)⁻¹(X'P_ZY₁ − μ̂X'M_ZY₁)`,
  `μ̂ = κ̂ − 1` (p. 356, `liml_mu_form`), with `μ̂` the minimum of
  `γ'Ỹ'(P_Z − P₁)Ỹγ/γ'Ỹ'M_ZỸγ` (`liml_mu`).

Printed slip (corrections): the first-order condition and (12.38) on p. 349 write `X₂` for the
endogenous regressors in some places and `Y₂` in others (`Y₂'M₁(…) − κ̂X₂'M_Z(…)`); they are the
same variable (`X₂ = Y₂`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.MaximumLikelihoodExamples

variable {m l k₁ k₂ : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
  [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

/-- Hansen, p. 347: `Ỹ = [Y₁, Y₂]`. -/
def limlYt (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) : Matrix m (Unit ⊕ k₂) ℝ :=
  fromCols (Matrix.of fun i _ => y i) Y2

/-- Hansen, p. 348: the normalised vector `γ = (1, −β₂')'`. -/
def limlGam (β₂ : k₂ → ℝ) : Unit ⊕ k₂ → ℝ := Sum.elim (fun _ => 1) (-β₂)

omit [Fintype m] [DecidableEq m] [DecidableEq k₂] in
/-- `Ỹγ = Y₁ − Y₂β₂` for `γ = (1, −β₂')'`. -/
theorem liml_Yt_gam (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (β₂ : k₂ → ℝ) :
    limlYt y Y2 *ᵥ limlGam β₂ = y - Y2 *ᵥ β₂ := by
  rw [limlYt, limlGam, fromCols_mulVec_sumElim]
  funext i
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- The `Y₂` rows of `Ỹ'v`. -/
theorem liml_Yt_transpose_inr (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (v : m → ℝ) (j : k₂) :
    ((limlYt y Y2)ᵀ *ᵥ v) (Sum.inr j) = (Y2ᵀ *ᵥ v) j := by
  rw [limlYt, transpose_fromCols, fromRows_mulVec]
  rfl

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- `Ỹ'AỸ` is symmetric for symmetric `A`. -/
theorem liml_sandwich_isHermitian (Yt : Matrix m (Unit ⊕ k₂) ℝ) {A : Matrix m m ℝ}
    (hA : Aᵀ = A) : (Ytᵀ * A * Yt).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, hA, Matrix.mul_assoc]

omit [DecidableEq m] [Fintype k₂] [DecidableEq k₂] in
/-- `Ỹ'M Ỹ` is positive semidefinite for symmetric idempotent `M`. -/
theorem liml_sandwich_posSemidef [Finite k₂] (Yt : Matrix m (Unit ⊕ k₂) ℝ) {A : Matrix m m ℝ}
    (hA : Aᵀ = A) (hAA : A * A = A) : (Ytᵀ * A * Yt).PosSemidef := by
  have := Fintype.ofFinite k₂
  have h := posSemidef_conjTranspose_mul_self (A * Yt)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hA,
    show Ytᵀ * A * (A * Yt) = Ytᵀ * (A * A) * Yt by simp only [Matrix.mul_assoc], hAA] at h
  exact h

omit [DecidableEq k₂] in
/-- Hansen, p. 348 (12.36), with Hayashi's `liml_W_sub` and `liml_k_ge_one`: if `Z₁ = ZS` is
among the instruments and `Ỹ'M_ZỸ > 0`, then `κ̂ ≥ 1`. -/
theorem liml_kappa_ge_one (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (S : Matrix l k₁ ℝ) (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (Yt : Matrix m (Unit ⊕ k₂) ℝ)
    (hW : (Ytᵀ * annMat Z * Yt).PosDef) :
    1 ≤ limlK (Ytᵀ * annMat (Z * S) * Yt) (Ytᵀ * annMat Z * Yt) :=
  liml_k_ge_one hW (liml_W_sub Z hZ S hZ1 Yt).2

/-- Every variance ratio is at least `κ̂` (`W₁ ≥ 0`, `W > 0`). -/
theorem liml_ratio_ge {ι : Type*} [Fintype ι] {W1 W : Matrix ι ι ℝ} (h1 : W1.PosSemidef)
    (hW : W.PosDef) {b : ι → ℝ} (hb : b ≠ 0) :
    limlK W1 W ≤ b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b) := by
  refine csInf_le ⟨0, ?_⟩ ⟨b, hb, rfl⟩
  rintro r ⟨b', hb', rfl⟩
  have h1' := h1.dotProduct_mulVec_nonneg b'
  have h2' := (hW.dotProduct_mulVec_pos hb').le
  simp only [star_trivial] at h1' h2'
  exact div_nonneg h1' h2'

/-- Hansen, p. 348: the minimum (12.34)/(12.36) is attained, and `κ̂` is the smallest
generalised eigenvalue of `W₁ = Ỹ'M₁Ỹ` with respect to `W = Ỹ'M_ZỸ` (F1's
`geneig_rayleigh_min`). -/
theorem liml_attained {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {W1 W : Matrix ι ι ℝ}
    (h1 : W1.PosSemidef) (hW : W.PosDef) :
    ∃ γ : ι → ℝ, γ ≠ 0 ∧ limlK W1 W = γ ⬝ᵥ (W1 *ᵥ γ) / γ ⬝ᵥ (W *ᵥ γ) ∧
      limlK W1 W = genEig hW h1.isHermitian ⟨Fintype.card ι - 1, by
        have := Fintype.card_pos (α := ι); omega⟩ := by
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨⟨⟨x0, hx0, hq0⟩, -⟩, hlb⟩ := geneig_rayleigh_min hW h1.isHermitian hk
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    simp at hx0
  set μ := genEig hW h1.isHermitian ⟨Fintype.card ι - 1, by omega⟩
  have hle : limlK W1 W ≤ μ := by
    have := liml_ratio_ge h1 hW hx0ne
    rwa [hx0, div_one, ← hq0] at this
  have hge : μ ≤ limlK W1 W := by
    refine le_csInf ⟨_, x0, hx0ne, rfl⟩ ?_
    rintro r ⟨b, hb, rfl⟩
    exact hlb b hb
  have heq : limlK W1 W = μ := le_antisymm hle hge
  refine ⟨x0, hx0ne, ?_, heq⟩
  rw [heq, hx0, div_one, hq0]

/-- Hansen, p. 349: `W₁ − κ̂W` is positive semidefinite, and at a minimiser `γ̂` of the variance
ratio `(W₁ − κ̂W)γ̂ = 0`. -/
theorem liml_kernel {ι : Type*} [Fintype ι] {W1 W : Matrix ι ι ℝ} (h1 : W1.PosSemidef)
    (hW : W.PosDef) {γ : ι → ℝ} (hγ : γ ≠ 0)
    (hmin : limlK W1 W = γ ⬝ᵥ (W1 *ᵥ γ) / γ ⬝ᵥ (W *ᵥ γ)) :
    (W1 - limlK W1 W • W).PosSemidef ∧ (W1 - limlK W1 W • W) *ᵥ γ = 0 := by
  have hpsd : (W1 - limlK W1 W • W).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine h1.isHermitian.sub ?_
      rw [IsHermitian, conjTranspose_smul, star_trivial, hW.isHermitian.eq]
    · simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      by_cases hx : x = 0
      · simp [hx]
      · have hpos := hW.dotProduct_mulVec_pos hx
        simp only [star_trivial] at hpos
        have hr := liml_ratio_ge h1 hW hx
        rw [le_div_iff₀ hpos] at hr
        linarith
  refine ⟨hpsd, ?_⟩
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hpos := hW.dotProduct_mulVec_pos hγ
  simp only [star_trivial] at hpos ⊢
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hmin, div_mul_cancel₀ _ hpos.ne', sub_self]

omit [DecidableEq k₂] in
/-- Hansen, (12.38), p. 349 (the first-order condition): if `γ̂ = (1, −β̂₂')'` minimises the
variance ratio (12.34), then `Y₂'(M₁ − κ̂M_Z)(Y₁ − Y₂β̂₂) = 0`, i.e.
`Y₂'(M₁ − κ̂M_Z)Y₂β̂₂ = Y₂'(M₁ − κ̂M_Z)Y₁` (printed with `X₂` for `Y₂` in places). -/
theorem eq_12_38 (Z : Matrix m l ℝ) (Z1 : Matrix m k₁ ℝ) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ)
    (hW : ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2).PosDef) (hZ1 : (Z1ᵀ * Z1).det ≠ 0)
    (β₂ : k₂ → ℝ)
    (hmin : limlK ((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) =
      limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2) *ᵥ limlGam β₂) /
        limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) *ᵥ limlGam β₂)) :
    Y2ᵀ *ᵥ ((annMat Z1 - limlK ((limlYt y Y2)ᵀ * annMat Z1 * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) = 0 := by
  set Yt := limlYt y Y2
  set κ := limlK (Ytᵀ * annMat Z1 * Yt) (Ytᵀ * annMat Z * Yt)
  have h1 : (Ytᵀ * annMat Z1 * Yt).PosSemidef :=
    liml_sandwich_posSemidef Yt (idem_annMat_transpose Z1) (idem_annMat_idempotent Z1 hZ1)
  have hγ : limlGam β₂ ≠ 0 := by
    intro h
    have := congrFun h (Sum.inl ())
    simp [limlGam] at this
  have hk := (liml_kernel h1 hW hγ hmin).2
  have e2 : Yt *ᵥ limlGam β₂ = y - Y2 *ᵥ β₂ := liml_Yt_gam y Y2 β₂
  have e : (Ytᵀ * annMat Z1 * Yt - κ • (Ytᵀ * annMat Z * Yt)) *ᵥ limlGam β₂ =
      Ytᵀ *ᵥ ((annMat Z1 - κ • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) := by
    rw [← e2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [e] at hk
  funext j
  have := congrFun hk (Sum.inr j)
  rw [liml_Yt_transpose_inr] at this
  exact this

/-- `M_Z Z₁ = 0` and `M_Z M₁ = M_Z` when `Z₁ = ZS`. -/
theorem liml_ann_nested (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) :
    annMat Z * (Z * S) = 0 ∧ (Z * S)ᵀ * annMat Z = 0 ∧
      annMat Z * annMat (Z * S) = annMat Z := by
  have hPZ : projMat Z * (Z * S) = Z * S := Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S
  have h1 : annMat Z * (Z * S) = 0 := by rw [annMat, Matrix.sub_mul, Matrix.one_mul, hPZ,
    sub_self]
  have h2 : (Z * S)ᵀ * annMat Z = 0 := by
    have h := congrArg transpose h1
    rwa [transpose_mul, idem_annMat_transpose, transpose_zero] at h
  refine ⟨h1, h2, ?_⟩
  have e : annMat (Z * S) = 1 - projMat (Z * S) := rfl
  rw [e, Matrix.mul_sub, Matrix.mul_one, projMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- **Hansen, (12.37), p. 348 and pp. 349** (the derivation at the end of §12.13): if `β̂₂`
satisfies (12.38) for some `κ`, and `β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), then `(β̂₁, β̂₂)`
solves the `k`-class normal equations `X'(I − κM_Z)Xβ = X'(I − κM_Z)Y₁`, `X = [Z₁, Y₂]`; so
when `X'(I − κM_Z)X` is nonsingular it is the `k`-class estimator. -/
theorem eq_12_37 (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ) (κ : ℝ)
    (β₂ : k₂ → ℝ)
    (h38 : Y2ᵀ *ᵥ ((annMat (Z * S) - κ • annMat Z) *ᵥ (y - Y2 *ᵥ β₂)) = 0)
    (hK : ((fromCols (Z * S) Y2)ᵀ * (1 - κ • annMat Z) * fromCols (Z * S) Y2).det ≠ 0) :
    kClass κ (fromCols (Z * S) Y2) Z y =
      Sum.elim (((Z * S)ᵀ * (Z * S))⁻¹ *ᵥ ((Z * S)ᵀ *ᵥ (y - Y2 *ᵥ β₂))) β₂ := by
  obtain ⟨hMZ1, hZ1M, hMM⟩ := liml_ann_nested Z hZ S
  set Z1 := Z * S
  set X := fromCols Z1 Y2
  set A : Matrix m m ℝ := 1 - κ • annMat Z
  set β₁ := (Z1ᵀ * Z1)⁻¹ *ᵥ (Z1ᵀ *ᵥ (y - Y2 *ᵥ β₂))
  set u := y - Y2 *ᵥ β₂
  have hZ1u : IsUnit (Z1ᵀ * Z1).det := isUnit_iff_ne_zero.2 hZ1
  -- the fitted part: `Z₁β̂₁ = P₁u`
  have hfit : Z1 *ᵥ β₁ = projMat Z1 *ᵥ u := by
    simp only [β₁, u, projMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- the residual `Xβ̂ − Y₁ = −M₁u`
  have hres : X *ᵥ Sum.elim β₁ β₂ - y = -(annMat Z1 *ᵥ u) := by
    rw [fromCols_mulVec_sumElim, hfit, annMat, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [u]
    abel
  have hnorm : (Xᵀ * A * X) *ᵥ Sum.elim β₁ β₂ = Xᵀ *ᵥ (A *ᵥ y) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_sub, hres, Matrix.mulVec_neg, Matrix.mulVec_neg, neg_eq_zero]
    rw [transpose_fromCols, fromRows_mulVec]
    have hb1 : Z1ᵀ *ᵥ (A *ᵥ (annMat Z1 *ᵥ u)) = 0 := by
      have e : Z1ᵀ * A = Z1ᵀ := by
        simp only [A, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hZ1M, smul_zero, sub_zero]
      rw [Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec, idem_transpose_mul_annMat Z1 hZ1,
        Matrix.zero_mulVec]
    have hb2 : Y2ᵀ *ᵥ (A *ᵥ (annMat Z1 *ᵥ u)) = 0 := by
      have e : A *ᵥ (annMat Z1 *ᵥ u) = (annMat Z1 - κ • annMat Z) *ᵥ u := by
        simp only [A, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          hMM]
      rw [e]
      exact h38
    rw [hb1, hb2]
    funext i
    rcases i <;> rfl
  change (Xᵀ * A * X)⁻¹ *ᵥ (Xᵀ *ᵥ (A *ᵥ y)) = _
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hK),
    Matrix.one_mulVec]

/-- **Hansen, (12.34)–(12.37), pp. 348–349: LIML is the `k`-class estimator with the smallest
root `κ̂`.** If `γ̂ = (1, −β̂₂')'` minimises the variance ratio (12.34) and
`β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` (12.35), then `(β̂₁, β̂₂)` is the `k`-class estimator
`(X'(I − κ̂M_Z)X)⁻¹X'(I − κ̂M_Z)Y₁` with `κ̂` the minimum (12.36) (when that matrix is
nonsingular). Hayashi (p. 541, (8.6.9)) cites this to Davidson–MacKinnon; it is proved here. -/
theorem liml_eq_kclass (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (hZ1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (y : m → ℝ) (Y2 : Matrix m k₂ ℝ)
    (hW : ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2).PosDef) (β₂ : k₂ → ℝ)
    (hmin : limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) =
      limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2) *ᵥ limlGam β₂) /
        limlGam β₂ ⬝ᵥ (((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) *ᵥ limlGam β₂))
    (hK : ((fromCols (Z * S) Y2)ᵀ * (1 - limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2) • annMat Z) * fromCols (Z * S) Y2).det ≠ 0) :
    kClass (limlK ((limlYt y Y2)ᵀ * annMat (Z * S) * limlYt y Y2)
        ((limlYt y Y2)ᵀ * annMat Z * limlYt y Y2)) (fromCols (Z * S) Y2) Z y =
      Sum.elim (((Z * S)ᵀ * (Z * S))⁻¹ *ᵥ ((Z * S)ᵀ *ᵥ (y - Y2 *ᵥ β₂))) β₂ :=
  eq_12_37 Z hZ S hZ1 y Y2 _ β₂ (eq_12_38 Z (Z * S) y Y2 hW hZ1 β₂ hmin) hK

/-- Hansen, p. 349: the `k`-class estimator is the IV estimator with instrument
`X̃ = (I − κM_Z)X`, and `X̃ = [Z₁, Y₂ − κÛ₂]` with `Û₂ = M_ZY₂` the reduced-form residuals. -/
theorem liml_iv_form (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (Y2 : Matrix m k₂ ℝ) (y : m → ℝ) (κ : ℝ) :
    kClass κ (fromCols (Z * S) Y2) Z y =
        (((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ * fromCols (Z * S) Y2)⁻¹ *ᵥ
          (((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ *ᵥ y) ∧
      (1 - κ • annMat Z) * fromCols (Z * S) Y2 =
        fromCols (Z * S) (Y2 - κ • (annMat Z * Y2)) := by
  have hsym : (1 - κ • annMat Z)ᵀ = 1 - κ • annMat Z := by
    rw [transpose_sub, transpose_one, transpose_smul, idem_annMat_transpose]
  have ht : ((1 - κ • annMat Z) * fromCols (Z * S) Y2)ᵀ =
      (fromCols (Z * S) Y2)ᵀ * (1 - κ • annMat Z) := by
    rw [transpose_mul, hsym]
  refine ⟨?_, ?_⟩
  · rw [ht, kClass]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_fromCols, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      (liml_ann_nested Z hZ S).1, smul_zero, sub_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]

/-- Hansen, p. 356: with `μ = κ − 1`, `I − κM_Z = P_Z − μM_Z`, so the `k`-class estimator is
`(X'P_ZX − μX'M_ZX)⁻¹(X'P_ZY₁ − μX'M_ZY₁)`. -/
theorem liml_mu_form {k : Type*} [Fintype k] [DecidableEq k] (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (y : m → ℝ) (κ : ℝ) :
    kClass κ X Z y = (Xᵀ * projMat Z * X - (κ - 1) • (Xᵀ * annMat Z * X))⁻¹ *ᵥ
      ((Xᵀ * projMat Z) *ᵥ y - (κ - 1) • ((Xᵀ * annMat Z) *ᵥ y)) := by
  have e : (1 : Matrix m m ℝ) - κ • annMat Z = projMat Z - (κ - 1) • annMat Z := by
    rw [annMat, sub_smul, one_smul, smul_sub]
    abel
  rw [kClass, e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Hansen, p. 356: `μ̂ = κ̂ − 1` is the minimum of the ratio `γ'(W₁ − W)γ/γ'Wγ` (with
`W₁ − W = Ỹ'(P_Z − P₁)Ỹ`, Hayashi's `liml_W_sub`, and `P_Z − P₁ = P₂`, `est_projMat_split`). -/
theorem liml_mu {ι : Type*} [Fintype ι] [Nonempty ι] {W1 W : Matrix ι ι ℝ}
    (h1 : W1.PosSemidef) (hW : W.PosDef) :
    limlK W1 W - 1 = limlK (W1 - W) W := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hshift : {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ ((W1 - W) *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} =
      (fun r => r - 1) '' {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} := by
    ext r
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
      have hpos := hW.dotProduct_mulVec_pos hb
      simp only [star_trivial] at hpos
      rw [sub_mulVec, dotProduct_sub, sub_div, div_self hpos.ne']
    · rintro ⟨r', ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      have hpos := hW.dotProduct_mulVec_pos hb
      simp only [star_trivial] at hpos
      rw [sub_mulVec, dotProduct_sub, sub_div, div_self hpos.ne']
  rw [limlK, limlK, hshift]
  have hne : {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)}.Nonempty :=
    ⟨_, Pi.single i 1, by simp, rfl⟩
  have hbdd : BddBelow {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (W1 *ᵥ b) / b ⬝ᵥ (W *ᵥ b)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨b', hb', rfl⟩
    have h1' := h1.dotProduct_mulVec_nonneg b'
    have h2' := (hW.dotProduct_mulVec_pos hb').le
    simp only [star_trivial] at h1' h2'
    exact div_nonneg h1' h2'
  exact Monotone.map_csInf_of_continuousAt (f := fun r : ℝ => r - 1)
    (continuous_sub_right 1).continuousAt (fun a b h => sub_le_sub_right h 1) hne hbdd

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic theory of 2SLS (Hansen §§12.15–12.21)

Hansen, *Econometrics* (2022), §§12.15–12.21, pp. 351–359: Assumptions 12.1–12.2 and
Theorems 12.1–12.6.

Setting: the i.i.d. sequence `(Yᵢ, Xᵢ, Zᵢ)` (in Hayashi's order `(yᵢ, zᵢ, xᵢ)`: Hansen's regressors
`X` are Hayashi's `z`, Hansen's instruments `Z` are Hayashi's `x`). The 2SLS estimator is
Hayashi's `tsls y X Z = (S_zx'S_zz⁻¹S_zx)⁻¹S_zx'S_zz⁻¹s_zy` (Hansen's (12.29) in moment form),
`Q_ZX = E[ZX'] = sigmaXZ P Z X`, `Q_ZZ = E[ZZ'] = sigmaXX P Z`, `Ω = E[ZZ'e²] = smatG`.

Proposal decision 1: Hansen's i.i.d. theorems are corollaries of Hayashi's ergodic stationary
Propositions 3.1–3.4 and 3.9 (`Hayashi.SingleEquationGMM`). The bridge: under Assumption 12.1
the data are ergodic stationary (F5 `erg_randomSample`) and satisfy Hayashi's Assumptions 3.1–3.4
(`asy_gmmAssumptions`); under Assumption 12.2 the products `Zᵢeᵢ` are an i.i.d. mean-zero (hence
m.d.s., Hayashi's `inst_mdsVec_of_iid`) sequence with finite second moments and `Ω > 0`, which is
Hayashi's Assumption 3.5 (`asy_assumption35`), and the fourth moments give Assumption 3.6
(`asy_assumption36`).

* **Theorem 12.1** (`theorem_12_1`), **Theorem 12.2** (`theorem_12_2`), with the homoskedastic
  simplification `V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` (`asy_homoskedastic`);
* **Theorem 12.3** (`theorem_12_3`): `V̂_β →p V_β` and `V̂⁰_β →p V⁰_β`, the latter without
  homoskedasticity (`V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹E[e²]`);
* **Theorems 12.4–12.6** (`theorem_12_4`, `theorem_12_5`, `theorem_12_6`): consistency,
  asymptotic normality and the Wald test for `θ = r(β)` under Hansen's Assumption 7.3
  (`Hansen.AsymptoticLeastSquares.Assumption73`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares
open Hansen.HypothesisTesting
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Assumptions 12.1 and 12.2 -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 12.1** (p. 351): (1) `(Yᵢ, Xᵢ, Zᵢ)` i.i.d.; (2) `E Y² < ∞`;
(3) `E‖X‖² < ∞`; (4) `E‖Z‖² < ∞`; (5) `E[ZZ'] > 0`; (6) `rank E[ZX'] = k`; (7) `E[Ze] = 0`,
`e = Y − X'β`. -/
structure Assumption121 : Prop where
  /-- 12.1.1: a random sample. -/
  sample : RandomSample P (fun t ω => (y t ω, X t ω, Z t ω))
  /-- 12.1.2: `E Y² < ∞`. -/
  y_sq : MemLp (y 0) 2 P
  /-- 12.1.3: `E‖X‖² < ∞`. -/
  x_sq : MemLp (X 0) 2 P
  /-- 12.1.4: `E‖Z‖² < ∞`. -/
  z_sq : MemLp (Z 0) 2 P
  /-- 12.1.5: `E[ZZ'] > 0`. -/
  posDef : (sigmaXX P Z).PosDef
  /-- 12.1.6: `rank E[ZX'] = k`. -/
  rank : (sigmaXZ P Z X).rank = Fintype.card k
  /-- 12.1.7: `E[Ze] = 0`. -/
  orth : ∀ a, ∫ ω, Z 0 ω a * olsErr y X β 0 ω ∂P = 0

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
  (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 12.2** (p. 353): Assumption 12.1 and (1) `E Y⁴ < ∞`;
(2) `E‖X‖⁴ < ∞`; (3) `E‖Z‖⁴ < ∞`; (4) `Ω = E[ZZ'e²] > 0`. -/
structure Assumption122 : Prop where
  /-- Assumption 12.1. -/
  base : Assumption121 P y X Z β
  /-- 12.2.1: `E Y⁴ < ∞`. -/
  y_four : MemLp (y 0) 4 P
  /-- 12.2.2: `E‖X‖⁴ < ∞`. -/
  x_four : MemLp (X 0) 4 P
  /-- 12.2.3: `E‖Z‖⁴ < ∞`. -/
  z_four : MemLp (Z 0) 4 P
  /-- 12.2.4: `Ω = E[ZZ'e²] > 0`. -/
  omega_posDef : (smatG P y X Z β).PosDef

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- The variables of a random sample `(Yᵢ, Xᵢ, Zᵢ)` are measurable. -/
theorem asy_meas (hS : RandomSample P (fun t ω => (y t ω, X t ω, Z t ω))) :
    (∀ t, Measurable (y t)) ∧ (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Z t)) :=
  ⟨fun t => measurable_fst.comp (hS.measurable t),
    fun t => measurable_fst.comp (measurable_snd.comp (hS.measurable t)),
    fun t => measurable_snd.comp (measurable_snd.comp (hS.measurable t))⟩

omit [DecidableEq k] [DecidableEq l] in
/-- The structural error `e = Y − X'β` is square integrable under Assumption 12.1. -/
theorem asy_err_memLp (h : Assumption121 P y X Z β) : MemLp (olsErr y X β 0) 2 P :=
  setup_err_memLp h.y_sq h.x_sq β

omit [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.1, Hayashi's Assumptions 3.1–3.4 hold (i.i.d. data are ergodic
stationary, F5's `erg_randomSample`; `E[Zᵢeᵢ] = 0` for every `i` by identical distribution). -/
theorem asy_gmmAssumptions [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) :
    GMMAssumptions P y X Z β := by
  obtain ⟨hy, hx, hz⟩ := asy_meas h.sample
  obtain ⟨hst, herg⟩ := erg_randomSample h.sample
  refine ⟨hy, hx, hz, hst, herg, fun a b =>
    (setup_coord_memLp h.z_sq a).integrable_mul (setup_coord_memLp h.x_sq b),
    memLp_one_iff_integrable.1 ((asy_err_memLp h).smul h.z_sq), fun t a => ?_, h.rank⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k × EuclideanSpace ℝ l =>
      w.2.2 a * (w.1 - inner ℝ w.2.1 β) :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp measurable_snd)).mul
      (measurable_fst.sub (((continuous_fst.comp continuous_snd).inner
        continuous_const).measurable))
  have h1 := ((h.sample.identDistrib t).comp hf).integral_eq
  simp only [Function.comp_def] at h1
  simp only [olsErr]
  rw [h1]
  exact h.orth a

omit [DecidableEq k] [DecidableEq l] in
/-- `e ∈ L⁴` under Assumption 12.2 (Minkowski, Hansen p. 354). -/
theorem asy_err_memLp_four (h : Assumption122 P y X Z β) : MemLp (olsErr y X β 0) 4 P := by
  have hb : MemLp (fun ω => inner ℝ (X 0 ω) β) 4 P := by
    have h1 := memLp_finsetSum' (μ := P) (p := 4) Finset.univ
      (f := fun a ω => β a * X 0 ω a) fun a _ => (setup_coord_memLp h.x_four a).const_mul _
    convert h1 using 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
  exact h.y_four.sub hb

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, p. 354: `E‖Ze‖² ≤ (E‖Z‖⁴)^{1/2}(E e⁴)^{1/2} < ∞` (Cauchy–Schwarz). -/
theorem asy_g_memLp_two (h : Assumption122 P y X Z β) : MemLp (gmmG y X Z β 0) 2 P := by
  have := setup_holder_four
  exact (asy_err_memLp_four h).smul h.z_four

omit [DecidableEq k] in
/-- Under Assumption 12.2, Hayashi's Assumption 3.5: `Zᵢeᵢ` is i.i.d. with mean zero, hence an
m.d.s. (Hayashi's `inst_mdsVec_of_iid`), with finite second moments and `Ω` nonsingular. -/
theorem asy_assumption35 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    Assumption35 P y X Z β := by
  have hg : RandomSample P (gmmG y X Z β) := h.base.sample.comp (gset_measurable_gmap β)
  refine ⟨⟨_, inst_mdsVec_of_iid hg
    (memLp_one_iff_integrable.1 ((asy_err_memLp h.base).smul h.base.z_sq)) fun a => ?_⟩,
    asy_g_memLp_two h, h.omega_posDef.det_pos.ne'⟩
  simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
  rw [← h.base.orth a]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.2, Hayashi's Assumption 3.6: `E[(ZₐX_b)²] < ∞`. -/
theorem asy_assumption36 (h : Assumption122 P y X Z β) : Assumption36 P X Z := fun a b => by
  have := setup_holder_four
  exact (setup_coord_memLp h.z_four a).mul (setup_coord_memLp h.x_four b)

omit [DecidableEq k] in
/-- `Q_XZQ_ZZ⁻¹Q_ZX` is positive definite under Assumption 12.1 (Hayashi `gasy_QW_posDef`). -/
theorem asy_Q_posDef (h : Assumption121 P y X Z β) :
    ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X).PosDef :=
  gasy_QW_posDef h.posDef.inv h.rank

/-! ### Theorems 12.1–12.3 -/

/-- Hansen, **Theorem 12.1** (Consistency of 2SLS, p. 352): under Assumption 12.1,
`β̂_2sls →p β` (Hayashi's Proposition 3.9(a), `prop_3_9_a`). -/
theorem theorem_12_1 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) :
    TendstoInMeasure P (tsls y X Z) atTop (fun _ => β) :=
  (prop_3_9_a (asy_gmmAssumptions h) h.z_sq h.posDef.det_pos.ne').1

/-- Hansen, **Theorem 12.2** (p. 353): under Assumption 12.2,
`√n(β̂_2sls − β) →d N(0, V_β)` with
`V_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹(Q_XZQ_ZZ⁻¹ΩQ_ZZ⁻¹Q_ZX)(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹` (Hayashi's `sandwich`
with `W = Q_ZZ⁻¹`; Proposition 3.9(a)). -/
theorem theorem_12_2 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β))) :=
  (prop_3_9_a (asy_gmmAssumptions h.base) h.base.z_sq h.base.posDef.det_pos.ne').2
    (asy_assumption35 h)

/-- Hansen, p. 353: `V_β` written out,
`(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹(Q_XZQ_ZZ⁻¹ΩQ_ZZ⁻¹Q_ZX)(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹`, `Q_XZ = Q_ZX'`. -/
theorem asy_vbeta_eq (Qzx : Matrix l k ℝ) (Qzz Om : Matrix l l ℝ) :
    sandwich Qzx Qzz⁻¹ Om = (Qzxᵀ * Qzz⁻¹ * Qzx)⁻¹ * (Qzxᵀ * Qzz⁻¹ * Om * Qzz⁻¹ * Qzx) *
      (Qzxᵀ * Qzz⁻¹ * Qzx)⁻¹ := rfl

/-- Hansen, p. 353: under conditional homoskedasticity `E[e² | Z] = σ²`, `Ω = Q_ZZσ²` and
`V_β = V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` (Hayashi's (3.8.1) and Proposition 3.9(a), with
`prop_3_9_a_efficient`: 2SLS is then efficient GMM). -/
theorem asy_homoskedastic [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    smatG P y X Z β = σ2 • sigmaXX P Z ∧
      sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
        σ2 • ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹ :=
  ⟨eq_3_8_1 ((asy_meas h.base.sample).2.2 0) (asy_g_memLp_two h) h37,
    (prop_3_9_a_efficient (asy_gmmAssumptions h.base) (asy_assumption35 h) h37 h.base.z_sq).2⟩

/-- Hansen, (12.40), p. 355: the heteroskedasticity-robust covariance matrix estimator
`V̂_β = (Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹(Q̂_XZQ̂_ZZ⁻¹Ω̂Q̂_ZZ⁻¹Q̂_ZX)(Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹`,
`Ω̂ = n⁻¹ Σ ZᵢZᵢ'êᵢ²`, `êᵢ = Yᵢ − Xᵢ'β̂_2sls`. -/
noncomputable def vHatTsls (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  sandwich (sxz Z X n ω) (sxx Z n ω)⁻¹ (sHatG y X Z (tsls y X Z) n ω)

/-- `V̂_β` is measurable. -/
theorem asy_measurable_vHat (h : Assumption121 P y X Z β) (n : ℕ) :
    Measurable (vHatTsls y X Z n) := by
  obtain ⟨hy, hx, hz⟩ := asy_meas h.sample
  exact gtest_measurable_sandwich hz hx (fun n => setup_measurable_inv.comp
    (setup_measurable_sxx hz n)) (fun n => gestS_measurable hy hx hz
      (fun n => (homo3_measurable hy hx hz n).1) n) n

/-- Hansen, **Theorem 12.3** (p. 355): under Assumption 12.2, `V̂_β →p V_β` (Hayashi's
Propositions 3.4 and 3.1(c)) and `V̂⁰_β = σ̂²(Q̂_XZQ̂_ZZ⁻¹Q̂_ZX)⁻¹ →p V⁰_β =
(Q_XZQ_ZZ⁻¹Q_ZX)⁻¹E[e²]` (Hayashi's Proposition 3.2 and the CMT; no homoskedasticity is
needed for this convergence). -/
theorem theorem_12_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    PlimMat P (vHatTsls y X Z) (sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β)) ∧
      PlimMat P (avarTsls y X Z) ((∫ ω, olsErr y X β 0 ω ^ 2 ∂P) •
        ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have hg := asy_gmmAssumptions h.base
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hdet := h.base.posDef.det_pos.ne'
  have hb := theorem_12_1 h.base
  have hW : PlimMat P (fun n ω => (sxx Z n ω)⁻¹) (sigmaXX P Z)⁻¹ :=
    cmt_plimMat_inv (homo3_plim_sxx hg h.base.z_sq) hdet
  have hQ := (asy_Q_posDef h.base).det_pos.ne'
  refine ⟨?_, ?_⟩
  · have hS := prop_3_4 hy hx hz hg.stationary hg.ergodic (asy_assumption36 h)
      (asy_g_memLp_two h) hb
    exact prop_3_1_c hg hW hQ hS
  · have hs := prop_3_2 hy hx hz hg.stationary hg.ergodic h.base.x_sq (asy_err_memLp h.base) hb
    have hA := gset_plim_sxz hg
    have hM : PlimMat P (fun n ω => ((sxz Z X n ω).transpose * (sxx Z n ω)⁻¹ * sxz Z X n ω)⁻¹)
        ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹ :=
      cmt_plimMat_inv (cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hA) hW) hA) hQ
    intro i j
    exact cmt_plim_mul hs (hM i j)

/-! ### Functions of parameters and tests (Theorems 12.4–12.6) -/

/-- Hansen, **Theorem 12.4** (p. 358): under Assumption 12.1, for `r` continuous at `β`,
`θ̂_2sls = r(β̂_2sls) →p θ = r(β)` (Theorem 12.1 and the continuous mapping theorem; Hansen
states it under Assumption 7.3, which includes this continuity). -/
theorem theorem_12_4 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β) {F : Type*}
    [PseudoMetricSpace F] {r : EuclideanSpace ℝ k → F} (hr : ContinuousAt r β) :
    TendstoInMeasure P (fun n ω => r (tsls y X Z n ω)) atTop (fun _ => r β) := by
  have hb := theorem_12_1 h
  exact theorem_6_6 (Z := tsls y X Z) (c := β) hb hr

/-- Hansen, **Theorem 12.5** (p. 358): under Assumptions 12.2 and 7.3,
`√n(θ̂_2sls − θ) →d N(0, V_θ)`, `V_θ = R'V_βR` (the delta method, F4 `theorem_6_8_gaussian`), and
`V̂_θ = R̂'V̂_βR̂ →p V_θ`. -/
theorem theorem_12_5 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {q : Type*}
    [Fintype q] [DecidableEq q] {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (h3 : Assumption73 r Rf β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (r (tsls y X Z n ω) - r β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (Rf β *
          sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) * (Rf β).transpose)) ∧
      PlimMat P (fun n ω => Rf (tsls y X Z n ω) * vHatTsls y X Z n ω *
          (Rf (tsls y X Z n ω)).transpose)
        (Rf β * sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) *
          (Rf β).transpose) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hsym : ((sigmaXX P Z)⁻¹).transpose = (sigmaXX P Z)⁻¹ := by
    rw [transpose_nonsing_inv, show (sigmaXX P Z).transpose = sigmaXX P Z from
      h.base.posDef.isHermitian]
  have hV := gtest_sandwich_posDef (sigmaXZ P Z X) hsym (asy_Q_posDef h.base).det_pos.ne'
    h.omega_posDef
  refine ⟨theorem_6_8_gaussian hV.posSemidef (theorem_12_2 h) hG hGR
    fun n => (h3.meas.comp (homo3_measurable hy hx hz n).1).aemeasurable, ?_⟩
  have hb := theorem_12_1 h.base
  have hR : PlimMat P (fun n ω => Rf (tsls y X Z n ω)) (Rf β) := fun i j =>
    theorem_6_6 (Z := tsls y X Z) (c := β) hb (h3.cont i j)
  have hRt : PlimMat P (fun n ω => (Rf (tsls y X Z n ω)).transpose) (Rf β).transpose :=
    fun i j => hR j i
  exact cmt_plimMat_mul (cmt_plimMat_mul hR (theorem_12_3 h).1) hRt

/-- Hansen, **Theorem 12.6** (p. 359): under Assumptions 12.2, 7.3 and `H₀ : θ = θ₀`, the Wald
statistic `W = n(θ̂ − θ₀)'(R̂'V̂_βR̂)⁻¹(θ̂ − θ₀) →d χ²_q`, `P[W > c] → 1 − G_q(c)`, and with
`c` the `1 − α` quantile of `χ²_q` the test has asymptotic size `α` (Hayashi's nonlinear Wald
theorem `gtest_wald_nl`; Hansen Ch 9's `ttest_chiSq_tail`, `ttest_chiSq_cv`). -/
theorem theorem_12_6 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {q : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf β) {θ0 : EuclideanSpace ℝ q} (h0 : r β = θ0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldNLin (fun b => r b - θ0) Rf (tsls y X Z) (vHatTsls y X Z))
        atTop id (fun _ => P) (chiSq (Fintype.card q)) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < waldNLin (fun b => r b - θ0) Rf (tsls y X Z)
        (vHatTsls y X Z) n ω}) atTop (𝓝 (1 - cdf (chiSq (Fintype.card q)) c))) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldNLin (fun b => r b - θ0) Rf (tsls y X Z) (vHatTsls y X Z) n ω}) atTop (𝓝 α) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hsym : ((sigmaXX P Z)⁻¹).transpose = (sigmaXX P Z)⁻¹ := by
    rw [transpose_nonsing_inv, show (sigmaXX P Z).transpose = sigmaXX P Z from
      h.base.posDef.isHermitian]
  have hV := gtest_sandwich_posDef (sigmaXZ P Z X) hsym (asy_Q_posDef h.base).det_pos.ne'
    h.omega_posDef
  have hGs : HasFDerivAt (fun b => r b - θ0) G β := hG.sub_const θ0
  have hW := gtest_wald_nl (fun n => (homo3_measurable hy hx hz n).1) (theorem_12_1 h.base) hV
    (theorem_12_2 h) (theorem_12_3 h).1 (asy_measurable_vHat h.base)
    (h3.meas.sub measurable_const) hGs h3.measR h3.cont hGR h3.rank (by
      change r β - θ0 = 0
      rw [h0, sub_self])
  refine ⟨hW, ttest_chiSq_tail hm hW, ?_⟩
  have h1 := ttest_chiSq_tail hm hW (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian IV designs satisfying Assumptions 12.1–12.2

Non-vacuity of `Assumption121` and `Assumption122` (Hansen §§12.15–12.16), on Hayashi's Gaussian
sample space `(ℝ³)^ℕ` with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)`
variables (`Hayashi.SingleEquationGMM.ginstP`).

* **Over-identified** (`inst_assumption122_over`): `Yᵢ = εᵢ`, the endogenous regressor
  `Xᵢ = ξᵢ + εᵢ` (`E[Xe] = 1 ≠ 0`), instruments `Zᵢ = (ξᵢ, ζᵢ)` (`ℓ = 2 > k = 1`), `β = 0`,
  `E[ZZ'] = I₂`, `Ω = E[ZZ'e²] = I₂`; it is also conditionally homoskedastic with `σ² = 1`
  (Hayashi's Assumption 3.7, `inst_homoskedastic_over`).
* **Just identified** (`inst_assumption122_just`): the same equation with the single instrument
  `Zᵢ = ξᵢ` (`ℓ = k = 1`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM
open scoped ENNReal NNReal

/-- `εᵢ` has every moment. -/
theorem inst_memLp_e (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) p ginstP := by
  have := ginst_isProb_mu
  have hmp := (measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `ξᵢ` has every moment. -/
theorem inst_memLp_xi (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2.1) p ginstP := by
  have := ginst_isProb_mu
  have hmp := ((measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `ζᵢ` has every moment. -/
theorem inst_memLp_zeta (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2.2) p ginstP := by
  have := ginst_isProb_mu
  have hmp := ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- A scalar `L^p` variable times a fixed vector is in `L^p`. -/
theorem inst_memLp_smul {ι : Type*} [Fintype ι] {f : (ℕ → ℝ × ℝ × ℝ) → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p ginstP) (v : EuclideanSpace ℝ ι) :
    MemLp (fun ω => f ω • v) p ginstP :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp_memLp' hf

/-- The observations `(Yᵢ, Xᵢ, Zᵢ)` of the over-identified design are a random sample. -/
theorem inst_sample_over :
    RandomSample ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) :=
  ginst_sample.1.comp ginst_measurable_W

/-- **Non-vacuity of Assumption 12.2 (and 12.1), over-identified**: `Yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`,
`Zᵢ = (ξᵢ, ζᵢ)`, `β = 0`. -/
theorem inst_assumption122_over : Assumption122 ginstP ginstY ginstZ ginstX 0 := by
  have := ginst_isProb
  obtain ⟨h, -, -, -⟩ := ginst_over
  have hy4 : MemLp (ginstY 0) 4 ginstP := inst_memLp_e 4 (by simp)
  have hx4 : MemLp (ginstZ 0) 4 ginstP := by
    have h1 := inst_memLp_smul ((inst_memLp_xi 4 (by simp)).add (inst_memLp_e 4 (by simp)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstZ]
  have hz4 : MemLp (ginstX 0) 4 ginstP := by
    have h1 := (inst_memLp_smul (inst_memLp_xi 4 (by simp))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (inst_memLp_smul (inst_memLp_zeta 4 (by simp)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    convert h1 using 1
    funext ω
    ext a
    fin_cases a <;> simp [ginstX]
  refine ⟨⟨inst_sample_over, hy4.mono_exponent (by norm_num), hx4.mono_exponent (by norm_num),
    hz4.mono_exponent (by norm_num), ?_, h.rank, h.orthogonality 0⟩, hy4, hx4, hz4, ?_⟩
  · rw [ident_ginst_sigmaXX]
    exact Matrix.PosDef.one
  · rw [ginst_smat]
    exact Matrix.PosDef.one

/-- The over-identified design is conditionally homoskedastic, `E[e² | Z] = 1` (Hayashi's
Assumption 3.7 for the same design). -/
theorem inst_homoskedastic_over : Assumption37 ginstP ginstY ginstZ ginstX 0 1 :=
  ginst_over.2.2.2

/-- The observations `(Yᵢ, Xᵢ, ξᵢ)` of the just-identified design are a random sample. -/
theorem inst_sample_just :
    RandomSample ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX1 t ω)) := by
  refine ginst_sample.1.comp (f := fun p : ℝ × ℝ × ℝ =>
    (p.1, (WithLp.toLp 2 ![p.2.1 + p.1] : EuclideanSpace ℝ (Fin 1)),
      (WithLp.toLp 2 ![p.2.1] : EuclideanSpace ℝ (Fin 1)))) ?_
  refine measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp ?_).prodMk
    ((WithLp.measurable_toLp 2 _).comp ?_))
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop

/-- **Non-vacuity of Assumption 12.2 (and 12.1), just identified**: `Yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`,
the single instrument `Zᵢ = ξᵢ`, `β = 0`: `E[ZZ'] = 1`, `E[ZX'] = 1`, `E[Ze] = 0`,
`Ω = E[Z²e²] = 1`. -/
theorem inst_assumption122_just : Assumption122 ginstP ginstY ginstZ ginstX1 0 := by
  have := ginst_isProb
  have hy4 : MemLp (ginstY 0) 4 ginstP := inst_memLp_e 4 (by simp)
  have hx4 : MemLp (ginstZ 0) 4 ginstP := by
    have h1 := inst_memLp_smul ((inst_memLp_xi 4 (by simp)).add (inst_memLp_e 4 (by simp)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstZ]
  have hz4 : MemLp (ginstX1 0) 4 ginstP := by
    have h1 := inst_memLp_smul (inst_memLp_xi 4 (by simp))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstX1]
  have hzz : sigmaXX ginstP ginstX1 = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * ginstX1 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [ginstX1, ginstMono]; ring
    simp only [sigmaXX, Matrix.of_apply]
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  have hzx : sigmaXZ ginstP ginstX1 ginstZ = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * ginstZ 0 ω 0) =
        fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
      funext ω; simp [ginstX1, ginstZ, ginstMono]; ring
    simp only [sigmaXZ, Matrix.of_apply]
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
      ginst_m0, ginst_m1, ginst_m2]
    simp
  have hom : smatG ginstP ginstY ginstZ ginstX1 0 = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => gmmG ginstY ginstZ ginstX1 0 0 ω 0 *
        gmmG ginstY ginstZ ginstX1 0 0 ω 0) = ginstMono 2 2 0 0 := by
      funext ω; simp [gmmG, ginst_err, ginstX1, ginstMono]; ring
    simp only [smatG, Matrix.of_apply]
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  refine ⟨⟨inst_sample_just, hy4.mono_exponent (by norm_num), hx4.mono_exponent (by norm_num),
    hz4.mono_exponent (by norm_num), by rw [hzz]; exact Matrix.PosDef.one, ?_, fun a => ?_⟩,
    hy4, hx4, hz4, by rw [hom]; exact Matrix.PosDef.one⟩
  · rw [hzx, Matrix.rank_one, Fintype.card_fin]
  · rw [Fin.fin_one_eq_zero a]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * olsErr ginstY ginstZ 0 0 ω) =
        ginstMono 1 1 0 0 := by
      funext ω; simp [ginstX1, ginst_err, ginstMono]; ring
    rw [e, ginst_E, ginst_m1]
    simp

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Determinants of the 2SLS variance and the two-step residual (Hansen §§12.17–12.18)

Hansen, *Econometrics* (2022), §12.17, pp. 354–355, and §12.18, p. 356.

* `var_rotation` (p. 354): `V⁰_β = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ²` is invariant to `Z ↦ CZ`, `C`
  nonsingular (`Q_ZZ ↦ CQ_ZZC'`, `Q_ZX ↦ CQ_ZX`).
* `var_more_instruments` (pp. 354–355): with uncorrelated instrument blocks `Z = (Z_a, Z_b)`
  (`E[ZZ']` block diagonal), `Q_XZQ_ZZ⁻¹Q_ZX = Q_XaQ_a⁻¹Q_aX + Q_XbQ_b⁻¹Q_bX`, so
  `avar[β̂] ≤ avar[β̂_a]` in the Loewner order, with a nonzero difference when `E[Z_bX'] ≠ 0`
  (F1's `loewner_inv_antitone`).
* (12.41) (`eq_12_41`): the second-stage residual of the two-step computation is
  `v̂ = ê + Ûβ̂_2sls` (`Û = X − X̂`), not the 2SLS residual `ê`.
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 354: `V⁰_β` is invariant to rotations of the instruments: for `C` nonsingular,
`(CQ_ZX)'(CQ_ZZC')⁻¹(CQ_ZX) = Q_XZQ_ZZ⁻¹Q_ZX`. -/
theorem var_rotation (A : Matrix l k ℝ) (Q : Matrix l l ℝ) (hQ : Q.det ≠ 0)
    (C : Matrix l l ℝ) (hC : C.det ≠ 0) :
    (C * A)ᵀ * (C * Q * Cᵀ)⁻¹ * (C * A) = Aᵀ * Q⁻¹ * A := by
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCt : IsUnit Cᵀ.det := by rwa [det_transpose]
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul]
  calc Aᵀ * Cᵀ * (Cᵀ⁻¹ * (Q⁻¹ * C⁻¹)) * (C * A)
      = Aᵀ * (Cᵀ * Cᵀ⁻¹) * Q⁻¹ * (C⁻¹ * C) * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * Q⁻¹ * A := by
      rw [Matrix.mul_nonsing_inv _ hCt, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one,
        Matrix.mul_one]

/-- Hansen, pp. 354–355: with `E[ZZ'] = diag(Q_a, Q_b)` (uncorrelated instrument blocks) and
`Q_ZX = [Q_aX; Q_bX]`, `Q_XZQ_ZZ⁻¹Q_ZX = Q_XaQ_a⁻¹Q_aX + Q_XbQ_b⁻¹Q_bX`; if `Q_a`, `Q_b > 0`,
`σ² > 0` and `Q_XaQ_a⁻¹Q_aX > 0`, then
`avar[β̂] = (Q_XZQ_ZZ⁻¹Q_ZX)⁻¹σ² ≤ (Q_XaQ_a⁻¹Q_aX)⁻¹σ² = avar[β̂_a]`, and the two differ when
`Q_bX ≠ 0`. -/
theorem var_more_instruments {la lb : Type*} [Fintype la] [DecidableEq la] [Fintype lb]
    [DecidableEq lb] (Qa : Matrix la la ℝ) (Qb : Matrix lb lb ℝ) (hQa : Qa.PosDef)
    (hQb : Qb.PosDef) (Aa : Matrix la k ℝ) (Ab : Matrix lb k ℝ)
    (hG : (Aaᵀ * Qa⁻¹ * Aa).PosDef) {σ2 : ℝ} (hσ : 0 < σ2) :
    (fromRows Aa Ab)ᵀ * (fromBlocks Qa 0 0 Qb)⁻¹ * fromRows Aa Ab =
        Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab ∧
      (σ2 • (Aaᵀ * Qa⁻¹ * Aa)⁻¹ - σ2 • (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹).PosSemidef ∧
      (Ab ≠ 0 → σ2 • (Aaᵀ * Qa⁻¹ * Aa)⁻¹ ≠ σ2 • (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹) := by
  have hQau : IsUnit Qa := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    hQa.det_pos.ne')
  have hQbu : IsUnit Qb := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    hQb.det_pos.ne')
  have hinv : (fromBlocks Qa 0 0 Qb)⁻¹ = fromBlocks Qa⁻¹ 0 0 Qb⁻¹ := by
    rw [inv_fromBlocks_zero₂₁_of_isUnit_iff Qa 0 Qb ⟨fun _ => hQbu, fun _ => hQau⟩]
    simp
  have h1 : (fromRows Aa Ab)ᵀ * (fromBlocks Qa 0 0 Qb)⁻¹ * fromRows Aa Ab =
      Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab := by
    rw [hinv, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [Matrix.mul_assoc]
  have hB : (Abᵀ * Qb⁻¹ * Ab).PosSemidef := by
    have h := hQb.inv.posSemidef.conjTranspose_mul_mul_same Ab
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hsum : (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab).PosDef := hG.add_posSemidef hB
  have hle := loewner_inv_antitone hsum hG (by rwa [add_sub_cancel_left])
  refine ⟨h1, ?_, fun hAb heq => hAb ?_⟩
  · rw [← smul_sub]
    exact hle.smul hσ.le
  · have h2 : (Aaᵀ * Qa⁻¹ * Aa)⁻¹ = (Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab)⁻¹ :=
      smul_right_injective _ hσ.ne' heq
    have h3 : Aaᵀ * Qa⁻¹ * Aa = Aaᵀ * Qa⁻¹ * Aa + Abᵀ * Qb⁻¹ * Ab := by
      have := congrArg Inv.inv h2
      rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'),
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hsum.det_pos.ne')] at this
    have h4 : Abᵀ * Qb⁻¹ * Ab = 0 := by
      have := congrArg (· - Aaᵀ * Qa⁻¹ * Aa) h3
      simpa using this.symm
    -- `Ab'Qb⁻¹Ab = 0` with `Qb⁻¹ > 0` forces `Ab = 0`
    ext i j
    have hq : (Ab *ᵥ Pi.single j 1) ⬝ᵥ (Qb⁻¹ *ᵥ (Ab *ᵥ Pi.single j 1)) = 0 := by
      have key : (Ab *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ ((Qb⁻¹ * Ab) *ᵥ Pi.single j 1) =
          Pi.single j (1 : ℝ) ⬝ᵥ ((Abᵀ * (Qb⁻¹ * Ab)) *ᵥ Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec (M := Abᵀ)]
        conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [Matrix.mulVec_mulVec, key, ← Matrix.mul_assoc, h4, Matrix.zero_mulVec,
        dotProduct_zero]
    have hv : Ab *ᵥ Pi.single j 1 = 0 := by
      by_contra hne
      have hpos := hQb.inv.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

variable {m : Type*} [Fintype m]

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, (12.41), p. 356: the second-stage regression `Y = X̂β̂ + v̂` of the two-step method has
residuals `v̂ = ê + Ûβ̂` with `ê = Y − Xβ̂` the 2SLS residual and `Û = X − X̂` the first-stage
residuals; so `v̂ ≠ ê` unless `Ûβ̂ = 0`. -/
theorem eq_12_41 (X Xhat : Matrix m k ℝ) (y : m → ℝ) (b : k → ℝ) :
    y - Xhat *ᵥ b = (y - X *ᵥ b) + (X - Xhat) *ᵥ b := by
  rw [Matrix.sub_mulVec]
  abel

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Generated regressors (Hansen §12.26)

Hansen, *Econometrics* (2022), §12.26, pp. 364–367. The model (12.48) `Y = W'β + v`,
`W = A'Z`, `E[Zv] = 0`, with the generated regressors `Ŵᵢ = Â'Zᵢ` and the least squares
estimator `β̂ = (Σ ŴᵢŴᵢ')⁻¹Σ ŴᵢYᵢ` (12.49) (data form: `olsCoef Ŵ Y`).

* (12.50) (`eq_12_50`): `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'((W − Ŵ)β + v)`; when only the coefficients on the
  generated regressors vanish, `β = (β₁, 0)` with `Ŵ = (W₁, Ŵ₂)`, the generated-regressor term
  drops out: `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'v` (`gen_beta2_zero`; printed with `β̂ − β̂` on the left,
  corrections).
* Least squares first step (p. 366, (12.54)–(12.55), `gen_ls`): with `Ŵ = ZÂ`,
  `Â = (Z'Z)⁻¹Z'X`, `X = ZA + U`, `β̂ − β = (Â'Z'ZÂ)⁻¹Â'Z'e`, `e = v − Uβ = Y − Xβ`; and the
  covariance estimator (12.57) is the 2SLS one (12.40) (`gen_vhat_eq`).
* **Theorem 12.11** (`theorem_12_11`): with a least squares `Â`, `β̂` is 2SLS of `Y` on `X` with
  instruments `Z` (`eq_12_29`), so `√n(β̂ − β) →d N(0, V_β)`,
  `V_β = (A'E[ZZ']A)⁻¹(A'E[ZZ'e²]A)(A'E[ZZ']A)⁻¹` (12.56) (`gen_vbeta_eq`), and `V̂_β →p V_β`
  (Theorems 12.2–12.3), under Assumption 12.2 for `(Y, X, Z)` and `E[ZX'] = E[ZZ']A`
  (`E[Zu'] = 0` in (12.54)).
* **Theorem 12.10** (`theorem_12_10`): exact `F` and `t` laws conditional on the regressors
  (Hansen Ch 5).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- Hansen, (12.50), p. 365: if `Y = Wβ + v` then `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'((W − Ŵ)β + v)` for the
least squares coefficient on the generated regressors `Ŵ` (`Ŵ'Ŵ` nonsingular). -/
theorem eq_12_50 (W What : Matrix m k ℝ) (β : k → ℝ) (v : m → ℝ)
    (hW : (Whatᵀ * What).det ≠ 0) :
    olsCoef What (W *ᵥ β + v) - β =
      (Whatᵀ * What)⁻¹ *ᵥ (Whatᵀ *ᵥ ((W - What) *ᵥ β + v)) := by
  have hu : IsUnit (Whatᵀ * What).det := isUnit_iff_ne_zero.2 hW
  have e : W *ᵥ β + v = What *ᵥ β + ((W - What) *ᵥ β + v) := by
    rw [Matrix.sub_mulVec]; abel
  rw [olsCoef, e, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    add_sub_cancel_left]

/-- Hansen, p. 365: if the coefficients on the generated regressors are zero, `β = (β₁, 0)`, with
`W = (W₁, W₂)` and `Ŵ = (W₁, Ŵ₂)`, then `(W − Ŵ)β = 0` and `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'v`. -/
theorem gen_beta2_zero {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (W1 : Matrix m k₁ ℝ) (W2 What2 : Matrix m k₂ ℝ) (β₁ : k₁ → ℝ)
    (v : m → ℝ) (hW : ((fromCols W1 What2)ᵀ * fromCols W1 What2).det ≠ 0) :
    olsCoef (fromCols W1 What2) (fromCols W1 W2 *ᵥ Sum.elim β₁ 0 + v) - Sum.elim β₁ 0 =
      ((fromCols W1 What2)ᵀ * fromCols W1 What2)⁻¹ *ᵥ ((fromCols W1 What2)ᵀ *ᵥ v) := by
  rw [eq_12_50 _ _ _ _ hW]
  congr 2
  rw [Matrix.sub_mulVec, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim]
  simp

/-- Hansen, (12.54)–(12.55), p. 366: with a least squares first step `Â = (Z'Z)⁻¹Z'X`, `X = ZA + U`,
`Ŵ = ZÂ`, `W = ZA` and `Y = Wβ + v`: `β̂ − β = (Â'Z'ZÂ)⁻¹Â'Z'e` with `e = v − Uβ = Y − Xβ`. -/
theorem gen_ls (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (A : Matrix l k ℝ)
    (U : Matrix m k ℝ) (β : k → ℝ) (v : m → ℝ)
    (hW : ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ *
      (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))).det ≠ 0) :
    olsCoef (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)))) ((Z * A) *ᵥ β + v) - β =
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)))))⁻¹ *ᵥ
          ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ *ᵥ (v - U *ᵥ β)) ∧
      (Z * A) *ᵥ β + v - (Z * A + U) *ᵥ β = v - U *ᵥ β := by
  set Ah := (Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)) with hAh
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hkey : (Z * Ah)ᵀ * (Z * A - Z * Ah) = -((Z * Ah)ᵀ * U) := by
    have e1 : Zᵀ * (Z * Ah) = Zᵀ * (Z * A + U) := by
      rw [← Matrix.mul_assoc, hAh, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZu,
        Matrix.one_mul]
    rw [transpose_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, e1,
      Matrix.mul_add, ← Matrix.mul_assoc Zᵀ Z A]
    simp only [Matrix.mul_assoc, Matrix.mul_add]
    abel
  refine ⟨?_, by rw [Matrix.add_mulVec]; abel⟩
  rw [eq_12_50 _ _ _ _ hW]
  congr 1
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hkey, Matrix.neg_mulVec, Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec]
  abel

/-- Hansen, p. 367: the covariance estimator (12.57) with `Ŵ = ZÂ`, `Â = (Z'Z)⁻¹Z'X`, is the 2SLS
estimator (12.40): `(Ŵ'Ŵ)⁻¹(Ŵ'DŴ)(Ŵ'Ŵ)⁻¹` (`D = diag(êᵢ²)`, any `D`) is Hayashi's
`sandwich (Z'X) (Z'Z)⁻¹ (Z'DZ)` (the scaling by `n` cancels). -/
theorem gen_vhat_eq (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (X : Matrix m k ℝ) (D : Matrix m m ℝ) :
    ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))))⁻¹ *
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * D * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))) *
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))))⁻¹ =
      sandwich (Zᵀ * X) (Zᵀ * Z)⁻¹ (Zᵀ * D * Z) := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hsym : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have ht : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ = (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * Zᵀ := by
    rw [transpose_mul, transpose_mul, hsym, Matrix.mul_assoc]
  have hG : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))) =
      (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [ht]
    calc (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))
        = (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * ((Zᵀ * Z) * (Zᵀ * Z)⁻¹) * (Zᵀ * X) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one]
  have hM : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * D * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))) =
      (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * (Zᵀ * D * Z) * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [ht]
    simp only [Matrix.mul_assoc]
  rw [hG, hM, sandwich]

omit [Fintype m] in
/-- Hansen, (12.56), p. 366: with `E[ZX'] = E[ZZ']A` (`Q = E[ZZ']` symmetric and nonsingular), the
2SLS asymptotic variance is `(A'QA)⁻¹(A'ΩA)(A'QA)⁻¹`. -/
theorem gen_vbeta_eq (Q Om : Matrix l l ℝ) (hQ : Q.det ≠ 0) (hQt : Qᵀ = Q)
    (A : Matrix l k ℝ) :
    sandwich (Q * A) Q⁻¹ Om = (Aᵀ * Q * A)⁻¹ * (Aᵀ * Om * A) * (Aᵀ * Q * A)⁻¹ := by
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have h1 : (Q * A)ᵀ * Q⁻¹ * (Q * A) = Aᵀ * Q * A := by
    rw [transpose_mul, hQt]
    calc Aᵀ * Q * Q⁻¹ * (Q * A) = Aᵀ * (Q * Q⁻¹) * Q * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * Q * A := by rw [Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
  have h2 : (Q * A)ᵀ * Q⁻¹ * Om * Q⁻¹ * (Q * A) = Aᵀ * Om * A := by
    rw [transpose_mul, hQt]
    calc Aᵀ * Q * Q⁻¹ * Om * Q⁻¹ * (Q * A) = Aᵀ * (Q * Q⁻¹) * Om * (Q⁻¹ * Q) * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * Om * A := by
          rw [Matrix.mul_nonsing_inv _ hQu, Matrix.nonsing_inv_mul _ hQu, Matrix.mul_one,
            Matrix.mul_one]
  rw [sandwich, h1, h2]

/-- Hansen, **Theorem 12.11** (p. 367): with the least squares first step, the generated
regressor estimator is 2SLS (`eq_12_29`), and under Assumption 12.2 for `(Y, X, Z)` with
`E[ZX'] = E[ZZ']A` ((12.54) with `E[Zu'] = 0`): `√n(β̂ − β) →d N(0, V_β)`,
`V_β = (A'E[ZZ']A)⁻¹(A'E[ZZ'e²]A)(A'E[ZZ']A)⁻¹` (12.56), `e = Y − X'β` (12.55), and
`V̂_β →p V_β` ((12.57) = (12.40)). -/
theorem theorem_12_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l}
    {β : EuclideanSpace ℝ k} (h : Assumption122 P y X Z β) (A : Matrix l k ℝ)
    (hA : sigmaXZ P Z X = sigmaXX P Z * A) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 ((Aᵀ * sigmaXX P Z * A)⁻¹ *
          (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹)) ∧
      PlimMat P (vHatTsls y X Z) ((Aᵀ * sigmaXX P Z * A)⁻¹ *
          (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹) := by
  have hV : sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
      (Aᵀ * sigmaXX P Z * A)⁻¹ * (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹ := by
    rw [hA]
    exact gen_vbeta_eq _ _ h.base.posDef.det_pos.ne' h.base.posDef.isHermitian A
  rw [← hV]
  exact ⟨theorem_12_2 h, (theorem_12_3 h).1⟩

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exact tests with generated regressors and for endogeneity (Theorems 12.10 and 12.15)

Hansen, *Econometrics* (2022), §12.26, p. 366 (Theorem 12.10) and §12.29, p. 373
(Theorem 12.15). Both are conditional on `(X, Z)`: the generated regressors `Ŵ = (W₁, Ŵ₂)` with
`Â = A(X, Z)`, and the control-function regressors `(X, Û₂)` with `Û₂ = M_ZX₂`, are then fixed
matrices, and the normal-regression results of Hansen Chapter 5 apply
(`Hansen.NormalRegression.theorem_5_12`, `theorem_5_13`).

* **Theorem 12.10** (`theorem_12_10`): if `v | X, Z ~ N(0, σ²Iₙ)` and `H₀ : β₂ = 0`, the `F`
  statistic for `β₂ = 0` in the regression of `Y` on `(W₁, Ŵ₂)` has the exact `F_{q,n−k}` law and
  the homoskedastic `t`-statistics for the coefficients on `W₁` have the exact `t_{n−k}` law.
  Hansen prints "exact `N(0, 1)`" for the `t`-statistics; with the estimated `s²` the exact law
  is Student's `t_{n−k}` (corrections).
* **Theorem 12.15** (`theorem_12_15`): if `e | X, Z ~ N(0, σ²Iₙ)` and `H₀ : α = 0`
  (`X₂` exogenous), the `F` statistic for `α = 0` in the control function regression (12.63) of `Y`
  on `(X, Û₂)` is exactly `F(k₂, n − k − k₂)`, i.e. `F(k₂, n − k₁ − 2k₂)` with `k = k₁ + k₂`.
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Matrix WithLp
open Econometrics.MatrixAlgebra Econometrics.SamplingDistributions Hansen.NormalRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k₁ q : Type*} [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype q]
  [DecidableEq q]

/-- Hansen, **Theorem 12.10** (p. 366), corrected: conditionally on `(X, Z)` (so that `W₁` and
`Ŵ₂ = Ŵ₂(X, Z)` are fixed, `[W₁ Ŵ₂]` of full column rank `k < n`), if `v ~ N(0, σ²Iₙ)` and
`H₀ : β₂ = 0` holds, `Y = W₁β₁ + v`, then the `F` statistic (12.53) has the exact `F_{q,n−k}`
law, the test "reject if `F > c`" with `P[F_{q,n−k} ≥ c] = α` has size `α`, and each
homoskedastic `t`-statistic has the exact `t_{n−k}` law. -/
theorem theorem_12_10 [Nonempty q] {σ : ℝ} (hσ : 0 < σ) {v : Ω → EuclideanSpace ℝ n}
    (hv : HasLaw v (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (W1 : Matrix n k₁ ℝ) (What2 : Matrix n q ℝ)
    (hW : ((fromCols W1 What2)ᵀ * fromCols W1 What2).det ≠ 0)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (β₁ : k₁ → ℝ) {c α : ℝ}
    (hc : (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))).real {x | c ≤ x} = α)
    (j : k₁) :
    HasLaw (fun ω => fStat W1 What2 (W1 *ᵥ β₁ + ofLp (v ω)))
        (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))) P ∧
      P.real {ω | c < fStat W1 What2 (W1 *ᵥ β₁ + ofLp (v ω))} = α ∧
      HasLaw (fun ω => tStat (fromCols W1 What2) (W1 *ᵥ β₁ + ofLp (v ω)) (Sum.inl j) (β₁ j))
        (studentT (Fintype.card n - Fintype.card (k₁ ⊕ q))) P := by
  obtain ⟨hF, hsize⟩ := theorem_5_13 hσ hv W1 What2 hW hnk β₁ hc
  refine ⟨hF, hsize, ?_⟩
  have e : W1 *ᵥ β₁ = fromCols W1 What2 *ᵥ Sum.elim β₁ 0 := by
    rw [fromCols_mulVec_sumElim]; simp
  have h := theorem_5_8 hσ hv (fromCols W1 What2) hW hnk (Sum.elim β₁ 0) (Sum.inl j)
  simpa only [e, Sum.elim_inl] using h

/-- Hansen, **Theorem 12.15** (p. 373): conditionally on `(X, Z)`, if `e ~ N(0, σ²Iₙ)` and the
regressors are exogenous (`H₀`, so `Y = Xβ + e` and `α = 0` in (12.63)), the `F` statistic for
`α = 0` in the regression of `Y` on `(X, Û₂)`, `Û₂ = M_ZX₂`, has the exact `F(k₂, n − k − k₂)`
law (`k = k₁ + k₂`: `F(k₂, n − k₁ − 2k₂)`), and the test with `P[F ≥ c] = α` has exact size
`α`. -/
theorem theorem_12_15 [Nonempty q] {l : Type*} [Fintype l] [DecidableEq l] {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ n}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k₁ ℝ)
    (Z : Matrix n l ℝ) (X2 : Matrix n q ℝ)
    (hW : ((fromCols X (annMat Z * X2))ᵀ * fromCols X (annMat Z * X2)).det ≠ 0)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (β : k₁ → ℝ) {c α : ℝ}
    (hc : (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))).real {x | c ≤ x} = α) :
    HasLaw (fun ω => fStat X (annMat Z * X2) (X *ᵥ β + ofLp (e ω)))
        (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))) P ∧
      P.real {ω | c < fStat X (annMat Z * X2) (X *ᵥ β + ofLp (e ω))} = α :=
  theorem_5_13 hσ he X (annMat Z * X2) hW hnk β hc

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Control functions, endogeneity and overidentification tests (Hansen §§12.26, 12.28–12.32)

Hansen, *Econometrics* (2022), §12.26, pp. 365–366, and §§12.28–12.32, pp. 370–381.

Algebra (data matrices):
* (12.60)–(12.61) (`eq_12_61`): least squares of `Y` on `(X, Û₂)`, `Û₂ = M_ZX₂` the reduced-form
  residuals (the control function regression), gives the 2SLS coefficient on `X`; the key step
  `M_{Û₂}X = P_ZX` (`tests_ann_control`);
* the Durbin–Wu–Hausman step (p. 374, `tests_dwh_contrast`): `β̂₁ − β̃₁ = (X₁'X₁)⁻¹X₁'X₂(β̃₂ − β̂₂)`
  for any two estimators satisfying the `X₁` normal equations (OLS and 2SLS do,
  `tests_tsls_normal_X1`), so the full contrast carries no information beyond `β̂₂ − β̃₂`;
* Basmann's statistic is an increasing function of Sargan's (p. 377, `tests_basmann`); Sargan's
  statistic and 2SLS are invariant to `Z ↦ ZC` (p. 378, `tests_rotation`).

Distribution theory:
* **Theorem 12.10** (`theorem_12_10`): with `Â = A(X, Z)` and `v | X, Z ~ N(0, σ²)`, conditional on
  `(X, Z)` the regressors `Ŵ = (W₁, Ŵ₂)` are fixed and under `H₀ : β₂ = 0` the `F` statistic is
  exactly `F_{q,n−k}` and each `t`-statistic is exactly `t_{n−k}` (Hansen Ch 5's
  `theorem_5_13`, `theorem_5_12`). The printed claim that the `t`-statistics are exactly
  `N(0, 1)` is not right for the homoskedastic `t`-statistic (corrections).
* **Theorem 12.15** (`theorem_12_15`): `e | X, Z ~ N(0, σ²)` ⇒ the control-function `F` statistic
  for `α = 0` is exactly `F(k₂, n − k₁ − 2k₂)` (Ch 5's `theorem_5_13` with regressors `(X, Û₂)`).
* **Theorem 12.16** (`theorem_12_16`): Sargan's `S →d χ²_{ℓ−k}` under Assumption 12.2 and
  `E[e² | Z] = σ²` (Hayashi's Proposition 3.9(d), `prop_3_9_d`), with the size statement.
* **Theorem 12.17** (`theorem_12_17`): the Sargan difference `C = S − S_a` and `C*` (with the
  full-sample `σ̂²`) are both `→d χ²_{ℓ_b}` (Hayashi's Proposition 3.7, `prop_3_7`, applied with
  `Ŝ = σ̂²Q̂_ZZ` and `Ŝ₁₁ = σ̃²Q̂_{Z_aZ_a}` or `σ̂²Q̂_{Z_aZ_a}`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM
open Hansen.LeastSquaresAlgebra

variable {m k l : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype l]
  [DecidableEq l]

/-! ### The control function regression -/

/-- Hansen, p. 371: with `X = [Z₁, X₂]`, `Z₁ = ZS`, and `Û₂ = M_ZX₂`, `M_{Û₂}X = [Z₁, P_ZX₂] =
P_ZX` (`Û₂'Z₁ = 0` and `Û₂'X₂ = Û₂'Û₂`). -/
theorem tests_ann_control {k₁ k₂ : Type*} [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (X2 : Matrix m k₂ ℝ) (hU : ((annMat Z * X2)ᵀ * (annMat Z * X2)).det ≠ 0) :
    annMat (annMat Z * X2) * fromCols (Z * S) X2 = projMat Z * fromCols (Z * S) X2 := by
  have hMZ1 : annMat Z * (Z * S) = 0 := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul,
      Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S, sub_self]
  set U := annMat Z * X2
  have hUt : Uᵀ = X2ᵀ * annMat Z := by rw [transpose_mul, idem_annMat_transpose]
  have hUZ1 : Uᵀ * (Z * S) = 0 := by rw [hUt, Matrix.mul_assoc, hMZ1, Matrix.mul_zero]
  have hUX2 : Uᵀ * X2 = Uᵀ * U := by
    rw [hUt, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat Z),
      idem_annMat_idempotent Z hZ]
  have h1 : annMat U * (Z * S) = Z * S := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul, projMat, Matrix.mul_assoc, hUZ1,
      Matrix.mul_zero, sub_zero]
  have h2 : annMat U * X2 = projMat Z * X2 := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul, projMat, Matrix.mul_assoc, hUX2,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hU), Matrix.mul_one]
    simp only [U, annMat, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [Matrix.mul_fromCols, Matrix.mul_fromCols, h1, h2,
    Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S]

/-- Hansen, **(12.61)**, pp. 370–371: least squares of `Y` on `(X, Û₂)` gives
`β̂ = (X̃'X̃)⁻¹X̃'Y` with `X̃ = M_{Û₂}X = P_ZX`, i.e. `β̂ = (X'P_ZX)⁻¹X'P_ZY = β̂_2sls`: the control
function estimator of `β` is 2SLS (FWL, Hansen Ch 3's `eq_3_39`). -/
theorem eq_12_61 {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) (X2 : Matrix m k₂ ℝ)
    (hU : ((annMat Z * X2)ᵀ * (annMat Z * X2)).det ≠ 0)
    (hX : ((fromCols (fromCols (Z * S) X2) (annMat Z * X2))ᵀ *
      fromCols (fromCols (Z * S) X2) (annMat Z * X2)).det ≠ 0) (y : m → ℝ) :
    (fun j => olsCoef (fromCols (fromCols (Z * S) X2) (annMat Z * X2)) y (Sum.inl j)) =
      tslsData Z (fromCols (Z * S) X2) y := by
  set X := fromCols (Z * S) X2
  set U := annMat Z * X2
  have h := (eq_3_39 X U hX y one_ne_zero).2.2.2.2.1
  rw [h, one_smul, one_smul]
  have hM := tests_ann_control Z hZ S X2 hU
  have hMt : Xᵀ * annMat U = Xᵀ * projMat Z := by
    have := congrArg transpose hM
    rwa [transpose_mul, transpose_mul, idem_annMat_transpose, idem_projMat_transpose] at this
  have hMM : Xᵀ * annMat U * X = Xᵀ * projMat Z * X := by
    rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc]
  rw [hMM, hMt, tslsData]

/-! ### Durbin–Wu–Hausman -/

omit [DecidableEq m] in
/-- Hansen, p. 374: if `(b₁, b₂)` and `(c₁, c₂)` both satisfy the `X₁` normal equations
`X₁'(Y − X₁β₁ − X₂β₂) = 0` (as OLS and 2SLS do), then
`b₁ − c₁ = (X₁'X₁)⁻¹X₁'X₂(c₂ − b₂)`: the contrast of the coefficients on `X₁` is a linear function
of the contrast on `X₂`, so the full contrast gives the same statistic. -/
theorem tests_dwh_contrast {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (X1 : Matrix m k₁ ℝ) (X2 : Matrix m k₂ ℝ) (hX1 : (X1ᵀ * X1).det ≠ 0) (y : m → ℝ)
    (b₁ c₁ : k₁ → ℝ) (b₂ c₂ : k₂ → ℝ) (hb : X1ᵀ *ᵥ (y - X1 *ᵥ b₁ - X2 *ᵥ b₂) = 0)
    (hc : X1ᵀ *ᵥ (y - X1 *ᵥ c₁ - X2 *ᵥ c₂) = 0) :
    b₁ - c₁ = (X1ᵀ * X1)⁻¹ *ᵥ ((X1ᵀ * X2) *ᵥ (c₂ - b₂)) := by
  have hu : IsUnit (X1ᵀ * X1).det := isUnit_iff_ne_zero.2 hX1
  have h : (X1ᵀ * X1) *ᵥ (b₁ - c₁) = (X1ᵀ * X2) *ᵥ (c₂ - b₂) := by
    have e := congrArg₂ (· - ·) hb hc
    simp only [sub_zero, Matrix.mulVec_sub] at e
    simp only [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    linear_combination (exp := 1) -e
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

omit [DecidableEq m] in
/-- Hansen, p. 374: the 2SLS estimator satisfies the `X₁` normal equations when `X₁ = ZS` is among
the instruments (`X₁'ê = X̂₁'ê = 0`). -/
theorem tests_tsls_normal_X1 {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols (Z * S) X2)ᵀ * projMat Z * fromCols (Z * S) X2).det ≠ 0) :
    (Z * S)ᵀ *ᵥ (y - (Z * S) *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j)) -
      X2 *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j))) = 0 := by
  have h := est_fitted_resid Z (fromCols (Z * S) X2) y hX
  rw [Matrix.mul_fromCols, Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S,
    transpose_fromCols, fromRows_mulVec] at h
  have hr : y - fromCols (Z * S) X2 *ᵥ tslsData Z (fromCols (Z * S) X2) y =
      y - (Z * S) *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j)) -
        X2 *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j)) := by
    rw [show tslsData Z (fromCols (Z * S) X2) y = Sum.elim
        (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j))
        (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j)) by
      funext i; rcases i <;> rfl, fromCols_mulVec_sumElim]
    abel
  rw [← hr]
  funext j
  have := congrFun h (Sum.inl j)
  simpa using this

/-! ### Sargan's statistic -/

/-- Hansen, p. 377 (Basmann's statistic): with `σ̃² = σ̂²(1 − S/n)` (`σ̃² = n⁻¹ν̂'ν̂`,
`ν̂ = ê − Zα̂`, so `ν̂'ν̂ = ê'ê − ê'P_Zê`), Basmann's `S σ̂²/σ̃² = S/(1 − S/n)` is a strictly
increasing function of Sargan's `S` on `[0, n)`: the two tests are equivalent. -/
theorem tests_basmann {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun S : ℝ => S / (1 - S / n)) (Set.Ico 0 n) := by
  intro a ha b hb hab
  simp only [Set.mem_Ico] at ha hb
  have h1 : 0 < 1 - a / n := by rw [sub_pos, div_lt_one hn]; exact ha.2
  have h2 : 0 < 1 - b / n := by rw [sub_pos, div_lt_one hn]; exact hb.2
  simp only
  rw [div_lt_div_iff₀ h1 h2]
  have : a * (1 - b / n) - b * (1 - a / n) = a - b := by field_simp; ring
  nlinarith

omit [DecidableEq m] in
/-- Hansen, p. 378: replacing the instruments `Z` by `ZC`, `C` nonsingular, leaves `P_Z`, hence
the 2SLS estimator and Sargan's statistic `ê'P_Zê/σ̂²`, unchanged (F1's
`idem_projMat_mul_right`). -/
theorem tests_rotation (Z : Matrix m l ℝ) (C : Matrix l l ℝ) (hC : C.det ≠ 0)
    (X : Matrix m k ℝ) (y : m → ℝ) :
    projMat (Z * C) = projMat Z ∧ tslsData (Z * C) X y = tslsData Z X y := by
  have h := idem_projMat_mul_right Z C hC
  exact ⟨h, by rw [tslsData, tslsData, h]⟩

/-! ### Theorems 12.16 and 12.17 -/

end Hansen.InstrumentalVariables

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hansen.HypothesisTesting Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares
open Matrix

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : ℕ → Ω → ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, **Theorem 12.16** (p. 377): under Assumption 12.2 and `E[e² | Z] = σ²`, with
`ℓ > k`, Sargan's statistic (12.67) `S = ê'P_Zê/σ̂² →d χ²_{ℓ−k}` (Hayashi's Proposition 3.9(d),
`prop_3_9_d`, in moment form), and `P[S > c] → 1 − G_{ℓ−k}(c)`, so the test with `c` the
`1 − α` quantile has asymptotic size `α`. -/
theorem theorem_12_16 [IsProbabilityMeasure P]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card k))]
    (hKL : Fintype.card k < Fintype.card l) (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (sargan y X Z) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card k)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card l - Fintype.card k)))
        (1 - α) < sargan y X Z n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card k := by omega
  have hS := prop_3_9_d hKL (asy_gmmAssumptions h.base) (asy_assumption35 h) h37 h.base.z_sq
    h.base.x_sq
  refine ⟨hS, ?_⟩
  have h1 := ttest_chiSq_tail hm hS
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-- Hansen, **Theorem 12.17** (p. 380), for `C*`: with the instrument subset `Z_a = F'Z`
(`F` of full column rank `ℓ_a < ℓ`, `rank(F'Q_ZX) = k`), under Assumption 12.2 and
`E[e² | Z] = σ²`, the difference of Sargan statistics computed with the common
`Ŝ = σ̂²Q̂_ZZ` (`σ̂²` from the full-sample 2SLS residuals; `Ŝ_aa = F'ŜF = σ̂²Q̂_{Z_aZ_a}`),
`C* = S − S_a`, satisfies `C* →d χ²_{ℓ_b}`, `ℓ_b = ℓ − ℓ_a` (Hayashi's Proposition 3.7,
`prop_3_7`, with Hayashi's (3.8.2) for `Ŝ`). -/
theorem theorem_12_17 [IsProbabilityMeasure P] {la : Type*} [Fintype la] [DecidableEq la]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card la))]
    (hK : Fintype.card la < Fintype.card l) (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) (F : Matrix l la ℝ) (hF : F.rank = Fintype.card la)
    (h1 : (F.transpose * sigmaXZ P Z X).rank = Fintype.card k) :
    TendstoInDistribution (cStat y X Z F (sHomG y X Z (tsls y X Z))
        (fun n ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F)) atTop id (fun _ => P)
      (chiSq (Fintype.card l - Fintype.card la)) := by
  have hg := asy_gmmAssumptions h.base
  have h5 := asy_assumption35 h
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hS := eq_3_8_2 hg h5 h37 h.base.z_sq h.base.x_sq
  have hSm : ∀ n, Measurable (sHomG y X Z (tsls y X Z) n) := fun n =>
    (homo3_measurable hy hx hz n).2.1.smul (setup_measurable_sxx hz n)
  have hS11 : PlimMat P (fun n ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F)
      (F.transpose * smatG P y X Z β * F) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const F.transpose) hS) (gasy_plimMat_const F)
  have hS11m : ∀ n, Measurable fun ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F :=
    fun n => setup_measurable_matMul (setup_measurable_matMul measurable_const (hSm n))
      measurable_const
  exact prop_3_7 hK hg h5 F hF h1 hS hSm hS11 hS11m

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Durbin–Wu–Hausman statistic equals the control-function Wald statistic (Hansen §12.29)

Hansen, *Econometrics* (2022), §12.29, pp. 373–375. Data matrices: instruments `Z`, the included
exogenous regressors `X₁ = ZS`, the endogenous regressors `X₂`, `X = [X₁, X₂]`; `P = P_Z`,
`P₁ = P_{X₁}`, `M₁ = I − P₁`, `X̃₂ = M₁X₂`, `Q = P_{X̃₂}` and `M_X = I − P_X = I − P₁ − Q`
(`est_projMat_split`). The OLS and 2SLS coefficients on `X₂` are
`β̂₂ = (X̃₂'X̃₂)⁻¹X̃₂'Y` and `β̃₂ = (X₂'(P − P₁)X₂)⁻¹X₂'(P − P₁)Y` (`est_tsls_fwl`).

* `dwh_delta` (p. 375): `Δ = X₂'(P − P₁)X₂(β̃₂ − β̂₂) = X₂'PM_XY`;
* `dwh_qstar` (p. 375): `Q* = X₂'(P − P₁)X₂((X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹)X₂'(P − P₁)X₂ =
  X₂'PM_XPX₂`;
* `dwh_T_eq` (p. 375): `σ̂²T = (β̂₂ − β̃₂)'((X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹)⁻¹(β̂₂ − β̃₂) =
  Y'M_XPX₂(X₂'PM_XPX₂)⁻¹X₂'PM_XY`, the numerator of the homoskedastic Wald statistic for `α = 0`
  in (12.63) (`dwh_wald_eq`: `M_XÛ₂ = −M_XPX₂`), so `T = W⁰` (12.64) with the same `σ̂²`.
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra

variable {m l k₁ k₂ : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
  [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

/-- The projection facts used in the derivation: `PP₁ = P₁ = P₁P`, `QP₁ = 0 = P₁Q`, and
`(P − P₁)X₂ = (P − P₁)X̃₂`. -/
theorem dwh_facts (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) :
    projMat Z * projMat (Z * S) = projMat (Z * S) ∧
      projMat (Z * S) * projMat Z = projMat (Z * S) ∧
      projMat (annMat (Z * S) * X2) * projMat (Z * S) = 0 ∧
      projMat (Z * S) * projMat (annMat (Z * S) * X2) = 0 ∧
      (projMat Z - projMat (Z * S)) * X2 =
        (projMat Z - projMat (Z * S)) * (annMat (Z * S) * X2) := by
  obtain ⟨hPP1, hP1P⟩ := est_projMat_nested Z hZ S
  set X1 := Z * S
  set Xt := annMat X1 * X2
  have hXtX1 : Xtᵀ * X1 = 0 := by
    rw [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, idem_annMat_mul_self X1 h1,
      Matrix.mul_zero]
  have hQP1 : projMat Xt * projMat X1 = 0 := by
    rw [show projMat Xt * projMat X1 =
      Xt * (Xtᵀ * Xt)⁻¹ * (Xtᵀ * X1) * (X1ᵀ * X1)⁻¹ * X1ᵀ by simp only [projMat, Matrix.mul_assoc],
      hXtX1]
    simp
  have hP1Q : projMat X1 * projMat Xt = 0 := by
    have h := congrArg transpose hQP1
    rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose, transpose_zero] at h
  refine ⟨hPP1, hP1P, hQP1, hP1Q, ?_⟩
  have hPP : (projMat Z - projMat X1) * projMat X1 = 0 := by
    rw [Matrix.sub_mul, hPP1, idem_projMat_idempotent X1 h1, sub_self]
  have hX2 : X2 - Xt = projMat X1 * X2 := by
    simp only [Xt, annMat, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [← sub_eq_zero, ← Matrix.mul_sub, hX2, ← Matrix.mul_assoc, hPP, Matrix.zero_mul]

/-- Hansen, p. 375: `Δ = X₂'(P − P₁)X₂(β̃₂ − β̂₂) = X₂'PM_XY`, where `β̃₂` is the 2SLS and
`β̂₂ = (X̃₂'X̃₂)⁻¹X̃₂'Y` the OLS coefficient on `X₂`, and `M_X = I − P₁ − Q`. -/
theorem dwh_delta (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) *ᵥ
        ((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
          ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y) -
        ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ
          ((annMat (Z * S) * X2)ᵀ *ᵥ y)) =
      (X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y := by
  obtain ⟨hPP1, -, -, hP1Q, hcol⟩ := dwh_facts Z hZ S h1 X2
  set X1 := Z * S
  set Xt := annMat X1 * X2
  set D := X2ᵀ * (projMat Z - projMat X1) * X2
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have hDXt : D = X2ᵀ * (projMat Z - projMat X1) * Xt := by
    simp only [D, Matrix.mul_assoc, hcol]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mulVec]
  conv_lhs => rw [show D = X2ᵀ * (projMat Z - projMat X1) * Xt from hDXt]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show X2ᵀ * (projMat Z - projMat X1) * Xt * (Xtᵀ * Xt)⁻¹ * Xtᵀ =
      X2ᵀ * (projMat Z - projMat X1) * projMat Xt by simp only [projMat, Matrix.mul_assoc],
    ← Matrix.sub_mulVec]
  congr 1
  have hin : (projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt =
      projMat Z * (1 - projMat X1 - projMat Xt) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP1, hP1Q]
    abel
  calc X2ᵀ * (projMat Z - projMat X1) - X2ᵀ * (projMat Z - projMat X1) * projMat Xt
      = X2ᵀ * ((projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt) := by
        rw [Matrix.mul_assoc X2ᵀ _ (projMat Xt)]
        exact (Matrix.mul_sub _ _ _).symm
    _ = X2ᵀ * projMat Z * (1 - projMat X1 - projMat Xt) := by rw [hin, Matrix.mul_assoc]

/-- Hansen, p. 375: `Q* = D(D⁻¹ − (X₂'M₁X₂)⁻¹)D = X₂'PM_XPX₂` with `D = X₂'(P − P₁)X₂`. -/
theorem dwh_qstar (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) * ((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ -
        ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹) *
        (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) =
      X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
        projMat Z * X2 := by
  obtain ⟨hPP1, hP1P, hQP1, hP1Q, hcol⟩ := dwh_facts Z hZ S h1 X2
  set X1 := Z * S
  set Xt := annMat X1 * X2
  set D := X2ᵀ * (projMat Z - projMat X1) * X2
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have hsym : (projMat Z - projMat X1)ᵀ = projMat Z - projMat X1 := by
    rw [transpose_sub, idem_projMat_transpose, idem_projMat_transpose]
  have hcolt : X2ᵀ * (projMat Z - projMat X1) = Xtᵀ * (projMat Z - projMat X1) := by
    have h := congrArg transpose hcol
    rwa [transpose_mul, transpose_mul, hsym] at h
  have hDXt : D = X2ᵀ * (projMat Z - projMat X1) * Xt := by
    simp only [D, Matrix.mul_assoc, hcol]
  have hDXt' : D = Xtᵀ * (projMat Z - projMat X1) * X2 := by
    simp only [D, hcolt]
  have e1 : D * (D⁻¹ - (Xtᵀ * Xt)⁻¹) * D = D - D * (Xtᵀ * Xt)⁻¹ * D := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hDu, Matrix.sub_mul, Matrix.one_mul]
  have e2 : D * (Xtᵀ * Xt)⁻¹ * D =
      X2ᵀ * (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) * X2 := by
    conv_lhs => rw [show D * (Xtᵀ * Xt)⁻¹ * D = D * (Xtᵀ * Xt)⁻¹ * D from rfl]
    rw [show D * (Xtᵀ * Xt)⁻¹ * D = (X2ᵀ * (projMat Z - projMat X1) * Xt) * (Xtᵀ * Xt)⁻¹ *
        (Xtᵀ * (projMat Z - projMat X1) * X2) by rw [← hDXt, ← hDXt']]
    simp only [projMat, Matrix.mul_assoc]
  rw [e1, e2]
  have hin : (projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt *
      (projMat Z - projMat X1) =
      projMat Z * (1 - projMat X1 - projMat Xt) * projMat Z := by
    have hPi := idem_projMat_idempotent Z hZ
    have e : (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) =
        projMat Z * projMat Xt * projMat Z := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.mul_assoc (projMat Z) (projMat Xt) (projMat X1), hQP1, hP1Q]
      simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    rw [e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPi, hPP1, hP1P]
  have hD' : D - X2ᵀ * (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) * X2 =
      X2ᵀ * ((projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt *
        (projMat Z - projMat X1)) * X2 := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hD', hin]
  simp only [Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype k₁] [DecidableEq k₁] in
/-- `(Dd)'(DVD)⁻¹(Dd) = d'V⁻¹d` for symmetric nonsingular `D`. -/
theorem dwh_quad (D V : Matrix k₂ k₂ ℝ) (hD : D.det ≠ 0) (hDt : Dᵀ = D) (d : k₂ → ℝ) :
    (D *ᵥ d) ⬝ᵥ ((D * V * D)⁻¹ *ᵥ (D *ᵥ d)) = d ⬝ᵥ (V⁻¹ *ᵥ d) := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have key : ∀ (A B : Matrix k₂ k₂ ℝ) (u v : k₂ → ℝ),
      (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((Aᵀ * B) *ᵥ v) := by
    intro A B u v
    rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.mulVec_mulVec, key, hDt, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  congr 2
  calc D * (D⁻¹ * (V⁻¹ * D⁻¹) * D) = (D * D⁻¹) * V⁻¹ * (D⁻¹ * D) := by
        simp only [Matrix.mul_assoc]
    _ = V⁻¹ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
        Matrix.mul_one]

/-- Hansen, (12.64), p. 375: the Durbin–Wu–Hausman quadratic form in the coefficient contrast
`β̂₂ − β̃₂` (OLS minus 2SLS), with `V = (X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹`, equals
`Y'M_XPX₂(X₂'PM_XPX₂)⁻¹X₂'PM_XY`, `M_X = I − P₁ − Q`: `σ̂²T = Δ'Q*⁻¹Δ`. -/
theorem dwh_T_eq (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y) -
        (X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
          ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y)) ⬝ᵥ
      (((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ -
          ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹)⁻¹ *ᵥ
        (((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y) -
          (X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
            ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y))) =
      ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y) ⬝ᵥ
        ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
          projMat Z * X2)⁻¹ *ᵥ
          ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y)) := by
  set D := X2ᵀ * (projMat Z - projMat (Z * S)) * X2
  set V := D⁻¹ - ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹
  set b := ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y)
  set c := D⁻¹ *ᵥ ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y)
  have hDt : Dᵀ = D := by
    simp only [D, transpose_mul, transpose_transpose, transpose_sub, idem_projMat_transpose,
      Matrix.mul_assoc]
  have hdel : D *ᵥ (b - c) =
      -((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y) := by
    rw [← dwh_delta Z hZ S h1 X2 y hD, ← Matrix.mulVec_neg, neg_sub]
  have hq : D * V * D = X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
      projMat Z * X2 := dwh_qstar Z hZ S h1 X2 hD
  have h := dwh_quad D V hD hDt (b - c)
  rw [hdel, hq, Matrix.mulVec_neg, neg_dotProduct_neg] at h
  exact h.symm

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Local average treatment effects (Hansen §12.34, and the Wald slope (12.27))

Hansen, *Econometrics* (2022), §12.11, pp. 343–344 ((12.27)), and §12.34, pp. 382–385.

Potential outcomes (Hansen §2.30; Ch 2's `causalEffect`): an unobservable `U`, the instrument
`Z ∈ {0, 1}` (`Bool`), the treatment `X = g(Z, U)` (`Bool`, `X(z) = g(z, U)`) and the outcome
`Y = h(X, U)` (`Y(x) = h(x, U)`), with causal effect `C = Y(1) − Y(0)`. The conditional means
given an event `A` of positive probability are `E[f | A] = E[f 1_A]/P[A]` (`lateCondMean`).

* (12.27) (`eq_12_27`): if `Y = Xβ + α + e` with `E[e | Z = 1] = E[e | Z = 0] = 0`, then
  `β = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])`.
* **Assumption 12.3** (`Assumption123`): `U` and `Z` independent, `P[X(1) − X(0) < 0] = 0`
  (no defiers); jointly satisfiable with compliers of positive probability (`late_instance`).
* (12.68) (`eq_12_68`): under Assumption 12.3,
  `E[Y | Z = 1] − E[Y | Z = 0] = E[C 1{complier}]`, `E[X | Z = 1] − E[X | Z = 0] =
  P[X(1) − X(0) = 1]`, and `LATE = E[C | X(1) > X(0)]` is the Wald ratio.

Printed errors in the proof on pp. 384–385 (corrections):
* the display `Y = Y(0) + X(0)C + Z(X(1) − Y(0))C` should read `Z(X(1) − X(0))C`
  (`late_identity`; the printed one is false, `late_identity_printed_false`);
* `E[X | X = 1] − E[X | Z = 0]` should read `E[X | Z = 1] − E[X | Z = 0]`: `E[X | X = 1] = 1`,
  and in `late_instance` `P[X(1) − X(0) = 1] = 1/2` while `E[X | X = 1] − E[X | Z = 0] = 1`
  (`late_step_printed_false`);
* "the independence of `u` and `Z`" refers to `U` (notation).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The conditional mean `E[f | A] = E[f 1_A]/P[A]` given an event `A` (Hansen's `E[Y | Z = 1]`
etc. for a binary conditioning variable). -/
noncomputable def lateCondMean (P : Measure Ω) (f : Ω → ℝ) (A : Set Ω) : ℝ :=
  (∫ ω in A, f ω ∂P) / P.real A

/-- A Boolean as the real `0`/`1`. -/
def lateB (b : Bool) : ℝ := if b then 1 else 0

/-- Hansen, (12.27), p. 344: if `Y = Xβ + α + e` with `E[e | Z = 1] = E[e | Z = 0] = 0` and
`E[X | Z = 1] ≠ E[X | Z = 0]`, then
`β = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])` (any two events `A₁`, `A₀` of
positive probability in place of `{Z = 1}`, `{Z = 0}`). -/
theorem eq_12_27 [IsFiniteMeasure P] {Yv Xv e : Ω → ℝ} {β α : ℝ}
    (hY : ∀ ω, Yv ω = Xv ω * β + α + e ω)
    (hX : Integrable Xv P) (he : Integrable e P) {A₁ A₀ : Set Ω} (h1 : P.real A₁ ≠ 0)
    (h0 : P.real A₀ ≠ 0) (he1 : lateCondMean P e A₁ = 0) (he0 : lateCondMean P e A₀ = 0)
    (hne : lateCondMean P Xv A₁ ≠ lateCondMean P Xv A₀) :
    β = (lateCondMean P Yv A₁ - lateCondMean P Yv A₀) /
      (lateCondMean P Xv A₁ - lateCondMean P Xv A₀) := by
  have hmean : ∀ A : Set Ω, P.real A ≠ 0 →
      lateCondMean P Yv A = lateCondMean P Xv A * β + α + lateCondMean P e A := by
    intro A hA
    have hfin : P A ≠ ∞ := by
      intro h; apply hA; simp [Measure.real, h]
    simp only [lateCondMean]
    have i1 : Integrable (fun ω => Xv ω * β) P := hX.mul_const β
    have i2 : Integrable (fun ω => Xv ω * β + α) P := i1.add (integrable_const α)
    rw [show (fun ω => Yv ω) = fun ω => Xv ω * β + α + e ω from funext hY,
      integral_add i2.integrableOn he.integrableOn,
      integral_add i1.integrableOn (integrable_const α).integrableOn,
      integral_mul_const, setIntegral_const, smul_eq_mul]
    field_simp
  rw [hmean A₁ h1, hmean A₀ h0, he1, he0]
  have hd : lateCondMean P Xv A₁ - lateCondMean P Xv A₀ ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- Hansen, p. 384, corrected: for the potential outcomes, `X = X(0) + Z(X(1) − X(0))` and
`Y = Y(0) + X(0)C + Z(X(1) − X(0))C` (all values `0`/`1` as reals). -/
theorem late_identity (z x0 x1 : Bool) (y0 y1 : ℝ) :
    lateB (if z then x1 else x0) = lateB x0 + lateB z * (lateB x1 - lateB x0) ∧
      (if (if z then x1 else x0) then y1 else y0) =
        y0 + lateB x0 * (y1 - y0) + lateB z * (lateB x1 - lateB x0) * (y1 - y0) := by
  cases z <;> cases x0 <;> cases x1 <;> simp [lateB]

/-- Hansen, p. 384, as printed: `Y = Y(0) + X(0)C + Z(X(1) − Y(0))C` is false: with
`Y(0) = 1`, `Y(1) = 3`, `X(0) = 0`, `X(1) = 1`, `Z = 1` the outcome is `Y = Y(1) = 3` but the
printed expression is `1`. -/
theorem late_identity_printed_false :
    ¬ ∀ (z x0 x1 : Bool) (y0 y1 : ℝ), (if (if z then x1 else x0) then y1 else y0) =
      y0 + lateB x0 * (y1 - y0) + lateB z * (lateB x1 - y0) * (y1 - y0) := by
  intro h
  have := h true false true 1 3
  norm_num [lateB] at this

variable {Υ : Type*} [MeasurableSpace Υ]

variable (P : Measure Ω) (Z : Ω → Bool) (U : Ω → Υ) (g : Bool → Υ → Bool) in
/-- Hansen, **Assumption 12.3** (p. 384): `U` and `Z` are independent, and
`P[X(1) − X(0) < 0] = 0` (no defiers: the event `X(1) = 0, X(0) = 1` is null). -/
structure Assumption123 : Prop where
  /-- `U` and `Z` are independent. -/
  indep : IndepFun Z U P
  /-- `P[X(1) − X(0) < 0] = 0`. -/
  monotone : P {ω | g true (U ω) = false ∧ g false (U ω) = true} = 0

omit [MeasurableSpace Υ] in
/-- Pointwise: `Y(X(1)) − Y(X(0)) = (X(1) − X(0))C`. -/
theorem late_diff (x0 x1 : Bool) (y0 y1 : ℝ) :
    (if x1 then y1 else y0) - (if x0 then y1 else y0) = (lateB x1 - lateB x0) * (y1 - y0) := by
  cases x0 <;> cases x1 <;> simp [lateB]

/-- Under independence of `Z` and `U`, `E[f(U) 1{Z = z}] = P[Z = z]E[f(U)]`. -/
theorem late_setIntegral_indep [IsProbabilityMeasure P] {Z : Ω → Bool} {U : Ω → Υ}
    (hZ : Measurable Z) (hU : Measurable U) (hind : IndepFun Z U P) {f : Υ → ℝ}
    (hf : Measurable f) (z : Bool) :
    ∫ ω in Z ⁻¹' {z}, f (U ω) ∂P = P.real (Z ⁻¹' {z}) * ∫ ω, f (U ω) ∂P := by
  have hs : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
  have hind2 : IndepFun (fun ω => (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) ω)
      (fun ω => f (U ω)) P := by
    have h := hind.comp (φ := fun b : Bool => if b = z then (1 : ℝ) else 0) (ψ := f)
      (measurable_of_countable _) hf
    refine h.congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    by_cases hω : Z ω = z <;> simp [Set.indicator, hω]
  rw [← integral_indicator hs]
  have e : (Z ⁻¹' {z}).indicator (fun ω => f (U ω)) =
      fun ω => (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) ω * f (U ω) := by
    funext ω
    by_cases hω : ω ∈ Z ⁻¹' {z} <;> simp [Set.indicator, hω]
  rw [e]
  refine (hind2.integral_mul_eq_mul_integral
    ((measurable_const.indicator hs).aestronglyMeasurable)
    ((hf.comp hU).aestronglyMeasurable)).trans ?_
  rw [show (Z ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) = (Z ⁻¹' {z}).indicator 1 from rfl,
    integral_indicator_one hs]

/-- Hansen, **(12.68)** (p. 383; proof pp. 384–385, corrected): under Assumption 12.3, with
`P[Z = 1]`, `P[Z = 0]` positive and `Y(0)`, `Y(1)` integrable,
`E[Y | Z = 1] − E[Y | Z = 0] = E[C 1{X(1) > X(0)}]`,
`E[X | Z = 1] − E[X | Z = 0] = P[X(1) − X(0) = 1]`, and if the compliers have positive probability
`LATE = E[C | X(1) > X(0)] = (E[Y | Z = 1] − E[Y | Z = 0])/(E[X | Z = 1] − E[X | Z = 0])`. -/
theorem eq_12_68 [IsProbabilityMeasure P] {Z : Ω → Bool} {U : Ω → Υ} {g : Bool → Υ → Bool}
    {h : Bool → Υ → ℝ} (hA : Assumption123 P Z U g) (hZ : Measurable Z) (hU : Measurable U)
    (hg : ∀ z, Measurable (g z)) (hh : ∀ x, Measurable (h x))
    (hint : ∀ x, Integrable (fun ω => h x (U ω)) P) (hz1 : P.real (Z ⁻¹' {true}) ≠ 0)
    (hz0 : P.real (Z ⁻¹' {false}) ≠ 0) :
    lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
        lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false}) =
      ∫ ω in {ω | g true (U ω) = true ∧ g false (U ω) = false},
        Hansen.ConditionalExpectation.causalEffect h (U ω) ∂P ∧
    lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
        lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}) =
      P.real {ω | g true (U ω) = true ∧ g false (U ω) = false} ∧
    (P.real {ω | g true (U ω) = true ∧ g false (U ω) = false} ≠ 0 →
      lateCondMean P (fun ω => Hansen.ConditionalExpectation.causalEffect h (U ω))
          {ω | g true (U ω) = true ∧ g false (U ω) = false} =
        (lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
            lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false})) /
          (lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
            lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}))) := by
  set S := {ω | g true (U ω) = true ∧ g false (U ω) = false} with hSdef
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {u : Υ | g true u = true ∧ g false u = false} :=
      ((hg true) (measurableSet_singleton true)).inter ((hg false) (measurableSet_singleton false))
    exact hU h1
  -- the conditional means given `Z = z` are unconditional means of functions of `U`
  have hcond : ∀ (f : Bool → Υ → ℝ), (∀ x, Measurable (f x)) → ∀ z : Bool,
      P.real (Z ⁻¹' {z}) ≠ 0 →
      lateCondMean P (fun ω => f (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {z}) =
        ∫ ω, f (g z (U ω)) (U ω) ∂P := by
    intro f hf z hz
    have hs : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
    have hfm : Measurable fun u => f (g z u) u := by
      have : (fun u => f (g z u) u) = fun u => if g z u then f true u else f false u := by
        funext u; cases g z u <;> rfl
      rw [this]
      exact Measurable.ite ((hg z) (measurableSet_singleton true)) (hf true) (hf false)
    rw [lateCondMean, setIntegral_congr_fun hs (g := fun ω => f (g z (U ω)) (U ω))
      (fun ω hω => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω]),
      late_setIntegral_indep hZ hU hA.indep hfm z]
    field_simp
  -- pointwise differences, and the a.e. reduction to the compliers
  have hnull : ∀ᵐ ω ∂P, ¬ (g true (U ω) = false ∧ g false (U ω) = true) :=
    measure_eq_zero_iff_ae_notMem.1 hA.monotone
  have hY1 := hcond h hh true hz1
  have hY0 := hcond h hh false hz0
  have hXm : ∀ x, Measurable fun _ : Υ => lateB x := fun _ => measurable_const
  have hX1 := hcond (fun x _ => lateB x) hXm true hz1
  have hX0 := hcond (fun x _ => lateB x) hXm false hz0
  have hintY : ∀ z, Integrable (fun ω => h (g z (U ω)) (U ω)) P := by
    intro z
    have : (fun ω => h (g z (U ω)) (U ω)) =
        fun ω => if g z (U ω) then h true (U ω) else h false (U ω) := by
      funext ω; cases g z (U ω) <;> rfl
    rw [this]
    refine Integrable.mono' ((hint true).norm.add (hint false).norm)
      (Measurable.aestronglyMeasurable ?_) (Eventually.of_forall fun ω => ?_)
    · exact Measurable.ite ((hU) ((hg z) (measurableSet_singleton true)))
        ((hh true).comp hU) ((hh false).comp hU)
    · split_ifs <;> simp
  have hintX : ∀ z, Integrable (fun ω => lateB (g z (U ω))) P := fun z =>
    Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by
      unfold lateB
      exact Measurable.ite ((hU) ((hg z) (measurableSet_singleton true))) measurable_const
        measurable_const)) (Eventually.of_forall fun ω => by
          unfold lateB; split_ifs <;> simp)
  have hYdiff : lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {true}) -
      lateCondMean P (fun ω => h (g (Z ω) (U ω)) (U ω)) (Z ⁻¹' {false}) =
      ∫ ω in S, Hansen.ConditionalExpectation.causalEffect h (U ω) ∂P := by
    rw [hY1, hY0, ← integral_sub (hintY true) (hintY false), ← integral_indicator hSm]
    refine integral_congr_ae (hnull.mono fun ω hω => ?_)
    have e := late_diff (g false (U ω)) (g true (U ω)) (h false (U ω)) (h true (U ω))
    simp only [Hansen.ConditionalExpectation.causalEffect, Set.indicator, hSdef,
      Set.mem_ofPred_eq]
    have e1 : h (g true (U ω)) (U ω) =
        if g true (U ω) then h true (U ω) else h false (U ω) := by cases g true (U ω) <;> rfl
    have e0 : h (g false (U ω)) (U ω) =
        if g false (U ω) then h true (U ω) else h false (U ω) := by cases g false (U ω) <;> rfl
    rw [e1, e0, e]
    revert hω
    cases g true (U ω) <;> cases g false (U ω) <;> simp [lateB]
  have hXdiff : lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {true}) -
      lateCondMean P (fun ω => lateB (g (Z ω) (U ω))) (Z ⁻¹' {false}) = P.real S := by
    rw [hX1, hX0, ← integral_sub (hintX true) (hintX false), ← integral_indicator_one hSm]
    refine integral_congr_ae (hnull.mono fun ω hω => ?_)
    simp only [Set.indicator, hSdef, Set.mem_ofPred_eq]
    revert hω
    cases g true (U ω) <;> cases g false (U ω) <;> simp [lateB]
  refine ⟨hYdiff, hXdiff, fun hS => ?_⟩
  rw [hYdiff, hXdiff, lateCondMean]

/-! ### An instance -/

/-- The uniform law on `Bool`. -/
noncomputable def lateMu : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- `(Z, U)` independent and uniform on `Bool × Bool`. -/
noncomputable def lateP : Measure (Bool × Bool) := lateMu.prod lateMu

/-- Treatment choice: `X(z) = z ∧ U` (compliers have `U = 1`, never-takers `U = 0`). -/
def lateG (z u : Bool) : Bool := z && u

/-- `lateMu` is a probability measure. -/
theorem late_isProb_mu : IsProbabilityMeasure lateMu := by
  unfold lateMu; infer_instance

/-- `lateP` is a probability measure. -/
theorem late_isProb : IsProbabilityMeasure lateP := by
  have := late_isProb_mu
  unfold lateP; infer_instance

/-- `lateMu {b} = 1/2`. -/
theorem late_mu_singleton (b : Bool) : lateMu {b} = 2⁻¹ := by
  rw [lateMu, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply]
  simp

/-- **Non-vacuity of Assumption 12.3** (with compliers): `Z` and `U` independent uniform bits,
`X(z) = z ∧ U`: there are no defiers, `P[Z = 1] = P[Z = 0] = 1/2`, and the compliers
`{U = 1}` have probability `1/2`. -/
theorem late_instance :
    Assumption123 lateP Prod.fst Prod.snd lateG ∧ lateP.real (Prod.fst ⁻¹' {true}) = 1 / 2 ∧
      lateP.real (Prod.fst ⁻¹' {false}) = 1 / 2 ∧
      lateP.real {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} = 1 / 2 := by
  have := late_isProb_mu
  have hfst : ∀ b : Bool, lateP.real (Prod.fst ⁻¹' {b}) = 1 / 2 := by
    intro b
    rw [Measure.real, show Prod.fst ⁻¹' ({b} : Set Bool) = ({b} : Set Bool) ×ˢ Set.univ by
      ext ω; simp, lateP, Measure.prod_prod, late_mu_singleton, measure_univ, mul_one]
    simp
  refine ⟨⟨indepFun_prod measurable_id measurable_id, ?_⟩, hfst true, hfst false, ?_⟩
  · have : {ω : Bool × Bool | lateG true ω.2 = false ∧ lateG false ω.2 = true} = ∅ := by
      ext ω; simp [lateG]
    rw [this, measure_empty]
  · have : {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} =
        Set.univ ×ˢ ({true} : Set Bool) := by
      ext ω; simp [lateG]
    rw [this, Measure.real, lateP, Measure.prod_prod, late_mu_singleton, measure_univ, one_mul]
    simp

/-- Hansen, p. 385, as printed: `P[X(1) − X(0) = 1] = E[X | X = 1] − E[X | Z = 0]` is false. In
`late_instance`, `E[X | X = 1] = 1` and `E[X | Z = 0] = 0`, while the compliers have probability
`1/2` (the correct identity uses `E[X | Z = 1] = 1/2`). -/
theorem late_step_printed_false :
    lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) {ω | lateB (lateG ω.1 ω.2) = 1} -
        lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) (Prod.fst ⁻¹' {false}) = 1 ∧
      lateP.real {ω : Bool × Bool | lateG true ω.2 = true ∧ lateG false ω.2 = false} = 1 / 2 := by
  have := late_isProb
  have := late_isProb_mu
  refine ⟨?_, late_instance.2.2.2⟩
  have hA : {ω : Bool × Bool | lateB (lateG ω.1 ω.2) = 1} = ({true} : Set Bool) ×ˢ {true} := by
    ext ω; rcases ω with ⟨a, b⟩; cases a <;> cases b <;> simp [lateB, lateG]
  have hAm : MeasurableSet (({true} : Set Bool) ×ˢ ({true} : Set Bool)) :=
    (measurableSet_singleton true).prod (measurableSet_singleton true)
  have hPA : lateP.real (({true} : Set Bool) ×ˢ ({true} : Set Bool)) = 1 / 4 := by
    rw [Measure.real, lateP, Measure.prod_prod, late_mu_singleton]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have h1 : lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2))
      {ω | lateB (lateG ω.1 ω.2) = 1} = 1 := by
    rw [lateCondMean, hA, setIntegral_congr_fun hAm (g := fun _ => (1 : ℝ)) (fun ω hω => by
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hω
      rcases ω with ⟨a, b⟩
      rw [hω.1, hω.2]; simp [lateB, lateG]), setIntegral_const, smul_eq_mul, mul_one, hPA]
    norm_num
  have h0 : lateCondMean lateP (fun ω => lateB (lateG ω.1 ω.2)) (Prod.fst ⁻¹' {false}) = 0 := by
    have hs : MeasurableSet ((Prod.fst : Bool × Bool → Bool) ⁻¹' ({false} : Set Bool)) :=
      measurable_fst (measurableSet_singleton false)
    rw [lateCondMean, setIntegral_congr_fun hs (g := fun _ => (0 : ℝ)) (fun ω hω => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [lateB, lateG, hω]), integral_zero, zero_div]
  rw [h1, h0, sub_zero]

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification failure and weak instruments (Hansen §§12.35–12.38)

Hansen, *Econometrics* (2022), §12.35, pp. 385–386, §12.36, pp. 387–389, §12.38, pp. 393–396.
The scalar model (12.69) `Y = Xβ + e`, `X = Zγ + u`, with the instrument `Z`, written in Hayashi's
notation of Analytical Exercise 10 (`Hayashi.SingleEquationGMM.WeakIVAssumptions`): instrument
`xᵢ = Zᵢ`, structural error `εᵢ = eᵢ`, reduced-form error `vᵢ = uᵢ`, `gᵢ = (Zᵢeᵢ, Zᵢuᵢ)'` an
ergodic stationary m.d.s. with `S = E[gᵢgᵢ'] > 0` (i.i.d. data are a special case,
`weak_instance`).

* (§12.35, `eq_12_35_iv`) identification failure `γ = 0`:
  `β̂_iv − β = ΣZᵢeᵢ/ΣZᵢuᵢ →d ξ₁/ξ₂`, `(ξ₁, ξ₂) ~ N(0, S)`; the limit is not degenerate, so
  `β̂_iv` is inconsistent (`failure_not_consistent`).
* **Theorem 12.18** for IV/2SLS with `k = ℓ = 1`, `C = 1` (`theorem_12_18_iv`): under the
  local-to-zero reduced form `γ = n^{−1/2}`, `β̂ − β →d ξₑ/(Q_Z + ξ₂)` and `β̂` is inconsistent
  (Hayashi's Analytical Exercise 10(e)–(f), `exercise_3_10_e`, `exercise_3_10_f`).
* (12.83) (`eq_12_83`): with `ρ = 1` the limit of the `t`-ratio is `S₁ = ξ|1 + ξ/μ|`;
  (12.84) (`eq_12_84_event`): `|ξ(1 + ξ/μ)| ≥ x` iff `(ξ + μ/2)² ≥ μ²/4 + xμ` or
  `(ξ + μ/2)² ≤ μ²/4 − xμ`, the event whose probability is the noncentral `χ²₁(μ²/4)` expression.

Not formalised: the OLS and LIML parts of Theorem 12.18 and general `C`, `k₂ > 1`
(the general matrix limit (12.72)); the Cauchy law and median of `ξ₀/ξ₂`; the numerical
Stock–Yogo thresholds (`τ² = 1.70`, `c = 8.7`) and Tables 12.4–12.5.
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, **Theorem 12.18** (p. 389), the 2SLS/IV limit (12.72) for `k = ℓ = 1`, `C = 1`:
under the local-to-zero reduced form `γ = n^{−1/2}`, `β̂_iv − β →d ξₑ/(Q_Z + ξ₂)` with
`(ξₑ, ξ₂) ~ N(0, S)` and `Q_Z = E[Z²]` (Hayashi's `exercise_3_10_e`); `β̂_iv` is inconsistent
(`exercise_3_10_f`). -/
theorem theorem_12_18_iv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ}
    {σx2 : ℝ} (h : WeakIVAssumptions P x ε v σx2) (β : ℝ) :
    TendstoInDistribution (fun n ω => deltaW x ε v β n ω - β) atTop
        (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) (fun _ => P)
        (multivariateGaussian 0 (smatW P x ε v)) ∧
      ¬ TendstoInMeasure P (deltaW x ε v β) atTop (fun _ => β) :=
  ⟨exercise_3_10_e h β, exercise_3_10_f h β⟩

/-- `√n ḡ = n^{−1/2} Σ gᵢ`, the normalised scores `(n^{−1/2}ΣZᵢeᵢ, n^{−1/2}ΣZᵢuᵢ)`. -/
noncomputable def failU (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, gW x ε v t ω

omit [MeasurableSpace Ω] in
/-- The coordinates of `failU`. -/
theorem failure_U_apply (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    failU x ε v n ω 0 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω ∧
      failU x ε v n ω 1 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω := by
  simp [failU, gW, Finset.sum_apply]

/-- The CLT for the scores: `n^{−1/2} Σ gᵢ →d N(0, S)` (F5's `theorem_14_11`). -/
theorem failure_U_conv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (failU x ε v) atTop id (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  obtain ⟨ℱ, hm⟩ := h.mds
  have hF : Measurable fun w : ℝ × ℝ × ℝ =>
      (WithLp.toLp 2 ![w.1 * w.2.1, w.1 * w.2.2] : EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hw : ∀ t, Measurable fun ω => (x t ω, ε t ω, v t ω) := fun t =>
    (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))
  have hst : IsStrictlyStationary P (gW x ε v) := stat_comp hw h.stationary hF
  have herg : IsErgodicProc P (gW x ε v) := erg_comp h.ergodic hF
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => hF.comp (hw t)
  have hclt := theorem_14_11 hm hgm hst herg h.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  exact hclt

/-- Hansen, **§12.35** (p. 386), identification failure `γ = 0` (so `X = u`): the IV estimator
`β̂_iv = ΣZᵢYᵢ/ΣZᵢXᵢ` satisfies `β̂_iv − β →d ξ₁/ξ₂` with `(ξ₁, ξ₂) ~ N(0, S)`, `S = E[gg']`,
`g = (Ze, Zu)'` (the continuous mapping theorem: the ratio is continuous off `{ξ₂ = 0}`, a
null set). -/
theorem eq_12_35_iv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (β : ℝ) :
    TendstoInDistribution (fun n ω => deltaB x ε v 0 β n ω - β) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / u 1) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  set N := multivariateGaussian 0 (smatW P x ε v)
  have hU := failure_U_conv h
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 0 / w 1
  have hρm : Measurable ρ := by fun_prop
  have hnull : N {u : EuclideanSpace ℝ (Fin 2) | id u 1 = 0} = 0 :=
    weak_marginal_null h.S_posDef 1 0
  have hD : N (id ⁻¹' {w | ¬ContinuousAt ρ w}) = 0 := by
    refine measure_mono_null (fun u hu => ?_) hnull
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    by_contra hne
    exact hu (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
  have h6 := theorem_6_7 hU hρm hD
  have hF : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hVF : (N.map id) {w | w 1 = 0} = 0 := by
    rw [Measure.map_id]
    exact hnull
  rw [hVF] at hlim
  have hbad : Tendsto (fun n => (P.map (failU x ε v n)) {w | w 1 = 0}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) hlim
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (h.meas_x t).mul (h.meas_e t)
      · exact (h.meas_x t).mul (h.meas_v t))
  have hUm : ∀ n, Measurable (failU x ε v n) := fun n =>
    Measurable.const_smul (g := fun ω => ∑ t ∈ Finset.range n, gW x ε v t ω)
      (Finset.measurable_fun_sum (Finset.range n) fun t _ => hgm t) (√(n : ℝ))⁻¹
  have hdm : ∀ n, Measurable (deltaB x ε v 0 β n) := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun t _ => (h.meas_x t).mul
      ((((h.meas_x t).mul_const _).add (h.meas_v t)).mul_const _ |>.add (h.meas_e t)))).div
    (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (h.meas_x t).mul (((h.meas_x t).mul_const _).add (h.meas_v t))))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h6.congr (fun n => .rfl) (ae_of_all _ fun u => rfl)) ?_
    fun n => ((hdm n).sub measurable_const).aemeasurable
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbad (Eventually.of_forall fun _ => zero_le) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Measure.map_apply (hUm n) hF.measurableSet]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
  by_contra hne
  apply hω
  have hn' : 0 < n := by omega
  have hs : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn'))
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn'.ne')
  obtain ⟨hU0, hU1⟩ := failure_U_apply x ε v n ω
  have hsum : ∑ t ∈ Finset.range n, x t ω * v t ω ≠ 0 := by
    intro h0; apply hne; rw [hU1, h0, mul_zero]
  simp only [Pi.sub_apply, ρ, hU0, hU1, deltaB, sxyB, sxzB]
  rw [mul_div_mul_left _ _ hs]
  have e1 : ∑ t ∈ Finset.range n, x t ω * (x t ω * 0 + v t ω) =
      ∑ t ∈ Finset.range n, x t ω * v t ω := by simp
  have e2 : ∑ t ∈ Finset.range n, x t ω * ((x t ω * 0 + v t ω) * β + ε t ω) =
      (∑ t ∈ Finset.range n, x t ω * v t ω) * β + ∑ t ∈ Finset.range n, x t ω * ε t ω := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, e2, mul_div_mul_left _ _ hn0]
  field_simp
  ring

/-- Hansen, p. 386: under identification failure `β̂_iv` is inconsistent: if it converged in
probability to `β` its error would converge in law to the point mass at `0`, but the law of
`ξ₁/ξ₂` is not degenerate (`P(ξ₁ = 0) = 0`). -/
theorem failure_not_consistent {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ}
    {σx2 : ℝ} (h : WeakIVAssumptions P x ε v σx2) :
    (multivariateGaussian 0 (smatW P x ε v)) {u : EuclideanSpace ℝ (Fin 2) | u 0 / u 1 = 0} =
      0 := by
  refine measure_mono_null (fun u hu => ?_) (measure_union_null
    (weak_marginal_null h.S_posDef 0 0) (weak_marginal_null h.S_posDef 1 0))
  simp only [Set.mem_ofPred_eq, div_eq_zero_iff] at hu
  rcases hu with hu | hu
  · exact Or.inl hu
  · exact Or.inr hu

/-- Hansen, (12.82)–(12.83), p. 394: with `ρ = 1` (`ξ₁ = ξ₂ = ξ`), the limit of the `t`-ratio
`ξ/√(1 − 2ξ/(μ + ξ) + (ξ/(μ + ξ))²)` is `S₁ = ξ|1 + ξ/μ|` (for `μ ≠ 0`, `μ + ξ ≠ 0`). -/
theorem eq_12_83 {ξ μ : ℝ} (hμ : μ ≠ 0) (h : μ + ξ ≠ 0) :
    ξ / √(1 - 2 * (ξ / (μ + ξ)) + (ξ / (μ + ξ)) ^ 2) = ξ * |1 + ξ / μ| := by
  have e : 1 - 2 * (ξ / (μ + ξ)) + (ξ / (μ + ξ)) ^ 2 = (μ / (μ + ξ)) ^ 2 := by
    field_simp; ring
  rw [e, Real.sqrt_sq_eq_abs, abs_div, div_div_eq_mul_div, show 1 + ξ / μ = (μ + ξ) / μ by
    field_simp, abs_div]
  field_simp

/-- Hansen, (12.84), p. 395: for `μ > 0`, `|ξ(1 + ξ/μ)| ≥ x` iff
`(ξ + μ/2)² ≥ μ²/4 + xμ` or `(ξ + μ/2)² ≤ μ²/4 − xμ` (the quadratic-formula step; with
`ξ ~ N(0, 1)`, `(ξ + μ/2)²` is noncentral `χ²₁(μ²/4)`). -/
theorem eq_12_84_event {ξ μ x : ℝ} (hμ : 0 < μ) :
    x ≤ |ξ * (1 + ξ / μ)| ↔
      μ ^ 2 / 4 + x * μ ≤ (ξ + μ / 2) ^ 2 ∨ (ξ + μ / 2) ^ 2 ≤ μ ^ 2 / 4 - x * μ := by
  have e : ξ * (1 + ξ / μ) = ((ξ + μ / 2) ^ 2 - μ ^ 2 / 4) / μ := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hμ, le_div_iff₀ hμ, le_abs]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

end Hansen.InstrumentalVariables

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen §12.43, pp. 407–413)

The analytic content of Exercises 12.1–12.21 (12.22–12.27 are empirical).

* 12.1 (`exercise_12_1`): with a dummy instrument `D` in `Y = Zβ + e`, `β̂ = Ȳ₁/Z̄₁` (the means
  over `D = 1`).
* 12.2, 12.21 (`exercise_12_2`): GLS with known `σ²(x)` is IV with `Z = X/σ²(X)`.
* 12.3 (`exercise_12_3`): IV never fits better than OLS: `Σẽᵢ² ≥ Σêᵢ²` in every sample.
* 12.4 (`exercise_12_4`): the method of moments estimator of `Γ` is `(Z'Z)⁻¹Z'X`.
* 12.5 (`exercise_12_5`): `rank Γ < k` ⇒ `β` is not identified.
* 12.7 (`exercise_12_7_b`): with `Z = (X, X²)`, 2SLS is OLS (Hayashi `tsls_ols`).
* 12.8 (`exercise_12_8`): supply–demand with exclusions: the demand slope is identified from the
  reduced form iff the supply shifter enters supply (`b₂ ≠ 0`).
* 12.9 (`exercise_12_9`): with fixed `(X, Z)`, `β̂_iv − β = (Z'X)⁻¹Z'e` (unbiased when
  `E[e | X, Z] = 0`) and its conditional variance `(Z'X)⁻¹Z'DZ(X'Z)⁻¹`.
* 12.10 (`exercise_12_10_a`): `E[Xν] = 0` for the control function error.
* 12.11 (`exercise_12_11_c`): the reduced form of `X²` and the identification condition
  `γ₁ ≠ 0`.
* 12.13 (`exercise_12_13`): `H₀ : β₂ = 0` iff `λ₂ = 0` when `rank Γ₂₂ = k₂`.
* 12.14 (`exercise_12_14_a`): the decomposition `β̂₁ = β₁ + b₁ₙ + r₁ₙ`.
* 12.15 (`exercise_12_15_a`, `exercise_12_15_d`): `Z` alone cannot identify `(β₁, β₂)`;
  with `(Z, Z²)` relevance is `π₂ ≠ 0`.
* 12.16 (`exercise_12_16_a`, `exercise_12_16_f`): `β = λ/γ`, `E[Zu] = 0`, and the delta-method
  variance of ILS equals the 2SLS variance.
* 12.17, 12.20 (`exercise_12_20`): the two-step coefficient is 2SLS but the second-stage residual
  variance differs from the 2SLS one (a two-observation example).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- Hansen, **Exercise 12.1**: in `Y = Zβ + e` (scalars) the IV estimator with a dummy
instrument `D` is `β̂ = Σ DᵢYᵢ/Σ DᵢZᵢ = Ȳ₁/Z̄₁`, the ratio of the means over the observations
with `D = 1`. -/
theorem exercise_12_1 (D z y : m → ℝ) (h1 : ∑ i, D i ≠ 0) :
    (∑ i, D i * y i) / ∑ i, D i * z i =
      ((∑ i, D i * y i) / ∑ i, D i) / ((∑ i, D i * z i) / ∑ i, D i) := by
  rw [div_div_div_cancel_right₀ h1]

omit [DecidableEq k] in
/-- Hansen, **Exercises 12.2 and 12.21**: GLS with known `σ²(Xᵢ)` is the IV estimator with the
instrument `Zᵢ = Xᵢ/σ²(Xᵢ)`: `(Z'X)⁻¹Z'Y = (X'D⁻¹X)⁻¹X'D⁻¹Y`, `D = diag(σ²(Xᵢ))`. -/
theorem exercise_12_2 [DecidableEq m] [DecidableEq k] (X : Matrix m k ℝ) (s2 : m → ℝ)
    (y : m → ℝ) :
    ivData (diagonal (fun i => (s2 i)⁻¹) * X) X y =
      (Xᵀ * diagonal (fun i => (s2 i)⁻¹) * X)⁻¹ *ᵥ ((Xᵀ * diagonal (fun i => (s2 i)⁻¹)) *ᵥ y) := by
  rw [ivData, transpose_mul, diagonal_transpose, Matrix.mulVec_mulVec]

/-- Hansen, **Exercise 12.3**: IV never fits better than OLS: for every instrument and every
sample, `Σẽᵢ² ≥ Σêᵢ²` (OLS minimises the sum of squared residuals, Hayashi's (1.2.1)); so the
answer is "no", whether or not `X` is endogenous. -/
theorem exercise_12_3 (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : m → ℝ) (b : k → ℝ) :
    ssr X y (olsCoef X y) ≤ ssr X y b :=
  (eq_1_2_1 X hX y b).2

omit [Fintype k] [DecidableEq k] in
/-- Hansen, **Exercise 12.4**: the sample analogue of `E[Zu'] = 0`, `Z'(X − ZΓ̂) = 0`, holds iff
`Γ̂ = (Z'Z)⁻¹Z'X` (when `Z'Z` is nonsingular). -/
theorem exercise_12_4 (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (G : Matrix l k ℝ) : Zᵀ * (X - Z * G) = 0 ↔ G = (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
  have hu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  constructor
  · intro h
    rw [Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc] at h
    rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · rintro rfl
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul, sub_self]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hansen, **Exercise 12.5**: if `rank Γ < k` then `β` is not identified: some `β' ≠ β` gives the
same reduced form `Γβ' = Γβ` (`eq_12_22`). -/
theorem exercise_12_5 [Finite l] (G : Matrix l k ℝ) (hG : G.rank < Fintype.card k) (β : k → ℝ) :
    ∃ β' : k → ℝ, β' ≠ β ∧ G *ᵥ β' = G *ᵥ β := by
  by_contra hcon
  push Not at hcon
  have h := (eq_12_22 G (β := β) rfl).1 fun b hb => by
    by_contra hne
    exact hcon b hne hb
  omega

omit [Fintype k] [DecidableEq k] in
/-- Hansen, **Exercise 12.7 (b)**: with the instruments `Z = (X, X²)` (so `X = ZF`), 2SLS equals
least squares, since `P_ZX = X` (Hayashi's `tsls_ols`). -/
theorem exercise_12_7_b {k' : Type*} [Fintype k'] [DecidableEq k'] (Z : Matrix m l ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (F : Matrix l k' ℝ) (y : m → ℝ) :
    tslsData Z (Z * F) y = olsCoef (Z * F) y := by
  rw [tslsData, olsCoef]
  exact tsls_ols Z hZ F y

/-- Hansen, **Exercise 12.8**: in `Q = a₀ + a₁P + a₂Y + e₁` (demand), `Q = b₀ + b₁P + b₂W + e₂`
(supply), `a₁ ≠ b₁`, the equilibrium price has reduced-form coefficient `b₂/(a₁ − b₁)` on the wage
`W` and the quantity `a₁b₂/(a₁ − b₁)`; their ratio recovers the demand slope `a₁` exactly when
`b₂ ≠ 0` (symmetrically, supply is identified iff `a₂ ≠ 0`). -/
theorem exercise_12_8 {a0 a1 a2 b0 b1 b2 Y W e1 e2 p q : ℝ} (hab : a1 ≠ b1)
    (hd : q = a0 + a1 * p + a2 * Y + e1) (hs : q = b0 + b1 * p + b2 * W + e2) :
    p = (b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1) ∧
      q = a0 + a2 * Y + e1 + a1 * ((b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1)) ∧
      (b2 ≠ 0 → (a1 * b2 / (a1 - b1)) / (b2 / (a1 - b1)) = a1) := by
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 hab
  have hp : p = (b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1) := by
    field_simp
    linarith
  refine ⟨hp, by rw [hd, hp]; ring, fun hb => ?_⟩
  field_simp

omit [DecidableEq l] in
/-- Hansen, **Exercise 12.9**: with `(X, Z)` fixed (just identified, `Z'X` nonsingular) and
`Y = Xβ + e`, `β̂_iv − β = (Z'X)⁻¹Z'e`, linear in `e` (so `E[β̂_iv | X, Z] = β` when
`E[e | X, Z] = 0`), and for `var[e | X, Z] = D`, the conditional variance
`(Z'X)⁻¹Z'D((Z'X)⁻¹Z')' = (Z'X)⁻¹(Z'DZ)(X'Z)⁻¹`. -/
theorem exercise_12_9 (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) (β : k → ℝ) (e : m → ℝ)
    (D : Matrix m m ℝ) :
    ivData Z X (X *ᵥ β + e) - β = (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ e) ∧
      (Zᵀ * X)⁻¹ * Zᵀ * D * ((Zᵀ * X)⁻¹ * Zᵀ)ᵀ = (Zᵀ * X)⁻¹ * (Zᵀ * D * Z) * (Xᵀ * Z)⁻¹ := by
  have hu : IsUnit (Zᵀ * X).det := isUnit_iff_ne_zero.2 hZX
  refine ⟨?_, ?_⟩
  · rw [ivData, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
      add_sub_cancel_left]
  · rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
      transpose_transpose]
    simp only [Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, **Exercise 12.10 (a)**: in `X = Γ'Z + u` with `E[Ze] = 0`, `E[Zu'] = 0` and the
control function `e = u'γ + ν`, `E[uν] = 0`, the moments satisfy `E[Xν] = 0`: with
`E[Zν] = E[Ze] − E[Zu']γ = 0`, `E[Xν] = Γ'E[Zν] + E[uν] = 0` (moment algebra). -/
theorem exercise_12_10_a (G : Matrix l k ℝ) (γ : k → ℝ) (EZe : l → ℝ) (EZu : Matrix l k ℝ)
    (Euv : k → ℝ) (hZe : EZe = 0) (hZu : EZu = 0) (huv : Euv = 0) :
    Gᵀ *ᵥ (EZe - EZu *ᵥ γ) + Euv = 0 := by
  rw [hZe, hZu, huv]
  simp

/-- Hansen, **Exercise 12.11 (c)**: with `X = γ₀ + γ₁Z + u`, `X² = γ₀² + 2γ₀γ₁Z + γ₁²Z² +
(2γ₀u + 2γ₁Zu + u²)`; the coefficients of `(X, X²)` on the excluded instruments `(Z, Z²)` form
`Γ₂₂ = [γ₁ 2γ₀γ₁; 0 γ₁²]` with `det Γ₂₂ = γ₁³`, so the structural equation (12.93) is
identified iff `γ₁ ≠ 0`. -/
theorem exercise_12_11_c (γ0 γ1 Z u : ℝ) :
    (γ0 + γ1 * Z + u) ^ 2 =
      γ0 ^ 2 + 2 * γ0 * γ1 * Z + γ1 ^ 2 * Z ^ 2 + (2 * γ0 * u + 2 * γ1 * Z * u + u ^ 2) ∧
    (!![γ1, 2 * γ0 * γ1; 0, γ1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det = γ1 ^ 3 ∧
    ((!![γ1, 2 * γ0 * γ1; 0, γ1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ↔ γ1 ≠ 0) := by
  refine ⟨by ring, by rw [det_fin_two_of]; ring, ?_⟩
  rw [det_fin_two_of]
  constructor
  · intro h h1; apply h; rw [h1]; ring
  · intro h; have : γ1 * γ1 ^ 2 - 2 * γ0 * γ1 * 0 = γ1 ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, **Exercise 12.13**: since `λ₂ = Γ₂₂β₂` (12.15), if `rank Γ₂₂ = k₂` then
`H₀ : β₂ = 0` holds iff `λ₂ = 0`: `H₀` can be tested by a Wald test of `λ₂ = 0` in the reduced
form (12.95) estimated by OLS. -/
theorem exercise_12_13 [Fintype k] [Finite l] (G22 : Matrix l k ℝ) (hG : G22.rank = Fintype.card k)
    (β₂ : k → ℝ) : G22 *ᵥ β₂ = 0 ↔ β₂ = 0 := by
  have hinj := (loewner_rank_eq_card_iff_injective G22).1 hG
  constructor
  · intro h; exact hinj (by rw [h, Matrix.mulVec_zero])
  · rintro rfl; exact Matrix.mulVec_zero _

omit [DecidableEq l] in
/-- Hansen, **Exercise 12.14 (a)**: the misspecified IV regression of `Y₁` on `Z₁` with
instruments `Z₂` (`ℓ₂ = k₁`), when `Y₁ = Z₁β₁ + Y₂β₂ + e`:
`β̂₁ = β₁ + b₁ₙ + r₁ₙ` with `b₁ₙ = (Z₂'Z₁)⁻¹Z₂'Y₂β₂` (free of `e`) and
`r₁ₙ = (Z₂'Z₁)⁻¹Z₂'e`. -/
theorem exercise_12_14_a {k₂ : Type*} [Fintype k₂] (Z1 Z2 : Matrix m k ℝ) (Y2 : Matrix m k₂ ℝ)
    (hZ : (Z2ᵀ * Z1).det ≠ 0) (β₁ : k → ℝ) (β₂ : k₂ → ℝ) (e : m → ℝ) :
    ivData Z2 Z1 (Z1 *ᵥ β₁ + Y2 *ᵥ β₂ + e) =
      β₁ + (Z2ᵀ * Z1)⁻¹ *ᵥ ((Z2ᵀ * Y2) *ᵥ β₂) + (Z2ᵀ * Z1)⁻¹ *ᵥ (Z2ᵀ *ᵥ e) := by
  have hu : IsUnit (Z2ᵀ * Z1).det := isUnit_iff_ne_zero.2 hZ
  have hA : (Z2ᵀ * Z1)⁻¹ *ᵥ (Z2ᵀ *ᵥ (Z1 *ᵥ β₁)) = β₁ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [ivData, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hA,
    Matrix.mulVec_mulVec (M := Z2ᵀ) (N := Y2)]

/-- Hansen, **Exercise 12.15 (a)**: in `Y₁ = Zβ₁ + Y₂β₂ + e` with the single instrument `Z`
(`ℓ = 1 < k = 2`), the order condition fails, so `(β₁, β₂)` cannot be estimated by 2SLS
(no `1 × 2` matrix has rank 2). -/
theorem exercise_12_15_a (A : Matrix (Fin 1) (Fin 2) ℝ) : A.rank ≠ Fintype.card (Fin 2) := by
  intro h
  have := eq_3_3_5 A h
  simp at this

/-- Hansen, **Exercise 12.15 (d)**: with the instruments `(Z, Z²)` and the reduced form
`Y₂ = π₁Z + π₂Z² + u`, `Γ̄ = [1 π₁; 0 π₂]` has full rank iff `π₂ ≠ 0` (the relevance condition
on the excluded instrument `Z²`, `ident_rank_gammaBar_iff`). -/
theorem exercise_12_15_d (π1 π2 : ℝ) :
    (gammaBar (k₁ := Fin 1) (k₂ := Fin 1) (l₂ := Fin 1) (fun _ _ => π1) (fun _ _ => π2)).rank =
      Fintype.card (Fin 1 ⊕ Fin 1) ↔ π2 ≠ 0 := by
  refine (ident_rank_gammaBar_iff _ _).trans ((loewner_rank_eq_card_iff_injective _).trans ?_)
  constructor
  · intro h h0
    have := @h (fun _ => 1) 0 (by funext i; simp [Matrix.mulVec, dotProduct, h0])
    simpa using congrFun this 0
  · intro h u v huv
    funext i
    rw [Fin.fin_one_eq_zero i]
    have := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at this
    exact mul_left_cancel₀ h this

/-- Hansen, **Exercise 12.16 (a)**: with `Y = Xβ + e`, `X = γZ + u₂`: `Y = Zλ + u₁`,
`λ = γβ`, `u₁ = e + u₂β`; so `β = λ/γ` when `γ ≠ 0`, and `E[Zu₁] = E[Ze] + βE[Zu₂] = 0`. -/
theorem exercise_12_16_a (β γ Z e u2 : ℝ) (EZe EZu2 : ℝ) (h1 : EZe = 0) (h2 : EZu2 = 0) :
    (γ * Z + u2) * β + e = Z * (γ * β) + (e + u2 * β) ∧
      (γ ≠ 0 → γ * β / γ = β) ∧ EZe + β * EZu2 = 0 := by
  refine ⟨by ring, fun hγ => by field_simp, by rw [h1, h2]; ring⟩

/-- Hansen, **Exercise 12.16 (e)–(f)**: the delta-method variance of the indirect least squares
estimator `β̂ = λ̂/γ̂`, with `√n(θ̂ − θ) →d N(0, Ω_u/(EZ²)²)`, `Ω_u = [ω₁₁ ω₁₂; ω₁₂ ω₂₂]`, is
`g'Ω_ug/(EZ²)²` with gradient `g = (1/γ, −λ/γ²)`, `λ = γβ`; it equals
`(ω₁₁ − 2βω₁₂ + β²ω₂₂)/(γEZ²)² = E[Z²e²]/(E[ZX])²` (since `(1, −β)u = e`,
`(1, −β)Ω_u(1, −β)' = E[Z²e²]`, `E[ZX] = γEZ²`), the 2SLS variance of Theorem 12.2. -/
theorem exercise_12_16_f (β γ EZ2 o11 o12 o22 : ℝ) (hγ : γ ≠ 0) (hZ : EZ2 ≠ 0) :
    ((1 / γ) ^ 2 * o11 + 2 * (1 / γ) * (-(γ * β) / γ ^ 2) * o12 +
        (-(γ * β) / γ ^ 2) ^ 2 * o22) / EZ2 ^ 2 =
      (o11 - 2 * β * o12 + β ^ 2 * o22) / (γ * EZ2) ^ 2 := by
  field_simp
  ring

/-- Hansen, **Exercises 12.17 and 12.20**: the two-step computation gives the 2SLS coefficient
(`est_fitted_eq`) but its residual `v̂ = Y − X̂β̂` differs from the 2SLS residual `ê = Y − Xβ̂`
((12.41)), so the second-stage variance estimate and standard errors are wrong in general. With
`n = 2`, `Z = (1, 0)'`, `X = (1, 1)'`, `Y = (1, 0)'`: `β̂ = 1`, `X̂ = (1, 0)'`, `Σv̂ᵢ² = 0` but
`Σêᵢ² = 1`. -/
theorem exercise_12_20 :
    let z : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    let b := (∑ i, z i * y i) / ∑ i, z i * x i
    let xh : Fin 2 → ℝ := fun i => z i * ((∑ j, z j * x j) / ∑ j, z j ^ 2)
    b = 1 ∧ (∑ i, (y i - xh i * b) ^ 2) = 0 ∧ (∑ i, (y i - x i * b) ^ 2) = 1 := by
  simp [Fin.sum_univ_two]

end Hansen.InstrumentalVariables

set_option linter.style.longLine false
#print axioms Hansen.InstrumentalVariables.endoQXe
#print axioms Hansen.InstrumentalVariables.endo_qXY_eq
#print axioms Hansen.InstrumentalVariables.eq_12_2
#print axioms Hansen.InstrumentalVariables.endo_measurement_error
#print axioms Hansen.InstrumentalVariables.endo_supply_demand_solve
#print axioms Hansen.InstrumentalVariables.endo_supply_demand
#print axioms Hansen.InstrumentalVariables.endoSign
#print axioms Hansen.InstrumentalVariables.endo_figure_12_1b
#print axioms Hansen.InstrumentalVariables.IsInstrument
#print axioms Hansen.InstrumentalVariables.IsInstrument.mk
#print axioms Hansen.InstrumentalVariables.IsInstrument.orth
#print axioms Hansen.InstrumentalVariables.IsInstrument.posDef
#print axioms Hansen.InstrumentalVariables.IsInstrument.rank
#print axioms Hansen.InstrumentalVariables.ident_ginst_sigmaXX
#print axioms Hansen.InstrumentalVariables.ident_instance_over
#print axioms Hansen.InstrumentalVariables.gammaBar
#print axioms Hansen.InstrumentalVariables.eq_12_16
#print axioms Hansen.InstrumentalVariables.ident_gammaBar_eq
#print axioms Hansen.InstrumentalVariables.ident_lambda_eq
#print axioms Hansen.InstrumentalVariables.ident_gammaBar_injective_iff
#print axioms Hansen.InstrumentalVariables.ident_rank_gammaBar_iff
#print axioms Hansen.InstrumentalVariables.eq_12_22
#print axioms Hansen.InstrumentalVariables.ident_rank_eq
#print axioms Hansen.InstrumentalVariables.ident_solution_ls
#print axioms Hansen.InstrumentalVariables.ident_solution
#print axioms Hansen.InstrumentalVariables.ident_solution_just
#print axioms Hansen.InstrumentalVariables.ivData
#print axioms Hansen.InstrumentalVariables.eq_12_24
#print axioms Hansen.InstrumentalVariables.est_ils_eq_iv
#print axioms Hansen.InstrumentalVariables.eq_12_25
#print axioms Hansen.InstrumentalVariables.eq_12_26
#print axioms Hansen.InstrumentalVariables.est_wald_step
#print axioms Hansen.InstrumentalVariables.eq_12_28
#print axioms Hansen.InstrumentalVariables.tslsData
#print axioms Hansen.InstrumentalVariables.eq_12_29
#print axioms Hansen.InstrumentalVariables.est_tsls_gmm
#print axioms Hansen.InstrumentalVariables.est_tsls_just
#print axioms Hansen.InstrumentalVariables.est_fitted_eq
#print axioms Hansen.InstrumentalVariables.est_fitted_resid
#print axioms Hansen.InstrumentalVariables.est_projMat_nested
#print axioms Hansen.InstrumentalVariables.est_tsls_fwl
#print axioms Hansen.InstrumentalVariables.est_projMat_char
#print axioms Hansen.InstrumentalVariables.est_projMat_split
#print axioms Hansen.InstrumentalVariables.eq_12_32
#print axioms Hansen.InstrumentalVariables.est_cluster
#print axioms Hansen.InstrumentalVariables.limlYt
#print axioms Hansen.InstrumentalVariables.limlGam
#print axioms Hansen.InstrumentalVariables.liml_Yt_gam
#print axioms Hansen.InstrumentalVariables.liml_Yt_transpose_inr
#print axioms Hansen.InstrumentalVariables.liml_sandwich_isHermitian
#print axioms Hansen.InstrumentalVariables.liml_sandwich_posSemidef
#print axioms Hansen.InstrumentalVariables.liml_kappa_ge_one
#print axioms Hansen.InstrumentalVariables.liml_ratio_ge
#print axioms Hansen.InstrumentalVariables.liml_attained
#print axioms Hansen.InstrumentalVariables.liml_kernel
#print axioms Hansen.InstrumentalVariables.eq_12_38
#print axioms Hansen.InstrumentalVariables.liml_ann_nested
#print axioms Hansen.InstrumentalVariables.eq_12_37
#print axioms Hansen.InstrumentalVariables.liml_eq_kclass
#print axioms Hansen.InstrumentalVariables.liml_iv_form
#print axioms Hansen.InstrumentalVariables.liml_mu_form
#print axioms Hansen.InstrumentalVariables.liml_mu
#print axioms Hansen.InstrumentalVariables.Assumption121
#print axioms Hansen.InstrumentalVariables.Assumption121.mk
#print axioms Hansen.InstrumentalVariables.Assumption121.sample
#print axioms Hansen.InstrumentalVariables.Assumption121.y_sq
#print axioms Hansen.InstrumentalVariables.Assumption121.x_sq
#print axioms Hansen.InstrumentalVariables.Assumption121.z_sq
#print axioms Hansen.InstrumentalVariables.Assumption121.posDef
#print axioms Hansen.InstrumentalVariables.Assumption121.rank
#print axioms Hansen.InstrumentalVariables.Assumption121.orth
#print axioms Hansen.InstrumentalVariables.Assumption122
#print axioms Hansen.InstrumentalVariables.Assumption122.mk
#print axioms Hansen.InstrumentalVariables.Assumption122.base
#print axioms Hansen.InstrumentalVariables.Assumption122.y_four
#print axioms Hansen.InstrumentalVariables.Assumption122.x_four
#print axioms Hansen.InstrumentalVariables.Assumption122.z_four
#print axioms Hansen.InstrumentalVariables.Assumption122.omega_posDef
#print axioms Hansen.InstrumentalVariables.asy_meas
#print axioms Hansen.InstrumentalVariables.asy_err_memLp
#print axioms Hansen.InstrumentalVariables.asy_gmmAssumptions
#print axioms Hansen.InstrumentalVariables.asy_err_memLp_four
#print axioms Hansen.InstrumentalVariables.asy_g_memLp_two
#print axioms Hansen.InstrumentalVariables.asy_assumption35
#print axioms Hansen.InstrumentalVariables.asy_assumption36
#print axioms Hansen.InstrumentalVariables.asy_Q_posDef
#print axioms Hansen.InstrumentalVariables.theorem_12_1
#print axioms Hansen.InstrumentalVariables.theorem_12_2
#print axioms Hansen.InstrumentalVariables.asy_vbeta_eq
#print axioms Hansen.InstrumentalVariables.asy_homoskedastic
#print axioms Hansen.InstrumentalVariables.vHatTsls
#print axioms Hansen.InstrumentalVariables.asy_measurable_vHat
#print axioms Hansen.InstrumentalVariables.theorem_12_3
#print axioms Hansen.InstrumentalVariables.theorem_12_4
#print axioms Hansen.InstrumentalVariables.theorem_12_5
#print axioms Hansen.InstrumentalVariables.theorem_12_6
#print axioms Hansen.InstrumentalVariables.inst_memLp_e
#print axioms Hansen.InstrumentalVariables.inst_memLp_xi
#print axioms Hansen.InstrumentalVariables.inst_memLp_zeta
#print axioms Hansen.InstrumentalVariables.inst_memLp_smul
#print axioms Hansen.InstrumentalVariables.inst_sample_over
#print axioms Hansen.InstrumentalVariables.inst_assumption122_over
#print axioms Hansen.InstrumentalVariables.inst_homoskedastic_over
#print axioms Hansen.InstrumentalVariables.inst_sample_just
#print axioms Hansen.InstrumentalVariables.inst_assumption122_just
#print axioms Hansen.InstrumentalVariables.var_rotation
#print axioms Hansen.InstrumentalVariables.var_more_instruments
#print axioms Hansen.InstrumentalVariables.eq_12_41
#print axioms Hansen.InstrumentalVariables.eq_12_50
#print axioms Hansen.InstrumentalVariables.gen_beta2_zero
#print axioms Hansen.InstrumentalVariables.gen_ls
#print axioms Hansen.InstrumentalVariables.gen_vhat_eq
#print axioms Hansen.InstrumentalVariables.gen_vbeta_eq
#print axioms Hansen.InstrumentalVariables.theorem_12_11
#print axioms Hansen.InstrumentalVariables.theorem_12_10
#print axioms Hansen.InstrumentalVariables.theorem_12_15
#print axioms Hansen.InstrumentalVariables.tests_ann_control
#print axioms Hansen.InstrumentalVariables.eq_12_61
#print axioms Hansen.InstrumentalVariables.tests_dwh_contrast
#print axioms Hansen.InstrumentalVariables.tests_tsls_normal_X1
#print axioms Hansen.InstrumentalVariables.tests_basmann
#print axioms Hansen.InstrumentalVariables.tests_rotation
#print axioms Hansen.InstrumentalVariables.theorem_12_16
#print axioms Hansen.InstrumentalVariables.theorem_12_17
#print axioms Hansen.InstrumentalVariables.dwh_facts
#print axioms Hansen.InstrumentalVariables.dwh_delta
#print axioms Hansen.InstrumentalVariables.dwh_qstar
#print axioms Hansen.InstrumentalVariables.dwh_quad
#print axioms Hansen.InstrumentalVariables.dwh_T_eq
#print axioms Hansen.InstrumentalVariables.lateCondMean
#print axioms Hansen.InstrumentalVariables.lateB
#print axioms Hansen.InstrumentalVariables.eq_12_27
#print axioms Hansen.InstrumentalVariables.late_identity
#print axioms Hansen.InstrumentalVariables.late_identity_printed_false
#print axioms Hansen.InstrumentalVariables.Assumption123
#print axioms Hansen.InstrumentalVariables.Assumption123.mk
#print axioms Hansen.InstrumentalVariables.Assumption123.indep
#print axioms Hansen.InstrumentalVariables.Assumption123.monotone
#print axioms Hansen.InstrumentalVariables.late_diff
#print axioms Hansen.InstrumentalVariables.late_setIntegral_indep
#print axioms Hansen.InstrumentalVariables.eq_12_68
#print axioms Hansen.InstrumentalVariables.lateMu
#print axioms Hansen.InstrumentalVariables.lateP
#print axioms Hansen.InstrumentalVariables.lateG
#print axioms Hansen.InstrumentalVariables.late_isProb_mu
#print axioms Hansen.InstrumentalVariables.late_isProb
#print axioms Hansen.InstrumentalVariables.late_mu_singleton
#print axioms Hansen.InstrumentalVariables.late_instance
#print axioms Hansen.InstrumentalVariables.late_step_printed_false
#print axioms Hansen.InstrumentalVariables.theorem_12_18_iv
#print axioms Hansen.InstrumentalVariables.failU
#print axioms Hansen.InstrumentalVariables.failure_U_apply
#print axioms Hansen.InstrumentalVariables.failure_U_conv
#print axioms Hansen.InstrumentalVariables.eq_12_35_iv
#print axioms Hansen.InstrumentalVariables.failure_not_consistent
#print axioms Hansen.InstrumentalVariables.eq_12_83
#print axioms Hansen.InstrumentalVariables.eq_12_84_event
#print axioms Hansen.InstrumentalVariables.exercise_12_1
#print axioms Hansen.InstrumentalVariables.exercise_12_2
#print axioms Hansen.InstrumentalVariables.exercise_12_3
#print axioms Hansen.InstrumentalVariables.exercise_12_4
#print axioms Hansen.InstrumentalVariables.exercise_12_5
#print axioms Hansen.InstrumentalVariables.exercise_12_7_b
#print axioms Hansen.InstrumentalVariables.exercise_12_8
#print axioms Hansen.InstrumentalVariables.exercise_12_9
#print axioms Hansen.InstrumentalVariables.exercise_12_10_a
#print axioms Hansen.InstrumentalVariables.exercise_12_11_c
#print axioms Hansen.InstrumentalVariables.exercise_12_13
#print axioms Hansen.InstrumentalVariables.exercise_12_14_a
#print axioms Hansen.InstrumentalVariables.exercise_12_15_a
#print axioms Hansen.InstrumentalVariables.exercise_12_15_d
#print axioms Hansen.InstrumentalVariables.exercise_12_16_a
#print axioms Hansen.InstrumentalVariables.exercise_12_16_f
#print axioms Hansen.InstrumentalVariables.exercise_12_20
