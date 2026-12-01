/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.OLSAsymptotics
import LSLinearProjections.LinearProjection

/-!
# Least squares projection

Hayashi, *Econometrics* (2000), §2.9, pp. 137–141, with Analytical Exercise 8 and Review
Questions 2.9.1 and 2.9.3.

Proved:
* Review Question 2.9.1: the forecast error `η = y − E(y | x)` is orthogonal to every
  square-integrable function `φ(x)` (`review_2_9_1`);
* **Proposition 2.7**: `E(y | x)` is the best predictor of `y`, minimising the mean squared
  error over all square-integrable `f(x)` ((2.9.1)–(2.9.4), `prop_2_7`);
* **Proposition 2.8**: the least squares projection `x'β*`, with `β*` satisfying the
  orthogonality condition (2.9.5), is the best linear predictor (`prop_2_8`); with `E(xx')`
  nonsingular, (2.9.5) is equivalent to (2.9.6) `β* = E(xx')⁻¹E(xy)` (`eq_2_9_6`);
* p. 140: under ergodic stationarity and the rank condition OLS is consistent for the projection
  coefficients `β*` whatever the relation between `y` and `x` (`proj_ols_consistent`);
* Analytical Exercise 8, (2.9.7): with a constant, the projection coefficients are
  `γ = Var(x̃)⁻¹Cov(x̃, y)` and `μ = E(y) − γ'E(x̃)`, as Ljungqvist–Sargent's Theorem B.1.1 in
  affine form (`exercise_2_8`);
* Review Question 2.9.3: a linear conditional expectation `E(y | x̃) = μ + γ'x̃` satisfies the
  orthogonality conditions of the projection on `(1, x̃)`, so it is that projection
  (`review_2_9_3`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 2.9.1** (p. 140): the forecast error `η = y − E(y | x)` of the
minimum mean square error forecast is orthogonal to any square-integrable function `φ(x)` of
`x`: `E[ηφ(x)] = 0` (Law of Total Expectations). Here `φ(x)` is any `σ(x)`-measurable
square-integrable variable. -/
theorem review_2_9_1 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[MeasurableSpace.comap X inferInstance] φ) (hφ2 : MemLp φ 2 P) :
    ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X inferInstance] ω) * φ ω ∂P = 0 := by
  have hm : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hc : MemLp (P[Y | MeasurableSpace.comap X inferInstance]) 2 P := hY.condExp one_le_two
  have hYφ : Integrable (φ * Y) P := by
    have := hφ2.integrable_mul hY
    exact this
  have h1 := condExp_mul_of_stronglyMeasurable_left hφ hYφ (hY.integrable one_le_two)
  have h2 : ∫ ω, Y ω * φ ω ∂P = ∫ ω, P[Y | MeasurableSpace.comap X inferInstance] ω * φ ω ∂P := by
    rw [← integral_condExp hm]
    have h3 : ∫ ω, P[fun ω => Y ω * φ ω | MeasurableSpace.comap X inferInstance] ω ∂P =
        ∫ ω, (φ * P[Y | MeasurableSpace.comap X inferInstance]) ω ∂P := by
      refine integral_congr_ae ?_
      have he : (fun ω => Y ω * φ ω) = φ * Y := by
        funext ω
        simp [mul_comm]
      rw [he]
      exact h1
    rw [h3]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])
  have i1 : Integrable (fun ω => Y ω * φ ω) P := hY.integrable_mul hφ2
  have i2 : Integrable (fun ω => P[Y | MeasurableSpace.comap X inferInstance] ω * φ ω) P :=
    hc.integrable_mul hφ2
  simp_rw [sub_mul]
  rw [integral_sub i1 i2, h2, sub_self]

/-- Hayashi, **Proposition 2.7** (p. 138): `E(y | x)` is the best predictor of `y`: for every
`f` with `f(x)` square integrable, `E[(y − E(y | x))²] ≤ E[(y − f(x))²]` ((2.9.4)). -/
theorem prop_2_7 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {f : E → ℝ} (hf : Measurable f)
    (hfX : MemLp (fun ω => f (X ω)) 2 P) :
    ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂P ≤
      ∫ ω, (Y ω - f (X ω)) ^ 2 ∂P := by
  set c := P[Y | MeasurableSpace.comap X inferInstance]
  have hc : MemLp c 2 P := hY.condExp one_le_two
  have hg : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => c ω - f (X ω)) :=
    stronglyMeasurable_condExp.sub (hf.comp (comap_measurable X)).stronglyMeasurable
  have hg2 : MemLp (fun ω => c ω - f (X ω)) 2 P := hc.sub hfX
  have horth := review_2_9_1 hX hY hg hg2
  have hu : MemLp (fun ω => Y ω - c ω) 2 P := hY.sub hc
  -- (2.9.2)–(2.9.3)
  have hexp : (fun ω => (Y ω - f (X ω)) ^ 2) = fun ω => (Y ω - c ω) ^ 2 +
      2 * ((Y ω - c ω) * (c ω - f (X ω))) + (c ω - f (X ω)) ^ 2 := by
    funext ω
    ring
  have i1 : Integrable (fun ω => (Y ω - c ω) ^ 2) P := hu.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((Y ω - c ω) * (c ω - f (X ω)))) P :=
    (hu.integrable_mul hg2).const_mul 2
  have i3 : Integrable (fun ω => (c ω - f (X ω)) ^ 2) P := hg2.integrable_sq
  have i12 : Integrable (fun ω => (Y ω - c ω) ^ 2 + 2 * ((Y ω - c ω) * (c ω - f (X ω)))) P :=
    i1.add i2
  rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul, horth, mul_zero,
    add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _)

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `x'd` is square integrable when `x` is. -/
theorem proj_memLp_inner {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (d : EuclideanSpace ℝ k) : MemLp (fun ω => inner ℝ (x ω) d) 2 P := by
  have h := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
    (f := fun a ω => d a * x ω a) fun a _ => (lln_memLp_two_coord hx a).const_mul _
  convert h using 1
  funext ω
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]

omit [DecidableEq k] in
/-- Hayashi, **Proposition 2.8** (p. 139): if `β*` satisfies the orthogonality condition
(2.9.5) `E[x(y − x'β*)] = 0`, the least squares projection `x'β*` is the best linear predictor:
`E[(y − x'β*)²] ≤ E[(y − x'β̃)²]` for every `β̃`. -/
theorem prop_2_8 {y : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} (hy : MemLp y 2 P)
    (hx : MemLp x 2 P) {βs : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = 0) (βt : EuclideanSpace ℝ k) :
    ∫ ω, (y ω - inner ℝ (x ω) βs) ^ 2 ∂P ≤ ∫ ω, (y ω - inner ℝ (x ω) βt) ^ 2 ∂P := by
  set d := βs - βt
  have hu : MemLp (fun ω => y ω - inner ℝ (x ω) βs) 2 P := hy.sub (proj_memLp_inner hx βs)
  have hw : MemLp (fun ω => inner ℝ (x ω) d) 2 P := proj_memLp_inner hx d
  have hcross : ∫ ω, (y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d ∂P = 0 := by
    have he : (fun ω => (y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d) =
        fun ω => ∑ a, d a * (x ω a * (y ω - inner ℝ (x ω) βs)) := by
      funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hi : ∀ a ∈ Finset.univ, Integrable
        (fun ω => d a * (x ω a * (y ω - inner ℝ (x ω) βs))) P := fun a _ =>
      ((lln_memLp_two_coord hx a).integrable_mul hu).const_mul _
    rw [he, integral_finsetSum _ hi]
    exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, horth a, mul_zero]
  have hexp : (fun ω => (y ω - inner ℝ (x ω) βt) ^ 2) = fun ω => (y ω - inner ℝ (x ω) βs) ^ 2 +
      2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d) + inner ℝ (x ω) d ^ 2 := by
    funext ω
    simp only [d, inner_sub_right]
    ring
  have i1 : Integrable (fun ω => (y ω - inner ℝ (x ω) βs) ^ 2) P := hu.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d)) P :=
    (hu.integrable_mul hw).const_mul 2
  have i3 : Integrable (fun ω => inner ℝ (x ω) d ^ 2) P := hw.integrable_sq
  have i12 : Integrable (fun ω => (y ω - inner ℝ (x ω) βs) ^ 2 +
      2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d)) P := i1.add i2
  rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _)

/-- Hayashi, (2.9.5)–(2.9.6), p. 139: with `E(xx')` nonsingular, the orthogonality condition
`E[x(y − x'β*)] = 0` holds if and only if `β* = E(xx')⁻¹E(x·y)`. -/
theorem eq_2_9_6 {y : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} (hy : MemLp y 2 P)
    (hx : MemLp x 2 P)
    (hM : (Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P).det ≠ 0) (βs : EuclideanSpace ℝ k) :
    (∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = 0) ↔
      βs = mulVecE (Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P)⁻¹
        (WithLp.toLp 2 fun a => ∫ ω, x ω a * y ω ∂P) := by
  set M : Matrix k k ℝ := Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P
  set c : k → ℝ := fun a => ∫ ω, x ω a * y ω ∂P
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have key : ∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = c a - (M *ᵥ βs.ofLp) a := by
    intro a
    have hxa := lln_memLp_two_coord hx a
    have he : (fun ω => x ω a * (y ω - inner ℝ (x ω) βs)) =
        fun ω => x ω a * y ω - ∑ b, βs b * (x ω a * x ω b) := by
      funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_sub,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have i1 : Integrable (fun ω => x ω a * y ω) P := hxa.integrable_mul hy
    have i2 : ∀ b ∈ Finset.univ, Integrable (fun ω => βs b * (x ω a * x ω b)) P := fun b _ =>
      (hxa.integrable_mul (lln_memLp_two_coord hx b)).const_mul _
    rw [he, integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2]
    simp only [integral_const_mul, Matrix.mulVec, dotProduct, M, Matrix.of_apply, c]
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp_rw [key, sub_eq_zero]
  constructor
  · intro h
    have hv : M *ᵥ βs.ofLp = c := funext fun a => (h a).symm
    ext a
    simp only [mulVecE, PiLp.toLp_apply]
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
  · intro h a
    rw [h]
    simp only [mulVecE, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]

/-- Hayashi, p. 140: under ergodic stationarity of `{yᵢ, xᵢ}` (Assumption 2.2), finite second
moments and `E(xᵢxᵢ')` nonsingular (Assumption 2.4), the OLS estimator is consistent for the
least squares projection coefficients `β*` (defined by the orthogonality condition (2.9.5)),
whatever the relation between `yᵢ` and `xᵢ`. -/
theorem proj_ols_consistent [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (hx2 : MemLp (x 0) 2 P)
    (hy2 : MemLp (y 0) 2 P) (hrank : (sigmaXX P x).det ≠ 0) {βs : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) βs) ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => βs) := by
  have hu : MemLp (fun ω => y 0 ω - inner ℝ (x 0 ω) βs) 2 P := hy2.sub (proj_memLp_inner hx2 βs)
  have hg : Integrable (olsG y x βs 0) P := by
    have h : MemLp (fun ω => (y 0 ω - inner ℝ (x 0 ω) βs) • x 0 ω) 1 P := hu.smul hx2
    exact memLp_one_iff_integrable.1 h
  have hw : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  refine prop_2_1_a ⟨hy, hx, hst, herg, hx2, hg, fun t a => ?_, hrank⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a * (w.1 - inner ℝ w.2 βs) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have hid := ((stat_identDistrib hw hst t).comp hf).integral_eq
  simp only [Function.comp_def] at hid
  simp only [olsErr]
  rw [hid]
  exact horth a

/-- Hayashi, **Analytical Exercise 8** (p. 171) and (2.9.7) (p. 140): with a constant among the
regressors, `x = (1, x̃')'`, the least squares projection `μ + γ'x̃` of `y` is characterised by
`γ' = Cov(y, x̃)Var(x̃)⁻¹` and `μ = E(y) − γ'E(x̃)` (Ljungqvist–Sargent's Theorem B.1.1, proved in
`LSLinearProjections`, in its affine form with a scalar `y`). -/
theorem exercise_2_8 [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {y : Ω → ℝ} {xt : Ω → κ → ℝ} (hy : MemLp y 2 P) (hx : ∀ j, MemLp (fun ω => xt ω j) 2 P)
    (hS : IsUnit (LS.LinearProjections.lp_cov P xt xt)) (A : Matrix Unit κ ℝ) (a0 : Unit → ℝ) :
    LS.LinearProjections.lp_IsLinearProjection P (fun ω _ => y ω) xt A a0 ↔
      A = LS.LinearProjections.lp_coef P (fun ω _ => y ω) xt ∧
        a0 = LS.LinearProjections.lp_mean P (fun ω _ => y ω) -
          LS.LinearProjections.lp_coef P (fun ω _ => y ω) xt *ᵥ LS.LinearProjections.lp_mean P xt :=
  LS.LinearProjections.theorem_B_1_1 (fun _ => hy) hx hS A a0

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.3** (p. 141): if `E(y | x̃) = μ + γ'x̃`, then `μ + γ'x̃`
satisfies the orthogonality conditions (2.9.5) of the projection on `(1, x̃)`:
`E(y − μ − γ'x̃) = 0` and `E[x̃(y − μ − γ'x̃)] = 0`; so `Ê*(y | 1, x̃) = E(y | x̃)`
(Proposition 2.8 and (2.9.6)). -/
theorem review_2_9_3 [IsProbabilityMeasure P] {xt : Ω → EuclideanSpace ℝ k} (hxm : Measurable xt)
    (hx : MemLp xt 2 P) {y : Ω → ℝ} (hy : MemLp y 2 P) {μ : ℝ} {γ : EuclideanSpace ℝ k}
    (hlin : P[y | MeasurableSpace.comap xt inferInstance] =ᵐ[P]
      fun ω => μ + inner ℝ (xt ω) γ) :
    ∫ ω, (y ω - (μ + inner ℝ (xt ω) γ)) ∂P = 0 ∧
      ∀ a, ∫ ω, xt ω a * (y ω - (μ + inner ℝ (xt ω) γ)) ∂P = 0 := by
  have he : (fun ω => y ω - (μ + inner ℝ (xt ω) γ)) =ᵐ[P]
      fun ω => y ω - P[y | MeasurableSpace.comap xt inferInstance] ω := by
    filter_upwards [hlin] with ω hω
    rw [hω]
  refine ⟨?_, fun a => ?_⟩
  · have h := review_2_9_1 hxm hy (φ := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (memLp_const 1)
    rw [integral_congr_ae he]
    simpa using h
  · have hφ : StronglyMeasurable[MeasurableSpace.comap xt inferInstance] fun ω => xt ω a :=
      ((covstat_measurable_coord a).comp (comap_measurable xt)).stronglyMeasurable
    have h := review_2_9_1 hxm hy hφ (lln_memLp_two_coord hx a)
    have he2 : (fun ω => xt ω a * (y ω - (μ + inner ℝ (xt ω) γ))) =ᵐ[P]
        fun ω => (y ω - P[y | MeasurableSpace.comap xt inferInstance] ω) * xt ω a := by
      filter_upwards [he] with ω hω
      rw [hω]
      ring
    rw [integral_congr_ae he2, h]

end Hayashi.LargeSampleTheory
