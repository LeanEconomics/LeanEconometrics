/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Inference

/-!
# Exercises 7.1–7.7

Hansen, *Econometrics* (2022), §7.22, pp. 189–191. Exercises 7.4 and 7.5 are in
`JointDistribution` (`exercise_7_4`, `exercise_7_5`).

Proved:
* **Exercise 7.1**: the short regression of `Y` on `X₁` has
  `plim β̃₁ = β₁ + Q₁₁⁻¹Q₁₂β₂`, consistent iff `Q₁₂β₂ = 0` (`exercise_7_1`);
* **Exercise 7.2**: ridge regression with fixed `λ` is consistent (`exercise_7_2`);
* **Exercise 7.3**: with `λ = cn`, `plim β̂ = (Q_XX + cI)⁻¹Q_XXβ` (`exercise_7_3`);
* **Exercise 7.6**: the method of moments estimator of `β` is OLS (`exercise_7_6`), and that of
  `Ω` is `Ω̂` (by definition, `omegaHat`);
* **Exercise 7.7**: with measurement error `Y = Y* + u`, `E[Xu] = 0`, `β` is the projection
  coefficient of `Y` on `X` (a), `β̂` is consistent (b) and asymptotically
  `N(0, Q_XX⁻¹E[XX'(e + u)²]Q_XX⁻¹)` (c) (`exercise_7_7_a`, `exercise_7_7_bc`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- `E[Xₐ(Z'v)] = (E[XZ']v)ₐ` for square-integrable `X`, `Z`. -/
theorem ex_integral_coord_inner {l : Type*} [Fintype l] {X : Ω → EuclideanSpace ℝ k}
    {Z : Ω → EuclideanSpace ℝ l} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) (v : EuclideanSpace ℝ l)
    (a : k) :
    ∫ ω, X ω a * inner ℝ (Z ω) v ∂P =
      mulVecE (Matrix.of fun a b => ∫ ω, X ω a * Z ω b ∂P) v a := by
  have hi : ∀ b, Integrable (fun ω => X ω a * Z ω b) P := fun b =>
    memLp_one_iff_integrable.1 ((setup_coord_memLp hX a).mul (setup_coord_memLp hZ b) (r := 1))
  have he : (fun ω => X ω a * inner ℝ (Z ω) v) = fun ω => ∑ b, X ω a * Z ω b * v b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, integral_finsetSum _ fun b _ => (hi b).mul_const _]
  simp only [slutsky_mulVecE_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

/-! ### Exercise 7.1 -/

/-- Hansen, **Exercise 7.1** (p. 189): in `Y = X₁'β₁ + X₂'β₂ + e` with `E[X₁e] = 0`, the OLS
coefficient of the regression of `Y` on `X₁` alone has
`plim β̃₁ = β₁ + Q₁₁⁻¹Q₁₂β₂` (`Q₁₁ = E[X₁X₁']`, `Q₁₂ = E[X₁X₂']`), and it is consistent for `β₁`
iff `Q₁₂β₂ = 0`. -/
theorem exercise_7_1 [IsProbabilityMeasure P] {l : Type*} [Fintype l]
    {x₂ : ℕ → Ω → EuclideanSpace ℝ l} (h : Assumption71 P y x) (hx₂ : MemLp (x₂ 0) 2 P)
    {β₁ : EuclideanSpace ℝ k} {β₂ : EuclideanSpace ℝ l}
    (horth : ∀ a, ∫ ω, x 0 ω a *
      (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β₁ + mulVecE (sigmaXX P x)⁻¹
        (mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂)) ∧
      (β₁ + mulVecE (sigmaXX P x)⁻¹
          (mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂) = β₁ ↔
        mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂ = 0) := by
  set Q₁₂ : Matrix k l ℝ := Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P
  set w := mulVecE (sigmaXX P x)⁻¹ (mulVecE Q₁₂ β₂)
  have hQ : (sigmaXX P x).det ≠ 0 := h.posDef.det_pos.ne'
  have hb : β₁ + w = projCoef P y x := by
    refine (eq_2_9_6 h.y_sq h.x_sq hQ (β₁ + w)).1 fun a => ?_
    have hyi : Integrable (fun ω => x 0 ω a *
        (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂)) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        ((h.y_sq.sub (proj_memLp_inner h.x_sq β₁)).sub (proj_memLp_inner hx₂ β₂)) (r := 1))
    have h2i : Integrable (fun ω => x 0 ω a * inner ℝ (x₂ 0 ω) β₂) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        (proj_memLp_inner hx₂ β₂) (r := 1))
    have h3i : Integrable (fun ω => x 0 ω a * inner ℝ (x 0 ω) w) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        (proj_memLp_inner h.x_sq w) (r := 1))
    have hsplit : (fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) (β₁ + w))) =
        fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) +
          x 0 ω a * inner ℝ (x₂ 0 ω) β₂ - x 0 ω a * inner ℝ (x 0 ω) w := by
      funext ω
      rw [inner_add_right]
      ring
    rw [hsplit, integral_sub (f := fun ω => x 0 ω a *
        (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) + x 0 ω a * inner ℝ (x₂ 0 ω) β₂)
      (g := fun ω => x 0 ω a * inner ℝ (x 0 ω) w) (hyi.add h2i) h3i,
      integral_add hyi h2i, horth a, zero_add,
      ex_integral_coord_inner h.x_sq hx₂, ex_integral_coord_inner h.x_sq h.x_sq]
    have hm : mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x 0 ω b ∂P) w = mulVecE Q₁₂ β₂ := by
      change mulVecE (sigmaXX P x) (mulVecE (sigmaXX P x)⁻¹ (mulVecE Q₁₂ β₂)) = _
      ext c
      simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mul]
    rw [hm, sub_self]
  refine ⟨?_, ?_⟩
  · rw [hb]
    exact eq_7_2 h
  · constructor
    · intro he
      have hw : w = 0 := by simpa using he
      have := congrArg (mulVecE (sigmaXX P x)) hw
      ext c
      have hc := congrFun (congrArg WithLp.ofLp this) c
      simp only [w, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mul] at hc
      simpa [mulVecE] using hc
    · intro he
      simp only [w, he]
      ext c
      simp [mulVecE]

/-! ### Exercises 7.2–7.3: ridge regression -/

/-- Hansen, (7.43), p. 189: the ridge estimator `β̂ = (Σ XᵢXᵢ' + λₙI)⁻¹ Σ XᵢYᵢ`, written with
`Σ XᵢXᵢ' = nQ̂_XX` and `Σ XᵢYᵢ = nQ̂_XY`. -/
noncomputable def ridge (lam : ℕ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  mulVecE ((n : ℝ) • sxx x n ω + lam n • (1 : Matrix k k ℝ))⁻¹ ((n : ℝ) • sxy y x n ω)

omit mΩ in
/-- `β̂ = (Q̂_XX + (λₙ/n)I)⁻¹Q̂_XY` for `n ≥ 1`. -/
theorem ex_ridge_eq (lam : ℕ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ}
    (hn : 0 < n) (ω : Ω) :
    ridge lam y x n ω = mulVecE (sxx x n ω + (lam n / n) • (1 : Matrix k k ℝ))⁻¹ (sxy y x n ω) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) • sxx x n ω + lam n • (1 : Matrix k k ℝ) =
      (n : ℝ) • (sxx x n ω + (lam n / n) • (1 : Matrix k k ℝ)) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hn']
  rw [ridge, h1, homo_inv_smul hn']
  ext a
  simp only [slutsky_mulVecE_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

/-- `Q̂_XX + aₙI →p Q_XX` when `aₙ → 0`. -/
theorem ex_plim_sxx_add [IsProbabilityMeasure P] (h : Assumption71 P y x) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    PlimMat P (fun n ω => sxx x n ω + a n • (1 : Matrix k k ℝ)) (sigmaXX P x) := by
  intro i j
  have h1 := cmt_plim_add ((eq_7_1 h).1 i j) (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (ha.mul_const ((1 : Matrix k k ℝ) i j)))
  rw [zero_mul, add_zero] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp

/-- Hansen, **Exercise 7.2** (p. 189): with a fixed `λ > 0`, the ridge estimator is consistent:
`β̂ →p Q_XX⁻¹Q_XY = β`. -/
theorem exercise_7_2 [IsProbabilityMeasure P] (h : Assumption71 P y x) (lam : ℝ) :
    TendstoInMeasure P (ridge (fun _ => lam) y x) atTop (fun _ => projCoef P y x) := by
  have hA : PlimMat P (fun (n : ℕ) ω => sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))
      (sigmaXX P x) :=
    ex_plim_sxx_add h (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hAi : PlimMat P (fun (n : ℕ) ω => (sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))⁻¹)
      (sigmaXX P x)⁻¹ := cmt_plimMat_inv hA h.posDef.det_pos.ne'
  have h1 : TendstoInMeasure P (fun (n : ℕ) ω => mulVecE
      (sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))⁻¹ (sxy y x n ω)) atTop
      (fun _ => mulVecE (sigmaXX P x)⁻¹ (qXY P y x)) := setup_plim_mulVecE hAi (eq_7_1 h).2
  rw [show projCoef P y x = mulVecE (sigmaXX P x)⁻¹ (qXY P y x) from rfl]
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun ω => (ex_ridge_eq (fun _ => lam) y x hn ω).symm

/-- Hansen, **Exercise 7.3** (p. 189): with `λ = cn`, `c > 0`, the ridge estimator converges to
`(Q_XX + cI)⁻¹Q_XXβ` (in general not `β`). -/
theorem exercise_7_3 [IsProbabilityMeasure P] (h : Assumption71 P y x) {c : ℝ} (hc : 0 < c) :
    TendstoInMeasure P (ridge (fun n => c * n) y x) atTop
      (fun _ => mulVecE (sigmaXX P x + c • (1 : Matrix k k ℝ))⁻¹
        (mulVecE (sigmaXX P x) (projCoef P y x))) := by
  have hpd : (sigmaXX P x + c • (1 : Matrix k k ℝ)).PosDef :=
    h.posDef.add_posSemidef (Matrix.PosDef.one.smul hc).posSemidef
  have hA : PlimMat P (fun n ω => sxx x n ω + c • (1 : Matrix k k ℝ))
      (sigmaXX P x + c • (1 : Matrix k k ℝ)) := by
    intro i j
    have h1 := cmt_plim_add ((eq_7_1 h).1 i j) (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := c * (1 : Matrix k k ℝ) i j)))
    refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp
  have hq : mulVecE (sigmaXX P x) (projCoef P y x) = qXY P y x := by
    ext a
    simp only [projCoef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'), Matrix.one_mulVec]
  rw [hq]
  have h1 := setup_plim_mulVecE (A := fun n ω => (sxx x n ω + c • (1 : Matrix k k ℝ))⁻¹)
    (v := sxy y x) (cmt_plimMat_inv hA hpd.det_pos.ne') (eq_7_1 h).2
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine Eventually.of_forall fun ω => ?_
  rw [ex_ridge_eq _ y x hn ω, mul_div_cancel_right₀ _ hn']

/-! ### Exercise 7.6 -/

omit mΩ in
/-- Hansen, **Exercise 7.6** (p. 190): the method of moments estimator of `β` solves the sample
analogue `n⁻¹ Σ Xᵢ(Yᵢ − Xᵢ'b) = Q̂_XY − Q̂_XX b = 0` of `E[Xe] = 0`; when `Q̂_XX` is invertible
its unique solution is OLS. (The moment estimator of `Ω = E[XX'e²]` is `Ω̂`, `omegaHat`.) -/
theorem exercise_7_6 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (h : (sxx x n ω).det ≠ 0) (b : EuclideanSpace ℝ k) :
    sxy y x n ω - mulVecE (sxx x n ω) b = 0 ↔ b = olsB y x n ω := by
  have hu := isUnit_iff_ne_zero.2 h
  constructor
  · intro h0
    have h1 : sxy y x n ω = mulVecE (sxx x n ω) b := sub_eq_zero.1 h0
    rw [olsB, h1]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
  · intro hb
    rw [hb, olsB, sub_eq_zero]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]

/-! ### Exercise 7.7 -/

/-- Hansen, **Exercise 7.7 (a)** (p. 190): if `Y* = X'β + e`, `E[Xe] = 0`, `Y = Y* + u` and
`E[Xu] = 0`, then `β` is the linear projection coefficient of `Y` on `X`. -/
theorem exercise_7_7_a (h : Assumption71 P y x) {β : EuclideanSpace ℝ k} {e u : Ω → ℝ}
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω + u ω)
    (hei : ∀ a, Integrable (fun ω => x 0 ω a * e ω) P)
    (hui : ∀ a, Integrable (fun ω => x 0 ω a * u ω) P)
    (he : ∀ a, ∫ ω, x 0 ω a * e ω ∂P = 0) (hu : ∀ a, ∫ ω, x 0 ω a * u ω ∂P = 0) :
    projCoef P y x = β := by
  refine ((eq_2_9_6 h.y_sq h.x_sq h.posDef.det_pos.ne' β).1 fun a => ?_).symm
  have hs : (fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β)) =
      fun ω => x 0 ω a * e ω + x 0 ω a * u ω := by
    funext ω
    rw [hy ω]
    ring
  rw [hs, integral_add (hei a) (hui a), he a, hu a, add_zero]

/-- Hansen, **Exercise 7.7 (b)–(c)** (pp. 190–191): under Assumption 7.2 for `(Y, X)`, the OLS
coefficient of `Y` on `X` is consistent for `β` and
`√n(β̂ − β) →d N(0, Q_XX⁻¹ΩQ_XX⁻¹)` with `Ω = E[XX'(e + u)²]`. -/
theorem exercise_7_7_bc [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {β : EuclideanSpace ℝ k} {e u : Ω → ℝ}
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω + u ω)
    (hei : ∀ a, Integrable (fun ω => x 0 ω a * e ω) P)
    (hui : ∀ a, Integrable (fun ω => x 0 ω a * u ω) P)
    (he : ∀ a, ∫ ω, x 0 ω a * e ω ∂P = 0) (hu : ∀ a, ∫ ω, x 0 ω a * u ω ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (avar P y x β)) ∧
      ∀ a b, smat P y x β a b = ∫ ω, x 0 ω a * x 0 ω b * (e ω + u ω) ^ 2 ∂P := by
  have hb := exercise_7_7_a h.toAssumption71 hy hei hui he hu
  refine ⟨hb ▸ eq_7_2 h.toAssumption71, hb ▸ theorem_7_3 h, fun a b => ?_⟩
  rw [normal_smat_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [olsErr, hy ω]
  ring

end Hansen.AsymptoticLeastSquares
