/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Instance
import EMFMatrixAlgebra.MoorePenrose

/-!
# Exercises of Hansen Chapter 13

Hansen, *Econometrics* (2022), §13.29, Exercises 13.1–13.26, pp. 437–441 (13.27–13.28 are
empirical). Exercises that ask to prove a theorem of the chapter are that theorem (13.5:
`theorem_13_8`; 13.6: `exercise_13_6`; 13.7: `eq_13_19`; 13.8: `theorem_13_9`; 13.9:
`theorem_13_10`; 13.20: `theorem_13_10`, `eq_13_19` with `c = 0`).

* 13.1 (`exercise_13_1`): the method of moments estimators of `(β, γ)`.
* 13.2 (`exercise_13_2`): GMM with `W = (Z'Z)⁻¹` under homoskedasticity.
* 13.3 (`exercise_13_3`): `Ŵ →p Ω⁻¹`.
* 13.4 (`exercise_13_4_b`, `exercise_13_4_c`, `exercise_13_4_d`): the efficiency proof
  `V = A'ΩA`, `V₀ = B'ΩB`, `B'Ω(A − B) = 0`, `V − V₀ = (A − B)'Ω(A − B) ≥ 0`.
* 13.10 (`exercise_13_10`): the moment function of the nonlinear model and its Jacobian.
* 13.11 (`exercise_13_11`): with `X` among the instruments, 2SLS (the efficient GMM estimator
  under homoskedasticity) is OLS; under heteroskedasticity efficient GMM differs from OLS
  (Hayashi's `review_3_5_5`). This also answers the homoskedastic part of Exercise 13.18.
* 13.12 (`exercise_13_12_a`): the just-identified GMM criterion is the minimum distance criterion
  `n(β − β̂)'V̂⁻¹(β − β̂)`; (b) is `theorem_13_13`.
* 13.13 (`exercise_13_13_a`); parts (b)–(g) are Hayashi's `exercise_3_5_a`–`exercise_3_5_d`,
  `jtest_J_approx`, `jtest_law`, assembled in `theorem_13_14`.
* 13.14 (`exercise_13_14`): the Anderson–Rubin-type statistic `J(β₀)` with the weight imposing
  `H₀` is asymptotically `χ²_ℓ`; part (e) (shape of the region) is discussion.
* 13.15 (`exercise_13_15`): constrained efficient GMM with known `Ω`.
* 13.16 (`exercise_13_16_b`, `exercise_13_16_c`): local misspecification; (d) not formalised.
* 13.17 (`exercise_13_17`): identification with `(Z, Z²)`, and validity under `E[e | Z] = 0`.
* 13.19 (`exercise_13_19`): the efficient estimator `Ȳ − (σ_YX/σ_X²)X̄`.
* 13.21 (`exercise_13_21`): block-diagonal weight gives a matrix-weighted average of the two
  2SLS estimators.
* 13.22 (`exercise_13_22`): just identified, `J ≡ 0` and `D = J̃`.
* 13.23 (`exercise_13_23`): efficient GMM of `θ` is minimum distance on `β̂_ols`.
* 13.24 (`exercise_13_24`): the efficient estimator of `θ` in `Y = θ + e`, `E[Xe] = 0`.
* 13.25 (`exercise_13_25`): `n` moments, `W = σ⁻²Iₙ`: `β̂ = OLS`, `J = SSR/σ²`.
* 13.26 (`exercise_13_26_b`, `exercise_13_26_c`): the Moore–Penrose weight and `J = SSR/σ²`.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.RestrictedEstimation
open Hansen.HypothesisTesting

/-! ### Finite-sample algebra -/

variable {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [Fintype m] in
/-- Hansen, Exercise 13.1: with `Y = X'β + e`, `E[Xe] = 0`, `e² = Z'γ + η`, `E[Zη] = 0`, the
method of moments estimators solve `X'(Y − Xβ) = 0` and `Z'(ê² − Zγ) = 0`:
`β̂ = (X'X)⁻¹X'Y` and `γ̂ = (Z'Z)⁻¹Z'ê²` with `ê = Y − Xβ̂`. -/
theorem exercise_13_1 [Fintype m] (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (hZ : (Zᵀ * Z).det ≠ 0) (Y : m → ℝ) (β : k → ℝ) (γ : l → ℝ) :
    (Xᵀ *ᵥ (Y - X *ᵥ β) = 0 ∧ Zᵀ *ᵥ ((fun i => (Y i - (X *ᵥ β) i) ^ 2) - Z *ᵥ γ) = 0) ↔
      (β = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧
        γ = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ fun i => (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hb := (mme_ols X hX Y β).1 h1
    refine ⟨hb, ?_⟩
    rw [← hb]
    exact (mme_ols Z hZ _ γ).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨(mme_ols X hX Y β).2 h1, ?_⟩
    rw [h1]
    exact (mme_ols Z hZ _ γ).2 h2

omit [Fintype m] [DecidableEq l] in
/-- Hansen, Exercise 13.4(b): with `W` symmetric and `A = WQ(Q'WQ)⁻¹`, `V = A'ΩA`. -/
theorem exercise_13_4_b (Q : Matrix l k ℝ) {W : Matrix l l ℝ} (hW : Wᵀ = W) (Om : Matrix l l ℝ) :
    sandwich Q W Om = (W * Q * (Qᵀ * W * Q)⁻¹)ᵀ * Om * (W * Q * (Qᵀ * W * Q)⁻¹) := by
  have hM : W * Q * (Qᵀ * W * Q)⁻¹ = ((Qᵀ * W * Q)⁻¹ * Qᵀ * W)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  rw [hM, Matrix.transpose_transpose]
  exact (gasy_MSM Q hW Om).symm

omit [Fintype m] in
/-- Hansen, Exercise 13.4(c): with `G = Q'Ω⁻¹Q`, `H = Q'WQ` nonsingular,
`B' = G⁻¹Q'Ω⁻¹` (`B = Ω⁻¹QG⁻¹`) and `A = WQH⁻¹`: `B'ΩA = B'ΩB = G⁻¹`, so `B'Ω(A − B) = 0`. -/
theorem exercise_13_4_c (Q : Matrix l k ℝ) (W : Matrix l l ℝ) {Om : Matrix l l ℝ}
    (hOm : Om.det ≠ 0) (hH : (Qᵀ * W * Q).det ≠ 0) (hG : (Qᵀ * Om⁻¹ * Q).det ≠ 0) :
    (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om * (W * Q * (Qᵀ * W * Q)⁻¹) = (Qᵀ * Om⁻¹ * Q)⁻¹ ∧
      (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om * (Om⁻¹ * Q * (Qᵀ * Om⁻¹ * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  have e0 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om = (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ := by
    rw [Matrix.mul_assoc _ Om⁻¹, Matrix.nonsing_inv_mul _ hOu, Matrix.mul_one]
  rw [e0]
  constructor
  · have e1 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * (W * Q * (Qᵀ * W * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ * ((Qᵀ * W * Q) * (Qᵀ * W * Q)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hH), Matrix.mul_one]
  · have e1 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * (Om⁻¹ * Q * (Qᵀ * Om⁻¹ * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ * ((Qᵀ * Om⁻¹ * Q) * (Qᵀ * Om⁻¹ * Q)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG), Matrix.mul_one]

omit [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.4(d): if `Ω ≥ 0` is symmetric and `B'ΩA = B'ΩB`, then
`A'ΩA − B'ΩB = (A − B)'Ω(A − B) ≥ 0`; with (b)–(c) this is `V ≥ V₀`. -/
theorem exercise_13_4_d [Finite k] (A B : Matrix l k ℝ) {Om : Matrix l l ℝ} (hOm : Om.PosSemidef)
    (hOt : Omᵀ = Om) (hc : Bᵀ * Om * A = Bᵀ * Om * B) :
    Aᵀ * Om * A - Bᵀ * Om * B = (A - B)ᵀ * Om * (A - B) ∧
      ((A - B)ᵀ * Om * (A - B)).PosSemidef := by
  have := Fintype.ofFinite k
  have hAB : Aᵀ * Om * B = Bᵀ * Om * B := by
    have h := congrArg Matrix.transpose hc
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hOt, Matrix.mul_assoc] using h
  refine ⟨?_, ?_⟩
  · simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hAB, hc]
    abel
  · have := hOm.conjTranspose_mul_mul_same (A - B)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

omit [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.10: for `Y = m(X, β) + e`, `E[Ze] = 0`, the moment function is
`g(β) = Z(Y − m(X, β))`; if `m(X, ·)` has derivative `Dm` at `β` then `gⱼ` has derivative
`−Zⱼ·Dm`, so `Q = E[∂g/∂β'] = −E[Z ∂m/∂β']`, and the efficient GMM estimator is Proposition 13.1
with `W = Ω⁻¹` (`prop_13_1`, `prop_13_1_efficient`), computed by two-step GMM as in §13.25. -/
theorem exercise_13_10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mf : E → ℝ} {Dm : E →L[ℝ] ℝ} {β : E} (hm : HasFDerivAt mf Dm β) (y zj : ℝ) :
    HasFDerivAt (fun b => zj * (y - mf b)) (zj • (-Dm)) β := by
  have h := (hm.const_sub y).const_mul zj
  simpa [neg_smul, smul_neg] using h

omit [Fintype m] [DecidableEq k] in
/-- Hansen, Exercise 13.11 (and 13.18 under homoskedasticity): if the regressors are linear
combinations of the instruments, `X = ZF` (e.g. `Z = (X, X²)`), then the GMM estimator with
`W = (Z'Z)⁻¹` (2SLS, efficient under homoskedasticity) is OLS (Hayashi's `tsls_ols`). -/
theorem exercise_13_11 [Fintype m] [DecidableEq k] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (F : Matrix l k ℝ) (Y : m → ℝ) :
    gmmData Z (Z * F) (Zᵀ * Z)⁻¹ Y = ((Z * F)ᵀ * (Z * F))⁻¹ *ᵥ ((Z * F)ᵀ *ᵥ Y) := by
  rw [(theorem_13_2 Z (Z * F) Y).1]
  exact tsls_ols Z hZ F Y

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.12(a): in the just-identified projection model (`Z = X`) the GMM
criterion is the minimum distance criterion: with `S = X'X` and `β̂ = S⁻¹X'Y`,
`(X'(Y − Xβ))'Ω̂⁻¹(X'(Y − Xβ)) = (β̂ − β)'SΩ̂⁻¹S(β̂ − β)`; scaling by `n⁻¹`, with `Q̂ = S/n` and
`V̂_β = Q̂⁻¹Ω̂Q̂⁻¹`, this is `J(β) = n(β − β̂)'V̂_β⁻¹(β − β̂)`, so `β̃` is the minimum distance
estimator. -/
theorem exercise_13_12_a [Fintype m] (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (Om : Matrix k k ℝ) (Y : m → ℝ) (β : k → ℝ) :
    (Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (Om⁻¹ *ᵥ (Xᵀ *ᵥ (Y - X *ᵥ β))) =
      ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β) ⬝ᵥ
        (((Xᵀ * X) * Om⁻¹ * (Xᵀ * X)) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β)) := by
  set S := Xᵀ * X with hS
  set d := S⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β
  have hSb : S *ᵥ (S⁻¹ *ᵥ (Xᵀ *ᵥ Y)) = Xᵀ *ᵥ Y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX),
      Matrix.one_mulVec]
  have e : Xᵀ *ᵥ (Y - X *ᵥ β) = S *ᵥ d := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub, hSb]
  have hSt : Sᵀ = S := by rw [hS, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt,
    dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Hansen, Exercise 13.13(a): since `Ω > 0`, `Ω⁻¹ = CC'` and `Ω = C'⁻¹C⁻¹` for a nonsingular
`C` (Hayashi's `gEff_exists_C`). -/
theorem exercise_13_13_a {Om : Matrix l l ℝ} (hOm : Om.PosDef) :
    ∃ C : Matrix l l ℝ, C.det ≠ 0 ∧ C * Cᵀ = Om⁻¹ ∧ Cᵀ⁻¹ * C⁻¹ = Om := by
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hOm
  refine ⟨Cᵀ, by rwa [Matrix.det_transpose], by rw [Matrix.transpose_transpose, hCC], ?_⟩
  rw [Matrix.transpose_transpose, ← Matrix.mul_inv_rev, hCC,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hOm.det_pos.ne')]

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.16(b): if `e = δn^{−1/2} + u` with `E[Zu] = 0`, then
`E[Zⱼe] = δn^{−1/2}E[Zⱼ]`, which is nonzero when `δ ≠ 0` and `E[Zⱼ] ≠ 0`. -/
theorem exercise_13_16_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {zj u : Ω → ℝ}
    (hz : Integrable zj P) (hzu : Integrable (fun ω => zj ω * u ω) P)
    (h0 : ∫ ω, zj ω * u ω ∂P = 0) (c : ℝ) :
    ∫ ω, zj ω * (c + u ω) ∂P = c * ∫ ω, zj ω ∂P := by
  simp_rw [mul_add]
  rw [integral_add (hz.mul_const c) hzu, h0, integral_mul_const]
  ring

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.16(c): if `Y = Xβ + e` with `eᵢ = δn^{−1/2} + uᵢ` and `X'ZWZ'X` is
nonsingular, `β̂ − β = (X'ZWZ'X)⁻¹X'ZW(Z'u + δn^{−1/2}Z'1)`. -/
theorem exercise_13_16_c [Fintype m] [Fintype l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    (W : Matrix l l ℝ) (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (β : k → ℝ) (u : m → ℝ)
    (c : ℝ) :
    gmmData Z X W (X *ᵥ β + (fun i => c + u i)) - β =
      (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ u + c • (Zᵀ *ᵥ fun _ => 1))) := by
  have h := gwt_cluster_error Z X W hQ (fun _ : m => ()) β (fun i => c + u i)
  rw [h, ← gwt_cluster_sum]
  congr 2
  rw [show (fun i => c + u i) = c • (fun _ : m => (1 : ℝ)) + u by
    funext i; simp, Matrix.mulVec_add, Matrix.mulVec_smul, add_comm]

omit [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.17: the model `Y = Zβ + Xγ + e` with instruments `(Z, Z²)` uses the
moments `E[(Z, Z²)'(Y − Zβ − Xγ)] = σ − M(β, γ)'`, `M = E[(Z, Z²)'(Z, X)]`. The parameters are
identified (the moment equations have at most one solution) iff `M` is nonsingular, i.e.
`E[Z²]E[Z²X] ≠ E[ZX]E[Z³]`. -/
theorem exercise_13_17 (M : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    (∀ θ θ' : Fin 2 → ℝ, σ - M *ᵥ θ = σ - M *ᵥ θ' → θ = θ') ↔ M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨fun h θ θ' hθ => h θ θ' (by rw [hθ]), fun h θ θ' hθ => h (sub_right_injective hθ)⟩

/-- Hansen, Exercise 13.17 (validity): under `E[e | Z] = 0` the instruments `Z` and `Z²` are
valid, `E[Ze] = E[Z²e] = 0` (with the products integrable). -/
theorem exercise_13_17_valid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {e : Ω → ℝ}
    (he : Integrable e P) (h0 : P[e | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ => 0)
    (hi1 : Integrable (fun ω => Z ω * e ω) P) (hi2 : Integrable (fun ω => Z ω ^ 2 * e ω) P) :
    ∫ ω, Z ω * e ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 * e ω ∂P = 0 :=
  ⟨gnl_cond_to_uncond (φ := fun z => z) hZ he h0 measurable_id hi1,
    gnl_cond_to_uncond (φ := fun z => z ^ 2) hZ he h0 (measurable_id.pow_const 2) hi2⟩

/-- Hansen, Exercise 13.19: with moments `(Y − μ, X)` and weight `W = [[a, b], [b, d]]`, `a > 0`,
the criterion `a(ȳ − μ)² + 2b(ȳ − μ)x̄ + dx̄²` is minimised at `μ̂ = ȳ + (b/a)x̄`; with the
efficient weight `W = Ω⁻¹`, `Ω = [[σ_Y², σ_YX], [σ_YX, σ_X²]]` (so `b/a = −σ_YX/σ_X²`), this is
`μ̂ = Ȳ − (σ_YX/σ_X²)X̄`. -/
theorem exercise_13_19 {a b d : ℝ} (ha : 0 < a) (ybar xbar : ℝ) :
    (∀ μ, a * (ybar - (ybar + b / a * xbar)) ^ 2 +
        2 * b * (ybar - (ybar + b / a * xbar)) * xbar + d * xbar ^ 2 ≤
      a * (ybar - μ) ^ 2 + 2 * b * (ybar - μ) * xbar + d * xbar ^ 2) ∧
    ∀ s11 s12 s22 : ℝ, s22 ≠ 0 → s11 * s22 - s12 ^ 2 ≠ 0 →
      ybar + (-s12 / (s11 * s22 - s12 ^ 2)) / (s22 / (s11 * s22 - s12 ^ 2)) * xbar =
        ybar - s12 / s22 * xbar := by
  refine ⟨fun μ => ?_, fun s11 s12 s22 h22 hD => ?_⟩
  · have e : a * (ybar - μ) ^ 2 + 2 * b * (ybar - μ) * xbar + d * xbar ^ 2 -
        (a * (ybar - (ybar + b / a * xbar)) ^ 2 + 2 * b * (ybar - (ybar + b / a * xbar)) * xbar +
          d * xbar ^ 2) = a * (μ - (ybar + b / a * xbar)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (μ - (ybar + b / a * xbar))]
  · field_simp
    ring

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.22: in the just-identified model (`Z'X` and `W` nonsingular) the
minimised criterion is `J = 0`, so the overidentification test is degenerate, and the distance
statistic is the restricted criterion `D = J̃(β̃)` (Hayashi's `galg_just_identified_J`,
`eq_3_7_3`); `D` equals the Wald statistic by `theorem_13_13`. -/
theorem exercise_13_22 {q : Type*} [Fintype q] [DecidableEq q] (c : ℝ) (A W : Matrix k k ℝ)
    (hA : A.det ≠ 0) (hW : W.det ≠ 0) (b : EuclideanSpace ℝ k) (R : Matrix q k ℝ)
    (r : EuclideanSpace ℝ q) :
    jStat c A W b (gmmCoef A W b) = 0 ∧ lrStat c A W b R r = jStat c A W b (rCoef A W b R r) :=
  ⟨galg_just_identified_J c A W hA hW b, eq_3_7_3 c A W hA hW b R r⟩

/-- Hansen, Exercise 13.23: in `Y = X'Qθ + e`, `E[Xe] = 0`, the GMM estimator of `θ` with
instruments `X`, regressors `XQ` and weight `Ω̂⁻¹` is `(Q'V̂⁻¹Q)⁻¹Q'V̂⁻¹β̂_ols`, the efficient
minimum distance estimator from `β̂_ols` (`S = X'X`, `V̂⁻¹ = SΩ̂⁻¹S`, `Sβ̂_ols = X'Y`). -/
theorem exercise_13_23 (X : Matrix m k ℝ) (Qm : Matrix k l ℝ) (Om : Matrix k k ℝ) (Y : m → ℝ)
    (bh : k → ℝ) (hb : (Xᵀ * X) *ᵥ bh = Xᵀ *ᵥ Y) :
    gmmData X (X * Qm) Om⁻¹ Y =
      (Qmᵀ * ((Xᵀ * X) * Om⁻¹ * (Xᵀ * X)) * Qm)⁻¹ *ᵥ
        ((Qmᵀ * ((Xᵀ * X) * Om⁻¹ * (Xᵀ * X))) *ᵥ bh) := by
  rw [gmmData, show ((X * Qm)ᵀ * X * Om⁻¹ * Xᵀ) *ᵥ Y = ((X * Qm)ᵀ * X * Om⁻¹) *ᵥ (Xᵀ *ᵥ Y) by
    rw [Matrix.mulVec_mulVec], ← hb]
  simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.24: in `Y = θ + e`, `E[Xe] = 0` (`X ∈ ℝᵏ`), the sample moments are
`s − x̄θ` (`s = n⁻¹ΣXᵢYᵢ`, `x̄ = n⁻¹ΣXᵢ`); the model is overidentified iff `k > 1`; for a
symmetric `W ≥ 0` with `x̄'Wx̄ ≠ 0` the GMM estimator is `θ̂ = x̄'Ws/x̄'Wx̄`, the minimiser of
`(s − x̄θ)'W(s − x̄θ)` (with `W = Ω̂⁻¹` the efficient one; the `J` statistic is the minimised
criterion times `n`). -/
theorem exercise_13_24 {W : Matrix l l ℝ} (hW : W.PosSemidef) (hWt : Wᵀ = W) (s x : l → ℝ)
    (hx : x ⬝ᵥ (W *ᵥ x) ≠ 0) (θ : ℝ) :
    (s - (x ⬝ᵥ (W *ᵥ s) / x ⬝ᵥ (W *ᵥ x)) • x) ⬝ᵥ
        (W *ᵥ (s - (x ⬝ᵥ (W *ᵥ s) / x ⬝ᵥ (W *ᵥ x)) • x)) ≤
      (s - θ • x) ⬝ᵥ (W *ᵥ (s - θ • x)) := by
  have hsym : s ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (W *ᵥ s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt, dotProduct_comm]
  have ha : 0 < x ⬝ᵥ (W *ᵥ x) := lt_of_le_of_ne (by simpa using hW.dotProduct_mulVec_nonneg x)
    (Ne.symm hx)
  have expand : ∀ t : ℝ, (s - t • x) ⬝ᵥ (W *ᵥ (s - t • x)) =
      s ⬝ᵥ (W *ᵥ s) - 2 * t * (x ⬝ᵥ (W *ᵥ s)) + t ^ 2 * (x ⬝ᵥ (W *ᵥ x)) := fun t => by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  rw [expand, expand]
  set p := x ⬝ᵥ (W *ᵥ s)
  set a := x ⬝ᵥ (W *ᵥ x)
  have e : s ⬝ᵥ (W *ᵥ s) - 2 * θ * p + θ ^ 2 * a -
      (s ⬝ᵥ (W *ᵥ s) - 2 * (p / a) * p + (p / a) ^ 2 * a) = a * (θ - p / a) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg ha.le (sq_nonneg (θ - p / a))]

omit [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.25(b)–(c): with the `n` moments `E[eᵢ] = 0` and `W = σ⁻²Iₙ`, the GMM
estimator minimising `(Y − Xβ)'W(Y − Xβ)` is OLS (for every `σ² ≠ 0`), and the minimised
criterion is `σ⁻²ê'ê = SSR/σ²`. Part (a) (`Ω = σ²Iₙ`) is the covariance of an i.i.d. mean-zero
error vector; (d)–(e) are discussion (the number of moments grows with `n`). -/
theorem exercise_13_25 [DecidableEq m] (X : Matrix m k ℝ) {σ2 : ℝ} (hσ : σ2 ≠ 0)
    (Y : EuclideanSpace ℝ m) :
    gmmCoef X (σ2⁻¹ • (1 : Matrix m m ℝ)) Y = gmmCoef X 1 Y ∧
      (gmmCoef X 1 Y).ofLp = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y.ofLp) ∧
      jStat 1 X (σ2⁻¹ • (1 : Matrix m m ℝ)) Y (gmmCoef X 1 Y) =
        σ2⁻¹ * ((Y - mulVecE X (gmmCoef X 1 Y)).ofLp ⬝ᵥ (Y - mulVecE X (gmmCoef X 1 Y)).ofLp) := by
  refine ⟨homo3_gmmCoef_smul X 1 (inv_ne_zero hσ) Y, ?_, ?_⟩
  · rw [galg_gmmCoef_ofLp]
    simp
  · rw [jStat, galg_inner_eq]
    simp [mulVecE, Matrix.smul_mulVec, dotProduct_smul]

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.26(b): the hint `(aa')⁻ = aa'/(a'a)²` (F1's `mp_vecMulVec`), so the
Moore–Penrose weight is block diagonal with blocks `σ⁻²XᵢXᵢ'/(Xᵢ'Xᵢ)²`. -/
theorem exercise_13_26_b (a : k → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    Econometrics.MatrixAlgebra.IsMoorePenrose (vecMulVec a a) (((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) :=
  Econometrics.MatrixAlgebra.mp_vecMulVec a ha

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.26(c)–(d): each block of the criterion is
`(Xᵢ(Yᵢ − Xᵢ'β))'(XᵢXᵢ')⁻(Xᵢ(Yᵢ − Xᵢ'β)) = (Yᵢ − Xᵢ'β)²`, so with `W = σ⁻²·diag((XᵢXᵢ')⁻)`,
`J(β) = σ⁻²Σᵢ(Yᵢ − Xᵢ'β)²`: the GMM estimator is OLS and `J(β̂) = SSR/σ²`. -/
theorem exercise_13_26_c (a : k → ℝ) (ha : a ⬝ᵥ a ≠ 0) (r : ℝ) :
    (r • a) ⬝ᵥ ((((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) *ᵥ (r • a)) = r ^ 2 := by
  have h : vecMulVec a a *ᵥ a = (a ⬝ᵥ a) • a := by
    ext i
    simp [vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, h, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  field_simp

/-! ### Asymptotic exercises -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : ℕ → Ω → ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, Exercise 13.2: under Assumption 12.2 and `E[e² | Z] = σ²`, the GMM estimator with
`W = (Z'Z)⁻¹` (2SLS; the moment-form scaling is immaterial, `glin_tsls_scale`) has
`√n(β̂ − β) →d N(0, σ²(Q'M⁻¹Q)⁻¹)`, `M = E[ZZ']`. -/
theorem exercise_13_2 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (σ2 • ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹)) := by
  rw [← (asy_homoskedastic h h37).2]
  exact theorem_12_2 h

omit [DecidableEq k] in
/-- Hansen, Exercise 13.3: for consistent `β̃`, `Ŵ = (n⁻¹ΣZᵢZᵢ'ẽᵢ²)⁻¹ →p Ω⁻¹`. -/
theorem exercise_13_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    PlimMat P (fun n ω => (sHatG y X Z βt n ω)⁻¹) (smatG P y X Z β)⁻¹ := by
  classical
  exact cmt_plimMat_inv (gwt_omega_plim h hβ).1 h.omega_posDef.det_pos.ne'

omit [DecidableEq k] in
/-- Hansen, Exercise 13.14(a)–(d): under `H₀ : β = β₀` (Assumption 12.2 at `β₀`), with the weight
`Ŵ = (n⁻¹ΣZᵢZᵢ'(Yᵢ − Xᵢ'β₀)²)⁻¹` that imposes `H₀`, `J(β₀) = n mₙ(β₀)'Ŵmₙ(β₀) →d χ²_ℓ`
(Hayashi's `eq_3_6_1`), and the test "reject if `J(β₀) > c`", `α = 1 − G_ℓ(c)`, has asymptotic
size `α`. -/
theorem exercise_13_14 [Nonempty l] [IsProbabilityMeasure (chiSq (Fintype.card l))]
    [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    TendstoInDistribution (fun n ω => gmmJ y X Z
        (fun n ω => (sHatG y X Z (fun _ _ => β) n ω)⁻¹) n ω β) atTop id (fun _ => P)
        (chiSq (Fintype.card l)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card l))) (1 - α) <
        gmmJ y X Z (fun n ω => (sHatG y X Z (fun _ _ => β) n ω)⁻¹) n ω β}) atTop (𝓝 α) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card l := Fintype.card_pos
  have hS := (gwt_omega_plim h (βt := fun _ _ => β)
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)).1
  have hJ := eq_3_6_1 (asy_gmmAssumptions h.base) (asy_assumption35 h) hS
    (gestS_measurable hy hX hZ (fun _ => measurable_const))
  refine ⟨hJ, ?_⟩
  have h1 := ttest_chiSq_tail hm hJ (quantile (cdf (chiSq (Fintype.card l))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-- Hansen, Exercise 13.15: with the efficient weight `W = E[ZZ'e²]⁻¹` known, the GMM estimator
subject to `R'β = 0` (rank `q`) has `√n(β̃ − β) →d N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)`,
`V_β = (Q'Ω⁻¹Q)⁻¹` (`theorem_13_10` with `Ω̂ = Ω`). -/
theorem exercise_13_15 {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) {R : Matrix k q ℝ} (h81 : Assumption81 R β 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z
        (fun _ _ => (smatG P y X Z β)⁻¹) n ω)
        ((sxz Z X n ω).transpose * (smatG P y X Z β)⁻¹ * sxz Z X n ω) R 0 - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (emdV ((sigmaXZ P Z X).transpose *
        (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ R)) :=
  theorem_13_10 h (Shat := fun _ _ => smatG P y X Z β) (fun _ => measurable_const)
    (gasy_plimMat_const _) h81

end Hansen.GMM
