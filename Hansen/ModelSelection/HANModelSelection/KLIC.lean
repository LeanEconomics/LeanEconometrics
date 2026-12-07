/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.WMSE
import HAYFiniteSampleOLS.Algebra
import EMFExtremumEstimators.Identification
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Kullback–Leibler criterion and the AIC (Hansen, §§28.4–28.5)

Hansen, *Econometrics* (2022), §28.4, pp. 873–875 (KLIC, (28.8)–(28.11), Theorems 28.2–28.3),
§28.5, pp. 875–876 (Theorem 28.4) and the proofs on pp. 914–915.

**Setting of Theorems 28.2–28.3.** A fixed regressor matrix `X` (`n × K`, full column rank),
`Y = Xβ + e` with `e` mean zero and homoskedastic, `var e = σ²Iₙ` (Hayashi's
`ErrorMoments n P e σ2 1`; no normality), and the normal log density (28.11)
`log f(y; b) = −(n/2)log(2πσ²) − ‖y − Xb‖²/(2σ²)` with `σ²` known (`normLogLik`). The target
`T = −2E[∫ g(y) log f̂(y) dy]` (28.9)–(28.10) is the expected log likelihood of an independent copy
`Ỹ = Xβ + ẽ` evaluated at the estimate from `Y`; it is written as the iterated integral over the
two samples (`klicT`), which is the expectation under their product (independent) law.

Proved:
* the KLIC is non-negative (Hansen, p. 873, by Jensen), as `E[log(f/g)] ≤ E[f/g] − 1 ≤ 0`
  (`klic_nonneg`, from F6 `kl_integral_log_le`), and zero at `f = g` (`klic_self`);
* the inner integral for a fixed coefficient `b`: `n log(2πσ²) + n + ‖X(b − β)‖²/σ²`
  (`klic_inner`); `T₀ = n log(2πσ²) + n` at `b = β` (`klic_T0`);
* **Theorem 28.2**: (28.12) `T = T₀ + K` (`eq_28_12`) and (28.13) `E[−2ℓₙ(β̂)] = T₀ − K`
  (`eq_28_13`);
* **Theorem 28.3**: `E[AIC] = T` for `AIC = −2ℓₙ(β̂) + 2K` (`theorem_28_3`);
* Theorem 28.4 (sketch in the book): the cross-term identity of the proof with the corrected
  sign, `(a − b)'H(a − b) = a'Ha + b'Hb − 2a'Hb` (`klic_cross_term`), the printed `+2` refuted
  (`klic_cross_term_printed_false`); the assembly of the sketch with the corrected remainder
  `O(n^{−1/2})` (`theorem_28_4`), and the printed `O(n^{1/2})` shown uninformative (a bias of
  order `√n` satisfies it, `theorem_28_4_printed_rate_uninformative`). The regularity and
  uniform-integrability steps that the book leaves unidentified are hypotheses of
  `theorem_28_4` (Hansen calls the proof a sketch; corrections).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Asymptotics Filter

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Hansen, p. 873: the KLIC `∫ g log(g/f) ≥ 0`. Written as an expectation under the true law
`P` of the log density ratio `r = f/g`: if `r > 0` a.s., `r` and `log r` are integrable and
`E[r] = ∫_{g>0} f ≤ 1`, then `KLIC = −E[log r] ≥ 0` (Jensen, here via
`log r ≤ r − 1`, F6 `kl_integral_log_le`). -/
theorem klic_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {r : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < r ω)
    (hri : Integrable r P) (hli : Integrable (fun ω => Real.log (r ω)) P)
    (hle : ∫ ω, r ω ∂P ≤ 1) : 0 ≤ -∫ ω, Real.log (r ω) ∂P := by
  have h := (Econometrics.ExtremumEstimators.kl_integral_log_le hpos hri hli).1
  linarith

/-- Hansen, p. 873: `KLIC(g, f) = 0` when `f = g` (the ratio is one). -/
theorem klic_self {P : Measure Ω} [IsProbabilityMeasure P] :
    -∫ _ω, Real.log (1 : ℝ) ∂P = 0 := by simp

variable {n K : Type*} [Fintype n] [Fintype K] [DecidableEq n] [DecidableEq K]

/-- Hansen, (28.11), p. 874: the normal regression log density with known `σ²`,
`log f(y; b) = −(n/2)log(2πσ²) − ‖y − Xb‖²/(2σ²)`. -/
noncomputable def normLogLik (X : Matrix n K ℝ) (σ2 : ℝ) (b : K → ℝ) (y : n → ℝ) : ℝ :=
  -(Fintype.card n / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
    (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * σ2)

/-- Hansen, (28.9)–(28.10), p. 874: `T = −2E[log f̂(Ỹ)]` for the normal regression fitted by
least squares on `Y = Xβ + e` and evaluated at an independent copy `Ỹ = Xβ + ẽ`; the outer
integral is over the estimation sample, the inner over the copy. -/
noncomputable def klicT (P : Measure Ω) (P' : Measure Ω') (X : Matrix n K ℝ) (σ2 : ℝ)
    (β : K → ℝ) (e : Ω → n → ℝ) (e' : Ω' → n → ℝ) : ℝ :=
  -2 * ∫ ω, (∫ ω', normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e' ω') ∂P') ∂P

omit [DecidableEq K] in
/-- Hansen, proof of Theorem 28.2, p. 914: for a fixed coefficient `b` and a homoskedastic
copy `Ỹ = Xβ + ẽ`, `−2E[log f(Ỹ; b)] = n log(2πσ²) + n + ‖X(b − β)‖²/σ²`. -/
theorem klic_inner {P' : Measure Ω'} [IsProbabilityMeasure P'] {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ) (β b : K → ℝ) :
    -2 * ∫ ω', normLogLik X σ2 b (X *ᵥ β + e' ω') ∂P' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n +
        (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) / σ2 := by
  have hσ := he.σ2_pos
  have e1 : ∀ ω', X *ᵥ β + e' ω' - X *ᵥ b = X *ᵥ (β - b) + (1 : ℝ) • e' ω' := by
    intro ω'; rw [one_smul, mulVec_sub]; abel
  have hq := wmse_affine_mean he (X *ᵥ (β - b)) 1 1
  have hi := wmse_affine_integrable he (X *ᵥ (β - b)) 1 1
  simp only [one_mulVec, trace_one, one_pow, one_mul] at hq hi
  have hsym : (X *ᵥ (β - b)) ⬝ᵥ (X *ᵥ (β - b)) = (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) := by
    rw [← neg_sub b β, mulVec_neg, neg_dotProduct_neg]
  simp only [normLogLik, e1]
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div, hq, hsym]
  simp only [probReal_univ, smul_eq_mul, one_mul, one_smul] at *
  field_simp
  ring

omit [DecidableEq K] in
/-- Hansen, p. 874: the idealised value `T₀ = −2E[log f(Y; β)] = n log(2πσ²) + n`. -/
theorem klic_T0 {P' : Measure Ω'} [IsProbabilityMeasure P'] {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ) (β : K → ℝ) :
    -2 * ∫ ω', normLogLik X σ2 β (X *ᵥ β + e' ω') ∂P' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n := by
  rw [klic_inner he X β β]; simp

omit [DecidableEq n] in
/-- `‖X(β̂ − β)‖² = e'Pe` for `β̂ = (X'X)⁻¹X'Y`, `Y = Xβ + e`. -/
theorem klic_fit_sq (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) (e : n → ℝ) :
    (X *ᵥ (olsCoef X (X *ᵥ β + e) - β)) ⬝ᵥ (X *ᵥ (olsCoef X (X *ᵥ β + e) - β)) =
      e ⬝ᵥ (projMat X *ᵥ e) := by
  classical
  rw [eq_1_2_14 X hX β e, mulVec_mulVec, mulVec_mulVec]
  change (projMat X *ᵥ e) ⬝ᵥ (projMat X *ᵥ e) = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_projMat_transpose,
    mulVec_mulVec, idem_projMat_idempotent X hX, dotProduct_comm]

/-- **Theorem 28.2, (28.12)** (Hansen, p. 874): for the normal linear regression with `K`
regressors and known `σ²`, fitted by least squares, when the true model is a homoskedastic
regression with variance `σ²` (no normality needed), `T = n log(2πσ²) + n + K = T₀ + K`. -/
theorem eq_28_12 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    klicT P P' X σ2 β e e' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n + Fintype.card K := by
  have hσ := he.σ2_pos
  have hin : ∀ ω, ∫ ω', normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e' ω') ∂P' =
      -(Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n) / 2 -
        e ω ⬝ᵥ (projMat X *ᵥ e ω) / (2 * σ2) := by
    intro ω
    have h := klic_inner he' X β (olsCoef X (X *ᵥ β + e ω))
    rw [klic_fit_sq X hX β] at h
    field_simp at h ⊢
    linarith
  have hq := moments_quadForm he (projMat X)
  rw [Matrix.mul_one, idem_trace_projMat X hX] at hq
  have hi : Integrable (fun ω => e ω ⬝ᵥ (projMat X *ᵥ e ω)) P := wmse_integrable_quad he _
  simp only [klicT, hin]
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div, hq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- **Theorem 28.2, (28.13)** (Hansen, p. 874): `E[−2ℓₙ(β̂)] = n log(2πσ²) + n − K = T₀ − K`,
where `ℓₙ(β̂) = log f(Y; β̂)` is the in-sample maximised log likelihood. -/
theorem eq_28_13 {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    ∫ ω, -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) ∂P =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n - Fintype.card K := by
  have hσ := he.σ2_pos
  have hpt : ∀ ω, -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + e ω ⬝ᵥ (annMat X *ᵥ e ω) / σ2 := by
    intro ω
    have hr : X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω) = annMat X *ᵥ e ω :=
      alg_resid_eq_ann_err X hX β (e ω)
    have hM : (annMat X *ᵥ e ω) ⬝ᵥ (annMat X *ᵥ e ω) = e ω ⬝ᵥ (annMat X *ᵥ e ω) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
        mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]
    simp only [normLogLik, hr, hM]
    field_simp
    ring
  have hq := moments_quadForm he (annMat X)
  rw [Matrix.mul_one, idem_trace_annMat X hX] at hq
  have hi : Integrable (fun ω => e ω ⬝ᵥ (annMat X *ᵥ e ω)) P := wmse_integrable_quad he _
  simp only [hpt]
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, integral_div, hq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- **Theorem 28.3** (Hansen, p. 875): under the assumptions of Theorem 28.2,
`E[AIC] = T` for `AIC = −2ℓₙ(β̂) + 2K`: the AIC is an unbiased estimator of `T`. -/
theorem theorem_28_3 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    ∫ ω, (-2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) +
      2 * Fintype.card K) ∂P = klicT P P' X σ2 β e e' := by
  have hi : Integrable (fun ω => -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω))
      (X *ᵥ β + e ω)) P := by
    by_contra hni
    have h := eq_28_13 he X hX β
    rw [integral_undef hni] at h
    have hT := eq_28_12 he he' X hX β
    -- the integral is finite: the integrand is a constant plus an integrable quadratic form
    have hpt : (fun ω => -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω)) =
        fun ω => Fintype.card n * Real.log (2 * Real.pi * σ2) +
          (X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω)) ⬝ᵥ
            (X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω)) / σ2 := by
      funext ω
      have hσ := he.σ2_pos
      simp only [normLogLik]; field_simp; ring
    apply hni
    rw [hpt]
    refine (integrable_const _).add (Integrable.div_const ?_ _)
    have hr : ∀ ω, X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω) = annMat X *ᵥ e ω :=
      fun ω => alg_resid_eq_ann_err X hX β (e ω)
    simp only [hr]
    have hM : ∀ ω, (annMat X *ᵥ e ω) ⬝ᵥ (annMat X *ᵥ e ω) =
        e ω ⬝ᵥ (((annMat X)ᵀ * annMat X) *ᵥ e ω) := by
      intro ω
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec,
        dotProduct_comm]
    simp only [hM]
    exact wmse_integrable_quad he _
  rw [integral_add hi (integrable_const _), eq_28_13 he X hX β, eq_28_12 he he' X hX β,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

omit [DecidableEq K] in
/-- Hansen, proof of Theorem 28.4, p. 915 (corrected sign): with `a = θ̃ − θ`, `b = θ̂ − θ` and a
symmetric `H`, `(θ̃ − θ̂)'H(θ̃ − θ̂) = a'Ha + b'Hb − 2a'Hb`. -/
theorem klic_cross_term {H : Matrix K K ℝ} (hH : Hᵀ = H) (a b : K → ℝ) :
    (a - b) ⬝ᵥ (H *ᵥ (a - b)) = a ⬝ᵥ (H *ᵥ a) + b ⬝ᵥ (H *ᵥ b) - 2 * (a ⬝ᵥ (H *ᵥ b)) := by
  have hs : b ⬝ᵥ (H *ᵥ a) = a ⬝ᵥ (H *ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hs]
  ring

/-- Hansen, p. 915: the printed expansion with cross term `+2E[n(θ̃ − θ)'H(θ̂ − θ)]` is false
as an identity: with `K = 1`, `H = 1`, `a = b = 1` the left side is `0` and the printed right
side is `4`. -/
theorem klic_cross_term_printed_false :
    ¬ ∀ (H : Matrix (Fin 1) (Fin 1) ℝ) (a b : Fin 1 → ℝ), Hᵀ = H →
      (a - b) ⬝ᵥ (H *ᵥ (a - b)) = a ⬝ᵥ (H *ᵥ a) + b ⬝ᵥ (H *ᵥ b) + 2 * (a ⬝ᵥ (H *ᵥ b)) := by
  intro h
  have := h 1 (fun _ => 1) (fun _ => 1) (by simp)
  norm_num [dotProduct] at this

/-- **Theorem 28.4** (Hansen, p. 876, with the remainder of the proof, pp. 914–915). Hansen's
proof is a sketch whose inputs ("certain statistics identified in the proof are uniformly
integrable") are taken here as hypotheses along a sample-size index `n`: the expansion (28.34)
gives `T = E[−2ℓₙ(θ̂)] + E[W̃] + E[Ŵ] − 2E[C] + r` (with the corrected sign of the cross term,
`klic_cross_term`), the cross term has mean zero (`C = 0`: `θ̃` and `θ̂` are independent), and
the Wald statistics `n(θ̂ − θ)'H(θ̂ − θ)` (and the copy's) have means `K + O(n^{−1/2})` (from
(28.35) and uniform integrability), the expansion remainder being `O(n^{−1/2})`. Then
`E[AIC] = E[−2ℓₙ(θ̂)] + 2K = T + O(n^{−1/2})` — the corrected rate (printed `O(n^{1/2})`). -/
theorem theorem_28_4 (T L Wt Wh C r : ℕ → ℝ) (Kd : ℝ)
    (hT : ∀ m, T m = L m + Wt m + Wh m - 2 * C m + r m) (hC : ∀ m, C m = 0)
    (hWt : (fun m => Wt m - Kd) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)))
    (hWh : (fun m => Wh m - Kd) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)))
    (hr : r =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ))) :
    (fun m => (L m + 2 * Kd) - T m) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have e : (fun m => (L m + 2 * Kd) - T m) =
      fun m => -((Wt m - Kd) + (Wh m - Kd) + r m) := by
    funext m; rw [hT m, hC m]; ring
  rw [e]
  exact ((hWt.add hWh).add hr).neg_left

/-- Hansen, Theorem 28.4 as printed, p. 876: the remainder `O(n^{1/2})` does not make the AIC
approximately unbiased — a bias `√n`, which diverges, satisfies it. -/
theorem theorem_28_4_printed_rate_uninformative :
    (fun m : ℕ => Real.sqrt m) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun m => ?_)
    rw [Real.sqrt_eq_rpow]; simp
  · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

end Hansen.ModelSelection
