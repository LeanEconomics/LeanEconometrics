/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Consistency
import HAYExtremumEstimators.ProbitNormality

/-!
# The asymptotic variance and its estimation (Hansen, §§25.7–25.8, pp. 818–820)

The score variance `Ω = E[XX'h(Z'β)²]`, the identity (25.14) and its logit and probit forms,
the information matrix simplification (25.15), the covariance matrix estimators of §25.8, and
the moment bounds of the proofs of Theorems 25.3–25.4 (§25.14).

* `omegaMat` (`Ω = E[XX'h(Z'β)²]`); `eq_25_12` (`Ω_logit = E[XX'(Y − Λ(X'β))²]`), `eq_25_13`.
* `eq_25_14`: `h(Z'β)² = g²/G² Y + g²/(1 − G)² (1 − Y) = g²(Y − G)²/(G²(1 − G)²)` for a
  symmetric link with symmetric density; `eq_25_14_logit` (Exercise 25.11: `(Y − Λ(X'β))²`);
  `eq_25_14_probit` (`λ(Z'β)² = λ(X'β)λ(−X'β)(Y − Φ)²/(Φ(1 − Φ))`).
* `var_probScore_eq`, `var_probHess_eq`: Hayashi's probit score and Hessian factors are
  `±λ(Z'β)` and `−H_probit(Z'β)`.
* `eq_25_15`: under correct specification `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]` (Hayashi
  `eq_7_3_24`); `var_logit_correct_spec`: `Ω_logit = Q_logit` (Hayashi `logit_moments`);
  `var_sandwich_eq`: then `V = Q⁻¹ΩQ⁻¹ = Q⁻¹`.
* §25.8: `qHat`, `omegaHat`, `vHat`, `var_qHat_logit`, `var_omegaHat_logit`, `var_qHat_probit`,
  `var_qHat0_probit`, `var_qHat_psd`, `var_omegaHat_psd`.
* §25.14: `proof_25_3_bound` (`|h_logit| ≤ 1`, `|H_logit| ≤ 1`), `proof_25_4_bound`
  (`|H_probit| ≤ 1`, P&S Theorem 5.7.7), and the corrected moment bound
  `proof_25_4_moment` (`‖X‖²(1 + |X'β|)² ≤ 2‖X‖² + 2‖β‖²‖X‖⁴`); the printed bound
  `E[‖X‖²(1 + |X'β|)²] ≤ E‖X‖² + ‖β‖²E‖X‖⁴` drops the cross term and is false
  (`proof_25_4_printed_false`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §25.7, p. 818: the variance of the score, `Ω = E[XX'h(Z'β)²]`. -/
noncomputable def omegaMat {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (h : ℝ → ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ ω, h (zOf (W ω) ⬝ᵥ β) ^ 2 * ((W ω).2 i * (W ω).2 j) ∂P

/-! ### (25.14) -/

/-- **Hansen, (25.14)**, p. 819 (Exercise 25.11): for a link `G` symmetric about zero with
symmetric density `g` and `h = g/G`, `h(Z'β)² = g(X'β)²/G(X'β)² Y + g(X'β)²/(1 − G(X'β))² (1 − Y)
= g(X'β)²(Y − G(X'β))²/(G(X'β)²(1 − G(X'β))²)`. -/
theorem eq_25_14 {k : ℕ} {G g : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u) (hg : ∀ u, g (-u) = g u)
    (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1) (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (g (zOf w ⬝ᵥ β) / G (zOf w ⬝ᵥ β)) ^ 2 =
        g (w.2 ⬝ᵥ β) ^ 2 / G (w.2 ⬝ᵥ β) ^ 2 * w.1.toNat +
          g (w.2 ⬝ᵥ β) ^ 2 / (1 - G (w.2 ⬝ᵥ β)) ^ 2 * (1 - w.1.toNat) ∧
      g (w.2 ⬝ᵥ β) ^ 2 / G (w.2 ⬝ᵥ β) ^ 2 * w.1.toNat +
          g (w.2 ⬝ᵥ β) ^ 2 / (1 - G (w.2 ⬝ᵥ β)) ^ 2 * (1 - w.1.toNat) =
        g (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - G (w.2 ⬝ᵥ β)) ^ 2 /
          (G (w.2 ⬝ᵥ β) ^ 2 * (1 - G (w.2 ⬝ᵥ β)) ^ 2) := by
  obtain ⟨y, x⟩ := w
  have h0 := (hG0 (x ⬝ᵥ β)).ne'
  have h1 : 1 - G (x ⬝ᵥ β) ≠ 0 := by linarith [hG1 (x ⬝ᵥ β)]
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, hsym, hg,
      Bool.toNat_false, Nat.cast_zero]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · simp only [zOf, ↓reduceIte, Bool.toNat_true, Nat.cast_one]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- **Hansen, (25.14)** in the logit model, p. 819 (Exercise 25.11): with `g = Λ(1 − Λ)`,
`h_logit(Z'β) = g/G = 1 − Λ(Z'β)` and the right side of (25.14) simplifies to
`(Y − Λ(X'β))²`. -/
theorem eq_25_14_logit {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    hLogit (zOf w ⬝ᵥ β) = HLogit (zOf w ⬝ᵥ β) / Real.sigmoid (zOf w ⬝ᵥ β) ∧
      HLogit (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 /
          (Real.sigmoid (w.2 ⬝ᵥ β) ^ 2 * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2) =
        (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 ∧
      hLogit (zOf w ⬝ᵥ β) ^ 2 = (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 := by
  have hp := Real.sigmoid_pos (zOf w ⬝ᵥ β)
  have hq := Real.sigmoid_pos (w.2 ⬝ᵥ β)
  have hq1 : 1 - Real.sigmoid (w.2 ⬝ᵥ β) ≠ 0 := by linarith [Real.sigmoid_lt_one (w.2 ⬝ᵥ β)]
  refine ⟨by unfold hLogit HLogit; field_simp, by unfold HLogit; field_simp, ?_⟩
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [hLogit, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, Real.sigmoid_neg,
      Bool.toNat_false, Nat.cast_zero]
    ring
  · simp only [hLogit, zOf, ↓reduceIte, Bool.toNat_true, Nat.cast_one]

/-- **Hansen, p. 819**, (25.14) in the probit model: `λ(Z'β)² = λ(X'β)λ(−X'β)
(Y − Φ(X'β))²/(Φ(X'β)(1 − Φ(X'β)))`. -/
theorem eq_25_14_probit {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    millsLower (zOf w ⬝ᵥ β) ^ 2 = millsLower (w.2 ⬝ᵥ β) * millsLower (-(w.2 ⬝ᵥ β)) *
      (w.1.toNat - normCDF (w.2 ⬝ᵥ β)) ^ 2 /
        (normCDF (w.2 ⬝ᵥ β) * (1 - normCDF (w.2 ⬝ᵥ β))) := by
  obtain ⟨y, x⟩ := w
  have h0 := (ncdf_pos (x ⬝ᵥ β)).ne'
  have h1 : 1 - normCDF (x ⬝ᵥ β) ≠ 0 := by linarith [ncdf_lt_one (x ⬝ᵥ β)]
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, millsLower, ncdf_neg,
      ncdf_pdf_neg, Bool.toNat_false, Nat.cast_zero]
    field_simp
    ring
  · simp only [zOf, ↓reduceIte, millsLower, ncdf_neg, ncdf_pdf_neg, Bool.toNat_true,
      Nat.cast_one]
    field_simp

/-- **Hansen, (25.12)**, p. 818: in the logit model `Ω_logit = E[XX'h_logit(Z'β)²]
= E[XX'(Y − Λ(X'β))²]`. -/
theorem eq_25_12 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaMat P W hLogit β i j = ∫ ω, ((W ω).2 i * (W ω).2 j) *
      (((W ω).1.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ β)) ^ 2 ∂P := by
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  rw [(eq_25_14_logit (W ω) β).2.2]
  ring

/-- Hansen, (25.13), p. 819: `Ω_probit = E[XX'λ(Z'β)²]` (the definition `omegaMat` with
`h = λ`). -/
theorem eq_25_13 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaMat P W millsLower β i j =
      ∫ ω, ((W ω).2 i * (W ω).2 j) * millsLower (zOf (W ω) ⬝ᵥ β) ^ 2 ∂P := by
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  ring

/-! ### Hayashi's probit factors -/

/-- Hayashi's probit score factor is `±λ(Z'β)`: `s(w; β) = λ(Z'β)Z`. -/
theorem var_probScore_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (i : Fin k) :
    probScoreFac w.1 (w.2 ⬝ᵥ β) * w.2 i = millsLower (zOf w ⬝ᵥ β) * zOf w i := by
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [prob_scoreFac_false, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct,
      Pi.neg_apply, ← ncdf_millsUpper_eq]
    ring
  · simp only [prob_scoreFac_true, zOf, ↓reduceIte]

/-- Hayashi's probit Hessian factor is `−H_probit(Z'β)`. -/
theorem var_probHess_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    probHessFac w.1 (w.2 ⬝ᵥ β) = -HProbit (zOf w ⬝ᵥ β) := by
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [prob_hessFac_false, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, HProbit,
      ncdf_millsUpper_eq]
    ring
  · simp only [prob_hessFac_true, zOf, ↓reduceIte, HProbit]

/-- **Hansen, (25.15)**, p. 819: under correct specification `E[Y | X] = Φ(X'β)` (conditional
expectation given `X`), `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]`, entry by entry, the
expectations existing (Hayashi `eq_7_3_24`, the information matrix equality). -/
theorem eq_25_15 {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → Bool × (Fin k → ℝ)}
    (hW : Measurable W) {β : Fin k → ℝ}
    (hcm : P[fun ω => (((W ω).1).toNat : ℝ) | MeasurableSpace.comap (fun ω => (W ω).2)
      inferInstance] =ᵐ[P] fun ω => normCDF ((W ω).2 ⬝ᵥ β))
    (hs : ∀ b i j, Integrable
      (fun ω => probScoreFac b ((W ω).2 ⬝ᵥ β) ^ 2 * ((W ω).2 i * (W ω).2 j)) P)
    (hH : ∀ b i j, Integrable
      (fun ω => probHessFac b ((W ω).2 ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j)) P) (i j : Fin k) :
    omegaMat P W millsLower β i j = qMat P W HProbit β i j ∧
      qMat P W HProbit β i j = ∫ ω, millsLower ((W ω).2 ⬝ᵥ β) *
        millsLower (-((W ω).2 ⬝ᵥ β)) * ((W ω).2 i * (W ω).2 j) ∂P := by
  obtain ⟨h1, h2⟩ := eq_7_3_24 (measurable_fst.comp hW) (measurable_snd.comp hW) hcm hs hH i j
  simp only [Function.comp_apply] at h1 h2
  have eΩ : omegaMat P W millsLower β i j = ∫ ω, (probScoreFac (W ω).1 ((W ω).2 ⬝ᵥ β) *
      (W ω).2 i) * (probScoreFac (W ω).1 ((W ω).2 ⬝ᵥ β) * (W ω).2 j) ∂P := by
    simp only [omegaMat, of_apply]
    congr 1
    funext ω
    rw [var_probScore_eq, var_probScore_eq]
    have := lik_zOf_mul (W ω) i j
    linear_combination (-(millsLower (zOf (W ω) ⬝ᵥ β)) ^ 2) * this
  have eQ : qMat P W HProbit β i j =
      -∫ ω, probHessFac (W ω).1 ((W ω).2 ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j) ∂P := by
    simp only [qMat, of_apply, ← integral_neg]
    congr 1
    funext ω
    rw [var_probHess_eq]
    ring
  refine ⟨by rw [eΩ, eQ, h1], ?_⟩
  rw [eQ, h1, h2]
  congr 1
  funext ω
  rw [ncdf_millsUpper_eq, ncdf_millsUpper_eq, neg_neg]
  ring

/-- Hansen, p. 819: under correct specification the logit information matrix equality holds,
`Ω_logit = Q_logit` (Hayashi `logit_moments`, with `E‖X‖² < ∞`). -/
theorem var_logit_correct_spec {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => logitDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) :
    omegaMat P W hLogit β₀ = qMat P W HLogit β₀ := by
  have h := (logit_moments hW hcond hx).2.1
  have hq := (eq_25_10 P W β₀).2
  ext i j
  rw [hq, ← h i j]
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  rw [logit_score, logit_score, (eq_25_14_logit (W ω) β₀).2.2]
  ring

/-- Hansen, p. 819: when `Ω = Q` (correct specification, the information matrix equality) the
sandwich simplifies, `V = Q⁻¹ΩQ⁻¹ = Q⁻¹`. -/
theorem var_sandwich_eq {k : ℕ} {Q Ωm : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.det ≠ 0)
    (h : Ωm = Q) : Q⁻¹ * Ωm * Q⁻¹ = Q⁻¹ := by
  rw [h, Matrix.nonsing_inv_mul Q (Ne.isUnit hQ), Matrix.one_mul]

/-! ### §25.8: covariance matrix estimation -/

/-- Hansen, §25.8, p. 820: `Q̂ = n⁻¹ Σᵢ XᵢXᵢ'H(Zᵢ'β̂)`. -/
noncomputable def qHat {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of fun i j => ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)

/-- Hansen, §25.8, p. 820: `Ω̂ = n⁻¹ Σᵢ XᵢXᵢ'h(Zᵢ'β̂)²`. -/
noncomputable def omegaHat {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of fun i j => ∑ l, h (zOf (ws l) ⬝ᵥ β) ^ 2 * ((ws l).2 i * (ws l).2 j)

/-- Hansen, §25.8, p. 820: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`. -/
noncomputable def vHat {n k : ℕ} (H h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (qHat H ws β)⁻¹ * omegaHat h ws β * (qHat H ws β)⁻¹

/-- Hansen, §25.8, p. 820: `Q̂_logit = n⁻¹ Σ XᵢXᵢ'Λ̂ᵢ(1 − Λ̂ᵢ)`, `Λ̂ᵢ = Λ(Xᵢ'β̂)`. -/
theorem var_qHat_logit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat HLogit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (Real.sigmoid ((ws l).2 ⬝ᵥ β) * (1 - Real.sigmoid ((ws l).2 ⬝ᵥ β))) := by
  simp only [qHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(eq_25_10 (0 : Measure Unit) (fun _ => ws l) β).1 (ws l)]
  ring

/-- Hansen, §25.8, p. 820: `Ω̂_logit = n⁻¹ Σ XᵢXᵢ'(Yᵢ − Λ̂ᵢ)²`. -/
theorem var_omegaHat_logit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaHat hLogit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (((ws l).1.toNat : ℝ) - Real.sigmoid ((ws l).2 ⬝ᵥ β)) ^ 2 := by
  simp only [omegaHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(eq_25_14_logit (ws l) β).2.2]
  ring

/-- Hansen, §25.8, p. 820: `Q̂_probit = n⁻¹ Σ XᵢXᵢ'λ̂ᵢ(μ̂ᵢ + λ̂ᵢ)` with `μ̂ᵢ = Zᵢ'β̂`,
`λ̂ᵢ = λ(μ̂ᵢ)`, and `Ω̂_probit = n⁻¹ Σ XᵢXᵢ'λ̂ᵢ²`. -/
theorem var_qHat_probit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat HProbit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (millsLower (zOf (ws l) ⬝ᵥ β) * (zOf (ws l) ⬝ᵥ β + millsLower (zOf (ws l) ⬝ᵥ β))) ∧
      omegaHat millsLower ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
        millsLower (zOf (ws l) ⬝ᵥ β) ^ 2 := by
  simp only [qHat, omegaHat, Matrix.smul_apply, of_apply, smul_eq_mul, HProbit]
  constructor <;> congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

/-- Hansen, §25.8, p. 820: under correct specification, `Q̂⁰_probit = n⁻¹ Σ XᵢXᵢ'λ(Xᵢ'β̂)
λ(−Xᵢ'β̂)`, and `V̂⁰ = (Q̂⁰)⁻¹`; this is `qHat` with the symmetric weight `λ(t)λ(−t)`
(`λ(Z'β)λ(−Z'β) = λ(X'β)λ(−X'β)`). -/
theorem var_qHat0_probit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat (fun t => millsLower t * millsLower (-t)) ws β i j = (n : ℝ)⁻¹ * ∑ l,
      (ws l).2 i * (ws l).2 j * (millsLower ((ws l).2 ⬝ᵥ β) * millsLower (-((ws l).2 ⬝ᵥ β))) := by
  simp only [qHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lik_zOf_dot]
  split_ifs
  · ring
  · rw [neg_neg]
    ring

/-- The quadratic forms of `Q̂` and `Ω̂`: `δ'Q̂δ = n⁻¹ Σ H(Zᵢ'β̂)(Xᵢ'δ)²` and
`δ'Ω̂δ = n⁻¹ Σ h(Zᵢ'β̂)²(Xᵢ'δ)²`. -/
theorem var_hat_quad {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) :
    δ ⬝ᵥ (qHat H ws β *ᵥ δ) = (n : ℝ)⁻¹ * ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 ⬝ᵥ δ) ^ 2 := by
  have hM : (Matrix.of fun i j => ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)) =
      Matrix.of fun i j => ∫ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)
        ∂(Measure.count : Measure (Fin n)) := by
    ext i j
    simp [integral_fintype]
  have e := ebas_weighted_quad (P := (Measure.count : Measure (Fin n)))
    (x := fun l => (ws l).2) (c := fun l => H (zOf (ws l) ⬝ᵥ β))
    (fun i j => Integrable.of_finite) δ
  simp only [qHat, smul_mulVec, dotProduct_smul, smul_eq_mul, hM]
  rw [e]
  simp [integral_fintype]

/-- Hansen, §25.8: `Q̂ ≥ 0` when `H ≥ 0` (logit, probit). -/
theorem var_qHat_psd {n k : ℕ} {H : ℝ → ℝ} (hH : ∀ t, 0 ≤ H t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β δ : Fin k → ℝ) : 0 ≤ δ ⬝ᵥ (qHat H ws β *ᵥ δ) := by
  rw [var_hat_quad]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun l _ => mul_nonneg (hH _) (sq_nonneg _))

/-- Hansen, §25.8: `Ω̂ ≥ 0`. -/
theorem var_omegaHat_psd {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) : 0 ≤ δ ⬝ᵥ (omegaHat h ws β *ᵥ δ) := by
  have e : omegaHat h ws β = qHat (fun t => h t ^ 2) ws β := rfl
  rw [e]
  exact var_qHat_psd (fun t => sq_nonneg (h t)) ws β δ

/-! ### §25.14: the moment bounds of the proofs of Theorems 25.3 and 25.4 -/

/-- **Hansen, proof of Theorem 25.3**, p. 826 (Exercise 25.5(d)): `|h_logit(t)| ≤ 1` and
`|H_logit(t)| ≤ 1`, so `E‖Zh_logit(Z'β)‖² ≤ E‖X‖²`. -/
theorem proof_25_3_bound (t : ℝ) : |hLogit t| ≤ 1 ∧ |HLogit t| ≤ 1 := by
  have h0 := Real.sigmoid_pos t
  have h1 := Real.sigmoid_lt_one t
  refine ⟨?_, (lik_logit_h t).2.2.2.2.2⟩
  unfold hLogit
  rw [abs_le]
  constructor <;> linarith

/-- **Hansen, proof of Theorem 25.4**, p. 826 (P&S Theorem 5.7.7): `|H_probit(t)| ≤ 1`, and
`λ(t) ≤ 1 + |t|` ((25.17)). -/
theorem proof_25_4_bound (t : ℝ) : |HProbit t| ≤ 1 ∧ millsLower t ≤ 1 + |t| := by
  obtain ⟨h1, h2⟩ := mills_lower_factor t
  refine ⟨?_, mills_lower_le t⟩
  unfold HProbit
  rw [abs_le]
  constructor <;> linarith

/-- **Hansen, proof of Theorem 25.4**, p. 826, corrected: with `n = ‖X‖`, `a = X'β` and
`|a| ≤ ‖β‖n`, `n²(1 + |a|)² ≤ 2n² + 2‖β‖²n⁴` (from `(1 + a)² ≤ 2 + 2a²`), so
`E‖Zλ(Z'β)‖² ≤ E[‖X‖²(1 + |X'β|)²] ≤ 2E‖X‖² + 2‖β‖²E‖X‖⁴ < ∞`. -/
theorem proof_25_4_moment {n a c : ℝ} (ha : |a| ≤ c * n) :
    n ^ 2 * (1 + |a|) ^ 2 ≤ 2 * n ^ 2 + 2 * c ^ 2 * n ^ 4 := by
  have h1 : (1 + |a|) ^ 2 ≤ 2 + 2 * |a| ^ 2 := by nlinarith [sq_nonneg (1 - |a|)]
  have h2 : |a| ^ 2 ≤ c ^ 2 * n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hn : 0 ≤ n ^ 2 := sq_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_le_mul_of_nonneg_left h2 hn]

/-- **Printed error**, Hansen, proof of Theorem 25.4, p. 826: the bound
`E[‖X‖²(1 + |X'β|)²] ≤ E‖X‖² + ‖β‖²E‖X‖⁴` drops the cross term `2E[‖X‖²|X'β|]` and is false:
for `X ≡ 1` (`k = 1`) and `β = 1` the left side is `4` and the right side `2`. The corrected
bound is `proof_25_4_moment`; the conclusion of the theorem is unaffected. -/
theorem proof_25_4_printed_false {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] :
    ¬ ∀ (X : Ω' → ℝ) (β : ℝ), ∫ ω, X ω ^ 2 * (1 + |X ω * β|) ^ 2 ∂P ≤
      ∫ ω, X ω ^ 2 ∂P + β ^ 2 * ∫ ω, X ω ^ 4 ∂P := by
  intro h
  have := h (fun _ => 1) 1
  simp only [integral_const, probReal_univ, smul_eq_mul] at this
  norm_num at this

end Hansen.BinaryChoice
