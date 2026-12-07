/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Exercises
import EMFExtremumEstimators.Identification
import HAYExtremumEstimators.ProbitNormality
import EMFSamplingDistributions.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# M-estimators: examples, identification and the probit marriage example (Hansen §§22.1–22.3)

Hansen, *Econometrics* (2022), §§22.1–22.3, pp. 761–762. The m-estimator itself
(`θ̂ = argmin_Θ Sₙ(θ)`, `Sₙ = (1/n) Σ ρ(Yᵢ, Xᵢ, θ)`) is F6's `IsMEstimatorMin` with F6's
`mObjective`; this module adds the chapter's examples and its identification notion.

* `eq_22_S` (§22.3): for a random sample, `S(θ) = E[Sₙ(θ)] = E ρ(Y, X, θ)` (`n ≥ 1`).
* §22.2, the five examples: OLS (`example_ols`: `ψ = −2X(Y − X'θ)`, Hessian `2XX'`, and the
  sandwich `(2Q)⁻¹(4Ω)(2Q)⁻¹ = Q⁻¹ΩQ⁻¹`, `example_ols_V`), NLLS (`example_nlls`), LAD and quantile
  regression (`checkFn`, `example_lad`, `example_quantile_max`, `example_quantile_nonneg`,
  `example_quantile_convex`), ML (`example_ml_identified`, the Kullback–Leibler inequality, F6
  `eq_7_2_13`) and probit (`probitRho`, `example_probit_model`, `example_probit_rho`,
  `example_probit_convex`, `example_probit_score`, from Hayashi Chapter 7).
* §22.3, identification: `IsIdentifiedBy S Θ θ₀` (`θ₀` is the unique minimiser of `S` on `Θ`),
  `isIdentifiedBy_iff`, an instance `isIdentifiedBy_sq`, and `identified_wellSeparated` (on a
  compact `Θ` with `S` continuous, identification is Theorem 22.1's condition 2; F6).
* The probit marriage example (p. 762), **printed errors**. With the printed intercept `+3.73`
  the index is at least `6.1` for all education `≥ 0` and ages in `[18, 80]`
  (`marriage_index_ge`), so every fitted probability exceeds `1 − 10⁻⁸`
  (`marriage_printed_near_one`); with `−3.73` every fitted probability (education in `[0, 20]`)
  is below `0.86` (`marriage_corrected_lt`). The index peaks in age at `8200/167 ≈ 49.1`
  (`marriage_index_strictMonoOn`, `marriage_index_strictAntiOn`), so the fitted probability is
  strictly decreasing in age beyond `49.1` for every intercept and education
  (`marriage_prob_strictAntiOn`); "increasing in age" is false on the sample range
  (`marriage_not_increasing`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics (RandomSample)
open Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators (mObjective hansenLin hansenLin_apply IsCondDensity
  IsWellSeparatedMin)
open Hayashi.ExtremumEstimators (probDensity probScoreFac)

/-! ### §22.3: the population criterion -/

/-- Hansen, §22.3, p. 762: for a random sample and `E|ρ(Y, X, θ)| < ∞`,
`S(θ) = E[Sₙ(θ)] = E ρ(Y, X, θ)` for every `n ≥ 1`. -/
theorem eq_22_S {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {W : ℕ → Ω → E} (hW : RandomSample P W) {ρ : E → T → ℝ} (θ : T)
    (hm : Measurable fun w => ρ w θ) (hi : Integrable (fun ω => ρ (W 0 ω) θ) P) {n : ℕ}
    (hn : 0 < n) : ∫ ω, mObjective ρ W n ω θ ∂P = ∫ ω, ρ (W 0 ω) θ ∂P := by
  have hid : ∀ t, ∫ ω, ρ (W t ω) θ ∂P = ∫ ω, ρ (W 0 ω) θ ∂P := fun t =>
    ((hW.identDistrib t).comp hm).integral_eq
  have hit : ∀ t, Integrable (fun ω => ρ (W t ω) θ) P := fun t =>
    ((hW.identDistrib t).comp hm).integrable_iff.2 hi
  simp only [mObjective]
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hit t)]
  simp only [hid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### §22.2: examples -/

/-- Hansen, §22.2, example 1 (p. 761): OLS is the m-estimator with `ρ(Y, X, θ) = (Y − X'θ)²`.
Its score is `ψ = −2X(Y − X'θ)` (coordinate `i`: `−2xᵢe`), the derivative of `ψᵢ` in the
direction `eⱼ` is `2xᵢxⱼ` (so `Q = 2E[XX']`), and `ψᵢψⱼ = 4xᵢxⱼe²` (so `Ω = 4E[XX'e²]`)
(F6 `exercise_22_2_a`, `exercise_22_2_b` with `g(u) = u²`). -/
theorem example_ols {p : ℕ} (y : ℝ) (x θ : Fin p → ℝ) (i j : Fin p) :
    HasFDerivAt (fun θ => (y - x ⬝ᵥ θ) ^ 2) (-(2 * (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      (-(2 * (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single i 1) = -2 * x i * (y - x ⬝ᵥ θ) ∧
      HasFDerivAt (fun θ => -x i * (2 * (y - x ⬝ᵥ θ))) ((x i * 2) • hansenLin x) θ ∧
      ((x i * 2) • hansenLin x) (Pi.single j 1) = 2 * x i * x j ∧
      (-2 * x i * (y - x ⬝ᵥ θ)) * (-2 * x j * (y - x ⬝ᵥ θ)) =
        4 * (x i * x j * (y - x ⬝ᵥ θ) ^ 2) := by
  have hg : ∀ u : ℝ, HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u => by
    simpa using hasDerivAt_pow 2 u
  have hg' : ∀ u : ℝ, HasDerivAt (fun u => 2 * u) 2 u := fun u => by
    simpa using (hasDerivAt_id u).const_mul 2
  obtain ⟨h1, h2⟩ := Econometrics.ExtremumEstimators.exercise_22_2_a hg y x θ
  obtain ⟨h3, h4, -⟩ := Econometrics.ExtremumEstimators.exercise_22_2_b hg' y x θ i j
  refine ⟨h1, by rw [h2 i]; ring, h3, by rw [h4]; ring, by ring⟩

/-- Hansen, §22.2, example 1 with Theorem 22.4 (p. 766): for OLS, `Q = 2E[XX']` and
`Ω = 4E[XX'e²]`, so `V = Q⁻¹ΩQ⁻¹ = (E[XX'])⁻¹E[XX'e²](E[XX'])⁻¹`, the familiar OLS sandwich
(Hansen, Theorem 7.3). -/
theorem example_ols_V {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) :
    ((2 : ℝ) • A)⁻¹ * ((4 : ℝ) • B) * ((2 : ℝ) • A)⁻¹ = A⁻¹ * B * A⁻¹ := by
  have h2 : ((2 : ℝ) • A)⁻¹ = (2 : ℝ)⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hA, smul_smul]
    norm_num
  rw [h2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

/-- Hansen, §22.2, example 2 (p. 761): nonlinear least squares, `ρ = (Y − m(X, θ))²`. If
`m(x, ·)` has derivative `Dm` at `θ`, the score is `ψ = −2(Y − m(X, θ)) Dm`. -/
theorem example_nlls {p : ℕ} {E : Type*} {m : E → (Fin p → ℝ) → ℝ}
    {Dm : (Fin p → ℝ) →L[ℝ] ℝ} (y : ℝ) (x : E) (θ : Fin p → ℝ) (hm : HasFDerivAt (m x) Dm θ) :
    HasFDerivAt (fun θ => (y - m x θ) ^ 2) ((-(2 * (y - m x θ))) • Dm) θ := by
  have h := ((hasFDerivAt_const y θ).sub hm).pow 2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- Hansen, §22.2, example 4 (p. 761): the quantile-regression check function
`ρ_τ(u) = u(τ − 1{u < 0})`; the criterion is `ρ_τ(Y − X'θ)`. -/
noncomputable def checkFn (τ u : ℝ) : ℝ := u * (τ - if u < 0 then 1 else 0)

/-- Hansen, §22.2, example 4: `ρ_τ(u) = max(τu, (τ − 1)u)`. -/
theorem example_quantile_max (τ u : ℝ) :
    checkFn τ u = max (τ * u) ((τ - 1) * u) := by
  unfold checkFn
  split_ifs with h
  · rw [max_eq_right (by nlinarith)]
    ring
  · push Not at h
    rw [max_eq_left (by nlinarith)]
    ring

/-- Hansen, §22.2, example 4: the check function is nonnegative for `τ ∈ [0, 1]`. -/
theorem example_quantile_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (u : ℝ) :
    0 ≤ checkFn τ u := by
  rw [example_quantile_max]
  rcases le_total 0 u with h | h
  · exact le_max_of_le_left (mul_nonneg hτ0 h)
  · exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (by linarith) h)

/-- Hansen, §22.2, example 4: the quantile-regression criterion `θ ↦ ρ_τ(y − x'θ)` is convex
(a maximum of two affine functions). -/
theorem example_quantile_convex {p : ℕ} (τ y : ℝ) (x : Fin p → ℝ) :
    ConvexOn ℝ Set.univ fun θ => checkFn τ (y - x ⬝ᵥ θ) := by
  have hc : ConvexOn ℝ Set.univ (checkFn τ) := by
    have e : checkFn τ = fun u => max (τ * u) ((τ - 1) * u) := by
      funext u
      exact example_quantile_max τ u
    rw [e]
    exact ConvexOn.sup ((LinearMap.mulLeft ℝ τ).convexOn convex_univ)
      ((LinearMap.mulLeft ℝ (τ - 1)).convexOn convex_univ)
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := hc.2 (Set.mem_univ (y - x ⬝ᵥ a)) (Set.mem_univ (y - x ⬝ᵥ b)) hs ht hst
  have e : y - x ⬝ᵥ (s • a + t • b) = s • (y - x ⬝ᵥ a) + t • (y - x ⬝ᵥ b) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination (-y) * hst
  simp only [e]
  exact h

/-- Hansen, §22.2, example 3 (p. 761): least absolute deviations is quantile regression at the
median, `|u| = 2ρ_{1/2}(u)`. -/
theorem example_lad (u : ℝ) : |u| = 2 * checkFn (1 / 2) u := by
  unfold checkFn
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    ring

/-- Hansen, §22.2, example 5, and §22.3 (pp. 761–762): maximum likelihood,
`ρ = −log f(Y | X, θ)`. If `f(· | ·; θ₀)` is the true conditional density, the densities are
positive and integrate to one, `log f(θ)` is integrable and the densities differ with positive
probability for `θ ≠ θ₀`, then `θ₀` is the unique minimiser of `S(θ) = −E log f(Y | X, θ)`
(the Kullback–Leibler inequality, F6 `eq_7_2_13`). -/
theorem example_ml_identified {Ω Y X T : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X}
    (hW : Measurable W) {μx : Measure X} {ν : Measure Y} {f : T → Y × X → ℝ} {Θ : Set T}
    {θ₀ : T} (hcond : IsCondDensity P W μx ν (f θ₀)) (hfm : ∀ θ, Measurable (f θ))
    (hpos : ∀ θ w, 0 < f θ w) (hdens : ∀ θ x, ∫⁻ y, ENNReal.ofReal (f θ (y, x)) ∂ν = 1)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f θ (W ω))) P) (hθ₀ : θ₀ ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, -Real.log (f θ₀ (W ω)) ∂P < ∫ ω, -Real.log (f θ (W ω)) ∂P := by
  intro θ hθ hne
  rw [integral_neg, integral_neg, neg_lt_neg_iff]
  exact Econometrics.ExtremumEstimators.eq_7_2_13 hW hcond hfm hpos hdens hint hθ₀ hid θ hθ hne

/-- Hansen, §22.2, p. 762: the probit negative log density
`ρᵢ(θ) = −Yᵢ log Φ(Xᵢ'θ) − (1 − Yᵢ) log(1 − Φ(Xᵢ'θ))` (`y ∈ {0, 1}` as a `Bool`). -/
noncomputable def probitRho {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) : ℝ :=
  -(y.toNat : ℝ) * Real.log (normCDF (x ⬝ᵥ θ)) -
    (1 - (y.toNat : ℝ)) * Real.log (1 - normCDF (x ⬝ᵥ θ))

/-- Hansen, §22.2, p. 762: the probit model `P[Y = 1 | X] = Φ(X'θ)`, `P[Y = 0 | X] = 1 − Φ(X'θ)`,
and `E[Y | X] = Φ(X'θ)` (Hayashi `eq_7_1_14`, `prob_condMean`). -/
theorem example_probit_model {p : ℕ} (x θ : Fin p → ℝ) :
    probDensity (true, x) θ = normCDF (x ⬝ᵥ θ) ∧ probDensity (false, x) θ = 1 - normCDF (x ⬝ᵥ θ) ∧
      ∑ y : Bool, (y.toNat : ℝ) * probDensity (y, x) θ = normCDF (x ⬝ᵥ θ) :=
  ⟨(Hayashi.ExtremumEstimators.eq_7_1_14 x θ).1, (Hayashi.ExtremumEstimators.eq_7_1_14 x θ).2.1,
    Hayashi.ExtremumEstimators.prob_condMean x θ⟩

/-- Hansen, §22.2, p. 762: the probit `ρ` is the negative log density,
`ρ(Y, X, θ) = −log f(Y | X, θ)` (Hayashi `eq_7_1_15`). -/
theorem example_probit_rho {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    probitRho y x θ = -Real.log (probDensity (y, x) θ) := by
  rw [Hayashi.ExtremumEstimators.eq_7_1_15, probitRho]
  ring

/-- Hansen, §22.2 (with Hayashi, Example 7.6): the probit criterion `ρ(Y, X, ·)` is convex, so
`Sₙ` is convex (Hayashi `example_7_6`, the strict log-concavity of `Φ`). -/
theorem example_probit_convex {p : ℕ} (y : Bool) (x : Fin p → ℝ) :
    ConvexOn ℝ Set.univ fun θ => probitRho y x θ := by
  have h := (Hayashi.ExtremumEstimators.example_7_6 (p := p)).2.2 (y, x)
  have e : (fun θ => probitRho y x θ) = fun θ => -Real.log (probDensity (y, x) θ) := by
    funext θ
    exact example_probit_rho y x θ
  rw [e]
  exact h.neg

/-- Hansen, §22.2 (with Hayashi, (7.3.21)): the probit score in the direction `h`,
`ψ(Y, X, θ)'h = −[(Y − Φ(v))φ(v)/(Φ(v)(1 − Φ(v)))] X'h`, `v = X'θ`. -/
theorem example_probit_score {p : ℕ} (y : Bool) (x θ h : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => probitRho y x (θ + t • h))
      (-(probScoreFac y (x ⬝ᵥ θ) * (x ⬝ᵥ h))) 0 := by
  have h1 := (Hayashi.ExtremumEstimators.eq_7_3_21 y x θ h).neg
  convert h1 using 1
  funext t
  exact example_probit_rho y x (θ + t • h)

/-! ### §22.3: identification -/

/-- Hansen, §22.3, p. 762: `θ` is *identified* by `S` on `Θ`: `θ₀ ∈ Θ` is the unique minimiser
of `S(θ)` over `Θ`. -/
def IsIdentifiedBy {T : Type*} (S : T → ℝ) (Θ : Set T) (θ₀ : T) : Prop :=
  θ₀ ∈ Θ ∧ ∀ θ ∈ Θ, θ ≠ θ₀ → S θ₀ < S θ

/-- Hansen, §22.3: identification says exactly that `θ₀ = argmin_Θ S` exists and is unique. -/
theorem isIdentifiedBy_iff {T : Type*} (S : T → ℝ) (Θ : Set T) (θ₀ : T) :
    IsIdentifiedBy S Θ θ₀ ↔
      θ₀ ∈ Θ ∧ IsMinOn S Θ θ₀ ∧ ∀ θ ∈ Θ, IsMinOn S Θ θ → θ = θ₀ := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, isMinOn_iff.2 fun θ hθ => ?_, fun θ hθ hmin => ?_⟩
    · by_cases he : θ = θ₀
      · rw [he]
      · exact (h θ hθ he).le
    · by_contra he
      exact absurd (isMinOn_iff.1 hmin θ₀ h0) (not_le.2 (h θ hθ he))
  · rintro ⟨h0, hmin, huniq⟩
    refine ⟨h0, fun θ hθ hne => lt_of_le_of_ne (isMinOn_iff.1 hmin θ hθ) fun he => hne ?_⟩
    refine huniq θ hθ (isMinOn_iff.2 fun θ' hθ' => ?_)
    rw [← he]
    exact isMinOn_iff.1 hmin θ' hθ'

/-- Non-vacuity of `IsIdentifiedBy`: `S(θ) = θ²` identifies `θ₀ = 0` on `ℝ`. -/
theorem isIdentifiedBy_sq : IsIdentifiedBy (fun θ : ℝ => θ ^ 2) Set.univ 0 :=
  ⟨Set.mem_univ _, fun θ _ hne => by simpa using pow_pos (abs_pos.2 hne) 2⟩

/-- Hansen, p. 764 and Theorem 22.3 (condition 5): on a compact `Θ` with `S` continuous,
identification gives the well-separated minimum of Theorem 22.1's condition 2 (F6
`wellSeparatedMin_of_compact`). -/
theorem identified_wellSeparated {T : Type*} [MetricSpace T] {S : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hΘ : IsCompact Θ) (hc : ContinuousOn S Θ) (hid : IsIdentifiedBy S Θ θ₀) :
    IsWellSeparatedMin S Θ θ₀ :=
  Econometrics.ExtremumEstimators.wellSeparatedMin_of_compact hΘ hc hid.1 hid.2

/-! ### §22.3: the probit marriage example (printed errors) -/

/-- Hansen, §22.3, p. 762: the fitted probit index of the marriage example,
`0.031 education + 16.4(age/100) − 16.7(age/100)² + c`, with the printed intercept `c = 3.73`. -/
noncomputable def marriageIndex (c educ age : ℝ) : ℝ :=
  0.031 * educ + 16.4 * (age / 100) - 16.7 * (age / 100) ^ 2 + c

/-- Hansen, p. 762 (printed intercept `+3.73`): for education `≥ 0` and age in `[18, 80]` the
index is at least `6.1` (the age terms are at least `2.41`). -/
theorem marriage_index_ge {educ age : ℝ} (he : 0 ≤ educ) (h18 : 18 ≤ age) (h80 : age ≤ 80) :
    61 / 10 ≤ marriageIndex 3.73 educ age := by
  unfold marriageIndex
  nlinarith [mul_nonneg (sub_nonneg.2 h18) (sub_nonneg.2 h80)]

/-- The standard normal upper tail at `6.1` is below `10⁻⁸`: `1 − Φ(6.1) < φ(6.1)/6.1`
(F3 `tn_millsUpper_gt`) and `φ(6.1) ≤ e^{−18} < 1/(5.8·10⁷)`. -/
theorem marriage_tail : 1 - normCDF (61 / 10) < 1 / 10 ^ 8 := by
  have h1 := tn_millsUpper_gt (61 / 10)
  have hpos : 0 < 1 - normCDF (61 / 10) := by linarith [ncdf_lt_one (61 / 10)]
  rw [millsUpper, lt_div_iff₀ hpos] at h1
  have he : (58000000 : ℝ) < Real.exp 18 := by
    have := Real.exp_one_gt_d9
    have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h18]
    calc (58000000 : ℝ) < 2.7 ^ 18 := by norm_num
      _ < Real.exp 1 ^ 18 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hφ : normPDF (61 / 10) ≤ (Real.exp 18)⁻¹ := by
    rw [ncdf_pdf_eq, ← Real.exp_neg]
    have hs : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have hi : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hx : Real.exp (-((61 / 10 : ℝ) ^ 2) / 2) ≤ Real.exp (-18) :=
      Real.exp_le_exp.2 (by norm_num)
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-((61 / 10 : ℝ) ^ 2) / 2) ≤ 1 * Real.exp (-18) :=
          mul_le_mul hi hx (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-18) := one_mul _
  have hinv : (Real.exp 18)⁻¹ < (58000000 : ℝ)⁻¹ := (inv_lt_inv₀ (by positivity)
    (by norm_num)).2 he
  norm_num at hinv ⊢
  linarith

/-- **Printed error** (Hansen, §22.3, p. 762): with the printed intercept `+3.73`, the fitted
probability of marriage exceeds `1 − 10⁻⁸` for every education `≥ 0` and every age in `[18, 80]`,
which no marriage rate in the CPS sample resembles; the intercept is presumably `−3.73`. -/
theorem marriage_printed_near_one {educ age : ℝ} (he : 0 ≤ educ) (h18 : 18 ≤ age)
    (h80 : age ≤ 80) : 1 - 1 / 10 ^ 8 < normCDF (marriageIndex 3.73 educ age) := by
  have h := ncdf_strictMono.monotone (marriage_index_ge he h18 h80)
  linarith [marriage_tail]

/-- Hansen, §22.3, p. 762 (corrected intercept `−3.73`): for education in `[0, 20]` and age in
`[18, 80]` the index lies in `[−1.32, 0.92]`. -/
theorem marriage_corrected_index {educ age : ℝ} (he0 : 0 ≤ educ) (he20 : educ ≤ 20)
    (h18 : 18 ≤ age) (h80 : age ≤ 80) :
    -(132 / 100) ≤ marriageIndex (-3.73) educ age ∧ marriageIndex (-3.73) educ age ≤ 92 / 100 := by
  unfold marriageIndex
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h18) (sub_nonneg.2 h80)]
  · nlinarith [sq_nonneg (age / 100 - 82 / 167)]

/-- Hansen, §22.3, p. 762 (corrected intercept `−3.73`): every fitted probability is below
`0.86` (Birnbaum's bound `1 − Φ(v) ≥ 2φ(v)/(v + √(v² + 4))`, F3 `mills_upper_le`, at
`v = 0.92`), so the corrected reading gives non-degenerate probabilities. -/
theorem marriage_corrected_lt {educ age : ℝ} (he0 : 0 ≤ educ) (he20 : educ ≤ 20)
    (h18 : 18 ≤ age) (h80 : age ≤ 80) : normCDF (marriageIndex (-3.73) educ age) < 86 / 100 := by
  have hmono := ncdf_strictMono.monotone (marriage_corrected_index he0 he20 h18 h80).2
  have hB := mills_upper_le (92 / 100)
  have hpos : 0 < 1 - normCDF (92 / 100) := by linarith [ncdf_lt_one (92 / 100)]
  have hsq : √((92 / 100 : ℝ) ^ 2 + 4) ≤ 221 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpi : √(2 * Real.pi) ≤ 251 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hexp : 1 - 4232 / 10000 ≤ Real.exp (-((92 / 100 : ℝ) ^ 2) / 2) := by
    have := Real.add_one_le_exp (-((92 / 100 : ℝ) ^ 2) / 2)
    norm_num at this ⊢
    linarith
  have hφ : (1 - 4232 / 10000) / (251 / 100) ≤ normPDF (92 / 100) := by
    rw [ncdf_pdf_eq, div_eq_mul_inv, mul_comm]
    have hsp : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    exact mul_le_mul (inv_anti₀ hsp hpi) hexp (by norm_num) (inv_nonneg.2 hsp.le)
  rw [millsUpper, div_le_iff₀ hpos] at hB
  nlinarith [mul_le_mul_of_nonneg_right hsq hpos.le]

/-- Hansen, §22.3, p. 762: the age profile of the index rises up to `age = 8200/167 ≈ 49.1`,
the vertex of `16.4x − 16.7x²` (`x = age/100`). -/
theorem marriage_index_strictMonoOn (c educ : ℝ) :
    StrictMonoOn (fun age => marriageIndex c educ age) (Set.Iic (8200 / 167)) := by
  intro a ha b hb hab
  simp only [Set.mem_Iic] at ha hb
  simp only [marriageIndex]
  nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < 16400 / 167 - (a + b))]

/-- **Printed error** (Hansen, §22.3, p. 762): the index is strictly decreasing in age beyond
`8200/167 ≈ 49.1`, whatever the intercept and education. -/
theorem marriage_index_strictAntiOn (c educ : ℝ) :
    StrictAntiOn (fun age => marriageIndex c educ age) (Set.Ici (8200 / 167)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [marriageIndex]
  nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < a + b - 16400 / 167)]

/-- **Printed error** (Hansen, §22.3, p. 762): the fitted probability of marriage
`Φ(index)` is strictly decreasing in age beyond `8200/167 ≈ 49.1` (any intercept). -/
theorem marriage_prob_strictAntiOn (c educ : ℝ) :
    StrictAntiOn (fun age => normCDF (marriageIndex c educ age)) (Set.Ici (8200 / 167)) :=
  ncdf_strictMono.comp_strictAntiOn (marriage_index_strictAntiOn c educ)

/-- **Printed error** (Hansen, §22.3, p. 762): "the probability of marriage is … an increasing
… function of age" is false on the sample range `[18, 80]`: the fitted probability at age `60`
is below that at age `50`, for every intercept and education. -/
theorem marriage_not_increasing (c educ : ℝ) :
    ¬ MonotoneOn (fun age => normCDF (marriageIndex c educ age)) (Set.Icc 18 80) := by
  intro hmono
  have h1 := hmono (by norm_num : (50 : ℝ) ∈ Set.Icc 18 80)
    (by norm_num : (60 : ℝ) ∈ Set.Icc 18 80) (by norm_num)
  have h2 := marriage_prob_strictAntiOn c educ (by norm_num : (50 : ℝ) ∈ Set.Ici (8200 / 167))
    (by norm_num : (60 : ℝ) ∈ Set.Ici (8200 / 167)) (by norm_num)
  exact absurd h1 (not_le.2 h2)

end Hansen.MEstimators
