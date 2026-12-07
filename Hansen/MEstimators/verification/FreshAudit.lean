import EMFExtremumEstimators.Exercises
import EMFExtremumEstimators.Identification
import HAYExtremumEstimators.ProbitNormality
import EMFSamplingDistributions.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import EMFExtremumEstimators.Instances
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency and the uniform law of large numbers (Hansen §§22.4–22.5, 22.9)

Hansen, *Econometrics* (2022), §§22.4–22.5, pp. 762–765, and the proof of Theorem 22.1 in §22.9,
pp. 768–769. The theorems are proved once in F6 (`Econometrics.ExtremumEstimators`, proposal
decision 1); this module states them under Hansen's names and adds what F6 does not cover.

* **Definition 22.1** (`def_22_1`): uniform convergence in probability, F6's `UnifTendstoInProb`
  (outer measure, no measurability of the supremum), equals `sup_Θ |Sₙ − S| →p 0` whenever the
  suprema are finite.
* **Theorem 22.1** (`theorem_22_1`) and the first step of its proof (`theorem_22_1_step1`):
  corollaries of F6. Condition 2 as printed, `inf_{‖θ−θ₀‖≥ε} S(θ) > S(θ₀)`, is F6's
  `IsWellSeparatedMin` when `S` is bounded below on `Θ` (`theorem_22_1_cond2_iff`).
* p. 764, "the assumption excludes the possibility that `lim S(θⱼ) = S(θ₀)` for some sequence
  `θⱼ` not converging to `θ₀`": for a minimiser `θ₀` this characterises condition 2
  (`wellSeparated_iff_seq`). Uniqueness of the minimiser alone does not suffice on a
  non-compact `Θ` (`identified_not_wellSeparated`: `S(θ) = θ²/(1 + θ⁴)` on `ℝ`).
* Figure 22.1(a), p. 763: pointwise convergence is not enough. `fig_22_1a`: continuous
  criteria `Sₙ` on `Θ = [0, 1]` converge pointwise to `S(θ) = θ²` (identified at `θ₀ = 0`), yet
  every minimiser of `Sₙ` converges to `1`.
* **Theorem 22.2** (ULLN, `theorem_22_2`), its envelope remark (`theorem_22_2_envelope`: the
  envelope gives `E|ρ| < ∞`) and its time-series extension (p. 765, `theorem_22_2_ergodic`);
  **Theorem 22.3** (`theorem_22_3`) and its time-series version (`theorem_22_3_ergodic`), with a
  non-vacuity instance (`theorem_22_3_instance`, i.i.d. fair coin tosses, `ρ = 2(Y − θ)²`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ErgodicStationary (IsStrictlyStationary IsErgodicProc)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin UnifTendstoInProb
  IsWellSeparatedMin)

/-! ### Definition 22.1 and Theorem 22.1 -/

/-- **Definition 22.1** (Hansen, p. 763): `Sₙ(θ)` converges in probability to `S(θ)` uniformly
over `Θ` iff `sup_{θ∈Θ} |Sₙ(θ) − S(θ)| →p 0` (for nonempty `Θ` with finite suprema; F6
`UnifTendstoInProb`, `unif_iff_sup`). -/
theorem def_22_1 {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} (hne : Θ.Nonempty)
    (hbdd : ∀ n ω, BddAbove ((fun θ => |S n ω θ - S₀ θ|) '' Θ)) :
    UnifTendstoInProb P S S₀ Θ ↔
      TendstoInMeasure P (fun n ω => sSup ((fun θ => |S n ω θ - S₀ θ|) '' Θ)) atTop
        (fun _ => 0) :=
  Econometrics.ExtremumEstimators.unif_iff_sup hne hbdd

/-- Hansen, proof of Theorem 22.1, first step (p. 768): `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup |Sₙ − S|`, so
`S(θ̂) →p S(θ₀)` (F6 `theorem_22_1_step1`). Hansen writes `S(θ̂) →p S(θ)`; the limit is `S(θ₀)`. -/
theorem theorem_22_1_step1 {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (hmin₀ : IsMinOn S₀ Θ θ₀) (hunif : UnifTendstoInProb P S S₀ Θ) {θh : ℕ → Ω → T}
    (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P (fun n ω => S₀ (θh n ω)) atTop (fun _ => S₀ θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_1_step1 hθ₀ hmin₀ hunif hθh

/-- **Theorem 22.1** (Hansen, p. 764): if (1) `Sₙ(θ)` converges in probability to `S(θ)`
uniformly over `Θ` and (2) `θ₀` uniquely minimises `S` in the well-separated sense, then every
m-estimator satisfies `θ̂ →p θ₀` (F6 `theorem_22_1`; Hansen's proof, pp. 768–769). -/
theorem theorem_22_1 {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] {P : Measure Ω}
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hunif : UnifTendstoInProb P S S₀ Θ) (hsep : IsWellSeparatedMin S₀ Θ θ₀) {θh : ℕ → Ω → T}
    (hθh : IsMEstimatorMin S Θ θh) : TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_1 hunif hsep hθh

/-- Hansen, Theorem 22.1, condition 2 as printed (p. 764): for `S` bounded below on `Θ`, the
well-separated minimum is `inf_{θ∈Θ, ‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` for every `ε > 0` whose set is
nonempty (on an empty set the infimum is `+∞` and the condition holds trivially). -/
theorem theorem_22_1_cond2_iff {T : Type*} [MetricSpace T] {S : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hbdd : BddBelow (S '' Θ)) :
    IsWellSeparatedMin S Θ θ₀ ↔ θ₀ ∈ Θ ∧ ∀ ε > 0, (Θ ∩ {θ | ε ≤ dist θ θ₀}).Nonempty →
      S θ₀ < sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun ε hε hne => ?_⟩
    obtain ⟨η, hη, hgap⟩ := h ε hε
    have : S θ₀ + η ≤ sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) :=
      le_csInf (hne.image S) (by
        rintro _ ⟨θ, ⟨hθ, hd⟩, rfl⟩
        exact hgap θ hθ hd)
    linarith
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun ε hε => ?_⟩
    rcases (Θ ∩ {θ | ε ≤ dist θ θ₀}).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun θ hθ hd => ?_⟩
      have hm : θ ∈ Θ ∩ {θ | ε ≤ dist θ θ₀} := ⟨hθ, hd⟩
      rw [he] at hm
      exact absurd hm (Set.notMem_empty θ)
    · refine ⟨sInf (S '' (Θ ∩ {θ | ε ≤ dist θ θ₀})) - S θ₀, sub_pos.2 (h ε hε hne),
        fun θ hθ hd => ?_⟩
      have := csInf_le (hbdd.mono (Set.image_mono Set.inter_subset_left))
        (Set.mem_image_of_mem S (⟨hθ, hd⟩ : θ ∈ Θ ∩ {θ | ε ≤ dist θ θ₀}))
      linarith

/-- Hansen, p. 764: Theorem 22.1's condition 2 "excludes the possibility that
`lim_j S(θⱼ) = S(θ₀)` for some sequence `θⱼ ∈ Θ` not converging to `θ₀`". For a minimiser
`θ₀ ∈ Θ` of `S` on `Θ` the two are equivalent. -/
theorem wellSeparated_iff_seq {T : Type*} [MetricSpace T] {S : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hθ₀ : θ₀ ∈ Θ) (hmin : IsMinOn S Θ θ₀) :
    IsWellSeparatedMin S Θ θ₀ ↔ ∀ θs : ℕ → T, (∀ j, θs j ∈ Θ) →
      Tendsto (fun j => S (θs j)) atTop (𝓝 (S θ₀)) → Tendsto θs atTop (𝓝 θ₀) := by
  constructor
  · rintro ⟨-, h⟩ θs hΘ hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hgap⟩ := h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim η hη
    refine ⟨N, fun j hj => ?_⟩
    by_contra hd
    have h1 := hgap (θs j) (hΘ j) (not_lt.1 hd)
    have h2 := hN j hj
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  · intro h
    refine ⟨hθ₀, fun ε hε => ?_⟩
    by_contra hcon
    push Not at hcon
    choose θs hΘ hd hS using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun j => S (θs j)) atTop (𝓝 (S θ₀)) := by
      have hup : Tendsto (fun j : ℕ => S θ₀ + 1 / ((j : ℝ) + 1)) atTop (𝓝 (S θ₀)) := by
        have h := (tendsto_const_nhds (x := S θ₀)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun j => isMinOn_iff.1 hmin _ (hΘ j)) fun j => (hS j).le
    have := Metric.tendsto_atTop.1 (h θs hΘ hlim) ε hε
    obtain ⟨N, hN⟩ := this
    exact absurd (hN N le_rfl) (not_lt.2 (hd N))

/-- Hansen, p. 764 (why condition 2 is needed): a unique minimiser need not be well separated
on a non-compact `Θ`: `S(θ) = θ²/(1 + θ⁴)` on `ℝ` is uniquely minimised at `0`, but
`S(θ) → 0 = S(0)` as `θ → ∞`. -/
theorem identified_not_wellSeparated :
    IsIdentifiedBy (fun θ : ℝ => θ ^ 2 / (1 + θ ^ 4)) Set.univ 0 ∧
      ¬ IsWellSeparatedMin (fun θ : ℝ => θ ^ 2 / (1 + θ ^ 4)) Set.univ 0 := by
  refine ⟨⟨Set.mem_univ _, fun θ _ hne => ?_⟩, fun hsep => ?_⟩
  · have : 0 < θ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · obtain ⟨-, h⟩ := hsep
    obtain ⟨η, hη, hgap⟩ := h 1 one_pos
    set θ : ℝ := 1 / η + 1 with hθ
    have hθ1 : 1 ≤ θ := by
      have : 0 < 1 / η := by positivity
      linarith
    have hd : 1 ≤ dist θ 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      exact hθ1
    have h1 := hgap θ (Set.mem_univ _) hd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add] at h1
    have hpos : 0 < θ := by linarith
    have hS : θ ^ 2 / (1 + θ ^ 4) ≤ 1 / θ := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [pow_pos hpos 3]
    have hηθ : 1 / θ < η := by
      rw [div_lt_iff₀ hpos]
      have : η * (1 / η) = 1 := by field_simp
      nlinarith
    linarith

/-! ### Figure 22.1(a): pointwise convergence is not enough -/

/-- The centre `cₙ = 1 − 1/(n + 2)` of the dip in Figure 22.1(a). -/
noncomputable def fig1aCenter (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- A criterion as in Hansen's Figure 22.1(a) (p. 763):
`Sₙ(θ) = θ² − 2 max(0, 1 − 2(n + 2)|θ − cₙ|)`, the limit `θ²` with a dip of depth `2` and
width `1/(n + 2)` moving to the right end of `[0, 1]`. -/
noncomputable def fig1aS (n : ℕ) (θ : ℝ) : ℝ :=
  θ ^ 2 - 2 * max 0 (1 - 2 * ((n : ℝ) + 2) * |θ - fig1aCenter n|)

/-- Hansen, Figure 22.1(a) and §22.4 (p. 763): "`Sₙ(θ)` converges to `S(θ)` for each `θ` but the
minimiser `θ̂ₙ` does not converge to `θ₀`". The continuous criteria `fig1aS n` converge pointwise
to `S(θ) = θ²`, which `θ₀ = 0` uniquely minimises on `Θ = [0, 1]`, yet every minimiser of `Sₙ` on
`[0, 1]` converges to `1`. -/
theorem fig_22_1a :
    (∀ n, Continuous (fig1aS n)) ∧ (∀ θ, Tendsto (fun n => fig1aS n θ) atTop (𝓝 (θ ^ 2))) ∧
      IsIdentifiedBy (fun θ : ℝ => θ ^ 2) (Set.Icc 0 1) 0 ∧
      ∀ θh : ℕ → ℝ, (∀ n, θh n ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (fig1aS n) (Set.Icc 0 1) (θh n)) →
        Tendsto θh atTop (𝓝 1) := by
  have hn2 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  refine ⟨fun n => by unfold fig1aS; fun_prop, fun θ => ?_, ⟨⟨le_rfl, zero_le_one⟩,
    fun θ _ hne => by simpa using pow_pos (abs_pos.2 hne) 2⟩, fun θh hθh => ?_⟩
  · -- pointwise: the dip eventually misses `θ`
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 * ((n : ℝ) + 2) * |θ - fig1aCenter n| := by
      by_cases h1 : θ = 1
      · refine Eventually.of_forall fun n => ?_
        rw [h1, fig1aCenter, sub_sub_cancel, abs_of_pos (by positivity)]
        have := hn2 n
        field_simp
        linarith
      · have hd : 0 < |θ - 1| := abs_pos.2 (sub_ne_zero.2 h1)
        obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * |θ - 1|))
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hbig : 3 / 2 ≤ ((n : ℝ) + 2) * |θ - 1| := by
          rw [div_lt_iff₀ (by positivity)] at hN
          nlinarith
        have htri : |θ - 1| - 1 / ((n : ℝ) + 2) ≤ |θ - fig1aCenter n| := by
          have := abs_sub_abs_le_abs_sub (θ - 1) (θ - fig1aCenter n)
          have e : θ - 1 - (θ - fig1aCenter n) = -(1 / ((n : ℝ) + 2)) := by
            simp only [fig1aCenter]
            ring
          have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
          rw [e, abs_neg, abs_of_pos h0] at this
          linarith
        have h2 : 2 * ((n : ℝ) + 2) * (|θ - 1| - 1 / ((n : ℝ) + 2)) =
            2 * (((n : ℝ) + 2) * |θ - 1|) - 2 := by
          have := hn2 n
          field_simp
        nlinarith [hn2 n]
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
    simp only [fig1aS]
    rw [max_eq_left (by linarith)]
    ring
  · -- every minimiser lies in the dip
    have hin : ∀ n, |θh n - fig1aCenter n| < 1 / (2 * ((n : ℝ) + 2)) := by
      intro n
      obtain ⟨hmem, hmin⟩ := hθh n
      have hc : fig1aCenter n ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        have h0 : 0 < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
        constructor <;> simp only [fig1aCenter] <;> linarith
      have hle := isMinOn_iff.1 hmin _ hc
      have hval : fig1aS n (fig1aCenter n) ≤ 1 - 2 := by
        simp only [fig1aS, sub_self, abs_zero, mul_zero, sub_zero]
        rw [max_eq_right zero_le_one]
        have := hc.2
        nlinarith [hc.1]
      by_contra hfar
      push Not at hfar
      have hz : 1 - 2 * ((n : ℝ) + 2) * |θh n - fig1aCenter n| ≤ 0 := by
        rw [div_le_iff₀ (by have := hn2 n; positivity)] at hfar
        linarith
      have : fig1aS n (θh n) = θh n ^ 2 := by
        simp only [fig1aS]
        rw [max_eq_left hz]
        ring
      nlinarith [sq_nonneg (θh n)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hsmall : 2 / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (hn2 n)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have h1 := hin n
    rw [Real.dist_eq]
    have e : θh n - 1 = (θh n - fig1aCenter n) - 1 / ((n : ℝ) + 2) := by
      simp only [fig1aCenter]
      ring
    rw [e]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by have := hn2 n; positivity
    have h2 : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (hn2 n) (by linarith [hn2 n])
    calc |θh n - fig1aCenter n - 1 / ((n : ℝ) + 2)|
        ≤ |θh n - fig1aCenter n| + |1 / ((n : ℝ) + 2)| := abs_sub _ _
      _ < 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by
          rw [abs_of_pos hpos]
          linarith
      _ = 2 / ((n : ℝ) + 2) := by ring
      _ < ε := hsmall

/-! ### Theorems 22.2–22.3 -/

/-- **Theorem 22.2** (uniform law of large numbers; Hansen, p. 764): (1) i.i.d. observations,
(2) `ρ(Y, X, θ)` continuous in `θ ∈ Θ` with probability one, (3) `|ρ| ≤ G` with `E G < ∞`,
(4) `Θ` compact (and `ρ(·; θ)` measurable) give `sup_Θ |Sₙ(θ) − S(θ)| →p 0` (F6
`theorem_22_2`, from the ergodic-stationary `ulln_ae`). -/
theorem theorem_22_2 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ}
    {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ :=
  Econometrics.ExtremumEstimators.theorem_22_2 hW hc hGi hdom hΘ hm

/-- Hansen, p. 764 (after Theorem 22.2): "Assumption 3 is a slight strengthening of the
finite-expectation condition `E|ρ(Y, X, θ)| < ∞`": an integrable envelope gives it. -/
theorem theorem_22_2_envelope {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {W₀ : Ω → E} (hW : Measurable W₀) {ρ : E → T → ℝ} {Θ : Set T} {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W₀ ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w) {θ : T}
    (hθ : θ ∈ Θ) (hm : Measurable fun w => ρ w θ) : Integrable (fun ω => ρ (W₀ ω) θ) P :=
  hGi.mono' (hm.comp hW).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact hdom _ θ hθ)

/-- Hansen, p. 765: "The ULLN extends to time series": for ergodic stationary observations the
conclusion of Theorem 22.2 holds (almost surely, and in probability), and `S` is continuous on
`Θ` (F6 `ulln_ae`, through F5's ergodic theorem). -/
theorem theorem_22_2_ergodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘ : IsCompact Θ) {ρ : E → (Fin p → ℝ) → ℝ} (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ)
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ :=
  let h := Econometrics.ExtremumEstimators.ulln_ae hW hst herg hΘ hm hc hGi hdom
  ⟨h.2.1, h.2.2⟩

/-- **Theorem 22.3** (Hansen, p. 765): under (1) i.i.d. observations, (2) continuity of
`ρ(Y, X, ·)` on `Θ` with probability one, (3) an integrable envelope, (4) compact `Θ` and
(5) `θ₀` the unique minimiser of `S(θ) = E ρ(Y, X, θ)` (with `ρ(·; θ)` measurable), every
m-estimator satisfies `θ̂ →p θ₀` (F6 `theorem_22_3`). -/
theorem theorem_22_3 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ}
    {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.theorem_22_3 hW hc hGi hdom hΘ hm hid.1 hid.2 hθh

/-- Hansen, p. 765, Theorem 22.3 for time series: the same conclusion for ergodic stationary
observations (F6 `mest_consistency_min`). -/
theorem theorem_22_3_ergodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {ρ : E → (Fin p → ℝ) → ℝ} (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  Econometrics.ExtremumEstimators.mest_consistency_min hW hst herg hc hGi hdom hΘ hm hid.1
    hid.2 hθh

open Econometrics.ExtremumEstimators (instP instW instM instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 22.3** (`theorem_22_3`): i.i.d. fair coin tosses `Y ∈ {0, 1}` with
`ρ(Y, θ) = 2(Y − θ)²` on `Θ = [0, 1]` (`S(θ) = (1 − θ)² + θ²`, identified at `θ₀ = 1/2`); a
measurable m-estimator exists and it is consistent. -/
theorem theorem_22_3_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh ∧
      TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, -⟩ := Econometrics.ExtremumEstimators.inst_mest
  have hmin : IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh := by
    rw [Econometrics.ExtremumEstimators.isMEstimatorMin_iff]
    have e : (fun n ω θ => -mObjective (fun w θ => -instM w θ) instW n ω θ) =
        mObjective instM instW := by
      funext n ω θ
      rw [Econometrics.ExtremumEstimators.mObjective_neg, neg_neg]
    rw [e]
    exact hθh
  refine ⟨hP, θh, hm, hmin, theorem_22_3 Econometrics.ExtremumEstimators.inst_randomSample
    (ae_of_all _ fun w => by
      unfold instM
      fun_prop) (G := fun _ => 2) (integrable_const _)
    (fun w θ hθ => by
      rw [abs_neg]
      exact Econometrics.ExtremumEstimators.inst_bound hθ)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun θ _ => measurable_of_countable _)
    ⟨Econometrics.ExtremumEstimators.inst_θ₀_mem, fun θ hθ hne => ?_⟩ hmin⟩
  simp only [integral_neg, Econometrics.ExtremumEstimators.inst_popM, neg_neg]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h =>
    hne (Econometrics.ExtremumEstimators.inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

end Hansen.MEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Covariance matrix estimation for m-estimators (Hansen §22.8)

Hansen, *Econometrics* (2022), §22.8, p. 768.

* (22.5): the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`, `Ω̂ = (1/n) Σ ψ̂ᵢψ̂ᵢ'`,
  `Q̂ = (1/n) Σ ∂²ρᵢ(θ̂)/∂θ∂θ'`, is consistent for `V = Q⁻¹ΩQ⁻¹` (`eq_22_5`, F6; Hansen states no
  conditions, F6 corrections 28).
* "For maximum likelihood estimators the standard covariance matrix estimator is `V̂ = Q̂⁻¹`.
  This choice is not robust to misspecification": the limit `Q⁻¹` equals `V = Q⁻¹ΩQ⁻¹` iff
  `Ω = Q` (`eq_22_5_ml_iff`), i.e. iff the information matrix equality holds.
* In data form for a sample of `n` scores `ψ̂ᵢ`: `omegaHat` is positive semidefinite
  (`omegaHat_posSemidef`); the cluster-robust `omegaCluster` (clusters `c : Fin n → Fin G`) is
  positive semidefinite (`omegaCluster_posSemidef`) and with one observation per cluster equals
  `Ω̂` (`omegaCluster_id`); the Newey–West `omegaNW` with `M = 0` lags equals `Ω̂`
  (`omegaNW_zero`).
* Standard errors `√(V̂ⱼⱼ/n)` (`stdErr`): `stdErr² = V̂ⱼⱼ/n` for positive semidefinite `V̂`
  (`stdErr_sq`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric Matrix
open Econometrics.ExtremumEstimators (mObjective UnifTendstoInProb)
open Econometrics.Asymptotics (PlimMat)
open Miao.StructuralEstimation (gm_sampleJac)

/-- Hansen, (22.5), p. 768: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` with
`Q̂ = (1/n) Σ ∂²ρᵢ(θ̂)/∂θ∂θ'` and `Ω̂ = (1/n) Σ ψᵢ(θ̂)ψᵢ(θ̂)'` is consistent for `V = Q⁻¹ΩQ⁻¹`
when `θ̂ →p θ₀` and both sample averages converge uniformly in probability on a ball around `θ₀`
to limits continuous at `θ₀`
(F6 `eq_22_5`). -/
theorem eq_22_5 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ}
    {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Qf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hQu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2ρ n ω θ i j)
      (fun θ => Qf θ i j) (ball θ₀ r))
    (hQc : ∀ i j, ContinuousAt (fun θ => Qf θ i j) θ₀) (hQ : (Qf θ₀).det ≠ 0)
    {ψ : E → (Fin p → ℝ) → Fin p → ℝ} {Of : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hOu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => ψ x θ i * ψ x θ j) X)
      (fun θ => Of θ i j) (ball θ₀ r))
    (hOc : ∀ i j, ContinuousAt (fun θ => Of θ i j) θ₀) :
    PlimMat P (fun n ω => (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹ *
      (Matrix.of fun i j => mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω (θh n ω)) *
      (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹) ((Qf θ₀)⁻¹ * Of θ₀ * (Qf θ₀)⁻¹) :=
  Econometrics.ExtremumEstimators.eq_22_5 hcons hr hQu hQc hQ hOu hOc

/-- Hansen, §22.8, p. 768: the ML estimator `V̂ = Q̂⁻¹` "is not robust to misspecification": its
limit `Q⁻¹` is the asymptotic variance `V = Q⁻¹ΩQ⁻¹` iff `Ω = Q` (the information matrix
equality of correctly specified ML). -/
theorem eq_22_5_ml_iff {p : ℕ} {Q Om : Matrix (Fin p) (Fin p) ℝ} (hQ : IsUnit Q.det) :
    Q⁻¹ * Om * Q⁻¹ = Q⁻¹ ↔ Om = Q := by
  constructor
  · intro h
    have h1 := congrArg (fun M => Q * M * Q) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ, Matrix.mul_one] at h1
    rwa [Matrix.one_mul] at h1
  · rintro rfl
    rw [Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]

/-- Hansen, §22.8, p. 768: `Ω̂ = (1/n) Σᵢ ψ̂ᵢψ̂ᵢ'` for scores `ψ̂ᵢ`, `i < n`. -/
noncomputable def omegaHat {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (ψh i) (ψh i)

/-- Hansen, §22.8: `Ω̂` is positive semidefinite. -/
theorem omegaHat_posSemidef {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : (omegaHat ψh).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun i _ => ?_) (inv_nonneg.2 n.cast_nonneg)
  simpa using posSemidef_vecMulVec_self_star (ψh i)

/-- Hansen, §22.8, p. 768: the cluster-robust estimator
`Ω̂ = (1/n) Σ_g (Σ_{ℓ∈g} ψ̂_{ℓg})(Σ_{ℓ∈g} ψ̂_{ℓg})'`, observation `i` in cluster `c i`. -/
noncomputable def omegaCluster {n p G : ℕ} (c : Fin n → Fin G) (ψh : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ g, vecMulVec (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)
    (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)

/-- Hansen, §22.8: the cluster-robust `Ω̂` is positive semidefinite. -/
theorem omegaCluster_posSemidef {n p G : ℕ} (c : Fin n → Fin G) (ψh : Fin n → Fin p → ℝ) :
    (omegaCluster c ψh).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun g _ => ?_) (inv_nonneg.2 n.cast_nonneg)
  simpa using posSemidef_vecMulVec_self_star
    (∑ i ∈ Finset.univ.filter (fun i => c i = g), ψh i)

/-- Hansen, §22.8: with every observation its own cluster the cluster-robust `Ω̂` is the
i.i.d. `Ω̂`. -/
theorem omegaCluster_id {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : omegaCluster id ψh = omegaHat ψh := by
  unfold omegaCluster omegaHat
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : Finset.univ.filter (fun i : Fin n => id i = g) = {g} := by
    ext i
    simp
  rw [h, Finset.sum_singleton]

/-- Hansen, §22.8, p. 768: the Newey–West estimator
`Ω̂ = Σ_{ℓ=−M}^{M} (1 − |ℓ|/(M + 1)) (1/n) Σ_{1≤t−ℓ≤n} ψ̂_{t−ℓ}ψ̂_t'` (`t ≤ n` implicitly), with
the pairs `(s, t) = (t − ℓ, t)` of observations. -/
noncomputable def omegaNW {n p : ℕ} (M : ℕ) (ψh : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) M, (1 - (|ℓ| : ℝ) / ((M : ℝ) + 1)) •
    ((n : ℝ)⁻¹ • ∑ t : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => (s : ℤ) = t - ℓ),
      vecMulVec (ψh s) (ψh t))

/-- Hansen, §22.8: with no lags (`M = 0`) the Newey–West estimator is the i.i.d. `Ω̂` ("for
time-series data the estimator `Ω̂` is unaltered if the scores are serially uncorrelated"). -/
theorem omegaNW_zero {n p : ℕ} (ψh : Fin n → Fin p → ℝ) : omegaNW 0 ψh = omegaHat ψh := by
  unfold omegaNW omegaHat
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, abs_zero,
    Int.cast_zero, zero_div, sub_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : Finset.univ.filter (fun s : Fin n => (s : ℤ) = t) = {t} := by
    ext s
    simp [Fin.ext_iff]
  rw [h, Finset.sum_singleton]

/-- Hansen, §22.8, p. 768: the standard error of the `j`-th estimate, `√(V̂ⱼⱼ/n)`. -/
noncomputable def stdErr {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (j : Fin p) : ℝ :=
  Real.sqrt (V j j / n)

/-- Hansen, §22.8: for positive semidefinite `V̂` (e.g. the sandwich with symmetric `Q̂`), the
squared standard error is `V̂ⱼⱼ/n`. -/
theorem stdErr_sq {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) (n : ℕ)
    (j : Fin p) : stdErr V n j ^ 2 = V j j / n :=
  Real.sq_sqrt (div_nonneg (hV.diag_nonneg) n.cast_nonneg)

end Hansen.MEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 22.1–22.4 (Hansen, p. 771)

Hansen, *Econometrics* (2022), §22.10, p. 771. The model is `Y = X'θ + e` and the m-estimator
has `ρ(Y, X, θ) = g(Y − X'θ)`. F6 proves the score and Hessian computations
(`Econometrics.ExtremumEstimators.exercise_22_*`); they are restated here, and the following are
new.

* `exercise_22_1_a` (Exercise 22.1(a), not formalised in F6): if `e` is independent of `X` and
  has density `f`, then `f(y − x'θ)` is the conditional density of `Y` given `X = x` (F6's
  `IsCondDensity`, with respect to Lebesgue measure).
* Exercise 22.1(c): `exercise_22_1_hessian` (`∂ψᵢ/∂θⱼ = xᵢxⱼ(f'² − f''f)/f²(e)`),
  `exercise_22_1_info` (`E[−(log f)''(e)] = E[(f'/f)²(e)] = I_f`, integrating `f''` to zero),
  `exercise_22_1_expect` (expectations under the density `f`) and `exercise_22_1_c`:
  `Q = Ω = I_f E[XX']`, so `V = Q⁻¹ΩQ⁻¹ = (E[XX'] I_f)⁻¹`.
* Exercise 22.2(b): `exercise_22_2_popJac`, `exercise_22_2_covMat` identify Theorem 22.4's
  `Q = E[XX'g''(e)]` and `Ω = E[XX'g'(e)²]` for `ρ = g(Y − X'θ)`.
* Exercise 22.3(c): `V = (1/9)(E[XX'e²])⁻¹E[XX'e⁶](E[XX'e²])⁻¹` (`exercise_22_3_V`, from
  `sandwich_smul`).
-/

namespace Hansen.MEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal
open Econometrics.ExtremumEstimators (hansenLin hansenLin_apply IsCondDensity)
open Miao.StructuralEstimation (gm_popJac gm_covMat gm_jacobian)

/-! ### Exercise 22.1 -/

/-- Hansen, Exercise 22.1(a), p. 771: in `Y = X'θ + e` with `e` independent of `X` and `e` having
density `f` (with respect to Lebesgue measure), the conditional density of `Y` given `X = x` is
`f(y − x'θ)`: `E g(Y, X) = ∫∫ f(y − x'θ) g(y, x) dy dP_X(x)` for every measurable `g ≥ 0`. -/
theorem exercise_22_1_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hX : Measurable X) (he : Measurable e)
    (hind : IndepFun X e P) {f : ℝ → ℝ}
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) (hf : Measurable f)
    (θ : Fin p → ℝ) :
    IsCondDensity P (fun ω => (X ω ⬝ᵥ θ + e ω, X ω)) (P.map X) volume
      (fun w => f (w.1 - w.2 ⬝ᵥ θ)) := by
  intro g hg
  have hT : Measurable fun z : (Fin p → ℝ) × ℝ => (z.1 ⬝ᵥ θ + z.2, z.1) :=
    Continuous.measurable (by fun_prop)
  have hφ : Measurable fun z : (Fin p → ℝ) × ℝ => g (z.1 ⬝ᵥ θ + z.2, z.1) := hg.comp hT
  have h1 : ∫⁻ ω, g (X ω ⬝ᵥ θ + e ω, X ω) ∂P =
      ∫⁻ z, g (z.1 ⬝ᵥ θ + z.2, z.1) ∂(P.map fun ω => (X ω, e ω)) := by
    rw [lintegral_map hφ (hX.prodMk he)]
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable he.aemeasurable).1 hind,
    lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hfm : Measurable fun u => ENNReal.ofReal (f u) := ENNReal.measurable_ofReal.comp hf
  have hgx : Measurable fun y => g (x ⬝ᵥ θ + y, x) :=
    hg.comp (Continuous.measurable (by fun_prop))
  change ∫⁻ y, g (x ⬝ᵥ θ + y, x) ∂(P.map e) = _
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ hfm hgx]
  have h2 := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => ENNReal.ofReal (f (y - x ⬝ᵥ θ)) * g (y, x)) (x ⬝ᵥ θ)
  simp only [add_sub_cancel_left] at h2
  rw [← h2]
  rfl

/-- Hansen, Exercise 22.1(b), p. 771: `ρ(Y, X, θ) = −log f(Y − X'θ)` (the negative log of the
conditional density of part (a)) and `ψ(Y, X, θ) = X f'(e)/f(e)` (F6 `exercise_22_1`). -/
theorem exercise_22_1_b {p : ℕ} {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => -Real.log (f (y - x ⬝ᵥ θ)))
      ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ∀ i, ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single i 1) =
        x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) :=
  Econometrics.ExtremumEstimators.exercise_22_1 hf hpos y x θ

/-- Hansen, Exercise 22.1(c), p. 771, the Hessian: with `f` twice differentiable, the score
coordinate `ψᵢ = xᵢ f'(e)/f(e)` has derivative in direction `eⱼ` equal to
`xᵢxⱼ (f'(e)² − f''(e)f(e))/f(e)² = −xᵢxⱼ (log f)''(e)` (F6 `exercise_22_2_b` with
`g = −log f`). -/
theorem exercise_22_1_hessian {p : ℕ} {f f' f'' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ)
    (i j : Fin p) :
    HasFDerivAt (fun θ => x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)))
      ((x i * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
        f (y - x ⬝ᵥ θ) ^ 2)) • hansenLin x) θ ∧
      ((x i * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
        f (y - x ⬝ᵥ θ) ^ 2)) • hansenLin x) (Pi.single j 1) =
        x i * x j * ((f' (y - x ⬝ᵥ θ) ^ 2 - f'' (y - x ⬝ᵥ θ) * f (y - x ⬝ᵥ θ)) /
          f (y - x ⬝ᵥ θ) ^ 2) := by
  have hg : ∀ u, HasDerivAt (fun u => -(f' u / f u)) ((f' u ^ 2 - f'' u * f u) / f u ^ 2) u := by
    intro u
    have h := ((hf' u).div (hf u) (hpos u).ne').neg
    convert h using 1
    ring
  obtain ⟨h1, h2, -⟩ := Econometrics.ExtremumEstimators.exercise_22_2_b hg y x θ i j
  refine ⟨h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => by simp), h2⟩

/-- Hansen, Exercise 22.1(c): the information identity for the error density,
`∫ (f'² − f''f)/f² · f = ∫ (f'/f)² f`, i.e. `E[−(log f)''(e)] = I_f = E[(f'(e)/f(e))²]`,
because `∫ f'' = 0` when `f'` and `f''` are integrable. -/
theorem exercise_22_1_info {f f' f'' : ℝ → ℝ} (hf' : ∀ u, HasDerivAt f' (f'' u) u)
    (hpos : ∀ u, 0 < f u) (hi1 : Integrable f') (hi2 : Integrable f'')
    (hI : Integrable fun u => f' u ^ 2 / f u) :
    ∫ u, (f' u ^ 2 - f'' u * f u) / f u ^ 2 * f u = ∫ u, (f' u / f u) ^ 2 * f u := by
  have e1 : (fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2 * f u) =
      fun u => f' u ^ 2 / f u - f'' u := by
    funext u
    have := (hpos u).ne'
    field_simp
  have e2 : (fun u => (f' u / f u) ^ 2 * f u) = fun u => f' u ^ 2 / f u := by
    funext u
    have := (hpos u).ne'
    field_simp
  rw [e1, e2, integral_sub hI hi2, integral_eq_zero_of_hasDerivAt_of_integrable hf' hi2 hi1,
    sub_zero]

/-- Hansen, Exercise 22.1(c): expectations of functions of `e` under its density `f`,
`E h(e) = ∫ h(u) f(u) du`. -/
theorem exercise_22_1_expect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → ℝ}
    (he : Measurable e) {f : ℝ → ℝ} (hf : Measurable f) (hpos : ∀ u, 0 ≤ f u)
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) {h : ℝ → ℝ}
    (hh : Measurable h) : ∫ ω, h (e ω) ∂P = ∫ u, h u * f u := by
  rw [← integral_map he.aemeasurable hh.aestronglyMeasurable, hlaw,
    integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (f u))
      (ENNReal.measurable_ofReal.comp hf)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ENNReal.toReal_ofReal (hpos u), smul_eq_mul, mul_comm]

/-- Hansen, Exercise 22.1(c), p. 771: with `e` independent of `X` and density `f`,
`Q = E[XX'(f'² − f''f)/f²(e)] = I_f E[XX']` and `Ω = E[XX'(f'/f)(e)²] = I_f E[XX']`, so `Q = Ω`
and, when `I_f E[XX']` is invertible, `V = Q⁻¹ΩQ⁻¹ = (E[XX'] I_f)⁻¹` (Theorem 22.4's ML case). -/
theorem exercise_22_1_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hind : IndepFun X e P) (hX : Measurable X)
    (he : Measurable e) {f f' f'' : ℝ → ℝ} (hfm : Measurable f) (hf'm : Measurable f')
    (hf''m : Measurable f'') (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hpos : ∀ u, 0 < f u)
    (hi1 : Integrable f') (hi2 : Integrable f'') (hI : Integrable fun u => f' u ^ 2 / f u)
    (hlaw : P.map e = volume.withDensity fun u => ENNReal.ofReal (f u)) :
    let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂P
    let If : ℝ := ∫ u, (f' u / f u) ^ 2 * f u
    let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j =>
      ∫ ω, X ω i * X ω j * ((f' (e ω) ^ 2 - f'' (e ω) * f (e ω)) / f (e ω) ^ 2) ∂P
    let Om : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j =>
      ∫ ω, X ω i * X ω j * (f' (e ω) / f (e ω)) ^ 2 ∂P
    Q = If • A ∧ Om = If • A ∧ (IsUnit (If • A).det → Q⁻¹ * Om * Q⁻¹ = (If • A)⁻¹) := by
  intro A If Q Om
  have hk : Measurable fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2 := by fun_prop
  have hr : Measurable fun u => f' u / f u := by fun_prop
  have hEk : ∫ ω, (f' (e ω) ^ 2 - f'' (e ω) * f (e ω)) / f (e ω) ^ 2 ∂P = If :=
    (exercise_22_1_expect he hfm (fun u => (hpos u).le) hlaw hk).trans
      (exercise_22_1_info hf' hpos hi1 hi2 hI)
  have hEr : ∫ ω, (f' (e ω) / f (e ω)) ^ 2 ∂P = If :=
    exercise_22_1_expect he hfm (fun u => (hpos u).le) hlaw (hr.pow_const 2)
  have hQ : Q = If • A := by
    ext i j
    have hm : Measurable fun x : Fin p → ℝ => x i * x j := by fun_prop
    have hc := hind.comp (φ := fun x : Fin p → ℝ => x i * x j)
      (ψ := fun u => (f' u ^ 2 - f'' u * f u) / f u ^ 2) hm hk
    have h := hc.integral_fun_mul_eq_mul_integral (hm.comp hX).aestronglyMeasurable
      (hk.comp he).aestronglyMeasurable
    simp only [Function.comp_def] at h
    simp only [Q, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h, hEk, mul_comm]
  have hO : Om = If • A := by
    ext i j
    have h := Econometrics.ExtremumEstimators.exercise_22_1_omega hind hX he hr i j
    simp only [Om, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h, hEr, mul_comm]
  refine ⟨hQ, hO, fun hdet => ?_⟩
  rw [hQ, hO]
  exact (theorem_22_4_ml hdet rfl).1

/-! ### Exercise 22.2 -/

/-- Hansen, Exercise 22.2(a), p. 771: `ρ(Y, X, θ) = g(Y − X'θ)` and `ψ(Y, X, θ) = −X g'(Y − X'θ)`
(F6 `exercise_22_2_a`). -/
theorem exercise_22_2_a {p : ℕ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => g (y - x ⬝ᵥ θ)) (-g' (y - x ⬝ᵥ θ) • hansenLin x) θ ∧
      ∀ i, (-g' (y - x ⬝ᵥ θ) • hansenLin x) (Pi.single i 1) = -x i * g' (y - x ⬝ᵥ θ) :=
  Econometrics.ExtremumEstimators.exercise_22_2_a hg y x θ

/-- Hansen, Exercise 22.2(b), p. 771: the Hessian entries `XᵢXⱼ g''(e)` and the outer product of
the scores `XᵢXⱼ g'(e)²` (F6 `exercise_22_2_b`); with Theorem 22.4,
`V = (E[XX'g''(e)])⁻¹ E[XX'g'(e)²] (E[XX'g''(e)])⁻¹`. -/
theorem exercise_22_2_b {p : ℕ} {g' g'' : ℝ → ℝ} (hg' : ∀ u, HasDerivAt g' (g'' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) (i j : Fin p) :
    HasFDerivAt (fun θ => -x i * g' (y - x ⬝ᵥ θ)) ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single j 1) =
        x i * x j * g'' (y - x ⬝ᵥ θ) ∧
      (-x i * g' (y - x ⬝ᵥ θ)) * (-x j * g' (y - x ⬝ᵥ θ)) =
        x i * x j * g' (y - x ⬝ᵥ θ) ^ 2 :=
  Econometrics.ExtremumEstimators.exercise_22_2_b hg' y x θ i j

/-- Hansen, Exercise 22.2(b): Theorem 22.4's `Q` (`gm_popJac` of the Hessian rows of
`ρ = g(Y − X'θ)`, observations `W = (Y, X)`) is `E[XX'g''(Y − X'θ)]`. -/
theorem exercise_22_2_popJac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {W : ℕ → Ω → ℝ × (Fin p → ℝ)} (g'' : ℝ → ℝ) (θ : Fin p → ℝ) :
    gm_popJac P W (fun w θ i => (w.2 i * g'' (w.1 - w.2 ⬝ᵥ θ)) • hansenLin w.2) θ =
      Matrix.of fun i j => ∫ ω, (W 0 ω).2 i * (W 0 ω).2 j *
        g'' ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ θ) ∂P := by
  ext i j
  simp only [gm_popJac, gm_jacobian, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, hansenLin_apply, dotProduct_single, mul_one,
    smul_eq_mul]
  ring

/-- Hansen, Exercise 22.2(b): Theorem 22.4's `Ω` (`gm_covMat` of the score `ψ = −X g'(e)`) is
`E[XX'g'(Y − X'θ)²]`. -/
theorem exercise_22_2_covMat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {W : ℕ → Ω → ℝ × (Fin p → ℝ)} (g' : ℝ → ℝ) (θ : Fin p → ℝ) :
    gm_covMat P W (fun w i => -w.2 i * g' (w.1 - w.2 ⬝ᵥ θ)) =
      Matrix.of fun i j => ∫ ω, (W 0 ω).2 i * (W 0 ω).2 j *
        g' ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ θ) ^ 2 ∂P := by
  ext i j
  simp only [gm_covMat, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  ring

/-- Hansen, Exercises 22.2–22.4 (the implicit condition; F6 `exercise_22_2_center`): if the true
`θ₀` is an interior minimiser of `S(θ) = E g(Y − X'θ)`, then `E[X g'(Y − X'θ₀)] = 0`. -/
theorem exercise_22_2_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Y : Ω → ℝ} {X : Ω → Fin p → ℝ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => g (Y ω - X ω ⬝ᵥ θ)) P)
    (hDm : AEStronglyMeasurable (fun ω => -g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) P)
    {b : Ω → ℝ} (hbi : Integrable b P)
    (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖-g' (Y ω - X ω ⬝ᵥ θ) • hansenLin (X ω)‖ ≤ b ω)
    (hmin : ∀ θ ∈ ball θ₀ r, ∫ ω, g (Y ω - X ω ⬝ᵥ θ₀) ∂P ≤ ∫ ω, g (Y ω - X ω ⬝ᵥ θ) ∂P)
    (i : Fin p) : ∫ ω, X ω i * g' (Y ω - X ω ⬝ᵥ θ₀) ∂P = 0 :=
  Econometrics.ExtremumEstimators.exercise_22_2_center hg hr hρi hDm hbi hb hmin i

/-! ### Exercises 22.3–22.4 -/

/-- Hansen, Exercise 22.3 (a)–(b), p. 771 (F6 `exercise_22_3`): `g(u) = u⁴/4` is infinitely
differentiable (so continuous, differentiable and twice differentiable), `g' = u³`, `g'' = 3u²`,
so `ψ = −Xe³`, the Hessian is `3XX'e²` and `ψψ' = XX'e⁶`. -/
theorem exercise_22_3 :
    ContDiff ℝ ⊤ (fun u : ℝ => u ^ 4 / 4) ∧ (∀ u : ℝ, HasDerivAt (fun u => u ^ 4 / 4) (u ^ 3) u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => u ^ 3) (3 * u ^ 2) u) ∧
      ∀ xi xj e : ℝ, (-xi * e ^ 3) * (-xj * e ^ 3) = xi * xj * e ^ 6 :=
  Econometrics.ExtremumEstimators.exercise_22_3

/-- The sandwich is invariant to rescaling the bread: `(cA)⁻¹ B (cA)⁻¹ = c⁻²A⁻¹BA⁻¹`. -/
theorem sandwich_smul {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) {c : ℝ}
    (hc : c ≠ 0) : (c • A)⁻¹ * B * (c • A)⁻¹ = (c ^ 2)⁻¹ • (A⁻¹ * B * A⁻¹) := by
  have h : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hA, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  rw [h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [sq, mul_inv]

/-- Hansen, Exercise 22.3 (c), p. 771: with `Q = 3E[XX'e²]` and `Ω = E[XX'e⁶]`,
`V = Q⁻¹ΩQ⁻¹ = (1/9)(E[XX'e²])⁻¹E[XX'e⁶](E[XX'e²])⁻¹` (when the true `θ` is the pseudo-true
value; see `exercise_22_3_counterexample`). -/
theorem exercise_22_3_V {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) :
    ((3 : ℝ) • A)⁻¹ * B * ((3 : ℝ) • A)⁻¹ = (1 / 9 : ℝ) • (A⁻¹ * B * A⁻¹) := by
  rw [sandwich_smul A B hA (by norm_num)]
  norm_num

/-- Hansen, Exercise 22.3 (the implicit centring fails; F6 `exercise_22_3_counterexample`):
with `X = 1` and `e ∈ {2, −1}` with probabilities `1/3, 2/3` (`E e = 0`, `E e³ = 2`),
`S(θ) = E(e − θ)⁴/4` has `S'(0) = −2`: the true `θ₀ = 0` does not minimise `S`. -/
theorem exercise_22_3_counterexample :
    (1 / 3 : ℝ) * 2 + 2 / 3 * (-1) = 0 ∧
    HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) (-2) 0 ∧
    ¬ IsLocalMin (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) 0 :=
  Econometrics.ExtremumEstimators.exercise_22_3_counterexample

/-- Hansen, Exercise 22.4 (a)–(c), p. 771 (F6 `exercise_22_4`): `g(u) = 1 − cos u` is infinitely
differentiable, `g' = sin`, `g'' = cos`: `ψ = −X sin e`, `Q = E[XX' cos e]`,
`Ω = E[XX' sin² e]`. -/
theorem exercise_22_4 :
    ContDiff ℝ ⊤ (fun u : ℝ => 1 - Real.cos u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => 1 - Real.cos u) (Real.sin u) u) ∧
      (∀ u : ℝ, HasDerivAt Real.sin (Real.cos u) u) ∧
      ∀ xi xj e : ℝ, (-xi * Real.sin e) * (-xj * Real.sin e) = xi * xj * Real.sin e ^ 2 :=
  Econometrics.ExtremumEstimators.exercise_22_4

/-- Hansen, Exercise 22.4 (identification fails; F6 `exercise_22_4_periodic`): `ρ` is
`2π`-periodic along a coordinate on which `X = 1`. -/
theorem exercise_22_4_periodic {p : ℕ} (y : ℝ) {x : Fin p → ℝ} {i : Fin p} (hxi : x i = 1)
    (θ : Fin p → ℝ) :
    1 - Real.cos (y - x ⬝ᵥ (θ + (2 * Real.pi) • Pi.single i 1)) = 1 - Real.cos (y - x ⬝ᵥ θ) :=
  Econometrics.ExtremumEstimators.exercise_22_4_periodic y hxi θ

end Hansen.MEstimators

set_option linter.style.longLine false
#print axioms Hansen.MEstimators.eq_22_S
#print axioms Hansen.MEstimators.example_ols
#print axioms Hansen.MEstimators.example_ols_V
#print axioms Hansen.MEstimators.example_nlls
#print axioms Hansen.MEstimators.checkFn
#print axioms Hansen.MEstimators.example_quantile_max
#print axioms Hansen.MEstimators.example_quantile_nonneg
#print axioms Hansen.MEstimators.example_quantile_convex
#print axioms Hansen.MEstimators.example_lad
#print axioms Hansen.MEstimators.example_ml_identified
#print axioms Hansen.MEstimators.probitRho
#print axioms Hansen.MEstimators.example_probit_model
#print axioms Hansen.MEstimators.example_probit_rho
#print axioms Hansen.MEstimators.example_probit_convex
#print axioms Hansen.MEstimators.example_probit_score
#print axioms Hansen.MEstimators.IsIdentifiedBy
#print axioms Hansen.MEstimators.isIdentifiedBy_iff
#print axioms Hansen.MEstimators.isIdentifiedBy_sq
#print axioms Hansen.MEstimators.identified_wellSeparated
#print axioms Hansen.MEstimators.marriageIndex
#print axioms Hansen.MEstimators.marriage_index_ge
#print axioms Hansen.MEstimators.marriage_tail
#print axioms Hansen.MEstimators.marriage_printed_near_one
#print axioms Hansen.MEstimators.marriage_corrected_index
#print axioms Hansen.MEstimators.marriage_corrected_lt
#print axioms Hansen.MEstimators.marriage_index_strictMonoOn
#print axioms Hansen.MEstimators.marriage_index_strictAntiOn
#print axioms Hansen.MEstimators.marriage_prob_strictAntiOn
#print axioms Hansen.MEstimators.marriage_not_increasing
#print axioms Hansen.MEstimators.def_22_1
#print axioms Hansen.MEstimators.theorem_22_1_step1
#print axioms Hansen.MEstimators.theorem_22_1
#print axioms Hansen.MEstimators.theorem_22_1_cond2_iff
#print axioms Hansen.MEstimators.wellSeparated_iff_seq
#print axioms Hansen.MEstimators.identified_not_wellSeparated
#print axioms Hansen.MEstimators.fig1aCenter
#print axioms Hansen.MEstimators.fig1aS
#print axioms Hansen.MEstimators.fig_22_1a
#print axioms Hansen.MEstimators.theorem_22_2
#print axioms Hansen.MEstimators.theorem_22_2_envelope
#print axioms Hansen.MEstimators.theorem_22_2_ergodic
#print axioms Hansen.MEstimators.theorem_22_3
#print axioms Hansen.MEstimators.theorem_22_3_ergodic
#print axioms Hansen.MEstimators.theorem_22_3_instance
#print axioms Hansen.MEstimators.eq_22_psi_n
#print axioms Hansen.MEstimators.eq_22_foc
#print axioms Hansen.MEstimators.eq_22_2
#print axioms Hansen.MEstimators.eq_22_3
#print axioms Hansen.MEstimators.theorem_22_4
#print axioms Hansen.MEstimators.theorem_22_4_instance
#print axioms Hansen.MEstimators.theorem_22_4_lipschitz
#print axioms Hansen.MEstimators.theorem_22_4_ml
#print axioms Hansen.MEstimators.ml_information_equality
#print axioms Hansen.MEstimators.footnote_3
#print axioms Hansen.MEstimators.footnote_3_single_false
#print axioms Hansen.MEstimators.theorem_22_4_decomp
#print axioms Hansen.MEstimators.IsAsympEquicontinuousAt
#print axioms Hansen.MEstimators.theorem_22_4_rn
#print axioms Hansen.MEstimators.isAsympEquicontinuousAt_location
#print axioms Hansen.MEstimators.eq_22_5
#print axioms Hansen.MEstimators.eq_22_5_ml_iff
#print axioms Hansen.MEstimators.omegaHat
#print axioms Hansen.MEstimators.omegaHat_posSemidef
#print axioms Hansen.MEstimators.omegaCluster
#print axioms Hansen.MEstimators.omegaCluster_posSemidef
#print axioms Hansen.MEstimators.omegaCluster_id
#print axioms Hansen.MEstimators.omegaNW
#print axioms Hansen.MEstimators.omegaNW_zero
#print axioms Hansen.MEstimators.stdErr
#print axioms Hansen.MEstimators.stdErr_sq
#print axioms Hansen.MEstimators.exercise_22_1_a
#print axioms Hansen.MEstimators.exercise_22_1_b
#print axioms Hansen.MEstimators.exercise_22_1_hessian
#print axioms Hansen.MEstimators.exercise_22_1_info
#print axioms Hansen.MEstimators.exercise_22_1_expect
#print axioms Hansen.MEstimators.exercise_22_1_c
#print axioms Hansen.MEstimators.exercise_22_2_a
#print axioms Hansen.MEstimators.exercise_22_2_b
#print axioms Hansen.MEstimators.exercise_22_2_popJac
#print axioms Hansen.MEstimators.exercise_22_2_covMat
#print axioms Hansen.MEstimators.exercise_22_2_center
#print axioms Hansen.MEstimators.exercise_22_3
#print axioms Hansen.MEstimators.sandwich_smul
#print axioms Hansen.MEstimators.exercise_22_3_V
#print axioms Hansen.MEstimators.exercise_22_3_counterexample
#print axioms Hansen.MEstimators.exercise_22_4
#print axioms Hansen.MEstimators.exercise_22_4_periodic
