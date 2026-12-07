/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Likelihood
import EMFSamplingDistributions.GaussianConditioning

/-!
# IV probit (Hansen, §25.12, p. 823, and Exercise 25.13)

The latent model `Y₁* = X'β₁ + Y₂β₂ + e₁`, `Y₂ = X'γ₁ + Z'γ₂ + e₂`, `Y₁ = 1{Y₁* > 0}` with
`(e₁, e₂) | (X, Z)` bivariate normal, `var(e₁) = 1`, `cov(e₁, e₂) = σ₁₂`, `var(e₂) = σ₂²`.
The regressors and instruments are held fixed (the conditioning on `(X, Z)`).

* `ivp_decomp` (Exercise 25.13(b)): `e₁ = ρe₂ + ε` with `ρ = σ₁₂/σ₂²`, `ε` independent of `e₂`
  and of `Y₂`, `ε ~ N(0, σ_ε²)`, `σ_ε² = 1 − σ₁₂²/σ₂²` (F3 `gc_biv_indep`, `gc_biv_resid_law`).
* `eq_25_16` (Exercise 25.13(a)): `Y₁* = μ(θ) + ε`,
  `μ(θ) = X'β₁ + Y₂β₂ + ρ(Y₂ − X'γ₁ − Z'γ₂)` (the text prints `Xβ₁` for `X'β₁`).
* `ivp_condDistrib` (Exercise 25.13(c)): the conditional distribution of `Y₁*` given `Y₂` is
  `N(μ(θ), σ_ε²)`; `ivp_gauss_pos`, `ivp_prob`: `P[Y₁ = 1 | Y₂] = Φ(μ(θ)/σ_ε)`.
* `ivp_density`, `ivp_loglik`: the joint density `Φ(μ/σ_ε)^{Y₁}(1 − Φ(μ/σ_ε))^{1−Y₁}
  σ₂⁻¹φ((Y₂ − X'γ₁ − Z'γ₂)/σ₂)` and the log likelihood `ℓₙ(θ)`.
* Identification. The text lists `σ_ε²` as a free parameter in
  `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)`. With `σ_ε²` free, `θ` is not identified:
  `ivp_not_identified` (scaling `(β₁, β₂, ρ, σ_ε)` by `c > 0` leaves the likelihood unchanged).
  With `var(e₁) = 1`, `σ₁₂ = ρσ₂²` and `σ_ε² = 1 − ρ²σ₂²` is not free, and then
  `ivp_identified`: the index `μ/σ_ε` (for all `(X, Y₂, Z)`) determines `(β₁, β₂, ρ)` when
  `γ₂ ≠ 0`; `ivp_sigma_eps` relates the two parametrisations.
-/

namespace Hansen.BinaryChoice

open MeasureTheory ProbabilityTheory Filter Topology Set
open Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §25.12**, p. 823 (Exercise 25.13(b)): for jointly normal mean-zero `(e₁, e₂)` with
`var(e₁) = 1` and `var(e₂) = σ₂² ≠ 0`, the regression of `e₁` on `e₂` is `e₁ = ρe₂ + ε` with
`ρ = σ₁₂/σ₂²`, `ε` independent of `e₂` and of `Y₂ = a + e₂` (for any value `a = X'γ₁ + Z'γ₂`),
and `ε ~ N(0, σ_ε²)` with `σ_ε² = 1 − σ₁₂²/σ₂²`. -/
theorem ivp_decomp {P : Measure Ω} {e₁ e₂ : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (a : ℝ) :
    (∀ ω, e₁ ω = cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω +
      (e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)) ∧
    IndepFun e₂ (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    IndepFun (fun ω => a + e₂ ω) (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    HasLaw (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)
      (gaussianReal 0 (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal) P := by
  have hi := gc_biv_indep hJ hv
  have hl := gc_biv_resid_law hJ hv
  refine ⟨fun ω => by ring, hi, ?_, ?_⟩
  · exact hi.comp (measurable_const_add a) measurable_id
  · rw [hm₁, hm₂, hv₁, mul_zero, sub_zero, covariance_comm e₂ e₁] at hl
    exact hl

/-- The IV probit index `μ(θ) = X'β₁ + Y₂β₂ + ρ(Y₂ − X'γ₁ − Z'γ₂)`. -/
noncomputable def ivMu {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (y₂ : ℝ) (z : Fin kz → ℝ) : ℝ :=
  x ⬝ᵥ β₁ + y₂ * β₂ + ρ * (y₂ - x ⬝ᵥ γ₁ - z ⬝ᵥ γ₂)

/-- **Hansen, (25.16)**, p. 823 (Exercise 25.13(a)): if `Y₁* = X'β₁ + Y₂β₂ + e₁`,
`Y₂ = X'γ₁ + Z'γ₂ + e₂` and `e₁ = ρe₂ + ε`, then `Y₁* = μ(θ) + ε`. -/
theorem eq_25_16 {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ : ℝ) (γ₁ : Fin kx → ℝ) (γ₂ : Fin kz → ℝ)
    (x : Fin kx → ℝ) (z : Fin kz → ℝ) {y₁s y₂ e₁ e₂ ε : ℝ}
    (h₁ : y₁s = x ⬝ᵥ β₁ + y₂ * β₂ + e₁) (h₂ : y₂ = x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂)
    (he : e₁ = ρ * e₂ + ε) : y₁s = ivMu β₁ β₂ ρ γ₁ γ₂ x y₂ z + ε := by
  unfold ivMu
  rw [h₁, he]
  have : e₂ = y₂ - x ⬝ᵥ γ₁ - z ⬝ᵥ γ₂ := by linarith
  rw [this]
  ring

/-- **Hansen, §25.12**, p. 823 (Exercise 25.13(c)): with the regressors `x` and instruments `z`
fixed, `Y₂ = x'γ₁ + z'γ₂ + e₂` and `Y₁* = x'β₁ + Y₂β₂ + e₁`, the conditional distribution of
`Y₁*` given `Y₂ = y` is `N(μ(θ), σ_ε²)` for almost every `y`, with `ρ = σ₁₂/σ₂²` and
`σ_ε² = 1 − σ₁₂²/σ₂²` (F3 `gc_condDistrib_add`). -/
theorem ivp_condDistrib {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (β₁ : Fin kx → ℝ) (β₂ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y =
      gaussianReal (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z)
        (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal := by
  set ρ := cov[e₁, e₂; P] / Var[e₂; P]
  set Y₂ : Ω → ℝ := fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω with hY₂
  set ε : Ω → ℝ := fun ω => e₁ ω - ρ * e₂ ω with hε
  obtain ⟨-, -, hind, hlaw⟩ := ivp_decomp hJ hv hm₁ hm₂ hv₁ (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂)
  have hY₂m : Measurable Y₂ := measurable_const.add hm₂'
  have hεm : Measurable ε := hm₁'.sub (measurable_const.mul hm₂')
  have key := gc_condDistrib_add hY₂m hεm hind (f := fun y => ivMu β₁ β₂ ρ γ₁ γ₂ x y z)
    (by unfold ivMu; fun_prop)
  have e : (fun ω => ε ω + ivMu β₁ β₂ ρ γ₁ γ₂ x (Y₂ ω) z) =
      fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω := by
    funext ω
    simp only [hε, hY₂, ivMu]
    ring
  rw [e] at key
  filter_upwards [key] with y hy
  rw [hy, hlaw.map_eq, gaussianReal_map_add_const, zero_add]

/-- `P[N(m, s²) > 0] = Φ(m/s)` for `s > 0`. -/
theorem ivp_gauss_pos (m : ℝ) {s : ℝ} (hs : 0 < s) {v : NNReal} (hv : (v : ℝ) = s ^ 2) :
    (gaussianReal m v).real (Set.Ioi 0) = normCDF (m / s) := by
  have hmap : gaussianReal m v = ((gaussianReal 0 1).map (s * ·)).map (· + m) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    exact NNReal.eq (by simp [hv])
  rw [hmap, map_measureReal_apply (measurable_add_const m) measurableSet_Ioi,
    map_measureReal_apply (measurable_const_mul s)
    (measurableSet_Ioi.preimage (measurable_add_const m))]
  have hset : (fun x => s * x) ⁻¹' ((fun x => x + m) ⁻¹' Set.Ioi 0) =
      (Set.Iic (-(m / s)))ᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Iic, not_le]
    rw [neg_lt_iff_pos_add]
    have e : t + m / s = (s * t + m) / s := by field_simp
    rw [e, div_pos_iff_of_pos_right hs]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, ← normCDF, ncdf_neg]
  ring

/-- **Hansen, §25.12**, p. 823: `P[Y₁ = 1 | Y₂] = P[μ(θ) + ε > 0 | Y₂] = Φ(μ(θ)/σ_ε)`
(almost every `Y₂ = y`, with `σ_ε² = 1 − σ₁₂²/σ₂² > 0`). -/
theorem ivp_prob {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) {σε : ℝ} (hσ : 0 < σε)
    (hσε : σε ^ 2 = 1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]) (β₁ : Fin kx → ℝ) (β₂ : ℝ)
    (γ₁ : Fin kx → ℝ) (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      (condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y).real (Set.Ioi 0) =
      normCDF (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z / σε) := by
  filter_upwards [ivp_condDistrib hm₁' hm₂' hJ hv hm₁ hm₂ hv₁ β₁ β₂ γ₁ γ₂ x z] with y hy
  rw [hy]
  refine ivp_gauss_pos _ hσ ?_
  rw [Real.coe_toNNReal _ (by rw [← hσε]; exact sq_nonneg _), hσε]

/-- **Hansen, §25.12**, p. 823: the joint density of `(Y₁, Y₂)` factors as the probit mass
`Φ(μ/σ_ε)^{Y₁}(1 − Φ(μ/σ_ε))^{1−Y₁}` times the `N(X'γ₁ + Z'γ₂, σ₂²)` density of `Y₂`, which is
`σ₂⁻¹φ((Y₂ − X'γ₁ − Z'γ₂)/σ₂)` (Mathlib's `gaussianPDFReal`). -/
theorem ivp_density (a y : ℝ) {σ₂ : ℝ} (hσ : 0 < σ₂) :
    gaussianPDFReal a (σ₂ ^ 2).toNNReal y = σ₂⁻¹ * normPDF ((y - a) / σ₂) := by
  rw [gaussianPDFReal_def, ncdf_pdf_eq]
  simp only [Real.coe_toNNReal _ (sq_nonneg σ₂)]
  have h1 : √(2 * Real.pi * σ₂ ^ 2) = √(2 * Real.pi) * σ₂ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [h1, mul_inv, div_pow]
  have h2 : -(y - a) ^ 2 / (2 * σ₂ ^ 2) = -((y - a) ^ 2 / σ₂ ^ 2) / 2 := by
    field_simp
  rw [h2]
  ring

/-- **Hansen, §25.12**, p. 823: the IV probit log likelihood of `n` observations
`(Y₁ᵢ, Y₂ᵢ)` with indices `μᵢ` and reduced-form residuals `rᵢ = Y₂ᵢ − Xᵢ'γ₁ − Zᵢ'γ₂`:
`Σ log[Φ(μᵢ/σ_ε)^{Y₁ᵢ}(1 − Φ(μᵢ/σ_ε))^{1−Y₁ᵢ} σ₂⁻¹φ(rᵢ/σ₂)] =
Σ[Y₁ᵢ log Φ(μᵢ/σ_ε) + (1 − Y₁ᵢ) log(1 − Φ(μᵢ/σ_ε))] − (n/2)log(2π) − (n/2)log σ₂² −
(2σ₂²)⁻¹ Σ rᵢ²`. -/
theorem ivp_loglik {n : ℕ} (y₁ : Fin n → Bool) (μ r : Fin n → ℝ) {σε σ₂ : ℝ} (hσ : 0 < σ₂) :
    ∑ i, Real.log ((if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) *
        (σ₂⁻¹ * normPDF (r i / σ₂))) =
      ∑ i, (((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
        (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε))) -
        n / 2 * Real.log (2 * Real.pi) - n / 2 * Real.log (σ₂ ^ 2) -
        1 / (2 * σ₂ ^ 2) * ∑ i, r i ^ 2 := by
  have hterm : ∀ i, Real.log ((if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) *
      (σ₂⁻¹ * normPDF (r i / σ₂))) =
      (((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
        (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε))) -
        1 / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log (σ₂ ^ 2) -
        1 / (2 * σ₂ ^ 2) * r i ^ 2 := fun i => by
    have hp : 0 < (if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) := by
      split_ifs
      · exact ncdf_pos _
      · linarith [ncdf_lt_one (μ i / σε)]
    rw [Real.log_mul hp.ne' (mul_pos (inv_pos.2 hσ) (ncdf_pdf_pos _)).ne',
      Real.log_mul (inv_pos.2 hσ).ne' (ncdf_pdf_pos _).ne', lik_footnote_4, Real.log_inv,
      Real.log_pow, div_pow]
    have hlog : Real.log (if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) =
        ((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
          (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε)) := by
      cases y₁ i <;> simp
    rw [hlog]
    field_simp
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### Identification -/

/-- The probit index of the IV probit likelihood, `μ(θ)/σ_ε`. -/
noncomputable def ivIndex {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ σε : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (y₂ : ℝ) (z : Fin kz → ℝ) : ℝ :=
  ivMu β₁ β₂ ρ γ₁ γ₂ x y₂ z / σε

/-- **Printed error / non-identification**, Hansen, §25.12, p. 823: with `σ_ε²` a free parameter
in `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)`, `θ` is not identified: for every `c > 0` the
parameters `(cβ₁, cβ₂, cρ, cσ_ε)` give the same probit index `μ/σ_ε` at every `(X, Y₂, Z)`
(and the `Y₂` part of the likelihood involves only `(γ₁, γ₂, σ₂²)`), so the likelihood is
unchanged; when `σ_ε > 0` and `c ≠ 1` the parameters differ. The implied
`var(e₁) = σ_ε² + ρ²σ₂²` is multiplied by `c²`, breaking the normalisation `var(e₁) = 1`. -/
theorem ivp_not_identified {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ σε : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ x y₂ z, ivIndex (c • β₁) (c * β₂) (c * ρ) (c * σε) γ₁ γ₂ x y₂ z =
      ivIndex β₁ β₂ ρ σε γ₁ γ₂ x y₂ z) ∧
      (0 < σε → c ≠ 1 → c * σε ≠ σε) ∧
      ∀ σ₂sq : ℝ, (c * σε) ^ 2 + (c * ρ) ^ 2 * σ₂sq = c ^ 2 * (σε ^ 2 + ρ ^ 2 * σ₂sq) := by
  refine ⟨fun x y₂ z => ?_, fun hσ h1 he => h1 ?_, fun _ => by ring⟩
  · unfold ivIndex ivMu
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hσ : σε = 0
    · simp [hσ]
    · field_simp
  · have := mul_right_cancel₀ hσ.ne' (he.trans (one_mul σε).symm)
    exact this

/-- Hansen, §25.12, p. 823: with `var(e₁) = 1`, `ρ = σ₁₂/σ₂²` and `σ_ε² = 1 − σ₁₂²/σ₂²`, the
error variance is `σ_ε² = 1 − ρ²σ₂²`: not a free parameter. -/
theorem ivp_sigma_eps {σ₁₂ σ₂sq : ℝ} (h : σ₂sq ≠ 0) :
    1 - σ₁₂ ^ 2 / σ₂sq = 1 - (σ₁₂ / σ₂sq) ^ 2 * σ₂sq := by
  field_simp

/-- `t ↦ t/√(1 − st²)` is injective on `st² < 1`. -/
theorem ivp_ratio_inj {s t t' : ℝ} (hs : 0 ≤ s) (ht : s * t ^ 2 < 1) (ht' : s * t' ^ 2 < 1)
    (h : t / √(1 - s * t ^ 2) = t' / √(1 - s * t' ^ 2)) : t = t' := by
  have hup : 0 < √(1 - s * t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hup' : 0 < √(1 - s * t' ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hu2 : √(1 - s * t ^ 2) ^ 2 = 1 - s * t ^ 2 := Real.sq_sqrt (by linarith)
  have hu2' : √(1 - s * t' ^ 2) ^ 2 = 1 - s * t' ^ 2 := Real.sq_sqrt (by linarith)
  have htc : t = t / √(1 - s * t ^ 2) * √(1 - s * t ^ 2) :=
    (div_mul_cancel₀ _ hup.ne').symm
  have htc' : t' = t / √(1 - s * t ^ 2) * √(1 - s * t' ^ 2) := by
    rw [h]
    exact (div_mul_cancel₀ _ hup'.ne').symm
  generalize t / √(1 - s * t ^ 2) = c at htc htc'
  generalize √(1 - s * t ^ 2) = u at hup hu2 htc
  generalize √(1 - s * t' ^ 2) = u' at hup' hu2' htc'
  -- `t² = c²/(1 + sc²)` for both
  have e1 : t ^ 2 * (1 + s * c ^ 2) = c ^ 2 := by
    have : t ^ 2 = c ^ 2 * (1 - s * t ^ 2) := by rw [← hu2, htc]; ring
    nlinarith
  have e2 : t' ^ 2 * (1 + s * c ^ 2) = c ^ 2 := by
    have : t' ^ 2 = c ^ 2 * (1 - s * t' ^ 2) := by rw [← hu2', htc']; ring
    nlinarith
  have hpos : 0 < 1 + s * c ^ 2 := by positivity
  have hsq : t ^ 2 = t' ^ 2 := mul_right_cancel₀ hpos.ne' (e1.trans e2.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
  · exact he
  · -- `t = −t'`, and `t`, `t'` have the sign of `c`
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have h1 : t < 0 := by rw [htc]; exact mul_neg_of_neg_of_pos hc0 hup
      have h2 : t' < 0 := by rw [htc']; exact mul_neg_of_neg_of_pos hc0 hup'
      linarith
    · rw [htc, htc', hc0, zero_mul, zero_mul]
    · have h1 : 0 < t := by rw [htc]; exact mul_pos hc0 hup
      have h2 : 0 < t' := by rw [htc']; exact mul_pos hc0 hup'
      linarith

/-- **Hansen, §25.12**, corrected (identification): impose `var(e₁) = 1`, so
`σ_ε = √(1 − ρ²σ₂²)` (`ivp_sigma_eps`), with `ρ²σ₂² < 1`. If the excluded instruments are
relevant, `γ₂ ≠ 0`, and two parameter values with the same reduced form `(γ₁, γ₂, σ₂²)` give
the same probit index `μ/σ_ε` at every `(X, Y₂, Z)`, then they have the same `(β₁, β₂, ρ)`. -/
theorem ivp_identified {kx kz : ℕ} {β₁ β₁' : Fin kx → ℝ} {β₂ β₂' ρ ρ' σ₂sq : ℝ}
    {γ₁ : Fin kx → ℝ} {γ₂ : Fin kz → ℝ} (hs : 0 ≤ σ₂sq) (hγ : γ₂ ≠ 0)
    (hρ : σ₂sq * ρ ^ 2 < 1) (hρ' : σ₂sq * ρ' ^ 2 < 1)
    (h : ∀ x y₂ z, ivIndex β₁ β₂ ρ (√(1 - σ₂sq * ρ ^ 2)) γ₁ γ₂ x y₂ z =
      ivIndex β₁' β₂' ρ' (√(1 - σ₂sq * ρ' ^ 2)) γ₁ γ₂ x y₂ z) :
    β₁ = β₁' ∧ β₂ = β₂' ∧ ρ = ρ' := by
  set u := √(1 - σ₂sq * ρ ^ 2) with hu
  set u' := √(1 - σ₂sq * ρ' ^ 2) with hu'
  have hup : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hup' : 0 < u' := Real.sqrt_pos.2 (by linarith)
  -- the instrument coefficient: `ρ/σ_ε`
  have hgg : 0 < γ₂ ⬝ᵥ γ₂ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
    have h1 : 0 < γ₂ i * γ₂ i := mul_self_pos.2 hi
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => γ₂ j * γ₂ j)
      (fun j _ => mul_self_nonneg (γ₂ j)) (Finset.mem_univ i))
  have hz := h 0 0 γ₂
  simp only [ivIndex, ivMu, zero_dotProduct, zero_mul, zero_add, neg_zero, zero_sub] at hz
  have hr : ρ / u = ρ' / u' := by
    have e1 : ρ * -(γ₂ ⬝ᵥ γ₂) / u = -(γ₂ ⬝ᵥ γ₂) * (ρ / u) := by ring
    have e2 : ρ' * -(γ₂ ⬝ᵥ γ₂) / u' = -(γ₂ ⬝ᵥ γ₂) * (ρ' / u') := by ring
    rw [e1, e2] at hz
    exact mul_left_cancel₀ (neg_ne_zero.2 hgg.ne') hz
  have hρρ : ρ = ρ' := ivp_ratio_inj hs hρ hρ' hr
  have huu : u = u' := by rw [hu, hu', hρρ]
  -- the coefficient on `Y₂`: `(β₂ + ρ)/σ_ε`
  have hy := h 0 1 0
  simp only [ivIndex, ivMu, zero_dotProduct, zero_add, sub_zero, one_mul, mul_one] at hy
  rw [← huu, ← hρρ] at hy
  have hβ₂ : β₂ = β₂' := by
    have := (div_left_inj' hup.ne').1 hy
    linarith
  refine ⟨funext fun j => ?_, hβ₂, hρρ⟩
  have hx := h (Pi.single j 1) 0 0
  simp only [ivIndex, ivMu, zero_mul, add_zero, zero_sub, single_dotProduct, one_mul] at hx
  rw [← huu, ← hρρ] at hx
  have := (div_left_inj' hup.ne').1 hx
  linarith

end Hansen.BinaryChoice
