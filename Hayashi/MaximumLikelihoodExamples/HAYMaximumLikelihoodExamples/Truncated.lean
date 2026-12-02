/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.Logit
import HAYExtremumEstimators.NormalRegression
import EMFSamplingDistributions.TruncatedNormal
import EMFSamplingDistributions.MillsRatio

/-!
# Truncated regression (Hayashi, §8.2, pp. 511–518)

The model `y_t = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)`, observed only when `y_t > c`.

* `eq_8_2_2`–`eq_8_2_4`: the truncated density and the mean and variance of the truncated
  normal (corollaries of F3's `tn_cond_eq_withDensity`, `tn_hayashi_8_2_3`); `eq_8_2_5`:
  `λ' = λ(λ − v)`, `0 < λ' < 1`, `λ` convex with asymptotes `v` and `0` (F3's Mills-ratio
  results for `λ = φ/(1 − Φ)`).
* `eq_8_2_6_7`: the conditional moments given `x` in the sample; `eq_8_2_8`: selection on the
  regressors creates no bias (`E[ε | x, x ∈ A] = 0`).
* `eq_8_2_9`–`eq_8_2_12`: the normal density in standard units, the selection probability
  `1 − Φ((c − x'β₀)/σ₀)`, the post-truncation density and its logarithm.
* `eq_8_2_14`: the reparameterised log likelihood (`δ = β/σ`, `γ = 1/σ`, (8.2.13)).
* `eq_8_2_15`, `eq_8_2_16`: the score and the Hessian as Fréchet derivatives, in the vector
  form `s = −(u'λ)u + γ⁻¹e − λ(v)k`, `H = −uu' − γ⁻²ee' + λ(v)[λ(v) − v]kk'` with
  `u = (x', −y)'`, `e = (0', 1)'`, `k = (x', −c)'`, and the four blocks of the printed display
  (`trunc_hess_blocks`); `trunc_hess_not_nsd`: the Hessian is not negative semidefinite
  everywhere (p. 515).
* `trunc_ident_pointwise`, `trunc_ident`: identification of `(δ, γ)` from the conditional
  densities when `E(xx')` is nonsingular (p. 516).
* `trunc_score_mean`: `E[s(w; δ₀, γ₀) | x, in sample] = 0` (p. 516).
* `eq_8_2_18`: the Jacobian `J` of `(δ, γ) ↦ (δ/γ, 1/γ²)`.

Not formalised: Orme's result in footnote 3 (deferred, proposal decision 6; the footnote's
"more than two local maxima" should read "more than one", see corrections); the conditional
information matrix equality `E[ss' | x] = −E[H | x]` (needs the third and fourth moments of the
truncated normal, not in F3); the asymptotic normality of truncated ML and (8.2.17), whose
conditions (4)–(5) Hayashi leaves open (footnote 5); the consistency conditions of footnote 4.
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory Metric NNReal
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### Truncated distributions -/

/-- **Hayashi, (8.2.2)**, p. 512, for the normal: the law of `y ~ N(μ₀, σ₀²)` after truncation
`y > c` has density `f(y)/Prob(y > c)` on `(c, ∞)` (F3 `tn_cond_eq_withDensity`). -/
theorem eq_8_2_2 (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v)[|Set.Ioi c] = volume.withDensity
      ((Set.Ioi c).indicator fun y => (gaussianReal μ v (Set.Ioi c))⁻¹ * gaussianPDF μ v y) :=
  tn_cond_eq_withDensity μ hv c

/-- **Hayashi, (8.2.3)–(8.2.4)**, p. 512: if `y ~ N(μ₀, σ₀²)` then
`E(y | y > c) = μ₀ + σ₀λ(v)` and `Var(y | y > c) = σ₀²{1 − λ(v)[λ(v) − v]}`,
`v = (c − μ₀)/σ₀`, `λ = φ/(1 − Φ)` (F3 `tn_hayashi_8_2_3`). -/
theorem eq_8_2_3_4 {P : Measure Ω} {Y : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hY : HasLaw Y (gaussianReal μ v) P) (hYm : Measurable Y) (c : ℝ) :
    ∫ ω, Y ω ∂(P[|Y ⁻¹' Set.Ioi c]) = μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) ∧
      Var[Y; P[|Y ⁻¹' Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
        (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) :=
  tn_hayashi_8_2_3 hv hY hYm c

/-- **Hayashi, (8.2.5)** and p. 513: the inverse Mills ratio `λ = φ/(1 − Φ)` satisfies
`λ'(v) = λ(v)(λ(v) − v)` with `0 < λ'(v) < 1`; `λ` is convex, `λ(v) − v → 0` as `v → ∞` and
`λ(v) → 0` as `v → −∞` (F3 `mills_hasDerivAt_upper`, `mills_upper_deriv_bounds`,
`mills_upper_convexOn`, `mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`). -/
theorem eq_8_2_5 :
    (∀ v, HasDerivAt millsUpper (millsUpper v * (millsUpper v - v)) v) ∧
      (∀ v, 0 < millsUpper v * (millsUpper v - v) ∧ millsUpper v * (millsUpper v - v) < 1) ∧
      ConvexOn ℝ Set.univ millsUpper ∧
      Tendsto (fun v => millsUpper v - v) atTop (𝓝 0) ∧ Tendsto millsUpper atBot (𝓝 0) :=
  ⟨mills_hasDerivAt_upper, mills_upper_deriv_bounds, mills_upper_convexOn,
    mills_upper_sub_tendsto, mills_upper_tendsto_atBot⟩

/-- **Hayashi, (8.2.6)–(8.2.7)**, p. 513: with `y_t | x_t ~ N(x_t'β₀, σ₀²)` before truncation,
`E(y_t | x_t, t in the sample) = x_t'β₀ + σ₀λ((c − x_t'β₀)/σ₀)` and
`Var(y_t | x_t, t in the sample) = σ₀²{1 − λ(v)[λ(v) − v]}`, `v = (c − x_t'β₀)/σ₀`
(F3 `tn_mean_Ioi`, `tn_var_Ioi` with `μ₀ = x_t'β₀`). -/
theorem eq_8_2_6_7 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal (x ⬝ᵥ β) v)[|Set.Ioi c]) =
        x ⬝ᵥ β + √(v : ℝ) * millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) ∧
      Var[id; (gaussianReal (x ⬝ᵥ β) v)[|Set.Ioi c]] = (v : ℝ) *
        (1 - millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) *
          (millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) - (c - x ⬝ᵥ β) / √(v : ℝ))) :=
  ⟨tn_mean_Ioi _ hv c, tn_var_Ioi _ hv c⟩

/-- **Hayashi, (8.2.8)**, p. 513 (selection on the regressors): if `E(ε | x) = 0` and observations
are kept when `x ∈ A` (e.g. `φ(x) ≥ 0`), then in the selected sample, i.e. under `P[· | x ∈ A]`,
still `E(ε | x) = 0`; hence, with `y = h(x) + ε`, `E(y | x, in the sample) = h(x)` (with
`h(x) = x'β₀`, no selection bias). -/
theorem eq_8_2_8 {X : Type*} [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} (hx : Measurable x) {ε : Ω → ℝ} (hε : Integrable ε P)
    (hce : P[ε | MeasurableSpace.comap x inferInstance] =ᵐ[P] 0) {A : Set X}
    (hA : MeasurableSet A) (hPA : P (x ⁻¹' A) ≠ 0) {h : X → ℝ} (hh : Measurable h)
    (hhi : Integrable (fun ω => h (x ω)) P) :
    (P[|x ⁻¹' A])[ε | MeasurableSpace.comap x inferInstance] =ᵐ[P[|x ⁻¹' A]] 0 ∧
      (P[|x ⁻¹' A])[fun ω => h (x ω) + ε ω | MeasurableSpace.comap x inferInstance]
        =ᵐ[P[|x ⁻¹' A]] fun ω => h (x ω) := by
  set m := MeasurableSpace.comap x inferInstance
  have hm : m ≤ mΩ := hx.comap_le
  have := cond_isProbabilityMeasure hPA
  have hint : ∀ {f : Ω → ℝ}, Integrable f P → Integrable f (P[|x ⁻¹' A]) := fun hf => by
    rw [ProbabilityTheory.cond]
    exact (hf.restrict (s := x ⁻¹' A)).smul_measure (ENNReal.inv_ne_top.2 hPA)
  have h0 : (0 : Ω → ℝ) =ᵐ[P[|x ⁻¹' A]] (P[|x ⁻¹' A])[ε | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hint hε)
      (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_const
    obtain ⟨B, hB, rfl⟩ := hs
    have hBA : MeasurableSet[m] (x ⁻¹' (B ∩ A)) := ⟨B ∩ A, hB.inter hA, rfl⟩
    have hz : ∫ ω in x ⁻¹' (B ∩ A), ε ω ∂P = 0 := by
      rw [← setIntegral_condExp hm hε hBA,
        setIntegral_congr_ae (hm _ hBA) (hce.mono fun ω hω _ => hω)]
      simp
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      integral_smul_measure, Measure.restrict_restrict (hx hB), ← Set.preimage_inter, hz]
    simp
  refine ⟨h0.symm, ?_⟩
  have hhm : StronglyMeasurable[m] fun ω => h (x ω) :=
    (hh.comp (comap_measurable x)).stronglyMeasurable
  refine (condExp_add (hint hhi) (hint hε) m).trans ?_
  rw [condExp_of_stronglyMeasurable hm hhm (hint hhi)]
  filter_upwards [h0] with ω hω
  rw [Pi.add_apply, ← hω, Pi.zero_apply, add_zero]

/-! ### The likelihood function -/

/-- **Hayashi, (8.2.9)**, p. 514: the `N(μ, σ²)` density in standard units,
`(2πσ²)^{−1/2} exp[−½((y − μ)/σ)²] = σ⁻¹φ((y − μ)/σ)`, and it is Mathlib's `gaussianPDFReal`. -/
theorem eq_8_2_9 (μ y : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / 2) * ((y - μ) / σ) ^ 2) =
        σ⁻¹ * normPDF ((y - μ) / σ) ∧
      gaussianPDFReal μ (σ ^ 2).toNNReal y = σ⁻¹ * normPDF ((y - μ) / σ) := by
  have hs : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have e1 : (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / 2) * ((y - μ) / σ) ^ 2) =
      σ⁻¹ * normPDF ((y - μ) / σ) := by
    rw [normPDF, gaussianPDFReal, hs, mul_inv]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -((y - μ) / σ) ^ 2 / 2 = -(1 / 2) * ((y - μ) / σ) ^ 2 by ring]
    ring
  refine ⟨e1, ?_⟩
  rw [← e1, gaussianPDFReal, Real.coe_toNNReal _ (by positivity)]
  congr 2
  field_simp

/-- **Hayashi, (8.2.10)**, p. 514: `Prob(y_t > c | x_t) = 1 − Φ((c − x_t'β₀)/σ₀)` when
`y_t | x_t ~ N(x_t'β₀, σ₀²)` (F3 `tn_prob_Ioi`). -/
theorem eq_8_2_10 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal (x ⬝ᵥ β) v).real (Set.Ioi c) = 1 - normCDF ((c - x ⬝ᵥ β) / √(v : ℝ)) :=
  tn_prob_Ioi _ hv c

/-- Hayashi, (8.2.11), p. 514: the post-truncation density
`f(y | x, in the sample; β, σ²) = σ⁻¹φ((y − x'β)/σ)/[1 − Φ((c − x'β)/σ)]` on `(c, ∞)`,
`θ = (β, σ²)`. -/
noncomputable def truncDens {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  (√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) /
    (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.2.11)**, p. 514: on `(c, ∞)`, `truncDens` is the density (8.2.2) of the law of
`y_t` given `x_t` and `y_t > c`, `y_t | x_t ~ N(x_t'β, σ²)`. -/
theorem eq_8_2_11 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) (θ : (Fin K → ℝ) × ℝ) (hσ : 0 < θ.2)
    (y : ℝ) :
    (gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal (Set.Ioi c))⁻¹ *
        gaussianPDF (x ⬝ᵥ θ.1) θ.2.toNNReal y = ENNReal.ofReal (truncDens c (y, x) θ) := by
  have hv : θ.2.toNNReal ≠ 0 := by simpa using hσ
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hsq : √(θ.2.toNNReal : ℝ) = √θ.2 := by rw [Real.coe_toNNReal _ hσ.le]
  have hP : gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal (Set.Ioi c) =
      ENNReal.ofReal (1 - normCDF ((c - x ⬝ᵥ θ.1) / √θ.2)) := by
    rw [← ofReal_measureReal, tn_prob_Ioi _ hv c, hsq]
  have hQ : 0 < 1 - normCDF ((c - x ⬝ᵥ θ.1) / √θ.2) := by
    linarith [ncdf_lt_one ((c - x ⬝ᵥ θ.1) / √θ.2)]
  have hpdf : gaussianPDFReal (x ⬝ᵥ θ.1) θ.2.toNNReal y =
      (√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2) := by
    have := (eq_8_2_9 (x ⬝ᵥ θ.1) y hs).2
    rwa [Real.sq_sqrt hσ.le] at this
  rw [hP, gaussianPDF, hpdf, truncDens, ← ENNReal.ofReal_inv_of_pos hQ,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hQ.le)]
  congr 1
  simp only
  ring

/-- Hayashi, (8.2.12), p. 514: the log conditional likelihood of the truncated regression,
`{−½log(2π) − ½log(σ²) − ½((y − x'β)/σ)²} − log[1 − Φ((c − x'β)/σ)]`, written with Ch 7's
normal-regression `nrLogF` for the braces. -/
noncomputable def truncLogF {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  nrLogF w θ - Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.2.12)**, p. 514: `log f(y | x; β, σ²)` of the post-truncation density (8.2.11)
is `truncLogF`. -/
theorem eq_8_2_12 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) (hσ : 0 < θ.2) :
    Real.log (truncDens c w θ) = truncLogF c w θ ∧
      truncLogF c w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
        (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 -
        Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)) := by
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hQ : 0 < 1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2) := by
    linarith [ncdf_lt_one ((c - w.2 ⬝ᵥ θ.1) / √θ.2)]
  have hsq : √θ.2 ^ 2 = θ.2 := Real.sq_sqrt hσ.le
  have e2 : truncLogF c w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 -
      Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)) := by
    rw [truncLogF, nrLogF, div_pow, hsq]
    ring
  refine ⟨?_, e2⟩
  have hφ := ncdf_pdf_pos ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)
  have h2π : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [e2, truncDens, Real.log_div (mul_pos (inv_pos.2 hs) hφ).ne' hQ.ne',
    Real.log_mul (inv_pos.2 hs).ne' hφ.ne', Real.log_inv, ncdf_pdf_eq,
    Real.log_mul (inv_pos.2 h2π).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.log_sqrt hσ.le]
  ring

/-! ### Reparameterisation, score and Hessian -/

/-- A vector `(a', b)'` of `ℝ^(K+1)` against `λ = (δ', γ)'`: `(a', b)λ = a'δ + bγ`. -/
theorem trunc_snoc_dot {K : ℕ} (a : Fin K → ℝ) (b : ℝ) (l : Fin (K + 1) → ℝ) :
    (Fin.snoc a b : Fin (K + 1) → ℝ) ⬝ᵥ l = a ⬝ᵥ Fin.init l + b * l (Fin.last K) := by
  simp [dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- `u = (x', −y)'`, so that `γy − x'δ = −u'λ`. -/
noncomputable def truncU {K : ℕ} (w : ℝ × (Fin K → ℝ)) : Fin (K + 1) → ℝ := Fin.snoc w.2 (-w.1)

/-- `e = (0', 1)'`, so that `γ = e'λ`. -/
noncomputable def truncE (K : ℕ) : Fin (K + 1) → ℝ := Fin.snoc 0 1

/-- `k = (x', −c)'`, so that `v = γc − x'δ = −k'λ`. -/
noncomputable def truncK {K : ℕ} (c : ℝ) (x : Fin K → ℝ) : Fin (K + 1) → ℝ := Fin.snoc x (-c)

/-- `γy − x'δ = −u'λ`. -/
theorem trunc_u_dot {K : ℕ} (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l = -(truncU w ⬝ᵥ l) := by
  rw [truncU, trunc_snoc_dot]
  ring

/-- `γ = e'λ`. -/
theorem trunc_e_dot {K : ℕ} (l : Fin (K + 1) → ℝ) : truncE K ⬝ᵥ l = l (Fin.last K) := by
  rw [truncE, trunc_snoc_dot, zero_dotProduct, one_mul, zero_add]

/-- `γc − x'δ = −k'λ`. -/
theorem trunc_k_dot {K : ℕ} (c : ℝ) (x : Fin K → ℝ) (l : Fin (K + 1) → ℝ) :
    l (Fin.last K) * c - x ⬝ᵥ Fin.init l = -(truncK c x ⬝ᵥ l) := by
  rw [truncK, trunc_snoc_dot]
  ring

/-- Hayashi, (8.2.14), p. 515: the reparameterised log likelihood
`[−½log(2π) + log(γ) − ½(γy − x'δ)²] − log[1 − Φ(γc − x'δ)]`, `λ = (δ', γ)'` (the braces are
Ch 7's `nrLogFt`, (7.2.7)). -/
noncomputable def truncLogFt {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  nrLogFt w l - Real.log (1 - normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l))

/-- **Hayashi, (8.2.13)–(8.2.14)**, pp. 514–515: with `δ = β/σ`, `γ = 1/σ` (inverse
`β = δ/γ`, `σ² = 1/γ²`, Ch 7's `nrTauInv`), the log likelihood (8.2.12) at `(β, σ²)` is (8.2.14)
at `(δ, γ)`, for `γ > 0`. -/
theorem eq_8_2_14 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    truncLogF c w (nrTauInv l) = truncLogFt c w l ∧
      truncLogFt c w l = (-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last K)) -
        (1 / 2) * (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2) -
        Real.log (1 - normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) := by
  refine ⟨?_, rfl⟩
  rw [truncLogF, truncLogFt, eq_7_2_7 w hl]
  congr 3
  have hs : √(nrTauInv l).2 = 1 / l (Fin.last K) := by
    simp only [nrTauInv]
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl.le, one_div]
  have e : w.2 ⬝ᵥ (nrTauInv l).1 = (w.2 ⬝ᵥ Fin.init l) / l (Fin.last K) := by
    simp only [nrTauInv, dotProduct, Fin.init]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, e]
  field_simp

/-- The log likelihood (8.2.14) in vector form,
`−½log(2π) + log(e'λ) − ½(u'λ)² − log[1 − Φ(−k'λ)]`. -/
theorem trunc_logFt_vec {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    truncLogFt c w l = -(1 / 2) * Real.log (2 * Real.pi) + Real.log (truncE K ⬝ᵥ l) -
      (1 / 2) * (truncU w ⬝ᵥ l) ^ 2 - Real.log (1 - normCDF (-(truncK c w.2 ⬝ᵥ l))) := by
  rw [truncLogFt, nrLogFt, trunc_e_dot, trunc_u_dot, trunc_k_dot, neg_sq]

/-- Hayashi, (8.2.15), p. 515: the score of (8.2.14),
`s = −(u'λ)u + γ⁻¹e − λ(v)k` with `v = γc − x'δ = −k'λ`; its blocks are those of the display
(`eq_8_2_15`). -/
noncomputable def truncS {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  (-(truncU w ⬝ᵥ l)) • truncU w + (l (Fin.last K))⁻¹ • truncE K -
    millsUpper (-(truncK c w.2 ⬝ᵥ l)) • truncK c w.2

/-- `d/dt [−log(1 − Φ(−t))] = −λ(−t)`. -/
theorem trunc_hasDerivAt_tail (t : ℝ) :
    HasDerivAt (fun s => -Real.log (1 - normCDF (-s))) (-millsUpper (-t)) t := by
  have h1 := ((ncdf_hasDerivAt (-t)).comp t (hasDerivAt_neg t)).const_sub 1
  have hQ : 1 - normCDF (-t) ≠ 0 := by linarith [ncdf_lt_one (-t)]
  have h2 := (h1.log hQ).neg
  convert h2 using 1
  · funext s
    simp only [Pi.neg_apply, Function.comp_apply]
  · unfold millsUpper
    simp only [Function.comp_apply]
    ring

/-- **Hayashi, (8.2.15)**, p. 515: for `γ > 0`, `λ ↦ log f̃(y | x; λ)` has Fréchet derivative
`h ↦ s(w; λ)'h`, and the blocks of `s` are `(γy − x'δ)x − λ(v)x` and
`1/γ − (γy − x'δ)y + λ(v)c`, `v = γc − x'δ`. -/
theorem eq_8_2_15 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    HasFDerivAt (truncLogFt c w) (logitL (truncS c w l)) l ∧
      (∀ i, truncS c w l (Fin.castSucc i) =
        (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) * w.2 i -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * w.2 i) ∧
      truncS c w l (Fin.last K) = 1 / l (Fin.last K) -
        (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) * w.1 +
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * c := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hlog : HasFDerivAt (fun l => Real.log (truncE K ⬝ᵥ l))
        ((truncE K ⬝ᵥ l)⁻¹ • logitL (truncE K)) l :=
      (Real.hasDerivAt_log (by rw [trunc_e_dot]; exact hl.ne')).comp_hasFDerivAt l
        (logitL (truncE K)).hasFDerivAt
    have hq : HasFDerivAt (fun l => -(1 / 2) * (truncU w ⬝ᵥ l) ^ 2)
        ((-(truncU w ⬝ᵥ l)) • logitL (truncU w)) l := by
      have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2) (-(truncU w ⬝ᵥ l))
          (logitL (truncU w) l) := by
        convert ((hasDerivAt_pow 2 (logitL (truncU w) l)).const_mul (-(1 / 2))) using 1
        rw [logitL_apply]
        ring
      exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
    have ht : HasFDerivAt (fun l => -Real.log (1 - normCDF (-(truncK c w.2 ⬝ᵥ l))))
        ((-millsUpper (-(truncK c w.2 ⬝ᵥ l))) • logitL (truncK c w.2)) l :=
      (trunc_hasDerivAt_tail (logitL (truncK c w.2) l)).comp_hasFDerivAt l
        (logitL (truncK c w.2)).hasFDerivAt
    have h := ((hlog.const_add (-(1 / 2) * Real.log (2 * Real.pi))).add hq).add ht
    convert h using 1
    · funext l'
      simp only [Pi.add_apply]
      rw [trunc_logFt_vec]
      ring
    · ext h'
      simp only [truncS, logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        sub_dotProduct, add_dotProduct, smul_dotProduct, trunc_e_dot]
      ring
  · simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncU, truncE,
      truncK, Fin.snoc_castSucc, Pi.zero_apply, mul_zero, add_zero]
    rw [← truncU, ← truncK, ← trunc_u_dot, ← trunc_k_dot]
  · simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncU, truncE,
      truncK, Fin.snoc_last]
    rw [← truncU, ← truncK, ← trunc_u_dot, ← trunc_k_dot]
    ring

/-- Hayashi, (8.2.16), p. 515: the Hessian of (8.2.14),
`H = −uu' − γ⁻²ee' + λ(v)[λ(v) − v]kk'`, `v = −k'λ`. -/
noncomputable def truncH {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  -vecMulVec (truncU w) (truncU w) - ((l (Fin.last K))⁻¹ ^ 2) • vecMulVec (truncE K) (truncE K) +
    (millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
      (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l))) •
      vecMulVec (truncK c w.2) (truncK c w.2)

/-- **Hayashi, (8.2.16)**, p. 515: for `γ > 0`, each score element `λ ↦ s(w; λ)ᵢ` has Fréchet
derivative `h ↦ (row i of H)'h`. -/
theorem eq_8_2_16 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (i : Fin (K + 1)) :
    HasFDerivAt (fun l => truncS c w l i) (logitL (truncH c w l i)) l := by
  have hq : HasFDerivAt (fun l => -(truncU w ⬝ᵥ l) * truncU w i)
      ((-(truncU w i)) • logitL (truncU w)) l := by
    have hd : HasDerivAt (fun t : ℝ => -t * truncU w i) (-(truncU w i))
        (logitL (truncU w) l) := by
      simpa using ((hasDerivAt_id (logitL (truncU w) l)).neg.mul_const (truncU w i))
    exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
  have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹ * truncE K i)
      ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • logitL (truncE K)) l :=
    ((hasDerivAt_inv (by rw [trunc_e_dot]; exact hl.ne')).mul_const
      (truncE K i)).comp_hasFDerivAt l
      (logitL (truncE K)).hasFDerivAt
  have hm : HasFDerivAt (fun l => -(millsUpper (-(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i))
      ((millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i) •
        logitL (truncK c w.2)) l := by
    have hd : HasDerivAt (fun t : ℝ => -(millsUpper (-t) * truncK c w.2 i))
        (millsUpper (-(logitL (truncK c w.2) l)) *
          (millsUpper (-(logitL (truncK c w.2) l)) - -(logitL (truncK c w.2) l)) *
            truncK c w.2 i) (logitL (truncK c w.2) l) := by
      have h := (((mills_hasDerivAt_upper (-(logitL (truncK c w.2) l))).comp _
        (hasDerivAt_neg _)).mul_const (truncK c w.2 i)).neg
      convert h using 1
      · funext t
        simp only [Pi.neg_apply, Function.comp_apply]
      · ring
    exact hd.comp_hasFDerivAt l (logitL (truncK c w.2)).hasFDerivAt
  have hrow : truncH c w l i = (-(truncU w i)) • truncU w +
      (-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • truncE K +
      (millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i) •
        truncK c w.2 := by
    ext j
    simp only [truncH, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      trunc_e_dot]
    ring
  have h := (hq.add hinv).add hm
  convert h using 1
  · funext l'
    simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
    ring
  · rw [hrow]
    ext h'
    simp only [logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_dotProduct,
      smul_dotProduct]

/-- **Hayashi, (8.2.16)**, p. 515, the printed blocks: with `v = γc − x'δ`,
`H = −[xx', −yx; −yx', 1/γ² + y²] + λ(v)[λ(v) − v][xx', −cx; −cx', c²]`. -/
theorem trunc_hess_blocks {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ)
    (i j : Fin K) :
    truncH c w l (Fin.castSucc i) (Fin.castSucc j) = -(w.2 i * w.2 j) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * (w.2 i * w.2 j) ∧
      truncH c w l (Fin.castSucc i) (Fin.last K) = -(-w.1 * w.2 i) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * (-c * w.2 i) ∧
      truncH c w l (Fin.last K) (Fin.last K) = -(1 / l (Fin.last K) ^ 2 + w.1 ^ 2) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * c ^ 2 := by
  have hv : -(truncK c w.2 ⬝ᵥ l) = l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l :=
    (trunc_k_dot c w.2 l).symm
  simp only [truncH, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  rw [hv]
  simp only [truncU, truncE, truncK, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- The quadratic form of the truncated-regression Hessian:
`h'Hh = −(u'h)² − γ⁻²(e'h)² + λ(v)[λ(v) − v](k'h)²`. -/
theorem trunc_quad {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (truncH c w l *ᵥ h) = -(truncU w ⬝ᵥ h) ^ 2 -
      (l (Fin.last K))⁻¹ ^ 2 * (truncE K ⬝ᵥ h) ^ 2 +
      millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * (truncK c w.2 ⬝ᵥ h) ^ 2 := by
  simp only [truncH, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, vecMulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm h (truncU w), dotProduct_comm h (truncE K), dotProduct_comm h (truncK c w.2)]
  ring

/-- **Hayashi, p. 515**: "The Hessian is *not* everywhere negative semidefinite even after the
reparameterisation." With one regressor `x = 1`, `c = 0`, `δ = 0`, `γ = 1` and an observation
`y > c` large enough, `h'Hh > 0` for `h = (y, 1)'`. -/
theorem trunc_hess_not_nsd :
    ∃ (w : ℝ × (Fin 1 → ℝ)) (l h : Fin 2 → ℝ), 0 < w.1 ∧ 0 < l (Fin.last 1) ∧
      0 < h ⬝ᵥ (truncH 0 w l *ᵥ h) := by
  set a := millsUpper 0 * (millsUpper 0 - 0) with ha
  have hpos : 0 < a := (mills_upper_deriv_bounds 0).1
  set y : ℝ := 1 + 1 / a
  have hy1 : 1 ≤ y := by have := one_div_pos.2 hpos; simp only [y]; linarith
  have hyy : 1 < a * y ^ 2 := by
    have h1 : a * y ≤ a * y ^ 2 := by
      nlinarith [mul_nonneg hpos.le (mul_nonneg (by linarith : (0 : ℝ) ≤ y)
        (by linarith : (0 : ℝ) ≤ y - 1))]
    have h2 : a * y = a + 1 := by simp only [y]; field_simp
    linarith
  refine ⟨(y, fun _ => 1), Fin.snoc 0 1, Fin.snoc (fun _ => y) 1, by linarith, ?_, ?_⟩
  · show (0 : ℝ) < (Fin.snoc (0 : Fin 1 → ℝ) (1 : ℝ) : Fin 2 → ℝ) (Fin.last 1)
    rw [Fin.snoc_last]
    exact one_pos
  rw [trunc_quad]
  simp only [truncU, truncE, truncK, trunc_snoc_dot, Fin.init_snoc, Fin.snoc_last,
    zero_dotProduct, dotProduct_zero, neg_zero, mul_one, add_zero, inv_one, one_pow]
  have e1 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => y) = y := by simp [dotProduct]
  rw [e1, ← ha]
  nlinarith

/-- Hayashi, p. 516 (identification, pointwise): for fixed `x` and `γ, γ₀ > 0`, if the
reparameterised conditional densities agree at every `y > c` then `γ = γ₀` and `x'δ = x'δ₀`
(the log-density difference is a quadratic in `y` with leading coefficient `−(γ² − γ₀²)/2`). -/
theorem trunc_ident_pointwise {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l l₀ : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (hl₀ : 0 < l₀ (Fin.last K))
    (h : ∀ y, c < y → truncLogFt c (y, x) l = truncLogFt c (y, x) l₀) :
    l (Fin.last K) = l₀ (Fin.last K) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
  set g := l (Fin.last K)
  set g₀ := l₀ (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set a₀ := x ⬝ᵥ Fin.init l₀
  have hE : ∀ y, truncLogFt c (y, x) l - truncLogFt c (y, x) l₀ =
      (Real.log g - Real.log g₀ - Real.log (1 - normCDF (g * c - a)) +
        Real.log (1 - normCDF (g₀ * c - a₀)) - (1 / 2) * (a ^ 2 - a₀ ^ 2)) +
      (g * a - g₀ * a₀) * y - (1 / 2) * (g ^ 2 - g₀ ^ 2) * y ^ 2 := fun y => by
    simp only [truncLogFt, nrLogFt, g, g₀, a, a₀]
    ring
  have h1 := h (c + 1) (by linarith)
  have h2 := h (c + 2) (by linarith)
  have h3 := h (c + 3) (by linarith)
  rw [← sub_eq_zero, hE] at h1 h2 h3
  have hq : g ^ 2 - g₀ ^ 2 = 0 := by linear_combination (-1 : ℝ) * h1 + 2 * h2 - h3
  have hg : g = g₀ := by
    have : g ^ 2 = g₀ ^ 2 := by linarith
    exact (sq_eq_sq₀ hl.le hl₀.le).1 this
  refine ⟨hg, ?_⟩
  have hb : g * a - g₀ * a₀ = 0 := by linear_combination h2 - h1 + (3 / 2 + c) * hq
  rw [hg] at hb
  have : g₀ * (a - a₀) = 0 := by linear_combination hb
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hl₀.ne'
  · linarith

/-- **Hayashi, p. 516** (identification): if `E(x_t x_t')` is nonsingular and
`(δ, γ) ≠ (δ₀, γ₀)` with `γ, γ₀ > 0`, then with positive probability the conditional densities
`f̃(· | x_t; δ, γ)` and `f̃(· | x_t; δ₀, γ₀)` differ on `(c, ∞)` (by `trunc_ident_pointwise` and
(8.1.10)). -/
theorem trunc_ident {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ)
    {x : Ω → Fin K → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {l l₀ : Fin (K + 1) → ℝ} (hl : 0 < l (Fin.last K)) (hl₀ : 0 < l₀ (Fin.last K))
    (hne : l ≠ l₀) :
    P {ω | ¬ ∀ y, c < y → truncLogFt c (y, x ω) l = truncLogFt c (y, x ω) l₀} ≠ 0 := by
  by_cases hδ : Fin.init l = Fin.init l₀
  · have hγ : l (Fin.last K) ≠ l₀ (Fin.last K) := fun hγ => hne (by
      rw [← Fin.snoc_init_self l, ← Fin.snoc_init_self l₀, hδ, hγ])
    have : {ω | ¬ ∀ y, c < y → truncLogFt c (y, x ω) l = truncLogFt c (y, x ω) l₀} =
        Set.univ := Set.eq_univ_of_forall fun ω h =>
      hγ (trunc_ident_pointwise c (x ω) hl hl₀ h).1
    rw [this, measure_univ]
    exact one_ne_zero
  · have h := (eq_8_1_10 (y := fun _ => true) hx hdet hδ).1
    refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
    exact fun hall => hω (trunc_ident_pointwise c (x ω) hl hl₀ hall).2

/-! ### The score has conditional mean zero; the GMM moments of Review Question 8.2.2 -/

/-- Hayashi, (8.2.19), p. 517: the first `K` orthogonality conditions
`g₁(w; δ, γ) = (y − x'δ/γ − λ(v)/γ)x`, `v = γc − x'δ`. -/
noncomputable def truncG1 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin K → ℝ :=
  (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
    millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) • w.2

/-- Hayashi, (8.2.20), p. 517: the `(K + 1)`-th orthogonality condition
`g₂(w; δ, γ) = y² − γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]`. -/
noncomputable def truncG2 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  w.1 ^ 2 - (l (Fin.last K))⁻¹ ^ 2 *
    (1 + millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * l (Fin.last K) * c +
      (w.2 ⬝ᵥ Fin.init l) ^ 2 + millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
        (w.2 ⬝ᵥ Fin.init l))

/-- Hayashi, Review Question 8.2.2(b) hint, pp. 517–518: the score is a linear transformation of
`g = (g₁', g₂)'`: `s₁ = γg₁` and `s₂ + γg₂ = (x'δ)(y − x'δ/γ − λ(v)/γ) = δ'g₁`. -/
theorem trunc_score_eq_g {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    (∀ i, truncS c w l (Fin.castSucc i) = l (Fin.last K) * truncG1 c w l i) ∧
      truncS c w l (Fin.last K) + l (Fin.last K) * truncG2 c w l =
        (w.2 ⬝ᵥ Fin.init l) * (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) ∧
      (w.2 ⬝ᵥ Fin.init l) * (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) =
        Fin.init l ⬝ᵥ truncG1 c w l := by
  obtain ⟨-, h1, h2⟩ := eq_8_2_15 c w hl
  have hg := hl.ne'
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [h1, truncG1, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [h2, truncG2]
    field_simp
    ring
  · rw [truncG1, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring

/-- **Hayashi, Review Question 8.2.2(a)** and p. 516: if, before truncation,
`y | x ~ N(x'β₀, σ₀²)` with `δ₀ = β₀/σ₀`, `γ₀ = 1/σ₀`, then under the truncated distribution
(given `x` and `y > c`) `E[g₁(w; δ₀, γ₀)] = 0` and `E[g₂(w; δ₀, γ₀)] = 0`; hence also
`E[s(w; δ₀, γ₀) | x, in sample] = 0` (`trunc_score_eq_g`). -/
theorem trunc_score_mean {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    (∀ i, ∫ y, truncG1 c (y, x) l i ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
      ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0) ∧
      ∫ y, truncG2 c (y, x) l ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
        ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0 ∧
      ∀ i, ∫ y, truncS c (y, x) l i ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
        ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0 := by
  set g := l (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set v : ℝ≥0 := ((g ^ 2)⁻¹).toNNReal
  set ν := (gaussianReal (a / g) v)[|Set.Ioi c]
  have hv : v ≠ 0 := by simp only [v]; positivity
  have hvv : (v : ℝ) = (g ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hsv : √(v : ℝ) = g⁻¹ := by rw [hvv, Real.sqrt_inv, Real.sqrt_sq hl.le]
  have harg : (c - a / g) / √(v : ℝ) = g * c - a := by rw [hsv]; field_simp
  have := cond_isProbabilityMeasure (μ := gaussianReal (a / g) v) (tn_measure_Ioi_ne_zero _ hv c)
  have hm := tn_mean_Ioi (a / g) hv c
  have hs := tn_second_moment_Ioi (a / g) hv c
  rw [harg, hsv] at hm hs
  have hL2 := tn_memLp_cond (a / g) v (tn_measure_Ioi_ne_zero _ hv c)
  have hi1 : Integrable (fun y : ℝ => y) ν := hL2.integrable one_le_two
  have hi2 : Integrable (fun y : ℝ => y ^ 2) ν := hL2.integrable_sq
  have e1 : ∀ i, (fun y => truncG1 c (y, x) l i) =
      fun y => (y - (a / g + millsUpper (g * c - a) / g)) * x i := fun i => by
    funext y
    simp only [truncG1, Pi.smul_apply, smul_eq_mul, g, a]
    ring
  have e2 : (fun y => truncG2 c (y, x) l) = fun y => y ^ 2 -
      g⁻¹ ^ 2 * (1 + millsUpper (g * c - a) * g * c + a ^ 2 + millsUpper (g * c - a) * a) := by
    funext y
    simp only [truncG2, g, a]
  have hint1 : Integrable (fun y => truncG2 c (y, x) l) ν := by
    rw [e2]
    exact hi2.sub (integrable_const _)
  have hint2 : ∀ j, Integrable (fun y => truncG1 c (y, x) l j) ν := fun j => by
    rw [e1]
    exact (hi1.sub (integrable_const _)).mul_const _
  have hG1 : ∀ i, ∫ y, truncG1 c (y, x) l i ∂ν = 0 := fun i => by
    rw [e1, integral_mul_const, integral_sub hi1 (integrable_const _), hm]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [show a / g + g⁻¹ * millsUpper (g * c - a) - (a / g + millsUpper (g * c - a) / g) = 0 by
      ring, zero_mul]
  have hG2 : ∫ y, truncG2 c (y, x) l ∂ν = 0 := by
    rw [e2, integral_sub hi2 (integrable_const _), hs]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hvv]
    have hg := hl.ne'
    field_simp
    ring
  refine ⟨hG1, hG2, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    have e : ∀ y, truncS c (y, x) l (Fin.last K) = -(g * truncG2 c (y, x) l) +
        Fin.init l ⬝ᵥ truncG1 c (y, x) l := fun y => by
      obtain ⟨-, f2, f3⟩ := trunc_score_eq_g (w := (y, x)) c hl
      rw [← f3]
      linarith
    simp only [e]
    have i3 : Integrable (fun y => -(g * truncG2 c (y, x) l)) ν := (hint1.const_mul g).neg
    have i4 : Integrable (fun y => Fin.init l ⬝ᵥ truncG1 c (y, x) l) ν := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun j _ => (hint2 j).const_mul _
    rw [integral_add i3 i4, integral_neg, integral_const_mul, hG2]
    simp only [dotProduct]
    rw [integral_finsetSum _ fun j _ => (hint2 j).const_mul _]
    simp [integral_const_mul, hG1]
  | cast j =>
    have e : ∀ y, truncS c (y, x) l (Fin.castSucc j) = g * truncG1 c (y, x) l j := fun y =>
      (trunc_score_eq_g (w := (y, x)) c hl).1 j
    simp only [e, integral_const_mul, hG1, mul_zero]

/-! ### Recovering the original parameters -/

/-- The inverse reparameterisation `(δ', γ)' ↦ (β', σ²)' = (δ'/γ, 1/γ²)'`, stacked in
`ℝ^(K+1)` (Ch 7's `nrTauInv` flattened). -/
noncomputable def truncTauFlat {K : ℕ} (l : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc (fun i => l (Fin.castSucc i) / l (Fin.last K)) (1 / l (Fin.last K) ^ 2)

/-- Hayashi, (8.2.18), p. 517: the Jacobian `J = [γ⁻¹I, −δ/γ²; 0', −2/γ³]` of the inverse
mapping, row by row. -/
noncomputable def truncJ {K : ℕ} (l : Fin (K + 1) → ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Fin.snoc (α := fun _ => Fin (K + 1) → ℝ)
    (fun i => (Fin.snoc ((l (Fin.last K))⁻¹ • Pi.single i 1)
      (-(l (Fin.castSucc i)) / l (Fin.last K) ^ 2) : Fin (K + 1) → ℝ))
    (Fin.snoc 0 (-2 / l (Fin.last K) ^ 3))

/-- **Hayashi, (8.2.18)**, p. 517: for `γ ≠ 0`, the inverse mapping `(δ, γ) ↦ (δ/γ, 1/γ²)` has
Jacobian `J` (each component `r` has Fréchet derivative `h ↦ (row r of J)'h`); the delta method
then gives `Avar(β̂, σ̂²) = J Avar(δ̂, γ̂) J'`. -/
theorem eq_8_2_18 {K : ℕ} {l : Fin (K + 1) → ℝ} (hl : l (Fin.last K) ≠ 0) (r : Fin (K + 1)) :
    HasFDerivAt (fun l => truncTauFlat l r) (logitL (truncJ l r)) l := by
  have he : truncE K ⬝ᵥ l ≠ 0 := by rw [trunc_e_dot]; exact hl
  induction r using Fin.lastCases with
  | last =>
    have hd : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2 / (truncE K ⬝ᵥ l) ^ 3)
        (logitL (truncE K) l) := by
      have h := ((hasDerivAt_pow 2 (logitL (truncE K) l)).inv (pow_ne_zero 2 he))
      convert h using 1
      · funext t
        simp only [Pi.inv_apply, one_div]
      · rw [logitL_apply]
        field_simp
        ring
    have h := hd.comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    convert h using 1
    · funext l'
      simp only [truncTauFlat, Fin.snoc_last, Function.comp_apply, logitL_apply, trunc_e_dot]
    · ext h'
      simp only [truncJ, Fin.snoc_last, logitL_apply, trunc_snoc_dot,
        zero_dotProduct, zero_add, _root_.smul_apply, smul_eq_mul, trunc_e_dot]
  | cast i =>
    have hi : HasFDerivAt (fun l : Fin (K + 1) → ℝ => Pi.single (Fin.castSucc i) 1 ⬝ᵥ l)
        (logitL (Pi.single (Fin.castSucc i) 1)) l := (logitL _).hasFDerivAt
    have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹)
        ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹) • logitL (truncE K)) l :=
      (hasDerivAt_inv he).comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    have h := hi.mul hinv
    convert h using 1
    · funext l'
      simp only [truncTauFlat, Fin.snoc_castSucc, single_dotProduct, one_mul, trunc_e_dot,
        div_eq_mul_inv, Pi.mul_apply]
    · ext h'
      simp only [truncJ, Fin.snoc_castSucc, logitL_apply, trunc_snoc_dot,
        smul_dotProduct, single_dotProduct, one_mul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, trunc_e_dot, Fin.init]
      field_simp
      ring

end Hayashi.MaximumLikelihoodExamples
