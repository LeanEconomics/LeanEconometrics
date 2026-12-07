/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Censoring

/-!
# The Tobit estimator (Hansen, §27.5, pp. 857–858)

The Tobit model is Hayashi's (§8.3) with censoring point `c = 0`; the density, likelihood,
reparameterisation and concavity are proved there (Hayashi Ch 8 `Tobit`) and are restated here
as Hansen's corollaries (proposal decision 1).

* `tobitCdf`, `tobit_cdf`: the mixed distribution function `F(y | x) = 0` for `y < 0` and
  `Φ((y − x'β)/σ)` for `y ≥ 0`.
* `hansenTobitDens`, `tobit_dens_eq`, `tobit_density`: the density
  `f(y | x) = Φ(−x'β/σ)^{1{y = 0}}[σ⁻¹φ((y − x'β)/σ)]^{1{y > 0}}` with respect to Lebesgue measure
  on `(0, ∞)` plus a unit atom at `0` (footnote 3; Hayashi `eq_8_3_6`).
* `tobitLik`, `tobit_loglik`: the log likelihood
  `ℓₙ(β, σ²) = Σ_{Yᵢ=0} log Φ(−Xᵢ'β/σ) − ½Σ_{Yᵢ>0}(log(2πσ²) + σ⁻²(Yᵢ − Xᵢ'β)²)` is the sum of the
  log densities (Hayashi `eq_8_3_8`).
* `olsenLik`, `eq_27_5`: Olsen's reparameterisation `γ = β/σ`, `ν = 1/σ` (27.5);
  `tobit_olsen_eq_hayashi`: (27.5) is Hayashi's (8.3.10) with `c = 0`.
* `tobit_olsen_concave`: (27.5) is globally concave in `(γ, ν)` on `ν > 0` (Hayashi
  `tobit_concave`, Olsen 1978).
* The Hessian of the first term: `tobit_hasFDerivAt_logcdf`, `tobit_hasFDerivAt_score`
  (`∂²/∂γ∂γ' log Φ(−x'γ) = xx'λ'(−x'γ)`), `tobitHess`, `tobit_hess_quad`
  (`h'Hh = Σ_{Yᵢ=0} λ'(−Xᵢ'γ)(Xᵢ'h)²`), `tobit_hess_nsd` (negative semidefinite since `λ' < 0`),
  `tobit_hess_nd` (negative definite when the regressors of the censored observations span `ℝᵏ`),
  and `tobit_hess_nd_printed_false`: the printed "negative definite" fails without that condition
  (corrections).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, p. 857: the Tobit distribution function `F(y | x) = 0` for `y < 0`,
`Φ((y − x'β)/σ)` for `y ≥ 0`. -/
noncomputable def tobitCdf (σ μ y : ℝ) : ℝ := if y < 0 then 0 else normCDF ((y - μ) / σ)

/-- **Hansen, §27.5**, p. 857: the censored variable `Y = max(Y*, 0)`, `Y* | X = x ~ N(x'β, σ²)`,
has distribution function `F(y | x)`: `P[Y ≤ y] = 0` for `y < 0` and `Φ((y − x'β)/σ)` for
`y ≥ 0`. -/
theorem tobit_cdf {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) (y : ℝ) :
    P.real {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = tobitCdf √(v : ℝ) (x ⬝ᵥ β) y := by
  have hY := cens_hasLaw_latent he x β
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  unfold tobitCdf
  split_ifs with hy
  · have : {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (cens_le _).2
    rw [this, measureReal_empty]
  · have : {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic y := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, censY, max_le_iff,
        and_iff_left_iff_imp]
      intro _
      exact not_lt.1 hy
    rw [this, ← map_measureReal_apply hYm measurableSet_Iic, hY.map_eq, tn_prob_Iic _ hv]

/-- Hansen, p. 857: the Tobit density
`f(y | x) = Φ(−x'β/σ)^{1{y = 0}}[σ⁻¹φ((y − x'β)/σ)]^{1{y > 0}}`. -/
noncomputable def hansenTobitDens (σ μ y : ℝ) : ℝ :=
  normCDF (-μ / σ) ^ (if y = 0 then 1 else 0) *
    (σ⁻¹ * normPDF ((y - μ) / σ)) ^ (if 0 < y then 1 else 0)

/-- Hansen's density is Hayashi's (8.3.6) with `c = 0` on the support `y ≥ 0`. -/
theorem tobit_dens_eq {k : ℕ} (x β : Fin k → ℝ) (σ2 : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    hansenTobitDens √σ2 (x ⬝ᵥ β) y = tobitDens 0 (y, x) (β, σ2) := by
  unfold hansenTobitDens tobitDens
  rcases hy.lt_or_eq with h | h
  · simp [h, h.ne']
  · subst h
    simp [zero_sub, neg_div]

/-- **Hansen, §27.5**, p. 857 and footnote 3: the law of `Y = max(Y*, 0)` has density
`f(y | x)` with respect to Lebesgue measure on `(0, ∞)` plus a unit atom at `0`: for every
nonnegative measurable `g`, `E g(Y) = ∫ f(y | x)g(y) d(λ|(0,∞) + δ₀)(y)` (Hayashi `eq_8_3_6`). -/
theorem tobit_density {k : ℕ} (x β : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t, g (censY t) ∂(gaussianReal (x ⬝ᵥ β) σ2.toNNReal) =
      ∫⁻ y, ENNReal.ofReal (hansenTobitDens √σ2 (x ⬝ᵥ β) y) * g y
        ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) := by
  have h := eq_8_3_6 (θ := (β, σ2)) 0 x hσ hg
  simp only at h
  rw [show (fun t ↦ g (censY t)) = fun t ↦ g (max t 0) from rfl, h,
    lintegral_add_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    tobit_dens_eq x β σ2 le_rfl]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [tobit_dens_eq x β σ2 (le_of_lt hy)]

/-- **Hansen, §27.5**, p. 857: the Tobit log likelihood
`ℓₙ(β, σ²) = Σ_{Yᵢ=0} log Φ(−Xᵢ'β/σ) − ½ Σ_{Yᵢ>0}(log(2πσ²) + σ⁻²(Yᵢ − Xᵢ'β)²)`. -/
noncomputable def tobitLik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ2 : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), Real.log (normCDF (-(X i ⬝ᵥ β) / √σ2)) -
    (1 / 2) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
      (Real.log (2 * Real.pi * σ2) + (Y i - X i ⬝ᵥ β) ^ 2 / σ2)

/-- **Hansen, §27.5**, p. 857: for censored data (`Yᵢ ≥ 0`), `ℓₙ(β, σ²) = Σᵢ log f(Yᵢ | Xᵢ)`
(Hayashi `eq_8_3_8`, `eq_8_3_9`). -/
theorem tobit_loglik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (hY : ∀ i, 0 ≤ Y i)
    (β : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∑ i ∈ Finset.range n, Real.log (hansenTobitDens √σ2 (X i ⬝ᵥ β) (Y i)) =
      tobitLik Y X n β σ2 := by
  have h1 : ∀ i, Real.log (hansenTobitDens √σ2 (X i ⬝ᵥ β) (Y i)) =
      tobitLogF 0 (Y i, X i) (β, σ2) := fun i ↦ by
    rw [tobit_dens_eq (X i) β σ2 (hY i), eq_8_3_8 0 _ (θ := (β, σ2)) hσ]
  simp_rw [h1]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ 0 < Y i), add_comm]
  unfold tobitLik
  have hf : (Finset.range n).filter (fun i ↦ ¬ 0 < Y i) =
      (Finset.range n).filter (fun i ↦ Y i = 0) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, le_antisymm b (hY i)⟩, fun ⟨a, b⟩ ↦ ⟨a, b.le⟩⟩
  rw [hf, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : Y i = 0 := (Finset.mem_filter.1 hi).2
    simp only [tobitLogF, h0, lt_irrefl, ↓reduceIte, zero_sub, neg_div]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : 0 < Y i := (Finset.mem_filter.1 hi).2
    simp only [tobitLogF, h0, ↓reduceIte, nrLogF]
    rw [Real.log_mul (by positivity) hσ.ne']
    ring

/-- **Hansen, (27.5)**, p. 858: Olsen's reparameterised log likelihood
`ℓₙ(γ, ν) = Σ_{Yᵢ=0} log Φ(−Xᵢ'γ) + Σ_{Yᵢ>0} log(ν/√(2π)) − ½ Σ_{Yᵢ>0}(Yᵢν − Xᵢ'γ)²`. -/
noncomputable def olsenLik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ)
    (ν : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), Real.log (normCDF (-(X i ⬝ᵥ γ))) +
    ∑ _i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), Real.log (ν / √(2 * Real.pi)) +
    (-(1 / 2)) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), (Y i * ν - X i ⬝ᵥ γ) ^ 2

/-- **Hansen, (27.5)**, p. 858: with `γ = β/σ` and `ν = 1/σ`, `ℓₙ(β, σ²) = ℓₙ(γ, ν)`. -/
theorem eq_27_5 {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) {σ : ℝ}
    (hσ : 0 < σ) : tobitLik Y X n β (σ ^ 2) = olsenLik Y X n (σ⁻¹ • β) σ⁻¹ := by
  unfold tobitLik olsenLik
  have hs : √(σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have hdot : ∀ x : Fin k → ℝ, x ⬝ᵥ (σ⁻¹ • β) = x ⬝ᵥ β / σ := fun x ↦ by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  simp only [hs, hdot, neg_div]
  have h2π : 0 < 2 * Real.pi := by positivity
  rw [sub_eq_add_neg, add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (inv_pos.2 hσ).ne' (Real.sqrt_pos.2 h2π).ne', Real.log_inv,
    Real.log_mul h2π.ne' (by positivity), Real.log_sqrt h2π.le, Real.log_pow]
  field_simp
  push_cast
  ring

/-- (27.5) is Hayashi's reparameterised Tobit log likelihood (8.3.10) with `c = 0`, in Hayashi's
parameter `λ = (γ', ν)'` (`Fin.init λ = γ`, `λ_last = ν`). -/
theorem tobit_olsen_eq_hayashi {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (hY : ∀ i, 0 ≤ Y i) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) :
    olsenLik Y X n (Fin.init l) (l (Fin.last k)) =
      ∑ i ∈ Finset.range n, tobitLogFt 0 (Y i, X i) l := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ 0 < Y i)]
  have hf : (Finset.range n).filter (fun i ↦ ¬ 0 < Y i) =
      (Finset.range n).filter (fun i ↦ Y i = 0) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, le_antisymm b (hY i)⟩, fun ⟨a, b⟩ ↦ ⟨a, b.le⟩⟩
  rw [hf]
  unfold olsenLik
  have h1 : ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), tobitLogFt 0 (Y i, X i) l =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
        Real.log (normCDF (-(X i ⬝ᵥ Fin.init l))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : Y i = 0 := (Finset.mem_filter.1 hi).2
    simp only [tobitLogFt, h0, lt_irrefl, ↓reduceIte, mul_zero, zero_sub]
  have h2 : ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), tobitLogFt 0 (Y i, X i) l =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
        (Real.log (l (Fin.last k) / √(2 * Real.pi)) +
          (-(1 / 2)) * (Y i * l (Fin.last k) - X i ⬝ᵥ Fin.init l) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : 0 < Y i := (Finset.mem_filter.1 hi).2
    simp only [tobitLogFt, h0, ↓reduceIte, nrLogFt]
    have h2π : 0 < 2 * Real.pi := by positivity
    rw [Real.log_div hl.ne' (Real.sqrt_pos.2 h2π).ne', Real.log_sqrt h2π.le]
    ring
  rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Hansen, §27.5**, p. 858 (Olsen 1978): the reparameterised log likelihood (27.5) is globally
concave in `(γ, ν)` on `ν > 0`, in Hayashi's coordinates `λ = (γ', ν)'` (Hayashi
`tobit_concave`). -/
theorem tobit_olsen_concave {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (hY : ∀ i, 0 ≤ Y i) :
    ConcaveOn ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)}
      (fun l ↦ olsenLik Y X n (Fin.init l) (l (Fin.last k))) := by
  have hΛ : Convex ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last k)).isLinear
  have hsum : ∀ m, ConcaveOn ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)}
      (fun l ↦ ∑ i ∈ Finset.range m, tobitLogFt 0 (Y i, X i) l) := by
    intro m
    induction m with
    | zero => simpa using concaveOn_const (0 : ℝ) hΛ
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (tobit_concave 0 (Y m, X m))
  exact (hsum n).congr fun l hl ↦ (tobit_olsen_eq_hayashi Y X n hY hl).symm

/-- The derivative of Hansen's Mills ratio, `λ'(t) = −λ(t)(t + λ(t))` (F3
`mills_hasDerivAt_lower`). -/
noncomputable def millsLowerDeriv (t : ℝ) : ℝ := -(millsLower t * (t + millsLower t))

/-- Hansen, p. 858: `λ'(u) < 0` (F3 `mills_lower_factor`). -/
theorem tobit_millsLowerDeriv_neg (t : ℝ) : millsLowerDeriv t < 0 := by
  unfold millsLowerDeriv
  linarith [(mills_lower_factor t).1]

/-- Hansen, p. 858: the gradient of the first term of (27.5) for one censored observation,
`∂/∂γ log Φ(−x'γ) = −xλ(−x'γ)`. -/
theorem tobit_hasFDerivAt_logcdf {k : ℕ} (x γ : Fin k → ℝ) :
    HasFDerivAt (fun γ ↦ Real.log (normCDF (-(x ⬝ᵥ γ))))
      ((-millsLower (-(x ⬝ᵥ γ))) • logitL x) γ := by
  have hl : HasFDerivAt (fun γ : Fin k → ℝ ↦ -(x ⬝ᵥ γ)) (-logitL x) γ :=
    (logitL x).hasFDerivAt.neg
  have h := (mills_hasDerivAt_logCdf (-(x ⬝ᵥ γ))).comp_hasFDerivAt γ hl
  exact h.congr_fderiv (by rw [smul_neg, ← neg_smul])

/-- Hansen, p. 858: the Hessian of the first term of (27.5) for one censored observation,
row `j`: `∂/∂γ (−x_jλ(−x'γ)) = λ'(−x'γ)x_j x'`, i.e. `∂²/∂γ∂γ' log Φ(−x'γ) = xx'λ'(−x'γ)`. -/
theorem tobit_hasFDerivAt_score {k : ℕ} (x γ : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (fun γ ↦ -millsLower (-(x ⬝ᵥ γ)) * x j)
      ((millsLowerDeriv (-(x ⬝ᵥ γ)) * x j) • logitL x) γ := by
  have hl : HasFDerivAt (fun γ : Fin k → ℝ ↦ -(x ⬝ᵥ γ)) (-logitL x) γ :=
    (logitL x).hasFDerivAt.neg
  have hd : HasDerivAt (fun t ↦ -millsLower t * x j) (-millsLowerDeriv (-(x ⬝ᵥ γ)) * x j)
      (-(x ⬝ᵥ γ)) := by
    simpa [millsLowerDeriv] using (mills_hasDerivAt_lower (-(x ⬝ᵥ γ))).neg.mul_const (x j)
  have h := hd.comp_hasFDerivAt γ hl
  exact h.congr_fderiv (by rw [smul_neg, ← neg_smul, neg_mul, neg_neg])

/-- Hansen, p. 858: the Hessian of `Σ_{Yᵢ=0} log Φ(−Xᵢ'γ)`, `Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)`. -/
noncomputable def tobitHess {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
    millsLowerDeriv (-(X i ⬝ᵥ γ)) • vecMulVec (X i) (X i)

/-- The quadratic form of the Hessian: `h'Hh = Σ_{Yᵢ=0} λ'(−Xᵢ'γ)(Xᵢ'h)²`. -/
theorem tobit_hess_quad {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ h : Fin k → ℝ) :
    h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) = ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
      millsLowerDeriv (-(X i ⬝ᵥ γ)) * (X i ⬝ᵥ h) ^ 2 := by
  unfold tobitHess
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm h (X i)]
  ring

/-- **Hansen, §27.5**, p. 858, corrected: the Hessian `Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)` of the first term of
(27.5) is negative semidefinite (since `λ' < 0`), so the first term is concave. -/
theorem tobit_hess_nsd {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ h : Fin k → ℝ) :
    h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) ≤ 0 := by
  rw [tobit_hess_quad]
  exact Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (tobit_millsLowerDeriv_neg _).le (sq_nonneg _)

/-- **Hansen, §27.5**, p. 858, corrected: the Hessian is negative definite when the regressors of
the censored observations span `ℝᵏ` (no `h ≠ 0` is orthogonal to all of them). -/
theorem tobit_hess_nd {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ)
    (hspan : ∀ h : Fin k → ℝ, h ≠ 0 →
      ∃ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), X i ⬝ᵥ h ≠ 0)
    {h : Fin k → ℝ} (hh : h ≠ 0) : h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) < 0 := by
  rw [tobit_hess_quad]
  obtain ⟨i, hi, hne⟩ := hspan h hh
  exact Finset.sum_neg' (fun j _ ↦
    mul_nonpos_of_nonpos_of_nonneg (tobit_millsLowerDeriv_neg _).le (sq_nonneg _))
    ⟨i, hi, mul_neg_of_neg_of_pos (tobit_millsLowerDeriv_neg _)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))⟩

/-- **Hansen, §27.5**, p. 858, the printed claim is false in general: "`Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)` is
negative definite". With one uncensored observation (`n = 1`, `Y₀ = 1`) the sum is empty and the
Hessian is zero. -/
theorem tobit_hess_nd_printed_false :
    ¬ ∀ (Y : ℕ → ℝ) (X : ℕ → Fin 1 → ℝ) (n : ℕ) (γ h : Fin 1 → ℝ), h ≠ 0 →
      h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) < 0 := by
  intro H
  have := H (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 (fun _ ↦ 1) (fun h ↦ by simpa using congrFun h 0)
  rw [tobit_hess_quad] at this
  have he : (Finset.range 1).filter (fun i ↦ (fun _ ↦ (1 : ℝ)) i = 0) = ∅ := by
    ext i
    simp
  rw [he, Finset.sum_empty] at this
  exact lt_irrefl _ this

end Hansen.CensoringSelection
