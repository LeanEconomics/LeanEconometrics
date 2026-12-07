/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.JamesStein
import HANModelSelection.NoncentralDensity
import EMFSamplingDistributions.NoncentralMixture

/-!
# Bock's identities and the MSE of post-model-selection estimators

Hansen, *Econometrics* (2022), §28.16, p. 891 (Theorem 28.10) and §28.32, pp. 918–919 ((28.37),
Theorem 28.17 = Bock (1975), (28.38)–(28.40)).

**Method.** For `X ~ N(θ, I_K)` and a coordinate `j`, the measures `B ↦ E[Xⱼ⁺1{X'X ∈ B}]` and
`B ↦ E[Xⱼ⁻1{X'X ∈ B}]` (`bockMeas`) are compared through moment generating functions: by the
exponential tilt of F3 (`ncm_pi_coord`), `E[Xⱼe^{tX'X}] = θⱼ E e^{tQ_{K+2}}`, so
`B ↦ E[Xⱼ1{X'X ∈ B}]` is `θⱼ` times the law of `Q_{K+2} ~ χ²_{K+2}(λ)` (`bock_measure`). This
replaces Hansen's route through the series (28.41) and the decomposition `X'X = Xⱼ² + J`.

Proved:
* **(28.37)**: `X'X` has the density `f_K(x, λ)` of `NoncentralDensity` (`eq_28_37`, via F3
  `ncm_density`; `chiDens` is the gamma density, `bock_chiDens_eq`);
* **(28.38)**: `E[Xⱼh(X'X)] = θⱼE[h(Q_{K+2})]` for bounded measurable `h` (`eq_28_38`), and the
  sign form `θⱼE[Xⱼψ(X'X)] ≥ 0` for every measurable `ψ ≥ 0` with `Xⱼψ(X'X)` integrable
  (`bock_sign`);
* **(28.39)**: `E[X'X h(X'X)] = K E[h(Q_{K+2})] + λE[h(Q_{K+4})]` (`eq_28_39`, from
  Theorem 28.16 at the level of laws, F3 `ncm_withDensity_id`);
* **(28.40)**: `E[Z g(Z²)] = μE[g(Q₃)]` for `Z ~ N(μ, 1)` (`eq_28_40`);
* **Theorem 28.10**: the MSE of `θ̂_pms = θ̂1{θ̂'θ̂ > c}` is
  `K + (2λ − K)F_{K+2}(c, λ) − λF_{K+4}(c, λ)` (`pmsEst`, `bock_pms_mse`, `theorem_28_10`).

Hansen's "for any function `h`" is read as bounded measurable `h` (corrections 16).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions
open scoped ENNReal

/-- The noncentral moment generating function steps by `(1 − 2t)⁻¹` with two more degrees of
freedom. -/
theorem bock_mgf_succ (K : ℕ) (lam : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    ncmMgf (K + 2) lam t = (1 - 2 * t)⁻¹ * ncmMgf K lam t := by
  have hs : 0 < 1 - 2 * t := by linarith
  rw [ncmMgf, ncmMgf, ncm_rpow_half _ ht, ncm_rpow_half _ ht, pow_add, inv_pow (√(1 - 2 * t)) 2,
    Real.sq_sqrt hs.le]
  ring

/-- The law of `X'X` weighted by `f(X)⁺`: the image under `S` of `N(θ, I)` with density `f⁺`. -/
noncomputable def bockMeas {K : ℕ} (θ : Fin K → ℝ) (f : (Fin K → ℝ) → ℝ) : Measure ℝ :=
  ((jsGauss θ).withDensity fun x ↦ ENNReal.ofReal (f x)).map jsS

/-- Integrals against `bockMeas`: `∫ g d(bockMeas θ f) = E[f(X)⁺ g(X'X)]`. -/
theorem bock_integral {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(bockMeas θ f) = ∫ x, max (f x) 0 * g (jsS x) ∂(jsGauss θ) := by
  rw [bockMeas, integral_map js_measurable_S.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- Integrability against `bockMeas`. -/
theorem bock_integrable_iff {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (bockMeas θ f) ↔
      Integrable (fun x ↦ max (f x) 0 * g (jsS x)) (jsGauss θ) := by
  rw [bockMeas, integrable_map_measure hg.aestronglyMeasurable js_measurable_S.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp_def]

/-- Lower integrals against `bockMeas`. -/
theorem bock_lintegral {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(bockMeas θ f) = ∫⁻ x, ENNReal.ofReal (f x) * g (jsS x) ∂(jsGauss θ) := by
  rw [bockMeas, lintegral_map hg js_measurable_S]
  exact lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (hg.comp js_measurable_S)

/-- `bockMeas θ f` is a finite measure when `f` is integrable. -/
theorem bock_isFinite {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ}
    (hf : Integrable f (jsGauss θ)) : IsFiniteMeasure (bockMeas θ f) := by
  have := isFiniteMeasure_withDensity_ofReal hf.2
  rw [bockMeas]
  infer_instance

/-- Coordinates of `N(θ, I)` are integrable. -/
theorem bock_integrable_coord {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) :
    Integrable (fun x : Fin K → ℝ ↦ x j) (jsGauss θ) := by
  have := (ncm_pi_coord θ (t := 0) (by norm_num) j).1
  simp only [zero_mul, Real.exp_zero, mul_one] at this
  exact this

/-- The tilted coordinate moments in the notation of the James–Stein module: for `t < 1/2`,
`|Xⱼ|e^{tX'X}` is integrable and `E[Xⱼe^{tX'X}] = θⱼ·E e^{tQ_{K+2}}`, `Q_{K+2} ~ χ²_{K+2}(λ)`. -/
theorem bock_coord_exp {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ |x j| * Real.exp (t * jsS x)) (jsGauss θ) ∧
    ∫ x, x j * Real.exp (t * jsS x) ∂(jsGauss θ) = θ j * ncmMgf (K + 2) (jsS θ) t := by
  obtain ⟨-, h2, h3⟩ := ncm_pi_coord θ ht j
  simp only [Fintype.card_fin] at h3
  refine ⟨h2, ?_⟩
  change ∫ x, x j * Real.exp (t * ∑ i, x i ^ 2) ∂(jsGauss θ) = _
  rw [jsGauss, h3, bock_mgf_succ _ _ ht]
  change θ j / (1 - 2 * t) * ncmMgf K (jsS θ) t = _
  ring

/-- The moment generating function of `bockMeas θ f` for `|f(x)| ≤ |xⱼ|`, `t < 1/2`. -/
theorem bock_exp {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∀ x, |f x| ≤ |x j|) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun y ↦ Real.exp (t * y)) (bockMeas θ f) ∧
    ∫ y, Real.exp (t * y) ∂(bockMeas θ f) =
      ∫ x, max (f x) 0 * Real.exp (t * jsS x) ∂(jsGauss θ) := by
  have hg : Measurable fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
  refine ⟨(bock_integrable_iff θ hf hg).2 ?_, bock_integral θ hf hg⟩
  refine (bock_coord_exp θ j ht).1.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((hf.max measurable_const).mul (hg.comp js_measurable_S)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hfb x)) (abs_nonneg _)

/-- **Bock's identity (28.38)** at the level of laws (Hansen, Theorem 28.17, p. 918): for
`X ~ N(θ, I_K)` and each coordinate `j`, with `Q_{K+2} ~ χ²_{K+2}(λ)`, `λ = θ'θ`,
`E[Xⱼ⁺1{X'X ∈ ·}] + θⱼ⁻P(Q_{K+2} ∈ ·) = E[Xⱼ⁻1{X'X ∈ ·}] + θⱼ⁺P(Q_{K+2} ∈ ·)`; that is, the
signed measure `B ↦ E[Xⱼ1{X'X ∈ B}]` is `θⱼ` times the law of `Q_{K+2}`. (Proof: both sides
have the moment generating function computed from `ncm_pi_coord`.) -/
theorem bock_measure {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) :
    bockMeas θ (fun x ↦ x j) + ENNReal.ofReal (-θ j) • ncChiSq (K + 2) (jsS θ) =
      bockMeas θ (fun x ↦ -x j) + ENNReal.ofReal (θ j) • ncChiSq (K + 2) (jsS θ) := by
  have hQ := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have hi := bock_integrable_coord θ j
  have h1 := bock_isFinite θ hi
  have hin : Integrable (fun x : Fin K → ℝ ↦ -x j) (jsGauss θ) := hi.neg
  have h2 := bock_isFinite θ hin
  have hfin : ∀ (A : Measure ℝ) [IsFiniteMeasure A] (c : ℝ),
      IsFiniteMeasure (A + ENNReal.ofReal c • ncChiSq (K + 2) (jsS θ)) := fun A _ c ↦
    ⟨by
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩
  have := hfin (bockMeas θ fun x ↦ x j) (-θ j)
  have := hfin (bockMeas θ fun x ↦ -x j) (θ j)
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hp : ∀ t : ℝ, t < 1 / 2 → ∀ (σ : ℝ) (f : (Fin K → ℝ) → ℝ), Measurable f →
      (∀ x, |f x| ≤ |x j|) →
      Integrable (fun y ↦ Real.exp (t * y))
        (bockMeas θ f + ENNReal.ofReal σ • ncChiSq (K + 2) (jsS θ)) ∧
      mgf id (bockMeas θ f + ENNReal.ofReal σ • ncChiSq (K + 2) (jsS θ)) t =
        (∫ x, max (f x) 0 * Real.exp (t * jsS x) ∂(jsGauss θ)) +
          max σ 0 * ncmMgf (K + 2) (jsS θ) t := by
    intro t ht σ f hf hfb
    obtain ⟨hA, hAv⟩ := bock_exp θ j hf hfb ht
    obtain ⟨hQi, hQv⟩ := ncm_mgf (k := K + 2) (by omega) (js_S_nonneg θ) ht
    have hQs := hQi.smul_measure (c := ENNReal.ofReal σ) ENNReal.ofReal_ne_top
    refine ⟨hA.add_measure hQs, ?_⟩
    rw [mgf]
    simp only [id_eq]
    rw [integral_add_measure hA hQs, integral_smul_measure, hAv, ENNReal.toReal_ofReal',
      smul_eq_mul]
    rw [mgf] at hQv
    simp only [id_eq] at hQv
    rw [hQv]
  refine chisq_ext_of_mgf (δ := 1 / 2) (by norm_num)
    (fun t ht ↦ (hp t ht.2 _ _ hmj fun x ↦ le_rfl).1)
    (fun t ht ↦ (hp t ht.2 _ _ hmn fun x ↦ by rw [abs_neg]).1) (fun t ht ↦ ?_)
  rw [(hp t ht.2 _ _ hmj fun x ↦ le_rfl).2, (hp t ht.2 _ _ hmn fun x ↦ by rw [abs_neg]).2]
  obtain ⟨hb, hv⟩ := bock_coord_exp θ j ht.2
  have hm : Measurable fun x : Fin K → ℝ ↦ Real.exp (t * jsS x) := by
    have := js_measurable_S (K := K); fun_prop
  have hi1 : Integrable (fun x : Fin K → ℝ ↦ max (x j) 0 * Real.exp (t * jsS x)) (jsGauss θ) :=
    hb.mono' ((hmj.max measurable_const).mul hm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        (Real.exp_pos _).le)
  have hi2 : Integrable (fun x : Fin K → ℝ ↦ max (-x j) 0 * Real.exp (t * jsS x)) (jsGauss θ) :=
    hb.mono' ((hmn.max measurable_const).mul hm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
        (Real.exp_pos _).le)
  have hdiff : (∫ x, max (x j) 0 * Real.exp (t * jsS x) ∂(jsGauss θ)) -
      ∫ x, max (-x j) 0 * Real.exp (t * jsS x) ∂(jsGauss θ) = θ j * ncmMgf (K + 2) (jsS θ) t := by
    rw [← integral_sub hi1 hi2, ← hv]
    congr 1; funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hθ : θ j + max (-θ j) 0 = max (θ j) 0 := by
    rcases le_total 0 (θ j) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have : max (θ j) 0 * ncmMgf (K + 2) (jsS θ) t =
      θ j * ncmMgf (K + 2) (jsS θ) t + max (-θ j) 0 * ncmMgf (K + 2) (jsS θ) t := by
    rw [← hθ]; ring
  linarith

/-- A bounded measurable function is integrable against `bockMeas θ (±xⱼ)` and `χ²_r(λ)`. -/
theorem bock_integrable_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] {h : ℝ → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : ∀ y, |h y| ≤ C) : Integrable h μ :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact hC y)

/-- **Bock's identity (28.38)** (Hansen, Theorem 28.17, p. 918), row `j`: for `X ~ N(θ, I_K)`
and any bounded measurable `h`, `E[Xⱼh(X'X)] = θⱼE[h(Q_{K+2})]` with `Q_{K+2} ~ χ²_{K+2}(λ)`,
`λ = θ'θ`. (Hansen's "any function `h`" needs the expectations to exist; corrections 16.) -/
theorem eq_28_38 {K : ℕ} (θ : Fin K → ℝ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (j : Fin K) :
    ∫ x, x j * h (jsS x) ∂(jsGauss θ) = θ j * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) := by
  have hQ := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have := js_isProb θ
  have hi := bock_integrable_coord θ j
  have hin : Integrable (fun x : Fin K → ℝ ↦ -x j) (jsGauss θ) := hi.neg
  have h1 := bock_isFinite θ hi
  have h2 := bock_isFinite θ hin
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hQi : Integrable h (ncChiSq (K + 2) (jsS θ)) := bock_integrable_bdd hh hC
  have e := congrArg (fun μ ↦ ∫ y, h y ∂μ) (bock_measure θ j)
  rw [integral_add_measure (bock_integrable_bdd hh hC) (hQi.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (bock_integrable_bdd hh hC) (hQi.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, bock_integral θ hmj hh,
    bock_integral θ hmn hh, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', smul_eq_mul,
    smul_eq_mul] at e
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hS := js_measurable_S (K := K)
  have hb : Integrable (fun x : Fin K → ℝ ↦ C * |x j|) (jsGauss θ) := hi.abs.const_mul C
  have hi1 : Integrable (fun x : Fin K → ℝ ↦ max (x j) 0 * h (jsS x)) (jsGauss θ) :=
    hb.mono' ((hmj.max measurable_const).mul (hh.comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
        exact mul_le_mul (hC _) (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hC0)
  have hi2 : Integrable (fun x : Fin K → ℝ ↦ max (-x j) 0 * h (jsS x)) (jsGauss θ) :=
    hb.mono' ((hmn.max measurable_const).mul (hh.comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
        exact mul_le_mul (hC _) (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) hC0)
  have hdiff : ∫ x, x j * h (jsS x) ∂(jsGauss θ) =
      (∫ x, max (x j) 0 * h (jsS x) ∂(jsGauss θ)) -
        ∫ x, max (-x j) 0 * h (jsS x) ∂(jsGauss θ) := by
    rw [← integral_sub hi1 hi2]
    congr 1; funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hθ : θ j + max (-θ j) 0 = max (θ j) 0 := by
    rcases le_total 0 (θ j) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have : max (θ j) 0 * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) =
      θ j * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) +
        max (-θ j) 0 * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) := by
    rw [← hθ]; ring
  linarith

/-- The sign argument behind Theorems 28.13–28.15: for `X ~ N(θ, I_K)` and any measurable
`ψ ≥ 0` with `Xⱼψ(X'X)` integrable, `θⱼE[Xⱼψ(X'X)] ≥ 0` (from Bock's identity (28.38) in the
form `bock_measure`; no monotonicity of `ψ` is needed). -/
theorem bock_sign {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ y, 0 ≤ ψ y) (hint : Integrable (fun x ↦ x j * ψ (jsS x)) (jsGauss θ)) :
    0 ≤ θ j * ∫ x, x j * ψ (jsS x) ∂(jsGauss θ) := by
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hg : Measurable fun y ↦ ENNReal.ofReal (ψ y) := hψ.ennreal_ofReal
  have e := congrArg (fun μ ↦ ∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) (bock_measure θ j)
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, bock_lintegral θ hmj hg, bock_lintegral θ hmn hg] at e
  simp only [smul_eq_mul, ← ENNReal.ofReal_mul' (hψ0 _), neg_mul] at e
  set A := ∫⁻ x, ENNReal.ofReal (x j * ψ (jsS x)) ∂(jsGauss θ)
  set B := ∫⁻ x, ENNReal.ofReal (-(x j * ψ (jsS x))) ∂(jsGauss θ)
  set L := ∫⁻ y, ENNReal.ofReal (ψ y) ∂(ncChiSq (K + 2) (jsS θ))
  have hfin : ∀ f : (Fin K → ℝ) → ℝ, Integrable f (jsGauss θ) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂(jsGauss θ) ≠ ⊤ := fun f hf ↦ by
    refine ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hA : A ≠ ⊤ := hfin _ hint
  have hB : B ≠ ⊤ := hfin _ hint.neg
  have hval : ∫ x, x j * ψ (jsS x) ∂(jsGauss θ) = A.toReal - B.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [hval]
  rcases le_total 0 (θ j) with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul, add_zero] at e
    have hBA : B ≤ A := by rw [e]; exact le_self_add
    have := ENNReal.toReal_mono hA hBA
    exact mul_nonneg h (by linarith)
  · rw [ENNReal.ofReal_of_nonpos h, zero_mul, add_zero] at e
    have hAB : A ≤ B := by rw [← e]; exact le_self_add
    have := ENNReal.toReal_mono hB hAB
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

/-- **Bock's identity (28.39)** (Hansen, Theorem 28.17, p. 918): for `X ~ N(θ, I_K)`, `K ≥ 1`,
and any bounded measurable `h`, `E[X'X h(X'X)] = K E[h(Q_{K+2})] + λE[h(Q_{K+4})]`,
`Q_r ~ χ²_r(λ)`, `λ = θ'θ` (via Theorem 28.16 at the level of laws, F3 `ncm_withDensity_id`). -/
theorem eq_28_39 {K : ℕ} (hK : 0 < K) (θ : Fin K → ℝ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) :
    ∫ x, jsS x * h (jsS x) ∂(jsGauss θ) =
      K * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) + jsS θ * ∫ y, h y ∂(ncChiSq (K + 4) (jsS θ)) := by
  have h2 := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have h4 := nc_isProbabilityMeasure (K + 4) (jsS θ)
  have hS := js_measurable_S (K := K)
  have e1 : ∫ x, jsS x * h (jsS x) ∂(jsGauss θ) = ∫ y, y * h y ∂(ncChiSq K (jsS θ)) := by
    have hm : Measurable fun y : ℝ ↦ y * h y := measurable_id.mul hh
    rw [← js_map_S, integral_map hS.aemeasurable hm.aestronglyMeasurable]
  have e2 : ∫ y, y * h y ∂(ncChiSq K (jsS θ)) =
      ∫ y, h y ∂((ncChiSq K (jsS θ)).withDensity fun y ↦ ENNReal.ofReal y) := by
    rw [integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [js_nc_ae_nonneg K (jsS θ)] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
  rw [e1, e2, ncm_withDensity_id hK (js_S_nonneg θ),
    integral_add_measure ((bock_integrable_bdd hh hC).smul_measure ENNReal.ofReal_ne_top)
      ((bock_integrable_bdd hh hC).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (Nat.cast_nonneg K),
    ENNReal.toReal_ofReal (js_S_nonneg θ), smul_eq_mul, smul_eq_mul]

/-- **Hansen, (28.40)**, p. 918: for `Z ~ N(μ, 1)` and any bounded measurable `g`,
`E[Z g(Z²)] = μ E[g(Q₃)]` with `Q₃ ~ χ²₃(μ²)` (the case `K = 1` of (28.38)). -/
theorem eq_28_40 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal μ 1) P) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) :
    ∫ ω, Z ω * g (Z ω ^ 2) ∂P = μ * ∫ y, g y ∂(ncChiSq 3 (μ ^ 2)) := by
  have hF : Measurable fun z : ℝ ↦ z * g (z ^ 2) := measurable_id.mul (hg.comp (by fun_prop))
  have e1 := hZ.integral_comp hF.aestronglyMeasurable
  simp only [Function.comp_def] at e1
  rw [e1]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal μ 1) 0
  rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable hF.aestronglyMeasurable]
  have h := eq_28_38 (fun _ : Fin 1 ↦ μ) hg hC 0
  have hS : ∀ x : Fin 1 → ℝ, jsS x = x 0 ^ 2 := fun x ↦ by simp [jsS]
  simp only [hS] at h
  exact h

/-- Hansen's `χ²_r` density formula `chiDens` (p. 918) is Mathlib's gamma density with shape
`r/2` and rate `1/2` on `x > 0`. -/
theorem bock_chiDens_eq {r : ℕ} {x : ℝ} (hx : 0 < x) :
    chiDens r x = gammaPDFReal ((r : ℝ) / 2) (1 / 2) x := by
  simp only [gammaPDFReal, hx.le, ↓reduceIte]
  rw [chiDens, Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow, show -(1 / 2 * x) = -x / 2 by ring]
  have h2 : (0 : ℝ) < 2 ^ ((r : ℝ) / 2) := by positivity
  field_simp

/-- **Hansen, (28.37)**, p. 918: `X'X ~ χ²_K(λ)` has the density
`f_K(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{K+2i}(x)` on `(0, ∞)` (`ncDens`, the series of
`NoncentralDensity`), i.e. F3's `ncChiSq K λ` is `f_K(·, λ)` times Lebesgue measure on `(0, ∞)`
(from F3 `ncm_density`). -/
theorem eq_28_37 {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    ncChiSq K lam =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (ncDens K lam x) := by
  have hpt : ∀ x : ℝ, 0 < x → ncDens K lam x = ncmDens K lam x := fun x hx ↦ by
    rw [ncDens, ncmDens]
    refine tsum_congr fun i ↦ ?_
    rw [bock_chiDens_eq hx]
    rfl
  rw [← restrict_withDensity measurableSet_Ioi]
  have hFG : (volume.withDensity fun x ↦ ENNReal.ofReal (ncDens K lam x)).restrict (Set.Ioi 0) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ncmDens K lam x)).restrict (Set.Ioi 0) := by
    rw [restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hpt x hx]
  rw [hFG, ← ncm_density hK hl]
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hac : ncChiSq K lam ≪ volume := by
    rw [ncm_density hK hl]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le hne, js_nc_ae_nonneg K lam] with x h1 h2
  exact lt_of_le_of_ne h2 (Ne.symm h1)

/-- The post-model-selection estimator `θ̂_pms = θ̂1{θ̂'θ̂ > c}` (Hansen, p. 891). -/
noncomputable def pmsEst {K : ℕ} (c : ℝ) (x : Fin K → ℝ) : Fin K → ℝ :=
  if c < jsS x then x else 0

/-- The MSE of the post-model-selection estimator under `N(θ, I_K)` (Hansen, Theorem 28.10,
standardised form). -/
theorem bock_pms_mse {K : ℕ} (hK : 0 < K) (θ : Fin K → ℝ) (c : ℝ) :
    ∫ x, ∑ i, (pmsEst c x i - θ i) ^ 2 ∂(jsGauss θ) =
      K + (2 * jsS θ - K) * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) -
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
  have := js_isProb θ
  have h2 := nc_isProbabilityMeasure (K + 2) (jsS θ)
  set ind : ℝ → ℝ := (Set.Iic c).indicator 1
  have hind : Measurable ind := measurable_one.indicator measurableSet_Iic
  have hind1 : ∀ y, |ind y| ≤ 1 := fun y ↦ by
    simp only [ind, Set.indicator_apply]; split_ifs <;> simp
  have hindQ : ∀ μ : Measure ℝ, ∫ y, ind y ∂μ = μ.real (Set.Iic c) := fun μ ↦
    integral_indicator_one measurableSet_Iic
  have hS := js_measurable_S (K := K)
  have hpt : ∀ x : Fin K → ℝ, ∑ i, (pmsEst c x i - θ i) ^ 2 = ∑ i, ((x i - θ i) ^ 2 -
      ind (jsS x) * x i ^ 2 + 2 * θ i * (x i * ind (jsS x))) := by
    intro x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c < jsS x
    · have : ind (jsS x) = 0 := by
        simp only [ind, Set.indicator_apply, Set.mem_Iic, not_le.2 h, ↓reduceIte]
      simp [pmsEst, h, this]
    · have : ind (jsS x) = 1 := by
        simp only [ind, Set.indicator_apply, Set.mem_Iic, not_lt.1 h, ↓reduceIte, Pi.one_apply]
      simp only [pmsEst, h, ↓reduceIte, this, Pi.zero_apply]
      ring
  have hb : ∀ i, Integrable (fun x : Fin K → ℝ ↦ ind (jsS x) * x i ^ 2) (jsGauss θ) := fun i ↦ by
    refine Integrable.of_bound ((hind.comp hS).mul
      ((measurable_pi_apply i).pow_const 2)).aestronglyMeasurable |c| (ae_of_all _ fun x ↦ ?_)
    by_cases h : c < jsS x
    · simp [ind, not_le.2 h]
    · simp only [ind, Set.indicator_apply, Set.mem_Iic, not_lt.1 h, ↓reduceIte, Pi.one_apply,
        one_mul, Real.norm_eq_abs, abs_pow, sq_abs]
      exact ((js_sq_le_S x i).trans (not_lt.1 h)).trans (le_abs_self c)
  have hc : ∀ i, Integrable (fun x : Fin K → ℝ ↦ x i * ind (jsS x)) (jsGauss θ) := fun i ↦ by
    refine (bock_integrable_coord θ i).abs.mono' ((measurable_pi_apply i).mul
      (hind.comp hS)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hind1 _)
  have hf : ∀ i, Integrable (fun x : Fin K → ℝ ↦ (x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2 +
      2 * θ i * (x i * ind (jsS x))) (jsGauss θ) := fun i ↦
    ((js_coord_var θ i).1.sub (hb i)).add ((hc i).const_mul _)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hf i]
  have hterm : ∀ i, ∫ x, ((x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2 +
      2 * θ i * (x i * ind (jsS x))) ∂(jsGauss θ) =
      1 - ∫ x, ind (jsS x) * x i ^ 2 ∂(jsGauss θ) +
        2 * θ i * (θ i * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c)) := fun i ↦ by
    have i1 : Integrable (fun x : Fin K → ℝ ↦ (x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2)
        (jsGauss θ) := (js_coord_var θ i).1.sub (hb i)
    have i2 : Integrable (fun x : Fin K → ℝ ↦ 2 * θ i * (x i * ind (jsS x))) (jsGauss θ) :=
      (hc i).const_mul _
    rw [integral_add i1 i2, integral_sub (js_coord_var θ i).1 (hb i), integral_const_mul,
      (js_coord_var θ i).2, eq_28_38 θ hind hind1 i, hindQ]
  simp_rw [hterm]
  have hsum : ∑ i, ∫ x, ind (jsS x) * x i ^ 2 ∂(jsGauss θ) =
      K * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) +
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
    rw [← integral_finsetSum _ fun i _ ↦ hb i, ← hindQ, ← hindQ, ← eq_28_39 hK θ hind hind1]
    congr 1; funext x
    rw [← Finset.mul_sum, mul_comm]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hl : ∑ i, 2 * θ i * (θ i * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c)) =
      2 * jsS θ * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) := by
    rw [jsS, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hl]
  ring

/-- **Theorem 28.10** (Hansen, p. 891): if `θ̂ ~ N(θ, I_K)` then the post-model-selection
estimator `θ̂_pms = θ̂1{θ̂'θ̂ > c}` has
`mse[θ̂_pms] = K + (2λ − K)F_{K+2}(c, λ) − λF_{K+4}(c, λ)`, `λ = θ'θ`, where `F_r(x, λ)` is the
`χ²_r(λ)` distribution function. -/
theorem theorem_28_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} (hK : 0 < K)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ) (hθ : HasLaw θh (jsGauss θ) P) (c : ℝ) :
    ∫ ω, ∑ i, (pmsEst c (θh ω) i - θ i) ^ 2 ∂P =
      K + (2 * jsS θ - K) * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) -
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
  have hm : Measurable fun x : Fin K → ℝ ↦ ∑ i, (pmsEst c x i - θ i) ^ 2 := by
    have hS := js_measurable_S (K := K)
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    unfold pmsEst
    refine ((Measurable.ite (measurableSet_lt measurable_const hS) measurable_id
      measurable_const).eval.sub measurable_const).pow_const 2
  have e := hθ.integral_comp hm.aestronglyMeasurable
  simp only [Function.comp_def] at e
  rw [e, bock_pms_mse hK θ c]

end Hansen.ModelSelection
