/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.GaussianQuadratic
import EMFSamplingDistributions.StudentF
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Noncentral chi-squared and F laws

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.6, p. 141,
and §9.22, pp. 249–250 (local power), and Hansen Ch. 28 (`χ²_r(λ)` with `λ = θ'θ`). The
noncentral chi-squared law `χ²ₖ(λ)` is the law of `‖Z + √λ e₁‖²` for `Z ~ N(0, Iₖ)` (`ncChiSq`).

Proved: it is well defined, i.e. `‖Z + μ‖² ~ χ²ₖ(‖μ‖²)` for every shift `μ` on every
`k`-dimensional coordinate space (rotation invariance by a reflection, `nc_map_shift_eq`,
`nc_hasLaw`); `χ²ₖ(0) = χ²ₖ` (`nc_zero`); its mean is `k + λ` (`nc_integral_normSq`, `nc_mean`);
Hansen's Theorem 5.3.6, `X'Σ⁻¹X ~ χ²ₖ(μ'Σ⁻¹μ)` for `X ~ N(μ, Σ)`, `Σ > 0`
(`nc_quadForm_multivariateGaussian`); and the noncentral `F` law with its representation
(`ncFDist`, `nc_hasLaw_ncFDist`, `nc_ncFDist_zero`); and stochastic monotonicity in `λ`:
`P(χ²ₖ(λ) ≤ c)` decreases in `λ` (`nc_mono`, from the one-dimensional `nc_gauss_window_anti`),
so the local power `P(χ²ₖ(λ) > c)` increases (Hansen, p. 250; `nc_power_mono`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The shift vector `√λ e₁ ∈ ℝᵏ` used to realise the noncentral chi-squared law. -/
noncomputable def ncShift (k : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  toLp 2 fun i ↦ if (i : ℕ) = 0 then Real.sqrt lam else 0

/-- The noncentral chi-squared law `χ²ₖ(λ)`: the law of `‖Z + √λ e₁‖²` for `Z ~ N(0, Iₖ)`
(Hansen, Theorem 5.3.6, p. 141; §9.22, p. 249). By `nc_hasLaw` it is the law of `‖Z + μ‖²` for
every `μ` with `‖μ‖² = λ`. -/
noncomputable def ncChiSq (k : ℕ) (lam : ℝ) : Measure ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin k))).map fun z ↦ ‖z + ncShift k lam‖ ^ 2

/-- `χ²ₖ(λ)` is a probability measure. -/
theorem nc_isProbabilityMeasure (k : ℕ) (lam : ℝ) : IsProbabilityMeasure (ncChiSq k lam) := by
  rw [ncChiSq]; infer_instance

/-- The norm of the shift: `‖√λ e₁‖² = λ` for `k ≥ 1`, `λ ≥ 0`. -/
theorem nc_norm_ncShift {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖ncShift k lam‖ ^ 2 = lam := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [ncShift, PiLp.toLp_apply]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp [Real.sq_sqrt hlam]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [this]
  · simp

/-- Rotation invariance: for a standard Gaussian `Z` on a finite-dimensional inner product space,
the law of `‖Z + u‖²` depends on `u` only through `‖u‖` (a reflection maps `u` to `v` and fixes
the law of `Z`). -/
theorem nc_map_shift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v : E} (h : ‖u‖ = ‖v‖) :
    (stdGaussian E).map (fun z ↦ ‖z + u‖ ^ 2) = (stdGaussian E).map (fun z ↦ ‖z + v‖ ^ 2) := by
  set R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hRu : R u = v := Submodule.reflection_sub h
  have hcomp : (fun z ↦ ‖z + u‖ ^ 2) = (fun z ↦ ‖z + v‖ ^ 2) ∘ R := by
    funext z
    simp only [Function.comp_apply]
    rw [← hRu, ← map_add, LinearIsometryEquiv.norm_map]
  rw [hcomp, ← Measure.map_map (by fun_prop) R.continuous.measurable, stdGaussian_map]

/-- The noncentral chi-squared law is well defined: if `Z ~ N(0, Iₖ)` on any `k`-dimensional
coordinate space and `μ` is fixed, then `‖Z + μ‖² ~ χ²ₖ(‖μ‖²)` (Hansen, Theorem 5.3.6, p. 141). -/
theorem nc_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ‖Z ω + μ‖ ^ 2) (ncChiSq (Fintype.card ι) (‖μ‖ ^ 2)) P := by
  set k := Fintype.card ι
  set T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  have hT : (stdGaussian (EuclideanSpace ℝ ι)).map T = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
    stdGaussian_map T
  have hnorm : ‖T μ‖ = ‖ncShift k (‖μ‖ ^ 2)‖ := by
    rw [LinearIsometryEquiv.norm_map]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
      have h1 : μ = 0 := Subsingleton.elim _ _
      have h2 : ncShift k (‖μ‖ ^ 2) = 0 := by
        have : IsEmpty (Fin k) := by rw [hk]; infer_instance
        exact Subsingleton.elim _ _
      rw [h2, h1, norm_zero, norm_zero]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nc_norm_ncShift hk (by positivity)]
  have hlaw : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖z + μ‖ ^ 2) =
      ncChiSq k (‖μ‖ ^ 2) := by
    have hcomp : (fun z : EuclideanSpace ℝ ι ↦ ‖z + μ‖ ^ 2) = (fun z ↦ ‖z + T μ‖ ^ 2) ∘ T := by
      funext z
      simp only [Function.comp_apply]
      rw [← map_add, LinearIsometryEquiv.norm_map]
    rw [hcomp, ← Measure.map_map (by fun_prop) T.continuous.measurable, hT,
      nc_map_shift_eq hnorm, ncChiSq]
  exact HasLaw.fun_comp ⟨by fun_prop, hlaw⟩ hZ

/-- The central case: `χ²ₖ(0) = χ²ₖ`. -/
theorem nc_zero {k : ℕ} (hk : 0 < k) : ncChiSq k 0 = chiSq k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := (gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin k))))).map_eq
  have h0 : ncShift k 0 = 0 := by
    ext i; simp [ncShift]
  simp only [Fintype.card_fin, id_eq] at h
  rw [ncChiSq, h0]
  simpa using h

/-- The mean of `‖Z + μ‖²` for `Z ~ N(0, Iₖ)`: `E‖Z + μ‖² = k + ‖μ‖²`. -/
theorem nc_integral_normSq {ι : Type*} [Fintype ι] [Nonempty ι] (μ : EuclideanSpace ℝ ι) :
    Integrable (fun z ↦ ‖z + μ‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      ∫ z, ‖z + μ‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = Fintype.card ι + ‖μ‖ ^ 2 := by
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  have hlaw := gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))
  simp only [id_eq] at hlaw
  have hm := chisq_gamma_moments (a := (Fintype.card ι : ℝ) / 2) (r := 1 / 2) (by positivity)
    (by norm_num)
  have hint1 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := hlaw.integrable hm.1
  have hval1 : ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = Fintype.card ι := by
    rw [hlaw.integral_eq, (chisq_mean_variance hk).1]
  have hint2 : Integrable (fun z : EuclideanSpace ℝ ι ↦ 2 * ⟪z, μ⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have := IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ ι)) (innerSL ℝ μ)
    refine (this.const_mul 2).congr (ae_of_all _ fun z ↦ ?_)
    change 2 * ⟪μ, z⟫ = 2 * ⟪z, μ⟫
    rw [real_inner_comm]
  have hval2 : ∫ z, 2 * ⟪z, μ⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    have h0 : ∫ z, ⟪μ, z⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ μ)
    rw [integral_const_mul, integral_congr_ae (ae_of_all _ fun z ↦ real_inner_comm μ z), h0,
      mul_zero]
  have hsplit : (fun z : EuclideanSpace ℝ ι ↦ ‖z + μ‖ ^ 2) =
      fun z ↦ (‖z‖ ^ 2 + 2 * ⟪z, μ⟫) + ‖μ‖ ^ 2 := by
    funext z; rw [norm_add_sq_real]
  rw [hsplit]
  refine ⟨(hint1.add hint2).add (integrable_const _), ?_⟩
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have e1 : ∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ + ‖μ‖ ^ 2 ∂γ =
      (∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ ∂γ) + ∫ _z, ‖μ‖ ^ 2 ∂γ :=
    integral_add (hint1.add hint2) (integrable_const _)
  have e2 : ∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ ∂γ = (∫ z, ‖z‖ ^ 2 ∂γ) + ∫ z, 2 * ⟪z, μ⟫ ∂γ :=
    integral_add hint1 hint2
  rw [e1, e2, hval1, hval2, integral_const]
  simp

/-- The mean of the noncentral chi-squared law: `E χ²ₖ(λ) = k + λ` (Hansen, §9.22, p. 249). -/
theorem nc_mean {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, x ∂(ncChiSq k lam) = k + lam := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [ncChiSq, integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id]
  rw [(nc_integral_normSq (ncShift k lam)).2, nc_norm_ncShift hk hlam, Fintype.card_fin]

/-- Quadratic forms after a congruence: `(Rw)'M(Rw) = w'(R'MR)w`. -/
theorem nc_dotProduct_conj {ι : Type*} [Fintype ι] (R M : Matrix ι ι ℝ) (w : ι → ℝ) :
    (R *ᵥ w) ⬝ᵥ (M *ᵥ (R *ᵥ w)) = w ⬝ᵥ ((Rᵀ * M * R) *ᵥ w) := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    Matrix.mul_assoc]

/-- **Hansen, Theorem 5.3.6** (p. 141): if `X ~ N(μ, Σ)` with `Σ > 0` (`r × r`), then
`X'Σ⁻¹X ~ χ²_r(λ)` with `λ = μ'Σ⁻¹μ`. -/
theorem nc_quadForm_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ ofLp (X ω) ⬝ᵥ (S⁻¹ *ᵥ ofLp (X ω)))
      (ncChiSq (Fintype.card ι) (ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ))) P := by
  obtain ⟨hRt, hRR, hdetR, hkey⟩ := gq_sqrt_facts hS
  set R := CFC.sqrt S
  set ν : EuclideanSpace ℝ ι := toLp 2 (R⁻¹ *ᵥ ofLp μ)
  have hν : ‖ν‖ ^ 2 = ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∑ i, ν i ^ 2 = (R⁻¹ *ᵥ ofLp μ) ⬝ᵥ (1 *ᵥ (R⁻¹ *ᵥ ofLp μ)) := by
      simp [ν, dotProduct, sq]
    rw [h1, nc_dotProduct_conj, transpose_nonsing_inv, hRt, Matrix.mul_one, ← Matrix.mul_inv_rev,
      hRR]
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ofLp x ⬝ᵥ (S⁻¹ *ᵥ ofLp x))
      (ncChiSq (Fintype.card ι) (ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ))) (multivariateGaussian μ S) := by
    have h := (nc_hasLaw (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι))) ν).map_eq
    rw [hν] at h
    have hf : Measurable fun x : EuclideanSpace ℝ ι ↦ ofLp x ⬝ᵥ (S⁻¹ *ᵥ ofLp x) := by fun_prop
    refine ⟨hf.aemeasurable, ?_⟩
    rw [multivariateGaussian, Measure.map_map hf (by fun_prop), ← h]
    congr 1
    funext z
    have hw : ofLp μ + R *ᵥ ofLp z = R *ᵥ (R⁻¹ *ᵥ ofLp μ + ofLp z) := by
      rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hdetR, one_mulVec]
    simp only [Function.comp_apply, WithLp.ofLp_add, ofLp_toEuclideanCLM, id_eq]
    rw [hw, nc_dotProduct_conj, hRt, hkey, one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [ν, dotProduct, sq, add_comm]
  exact hlaw.comp hX

/-- The noncentral `F` law `F(m₁, m₂; λ)`: the law of `(V₁/m₁)/(V₂/m₂)` for independent
`V₁ ~ χ²_{m₁}(λ)` and `V₂ ~ χ²_{m₂}`. -/
noncomputable def ncFDist (m₁ m₂ : ℕ) (lam : ℝ) : Measure ℝ :=
  ((ncChiSq m₁ lam).prod (chiSq m₂)).map fun p ↦ (p.1 / m₁) / (p.2 / m₂)

/-- The noncentral `F` law from its ingredients. -/
theorem nc_hasLaw_ncFDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : ℕ}
    {lam : ℝ} {V₁ V₂ : Ω → ℝ} (hV₁ : HasLaw V₁ (ncChiSq m₁ lam) P)
    (hV₂ : HasLaw V₂ (chiSq m₂) P) (hV : IndepFun V₁ V₂ P) :
    HasLaw (fun ω ↦ (V₁ ω / m₁) / (V₂ ω / m₂)) (ncFDist m₁ m₂ lam) P := by
  have := nc_isProbabilityMeasure m₁ lam
  have := hV₁.isProbabilityMeasure
  have := chisq_sFinite m₂
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) (by fun_prop)).comp
    (tf_hasLaw_prod hV₁ hV₂ hV)

/-- The central case: `F(m₁, m₂; 0) = F(m₁, m₂)`. -/
theorem nc_ncFDist_zero {m₁ : ℕ} (h₁ : 0 < m₁) (m₂ : ℕ) : ncFDist m₁ m₂ 0 = fDist m₁ m₂ := by
  rw [ncFDist, fDist, nc_zero h₁]

/-- A symmetric window loses standard normal probability as its centre moves away from `0`: for
`s ≥ 0` and `0 ≤ a ≤ b`, `P(|W + b| ≤ s) ≤ P(|W + a| ≤ s)` for `W ~ N(0, 1)` (the derivative in
the shift is `φ(s + a) − φ(s − a) ≤ 0`). -/
theorem nc_gauss_window_anti {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianReal 0 1 (Set.Icc (-s - b) (s - b)) ≤
      gaussianReal 0 1 (Set.Icc (-s - a) (s - a)) := by
  set φ := gaussianPDFReal 0 1
  have hφc : Continuous φ := by
    simp only [φ, gaussianPDFReal_def]; fun_prop
  set Φ : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..y, φ x
  have hΦ : ∀ y, HasDerivAt Φ (φ y) y := fun y ↦ (hφc.integral_hasStrictDerivAt 0 y).hasDerivAt
  set G : ℝ → ℝ := fun c ↦ Φ (s - c) - Φ (-s - c)
  have hG : ∀ c, HasDerivAt G (φ (-s - c) - φ (s - c)) c := by
    intro c
    have h1 := (hΦ (s - c)).comp c ((hasDerivAt_id c).const_sub s)
    have h2 := (hΦ (-s - c)).comp c ((hasDerivAt_id c).const_sub (-s))
    convert h1.sub h2 using 1
    · rfl
    · ring
  have hφle : ∀ c, 0 ≤ c → φ (-s - c) ≤ φ (s - c) := by
    intro c hc
    simp only [φ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : (s - c) ^ 2 ≤ (-s - c) ^ 2 := by nlinarith
    linarith
  have hanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun c _ ↦ (hG c).continuousAt.continuousWithinAt)
      (fun c _ ↦ (hG c).differentiableAt.differentiableWithinAt) (fun c hc ↦ ?_)
    rw [(hG c).deriv]
    rw [interior_Ici] at hc
    linarith [hφle c (le_of_lt hc)]
  have hmeas : ∀ u v : ℝ, u ≤ v → gaussianReal 0 1 (Set.Icc u v) = ENNReal.ofReal (Φ v - Φ u) := by
    intro u v huv
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_interval_sub_left
      (hφc.intervalIntegrable 0 v) (hφc.intervalIntegrable 0 u)]
  rw [hmeas _ _ (by linarith), hmeas _ _ (by linarith)]
  exact ENNReal.ofReal_le_ofReal (hanti ha (ha.trans hab) hab)

/-- `P((W + b)² ≤ t) ≤ P((W + a)² ≤ t)` for `W ~ N(0, 1)` and `0 ≤ a ≤ b`. -/
theorem nc_section_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    gaussianReal 0 1 {w | (w + b) ^ 2 ≤ t} ≤ gaussianReal 0 1 {w | (w + a) ^ 2 ≤ t} := by
  rcases lt_or_ge t 0 with ht | ht
  · have : {w : ℝ | (w + b) ^ 2 ≤ t} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (sq_nonneg _)
    rw [this, measure_empty]; exact zero_le
  · have hset : ∀ c : ℝ, {w : ℝ | (w + c) ^ 2 ≤ t} = Set.Icc (-√t - c) (√t - c) := by
      intro c; ext w
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Real.sq_le ht]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset, hset]
    exact nc_gauss_window_anti (Real.sqrt_nonneg t) ha hab

/-- **Stochastic monotonicity of the noncentral chi-squared law** in the noncentrality: for
`λ₁ ≤ λ₂`, `P(χ²ₖ(λ₂) ≤ c) ≤ P(χ²ₖ(λ₁) ≤ c)` for every `c`. (Write `χ²ₖ(λ) = (W + √λ)² + S` with
`W ~ N(0, 1)` independent of `S = ∑_{i≥2} Zᵢ²` and integrate `nc_section_anti` against the law of
`S`.) -/
theorem nc_mono {k : ℕ} (hk : 0 < k) {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≤ lam₂) (c : ℝ) :
    ncChiSq k lam₂ (Set.Iic c) ≤ ncChiSq k lam₁ (Set.Iic c) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  set i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨-, hZ, hind⟩ := gq_coord (HasLaw.id (μ := γ))
  have hcoord : ∀ i, Measurable fun z : EuclideanSpace ℝ (Fin k) ↦ z i := fun i ↦
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  set s := Finset.univ.erase i₀
  set Y : Fin k → EuclideanSpace ℝ (Fin k) → ℝ := fun i z ↦ if i = i₀ then z i else z i ^ 2
  have hY : iIndepFun Y γ := hind.comp (fun i x ↦ if i = i₀ then x else x ^ 2)
    (fun i ↦ by by_cases h : i = i₀ <;> simp only [h, ↓reduceIte] <;> fun_prop)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ by
    by_cases h : i = i₀
    · simp only [Y, h, ↓reduceIte]; exact hcoord i₀
    · simp only [Y, h, ↓reduceIte]; exact (hcoord i).pow_const 2
  set S : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ ∑ i ∈ s, z i ^ 2
  have hS : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦ (hcoord i).pow_const 2
  have hind2 : IndepFun (fun z : EuclideanSpace ℝ (Fin k) ↦ z i₀) S γ := by
    have h := (hY.indepFun_finsetSum_of_notMem hYm (Finset.notMem_erase i₀ Finset.univ)).symm
    refine h.congr (ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · simp [Y]
    · simp only [Finset.sum_apply, S]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Y, Finset.ne_of_mem_erase hi]
  set ν := γ.map S
  have hpair : HasLaw (fun z : EuclideanSpace ℝ (Fin k) ↦ (z i₀, S z))
      ((gaussianReal 0 1).prod ν) γ :=
    tf_hasLaw_prod (hZ i₀) (hasLaw_map hS.aemeasurable) hind2
  have hnorm : ∀ lam, ∀ z : EuclideanSpace ℝ (Fin k),
      ‖z + ncShift k lam‖ ^ 2 = (z i₀ + √lam) ^ 2 + S z := by
    intro lam z
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ ((z + ncShift k lam) i) ^ 2)
      (Finset.mem_univ i₀)
    rw [EuclideanSpace.real_norm_sq_eq, ← hsplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [ncShift, i₀]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : (i : ℕ) ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      simp [ncShift, this]
  have hrepr : ∀ lam, ncChiSq k lam (Set.Iic c) =
      ∫⁻ t, gaussianReal 0 1 {w | (w + √lam) ^ 2 ≤ c - t} ∂ν := by
    intro lam
    have hm : MeasurableSet {p : ℝ × ℝ | (p.1 + √lam) ^ 2 + p.2 ≤ c} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [ncChiSq, Measure.map_apply (by fun_prop) measurableSet_Iic]
    have e : (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z + ncShift k lam‖ ^ 2) ⁻¹' Set.Iic c =
        {z | (z i₀ + √lam) ^ 2 + S z ≤ c} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, hnorm lam z, Set.mem_ofPred_eq]
    rw [e, hpair.measure_eq (p := fun p : ℝ × ℝ ↦ (p.1 + √lam) ^ 2 + p.2 ≤ c) hm,
      Measure.prod_apply_symm hm]
    refine lintegral_congr fun t ↦ ?_
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hrepr, hrepr]
  exact lintegral_mono fun t ↦ nc_section_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h₁₂) _

/-- **Hansen, §9.22, p. 250**: the asymptotic local power `π(λ) = P(χ²_q(λ) > c)` is monotonically
increasing in `λ`. -/
theorem nc_power_mono {k : ℕ} (hk : 0 < k) {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≤ lam₂) (c : ℝ) :
    (ncChiSq k lam₁).real (Set.Ioi c) ≤ (ncChiSq k lam₂).real (Set.Ioi c) := by
  have := nc_isProbabilityMeasure k lam₁
  have := nc_isProbabilityMeasure k lam₂
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, measureReal_def]
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (nc_mono hk h₁₂ c)
  linarith

end Econometrics.SamplingDistributions
