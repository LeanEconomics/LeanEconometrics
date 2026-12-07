/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Population
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equivariance and quantile shapes (Hansen §24.4, p. 794, and §24.5, pp. 796–797)

* **Equivariance** (p. 794): for a nondecreasing, left-continuous `φ` and `0 < τ < 1`,
  `Q_τ[φ(Y)] = φ(Q_τ[Y])` with the generalised-inverse quantile (`quantile_map_eq`), for every
  law of `Y`. The proof is the Galois connection `τ ≤ P(φ(Y) ≤ z) ↔ φ(q_τ) ≤ z`
  (`quantile_map_galois`).
* **Correction.** Hansen asks only that `φ` be nondecreasing. That is not enough:
  `φ = 1{y ≥ 1/2}` (nondecreasing, right-continuous) and `Y ~ U[0, 1]` give
  `Q_{1/2}[φ(Y)] = 0 ≠ 1 = φ(Q_{1/2}[Y])` (`equivariance_printed_false`).
* Monotonicity in `τ` (p. 793) is F3's `quantile_mono` (`quantile_mono_tau`).
* §24.5 shapes. Location model: `Y = m(x) + e`, `e` independent of `X`, has parallel quantile
  functions `q_τ(x) = m(x) + z_τ` (`quantile_location`, `quantiles_parallel`). Coefficient
  heterogeneity: if `Y | X = x ~ N(x'β, x'Σx)` then `q_τ(x) = x'β + z_τ √(x'Σx)`
  (`quantile_gaussian`, `quantile_random_coef`). These are **not** parabolas, as printed: with
  `β = 0`, `Σ = 1` they are `z_τ|x|` (`random_coef_not_parabolic`), and in general they satisfy
  the hyperbola equation `(q − x'β)² = z_τ² x'Σx` (`random_coef_hyperbola`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.SamplingDistributions (quantile quantile_le_cdf lt_quantile_iff quantile_le_iff
  quantile_mono)
open scoped NNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The Galois connection behind equivariance: for nondecreasing, left-continuous, measurable
`φ` and `0 < τ < 1`, `τ ≤ P(φ(Y) ≤ z) ↔ φ(q_τ) ≤ z`. -/
theorem quantile_map_galois {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Monotone φ)
    (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (z : ℝ) : τ ≤ cdf (μ.map φ) z ↔ φ (quantile (cdf μ) τ) ≤ z := by
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  set q := quantile (cdf μ) τ with hq
  rw [cdf_eq_real, map_measureReal_apply hφm measurableSet_Iic]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have hev : ∀ᶠ y in 𝓝[<] q, φ y ∈ Set.Ioi z := (hlc q).eventually (Ioi_mem_nhds hz)
    obtain ⟨y₀, hy₀, hy₀q⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsub : φ ⁻¹' Set.Iic z ⊆ Set.Iic y₀ := by
      intro y hy
      by_contra hc
      have := hφ (not_le.1 hc).le
      exact absurd (lt_of_lt_of_le hy₀ this) (not_lt.2 hy)
    have hlt : cdf μ y₀ < τ := (lt_quantile_iff h0 h1 hτ0 hτ1 y₀).1 hy₀q
    rw [cdf_eq_real] at hlt
    have := measureReal_mono (μ := μ) hsub
    linarith
  · intro h
    have hsub : Set.Iic q ⊆ φ ⁻¹' Set.Iic z := fun y hy => (hφ hy).trans h
    have hq' := quantile_le_cdf h0 h1 hτ0 hτ1
    rw [cdf_eq_real] at hq'
    exact hq'.trans (measureReal_mono hsub)

/-- **Equivariance** (Hansen, p. 794): for nondecreasing, left-continuous, measurable `φ` and
`0 < τ < 1`, `Q_τ[φ(Y)] = φ(Q_τ[Y])`, for every law of `Y`. -/
theorem quantile_map_eq {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Monotone φ)
    (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map φ)) τ = φ (quantile (cdf μ) τ) := by
  have e : {z | τ ≤ cdf (μ.map φ) z} = Set.Ici (φ (quantile (cdf μ) τ)) := by
    ext z
    exact quantile_map_galois hφm hφ hlc hτ0 hτ1 z
  change sInf {z | τ ≤ cdf (μ.map φ) z} = _
  rw [e, csInf_Ici]

/-- Equivariance for continuous nondecreasing `φ` (the case of the log transformation). -/
theorem quantile_map_eq_of_continuous {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Monotone φ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map φ)) τ = φ (quantile (cdf μ) τ) :=
  quantile_map_eq hφc.measurable hφ (fun _ => hφc.continuousWithinAt) hτ0 hτ1

omit [IsProbabilityMeasure μ] in
/-- Hansen, p. 793: the quantile function is monotone in `τ` (F3 `quantile_mono`). -/
theorem quantile_mono_tau {τ τ' : ℝ} (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') :
    quantile (cdf μ) τ ≤ quantile (cdf μ) τ' :=
  quantile_mono (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hτ0 hτ' h

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem unifIcc_isProb : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- **Printed error** (Hansen, p. 794, "if `φ(y)` is nondecreasing then
`Q_τ[Y₂ | X = x] = φ(Q_τ[Y₁ | X = x])`"): with `Y ~ U[0, 1]`, `τ = 1/2` and the nondecreasing
(right-continuous) `φ = 1{y ≥ 1/2}`, `Q_{1/2}[φ(Y)] ≤ 0` while `φ(Q_{1/2}[Y]) = 1`. Left
continuity of `φ` is needed (`quantile_map_eq`). -/
theorem equivariance_printed_false :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (φ : ℝ → ℝ), Measurable φ ∧ Monotone φ ∧
      quantile (cdf (μ.map φ)) (1 / 2) ≤ 0 ∧ φ (quantile (cdf μ) (1 / 2)) = 1 := by
  have hP := unifIcc_isProb
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  set φ : ℝ → ℝ := (Set.Ici (1 / 2 : ℝ)).indicator (fun _ => 1) with hφ
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Ici
  have hφmono : Monotone φ := by
    intro a b hab
    simp only [hφ, Set.indicator, Set.mem_Ici]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans hab) h2 | norm_num
  refine ⟨ν, hP, φ, hφm, hφmono, ?_, ?_⟩
  · -- `P(φ(Y) ≤ 0) = P(Y < 1/2) = 1/2`
    have hpre : φ ⁻¹' Set.Iic 0 = Set.Iio (1 / 2) := by
      ext y
      simp only [hφ, Set.mem_preimage, Set.indicator, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio]
      split_ifs with h <;> constructor <;> intro h' <;> linarith
    have hG : cdf (ν.map φ) 0 = 1 / 2 := by
      rw [cdf_eq_real, map_measureReal_apply hφm measurableSet_Iic, hpre, measureReal_def,
        hν, Measure.restrict_apply measurableSet_Iio]
      have e : Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [e, Real.volume_Ico]
      norm_num
    exact (quantile_le_iff (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (by norm_num)
      (by norm_num) 0).2 hG.ge
  · -- `Q_{1/2}[Y] ≥ 1/2`, so `φ(Q_{1/2}[Y]) = 1`
    set q := quantile (cdf ν) (1 / 2)
    have hq := quantile_le_cdf (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν)
      (τ := 1 / 2) (by norm_num) (by norm_num)
    have hq2 : 1 / 2 ≤ q := by
      by_contra hc
      push Not at hc
      rw [cdf_eq_real, measureReal_def, hν, Measure.restrict_apply measurableSet_Iic] at hq
      have hsub : Set.Iic q ∩ Set.Icc 0 1 ⊆ Set.Icc 0 q := fun y hy => ⟨hy.2.1, hy.1⟩
      have hle := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (μ := volume) hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal'] at hle
      have : max (q - 0) 0 < 1 / 2 := max_lt (by linarith) (by norm_num)
      linarith
    simp only [hφ, Set.indicator, Set.mem_Ici, hq2, ↓reduceIte]

/-! ### Quantile shapes (§24.5) -/

/-- Hansen, §24.5, p. 797 (location model): the quantiles of `m + e` are `m + z_τ`, with `z_τ`
the quantile of `e`. -/
theorem quantile_location (m : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map (fun u => m + u))) τ = m + quantile (cdf μ) τ :=
  quantile_map_eq_of_continuous (φ := fun u => m + u) (by fun_prop)
    (fun a b h => by simp only; linarith) hτ0 hτ1

/-- Hansen, §24.5, p. 797 (parallel quantile functions): in the model `Y = m(X) + e` with `e`
independent of `X` (law `μ`), `q_τ(x) = m(x) + z_τ`, so `q_{τ₁}(x) − q_{τ₂}(x) = z_{τ₁} − z_{τ₂}`
does not depend on `x`. -/
theorem quantiles_parallel (m : ℝ → ℝ) {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h1' : τ₁ < 1) (h2 : 0 < τ₂)
    (h2' : τ₂ < 1) (x : ℝ) :
    quantile (cdf (μ.map (fun u => m x + u))) τ₁ - quantile (cdf (μ.map (fun u => m x + u))) τ₂ =
      quantile (cdf μ) τ₁ - quantile (cdf μ) τ₂ := by
  rw [quantile_location _ h1 h1', quantile_location _ h2 h2']
  ring

/-- Hansen, §24.5, p. 797: the quantiles of `N(m, v)` are `m + z_τ √v`, with `z_τ` the quantile
of `N(0, 1)`. -/
theorem quantile_gaussian (m : ℝ) (v : ℝ≥0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (gaussianReal m v)) τ =
      m + quantile (cdf (gaussianReal 0 1)) τ * Real.sqrt v := by
  have e : gaussianReal m v =
      (gaussianReal 0 1).map (fun y => m + y * Real.sqrt v) := by
    have h1 : (gaussianReal 0 1).map (fun y => y * Real.sqrt v) = gaussianReal 0 v := by
      rw [gaussianReal_map_mul_const]
      congr 1
      · ring
      · ext
        simp
    have h2 : (gaussianReal 0 v).map (fun y => m + y) = gaussianReal m v := by
      rw [gaussianReal_map_const_add]
      simp
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [e]
  exact quantile_map_eq_of_continuous (φ := fun y => m + y * Real.sqrt v) (by fun_prop)
    (fun a b h => by
      simp only
      nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (v : ℝ))]) hτ0 hτ1

/-- Hansen, §24.5, p. 797 (coefficient heterogeneity): if `Y | X = x ~ N(x'β, x'Σx)` (`Σ`
positive semidefinite) then `q_τ(x) = x'β + z_τ √(x'Σx)`. -/
theorem quantile_random_coef {k : ℕ} (β x : Fin k → ℝ) {Sg : Matrix (Fin k) (Fin k) ℝ}
    (hSg : Sg.PosSemidef) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (gaussianReal (x ⬝ᵥ β) ⟨x ⬝ᵥ Sg.mulVec x, hSg.dotProduct_mulVec_nonneg x⟩)) τ =
      x ⬝ᵥ β + quantile (cdf (gaussianReal 0 1)) τ * Real.sqrt (x ⬝ᵥ Sg.mulVec x) :=
  quantile_gaussian _ _ hτ0 hτ1

/-- Hansen, §24.5, p. 797: the random-coefficient quantile curves `q = x'β + z√(x'Σx)` satisfy the
conic equation `(q − x'β)² = z² x'Σx` (a hyperbola when `z ≠ 0` and `Σ ≻ 0`). -/
theorem random_coef_hyperbola {k : ℕ} (β x : Fin k → ℝ) {Sg : Matrix (Fin k) (Fin k) ℝ}
    (hSg : Sg.PosSemidef) (z : ℝ) :
    (x ⬝ᵥ β + z * Real.sqrt (x ⬝ᵥ Sg.mulVec x) - x ⬝ᵥ β) ^ 2 = z ^ 2 * (x ⬝ᵥ Sg.mulVec x) := by
  have h := hSg.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at h
  rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt h]

/-- **Printed wording** (Hansen, §24.5, p. 797: "These quantile functions are parabolic"): with
one regressor, `β = 0` and `Σ = 1` the quantile function is `x ↦ z√(x²) = z|x|`, which for
`z ≠ 0` is not of the form `ax² + bx + c`. -/
theorem random_coef_not_parabolic {z : ℝ} (hz : z ≠ 0) :
    ¬ ∃ a b c : ℝ, ∀ x : ℝ, z * Real.sqrt (x * 1 * x) = a * x ^ 2 + b * x + c := by
  rintro ⟨a, b, c, h⟩
  have e : ∀ x : ℝ, Real.sqrt (x * 1 * x) = |x| := fun x => by
    rw [mul_one, ← Real.sqrt_sq_eq_abs, sq]
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have h2 := h 2
  simp only [e] at h0 h1 hm h2
  norm_num at h0 h1 hm h2
  apply hz
  nlinarith

end Hansen.QuantileRegression
