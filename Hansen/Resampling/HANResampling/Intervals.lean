/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Consistency
import EMFSamplingDistributions.NormalCdf

/-!
# Exact coverage of percentile-type intervals (Hansen §§10.16–10.18, pp. 279–283)

Efron's transformation models: an unknown strictly increasing transformation `ψ` (an order
isomorphism of `ℝ`) makes the estimator pivotal.

* Percentile interval (p. 279): if `ψ(θ̂) − ψ(θ)` has a continuous law `H` symmetric about
  zero with quantiles `q_{α/2}`, `q_{1−α/2} = −q_{α/2}`, the interval
  `[ψ⁻¹(ψ(θ̂) + q_{α/2}), ψ⁻¹(ψ(θ̂) + q_{1−α/2})]` (the percentile interval, by quantile
  equivariance) has coverage exactly `1 − α` (`int_percentile_exact`).
* BC interval (10.21)–(10.27): the bootstrap law `G*(u) = Φ(ψ(u) − ψ(θ̂) + z₀)` has
  `G*(θ̂) = Φ(z₀)` (`int_bc_z0`, (10.27)) and `x(α)`-quantile `ψ⁻¹(ψ(θ̂) + z₀ + z_α)`
  (`int_bc_quantile`); under (10.21) the BC interval has coverage exactly `1 − α`
  (`int_bc_exact`).
* BCa interval (10.28)–(10.29): the `x(α)`-quantile of the bootstrap law is
  `ψ⁻¹((ψ(θ̂) + z_α + z₀)/(1 − a(z_α + z₀)))` (`int_bca_quantile`); under (10.28), the
  well-definedness condition `a(z_α + z₀) < 1` and `1 + aψ(θ) > 0`, the BCa interval has coverage
  exactly `1 − α` (`int_bca_exact`). The last condition is not stated in the book and is needed:
  if `1 + aψ(θ) < 0` the interval never covers `θ` (`int_bca_printed_false`,
  `int_bca_printed_false_instance`; corrections).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `θ ∈ [ψ⁻¹(L), ψ⁻¹(U)]` iff `ψ(θ) ∈ [L, U]`. -/
theorem int_mem_iff (ψ : ℝ ≃o ℝ) (L U θ : ℝ) :
    (ψ.symm L ≤ θ ∧ θ ≤ ψ.symm U) ↔ (L ≤ ψ θ ∧ ψ θ ≤ U) := by
  rw [ψ.symm_apply_le, ψ.le_symm_apply]

/-- For an atomless probability law on `ℝ`, `μ[a, b] = μ(−∞, b] − μ(−∞, a]`. -/
theorem int_Icc_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0) {a b : ℝ}
    (hab : a ≤ b) : μ.real (Set.Icc a b) = μ.real (Set.Iic b) - μ.real (Set.Iic a) := by
  have h1 : Set.Iic b = Set.Iio a ∪ Set.Icc a b := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro hx
      by_cases h : x < a
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, hx⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have h2 : μ.real (Set.Iio a) = μ.real (Set.Iic a) := by
    rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton a)]
    simp [Measure.real, hatom]
  have h3 : μ.real (Set.Iio a ∪ Set.Icc a b) = μ.real (Set.Iio a) + μ.real (Set.Icc a b) :=
    measureReal_union (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx))
      measurableSet_Icc
  rw [← h1, h2] at h3
  linarith

/-- The standard normal probability of `[a, b]` is `Φ(b) − Φ(a)`. -/
theorem int_gauss_Icc {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) = normCDF b - normCDF a := by
  rw [int_Icc_eq ncdf_singleton hab, normCDF, normCDF, cdf_eq_real, cdf_eq_real]

/-- The general exactness step: if `Z = ψ(θ̂) − ψ(θ) + c` then
`P[θ ∈ [ψ⁻¹(ψ(θ̂) + c + a), ψ⁻¹(ψ(θ̂) + c + b)]] = P[−b ≤ Z ≤ −a]`. -/
theorem int_coverage_eq {P : Measure Ω} (ψ : ℝ ≃o ℝ) (θhat : Ω → ℝ) (θ c a b : ℝ) :
    P.real {ω | ψ.symm (ψ (θhat ω) + c + a) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + c + b)} =
      P.real ((fun ω => ψ (θhat ω) - ψ θ + c) ⁻¹' Set.Icc (-b) (-a)) := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, int_mem_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Hansen, §10.16, p. 279: under a symmetric pivotal transformation model the percentile
interval has exact coverage. If the law `H` of `ψ(θ̂) − ψ(θ)` has no atoms and is symmetric
(`H(−x) = 1 − H(x)`), and `q = q_{α/2} ≤ 0` is its `α/2` quantile (so `q_{1−α/2} = −q`), then
`P[θ ∈ [ψ⁻¹(ψ(θ̂) + q_{α/2}), ψ⁻¹(ψ(θ̂) + q_{1−α/2})]] = 1 − α`. -/
theorem int_percentile_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ)
    {θhat : Ω → ℝ} (hm : Measurable θhat) (θ : ℝ) {q α : ℝ} (hq : q ≤ 0)
    (hatom : ∀ x, (P.map fun ω => ψ (θhat ω) - ψ θ + 0) {x} = 0)
    (hsymm : ∀ x, (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic (-x)) =
      1 - (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic x))
    (hH : (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic q) = α / 2) :
    P.real {ω | ψ.symm (ψ (θhat ω) + 0 + q) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + 0 + -q)} =
      1 - α := by
  have hZ : Measurable fun ω => ψ (θhat ω) - ψ θ + 0 :=
    ((ψ.monotone.measurable.comp hm).sub measurable_const).add measurable_const
  rw [int_coverage_eq, neg_neg, ← map_measureReal_apply hZ measurableSet_Icc,
    int_Icc_eq hatom (by linarith), hsymm, hH]
  ring

/-- **(10.27)** (Hansen, p. 280): under (10.26) the bootstrap distribution function is
`G*(u) = Φ(ψ(u) − ψ(θ̂) + z₀)`, so `P*[θ̂* ≤ θ̂] = Φ(z₀)` and `z₀ = Φ⁻¹(P*[θ̂* ≤ θ̂])`. -/
theorem int_bc_z0 (ψ : ℝ ≃o ℝ) (θhat z₀ : ℝ) :
    normCDF (ψ θhat - ψ θhat + z₀) = normCDF z₀ := by
  rw [sub_self, zero_add]

/-- Hansen, p. 280: under (10.26) the point `ψ⁻¹(ψ(θ̂) + z₀ + z_α)` is the `x(α)` bootstrap
quantile, `x(α) = Φ(z_α + 2z₀)` (10.24), and it is the only point where `G*` equals `x(α)`. -/
theorem int_bc_quantile (ψ : ℝ ≃o ℝ) (θhat z₀ zα u : ℝ) :
    (normCDF (ψ (ψ.symm (ψ θhat + z₀ + zα)) - ψ θhat + z₀) = normCDF (zα + 2 * z₀)) ∧
      (normCDF (ψ u - ψ θhat + z₀) = normCDF (zα + 2 * z₀) ↔
        u = ψ.symm (ψ θhat + z₀ + zα)) := by
  refine ⟨by rw [OrderIso.apply_symm_apply]; ring_nf, ?_⟩
  rw [ncdf_strictMono.injective.eq_iff, ψ.eq_symm_apply]
  constructor <;> intro h <;> linarith

/-- **The BC interval is exact** (Hansen, (10.21)–(10.27), pp. 280–281): if
`Z = ψ(θ̂) − ψ(θ) + z₀ ∼ N(0, 1)` and `Φ(z_{α/2}) = α/2`, `Φ(z_{1−α/2}) = 1 − α/2`, then
`C^bc = [ψ⁻¹(ψ(θ̂) + z₀ + z_{α/2}), ψ⁻¹(ψ(θ̂) + z₀ + z_{1−α/2})]` covers `θ` with probability
exactly `1 − α`. -/
theorem int_bc_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ) {θhat : Ω → ℝ}
    (hm : Measurable θhat) (θ z₀ : ℝ)
    (hZ : P.map (fun ω => ψ (θhat ω) - ψ θ + z₀) = gaussianReal 0 1) {α zl zu : ℝ}
    (hlu : zl ≤ zu) (hl : normCDF zl = α / 2) (hu : normCDF zu = 1 - α / 2) :
    P.real {ω | ψ.symm (ψ (θhat ω) + z₀ + zl) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + z₀ + zu)} =
      1 - α := by
  have hZm : Measurable fun ω => ψ (θhat ω) - ψ θ + z₀ :=
    ((ψ.monotone.measurable.comp hm).sub measurable_const).add measurable_const
  rw [int_coverage_eq, ← map_measureReal_apply hZm measurableSet_Icc, hZ,
    int_gauss_Icc (by linarith), ncdf_neg, ncdf_neg, hl, hu]
  ring

/-- The BCa adjustment `x(α) = Φ(z₀ + (z_α + z₀)/(1 − a(z_α + z₀)))` (Hansen, p. 282). -/
noncomputable def bcaLevel (a z₀ zα : ℝ) : ℝ := normCDF (z₀ + (zα + z₀) / (1 - a * (zα + z₀)))

/-- **(10.29)** (Hansen, p. 282): under (10.28) the bootstrap distribution function is
`G*(u) = Φ((ψ(u) − ψ(θ̂))/(1 + aψ(θ̂)) + z₀)`, and `ψ⁻¹((ψ(θ̂) + z_α + z₀)/(1 − a(z_α + z₀)))` is
its `x(α)` quantile (when `1 + aψ(θ̂) ≠ 0` and the BCa condition `a(z_α + z₀) ≠ 1` hold). -/
theorem int_bca_quantile (ψ : ℝ ≃o ℝ) (θhat a z₀ zα : ℝ) (h1 : 1 + a * ψ θhat ≠ 0)
    (hD : 1 - a * (zα + z₀) ≠ 0) :
    normCDF ((ψ (ψ.symm ((ψ θhat + zα + z₀) / (1 - a * (zα + z₀)))) - ψ θhat) /
      (1 + a * ψ θhat) + z₀) = bcaLevel a z₀ zα := by
  have h1' : 1 + ψ θhat * a ≠ 0 := by rwa [mul_comm] at h1
  have hD' : 1 - a * zα - a * z₀ ≠ 0 := by rwa [mul_add, ← sub_sub] at hD
  rw [OrderIso.apply_symm_apply, bcaLevel]
  congr 1
  have key : ((ψ θhat + zα + z₀) / (1 - a * (zα + z₀)) - ψ θhat) / (1 + a * ψ θhat) =
      (zα + z₀) / (1 - a * (zα + z₀)) := by
    rw [div_eq_div_iff h1 hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  rw [key, add_comm]

/-- The BCa event in terms of `Z = (ψ(θ̂) − ψ(θ))/(1 + aψ(θ)) + z₀`: when `1 + aψ(θ) > 0` and
both BCa denominators are positive, `θ ∈ C^bca` iff `−z_{1−α/2} ≤ Z ≤ −z_{α/2}`. -/
theorem int_bca_mem_iff (ψ : ℝ ≃o ℝ) (θhat θ a z₀ zl zu : ℝ) (hθ : 0 < 1 + a * ψ θ)
    (hl : 0 < 1 - a * (zl + z₀)) (hu : 0 < 1 - a * (zu + z₀)) :
    (ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
        θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀)))) ↔
      (-zu ≤ (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ∧
        (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ≤ -zl) := by
  have e1 : ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ↔
      (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ≤ -zl := by
    rw [ψ.symm_apply_le, div_le_iff₀ hl, ← sub_nonneg,
      show ψ θ * (1 - a * (zl + z₀)) - (ψ θhat + zl + z₀) =
        (-zl - z₀) * (1 + a * ψ θ) - (ψ θhat - ψ θ) by ring, sub_nonneg, ← div_le_iff₀ hθ]
    constructor <;> intro h <;> linarith
  have e2 : θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀))) ↔
      -zu ≤ (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ := by
    rw [ψ.le_symm_apply, le_div_iff₀ hu, ← sub_nonneg,
      show ψ θhat + zu + z₀ - ψ θ * (1 - a * (zu + z₀)) =
        (ψ θhat - ψ θ) - (-zu - z₀) * (1 + a * ψ θ) by ring, sub_nonneg, ← le_div_iff₀ hθ]
    constructor <;> intro h <;> linarith
  rw [e1, e2, and_comm]

/-- **The BCa interval is exact** (Hansen, (10.28)–(10.29), pp. 282–283), corrected: if
`Z = (ψ(θ̂) − ψ(θ))/(1 + aψ(θ)) + z₀ ∼ N(0, 1)` with `a` known, `1 + aψ(θ) > 0`, the BCa
condition `a(z_α + z₀) < 1` holds at `α/2` and `1 − α/2`, and `Φ(z_{α/2}) = α/2`,
`Φ(z_{1−α/2}) = 1 − α/2`, then the BCa interval has coverage exactly `1 − α`. -/
theorem int_bca_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ) {θhat : Ω → ℝ}
    (hm : Measurable θhat) (θ a z₀ : ℝ) (hθ : 0 < 1 + a * ψ θ)
    (hZ : P.map (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀) = gaussianReal 0 1)
    {α zl zu : ℝ} (hlu : zl ≤ zu) (hDl : 0 < 1 - a * (zl + z₀)) (hDu : 0 < 1 - a * (zu + z₀))
    (hl : normCDF zl = α / 2) (hu : normCDF zu = 1 - α / 2) :
    P.real {ω | ψ.symm ((ψ (θhat ω) + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
      θ ≤ ψ.symm ((ψ (θhat ω) + zu + z₀) / (1 - a * (zu + z₀)))} = 1 - α := by
  have hZm : Measurable fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀ :=
    (((ψ.monotone.measurable.comp hm).sub measurable_const).div_const _).add measurable_const
  have hset : {ω | ψ.symm ((ψ (θhat ω) + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
      θ ≤ ψ.symm ((ψ (θhat ω) + zu + z₀) / (1 - a * (zu + z₀)))} =
      (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀) ⁻¹' Set.Icc (-zu) (-zl) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact int_bca_mem_iff ψ (θhat ω) θ a z₀ zl zu hθ hDl hDu
  rw [hset, ← map_measureReal_apply hZm measurableSet_Icc, hZ, int_gauss_Icc (by linarith),
    ncdf_neg, ncdf_neg, hl, hu]
  ring

/-- The BCa exactness claim fails without `1 + aψ(θ) > 0` (Hansen, p. 282, as printed): if
`1 + aψ(θ) < 0` (with the BCa denominators positive and `z_{α/2} < z_{1−α/2}`), the BCa interval
never contains `θ`, whatever the value of `θ̂`. -/
theorem int_bca_printed_false (ψ : ℝ ≃o ℝ) (θhat θ a z₀ zl zu : ℝ) (hθ : 1 + a * ψ θ < 0)
    (hl : 0 < 1 - a * (zl + z₀)) (hu : 0 < 1 - a * (zu + z₀)) (hlu : zl < zu) :
    ¬ (ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
        θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀)))) := by
  rw [int_mem_iff, div_le_iff₀ hl, le_div_iff₀ hu]
  rintro ⟨h1, h2⟩
  nlinarith

/-- An instance of `int_bca_printed_false` (`ψ = id`, `a = −1`, `θ = 2`, `z₀ = 2`,
`z_{α/2} = −2 < z_{1−α/2} = 2`): the BCa conditions hold, the printed coverage
`Φ(2) − Φ(−2)` is positive, and the interval never covers `θ`. -/
theorem int_bca_printed_false_instance (θhat : ℝ) :
    0 < 1 - (-1) * ((-2 : ℝ) + 2) ∧ 0 < 1 - (-1) * ((2 : ℝ) + 2) ∧
      1 + (-1) * (OrderIso.refl ℝ) 2 < 0 ∧ 0 < normCDF 2 - normCDF (-2) ∧
      ¬ ((OrderIso.refl ℝ).symm (((OrderIso.refl ℝ) θhat + -2 + 2) / (1 - (-1) * (-2 + 2))) ≤ 2 ∧
        (2 : ℝ) ≤ (OrderIso.refl ℝ).symm (((OrderIso.refl ℝ) θhat + 2 + 2) /
          (1 - (-1) * (2 + 2)))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, sub_pos.mpr (ncdf_strictMono (by norm_num)),
    int_bca_printed_false _ θhat 2 (-1) 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

end Hansen.Resampling
