/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.ChiSquared

/-!
# Student t and F laws

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.7, p. 141,
§§5.9–5.13, and Hayashi, *Econometrics* (2000), §1.4, pp. 35–42. The laws are defined as
pushforwards of product laws, exactly as the books define them:
`t_m` is the law of `Z/√(V/m)` (`studentT`) and `F(m₁, m₂)` the law of `(V₁/m₁)/(V₂/m₂)`
(`fDist`) for independent ingredients.

Proved: the joint law of independent variables is the product law (`tf_hasLaw_prod`); the
defining representations on any probability space (`tf_hasLaw_studentT`, `tf_hasLaw_fDist`);
symmetry of `t` (`tf_studentT_map_neg`); `t² ~ F(1, m)` (Hayashi, Review Question 1.4.5;
`tf_studentT_sq`); `1/F ~ F(m₂, m₁)` (`tf_fDist_map_inv`); and that neither law has atoms
(`tf_studentT_singleton`, `tf_fDist_singleton`), whence continuous distribution functions
(`CriticalValues`). Densities are not derived: the laws are used through these properties.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory

/-- The joint law of independent random variables is the product of the laws. -/
theorem tf_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} {ν : Measure β}
    {X : Ω → α} {Y : Ω → β} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := by
  refine ⟨hX.aemeasurable.prodMk hY.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
    hX.map_eq, hY.map_eq]

/-- Student's `t` law with `m` degrees of freedom: the law of `Z/√(V/m)` for independent
`Z ~ N(0, 1)` and `V ~ χ²ₘ` (Hansen, Theorem 5.3.7, p. 141; Hayashi, p. 36, footnote 15). -/
noncomputable def studentT (m : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSq m)).map fun p ↦ p.1 / Real.sqrt (p.2 / m)

/-- Snedecor's `F` law with `(m₁, m₂)` degrees of freedom: the law of `(V₁/m₁)/(V₂/m₂)` for
independent `V₁ ~ χ²_{m₁}` and `V₂ ~ χ²_{m₂}` (Hayashi, Proposition 1.4 proof, p. 41;
Hansen, Theorem 5.13, p. 152). -/
noncomputable def fDist (m₁ m₂ : ℕ) : Measure ℝ :=
  ((chiSq m₁).prod (chiSq m₂)).map fun p ↦ (p.1 / m₁) / (p.2 / m₂)

/-- `t_m` is a probability measure (`m ≥ 1`). -/
theorem tf_studentT_isProbabilityMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (studentT m) := by
  have := chisq_isProbabilityMeasure hm
  rw [studentT]; infer_instance

/-- `F(m₁, m₂)` is a probability measure (`m₁, m₂ ≥ 1`). -/
theorem tf_fDist_isProbabilityMeasure {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    IsProbabilityMeasure (fDist m₁ m₂) := by
  have := chisq_isProbabilityMeasure h₁
  have := chisq_isProbabilityMeasure h₂
  rw [fDist]; infer_instance

/-- **Hansen, Theorem 5.3.7** (p. 141) and **Hayashi, p. 36, footnote 15**: if `Z ~ N(0, 1)` and
`Q ~ χ²ₖ` are independent then `Z/√(Q/k) ~ t_k`. -/
theorem tf_hasLaw_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {Z V : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (hV : HasLaw V (chiSq m) P)
    (hZV : IndepFun Z V P) : HasLaw (fun ω ↦ Z ω / Real.sqrt (V ω / m)) (studentT m) P := by
  have := hZ.isProbabilityMeasure
  have := chisq_sFinite m
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) (by fun_prop)).comp
    (tf_hasLaw_prod hZ hV hZV)

/-- The `F` law from its ingredients: if `V₁ ~ χ²_{m₁}` and `V₂ ~ χ²_{m₂}` are independent then
`(V₁/m₁)/(V₂/m₂) ~ F(m₁, m₂)` (Hayashi, Proposition 1.4 proof, p. 41). -/
theorem tf_hasLaw_fDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : ℕ}
    (h₁ : 0 < m₁) {V₁ V₂ : Ω → ℝ} (hV₁ : HasLaw V₁ (chiSq m₁) P) (hV₂ : HasLaw V₂ (chiSq m₂) P)
    (hV : IndepFun V₁ V₂ P) :
    HasLaw (fun ω ↦ (V₁ ω / m₁) / (V₂ ω / m₂)) (fDist m₁ m₂) P := by
  have := chisq_isProbabilityMeasure h₁
  have := hV₁.isProbabilityMeasure
  have := chisq_sFinite m₂
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) (by fun_prop)).comp
    (tf_hasLaw_prod hV₁ hV₂ hV)

/-- The symmetry of the `t` law: `-T ~ t_m` when `T ~ t_m` (Hayashi, p. 37 "the t distribution
is symmetric around 0"). -/
theorem tf_studentT_map_neg (m : ℕ) : (studentT m).map (fun x ↦ -x) = studentT m := by
  have := chisq_sFinite m
  rw [studentT, Measure.map_map (by fun_prop) (by fun_prop)]
  have hg : (fun x : ℝ ↦ -x) ∘ (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) =
      (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) ∘ Prod.map (fun x ↦ -x) id := by
    funext p; simp [neg_div]
  rw [hg, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _
    (by fun_prop) measurable_id, gaussianReal_map_neg, neg_zero, Measure.map_id]

/-- `t² ~ F(1, m)`: if `T ~ t_m` then `T² ~ F(1, m)` (Hayashi, Review Question 1.4.5, p. 46:
`F_α(1, m) = t_{α/2}(m)²`). -/
theorem tf_studentT_sq (m : ℕ) : (studentT m).map (fun x ↦ x ^ 2) = fDist 1 m := by
  have := chisq_sFinite m
  have hprod : ((gaussianReal 0 1).map (fun x ↦ x ^ 2)).prod (chiSq m) =
      ((gaussianReal 0 1).prod (chiSq m)).map (Prod.map (fun x ↦ x ^ 2) id) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [studentT, fDist, Measure.map_map (by fun_prop) (by fun_prop), ← chisq_sq_gaussian.map_eq,
    hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ p ∂((gaussianReal 0 1).prod (chiSq m)), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (chisq_ae_nonneg m)
  filter_upwards [hae] with p hp
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, Nat.cast_one, div_one]
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- The reciprocal of an `F` variable: if `F ~ F(m₁, m₂)` then `1/F ~ F(m₂, m₁)`. -/
theorem tf_fDist_map_inv (m₁ m₂ : ℕ) : (fDist m₁ m₂).map (fun x ↦ x⁻¹) = fDist m₂ m₁ := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  rw [fDist, fDist, Measure.map_map (by fun_prop) (by fun_prop), ← Measure.prod_swap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [inv_div]

/-- `t_m` has no atoms: `P(T = x) = 0` for every `x` (`m ≥ 1`). -/
theorem tf_studentT_singleton {m : ℕ} (hm : 0 < m) (x : ℝ) : studentT m {x} = 0 := by
  have := chisq_sFinite m
  have hmeas : Measurable fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m) := by fun_prop
  rw [studentT, Measure.map_apply hmeas (measurableSet_singleton x),
    Measure.prod_apply_symm (hmeas (measurableSet_singleton x))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [chisq_ae_pos m] with y hy
  have hc : Real.sqrt (y / m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hset : (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) ⁻¹' {x}) =
      {x * Real.sqrt (y / m)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [div_eq_iff hc]
  rw [hset]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- `F(m₁, m₂)` has no atoms: `P(F = x) = 0` for every `x` (`m₁, m₂ ≥ 1`). -/
theorem tf_fDist_singleton {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (x : ℝ) :
    fDist m₁ m₂ {x} = 0 := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂) := by fun_prop
  rw [fDist, Measure.map_apply hmeas (measurableSet_singleton x),
    Measure.prod_apply_symm (hmeas (measurableSet_singleton x))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [chisq_ae_pos m₂] with y hy
  have hset : (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) ⁻¹' {x}) =
      {x * (y / m₂) * m₁} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have : (0 : ℝ) < m₁ := by exact_mod_cast h₁
    have : (0 : ℝ) < m₂ := by exact_mod_cast h₂
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hset]
  exact chisq_singleton m₁ _

end Econometrics.SamplingDistributions
