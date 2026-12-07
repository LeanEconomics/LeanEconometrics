/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Sym.Card
import EMFSamplingDistributions.NormalCdf
import HANMultipleChoice.ChoiceFromCDF

/-!
# Multinomial probit (Hansen, §§26.8–26.9 and §26.13, pp. 841–843, 851)

* `theorem_26_3`: **Theorem 26.3**: with i.i.d. `N(0, 1)` errors the simple (conditional)
  multinomial probit response probability is the one-dimensional integral (26.18)
  `∫ Π_{ℓ ≠ j} Φ(W'(β_j − β_ℓ) + (X_j − X_ℓ)'γ + v) φ(v) dv`, from (26.27) (`cfc_choice_prob`)
  applied to the product normal law, whose distribution function is `Π_ℓ Φ(ε_ℓ)`
  (`probit_law_Iic`) with partial derivative `φ(ε_j) Π_{ℓ ≠ j} Φ(ε_ℓ)` (`probit_hasDerivAt`).
  The normal c.d.f. and density are F3's `normCDF`, `normPDF`.
* (26.20): for uncorrelated unit-variance errors the covariance of the differenced errors
  `ε_j − ε_J` is `Σ_J = I + 11'` (`eq_26_20`); i.i.d. `N(0, 1)` errors satisfy the hypotheses
  (`eq_26_20_normal`).
* `probit_free_params`: a symmetric `(J − 1) × (J − 1)` matrix has `(J − 1)J/2` free entries;
  with one normalisation `Σ_J` has `(J − 1)J/2 − 1` free covariance parameters
  (`probit_free_params_four`: five for `J = 4`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset ProbabilityTheory Econometrics.SamplingDistributions
open scoped Matrix

/-- The standard normal law of `(−∞, x]` is `Φ(x)`. -/
theorem probit_gauss_Iic (x : ℝ) : gaussianReal 0 1 (Set.Iic x) = ENNReal.ofReal (normCDF x) := by
  rw [normCDF, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The product of `J` standard normal laws (i.i.d. `N(0, 1)` errors) has distribution function
`Π_ℓ Φ(a_ℓ)`. -/
theorem probit_law_Iic {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) (Set.Iic a) =
      ENNReal.ofReal (∏ ℓ, normCDF (a ℓ)) := by
  rw [← Set.pi_univ_Iic, Measure.pi_pi]
  simp only [probit_gauss_Iic]
  rw [ENNReal.ofReal_prod_of_nonneg fun ℓ _ => (ncdf_pos _).le]

/-- The partial derivative of `Π_ℓ Φ(ε_ℓ)` in `ε_j` is `φ(ε_j) Π_{ℓ ≠ j} Φ(ε_ℓ)`. -/
theorem probit_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => ∏ ℓ, normCDF (Function.update a j t ℓ))
      ((∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j)) (a j) := by
  have hfun : (fun t => ∏ ℓ, normCDF (Function.update a j t ℓ)) =
      fun t => normCDF t * ∏ ℓ ∈ univ.erase j, normCDF (a ℓ) := by
    funext t
    rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (ne_of_mem_erase hℓ)]
  rw [hfun]
  have := (ncdf_hasDerivAt (a j)).mul_const (∏ ℓ ∈ univ.erase j, normCDF (a ℓ))
  rw [mul_comm] at this
  exact this

/-- **Theorem 26.3** (Hansen, p. 842; proof p. 851): in the simple conditional multinomial
probit model `U_j* = W'β_j + X_j'γ + ε_j` with `ε_j` i.i.d. `N(0, 1)`,
`P[Y = j] = ∫ Π_{ℓ ≠ j} Φ(W'(β_j − β_ℓ) + (X_j − X_ℓ)'γ + v) φ(v) dv` (26.18). The simple
multinomial probit (26.16) is the case `γ = 0`. -/
theorem theorem_26_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (W : Fin p → ℝ) (X : ι → Fin q → ℝ) (j : ι) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        (choiceSet (fun ℓ => W ⬝ᵥ β ℓ + X ℓ ⬝ᵥ γ) j) =
      ∫ v, (∏ ℓ ∈ univ.erase j, normCDF (W ⬝ᵥ (β j - β ℓ) + (X j - X ℓ) ⬝ᵥ γ + v)) *
        normPDF v := by
  set μ : ι → ℝ := fun ℓ => W ⬝ᵥ β ℓ + X ℓ ⬝ᵥ γ with hμ
  have hF : ∀ a, (Measure.pi fun _ : ι => gaussianReal 0 1).real (Set.Iic a) =
      ∏ ℓ, normCDF (a ℓ) := fun a => by
    rw [measureReal_def, probit_law_Iic, ENNReal.toReal_ofReal
      (prod_nonneg fun ℓ _ => (ncdf_pos _).le)]
  have hc : Continuous fun a : ι → ℝ => (∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j) :=
    (continuous_finsetProd _ fun ℓ _ => ncdf_continuous.comp (continuous_apply ℓ)).mul
      (ncdf_continuous_pdf.comp (continuous_apply j))
  have hset : choiceSet μ j = {ε | ∀ ℓ, ε ℓ ≤ ε j + (μ j - μ ℓ)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun ℓ => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob _ (fun a => ∏ ℓ, normCDF (a ℓ))
    (fun a => (∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j)) j hF
    (fun a => probit_hasDerivAt a j) hc _ (sub_self _)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hμ, sub_self, add_zero]
  congr 1
  refine prod_congr rfl fun ℓ _ => ?_
  congr 1
  rw [dotProduct_sub, sub_dotProduct]
  ring

/-- **Hansen, (26.20)**, p. 843: if the errors are uncorrelated with unit variances, the
differenced errors `ε_{jJ} = ε_j − ε_J` have covariance matrix `Σ_J = I + 11'`:
`cov(ε_{jJ}, ε_{kJ}) = 2` if `j = k` and `1` otherwise (`j, k ≠ J`). -/
theorem eq_26_20 {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ι → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 2 P)
    (hcov : ∀ i i', cov[ε i, ε i'; P] = if i = i' then 1 else 0) {j k J : ι} (hj : j ≠ J)
    (hk : k ≠ J) :
    cov[ε j - ε J, ε k - ε J; P] = if j = k then 2 else 1 := by
  rw [covariance_sub_left (hε j) (hε J) ((hε k).sub (hε J)),
    covariance_sub_right (hε j) (hε k) (hε J), covariance_sub_right (hε J) (hε k) (hε J)]
  simp only [hcov, hj, hk.symm, ↓reduceIte]
  by_cases h : j = k
  · simp only [h, ↓reduceIte]; norm_num
  · simp only [h, ↓reduceIte]; norm_num

/-- Hansen, p. 843: i.i.d. `N(0, 1)` errors (the product law, coordinates `ε ↦ ε_i`) are square
integrable, uncorrelated and of unit variance, so (26.20) applies to them. -/
theorem eq_26_20_normal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ i, MemLp (fun ε : ι → ℝ => ε i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1)) ∧
      ∀ i i', cov[fun ε : ι → ℝ => ε i, fun ε => ε i';
        Measure.pi fun _ : ι => gaussianReal 0 1] = if i = i' then 1 else 0 := by
  set ν := Measure.pi fun _ : ι => gaussianReal 0 1
  have hmp : ∀ i, MeasurePreserving (fun ε : ι → ℝ => ε i) ν (gaussianReal 0 1) :=
    fun i => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have hL : ∀ i, MemLp (fun ε : ι → ℝ => ε i) 2 ν := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (hmp i)
  refine ⟨hL, fun i i' => ?_⟩
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    rw [covariance_self (hL i).aemeasurable]
    have := variance_map (X := id) (μ := ν) (Y := fun ε : ι → ℝ => ε i)
      (by rw [(hmp i).map_eq]; exact aemeasurable_id) (hmp i).measurable.aemeasurable
    rw [(hmp i).map_eq, variance_id_gaussianReal] at this
    exact this.symm
  · simp only [h, ↓reduceIte]
    have hind := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    exact (hind.indepFun h).covariance_eq_zero (hL i) (hL i')

/-- **Hansen, p. 843**: a symmetric `(J − 1) × (J − 1)` covariance matrix has `(J − 1)J/2`
distinct entries (unordered pairs of indices), so after normalising one diagonal element
`Σ_J` has `(J − 1)J/2 − 1` free covariance parameters. -/
theorem probit_free_params (J : ℕ) :
    Fintype.card (Sym2 (Fin (J - 1))) - 1 = (J - 1) * J / 2 - 1 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  rcases J with _ | J
  · rfl
  · simp [Nat.mul_comm]

/-- Hansen, p. 843: with `J = 4` alternatives the general multinomial probit has five free
covariance parameters. -/
theorem probit_free_params_four : Fintype.card (Sym2 (Fin (4 - 1))) - 1 = 5 := by
  rw [probit_free_params]

end Hansen.MultipleChoice
