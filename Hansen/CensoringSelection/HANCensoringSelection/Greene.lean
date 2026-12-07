/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Censoring
import EMFSamplingDistributions.GaussianConditioning
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# The bias of least squares: Greene's formula (Hansen, §27.4, pp. 856–857)

Write the censored model with an explicit intercept, `Y* = α + X'β + e`, `Y = max(Y*, 0)`, with
`X ~ N(0, Σ)` (a Gaussian vector with mean zero), `e ~ N(0, σ²)` and `e` independent of `X`.
Greene (1981) showed that the best linear predictor slope of `Y` on `X` is (27.4)
`β_BLP = β(1 − π)`, `π = P[Y = 0]`. Hansen's derivation uses Goldberger's trick, which is
followed here.

* `greene_partial`, `greene_goldberger`: Goldberger's identity
  `E[(Y* − α)Y* | Y* > 0] = σ_Y²` for `Y* ~ N(α, σ_Y²)` (from the truncated-normal moments of
  F3, `tn_partial_mean_Ioi`, `tn_partial_sq_Ioi`); `greene_shift` is the form
  `E[(Y* − α) max(Y*, 0)] = σ_Y² P[Y* > 0]` used below.
* `greene_latent_law`: `Y* − α ~ N(0, σ_Y²)` with `σ_Y² = σ² + var(X'β) ≥ σ²`
  (Hansen: `σ_Y² = σ² + β'Σβ`, `greene_var_eq`).
* `greene_cross`: the projection step. The projection of `X_j` on `Y*` is
  `X_j = cov(X_j, Y*)σ_Y⁻²(Y* − α) + u` with `u` independent of `Y*` (F3 `gc_biv_indep`, since
  `(Y*, X_j)` is a Gaussian pair, Mathlib `IndepFun.hasGaussianLaw`), so
  `E[X_j Y] = E[X_j Y* | Y* > 0](1 − π) = E[X_j Y*](1 − π)`.
* `eq_27_4`: Greene's formula `β_BLP = E[XX']⁻¹E[XY] = β(1 − π)`.
* `greene_instance`: the hypotheses hold (one standard normal regressor and an independent
  standard normal error on `ℝ × ℝ`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Goldberger's identity, partial form (Hansen, p. 857): for `Y* ~ N(α, σ_Y²)`,
`∫_{Y* > 0} (Y* − α)Y* = σ_Y² P[Y* > 0]`. -/
theorem greene_partial (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y in Set.Ioi 0, (y - α) * y ∂(gaussianReal α w) =
      (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
  have hi1 : Integrable (fun y : ℝ ↦ y) (gaussianReal α w) :=
    (memLp_id_gaussianReal (μ := α) (v := w) 1).integrable le_rfl
  have hi2 : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal α w) :=
    (memLp_id_gaussianReal (μ := α) (v := w) 2).integrable_sq
  have e : ∀ y : ℝ, (y - α) * y = y ^ 2 - α * y := fun y ↦ by ring
  simp_rw [e]
  rw [integral_sub hi2.integrableOn (hi1.const_mul α).integrableOn, integral_const_mul,
    tn_partial_sq_Ioi α hw 0, tn_partial_mean_Ioi α hw 0, tn_prob_Ioi α hw 0]
  have hσ : 0 < √(w : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hws : (w : ℝ) / √(w : ℝ) = √(w : ℝ) := by
    rw [div_eq_iff hσ.ne', Real.mul_self_sqrt w.coe_nonneg]
  have hwu : (w : ℝ) * ((0 - α) / √(w : ℝ)) = -(α * √(w : ℝ)) := by
    calc (w : ℝ) * ((0 - α) / √(w : ℝ)) = -α * ((w : ℝ) / √(w : ℝ)) := by ring
      _ = -(α * √(w : ℝ)) := by rw [hws]; ring
  linear_combination normPDF ((0 - α) / √(w : ℝ)) * hwu

/-- **Goldberger's identity** (Hansen, §27.4, p. 857):
`E[(Y* − α)Y* | Y* > 0] = var[Y* | Y* > 0] + (E[Y* | Y* > 0] − α)E[Y* | Y* > 0] = σ_Y²`
for `Y* ~ N(α, σ_Y²)`. -/
theorem greene_goldberger (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y, (y - α) * y ∂((gaussianReal α w)[|Set.Ioi 0]) = w := by
  rw [tn_integral_cond, greene_partial α hw]
  have hp : 0 < (gaussianReal α w).real (Set.Ioi 0) := by
    rw [tn_prob_Ioi α hw 0]
    linarith [ncdf_lt_one ((0 - α) / √(w : ℝ))]
  field_simp

/-- Goldberger's identity in the form used for (27.4): for `T ~ N(0, σ_Y²)` and `Y* = α + T`,
`E[T max(Y*, 0)] = σ_Y² P[Y* > 0]`. -/
theorem greene_shift (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ t, t * max (α + t) 0 ∂(gaussianReal 0 w) =
      (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
  rw [← greene_partial α hw, ← integral_indicator measurableSet_Ioi]
  have hmap : gaussianReal α w = (gaussianReal 0 w).map (fun t ↦ t + α) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hmap, integral_map (measurable_add_const α).aemeasurable]
  · congr 1
    funext t
    by_cases ht : 0 < t + α
    · rw [Set.indicator_of_mem (show t + α ∈ Set.Ioi 0 from ht), add_comm α t,
        max_eq_left ht.le]
      ring
    · rw [Set.indicator_of_notMem (show t + α ∉ Set.Ioi 0 from ht), add_comm α t,
        max_eq_right (not_lt.1 ht), mul_zero]
  · exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).aestronglyMeasurable

/-- The Gaussian pair `(X, e)`: a Gaussian vector and an independent normal error are jointly
Gaussian (Mathlib `IndepFun.hasGaussianLaw`). -/
theorem greene_pair {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P) :
    HasGaussianLaw (fun ω ↦ (X ω, e ω)) P :=
  IndepFun.hasGaussianLaw hX he.hasGaussianLaw hind

/-- For each coordinate `j`, `(X'β + e, X_j)` is a Gaussian pair. -/
theorem greene_pair_coord {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P)
    (β : Fin k → ℝ) (j : Fin k) :
    HasGaussianLaw (fun ω ↦ (X ω ⬝ᵥ β + e ω, X ω j)) P := by
  let L : (Fin k → ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ((logitL β).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
      ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ))
  have h := (greene_pair hX he hind).map_fun L
  have hf : (fun ω ↦ L (X ω, e ω)) = fun ω ↦ (X ω ⬝ᵥ β + e ω, X ω j) := by
    funext ω
    simp only [L, ContinuousLinearMap.prod_apply, _root_.add_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, logitL_apply,
      dotProduct_comm β]
  rwa [hf] at h

/-- `X'β + e` is Gaussian. -/
theorem greene_index_gauss {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P)
    (β : Fin k → ℝ) : HasGaussianLaw (fun ω ↦ X ω ⬝ᵥ β + e ω) P := by
  let L : (Fin k → ℝ) × ℝ →L[ℝ] ℝ :=
    (logitL β).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
      ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ
  have h := (greene_pair hX he hind).map_fun L
  have hf : (fun ω ↦ L (X ω, e ω)) = fun ω ↦ X ω ⬝ᵥ β + e ω := by
    funext ω
    simp only [L, _root_.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      logitL_apply, dotProduct_comm β]
  rwa [hf] at h

/-- The means: `E[X'β] = 0` and `E[X'β + e] = 0` when `E X = 0` and `E e = 0`. -/
theorem greene_mean {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (he : HasLaw e (gaussianReal 0 v) P)
    (β : Fin k → ℝ) : ∫ ω, X ω ⬝ᵥ β ∂P = 0 ∧ ∫ ω, X ω ⬝ᵥ β + e ω ∂P = 0 := by
  have hc : ∀ l, Integrable (fun ω ↦ X ω l) P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).integrable
  have h1 : ∫ ω, X ω ⬝ᵥ β ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun l _ ↦ (hc l).mul_const _]
    simp [integral_mul_const, hX0]
  have he0 : ∫ ω, e ω ∂P = 0 := by
    rw [he.integral_eq, integral_id_gaussianReal]
  refine ⟨h1, ?_⟩
  have hi : Integrable (fun ω ↦ X ω ⬝ᵥ β) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun l _ ↦ (hc l).mul_const _
  rw [integral_add hi he.hasGaussianLaw.integrable, h1, he0, add_zero]

/-- **Hansen, §27.4**, p. 856: `Y* − α = X'β + e ~ N(0, σ_Y²)` with
`σ_Y² = var(X'β) + σ²`. -/
theorem greene_latent_law {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (he : HasLaw e (gaussianReal 0 v) P)
    (hind : IndepFun X e P) (β : Fin k → ℝ) :
    HasLaw (fun ω ↦ X ω ⬝ᵥ β + e ω)
        (gaussianReal 0 (Var[fun ω ↦ X ω ⬝ᵥ β; P] + v).toNNReal) P ∧
      Var[fun ω ↦ X ω ⬝ᵥ β + e ω; P] = Var[fun ω ↦ X ω ⬝ᵥ β; P] + v := by
  have hd : HasGaussianLaw (fun ω ↦ X ω ⬝ᵥ β) P := by
    have := hX.map_fun (logitL β)
    simpa only [logitL_apply, dotProduct_comm β] using this
  have hind' : IndepFun (fun ω ↦ X ω ⬝ᵥ β) e P :=
    hind.comp (φ := fun x : Fin k → ℝ ↦ x ⬝ᵥ β) (ψ := id)
      (Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).mul_const _) measurable_id
  have hve : Var[e; P] = v := by
    rw [he.variance_eq, variance_id_gaussianReal]
  have hvar : Var[fun ω ↦ X ω ⬝ᵥ β + e ω; P] = Var[fun ω ↦ X ω ⬝ᵥ β; P] + v := by
    rw [hind'.variance_fun_add hd.memLp_two he.hasGaussianLaw.memLp_two, hve]
  refine ⟨⟨(greene_index_gauss hX he hind β).aemeasurable, ?_⟩, hvar⟩
  rw [(greene_index_gauss hX he hind β).map_eq_gaussianReal, (greene_mean hX hX0 he β).2, hvar]

/-- Hansen, p. 856: `σ_Y² = σ² + β'Σβ`, `Σ = E[XX']` (for mean-zero `X`). -/
theorem greene_var_eq {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (β : Fin k → ℝ) :
    Var[fun ω ↦ X ω ⬝ᵥ β; P] = β ⬝ᵥ (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P) *ᵥ β := by
  have hP := hX.isProbabilityMeasure
  have hc : ∀ l, MemLp (fun ω ↦ X ω l) 2 P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).memLp_two
  have hd : MemLp (fun ω ↦ X ω ⬝ᵥ β) 2 P := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun l _ ↦ (hc l).mul_const _
  have h0 : ∫ ω, X ω ⬝ᵥ β ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun l _ ↦ ((hc l).integrable one_le_two).mul_const _]
    simp [integral_mul_const, hX0]
  have hm : ∀ i l, Integrable (fun ω ↦ X ω i * X ω l) P := fun i l ↦ (hc i).integrable_mul (hc l)
  have hpt : ∀ ω, (X ω ⬝ᵥ β) ^ 2 = ∑ i, β i * ∑ l, X ω i * X ω l * β l := fun ω ↦ by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [variance_eq_sub hd, h0]
  simp only [Pi.pow_apply, hpt]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun l _ ↦
    (hm i l).mul_const _).const_mul _]
  simp only [dotProduct, mulVec, Matrix.of_apply]
  norm_num
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ (hm i l).mul_const _]
  simp only [integral_mul_const]

/-- **Hansen, §27.4**, p. 857, the projection step: for every regressor `X_j`,
`E[X_j Y] = E[X_j Y* | Y* > 0](1 − π) = E[X_j Y*](1 − π)`, `π = P[Y = 0]`. The proof is
Hansen's: the projection of `X_j` on `Y*` is `X_j = cov(X_j, Y*)σ_Y⁻²(Y* − α) + u` with `u`
independent of `Y*` (F3 `gc_biv_indep`), and Goldberger's identity (`greene_shift`). -/
theorem greene_cross {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hXm : Measurable X) (hem : Measurable e)
    (hind : IndepFun X e P) (α : ℝ) (β : Fin k → ℝ) (j : Fin k) :
    ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P =
      (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) *
        ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P := by
  have hP := hX.isProbabilityMeasure
  set T : Ω → ℝ := fun ω ↦ X ω ⬝ᵥ β + e ω with hTdef
  have hpair : HasGaussianLaw (fun ω ↦ (T ω, X ω j)) P := greene_pair_coord hX he hind β j
  obtain ⟨hlaw, hvar⟩ := greene_latent_law hX hX0 he hind β
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hVpos : 0 < Var[T; P] := by
    rw [hvar]
    have := variance_nonneg (fun ω ↦ X ω ⬝ᵥ β) P
    linarith
  set w : ℝ≥0 := (Var[fun ω ↦ X ω ⬝ᵥ β; P] + v).toNNReal with hwdef
  have hwv : (w : ℝ) = Var[T; P] := by
    rw [hwdef, Real.coe_toNNReal _ (by rw [← hvar]; exact hVpos.le), hvar]
  have hw : w ≠ 0 := by
    intro h
    have : (w : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hTm : Measurable T :=
    (Finset.measurable_sum _ fun l _ ↦ ((measurable_pi_apply l).comp hXm).mul_const _).add hem
  have hXj : HasGaussianLaw (fun ω ↦ X ω j) P := hpair.snd
  have hXj2 : MemLp (fun ω ↦ X ω j) 2 P := hXj.memLp_two
  have hT2 : MemLp T 2 P := hpair.fst.memLp_two
  have hT0 : ∫ ω, T ω ∂P = 0 := (greene_mean hX hX0 he β).2
  set b : ℝ := cov[fun ω ↦ X ω j, T; P] / Var[T; P] with hb
  set U : Ω → ℝ := fun ω ↦ X ω j - b * T ω with hU
  have hindU : IndepFun T U P := gc_biv_indep hpair hVpos.ne'
  set g : ℝ → ℝ := fun t ↦ max (α + t) 0 with hg
  have hgm : Measurable g := (measurable_const_add α).max measurable_const
  have hY2 : MemLp (fun ω ↦ g (T ω)) 2 P := by
    refine MemLp.of_le ((memLp_const α).add hT2) (hgm.comp hTm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, hg]
    exact cens_abs_le _
  have hU2 : MemLp U 2 P := hXj2.sub (hT2.const_mul b)
  have hTY : Integrable (fun ω ↦ T ω * g (T ω)) P := hT2.integrable_mul hY2
  have hUY : Integrable (fun ω ↦ U ω * g (T ω)) P := hU2.integrable_mul hY2
  -- the decomposition `X_j Y = b(TY) + UY`
  have hdec : ∀ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 = b * (T ω * g (T ω)) + U ω * g (T ω) :=
    fun ω ↦ by simp only [hU, hg, hTdef, add_assoc]; ring
  simp_rw [hdec]
  rw [integral_add (hTY.const_mul b) hUY, integral_const_mul]
  -- `E[UY] = E[U]E[Y] = 0`
  have hindUY : IndepFun U (fun ω ↦ g (T ω)) P := hindU.symm.comp measurable_id hgm
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    rw [hU, integral_sub (hXj2.integrable one_le_two) ((hT2.integrable one_le_two).const_mul b),
      integral_const_mul, hX0 j, hT0, mul_zero, sub_zero]
  rw [hindUY.integral_fun_mul_eq_mul_integral hU2.aestronglyMeasurable
    (hgm.comp hTm).aestronglyMeasurable, hU0, zero_mul, add_zero]
  -- `E[TY] = σ_Y² P[Y* > 0]` (Goldberger)
  have hlaw' : HasLaw T (gaussianReal 0 w) P := hlaw
  have hTY' : ∫ ω, T ω * g (T ω) ∂P = (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
    rw [← greene_shift α hw]
    exact hlaw'.integral_comp (f := fun t ↦ t * g t) (by fun_prop)
  -- `P[Y* > 0] = 1 − π`
  have hprob : (gaussianReal α w).real (Set.Ioi 0) =
      1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0} := by
    have hmap : gaussianReal α w = (P.map T).map (fun t ↦ t + α) := by
      rw [hlaw'.map_eq, gaussianReal_map_add_const, zero_add]
    have hs : {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0} =
        (T ⁻¹' ((fun t ↦ t + α) ⁻¹' Set.Ioi 0))ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ioi, not_lt,
        max_eq_right_iff, hTdef]
      constructor <;> intro h <;> linarith
    rw [hs, probReal_compl_eq_one_sub (hTm (measurableSet_Ioi.preimage
      (measurable_add_const α))), hmap, map_measureReal_apply (measurable_add_const α)
      measurableSet_Ioi, map_measureReal_apply hTm
      (measurableSet_Ioi.preimage (measurable_add_const α)), sub_sub_cancel]
  -- `E[X_j Y*] = cov(X_j, Y*)`
  have hcov : cov[fun ω ↦ X ω j, T; P] = ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P := by
    rw [covariance_eq_sub hXj2 hT2, hT0, mul_zero, sub_zero]
    have e1 : ∀ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) = α * X ω j + X ω j * T ω := fun ω ↦ by
      simp only [hTdef]; ring
    simp_rw [e1]
    rw [integral_add (f := fun ω ↦ α * X ω j) (g := fun ω ↦ X ω j * T ω)
      ((hXj2.integrable one_le_two).const_mul α) (hXj2.integrable_mul hT2),
      integral_const_mul, hX0 j, mul_zero, zero_add]
    rfl
  rw [hTY', hprob, ← hcov, hb, hwv]
  field_simp

/-- **Hansen, (27.4)**, p. 856, **Greene's formula**: in the censored model
`Y* = α + X'β + e`, `Y = max(Y*, 0)` with `X ~ N(0, Σ)` and `e ~ N(0, σ²)` independent of `X`,
`E[XY] = (1 − π)E[XY*] = (1 − π)E[XX']β` and the best linear predictor slope is
`β_BLP = E[XX']⁻¹E[XY] = β(1 − π)`, `π = P[Y = 0]` the censoring probability. -/
theorem eq_27_4 {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hXm : Measurable X) (hem : Measurable e)
    (hind : IndepFun X e P) (α : ℝ) (β : Fin k → ℝ)
    (hQ : (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P).det ≠ 0) :
    (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
        (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) •
          ((Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P) *ᵥ β) ∧
      (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P)⁻¹ *ᵥ
          (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
        (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) • β := by
  have hP := hX.isProbabilityMeasure
  set Q := Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P with hQdef
  have hc : ∀ l, MemLp (fun ω ↦ X ω l) 2 P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).memLp_two
  have he2 : MemLp e 2 P := he.hasGaussianLaw.memLp_two
  have he0 : ∫ ω, e ω ∂P = 0 := by rw [he.integral_eq, integral_id_gaussianReal]
  -- `E[X_j Y*] = (E[XX']β)_j`
  have hlat : ∀ j, ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P = (Q *ᵥ β) j := by
    intro j
    have e1 : ∀ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) =
        α * X ω j + ∑ l, X ω j * X ω l * β l + X ω j * e ω := fun ω ↦ by
      rw [dotProduct, mul_add, mul_add, Finset.mul_sum]
      congr 1
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [e1]
    have hindj : IndepFun (fun ω ↦ X ω j) e P :=
      hind.comp (φ := fun x : Fin k → ℝ ↦ x j) (ψ := id) (measurable_pi_apply j) measurable_id
    have hs : Integrable (fun ω ↦ ∑ l, X ω j * X ω l * β l) P :=
      integrable_finsetSum _ fun l _ ↦ ((hc j).integrable_mul (hc l)).mul_const _
    rw [integral_add (f := fun ω ↦ α * X ω j + ∑ l, X ω j * X ω l * β l)
      (g := fun ω ↦ X ω j * e ω) (((hc j).integrable one_le_two).const_mul α |>.add hs)
      ((hc j).integrable_mul he2), integral_add (f := fun ω ↦ α * X ω j)
      (g := fun ω ↦ ∑ l, X ω j * X ω l * β l) (((hc j).integrable one_le_two).const_mul α) hs,
      integral_const_mul, hX0 j, mul_zero, zero_add,
      hindj.integral_fun_mul_eq_mul_integral (hc j).aestronglyMeasurable he2.aestronglyMeasurable,
      hX0 j, zero_mul, add_zero, integral_finsetSum (f := fun l ω ↦ X ω j * X ω l * β l) _
        fun l _ ↦ ((hc j).integrable_mul (hc l)).mul_const _]
    simp only [mulVec, dotProduct, hQdef, Matrix.of_apply, integral_mul_const]
  have h1 : (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
      (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) • (Q *ᵥ β) := by
    funext j
    rw [greene_cross hv hX hX0 he hXm hem hind α β j, hlat j]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hQ), one_mulVec]

/-- The standard normal product law on `ℝ × ℝ`. -/
noncomputable def greeneP : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The coordinates of `greeneP` are standard normal. -/
theorem greene_coord_laws :
    HasLaw (fun ω : ℝ × ℝ ↦ ω.1) (gaussianReal 0 1) greeneP ∧
      HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 1) greeneP := by
  refine ⟨⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩⟩
  · rw [greeneP, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [greeneP, Measure.map_snd_prod, measure_univ, one_smul]

/-- Non-vacuity of (27.4): one standard normal regressor `X = ω₁` and an independent standard
normal error `e = ω₂` on `(ℝ × ℝ, N(0, 1) ⊗ N(0, 1))` satisfy every hypothesis of `eq_27_4`
(`E[XX'] = 1`). -/
theorem greene_instance :
    HasGaussianLaw (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) greeneP ∧
      (∀ j, ∫ ω, (fun _ : Fin 1 ↦ ω.1) j ∂greeneP = 0) ∧
      HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 (1 : ℝ≥0)) greeneP ∧
      Measurable (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) ∧ Measurable (fun ω : ℝ × ℝ ↦ ω.2) ∧
      IndepFun (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) (fun ω : ℝ × ℝ ↦ ω.2) greeneP ∧
      (Matrix.of fun i l : Fin 1 ↦ ∫ ω, (fun _ : Fin 1 ↦ ω.1) i *
        (fun _ : Fin 1 ↦ ω.1) l ∂greeneP).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := greene_coord_laws
  have hG : HasGaussianLaw (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) greeneP := by
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact h1.hasGaussianLaw.map_fun L
  have hm1 : ∫ ω, ω.1 ∂greeneP = 0 := by rw [h1.integral_eq, integral_id_gaussianReal]
  refine ⟨hG, fun _ ↦ hm1, h2, by fun_prop, measurable_snd, ?_, ?_⟩
  · exact indepFun_prod (X := fun x : ℝ ↦ fun _ : Fin 1 ↦ x) (Y := id) (by fun_prop)
      measurable_id
  · rw [Matrix.det_fin_one, Matrix.of_apply]
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2)
    simp only [Pi.pow_apply, id] at hv
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at hv
    have hsq : ∫ ω, ω.1 * ω.1 ∂greeneP = 1 := by
      have := h1.integral_comp (f := fun x ↦ x * x) (by fun_prop)
      simp only [Function.comp_def] at this
      rw [this]
      simp only [← sq]
      norm_num at hv
      linarith
    simp only [hsq]
    norm_num

end Hansen.CensoringSelection
