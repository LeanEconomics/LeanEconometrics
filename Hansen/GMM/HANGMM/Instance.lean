/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Nonlinear
import HANInstrumentalVariables.Instance
import HANRestrictedEstimation.Instances

/-!
# Non-vacuity: designs satisfying the hypotheses of the chapter's theorems

The designs are Hansen Chapter 12's (`Hansen.InstrumentalVariables.Instance`, built on Hayashi's
Gaussian design `ginstP`): i.i.d. `(εᵢ, ξᵢ, ζᵢ)` standard normal, `Yᵢ = εᵢ`, one endogenous
regressor `Xᵢ = ξᵢ + εᵢ`, `β = 0`, and either two instruments `Zᵢ = (ξᵢ, ζᵢ)` (overidentified,
`ℓ = 2 > k = 1`) or one, `Zᵢ = ξᵢ` (just identified). The errors are conditionally homoskedastic.

* overidentified: Theorems 13.3, 13.4, 13.7 (`hinst_theorem_13_3`), 13.6 (`hinst_theorem_13_6`),
  13.14 (`hinst_theorem_13_14`), 13.15 (`hinst_theorem_13_15`), and with the restriction `β = 0`
  (`R = 1`, `q = 1`) Theorems 13.9, 13.10, 13.12 (`hinst_restricted`) and 13.11 with
  `r(β) = β` (`hinst_theorem_13_11`);
* just identified: Theorem 13.3 and `V(W) = (Q'Ω⁻¹Q)⁻¹` for every `W` (`hinst_just`);
* Proposition 13.1: `prop_13_1_instance` (module `Nonlinear`).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.RestrictedEstimation

/-- The overidentified design satisfies Assumption 12.2 with `ℓ = 2 > k = 1`, and Theorems 13.3,
13.4 and 13.7 apply: with `Ŵ = I`, `√n(β̂ − β) →d N(0, V(I))`; with the two-step weight from
2SLS residuals, `√n(β̂ − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem hinst_theorem_13_3 :
    have := ginst_isProb
    Assumption122 ginstP ginstY ginstZ ginstX 0 ∧ Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
          (gmmEst ginstY ginstZ ginstX (fun _ _ => 1) n ω - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst ginstY ginstZ ginstX
          (fun n ω => (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX) n ω)⁻¹) n ω - 0))
        atTop id (fun _ => ginstP) (multivariateGaussian 0
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX 0)⁻¹ *
            sigmaXZ ginstP ginstX ginstZ)⁻¹) := by
  intro this
  exact ⟨inst_assumption122_over, by simp,
    gdist_fixed_weight inst_assumption122_over Matrix.PosDef.one,
    gwt_two_step_tsls inst_assumption122_over⟩

/-- The overidentified design is conditionally homoskedastic, so Theorem 13.6 applies. -/
theorem hinst_theorem_13_6 :
    smatG ginstP ginstY ginstZ ginstX 0 = (1 : ℝ) • sigmaXX ginstP ginstX ∧
      sandwich (sigmaXZ ginstP ginstX ginstZ) (sigmaXX ginstP ginstX)⁻¹
          (smatG ginstP ginstY ginstZ ginstX 0) =
        ((sigmaXZ ginstP ginstX ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX 0)⁻¹ *
          sigmaXZ ginstP ginstX ginstZ)⁻¹ := by
  have := ginst_isProb
  obtain ⟨h1, h2, -⟩ := theorem_13_6 inst_assumption122_over inst_homoskedastic_over
  exact ⟨h1, h2⟩

/-- In the overidentified design, Theorem 13.14 applies with the uncentred weight from 2SLS
residuals: `J →d χ²_{ℓ−k} = χ²₁`. -/
theorem hinst_theorem_13_14 :
    have := ginst_isProb
    have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 2) - Fintype.card (Fin 1))
      (by simp)
    TendstoInDistribution (jHansen ginstY ginstZ ginstX
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))) atTop id (fun _ => ginstP)
      (chiSq (Fintype.card (Fin 2) - Fintype.card (Fin 1))) := by
  intro _ hc
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  exact (theorem_13_14 (by simp) h hS
    (gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1))
    (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design with the first instrument as the maintained set (`Z_a = ξ`,
Hayashi's selector `ginstF`), Theorem 13.15 applies: `C →d χ²₁`. -/
theorem hinst_theorem_13_15 :
    have := ginst_isProb
    have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 2) - Fintype.card (Fin 1))
      (by simp)
    TendstoInDistribution (cStat ginstY ginstZ ginstX ginstF
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
        (fun n ω => ginstF.transpose * sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX) n ω *
          ginstF)) atTop id (fun _ => ginstP)
      (chiSq (Fintype.card (Fin 2) - Fintype.card (Fin 1))) := by
  intro _ hc
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  have hSm := gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1)
  obtain ⟨hF, hFQ⟩ := ginst_over_subset
  have hSt := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const ginstF.transpose) hS)
    (gasy_plimMat_const ginstF)
  exact (theorem_13_15 (by simp) h ginstF hF hFQ hS hSm hSt
    (fun n => setup_measurable_matMul (setup_measurable_matMul measurable_const (hSm n))
      measurable_const) (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design, the restriction `β = 0` (`R = 1`, `c = 0`, `q = 1`) satisfies
Assumption 8.1, and Theorems 13.9, 13.10 and 13.12 apply. -/
theorem hinst_restricted :
    have := ginst_isProb
    Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst ginstY ginstZ ginstX
          (fun _ _ => 1) n ω) ((sxz ginstX ginstZ n ω).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          sxz ginstX ginstZ n ω)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (mdV (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            sigmaXZ ginstP ginstX ginstZ) (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 1)) (by simp)
      TendstoInDistribution (distStat ginstY ginstZ ginstX
          (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) atTop id
        (fun _ => ginstP) (chiSq (Fintype.card (Fin 1))) := by
  intro this
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have h81 : Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    ⟨Matrix.rank_one, by simp⟩
  refine ⟨h81, theorem_13_9 h (fun _ => measurable_const) (gasy_plimMat_const 1)
    Matrix.PosDef.one h81, ?_⟩
  intro hc
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  exact (theorem_13_12 h hS (gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1))
    (fun n ω => lrt_sHat_symm _ _ _ _ n ω) h81 (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design with `r(β) = β` (Assumption 8.3 at `β = 0`, Hansen Chapter 8's
`instDr`), `Ŵ = I` and `β̂_cgmm = 0` (the only point of `{r = 0}`), Theorem 13.11 applies. -/
theorem hinst_theorem_13_11 :
    have := ginst_isProb
    Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr (ofLp (0 : EuclideanSpace ℝ (Fin 1))) ∧
      TendstoInDistribution (fun (n : ℕ) (_ : ℕ → ℝ × ℝ × ℝ) =>
          √(n : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (mdV (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            sigmaXZ ginstP ginstX ginstZ)
          (Miao.StructuralEstimation.gm_jacobian
            (instDr (ofLp (0 : EuclideanSpace ℝ (Fin 1)))))ᵀ)) := by
  intro this
  have hjac : ∀ θ, Miao.StructuralEstimation.gm_jacobian (instDr θ) = 1 := fun θ => by
    ext i j; fin_cases i; fin_cases j; simp [Miao.StructuralEstimation.gm_jacobian, instDr]
  have h83 : Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr
      (ofLp (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨by simp, ⟨1, one_pos, fun θ _ j => ?_⟩, fun i j => ?_, ?_⟩
    · have : (fun θ' : Fin 1 → ℝ => θ' j) = fun θ' => instDr θ j θ' := by
        funext θ'; fin_cases j; simp [instDr]
      rw [this]
      exact (instDr θ j).hasStrictFDerivAt
    · simp only [hjac]; exact continuousAt_const
    · rw [hjac]; exact Matrix.rank_one
  refine ⟨h83, theorem_13_11 inst_assumption122_over (fun _ => measurable_const)
    (gasy_plimMat_const 1) Matrix.PosDef.one (fun _ _ => Matrix.PosSemidef.one) h83
    (βt := fun _ _ => 0) (fun _ => measurable_const) fun n ω => ⟨by simp, fun θ hθ => ?_⟩⟩
  have : θ = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).injective
    simpa using hθ
  rw [this]

/-- The just-identified design satisfies Assumption 12.2 with `ℓ = k = 1`; Theorem 13.3 applies,
and `V(W) = (Q'Ω⁻¹Q)⁻¹` for every nonsingular `W` (`geff_just`). -/
theorem hinst_just :
    Assumption122 ginstP ginstY ginstZ ginstX1 0 ∧
      ∀ W : Matrix (Fin 1) (Fin 1) ℝ, W.det ≠ 0 →
        sandwich (sigmaXZ ginstP ginstX1 ginstZ) W (smatG ginstP ginstY ginstZ ginstX1 0) =
          ((sigmaXZ ginstP ginstX1 ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX1 0)⁻¹ *
            sigmaXZ ginstP ginstX1 ginstZ)⁻¹ := by
  have := ginst_isProb
  have h := inst_assumption122_just
  refine ⟨h, fun W hW => geff_just _ _ _ ?_ hW h.omega_posDef.det_pos.ne'⟩
  have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).1 h.base.rank
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

end Hansen.GMM
