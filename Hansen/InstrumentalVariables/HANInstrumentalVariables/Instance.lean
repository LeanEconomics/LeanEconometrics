/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Asymptotics

/-!
# Gaussian IV designs satisfying Assumptions 12.1–12.2

Non-vacuity of `Assumption121` and `Assumption122` (Hansen §§12.15–12.16), on Hayashi's Gaussian
sample space `(ℝ³)^ℕ` with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)`
variables (`Hayashi.SingleEquationGMM.ginstP`).

* **Over-identified** (`inst_assumption122_over`): `Yᵢ = εᵢ`, the endogenous regressor
  `Xᵢ = ξᵢ + εᵢ` (`E[Xe] = 1 ≠ 0`), instruments `Zᵢ = (ξᵢ, ζᵢ)` (`ℓ = 2 > k = 1`), `β = 0`,
  `E[ZZ'] = I₂`, `Ω = E[ZZ'e²] = I₂`; it is also conditionally homoskedastic with `σ² = 1`
  (Hayashi's Assumption 3.7, `inst_homoskedastic_over`).
* **Just identified** (`inst_assumption122_just`): the same equation with the single instrument
  `Zᵢ = ξᵢ` (`ℓ = k = 1`).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM
open scoped ENNReal NNReal

/-- `εᵢ` has every moment. -/
theorem inst_memLp_e (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) p ginstP := by
  have := ginst_isProb_mu
  have hmp := (measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `ξᵢ` has every moment. -/
theorem inst_memLp_xi (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2.1) p ginstP := by
  have := ginst_isProb_mu
  have hmp := ((measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `ζᵢ` has every moment. -/
theorem inst_memLp_zeta (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2.2) p ginstP := by
  have := ginst_isProb_mu
  have hmp := ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ginstMu) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- A scalar `L^p` variable times a fixed vector is in `L^p`. -/
theorem inst_memLp_smul {ι : Type*} [Fintype ι] {f : (ℕ → ℝ × ℝ × ℝ) → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p ginstP) (v : EuclideanSpace ℝ ι) :
    MemLp (fun ω => f ω • v) p ginstP :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp_memLp' hf

/-- The observations `(Yᵢ, Xᵢ, Zᵢ)` of the over-identified design are a random sample. -/
theorem inst_sample_over :
    RandomSample ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX t ω)) :=
  ginst_sample.1.comp ginst_measurable_W

/-- **Non-vacuity of Assumption 12.2 (and 12.1), over-identified**: `Yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`,
`Zᵢ = (ξᵢ, ζᵢ)`, `β = 0`. -/
theorem inst_assumption122_over : Assumption122 ginstP ginstY ginstZ ginstX 0 := by
  have := ginst_isProb
  obtain ⟨h, -, -, -⟩ := ginst_over
  have hy4 : MemLp (ginstY 0) 4 ginstP := inst_memLp_e 4 (by simp)
  have hx4 : MemLp (ginstZ 0) 4 ginstP := by
    have h1 := inst_memLp_smul ((inst_memLp_xi 4 (by simp)).add (inst_memLp_e 4 (by simp)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstZ]
  have hz4 : MemLp (ginstX 0) 4 ginstP := by
    have h1 := (inst_memLp_smul (inst_memLp_xi 4 (by simp))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (inst_memLp_smul (inst_memLp_zeta 4 (by simp)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    convert h1 using 1
    funext ω
    ext a
    fin_cases a <;> simp [ginstX]
  refine ⟨⟨inst_sample_over, hy4.mono_exponent (by norm_num), hx4.mono_exponent (by norm_num),
    hz4.mono_exponent (by norm_num), ?_, h.rank, h.orthogonality 0⟩, hy4, hx4, hz4, ?_⟩
  · rw [ident_ginst_sigmaXX]
    exact Matrix.PosDef.one
  · rw [ginst_smat]
    exact Matrix.PosDef.one

/-- The over-identified design is conditionally homoskedastic, `E[e² | Z] = 1` (Hayashi's
Assumption 3.7 for the same design). -/
theorem inst_homoskedastic_over : Assumption37 ginstP ginstY ginstZ ginstX 0 1 :=
  ginst_over.2.2.2

/-- The observations `(Yᵢ, Xᵢ, ξᵢ)` of the just-identified design are a random sample. -/
theorem inst_sample_just :
    RandomSample ginstP (fun t ω => (ginstY t ω, ginstZ t ω, ginstX1 t ω)) := by
  refine ginst_sample.1.comp (f := fun p : ℝ × ℝ × ℝ =>
    (p.1, (WithLp.toLp 2 ![p.2.1 + p.1] : EuclideanSpace ℝ (Fin 1)),
      (WithLp.toLp 2 ![p.2.1] : EuclideanSpace ℝ (Fin 1)))) ?_
  refine measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp ?_).prodMk
    ((WithLp.measurable_toLp 2 _).comp ?_))
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop

/-- **Non-vacuity of Assumption 12.2 (and 12.1), just identified**: `Yᵢ = εᵢ`, `Xᵢ = ξᵢ + εᵢ`,
the single instrument `Zᵢ = ξᵢ`, `β = 0`: `E[ZZ'] = 1`, `E[ZX'] = 1`, `E[Ze] = 0`,
`Ω = E[Z²e²] = 1`. -/
theorem inst_assumption122_just : Assumption122 ginstP ginstY ginstZ ginstX1 0 := by
  have := ginst_isProb
  have hy4 : MemLp (ginstY 0) 4 ginstP := inst_memLp_e 4 (by simp)
  have hx4 : MemLp (ginstZ 0) 4 ginstP := by
    have h1 := inst_memLp_smul ((inst_memLp_xi 4 (by simp)).add (inst_memLp_e 4 (by simp)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstZ]
  have hz4 : MemLp (ginstX1 0) 4 ginstP := by
    have h1 := inst_memLp_smul (inst_memLp_xi 4 (by simp))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert h1 using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [ginstX1]
  have hzz : sigmaXX ginstP ginstX1 = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * ginstX1 0 ω 0) = ginstMono 0 2 0 0 := by
      funext ω; simp [ginstX1, ginstMono]; ring
    simp only [sigmaXX, Matrix.of_apply]
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  have hzx : sigmaXZ ginstP ginstX1 ginstZ = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * ginstZ 0 ω 0) =
        fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
      funext ω; simp [ginstX1, ginstZ, ginstMono]; ring
    simp only [sigmaXZ, Matrix.of_apply]
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E,
      ginst_m0, ginst_m1, ginst_m2]
    simp
  have hom : smatG ginstP ginstY ginstZ ginstX1 0 = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => gmmG ginstY ginstZ ginstX1 0 0 ω 0 *
        gmmG ginstY ginstZ ginstX1 0 0 ω 0) = ginstMono 2 2 0 0 := by
      funext ω; simp [gmmG, ginst_err, ginstX1, ginstMono]; ring
    simp only [smatG, Matrix.of_apply]
    rw [e, ginst_E, ginst_m0, ginst_m2]
    simp
  refine ⟨⟨inst_sample_just, hy4.mono_exponent (by norm_num), hx4.mono_exponent (by norm_num),
    hz4.mono_exponent (by norm_num), by rw [hzz]; exact Matrix.PosDef.one, ?_, fun a => ?_⟩,
    hy4, hx4, hz4, by rw [hom]; exact Matrix.PosDef.one⟩
  · rw [hzx, Matrix.rank_one, Fintype.card_fin]
  · rw [Fin.fin_one_eq_zero a]
    have e : (fun ω : ℕ → ℝ × ℝ × ℝ => ginstX1 0 ω 0 * olsErr ginstY ginstZ 0 0 ω) =
        ginstMono 1 1 0 0 := by
      funext ω; simp [ginstX1, ginst_err, ginstMono]; ring
    rw [e, ginst_E, ginst_m1]
    simp

end Hansen.InstrumentalVariables
