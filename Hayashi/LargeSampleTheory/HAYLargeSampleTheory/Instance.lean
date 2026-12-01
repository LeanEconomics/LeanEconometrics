/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Setup
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A model satisfying Assumptions 2.1–2.7

Hayashi, *Econometrics* (2000), §2.3, p. 110 ("a trivial but important special case of ergodic
stationarity is that `{yᵢ, xᵢ}` is i.i.d."). Non-vacuity of the assumption bundles of `Setup`:

* a vector i.i.d. sequence with mean zero is a martingale difference sequence with respect to its
  own past (`inst_mdsVec_of_iid`), so random samples supply Assumption 2.5's m.d.s. condition;
* the regression of i.i.d. `N(0, 1)` observations on a constant (`K = 1`, `xᵢ = 1`, `β = 0`) on
  the coordinate space `ℝ^ℕ` with the product Gaussian law satisfies Assumptions 2.1–2.7 with
  `σ² = 1` (`inst_assumptions`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A vector random sample with mean zero is an m.d.s. with respect to its own past (the vector
form of F5's `mds_of_iid`, Hayashi (2.2.15), p. 106). -/
theorem inst_mdsVec_of_iid {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (hg : RandomSample P g) (hint : Integrable (g 0) P)
    (h0 : ∀ a, ∫ ω, g 0 ω a ∂P = 0) : IsMDSVec P (pastFiltration g hg.measurable) g := by
  intro a
  have hca : Measurable fun y : EuclideanSpace ℝ ι => y a := covstat_measurable_coord a
  have hint' : ∀ k, Integrable (g k) P := fun k => (hg.identDistrib k).integrable_iff.2 hint
  refine ⟨fun k => (hca.comp (mds_measurable_pastFiltration hg.measurable k)).stronglyMeasurable,
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hint' k), fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (g k) inferInstance)
      (pastFiltration g hg.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (g i) inferInstance)
      (fun i => (hg.measurable i).comap_le) ((iIndepFun_iff_iIndep _ g P).1 hg.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have hind' : Indep (MeasurableSpace.comap (fun ω => g k ω a) inferInstance)
      (pastFiltration g hg.measurable k) P := by
    refine indep_of_indep_of_le_left hind ?_
    have : (fun ω => g k ω a) = (fun y : EuclideanSpace ℝ ι => y a) ∘ g k := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hca.comap_le
  have h2 := condExp_indep_eq ((hca.comp (hg.measurable k)).comap_le)
    ((pastFiltration g hg.measurable).le k)
    (comap_measurable (fun ω => g k ω a)).stronglyMeasurable hind'
  have hk : ∫ ω, g k ω a ∂P = ∫ ω, g 0 ω a ∂P :=
    ((hg.identDistrib k).comp hca).integral_eq
  rw [hk, h0 a] at h2
  exact h2

/-! ### The Gaussian location model -/

/-- The sample space `ℝ^ℕ` with i.i.d. `N(0, 1)` coordinates. -/
noncomputable def instP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The dependent variable `yᵢ = εᵢ`, the `i`-th coordinate. -/
def instY : ℕ → (ℕ → ℝ) → ℝ := fun t ω => ω t

/-- The single regressor, the constant `xᵢ = 1`. -/
noncomputable def instX : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- `instP` is a probability measure. -/
theorem inst_isProbabilityMeasure : IsProbabilityMeasure instP := by
  unfold instP
  infer_instance

/-- The coordinates are a random sample from `N(0, 1)`. -/
theorem inst_randomSample :
    RandomSample instP instY ∧ IsSampleFrom instP instY (gaussianReal 0 1) :=
  randomSample_coord (gaussianReal 0 1)

/-- `x'0 = 0`, so `εᵢ = yᵢ`. -/
theorem inst_err (t : ℕ) (ω : ℕ → ℝ) : olsErr instY instX 0 t ω = ω t := by
  simp [olsErr, instY]

/-- The constant regressor has the coordinate `1`. -/
theorem inst_x_apply (t : ℕ) (ω : ℕ → ℝ) (a : Fin 1) : instX t ω a = 1 := by
  rw [Fin.fin_one_eq_zero a]
  simp [instX]

/-- `E yᵢ = 0`. -/
theorem inst_integral_coord (t : ℕ) : ∫ ω, ω t ∂instP = 0 := by
  have h := (inst_randomSample.2 t).integral_eq
  simp only [instY] at h
  rw [h, integral_id_gaussianReal]

/-- `E yᵢ² = 1`. -/
theorem inst_integral_sq (t : ℕ) : ∫ ω, ω t ^ 2 ∂instP = 1 := by
  have hl := inst_randomSample.2 t
  have hc := hl.integral_comp (f := fun z : ℝ => z ^ 2) (by fun_prop)
  simp only [instY, Function.comp_def] at hc
  rw [hc]
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- Each coordinate is square integrable. -/
theorem inst_memLp_coord (t : ℕ) (p : NNReal) : MemLp (fun ω : ℕ → ℝ => ω t) p instP :=
  (inst_randomSample.2 t).memLp (memLp_id_gaussianReal p)

/-- Hayashi, Assumptions 2.1–2.7 are jointly satisfiable: the regression of i.i.d. `N(0, 1)`
observations on a constant satisfies Assumptions 2.1–2.4 (`OLSAssumptions`), 2.5, 2.6 and 2.7
(with `σ² = 1`). -/
theorem inst_assumptions :
    OLSAssumptions instP instY instX 0 ∧ Assumption25 instP instY instX 0 ∧
      Assumption26 instP instX ∧ Assumption27 instP instY instX 0 1 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hxc : Measurable fun _ : ℝ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
    measurable_const
  -- Assumption 2.2: `(yᵢ, xᵢ) = f(yᵢ)` with `{yᵢ}` i.i.d.
  have hw : RandomSample instP (fun t ω => (instY t ω, instX t ω)) :=
    hS.comp (f := fun z : ℝ => (z, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (measurable_id.prodMk hxc)
  obtain ⟨hst, herg⟩ := erg_randomSample hw
  have hg : ∀ t ω, olsG instY instX 0 t ω = ω t • EuclideanSpace.single 0 1 := fun t ω => by
    simp [olsG, inst_err, instX]
  have hgS : RandomSample instP (olsG instY instX 0) := by
    have := hS.comp (f := fun z : ℝ => z • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      (measurable_id.smul_const _)
    convert this using 2 with t
    funext ω
    exact hg t ω
  have hgi : Integrable (olsG instY instX 0 0) instP := by
    have h := ((inst_memLp_coord 0 1).integrable le_rfl).smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    convert h using 1
    funext ω
    exact hg 0 ω
  have hsxx : sigmaXX instP instX = 1 := by
    ext a b
    simp [sigmaXX, inst_x_apply, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  refine ⟨⟨fun t => measurable_pi_apply t, fun t => measurable_const, hst, herg, memLp_const _,
    hgi, fun t a => ?_, by simp [hsxx]⟩, ⟨⟨_, inst_mdsVec_of_iid hgS hgi fun a => ?_⟩, ?_, ?_⟩,
    fun a b => ?_, one_pos, fun t => ?_⟩
  · simp [inst_x_apply, inst_err, inst_integral_coord]
  · simp [hg, Fin.fin_one_eq_zero a, inst_integral_coord]
  · have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).comp_memLp' (inst_memLp_coord 0 2)
    convert h using 1
    · funext ω
      exact hg 0 ω
    · norm_num
  · have hsm : smat instP instY instX 0 = 1 := by
      ext a b
      simp [smat, hg, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, ← sq,
        inst_integral_sq]
    simp [hsm]
  · simp only [inst_x_apply, mul_one]
    exact memLp_const 1
  · have hc : MeasurableSpace.comap (instX t) inferInstance = ⊥ :=
      MeasurableSpace.comap_const _
    rw [hc, condExp_bot]
    simp [inst_err, inst_integral_sq]

end Hayashi.LargeSampleTheory
