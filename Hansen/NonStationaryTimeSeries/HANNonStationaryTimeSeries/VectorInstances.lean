/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.VectorUnitRoot
import HANNonStationaryTimeSeries.Instances

/-!
# Non-vacuity of the vector limit theorems

Hansen, *Econometrics*, Chapter 16: the hypotheses of the vector Theorems 16.1, 16.6, 16.16
(`p = 1`) and 16.22 (`r = 0`, trace form) are satisfied by i.i.d. standard Gaussian vectors
`e_t ∼ N(0, I_m)`: under `⊗_{t ∈ ℕ} N(0, I_m)` the coordinate process is strictly stationary and
ergodic (an i.i.d. sequence, F5's `erg_randomSample`), each coordinate is a martingale
difference sequence for the natural filtration of the vector process (independence of `e_k` from
the past, `condExp_indep_eq`), and `E e_0 e_0' = I = A Aᵀ` with `A = I`.

* `vins_hyps`: the hypotheses; `vins_theorem_16_1_vec`, `vins_theorem_16_6_vec`,
  `vins_theorem_16_16_p1`, `vins_theorem_16_22_trace`: the theorems applied.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

/-- The law `N(0, I_m)` on `ι → ℝ`. -/
noncomputable abbrev vinsMu (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The law `⊗_{t ∈ ℕ} N(0, I_m)` of an i.i.d. Gaussian vector sequence. -/
noncomputable abbrev vinsP (ι : Type*) [Fintype ι] : Measure (ℕ → ι → ℝ) :=
  Measure.infinitePi fun _ : ℕ => vinsMu ι

/-- The coordinate process is a random sample. -/
theorem vins_randomSample (ι : Type*) [Fintype ι] :
    RandomSample (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) :=
  (randomSample_coord (vinsMu ι)).1

/-- The law of one coordinate `e_k^{(a)}` is `N(0, 1)`. -/
theorem vins_map_coord {ι : Type*} [Fintype ι] (k : ℕ) (a : ι) :
    (vinsP ι).map (fun ω : ℕ → ι → ℝ => ω k a) = gaussianReal 0 1 := by
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => vinsMu ι) k).map_eq
  have h2 := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).map_eq
  have e : (fun ω : ℕ → ι → ℝ => ω k a) = (fun x : ι → ℝ => x a) ∘ fun ω => ω k := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply a) (measurable_pi_apply k), h1]
  exact h2

/-- Moments of a coordinate: `e_k^{(a)} ∈ L²`, mean zero. -/
theorem vins_coord_moments {ι : Type*} [Fintype ι] (k : ℕ) (a : ι) :
    MemLp (fun ω : ℕ → ι → ℝ => ω k a) 2 (vinsP ι) ∧
      ∫ ω, ω k a ∂(vinsP ι) = 0 := by
  have hm : Measurable fun ω : ℕ → ι → ℝ => ω k a :=
    (measurable_pi_apply a).comp (measurable_pi_apply k)
  have hL : MemLp id 2 ((vinsP ι).map fun ω : ℕ → ι → ℝ => ω k a) := by
    rw [vins_map_coord]
    exact memLp_id_gaussianReal 2
  refine ⟨hL.comp_of_map hm.aemeasurable, ?_⟩
  have h := integral_map (μ := vinsP ι) hm.aemeasurable
    (aestronglyMeasurable_id (μ := (vinsP ι).map fun ω : ℕ → ι → ℝ => ω k a))
  simp only [id] at h
  rw [← h, vins_map_coord, integral_id_gaussianReal]

/-- `E e_0 e_0' = I`. -/
theorem vins_cov {ι : Type*} [Fintype ι] [DecidableEq ι] :
    vfcCov (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) = 1 := by
  have h0 := (measurePreserving_eval_infinitePi (fun _ : ℕ => vinsMu ι) 0).map_eq
  have htr : ∀ a b : ι, ∫ ω, ω 0 a * ω 0 b ∂(vinsP ι) = ∫ x, x a * x b ∂(vinsMu ι) := by
    intro a b
    rw [← h0, integral_map (measurable_pi_apply 0).aemeasurable
      ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable]
  have h2 : ∀ a : ι, (vinsMu ι).map (fun x : ι → ℝ => x a) = gaussianReal 0 1 := fun a =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).map_eq
  ext a b
  simp only [vfcCov, Matrix.one_apply]
  rw [htr]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have h := integral_map (μ := vinsMu ι) (measurable_pi_apply a).aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    rw [h2] at h
    have hs := sti_gauss_sq 1
    simp only [NNReal.coe_one] at hs
    rw [← hs, h]
    exact integral_congr_ae (ae_of_all _ fun x => (sq _).symm)
  · simp only [hab, ↓reduceIte]
    have hind := (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) fun _ => aemeasurable_id).indepFun hab
    have h := hind.integral_mul_eq_mul_integral (measurable_pi_apply a).aestronglyMeasurable
      (measurable_pi_apply b).aestronglyMeasurable
    simp only [id, Pi.mul_apply] at h
    rw [h]
    have ha : ∫ x, x a ∂(vinsMu ι) = 0 := by
      have h := integral_map (μ := vinsMu ι) (measurable_pi_apply a).aemeasurable
        (f := fun y : ℝ => y) (by fun_prop)
      simp only at h
      rw [h2] at h
      rw [← h, integral_id_gaussianReal]
    rw [ha, zero_mul]

/-- **Non-vacuity of the vector hypotheses**: under `⊗ N(0, I_m)` the coordinate process is a
strictly stationary ergodic sequence, each coordinate is a martingale difference sequence for
the natural filtration of the vector process, square integrable, and `E e_0 e_0' = I·Iᵀ`. -/
theorem vins_hyps {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ a, IsMDS (vinsP ι) (pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k)
        (vins_randomSample ι).measurable) fun k ω => ω k a) ∧
      IsStrictlyStationary (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) ∧
      IsErgodicProc (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) ∧
      (∀ a, MemLp (fun ω : ℕ → ι → ℝ => ω 0 a) 2 (vinsP ι)) ∧
      (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ =
        vfcCov (vinsP ι) (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) := by
  have hX := vins_randomSample ι
  obtain ⟨hst, herg⟩ := erg_randomSample hX
  refine ⟨fun a => ?_, hst, herg, fun a => (vins_coord_moments 0 a).1, ?_⟩
  · refine ⟨fun k => ((measurable_pi_apply a).comp
      (mds_measurable_pastFiltration hX.measurable k)).stronglyMeasurable,
      fun k => (vins_coord_moments k a).1.integrable one_le_two, fun k => ?_⟩
    have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k) inferInstance)
        (pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) hX.measurable k) (vinsP ι) := by
      have h := indep_iSup_of_disjoint
        (m := fun i => MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω i) inferInstance)
        (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hX.indep)
        (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
      rwa [_root_.iSup_singleton] at h
    have hle : MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k a) inferInstance ≤
        MeasurableSpace.comap (fun ω : ℕ → ι → ℝ => ω k) inferInstance := by
      rw [show (fun ω : ℕ → ι → ℝ => ω k a) = (fun x : ι → ℝ => x a) ∘ fun ω => ω k from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply a).comap_le
    have hind' := indep_of_indep_of_le_left hind hle
    have h2 := condExp_indep_eq
      (((measurable_pi_apply a).comp (hX.measurable k)).comap_le)
      ((pastFiltration (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) hX.measurable).le k)
      (comap_measurable (fun ω : ℕ → ι → ℝ => ω k a)).stronglyMeasurable hind'
    rw [(vins_coord_moments k a).2] at h2
    exact h2
  · rw [vins_cov, Matrix.transpose_one, Matrix.one_mul]

/-- Hansen, **Theorem 16.1** (vector) for i.i.d. `N(0, I_m)` errors: the partial-sum process
converges to a standard `m`-dimensional Brownian motion. -/
theorem vins_theorem_16_1_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (vfcPsp (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k)) atTop
      (vfcLin 1) (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_1_vec h1 h2 h3 h4 h5

/-- Hansen, **Theorem 16.6** (vector, basic application) for i.i.d. `N(0, I_m)` errors. -/
theorem vins_theorem_16_6_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω,
      vslSxe (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω)) atTop
      (fun W => (vfcLin 1 W, vslIto 1 W)) (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_6_vec h1 h2 h3 h4 h5

/-- Hansen, **Theorem 16.16** (`p = 1`) for i.i.d. `N(0, I_m)` errors:
`nÂ →d (∫dW W')(∫WW')⁻¹`. -/
theorem vins_theorem_16_16_p1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω =>
      (n : ℝ) • vurAhat (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω) atTop
      (fun W => 1 * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * (1 : Matrix ι ι ℝ)⁻¹)
      (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_16_p1 h1 h2 h3 h4 h5 (by simp)

/-- Hansen, **Theorem 16.22** (`r = 0`, trace form) for i.i.d. `N(0, I_m)` errors. -/
theorem vins_theorem_16_22_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => vurTrace (fun (k : ℕ) (ω : ℕ → ι → ℝ) => ω k) n ω)
      atTop (fun W => ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace)
      (fun _ => vinsP ι) (vfcWiener ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vins_hyps (ι := ι)
  exact theorem_16_22_trace h1 h2 h3 h4 h5 (by simp)

end Hansen.NonStationaryTimeSeries
