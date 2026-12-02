/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANTimeSeries.MixingCLT
import HANTimeSeries.Estimation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-vacuity: instances for the mixing CLT and the AR(p) theorems (Hansen Ch 14)

Bruce E. Hansen, *Econometrics* (2022), Chapter 14. The hypotheses of the mixing theorems and
of Theorems 14.28–14.29 are jointly satisfiable:

* an independent process has summable `α(ℓ)^e` for every `e > 0` (`mix_summable_iid`);
* the i.i.d. `N(0, 1)` process on `ℤ` (F5's `as_gaussian_iid`) satisfies every hypothesis of
  Theorem 14.15 with `r = 3` (`theorem_14_15_instance`), and is not purely deterministic: its
  projection errors are the (nonzero) centred values themselves (`inst_gaussian_projErr`), so
  Theorems 14.28–14.29 apply to it (`theorem_14_29_instance`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For mutually independent `X_t`, `Σ_ℓ α(ℓ)^e < ∞` for every `e > 0` (only `α(0)` is
nonzero, Theorem 14.14). -/
theorem mix_summable_iid {E : Type*} [MeasurableSpace E] {X : ℤ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {e : ℝ} (he : 0 < e) :
    Summable fun ℓ : ℕ => alphaMix P X ℓ ^ e := by
  refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ => ?_
  have h1 : 1 ≤ ℓ := by
    rw [Finset.mem_singleton] at hℓ
    omega
  rw [theorem_14_14_alpha hX hind h1, Real.zero_rpow he.ne']

/-- The law of the standard Gaussian i.i.d. process on `ℤ`. -/
noncomputable abbrev instGauss : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The coordinate process `u_t(ω) = ω_t`. -/
def instU (t : ℤ) (ω : ℤ → ℝ) : ℝ := ω t

/-- The Gaussian i.i.d. process has every moment. -/
theorem inst_memLp (r : ℝ) : MemLp (instU 0) (ENNReal.ofReal r) instGauss := by
  have hmp : MeasurePreserving (fun ω : ℤ → ℝ => ω 0) instGauss (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ 0
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal r) ENNReal.ofReal_ne_top
  rw [← hmp.map_eq] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1 h

/-- Hansen, Theorem 14.15, non-vacuity: the i.i.d. `N(0, 1)` process on `ℤ` is measurable,
strictly stationary, mean zero, has `E|u|³ < ∞` and `Σ_ℓ α(ℓ)^{1/2−1/3} < ∞`. -/
theorem theorem_14_15_instance :
    (∀ t, Measurable (instU t)) ∧ IsStrictlyStationary instGauss instU ∧
      ∫ ω, instU 0 ω ∂instGauss = 0 ∧ MemLp (instU 0) (ENNReal.ofReal 3) instGauss ∧
      Summable fun ℓ : ℕ => alphaMix instGauss instU ℓ ^ (1 / 2 - 1 / 3 : ℝ) := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hwn, -⟩ := as_gaussian_whiteNoise
  exact ⟨hm, (as_iid_int hm hind hid).1, hwn.2.1 0, inst_memLp 3,
    mix_summable_iid hm hind (by norm_num)⟩

/-- The Gaussian i.i.d. process is not purely deterministic: each centred value is orthogonal
to the closed span of its past, so it is its own projection error, which is nonzero. -/
theorem inst_gaussian_projErr (h : IsCovStationary instGauss instU) (t : ℤ) :
    projErr (centLift instGauss instU h.1) t ≠ 0 := by
  obtain ⟨hwn0, h10⟩ := as_gaussian_whiteNoise
  have hwn : IsWhiteNoise instGauss instU := hwn0
  have h1 : autocov instGauss instU 0 = 1 := h10
  set V := centLift instGauss instU h.1 with hV
  have := proj_complete V t
  have horth : V t ∈ (pastSpan V t)ᗮ := by
    have hsub : (Submodule.span ℝ (V '' Set.Iio t)) ≤ (Submodule.span ℝ {V t})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      have hts : t - s ≠ 0 := by
        have := Set.mem_Iio.1 hs
        omega
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [hV, linproc_gram h, hwn.2.2 _ hts]
    have hcl : pastSpan V t ≤ (Submodule.span ℝ {V t})ᗮ :=
      Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := hcl hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]
    exact this
  have hp : (pastSpan V t).starProjection (V t) = 0 :=
    by rw [Submodule.starProjection_apply_eq_zero_iff]; exact horth
  unfold projErr
  rw [hp, sub_zero]
  intro h0
  have hn := linproc_norm_centLift h t
  rw [← hV, h0, norm_zero, h1, Real.sqrt_one] at hn
  exact zero_ne_one hn

/-- Hansen, Theorems 14.28–14.29, non-vacuity: the i.i.d. `N(0, 1)` process satisfies their
hypotheses (strictly stationary, ergodic, square integrable, not purely deterministic). -/
theorem theorem_14_29_instance :
    ∃ (hm : ∀ t, Measurable (instU t)) (hst : IsStrictlyStationary instGauss instU)
      (hL : MemLp (instU 0) 2 instGauss),
      IsErgodicProc instGauss instU ∧
        ∀ t, projErr (centLift instGauss instU (covstat_of_stationary hm hst hL).1) t ≠ 0 := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hst, herg⟩ := as_iid_int hm hind hid
  have hL : MemLp (instU 0) 2 instGauss := by simpa using inst_memLp 2
  exact ⟨hm, hst, hL, herg, inst_gaussian_projErr (covstat_of_stationary hm hst hL)⟩

end Hansen.TimeSeries
