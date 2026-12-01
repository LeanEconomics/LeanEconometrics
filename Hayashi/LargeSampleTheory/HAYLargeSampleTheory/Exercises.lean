/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Instance
import HAYLargeSampleTheory.OLSAsymptotics
import EMFErgodicStationary.SampleMean

/-!
# Analytical Exercises of Chapter 2

Hayashi, *Econometrics* (2000), Analytical Exercises, pp. 168–176. Exercises proved elsewhere:
1–2 in F4 (`moments_exercise_2_1`, `modes_chebychev_wlln`), 4 (`prop_2_4`), 8 (`exercise_2_8`),
9 (`exercise_2_9_a`–`exercise_2_9_d`). See the source map for the others.

Proved here:
* Analytical Exercise 3: Proposition 2.1 for random samples (Assumptions 2.2′ and 2.5′),
  as a special case of Proposition 2.1 (`exercise_2_3`);
* Analytical Exercise 10(c), corrected: for a covariance-stationary process with `γⱼ = 0` for
  `j ≥ 3` (e.g. MA(2)), `Var(√n ȳₙ) = γ₀ + 2[(1 − 1/n)γ₁ + (1 − 2/n)γ₂]` holds for `n ≥ 2`
  (`exercise_2_10_c`); for `n = 1` the printed formula gives `γ₀ − 2γ₂`, while
  `Var(√1 ȳ₁) = γ₀`, and the MA(2) process `yₜ = εₜ + εₜ₋₂` with i.i.d. `N(0, 1)` errors has
  `γ₂ = 1 ≠ 0` (`exercise_2_10_c_printed_false`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, **Analytical Exercise 3** (pp. 168–169), Proposition 2.1 for random samples: under
Assumptions 2.1, 2.3, 2.4 and 2.2′ (`{yᵢ, xᵢ}` is a random sample), `b` is consistent; under the
additional Assumption 2.5′ (`S = E(gᵢgᵢ')` finite) `√n(b − β) →d N(0, Avar(b))`. Part (a): it is
a special case of Proposition 2.1, since a random sample is ergodic stationary and the mean-zero
i.i.d. `gᵢ` are an m.d.s. -/
theorem exercise_2_3 [IsProbabilityMeasure P] (hw : RandomSample P (fun t ω => (y t ω, x t ω)))
    (hx2 : MemLp (x 0) 2 P) (hg : Integrable (olsG y x β 0) P)
    (h0 : ∀ a, ∫ ω, x 0 ω a * olsErr y x β 0 ω ∂P = 0) (hrank : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      (MemLp (olsG y x β 0) 2 P →
        TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
          (fun _ => P) (multivariateGaussian 0 (avar P y x β))) := by
  have hy : ∀ t, Measurable (y t) := fun t => measurable_fst.comp (hw.measurable t)
  have hx : ∀ t, Measurable (x t) := fun t => measurable_snd.comp (hw.measurable t)
  obtain ⟨hst, herg⟩ := erg_randomSample hw
  have hf : ∀ a, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a * (w.1 - inner ℝ w.2 β) :=
    fun a => ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h : OLSAssumptions P y x β := ⟨hy, hx, hst, herg, hx2, hg, fun t a => by
    have hid := ((hw.identDistrib t).comp (hf a)).integral_eq
    simp only [Function.comp_def] at hid
    simp only [olsErr]
    rw [hid]
    exact h0 a, hrank⟩
  refine ⟨prop_2_1_a h, fun hg2 => ols_asymp_normal h ?_ hg2⟩
  have hgS : RandomSample P (olsG y x β) := hw.comp (setup_measurable_gmap β)
  refine ⟨_, inst_mdsVec_of_iid hgS hg fun a => ?_⟩
  rw [← clt_integral_euclidean_apply hg a, setup_integral_g h]
  rfl

/-- Hayashi, **Analytical Exercise 10(c)** (p. 173), corrected: for a covariance-stationary
process with `γⱼ = 0` for `j ≥ 3` (an MA(2) process), and `n ≥ 2`,
`Var(√n ȳₙ) = γ₀ + 2[(1 − 1/n)γ₁ + (1 − 2/n)γ₂]` (F5's (6.5.2)). -/
theorem exercise_2_10_c {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsCovStationary P X)
    (h3 : ∀ j, 3 ≤ j → autocov P X j = 0) {n : ℕ} (hn : 2 ≤ n) :
    Var[fun ω => √(n : ℝ) * sampleMean X n ω; P] =
      autocov P X 0 + 2 * ((1 - 1 / (n : ℝ)) * autocov P X 1 +
        (1 - 2 / (n : ℝ)) * autocov P X 2) := by
  rw [eq_6_5_2 hX (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
    rw [h3 (l + 1 + 1 + 1) (by omega), mul_zero]]
  push_cast
  ring

/-- The MA(2) process `yₜ = εₜ₊₂ + εₜ` (`θ₁ = 0`, `θ₂ = 1`) with i.i.d. `N(0, 1)` errors. -/
def exMA2 (t : ℕ) (ω : ℕ → ℝ) : ℝ := ω (t + 2) + ω t

/-- `E(εᵢεⱼ) = 0` for `i ≠ j`. -/
theorem ex_integral_mul_coord {i j : ℕ} (hij : i ≠ j) : ∫ ω, ω i * ω j ∂instP = 0 := by
  have hP := inst_isProbabilityMeasure
  have hind : IndepFun (fun ω : ℕ → ℝ => ω i) (fun ω => ω j) instP :=
    inst_randomSample.1.indep.indepFun hij
  have h := hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
  simp only [Pi.mul_apply] at h
  rw [h, inst_integral_coord i]
  simp

/-- Hayashi, Analytical Exercise 10(c) (p. 173), as printed, is false for `n = 1`: by (6.5.2)
`Var(√1 ȳ₁) = γ₀`, while the printed formula gives `γ₀ + 2[0·γ₁ − γ₂] = γ₀ − 2γ₂`; for the MA(2)
process `yₜ = εₜ₊₂ + εₜ` with i.i.d. `N(0, 1)` errors `γ₂ = 1`, so the two differ. -/
theorem exercise_2_10_c_printed_false :
    IsCovStationary instP exMA2 ∧ autocov instP exMA2 2 = 1 ∧
      Var[fun ω => √((1 : ℕ) : ℝ) * sampleMean exMA2 1 ω; instP] ≠
        autocov instP exMA2 0 + 2 * ((1 - 1 / ((1 : ℕ) : ℝ)) * autocov instP exMA2 1 +
          (1 - 2 / ((1 : ℕ) : ℝ)) * autocov instP exMA2 2) := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hφ : Measurable fun x : ℕ → ℝ => x 2 + x 0 :=
    (measurable_pi_apply 2).add (measurable_pi_apply 0)
  have hst : IsStrictlyStationary instP exMA2 :=
    stat_comp_future (fun t => measurable_pi_apply t) (erg_randomSample hS).1 hφ
  have hm : ∀ t, Measurable (exMA2 t) := fun t =>
    (measurable_pi_apply (t + 2)).add (measurable_pi_apply t)
  have hL2' : ∀ i, MemLp (fun ω : ℕ → ℝ => ω i) 2 instP := fun i => by
    simpa using inst_memLp_coord i 2
  have hL : ∀ t, MemLp (exMA2 t) 2 instP := fun t => (hL2' (t + 2)).add (hL2' t)
  have hcs : IsCovStationary instP exMA2 := covstat_of_stationary hm hst (hL 0)
  have hL2 : ∀ i, MemLp (fun ω : ℕ → ℝ => ω i) 2 instP := fun i => by
    simpa using inst_memLp_coord i 2
  have hmean : ∀ t, ∫ ω, exMA2 t ω ∂instP = 0 := fun t => by
    have i1 : Integrable (fun ω : ℕ → ℝ => ω (t + 2)) instP := (hL2 (t + 2)).integrable one_le_two
    have i2 : Integrable (fun ω : ℕ → ℝ => ω t) instP := (hL2 t).integrable one_le_two
    simp only [exMA2]
    rw [integral_add i1 i2, inst_integral_coord, inst_integral_coord, add_zero]
  have hint : ∀ i j : ℕ, Integrable (fun ω : ℕ → ℝ => ω i * ω j) instP := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have hcov : ∀ s t, cov[exMA2 s, exMA2 t; instP] =
      ∫ ω, (ω (s + 2) * ω (t + 2) + ω (s + 2) * ω t + ω s * ω (t + 2) + ω s * ω t) ∂instP := by
    intro s t
    rw [covariance_eq_sub (hL s) (hL t), hmean, hmean, mul_zero, sub_zero]
    congr 1
    funext ω
    simp only [exMA2, Pi.mul_apply]
    ring
  have hsplit : ∀ a b c d : ℕ, ∫ ω, (ω a * ω b + ω a * ω c + ω d * ω b + ω d * ω c) ∂instP =
      ∫ ω, ω a * ω b ∂instP + ∫ ω, ω a * ω c ∂instP + ∫ ω, ω d * ω b ∂instP +
        ∫ ω, ω d * ω c ∂instP := fun a b c d => by
    have i12 : Integrable (fun ω : ℕ → ℝ => ω a * ω b + ω a * ω c) instP :=
      (hint a b).add (hint a c)
    have i123 : Integrable (fun ω : ℕ → ℝ => ω a * ω b + ω a * ω c + ω d * ω b) instP :=
      i12.add (hint d b)
    rw [integral_add i123 (hint d c), integral_add i12 (hint d b),
      integral_add (hint a b) (hint a c)]
  have hsq : ∀ i : ℕ, ∫ ω, ω i * ω i ∂instP = 1 := fun i => by
    simpa [sq] using inst_integral_sq i
  have h2 : autocov instP exMA2 2 = 1 := by
    rw [autocov, hcov, hsplit, ex_integral_mul_coord (by norm_num : (2 + 2 : ℕ) ≠ 0 + 2),
      ex_integral_mul_coord (by norm_num : (2 + 2 : ℕ) ≠ 0),
      ex_integral_mul_coord (by norm_num : (2 : ℕ) ≠ 0), hsq]
    norm_num
  have h0 : autocov instP exMA2 0 = 2 := by
    rw [autocov, hcov, hsplit, ex_integral_mul_coord (by norm_num : (0 + 2 : ℕ) ≠ 0),
      ex_integral_mul_coord (by norm_num : (0 : ℕ) ≠ 0 + 2), hsq, hsq]
    norm_num
  refine ⟨hcs, h2, ?_⟩
  rw [eq_6_5_2 hcs one_pos, h0, h2]
  norm_num

end Hayashi.LargeSampleTheory
