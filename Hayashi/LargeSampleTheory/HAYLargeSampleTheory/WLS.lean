/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.ModifiedQ
import HAYLargeSampleTheory.ReviewQuestions

/-!
# Estimation with parameterized conditional heteroskedasticity: Analytical Exercise 6

Hayashi, *Econometrics* (2000), §2.8 (pp. 133–137) and Analytical Exercise 6 (pp. 169–170).
With `E(εᵢ² | xᵢ) = zᵢ'α` (2.8.1), `zᵢ = ζ(xᵢ)`, the auxiliary regression (2.8.8)
`εᵢ² = zᵢ'α + ηᵢ`, `ηᵢ = εᵢ² − E(εᵢ² | xᵢ)`, has orthogonal regressors (Review Question 2.8.1).

Proved:
* Analytical Exercise 6(a): under Assumptions 2.1–2.4 for the original regression, (2.8.1),
  `E(ηᵢ²) < ∞`, `E‖zᵢ‖² < ∞` and the rank condition `E(zᵢzᵢ')` nonsingular (the hint), the
  auxiliary regression satisfies Assumptions 2.1–2.4 and the infeasible `α̃` (OLS of `εᵢ²` on
  `zᵢ`) is consistent (`exercise_2_6_a`);
* Analytical Exercise 6(b): `α̂ − α̃ = S_zz⁻¹ (1/n) Σ zᵢvᵢ`,
  `vᵢ = −2(b − β)'xᵢεᵢ + ((b − β)'xᵢ)²` (`exercise_2_6_b`);
* Analytical Exercise 6(c)–(d): if `E(xᵢₐεᵢzᵢ꜀) = 0` (the hint: `E(εᵢ | xᵢ) = 0`) and
  `E|xᵢₐxᵢᵦzᵢ꜀| < ∞`, then `√n(α̂ − α̃) →p 0` (`exercise_2_6_d`), hence `α̂ − α̃ →p 0`
  (`exercise_2_6_c`) and `α̂ →p α` (`exercise_2_6`). The book's (c) is for scalar `xᵢ`; the proof
  here is for any `K`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
  {m : Type*} [Fintype m] [DecidableEq m] {ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m}

/-- Hayashi, (2.8.8) and Analytical Exercise 6, p. 170: `α̃`, the OLS estimate of `α` from the
regression of `εᵢ²` on `zᵢ = ζ(xᵢ)` (infeasible: `εᵢ` is unobserved). -/
noncomputable def alphaTilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ m :=
  olsB (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) n ω

/-- Hayashi, §2.8, p. 136: `α̂`, the OLS estimate from the regression of `eᵢ²` (OLS residuals of
the original regression) on `zᵢ`. -/
noncomputable def alphaHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ m :=
  olsB (fun t ω => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2) (fun t ω => ζ (x t ω)) n ω

omit [Fintype k] [DecidableEq k] [DecidableEq m] in
/-- `Au − Av = A(u − v)`. -/
theorem wls_mulVecE_sub (A : Matrix m m ℝ) (u v : EuclideanSpace ℝ m) :
    mulVecE A u - mulVecE A v = mulVecE A (u - v) := by
  ext i
  simp [slutsky_mulVecE_apply, mul_sub, Finset.sum_sub_distrib]

omit mΩ in
/-- Hayashi, **Analytical Exercise 6(b)** (p. 170): `α̂ − α̃ = S_zz⁻¹ (1/n) Σ zᵢvᵢ` with
`vᵢ = eᵢ² − εᵢ² = −2(b − β)'xᵢεᵢ + ((b − β)'xᵢ)²` ((2.3.10)). -/
theorem exercise_2_6_b (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) :
    alphaHat y x ζ n ω - alphaTilde y x β ζ n ω =
      mulVecE (sxx (fun t ω => ζ (x t ω)) n ω)⁻¹ ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (-2 * inner ℝ (olsB y x n ω - β) (olsG y x β t ω) +
          inner ℝ (x t ω) (olsB y x n ω - β) ^ 2) • ζ (x t ω)) := by
  rw [alphaHat, alphaTilde, olsB, olsB, wls_mulVecE_sub, sxy, sxy, sampleMean, sampleMean,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sub_smul, eq_2_3_10 y x β (olsB y x n ω) t ω]
  congr 1
  ring

/-- Ergodic averages of a function of the data: `(1/n) Σ φ(yᵢ, xᵢ) →p E φ(y₀, x₀)`. -/
theorem wls_ergmean [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : ℝ × EuclideanSpace ℝ k → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω => φ (y 0 ω, x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, φ (y t ω, x t ω))
      atTop (fun _ => ∫ ω, φ (y 0 ω, x 0 ω) ∂P) := by
  obtain ⟨hst, herg⟩ := setup_erg_comp h hφ
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => φ (y t ω, x t ω))
    (fun t => hφ.comp ((h.meas_y t).prodMk (h.meas_x t))) hst herg hint
  exact h1.congr_left fun n => Eventually.of_forall fun ω => by
    simp [sampleMean, smul_eq_mul]

omit [Fintype m] [DecidableEq m] [DecidableEq k] mΩ in
/-- The coordinates of `(1/n) Σ √n vᵢzᵢ` (Analytical Exercise 6(c)–(d)) as
`−2 Σₐ √n(bₐ − βₐ) Aₐ꜀ + Σₐ Σᵦ √n(bₐ − βₐ)(bᵦ − βᵦ) Bₐᵦ꜀` with the sample moments
`Aₐ꜀ = (1/n) Σ εᵢxᵢₐzᵢ꜀`, `Bₐᵦ꜀ = (1/n) Σ xᵢₐxᵢᵦzᵢ꜀`. -/
theorem wls_coord (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) (c : m) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, √(n : ℝ) * (-2 * inner ℝ d (olsG y x β t ω) +
      inner ℝ (x t ω) d ^ 2) * ζ (x t ω) c =
    -2 * ∑ a, √(n : ℝ) * d a * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
    ∑ a, ∑ b, √(n : ℝ) * d a * (d b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      x t ω a * x t ω b * ζ (x t ω) c)) := by
  have hper : ∀ t, √(n : ℝ) * (-2 * inner ℝ d (olsG y x β t ω) + inner ℝ (x t ω) d ^ 2) *
      ζ (x t ω) c = -2 * ∑ a, √(n : ℝ) * d a * (olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
      ∑ a, ∑ b, √(n : ℝ) * d a * (d b * (x t ω a * x t ω b * ζ (x t ω) c)) := fun t => by
    rw [modq_inner, modq_inner, sq, Finset.sum_mul_sum]
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hper]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

omit [DecidableEq m] in
/-- `S_zz →p E(zᵢzᵢ')` (Assumption 2.2 for `zᵢ = ζ(xᵢ)`). -/
theorem wls_plim_szz [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (hζ : Measurable ζ)
    (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P) :
    PlimMat P (sxx (fun t ω => ζ (x t ω))) (sigmaXX P (fun t ω => ζ (x t ω))) := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, ζ w.2) :=
    measurable_fst.prodMk (hζ.comp measurable_snd)
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  exact setup_plim_sxx' h.meas_y (fun t => hζ.comp (h.meas_x t)) hst herg hz2

/-- Hayashi, **Analytical Exercise 6(d)** (p. 170): `√n(α̂ − α̃) →p 0`, under Assumptions
2.1–2.5, the rank condition for `zᵢ`, `E(xᵢₐεᵢzᵢ꜀) = 0` (the hint of (c): `E(εᵢ | xᵢ) = 0`) and
`E|xᵢₐxᵢᵦzᵢ꜀| < ∞` (Lemma 2.4(b)). -/
theorem exercise_2_6_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (alphaHat y x ζ n ω - alphaTilde y x β ζ n ω))
      atTop (fun _ => 0) := by
  have hSi := cmt_plimMat_inv (wls_plim_szz h hζ hz2) hzz
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hc : ∀ a, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a := fun a =>
    (covstat_measurable_coord a).comp measurable_snd
  have hzc : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ k => ζ w.2 c := fun c =>
    (covstat_measurable_coord c).comp (hζ.comp measurable_snd)
  have hAl : ∀ a c, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      olsErr y x β t ω * x t ω a * ζ (x t ω) c) atTop (fun _ => 0) := fun a c => by
    have := wls_ergmean h (φ := fun w => (w.1 - inner ℝ w.2 β) * w.2 a * ζ w.2 c)
      ((he.mul (hc a)).mul (hzc c)) (hA a c)
    rw [show ∫ ω, (y 0 ω - inner ℝ (x 0 ω) β) * x 0 ω a * ζ (x 0 ω) c ∂P = 0 from hA0 a c]
      at this
    exact this
  have hBl : ∀ a b c, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      x t ω a * x t ω b * ζ (x t ω) c) atTop
      (fun _ => ∫ ω, x 0 ω a * x 0 ω b * ζ (x 0 ω) c ∂P) := fun a b c =>
    wls_ergmean h (φ := fun w => w.2 a * w.2 b * ζ w.2 c) (((hc a).mul (hc b)).mul (hzc c))
      (hB a b c)
  have hd := modq_plim_d (k := k) h
  have hOp := modq_isOpOne_d h h5
  have hV : ∀ c, TendstoInMeasure P (fun (n : ℕ) ω =>
      -2 * ∑ a, √(n : ℝ) * (olsB y x n ω - β) a * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
        olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
      ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * ((olsB y x n ω - β) b *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * ζ (x t ω) c))) atTop
      (fun _ => 0) := fun c => by
    have h1 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, √(n : ℝ) * (olsB y x n ω - β) a *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω * x t ω a * ζ (x t ω) c)) atTop
        (fun _ => 0) := by
      have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ =>
        (stochorder_isop_mul_isOpOne (hAl a c) (hOp a)).congr_left fun n =>
          Eventually.of_forall fun ω => mul_comm _ _
      simpa using this
    have h2 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a *
        ((olsB y x n ω - β) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          x t ω a * x t ω b * ζ (x t ω) c))) atTop (fun _ => 0) := by
      have hu : ∀ a b, TendstoInMeasure P (fun (n : ℕ) ω => (olsB y x n ω - β) b *
          ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * ζ (x t ω) c)) atTop 0 :=
        fun a b => by
          have h0 := cmt_plim_mul (hd b) (hBl a b c)
          rw [zero_mul] at h0
          exact h0
      have hw : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, √(n : ℝ) * (olsB y x n ω - β) a *
          ((olsB y x n ω - β) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            x t ω a * x t ω b * ζ (x t ω) c))) atTop (fun _ => 0) := fun a => by
        have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun b _ =>
          (stochorder_isop_mul_isOpOne (hu a b) (hOp a)).congr_left fun n =>
            Eventually.of_forall fun ω => mul_comm _ _
        simpa using this
      have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ => hw a
      simpa using this
    have h3 := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const
      (P := P) (tendsto_const_nhds (x := (-2 : ℝ)))) h1) h2
    simp only [mul_zero, add_zero] at h3
    exact h3
  have hVv : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
      (√(n : ℝ) * (-2 * inner ℝ (olsB y x n ω - β) (olsG y x β t ω) +
        inner ℝ (x t ω) (olsB y x n ω - β) ^ 2)) • ζ (x t ω)) atTop (fun _ => 0) := by
    rw [modes_tendstoInMeasure_euclidean_iff]
    intro c
    refine ((hV c).congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => by simp)
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← wls_coord y x β ζ n ω (olsB y x n ω - β) c]
  have h4 := setup_plim_mulVecE hSi hVv
  have hz0 : mulVecE (sigmaXX P (fun t ω => ζ (x t ω)))⁻¹ (0 : EuclideanSpace ℝ m) = 0 := by
    ext i
    simp [slutsky_mulVecE_apply]
  rw [hz0] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = √(n : ℝ) • (alphaHat y x ζ n ω - alphaTilde y x β ζ n ω)
  rw [exercise_2_6_b]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, slutsky_mulVecE_apply, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Hayashi, **Analytical Exercise 6(c)** (p. 170): `α̂ − α̃ →p 0` (from (d)). -/
theorem exercise_2_6_c [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (fun n ω => alphaHat y x ζ n ω - alphaTilde y x β ζ n ω) atTop
      (fun _ => 0) := by
  have h1 := exercise_2_6_d h h5 hζ hz2 hzz hA hA0 hB
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√(n : ℝ))⁻¹) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have h2 := theorem_6_6_pair hc h1 (g := fun p : ℝ × EuclideanSpace ℝ m => p.1 • p.2)
    (continuous_fst.smul continuous_snd).continuousAt
  simp only [zero_smul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have : (√(n : ℝ))⁻¹ * √(n : ℝ) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn))
  simp only [smul_smul, this, one_smul]

/-- Hayashi, **Analytical Exercise 6(a)** (p. 170): with (2.8.1) `E(εᵢ² | xᵢ) = zᵢ'α`, finite
second moments of `ηᵢ = εᵢ² − zᵢ'α` and of `zᵢ`, and the rank condition on `E(zᵢzᵢ')` (the hint),
the auxiliary regression (2.8.8) satisfies Assumptions 2.1–2.4 (its regressors are orthogonal
to `ηᵢ` by Review Question 2.8.1), so `α̃ →p α` (Proposition 2.1(a)). -/
theorem exercise_2_6_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (hζ : Measurable ζ)
    {α : EuclideanSpace ℝ m} (hz2 : ∀ t, MemLp (fun ω => ζ (x t ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hη : ∀ t, MemLp (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) 2 P)
    (hcond : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance]
      =ᵐ[P] fun ω => inner ℝ (ζ (x t ω)) α) :
    OLSAssumptions P (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) α ∧
      TendstoInMeasure P (alphaTilde y x β ζ) atTop (fun _ => α) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => ((w.1 - inner ℝ w.2 β) ^ 2, ζ w.2) :=
    (he.pow_const 2).prodMk (hζ.comp measurable_snd)
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  have hzα : ∀ t, Measurable fun ω => inner ℝ (ζ (x t ω)) α := fun t =>
    (continuous_id.inner continuous_const).measurable.comp (hζ.comp (h.meas_x t))
  have hA : OLSAssumptions P (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) α := by
    refine ⟨fun t => (setup_measurable_err h.meas_y h.meas_x β t).pow_const 2,
      fun t => hζ.comp (h.meas_x t), hst, herg, hz2 0, ?_, fun t a => ?_, hzz⟩
    · refine Integrable.of_eval_piLp fun c => ?_
      have := (hη 0).integrable_mul ((hz2 0).eval_piLp c)
      exact this.congr (ae_of_all _ fun ω => by simp [olsG, olsErr])
    · have hcm : StronglyMeasurable[MeasurableSpace.comap (x t) inferInstance]
          fun ω => inner ℝ (ζ (x t ω)) α :=
        (((continuous_id.inner continuous_const).measurable.comp hζ).comp
          (comap_measurable (x t))).stronglyMeasurable
      have h0 : P[fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α |
          MeasurableSpace.comap (x t) inferInstance] =ᵐ[P] 0 := by
        have hi1 : Integrable (fun ω => olsErr y x β t ω ^ 2) P := by
          have := (hη t).integrable one_le_two
          refine (this.add ((hz2 t).integrable one_le_two |>.inner_const α)).congr
            (ae_of_all _ fun ω => ?_)
          simp
        have h1 := condExp_sub hi1 ((hz2 t).integrable one_le_two |>.inner_const α)
          (MeasurableSpace.comap (x t) inferInstance)
        rw [condExp_of_stronglyMeasurable (h.meas_x t).comap_le hcm
          ((hz2 t).integrable one_le_two |>.inner_const α)] at h1
        filter_upwards [h1, hcond t] with ω h1ω h2ω
        rw [show (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) =
          (fun ω => olsErr y x β t ω ^ 2) - fun ω => inner ℝ (ζ (x t ω)) α from rfl, h1ω]
        simp [h2ω]
      have := review_2_8_1 (h.meas_x t) (hη t) h0
        (f := fun z => ζ z a) ((covstat_measurable_coord a).comp hζ) ((hz2 t).eval_piLp a)
      simpa [olsErr] using this
  exact ⟨hA, prop_2_1_a hA⟩

/-- Hayashi, §2.8, p. 136 and Analytical Exercise 6: "when `εᵢ` is replaced by `eᵢ` in the
regression (2.8.8), the OLS estimator `α̂` is consistent for `α`". -/
theorem exercise_2_6 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) {α : EuclideanSpace ℝ m}
    (hz2 : ∀ t, MemLp (fun ω => ζ (x t ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hη : ∀ t, MemLp (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) 2 P)
    (hcond : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance]
      =ᵐ[P] fun ω => inner ℝ (ζ (x t ω)) α)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (alphaHat y x ζ) atTop (fun _ => α) := by
  have h1 := (exercise_2_6_a h hζ hz2 hzz hη hcond).2
  have h2 := exercise_2_6_c h h5 hζ (hz2 0) hzz hA hA0 hB
  have h3 := cmt_plim_add h2 h1
  rw [zero_add] at h3
  exact h3.congr_left fun n => Eventually.of_forall fun ω => by simp

end Hayashi.LargeSampleTheory
