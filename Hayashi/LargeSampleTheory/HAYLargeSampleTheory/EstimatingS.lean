/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.OLSAsymptotics

/-!
# Estimating `S = E(εᵢ²xᵢxᵢ')` consistently

Hayashi, *Econometrics* (2000), §2.5, pp. 123–126, with Analytical Exercise 4 (p. 169).

Proved:
* the entrywise expansion of `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` (2.5.1) around the true errors, the
  general-`K` form of (2.5.2)–(2.5.3) (`estS_entry`);
* **Proposition 2.4**: if `β̂` is consistent, `S` is finite and Assumptions 2.1, 2.2 and 2.6 hold,
  then `Ŝ →p S` (`prop_2_4`), for any number of regressors (the book sketches `K = 1`; Analytical
  Exercise 4 asks for the `K = 1` step, which the general proof contains: the cross moments
  `E|xᵢⱼεᵢxᵢₖxᵢₗ|` are finite by Cauchy–Schwarz);
* with `β̂ = b`, (2.5.4): `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` under Assumptions 2.1–2.6 (`eq_2_5_4`);
* the data-matrix form (2.5.1′) `Ŝ = X'BX/n` with `B = diag(ε̂ᵢ²)` (`eq_2_5_1'`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, (2.5.1), p. 123: `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` with `ε̂ᵢ = yᵢ − xᵢ'β̂`. -/
noncomputable def sHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (βhat : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2 * (x t ω a * x t ω b)

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.5.2)–(2.5.3), pp. 124, for general `K`: with `d = β̂ − β`,
`Ŝₐᵦ = (1/n)Σ gᵢₐgᵢᵦ − 2 Σ_c d_c (1/n)Σ gᵢ_c xᵢₐxᵢᵦ + Σ_{c,e} d_c d_e (1/n)Σ xᵢ_c xᵢₑ xᵢₐxᵢᵦ`. -/
theorem estS_entry (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (βhat : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (a b : k) :
    sHat y x βhat n ω a b =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsG y x β t ω a * olsG y x β t ω b -
        2 * ∑ c, (βhat n ω - β) c * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          olsG y x β t ω c * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (βhat n ω - β) c * (βhat n ω - β) e * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, x t ω c * x t ω e * (x t ω a * x t ω b)) := by
  simp only [sHat, Matrix.of_apply]
  have hpt : ∀ t, (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2 * (x t ω a * x t ω b) =
      olsG y x β t ω a * olsG y x β t ω b -
        2 * ∑ c, (βhat n ω - β) c * (olsG y x β t ω c * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (βhat n ω - β) c * (βhat n ω - β) e *
          (x t ω c * x t ω e * (x t ω a * x t ω b)) := by
    intro t
    have hi : inner ℝ (x t ω) (βhat n ω - β) = ∑ c, (βhat n ω - β) c * x t ω c := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [eq_2_3_9 y x β (βhat n ω), hi]
    simp only [olsG, PiLp.smul_apply, smul_eq_mul]
    set ε := olsErr y x β t ω
    set d := βhat n ω - β
    have e1 : ∑ c, d c * (ε * x t ω c * (x t ω a * x t ω b)) =
        (∑ c, d c * x t ω c) * (ε * (x t ω a * x t ω b)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, ∑ e, d c * d e * (x t ω c * x t ω e * (x t ω a * x t ω b)) =
        (∑ c, d c * x t ω c) ^ 2 * (x t ω a * x t ω b) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum (s := Finset.range n)]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf

omit [Fintype k] [DecidableEq k] in
/-- The ergodic theorem for a sample moment `(1/n) Σ f(yᵢ, xᵢ)` of the data (Hayashi, p. 102). -/
theorem estS_ergmean [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    {f : ℝ × EuclideanSpace ℝ k → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (y 0 ω, x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (y t ω, x t ω))
      atTop (fun _ => ∫ ω, f (y 0 ω, x 0 ω) ∂P) := by
  have h := (ergthm_comp (X := fun t ω => (y t ω, x t ω)) (fun t => (hy t).prodMk (hx t))
    hst herg hf hint).2
  exact h.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

omit [DecidableEq k] in
/-- The coordinates of `gᵢ` are functions of the data. -/
theorem estS_measurable_gcoord (β : EuclideanSpace ℝ k) (a : k) :
    Measurable fun w : ℝ × EuclideanSpace ℝ k => ((w.1 - inner ℝ w.2 β) • w.2) a :=
  (covstat_measurable_coord a).comp (setup_measurable_gmap β)

omit [DecidableEq k] in
/-- Hayashi, **Proposition 2.4** (p. 124) and **Analytical Exercise 4** (p. 169): if `β̂` is
consistent for `β`, `S = E(gᵢgᵢ')` is finite (`E‖gᵢ‖² < ∞`), and Assumptions 2.1, 2.2 and 2.6
hold, then `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ' →p S`, for any number `K` of regressors. -/
theorem prop_2_4 [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (h26 : Assumption26 P x)
    (hg2 : MemLp (olsG y x β 0) 2 P) {βhat : ℕ → Ω → EuclideanSpace ℝ k}
    (hβ : TendstoInMeasure P βhat atTop (fun _ => β)) :
    PlimMat P (sHat y x βhat) (smat P y x β) := by
  intro a b
  have hd0 : TendstoInMeasure P (fun n ω => βhat n ω - β) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hβ
    exact this
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (βhat n ω - β) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hxm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 c := fun c =>
    (covstat_measurable_coord c).comp measurable_snd
  -- the three sample moments
  have h1 := estS_ergmean hy hx hst herg ((estS_measurable_gcoord β a).mul
    (estS_measurable_gcoord β b))
    ((lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b))
  have h2 : ∀ c, TendstoInMeasure P (fun n ω => (βhat n ω - β) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsG y x β t ω c * (x t ω a * x t ω b))) atTop (fun _ => 0) := by
    intro c
    have h := estS_ergmean hy hx hst herg ((estS_measurable_gcoord β c).mul
      ((hxm a).mul (hxm b))) ((lln_memLp_two_coord hg2 c).integrable_mul (h26 a b))
    have := cmt_plim_mul (hd c) h
    simp only [zero_mul] at this
    exact this
  have h3 : ∀ c e, TendstoInMeasure P (fun n ω => (βhat n ω - β) c * (βhat n ω - β) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω c * x t ω e * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c e
    have h := estS_ergmean hy hx hst herg (((hxm c).mul (hxm e)).mul ((hxm a).mul (hxm b)))
      ((h26 c e).integrable_mul (h26 a b))
    have := cmt_plim_mul (cmt_plim_mul (hd c) (hd e)) h
    simp only [zero_mul] at this
    exact this
  have h2s := setup_plim_sum Finset.univ fun c _ => h2 c
  have h3s := setup_plim_sum Finset.univ fun c _ =>
    setup_plim_sum Finset.univ fun e _ => h3 c e
  have hm2 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-2 : ℝ)) atTop (fun _ => -2) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h4 := cmt_plim_add (cmt_plim_add h1 (cmt_plim_mul hm2 h2s)) h3s
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = sHat y x βhat n ω a b
  rw [estS_entry y x β βhat n ω a b]
  simp only [olsG, olsErr, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- Hayashi, (2.5.4), p. 124: if Assumption 2.6 is added to the hypotheses of Proposition 2.3,
`Ŝ` with the OLS residuals is consistent for `S` and `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)`. -/
theorem eq_2_5_4 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) :
    PlimMat P (sHat y x (olsB y x)) (smat P y x β) ∧
      PlimMat P (avarHat x (sHat y x (olsB y x))) (avar P y x β) := by
  have hS := prop_2_4 h.meas_y h.meas_x h.stationary h.ergodic h26 h5.g_sq (prop_2_1_a h)
  exact ⟨hS, prop_2_1_c h hS⟩

omit mΩ [Fintype k] [DecidableEq k] in
/-- Hayashi, (2.5.1′), p. 125: `Ŝ = X'BX/n` with `B = diag(ε̂₁², …, ε̂ₙ²)`. -/
theorem eq_2_5_1' {n : ℕ} (X : Matrix (Fin n) k ℝ) (e : Fin n → ℝ) :
    (n : ℝ)⁻¹ • (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X) =
      Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i, e i ^ 2 * (X i a * X i b) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring


end Hayashi.LargeSampleTheory
