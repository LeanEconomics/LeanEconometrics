/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Asymptotics

/-!
# Estimating the error variance and `S`

Hayashi, *Econometrics* (2000), §3.5, pp. 210–212, with Analytical Exercise 2 (pp. 244–245).

Proved:
* (3.5.4)–(3.5.6) for any estimate `δ̂` (`eq_3_5_4`, `eq_3_5_5`, `eq_3_5_6`) and
  **Proposition 3.2**: `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` for residuals from any consistent estimator,
  under Assumptions 3.1, 3.2, `E(zᵢzᵢ')` and `E(εᵢ²)` finite (`prop_3_2`; Chapter 2's Review
  Question 2.3.5 with `zᵢ` as regressors, footnote 10's Cauchy–Schwarz step giving `E|zᵢₗεᵢ| < ∞`);
* the entrywise expansion of `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` (3.5.10) around the true errors
  (`gestS_entry`, the general-`K, L` form of Analytical Exercise 2's (∗));
* **Analytical Exercise 2** for any `K` and `L` (the book takes `K = L = 1`): (a) the first term
  converges to `S` (`exercise_3_2_a`), (b) `E|zᵢₗxᵢₐxᵢᵦεᵢ| < ∞` by Cauchy–Schwarz, using
  Assumption 3.6 (`exercise_3_2_b`), (c)–(d) the second and third terms vanish
  (`exercise_3_2_c`, `exercise_3_2_d`);
* **Proposition 3.4**: `Ŝ →p S` for any consistent `δ̂` under Assumptions 3.1, 3.2 and 3.6
  with `S` finite (`prop_3_4`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### Proposition 3.2 -/

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.4), p. 210: `ε̂ᵢ = yᵢ − zᵢ'δ̂ = εᵢ − zᵢ'(δ̂ − δ)`. -/
theorem eq_3_5_4 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (z t ω) δhat = olsErr y z δ t ω - inner ℝ (z t ω) (δhat - δ) :=
  eq_2_3_9 y z δ δhat t ω

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.5), p. 210: `ε̂ᵢ² = εᵢ² − 2(δ̂ − δ)'zᵢεᵢ + (δ̂ − δ)'zᵢzᵢ'(δ̂ − δ)`. -/
theorem eq_3_5_5 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (z t ω) δhat) ^ 2 = olsErr y z δ t ω ^ 2 -
      2 * inner ℝ (δhat - δ) (olsG y z δ t ω) + inner ℝ (z t ω) (δhat - δ) ^ 2 :=
  eq_2_3_10 y z δ δhat t ω

omit mΩ [DecidableEq l] in
/-- Hayashi, (3.5.6), p. 210: `(1/n)Σ ε̂ᵢ² = (1/n)Σ εᵢ² − 2(δ̂ − δ)'(1/n)Σ zᵢεᵢ
+ (δ̂ − δ)'((1/n)Σ zᵢzᵢ')(δ̂ − δ)`. -/
theorem eq_3_5_6 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δ δhat : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) δhat) ^ 2 =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y z δ t ω ^ 2 -
        2 * inner ℝ (δhat - δ) (gbar y z δ n ω) +
        inner ℝ (δhat - δ) (mulVecE (sxx z n ω) (δhat - δ)) :=
  ols_resid_sq_mean y z δ δhat n ω

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, footnote 10 (p. 210): `E|zᵢₗεᵢ| < ∞` by Cauchy–Schwarz when `E(zᵢzᵢ')` and
`E(εᵢ²)` are finite: `zᵢεᵢ` is integrable. -/
theorem gestS_integrable_zε {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {δ : EuclideanSpace ℝ l} (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P) :
    Integrable (olsG y z δ 0) P :=
  memLp_one_iff_integrable.1 (he.smul hz2 : MemLp (fun ω => olsErr y z δ 0 ω • z 0 ω) 1 P)

omit [DecidableEq k] [DecidableEq l] [Fintype k] in
/-- Hayashi, **Proposition 3.2** (p. 210): for any consistent estimator `δ̂` of `δ`, with
`ε̂ᵢ = yᵢ − zᵢ'δ̂`, under Assumptions 3.1 and 3.2 with `E(zᵢzᵢ')` and `E(εᵢ²)` finite,
`(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` (Chapter 2's Review Question 2.3.5 with `zᵢ` as regressors:
no orthogonality is needed). -/
theorem prop_3_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2)
      atTop (fun _ => ∫ ω, olsErr y z δ 0 ω ^ 2 ∂P) := by
  obtain ⟨hst', herg'⟩ := gset_erg_comp hy hz hx hst herg
    (f := fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => (w.1, w.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact ols_review_2_3_5 hy hz hst' herg' hz2 (gestS_integrable_zε hz2 he) he.integrable_sq hδ

/-! ### Estimating `S` -/

/-- Hayashi, (3.5.10), p. 212: `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` with `ε̂ᵢ = yᵢ − zᵢ'δ̂`. -/
noncomputable def sHatG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2 * (x t ω a * x t ω b)

omit mΩ [DecidableEq k] [DecidableEq l] [Fintype k] in
/-- Hayashi, Analytical Exercise 2's (∗) (p. 244) for general `K`, `L`: with `d = δ̂ − δ`,
`Ŝₐᵦ = (1/n)Σ gᵢₐgᵢᵦ − 2Σ_c d_c (1/n)Σ zᵢ_c εᵢxᵢₐxᵢᵦ + Σ_{c,e} d_c d_e (1/n)Σ zᵢ_c zᵢₑ xᵢₐxᵢᵦ`. -/
theorem gestS_entry (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l)
    (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (a b : k) :
    sHatG y z x δhat n ω a b =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, gmmG y z x δ t ω a * gmmG y z x δ t ω b -
        2 * ∑ c, (δhat n ω - δ) c * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b)) := by
  simp only [sHatG, Matrix.of_apply]
  have hpt : ∀ t, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2 * (x t ω a * x t ω b) =
      gmmG y z x δ t ω a * gmmG y z x δ t ω b -
        2 * ∑ c, (δhat n ω - δ) c * (z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e *
          (z t ω c * z t ω e * (x t ω a * x t ω b)) := by
    intro t
    have hi : inner ℝ (z t ω) (δhat n ω - δ) = ∑ c, (δhat n ω - δ) c * z t ω c := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [eq_2_3_9 y z δ (δhat n ω), hi]
    simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
    set ε := olsErr y z δ t ω
    set d := δhat n ω - δ
    have e1 : ∑ c, d c * (z t ω c * ε * (x t ω a * x t ω b)) =
        (∑ c, d c * z t ω c) * (ε * (x t ω a * x t ω b)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, ∑ e, d c * d e * (z t ω c * z t ω e * (x t ω a * x t ω b)) =
        (∑ c, d c * z t ω c) ^ 2 * (x t ω a * x t ω b) := by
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

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- The coordinates of `gᵢ` are functions of `wᵢ`. -/
theorem gestS_measurable_gcoord [Finite k] (δ : EuclideanSpace ℝ l) (a : k) :
    Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      ((w.1 - inner ℝ w.2.1 δ) • w.2.2) a :=
  (covstat_measurable_coord a).comp (gset_measurable_gmap (k := k) δ)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(a)** (p. 244), for any `K`, `L`: the first term of (∗)
converges to `S = E(gᵢgᵢ')` when `S` is finite (Assumption 3.2 and the ergodic theorem). -/
theorem exercise_3_2_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, gmmG y z x δ t ω a * gmmG y z x δ t ω b)
      atTop (fun _ => smatG P y z x δ a b) := by
  have hint : Integrable (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) P :=
    (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h := gset_ergmean hy hz hx hst herg (f := fun w =>
    ((w.1 - inner ℝ w.2.1 δ) • w.2.2) a * ((w.1 - inner ℝ w.2.1 δ) • w.2.2) b)
    ((gestS_measurable_gcoord δ a).mul (gestS_measurable_gcoord δ b)) hint
  exact h

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(b)** (p. 244), for any `K`, `L`: `E(zᵢ_c xᵢₐxᵢᵦεᵢ)` exists
and is finite, by Cauchy–Schwarz on the product of `xᵢₐεᵢ` (in `L²` since `S` is finite) and
`xᵢᵦzᵢ_c` (in `L²` by Assumption 3.6, which is where it is used). -/
theorem exercise_3_2_b {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} (h36 : Assumption36 P z x)
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) (a b : k) (c : l) :
    Integrable (fun ω => z 0 ω c * olsErr y z δ 0 ω * (x 0 ω a * x 0 ω b)) P := by
  have h := (lln_memLp_two_coord hg2 a).integrable_mul (h36 b c)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, gmmG, PiLp.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(c)** (p. 244), for any `K`, `L`: if `δ̂` is consistent,
the second term of (∗) converges to `0` in probability. -/
theorem exercise_3_2_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ))
    (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => 2 * ∑ c, (δhat n ω - δ) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b)))
      atTop (fun _ => 0) := by
  have hd0 : TendstoInMeasure P (fun n ω => δhat n ω - δ) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_iff_sub.1 hδ
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (δhat n ω - δ) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      w.2.1 c * (w.1 - inner ℝ w.2.1 δ) * (w.2.2 a * w.2.2 b) := fun c =>
    (((covstat_measurable_coord c).comp (measurable_fst.comp measurable_snd)).mul
      (measurable_fst.sub ((continuous_fst.comp continuous_snd).inner
        continuous_const).measurable)).mul
      (((covstat_measurable_coord a).comp (measurable_snd.comp measurable_snd)).mul
        ((covstat_measurable_coord b).comp (measurable_snd.comp measurable_snd)))
  have h2 : ∀ c, TendstoInMeasure P (fun (n : ℕ) ω => (δhat n ω - δ) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, z t ω c * olsErr y z δ t ω * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c
    have h := gset_ergmean hy hz hx hst herg (hm c) (exercise_3_2_b h36 hg2 a b c)
    have := cmt_plim_mul (hd c) h
    simp only [zero_mul] at this
    exact this
  have h2s := setup_plim_sum Finset.univ fun c _ => h2 c
  have := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (2 : ℝ)))) h2s
  simp only [Finset.sum_const_zero, mul_zero] at this
  exact this

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 2(d)** (p. 245), for any `K`, `L`: if `δ̂` is consistent,
the third term of (∗) converges to `0` in probability (Assumption 3.6 makes
`E|zᵢ_c zᵢₑ xᵢₐxᵢᵦ|` finite). -/
theorem exercise_3_2_d [Finite k] {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) {δhat : ℕ → Ω → EuclideanSpace ℝ l}
    (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ c, ∑ e, (δhat n ω - δ) c * (δhat n ω - δ) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b)))
      atTop (fun _ => 0) := by
  have := Fintype.ofFinite k
  have hd0 : TendstoInMeasure P (fun n ω => δhat n ω - δ) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_iff_sub.1 hδ
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (δhat n ω - δ) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hzm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => w.2.1 c :=
    fun c => (covstat_measurable_coord c).comp (measurable_fst.comp measurable_snd)
  have hxm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => w.2.2 c :=
    fun c => (covstat_measurable_coord c).comp (measurable_snd.comp measurable_snd)
  have h3 : ∀ c e, TendstoInMeasure P (fun (n : ℕ) ω => (δhat n ω - δ) c * (δhat n ω - δ) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω c * z t ω e * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c e
    have hint : Integrable (fun ω => z 0 ω c * z 0 ω e * (x 0 ω a * x 0 ω b)) P := by
      have h := (h36 a c).integrable_mul (h36 b e)
      exact h.congr (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
    have h := gset_ergmean hy hz hx hst herg (((hzm c).mul (hzm e)).mul ((hxm a).mul (hxm b)))
      hint
    have := cmt_plim_mul (cmt_plim_mul (hd c) (hd e)) h
    simp only [zero_mul] at this
    exact this
  have h3s := setup_plim_sum Finset.univ fun c _ =>
    setup_plim_sum Finset.univ fun e _ => h3 c e
  simp only [Finset.sum_const_zero] at h3s
  exact h3s

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Proposition 3.4** (p. 212): if `δ̂` is consistent for `δ`, `S = E(gᵢgᵢ')` exists
and is finite, and Assumptions 3.1, 3.2 and 3.6 hold, then `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ' →p S`
(3.5.10), for any `K` and `L` (the proof of Analytical Exercise 2). -/
theorem prop_3_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, z t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, z t ω, x t ω))) {δ : EuclideanSpace ℝ l}
    (h36 : Assumption36 P z x) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    {δhat : ℕ → Ω → EuclideanSpace ℝ l} (hδ : TendstoInMeasure P δhat atTop (fun _ => δ)) :
    PlimMat P (sHatG y z x δhat) (smatG P y z x δ) := by
  intro a b
  have h1 := exercise_3_2_a hy hz hx hst herg hg2 a b
  have h2 := exercise_3_2_c hy hz hx hst herg h36 hg2 hδ a b
  have h3 := exercise_3_2_d hy hz hx hst herg h36 hδ a b
  have h4 := cmt_plim_add (gasy_plim_sub h1 h2) h3
  simp only [sub_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = sHatG y z x δhat n ω a b
  rw [gestS_entry y z x δ δhat n ω a b]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.5.10), p. 212: `Ŝ` is measurable when `δ̂` is. -/
theorem gestS_measurable [Finite k] {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) {δhat : ℕ → Ω → EuclideanSpace ℝ l}
    (hδ : ∀ n, Measurable (δhat n)) (n : ℕ) : Measurable (sHatG y z x δhat n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [sHatG, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact (((hy t).sub ((continuous_fst.inner continuous_snd).measurable.comp
    ((hz t).prodMk (hδ n)))).pow_const 2).mul
    (((covstat_measurable_coord a).comp (hx t)).mul ((covstat_measurable_coord b).comp (hx t)))

end Hayashi.SingleEquationGMM
