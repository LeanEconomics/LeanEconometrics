/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Regression

/-!
# The pairs bootstrap for least squares (Hansen §10.28, Theorem 10.18, pp. 294–295)

The bootstrap least squares estimator `β̂* = (Σ X*ₖX*ₖ')⁻¹ Σ X*ₖY*ₖ` (10.32) of a bootstrap
sample of pairs. Hansen's argument: `√n(β̂* − β̂) = Q̂*⁻¹ n^{−1/2} Σ X*ₖe*ₖ` with `e*ₖ` the least
squares residual of the drawn observation (10.33); `Q̂* →p* Q` by the bootstrap WLLN and
`n^{−1/2} Σ X*ₖe*ₖ →d* N(0, Ω)` by the bootstrap CLT.

* `pb_wlln_core`: the deterministic bootstrap WLLN, by Chebyshev's inequality and (10.13).
* `pb_identity`: `β̂* − β̂ = Q̂*⁻¹(w̄* − w̄)` for the scores `wᵢ = Xᵢêᵢ` whenever `Q̂*` and `Q̂` are
  invertible (`w̄ = 0` by the normal equations).
* `pb_core`: conditionally on a sample along which `Q̂ → Q`, `Ω̂ → Ω`, `max‖Xᵢeᵢ‖ = o(√n)`,
  `max‖Xᵢ‖ = o(n^{1/4})` and `β̂` converges, `√n(β̂* − β̂) →d N(0, Q⁻¹ΩQ⁻¹)` under the bootstrap
  probability (`clt_core`, the WLLN, the inverse by continuity and Slutsky's theorem).
* **Theorem 10.18**, first statement (`theorem_10_18`): under Assumption 7.2,
  `√n(β̂* − β̂) →d* N(0, V_β)`. As printed the display reads `√n(θ̂* − θ̂)`; the statement is for
  `β̂*` (corrections). The inputs are Chapter 7's `Q̂ →p Q`, `Ω̂ →p Ω` (`theorem_7_6`), `β̂ →p β`
  (`eq_7_2`) and F4's maximum bound, combined by the subsequence principle.
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal

/-! ### The bootstrap weak law, deterministic form -/

/-- `n⁻¹ Σ (vᵢ − v̄)² ≤ n⁻¹ Σ vᵢ²`. -/
theorem pb_var_le (n : ℕ) (v : Fin (n + 1) → ℝ) :
    ((n : ℝ) + 1)⁻¹ * ∑ i, (v i - smean n v) * (v i - smean n v) ≤
      ((n : ℝ) + 1)⁻¹ * ∑ i, v i ^ 2 := by
  have h := (eq_10_11 n 0 (fun i _ => v i) () ()).2
  rw [h]
  have : 0 ≤ smean n v * smean n v := mul_self_nonneg _
  simp only [sq]
  linarith

/-- **The bootstrap weak law**, deterministic form (Hansen, proof of Theorem 10.2, p. 299): if
the samples `vₘ` (of size `sₘ + 1`) have `v̄ₘ → c` and `n⁻² Σ vᵢ² → 0`, then `v̄*ₘ → c` in
bootstrap probability. -/
theorem pb_wlln_core {s : ℕ → ℕ} (v : (m : ℕ) → Fin (s m + 1) → ℝ) {c : ℝ}
    (hmean : Tendsto (fun m => smean (s m) (v m)) atTop (𝓝 c))
    (hsq : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i, v m i ^ 2)) atTop
      (𝓝 0)) :
    TendstoInMeasure bootMeasure (fun m b => bmean (s m) (v m) b) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i, v m i ^ 2) /
      (ε / 2) ^ 2) atTop (𝓝 0) := by
    simpa using hsq.div_const ((ε / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m => measureReal_nonneg) ?_
  filter_upwards [(tendsto_order.1 (tendsto_iff_dist_tendsto_zero.1 hmean)).2 _ hε2] with m hm
  set N : ℝ := (s m : ℝ) + 1
  set d : BootSpace → ℝ := fun b => bmean (s m) (v m) b - smean (s m) (v m)
  have hsub : {b | ε ≤ dist (bmean (s m) (v m) b) c} ⊆ {b | (ε / 2) ^ 2 ≤ d b ^ 2} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have h1 : dist (bmean (s m) (v m) b) c ≤ |d b| + dist (smean (s m) (v m)) c := by
      rw [Real.dist_eq, Real.dist_eq]
      calc |bmean (s m) (v m) b - c| = |d b + (smean (s m) (v m) - c)| := by
            simp only [d]
            ring_nf
        _ ≤ |d b| + |smean (s m) (v m) - c| := abs_add_le _ _
    have h2 : ε / 2 ≤ |d b| := by linarith
    calc (ε / 2) ^ 2 ≤ |d b| ^ 2 := pow_le_pow_left₀ hε2.le h2 2
      _ = d b ^ 2 := sq_abs _
  have hint : Integrable (fun b => d b ^ 2) bootMeasure :=
    boot_integrable_row (s m) (fun J => (((s m : ℝ) + 1)⁻¹ * ∑ k, v m (J k) -
      smean (s m) (v m)) ^ 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun b => sq_nonneg (d b))
    hint ((ε / 2) ^ 2)
  have hvar : ∫ b, d b ^ 2 ∂bootMeasure =
      N⁻¹ * (N⁻¹ * ∑ i, (v m i - smean (s m) (v m)) * (v m i - smean (s m) (v m))) := by
    rw [← eq_10_13]
    simp only [d, sq]
  rw [hvar] at hmk
  have hle := pb_var_le (s m) (v m)
  have hN : 0 < N := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc bootMeasure.real {b | ε ≤ dist (bmean (s m) (v m) b) c} * (ε / 2) ^ 2
      ≤ bootMeasure.real {b | (ε / 2) ^ 2 ≤ d b ^ 2} * (ε / 2) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (measureReal_mono hsub) (by positivity)
    _ ≤ N⁻¹ * (N⁻¹ * ∑ i, (v m i - smean (s m) (v m)) * (v m i - smean (s m) (v m))) := by
        rw [mul_comm]
        exact hmk
    _ ≤ N⁻¹ * (N⁻¹ * ∑ i, v m i ^ 2) := by gcongr

/-! ### The bootstrap least squares estimator -/

variable {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-- A function of one bootstrap sample is measurable. -/
theorem boot_measurable_of_row {E : Type*} [MeasurableSpace E] (n : ℕ) {f : BootSpace → E}
    (F : (Fin (n + 1) → Fin (n + 1)) → E) (h : ∀ b, f b = F (bootRow n b)) : Measurable f := by
  have : f = F ∘ bootRow n := funext h
  rw [this]
  exact (measurable_of_countable F).comp (boot_measurable_bootRow n)

omit [Fintype k] [DecidableEq k] [MeasurableSpace Ω] in
/-- Coordinates of the bootstrap mean are bootstrap means of the coordinates. -/
theorem pb_bmean_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ k) (b : BootSpace) (a : k) :
    bmean n w b a = bmean n (fun i => w i a) b := by
  simp [bmean, PiLp.smul_apply]

/-- Hansen, (10.32), p. 293: the bootstrap moment matrix `Q̂* = n⁻¹ Σ X*ₖX*ₖ'`. -/
noncomputable def bootSxx (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (b : BootSpace) :
    Matrix k k ℝ :=
  Matrix.of fun a c => bmean n (fun i : Fin (n + 1) => x i ω a * x i ω c) b

/-- Hansen, (10.32), p. 293: the bootstrap cross moment `n⁻¹ Σ X*ₖY*ₖ`. -/
noncomputable def bootSxy (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) : EuclideanSpace ℝ k :=
  bmean n (fun i : Fin (n + 1) => y i ω • x i ω) b

/-- **(10.32)** (Hansen, p. 293): the bootstrap least squares estimator
`β̂* = (Σ X*ₖX*ₖ')⁻¹(Σ X*ₖY*ₖ)` (the value is `0` if `Q̂*` is singular, Mathlib's convention). -/
noncomputable def bootOls (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) : EuclideanSpace ℝ k :=
  mulVecE (bootSxx x n ω b)⁻¹ (bootSxy y x n ω b)

/-- The least squares scores `wᵢ = Xᵢêᵢ` of a sample of size `n + 1`. -/
noncomputable def olsScore (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (i : Fin (n + 1)) : EuclideanSpace ℝ k :=
  (y i ω - inner ℝ (x i ω) (olsB y x (n + 1) ω)) • x i ω

omit [MeasurableSpace Ω] in
/-- Hansen, (10.33), p. 293: the scores average to zero, `n⁻¹ Σ Xᵢêᵢ = 0`, when `Q̂` is
invertible. -/
theorem pb_smean_score (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x (n + 1) ω).det ≠ 0) : smean n (olsScore y x n ω) = 0 := by
  ext a
  rw [clt_smean_apply]
  have h := reg_normal_equations y x n ω hdet a
  simp only [olsScore, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [MeasurableSpace Ω] in
/-- Hansen, p. 294: `β̂* − β̂ = Q̂*⁻¹(w̄* − w̄)` for the scores `wᵢ = Xᵢêᵢ`, whenever `Q̂*` and
`Q̂` are invertible. -/
theorem pb_identity (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) (hS : (bootSxx x n ω b).det ≠ 0) (hdet : (sxx x (n + 1) ω).det ≠ 0) :
    bootOls y x n ω b - olsB y x (n + 1) ω = mulVecE (bootSxx x n ω b)⁻¹
      (bmean n (olsScore y x n ω) b - smean n (olsScore y x n ω)) := by
  set β := olsB y x (n + 1) ω
  have hb : (bmean n (olsScore y x n ω) b).ofLp =
      (bootSxy y x n ω b).ofLp - (bootSxx x n ω b).mulVec β.ofLp := by
    funext a
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, bootSxx, Matrix.of_apply]
    rw [pb_bmean_apply, bootSxy, pb_bmean_apply]
    simp only [olsScore, PiLp.smul_apply, smul_eq_mul, bmean, lindv_inner_eq_sum, sub_mul,
      Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  rw [pb_smean_score y x n ω hdet, sub_zero]
  ext a
  simp only [bootOls, mulVecE, PiLp.sub_apply, hb, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), Matrix.one_mulVec, Pi.sub_apply]

omit [DecidableEq k] in
/-- `A(cv) = c(Av)`. -/
theorem pb_mulVecE_smul (A : Matrix k k ℝ) (c : ℝ) (v : EuclideanSpace ℝ k) :
    mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit [DecidableEq k] in
/-- `(z, A) ↦ Az` is continuous (matrices as `k → k → ℝ`). -/
theorem pb_continuous_mulVecE :
    Continuous fun p : EuclideanSpace ℝ k × (k → k → ℝ) => mulVecE (Matrix.of p.2) p.1 := by
  have h : (fun p : EuclideanSpace ℝ k × (k → k → ℝ) => mulVecE (Matrix.of p.2) p.1) =
      fun p => WithLp.toLp 2 fun a => ∑ c, p.2 a c * p.1 c := by
    funext p
    rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  refine continuous_finsetSum _ fun c _ => ?_
  exact ((continuous_apply c).comp ((continuous_apply a).comp continuous_snd)).mul
    ((continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))

omit [MeasurableSpace Ω] [DecidableEq k] in
/-- The bootstrap moment matrix converges to `Q` in bootstrap probability, entry by entry, along a
sample with `Q̂ → Q` and `n⁻¹ max‖Xᵢ‖⁴ → 0` (the bootstrap weak law). -/
theorem pb_sxx_plim (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) {s : ℕ → ℕ} {Q : Matrix k k ℝ}
    (hQ : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hx : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0)) :
    PlimMat bootMeasure (fun m b => bootSxx x (s m) ω b) Q := by
  intro a c
  refine pb_wlln_core (s := s) (fun m i => x i ω a * x i ω c) ?_ ?_
  · have h1 : Tendsto (fun m => sxx x (s m + 1) ω a c) atTop (𝓝 (Q a c)) :=
      ((continuous_id.matrix_elem a c).tendsto Q).comp hQ
    refine h1.congr fun m => ?_
    rw [reg_sxx_apply, mom_smean_real]
  · refine squeeze_zero (fun m => by positivity) (fun m => ?_) hx
    set M := maxNorm x (s m + 1) ω
    have hN : 0 < (s m : ℝ) + 1 := by positivity
    have hM : ∀ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ M ^ 4 := fun i => by
      have hxi := maxbound_norm_le_maxNorm x i.2 ω
      have ha : |x i ω a| ≤ M := by
        have := PiLp.norm_apply_le (x i ω) a
        rw [Real.norm_eq_abs] at this
        linarith
      have hc : |x i ω c| ≤ M := by
        have := PiLp.norm_apply_le (x i ω) c
        rw [Real.norm_eq_abs] at this
        linarith
      calc (x i ω a * x i ω c) ^ 2 = |x i ω a| ^ 2 * |x i ω c| ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs]
        _ ≤ M ^ 2 * M ^ 2 := by gcongr
        _ = M ^ 4 := by ring
    have hsum : ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ ((s m : ℝ) + 1) * M ^ 4 := by
      calc ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ ∑ _i : Fin (s m + 1), M ^ 4 :=
            Finset.sum_le_sum fun i _ => hM i
        _ = ((s m : ℝ) + 1) * M ^ 4 := by simp
    calc ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2)
        ≤ ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1) * M ^ 4)) := by gcongr
      _ = ((s m : ℝ) + 1)⁻¹ * M ^ 4 := by field_simp

omit [MeasurableSpace Ω] in
/-- **The pairs bootstrap, conditionally on the sample** (Hansen, p. 294). Along a sample with
`Q̂ → Q` (invertible, symmetric), sample covariance of the scores `Xᵢêᵢ` tending to `Ω`,
`max‖Xᵢêᵢ‖ = o(√n)` and `n⁻¹ max‖Xᵢ‖⁴ → 0`, the bootstrap law of `√n(β̂* − β̂)` converges to
`N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem pb_core (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) {s : ℕ → ℕ}
    {Q Ωs : Matrix k k ℝ} (hQ : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hQdet : Q.det ≠ 0) (hQt : Qᵀ = Q)
    (hΩ : Tendsto (fun m => scov (s m) (olsScore y x (s m) ω)) atTop (𝓝 Ωs))
    (hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖olsScore y x (s m) ω i -
      smean (s m) (olsScore y x (s m) ω)‖ < ε * Real.sqrt ((s m : ℝ) + 1))
    (hx : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
  set G : EuclideanSpace ℝ k × (k → k → ℝ) → EuclideanSpace ℝ k :=
    fun p => mulVecE (Matrix.of p.2) p.1 with hGdef
  have hG : Continuous G := pb_continuous_mulVecE
  -- the bootstrap moment matrix and its inverse
  have hplim := pb_sxx_plim x ω hQ hx
  have hinv := cmt_plimMat_inv hplim hQdet
  have hY : TendstoInMeasure bootMeasure
      (fun m b => (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ)) atTop
      (fun _ => Matrix.of.symm Q⁻¹) :=
    (modes_tendstoInMeasure_matrix_iff (A' := fun _ => Q⁻¹)).2 hinv
  have hYm : ∀ m, AEMeasurable (fun b => (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) :
      k → k → ℝ)) bootMeasure := fun m =>
    (boot_measurable_of_row (s m) (fun J => (Matrix.of.symm ((Matrix.of fun a c =>
      ((s m : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹) : k → k → ℝ))
      fun b => rfl).aemeasurable
  -- the bootstrap CLT for the scores
  have hX := clt_core (s := s) (fun m => olsScore y x (s m) ω) hΩ hmax
  have hS := hX.continuous_comp_prodMk_of_tendstoInMeasure_const hG hY hYm
  -- the limit law
  have hΩpsd : Ωs.PosSemidef :=
    lindv_posSemidef_of_tendsto (fun m => clt_scov_posSemidef (s m) _) hΩ
  have hGQ : (fun z => G (id z, Matrix.of.symm Q⁻¹)) = mulVecE Q⁻¹ := by
    funext z
    simp [G]
  have hlaw : (multivariateGaussian 0 Ωs).map (fun z => G (id z, Matrix.of.symm Q⁻¹)) =
      multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹) := by
    rw [hGQ, slutsky_map_multivariateGaussian_mulVecE Q⁻¹ hΩpsd, Matrix.transpose_nonsing_inv,
      hQt]
  have hS' : TendstoInDistribution (fun m b => G ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
      (bmean (s m) (olsScore y x (s m) ω) b - smean (s m) (olsScore y x (s m) ω))) m b,
        (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ))) atTop id
      (fun _ => bootMeasure) (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hS.forall_aemeasurable
      aemeasurable_id]
    intro f
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hS.forall_aemeasurable
      hS.aemeasurable_limit).1 hS f
    convert h using 2
    rw [← hlaw]
    simp only [id]
    rw [integral_map (φ := fun z => G (z, Matrix.of.symm Q⁻¹))
      (hG.comp (continuous_id.prodMk continuous_const)).aemeasurable
      f.continuous.aestronglyMeasurable]
  -- the difference vanishes when `Q̂*` is invertible
  have hdet : TendstoInMeasure bootMeasure (fun m b => (bootSxx x (s m) ω b).det) atTop
      (fun _ => Q.det) := by
    have hpi : TendstoInMeasure bootMeasure
        (fun m b => (Matrix.of.symm (bootSxx x (s m) ω b) : k → k → ℝ)) atTop
        (fun _ => Matrix.of.symm Q) :=
      (modes_tendstoInMeasure_matrix_iff (A' := fun _ => Q)).2 hplim
    have hc : Continuous fun A : k → k → ℝ => (Matrix.of A).det :=
      Continuous.matrix_det continuous_id
    exact theorem_6_6 hpi hc.continuousAt
  have hsxx : ∀ᶠ m in atTop, (sxx x (s m + 1) ω).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).tendsto Q |>.comp hQ).eventually_ne hQdet
  have hdiff : TendstoInMeasure bootMeasure ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
      (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) - fun m b =>
        G ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
          (bmean (s m) (olsScore y x (s m) ω) b - smean (s m) (olsScore y x (s m) ω))) m b,
          (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ))) atTop 0 := by
    intro ε hε
    have hd := hdet (ENNReal.ofReal |Q.det|) (by simpa using hQdet)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun m => zero_le) ?_
    filter_upwards [hsxx] with m hm
    refine measure_mono fun b hb => ?_
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_contra hcon
    have hS0 : (bootSxx x (s m) ω b).det ≠ 0 := by
      intro h0
      apply hcon
      rw [h0, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    have heq := pb_identity y x (s m) ω b hS0 hm
    simp only [Pi.sub_apply, G, Matrix.of.apply_symm_apply, heq, pb_mulVecE_smul, sub_self,
      Pi.zero_apply, edist_self] at hb
    exact absurd hb (not_le.mpr hε)
  have hmeas : ∀ m, AEMeasurable (fun b => Real.sqrt ((s m : ℝ) + 1) •
      (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) bootMeasure := fun m =>
    (boot_measurable_of_row (s m) (fun J => Real.sqrt ((s m : ℝ) + 1) •
      (mulVecE (Matrix.of fun a c => ((s m : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
        (((s m : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω) - olsB y x (s m + 1) ω))
      fun b => rfl).aemeasurable
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hS' hdiff hmeas

/-! ### Theorem 10.18 -/

omit [Fintype k] [DecidableEq k] in
/-- Convergence in probability of a pair. -/
theorem pb_tendstoInMeasure_prodMk {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {f : ℕ → Ω → E} {g : ℕ → Ω → F} {f₀ : E} {g₀ : F}
    (hf : TendstoInMeasure P f atTop fun _ => f₀) (hg : TendstoInMeasure P g atTop fun _ => g₀) :
    TendstoInMeasure P (fun n ω => (f n ω, g n ω)) atTop fun _ => (f₀, g₀) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have h := (hf ε hε).add (hg ε hε)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.dist_eq, le_max_iff] at hω ⊢
  exact hω

/-- `(t^{−1/4})⁴ = t⁻¹` and `(t^{−1/4})² = t^{−1/2}`. -/
theorem pb_rpow_quarter {t : ℝ} (ht : 0 < t) :
    (t ^ (-(4 : ℝ)⁻¹)) ^ 4 = t⁻¹ ∧ (t ^ (-(4 : ℝ)⁻¹)) ^ 2 = (Real.sqrt t)⁻¹ := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
    exact Real.rpow_neg_one t
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    norm_num

omit [MeasurableSpace Ω] in
/-- `‖Xᵢêᵢ‖ ≤ ‖Xᵢeᵢ‖ + ‖Xᵢ‖²‖β̂ − β‖`. -/
theorem pb_norm_score_le (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (β : EuclideanSpace ℝ k) (i : Fin (n + 1)) :
    ‖olsScore y x n ω i‖ ≤ ‖olsG y x β i ω‖ + ‖x i ω‖ ^ 2 * ‖olsB y x (n + 1) ω - β‖ := by
  have h : olsScore y x n ω i =
      olsG y x β i ω - inner ℝ (x i ω) (olsB y x (n + 1) ω - β) • x i ω := by
    simp only [olsScore, olsG, olsErr, inner_sub_right]
    rw [← sub_smul]
    congr 1
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  rw [norm_smul, Real.norm_eq_abs]
  calc |inner ℝ (x i ω) (olsB y x (n + 1) ω - β)| * ‖x i ω‖
      ≤ (‖x i ω‖ * ‖olsB y x (n + 1) ω - β‖) * ‖x i ω‖ := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = ‖x i ω‖ ^ 2 * ‖olsB y x (n + 1) ω - β‖ := by ring

omit [MeasurableSpace Ω] in
/-- The sample covariance of the scores is the HC0 middle matrix `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (Chapter
7's `omegaHat`) when `Q̂` is invertible. -/
theorem pb_scov_score (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x (n + 1) ω).det ≠ 0) :
    scov n (olsScore y x n ω) = omegaHat y x (n + 1) ω := by
  have h0 := pb_smean_score y x n ω hdet
  ext a c
  have ha : smean n (fun i => olsScore y x n ω i a) = 0 := by
    rw [mom_smean_real, ← clt_smean_apply, h0]
    rfl
  rw [clt_scov_apply, ha, zero_mul, sub_zero, mom_smean_real, omegaHat, sHat, Matrix.of_apply,
    Finset.sum_range]
  simp only [olsScore, PiLp.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [MeasurableSpace Ω] in
/-- Theorem 10.18, the conditional step: along a sample on which `Q̂ → Q > 0`, `Ω̂ → Ω`,
`n^{−1/2} max‖Xᵢeᵢ‖ → 0`, `n^{−1/4} max‖Xᵢ‖ → 0` and `β̂ → β`, the conclusion of `pb_core`
holds. -/
theorem pb_core_of_limits (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    {s : ℕ → ℕ} {Q Ωs : Matrix k k ℝ} {β : EuclideanSpace ℝ k} (hQdet : Q.det ≠ 0)
    (hQt : Qᵀ = Q) (hQs : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hΩs : Tendsto (fun m => omegaHat y x (s m + 1) ω) atTop (𝓝 Ωs))
    (hgs : Tendsto (fun m => (Real.sqrt ((s m : ℝ) + 1))⁻¹ *
      maxNorm (olsG y x β) (s m + 1) ω) atTop (𝓝 0))
    (hxs : Tendsto (fun m => ((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) atTop
      (𝓝 0))
    (hbs : Tendsto (fun m => olsB y x (s m + 1) ω) atTop (𝓝 β)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
  have hdet : ∀ᶠ m in atTop, (sxx x (s m + 1) ω).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).tendsto _ |>.comp hQs).eventually_ne hQdet
  have hΩ' : Tendsto (fun m => scov (s m) (olsScore y x (s m) ω)) atTop (𝓝 Ωs) :=
    hΩs.congr' (hdet.mono fun m hm => (pb_scov_score y x (s m) ω hm).symm)
  have hq : ∀ m, (((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) ^ 4 =
      ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4 := fun m => by
    rw [mul_pow, (pb_rpow_quarter (by positivity : (0 : ℝ) < (s m : ℝ) + 1)).1]
  have hx' : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0) := by
    have := hxs.pow 4
    rw [zero_pow (by norm_num)] at this
    exact this.congr hq
  have hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖olsScore y x (s m) ω i -
      smean (s m) (olsScore y x (s m) ω)‖ < ε * Real.sqrt ((s m : ℝ) + 1) := by
    intro ε hε
    have hnb : Tendsto (fun m => ‖olsB y x (s m + 1) ω - β‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hbs
    have hprod : Tendsto (fun m => (((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) ^ 2 *
        ‖olsB y x (s m + 1) ω - β‖) atTop (𝓝 0) := by
      have := (hxs.pow 2).mul hnb
      rwa [zero_pow (by norm_num), zero_mul] at this
    filter_upwards [hdet, (tendsto_order.1 hgs).2 _ (half_pos hε),
      (tendsto_order.1 hprod).2 _ (half_pos hε)] with m hm hm1 hm2 i
    have hr : 0 < Real.sqrt ((s m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [pb_smean_score y x (s m) ω hm, sub_zero]
    have hb := pb_norm_score_le y x (s m) ω β i
    have hgi : ‖olsG y x β i ω‖ ≤ maxNorm (olsG y x β) (s m + 1) ω :=
      maxbound_norm_le_maxNorm (olsG y x β) i.2 ω
    have hxi : ‖x i ω‖ ≤ maxNorm x (s m + 1) ω := maxbound_norm_le_maxNorm x i.2 ω
    have hsq := (pb_rpow_quarter (by positivity : (0 : ℝ) < (s m : ℝ) + 1)).2
    rw [mul_pow, hsq] at hm2
    rw [inv_mul_lt_iff₀ hr] at hm1
    set M := maxNorm x (s m + 1) ω
    set d := ‖olsB y x (s m + 1) ω - β‖
    have hd : 0 ≤ d := norm_nonneg _
    have hm2' : M ^ 2 * d < ε / 2 * Real.sqrt ((s m : ℝ) + 1) := by
      have h3 : (Real.sqrt ((s m : ℝ) + 1))⁻¹ * M ^ 2 * d * Real.sqrt ((s m : ℝ) + 1) =
          M ^ 2 * d := by
        field_simp
      have := mul_lt_mul_of_pos_right hm2 hr
      rwa [h3] at this
    have hx2 : ‖x i ω‖ ^ 2 * d ≤ M ^ 2 * d := by
      gcongr
    linarith
  exact pb_core y x ω hQs hQdet hQt hΩ' hmax hx'

omit [DecidableEq k] in
/-- The normalised bootstrap estimator is jointly measurable in (sample, draw). -/
theorem pb_measurable [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (Function.uncurry fun ω b => Real.sqrt ((n : ℝ) + 1) •
      (bootOls y x n ω b - olsB y x (n + 1) ω)) := by
  refine boot_measurable_uncurry n (F := fun ω J => Real.sqrt ((n : ℝ) + 1) •
    (mulVecE (Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
      (((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω) - olsB y x (n + 1) ω)) fun J => ?_
  have hM : Measurable fun ω => (Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ •
      ∑ j, x (J j) ω a * x (J j) ω c : Matrix k k ℝ) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    have hc : ∀ j, Measurable fun ω => x (J j) ω a * x (J j) ω c := fun j =>
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hx _)).mul
        (((continuous_apply c).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hx _))
    exact measurable_const.smul (Finset.measurable_sum _ fun j _ => hc j)
  have hv : Measurable fun ω => ((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω := by
    have h0 : Measurable fun ω => ∑ j, y (J j) ω • x (J j) ω :=
      Finset.measurable_sum (f := fun j ω => y (J j) ω • x (J j) ω) _
        fun j _ => (hy _).smul (hx _)
    exact h0.const_smul ((n : ℝ) + 1)⁻¹
  exact (((setup_measurable_mulVecE.comp ((setup_measurable_inv.comp hM).prodMk hv)).sub
    (setup_measurable_olsB hy hx (n + 1))).const_smul (Real.sqrt ((n : ℝ) + 1)))

/-- The controls of Theorem 10.18 converge in probability under Assumption 7.2 (Chapter 7's
`theorem_7_1`, `theorem_7_6`, `eq_7_2` and F4's `theorem_6_15_randomSample`). -/
theorem pb_controls {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    TendstoInMeasure P (fun (n : ℕ) ω => ((fun a c => sxx x (n + 1) ω a c : k → k → ℝ),
      ((fun a c => omegaHat y x (n + 1) ω a c : k → k → ℝ),
      ((Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm (olsG y x (projCoef P y x)) (n + 1) ω,
      (((n : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (n + 1) ω, olsB y x (n + 1) ω))))) atTop
      (fun _ => ((fun a c => sigmaXX P x a c : k → k → ℝ),
        ((fun a c => smat P y x (projCoef P y x) a c : k → k → ℝ),
        ((0 : ℝ), ((0 : ℝ), projCoef P y x))))) := by
  set β := projCoef P y x
  have h1 := h.toAssumption71
  have cQ : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => sxx x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => sigmaXX P x a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_1 h1).1 a c).comp (tendsto_add_atTop_nat 1)
  have cΩ : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => omegaHat y x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => smat P y x β a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_6 h).1 a c).comp (tendsto_add_atTop_nat 1)
  have hgm : Measurable fun p : ℝ × EuclideanSpace ℝ k => (p.1 - inner ℝ p.2 β) • p.2 :=
    (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)).smul measurable_snd
  have hgS : RandomSample P (olsG y x β) := h.sample.comp hgm
  have hg2 : Integrable (fun ω => ‖olsG y x β 0 ω‖ ^ (2 : ℝ)) P := by
    have := (setup_g_memLp_two h β).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have cg : TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt ((n : ℝ) + 1))⁻¹ *
      maxNorm (olsG y x β) (n + 1) ω) atTop (fun _ => 0) := by
    refine ((theorem_6_15_randomSample hgS two_pos hg2).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have hx4 : Integrable (fun ω => ‖x 0 ω‖ ^ (4 : ℝ)) P := by
    have := h.x_four.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have cx : TendstoInMeasure P (fun (n : ℕ) ω => ((n : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) *
      maxNorm x (n + 1) ω) atTop (fun _ => 0) := by
    refine ((theorem_6_15_randomSample hxS (by norm_num : (0 : ℝ) < 4) hx4).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have cb : TendstoInMeasure P (fun (n : ℕ) ω => olsB y x (n + 1) ω) atTop (fun _ => β) :=
    (eq_7_2 h1).comp (tendsto_add_atTop_nat 1)
  exact pb_tendstoInMeasure_prodMk cQ (pb_tendstoInMeasure_prodMk cΩ
    (pb_tendstoInMeasure_prodMk cg (pb_tendstoInMeasure_prodMk cx cb)))

omit [Fintype k] [DecidableEq k] in
/-- Convergence of matrices viewed as `k → k → ℝ`. -/
theorem pb_tendsto_matrix_of_pi {M : ℕ → Matrix k k ℝ} {Q : Matrix k k ℝ}
    (h : Tendsto (fun m => (fun a c => M m a c : k → k → ℝ)) atTop (𝓝 fun a c => Q a c)) :
    Tendsto M atTop (𝓝 Q) :=
  clt_tendsto_matrix_of_entries fun a c => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) c

/-- **Theorem 10.18** (Hansen, p. 294), first statement: under Assumption 7.2 the pairs bootstrap
least squares estimator satisfies `√n(β̂* − β̂) →d* N(0, V_β)`, `V_β = Q⁻¹ΩQ⁻¹`. (The display
prints `θ̂*`, `θ̂`; corrections.) -/
theorem theorem_10_18 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (bootOls y x n ω b - olsB y x (n + 1) ω))
      (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hc := pb_controls h
  have hm := pb_measurable (k := k) h.toAssumption71.meas_y h.toAssumption71.meas_x
  refine boot_tendstoInDistr_of_control hm hc (Eventually.of_forall fun ω s _ hcs => ?_)
  have hQs : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 (sigmaXX P x)) :=
    pb_tendsto_matrix_of_pi hcs.fst_nhds
  have h2 := hcs.snd_nhds
  have hΩs : Tendsto (fun m => omegaHat y x (s m + 1) ω) atTop
      (𝓝 (smat P y x (projCoef P y x))) := pb_tendsto_matrix_of_pi h2.fst_nhds
  have h3 := h2.snd_nhds
  have h4 := h3.snd_nhds
  exact pb_core_of_limits y x ω h.posDef.det_pos.ne' (ols_sigmaXX_transpose P x) hQs hΩs
    h3.fst_nhds h4.fst_nhds h4.snd_nhds

end Hansen.Resampling
