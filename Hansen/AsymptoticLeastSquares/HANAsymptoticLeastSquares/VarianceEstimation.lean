/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Normality

/-!
# Consistency of variance and covariance matrix estimators

Hansen, *Econometrics* (2022), §§7.5–7.8, pp. 170–173.

Proved:
* (7.17) and (7.18), the residual-square decompositions (`eq_7_17`, `eq_7_18`; Hayashi's
  (2.3.10)–(2.3.11)), and **Theorem 7.4**: `σ̂² →p σ²`, `s² →p σ²` (`theorem_7_4`);
* **Theorem 7.5**: `V̂⁰_β = Q̂_XX⁻¹s² →p V⁰_β = Q_XX⁻¹σ²` without homoskedasticity
  (`theorem_7_5`);
* (7.19) `V̂^HC0_β = Q̂_XX⁻¹Ω̂Q̂_XX⁻¹` with `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (`omegaHat`, `vHC0`), and the
  identities of §7.8, `V̂^HC0_β = nV̂^HC0_β̂` and `V̂⁰_β = nV̂⁰_β̂` with the Chapter 4 estimators
  (`vest_vHC0_eq`, `vest_vHom_eq`);
* the book's proof of (7.20): the triangle bound (7.21) (entry by entry: for the matrix norm
  the text leaves unspecified, every entry of `XX'` is bounded by `‖X‖²`), the Schwarz bound
  (7.22), the combined bound (7.23) and its convergence to `0` (`eq_7_21`, `eq_7_22`,
  `eq_7_23`, `eq_7_20`), with the Hölder moment `E‖X‖³|e| < ∞` (`vest_holder_moment`);
* **Theorem 7.6**: `Ω̂ →p Ω` and `V̂^HC0_β →p V_β` (`theorem_7_6`).

Reduction: Theorem 7.4 is Hayashi's Review Question 2.3.5 and Proposition 2.2
(`ols_review_2_3_5`, `prop_2_2`); Theorem 7.6 is Hayashi's Proposition 2.4 with
Proposition 2.1(c) (`prop_2_4`, `prop_2_1_c`), whose hypotheses (Assumption 2.6,
`E‖Xe‖² < ∞`) follow from Assumption 7.2 (`setup_assumption26`, `setup_g_memLp_two`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-! ### Error variance -/

/-- Hansen, p. 170: `σ̂² = n⁻¹ Σ êᵢ²` with the OLS residuals `êᵢ = Yᵢ − Xᵢ'β̂`. -/
noncomputable def sigma2Hat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2

omit mΩ [DecidableEq k] in
/-- Hansen, (7.17), p. 170: `êᵢ² = eᵢ² − 2eᵢXᵢ'(β̂ − β) + (β̂ − β)'XᵢXᵢ'(β̂ − β)` (for any `β̂`). -/
theorem eq_7_17 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (x t ω) βhat) ^ 2 = olsErr y x β t ω ^ 2 -
      2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β) + inner ℝ (x t ω) (βhat - β) ^ 2 := by
  rw [eq_2_3_10 y x β βhat, olsG, real_inner_smul_right, real_inner_comm (x t ω)]
  ring

omit mΩ in
/-- Hansen, (7.18), p. 170:
`σ̂² = n⁻¹ Σ eᵢ² − 2(n⁻¹ Σ eᵢXᵢ')(β̂ − β) + (β̂ − β)'(n⁻¹ Σ XᵢXᵢ')(β̂ − β)`. -/
theorem eq_7_18 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) :
    sigma2Hat y x n ω = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω ^ 2 -
      2 * inner ℝ (olsB y x n ω - β) (gbar y x β n ω) +
      inner ℝ (olsB y x n ω - β) (mulVecE (sxx x n ω) (olsB y x n ω - β)) :=
  ols_resid_sq_mean y x β (olsB y x n ω) n ω

/-- Hansen, **Theorem 7.4** (p. 171): under Assumption 7.1, `σ̂² →p σ²` and `s² →p σ²`, where
`σ² = E e²` is the variance of the projection error. -/
theorem theorem_7_4 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (sigma2Hat y x) atTop
        (fun _ => ∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) ∧
      TendstoInMeasure P (olsS2L y x) atTop
        (fun _ => ∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) := by
  have hA := setup_olsAssumptions h
  have he : Integrable (fun ω => olsErr y x (projCoef P y x) 0 ω ^ 2) P :=
    (setup_err_memLp h.y_sq h.x_sq _).integrable_sq
  exact ⟨ols_review_2_3_5 hA.meas_y hA.meas_x hA.stationary hA.ergodic hA.x_sq hA.g_int he
    (prop_2_1_a hA), prop_2_2 hA he⟩

/-- Hansen, **Theorem 7.5** (p. 171): under Assumption 7.1, `V̂⁰_β = Q̂_XX⁻¹s² →p
V⁰_β = Q_XX⁻¹σ²`; homoskedasticity is not needed. -/
theorem theorem_7_5 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      ((∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹) := by
  have hA := setup_olsAssumptions h
  have hs := (theorem_7_4 h).2
  have hQ := cmt_plimMat_inv (setup_plim_sxx hA) hA.rank
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact cmt_plim_mul hs (hQ i j)

/-! ### Heteroskedasticity-robust covariance matrix estimation -/

/-- Hansen, p. 171: `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (Hayashi's `Ŝ` with the OLS residuals). -/
noncomputable def omegaHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  sHat y x (olsB y x)

/-- Hansen, (7.19), p. 171: `V̂^HC0_β = Q̂_XX⁻¹Ω̂Q̂_XX⁻¹`. -/
noncomputable def vHC0 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaHat y x)

omit mΩ in
/-- Hansen, p. 172 and §7.8 (p. 173): `V̂^HC0_β = nV̂^HC0_β̂`, with `V̂^HC0_β̂` the HC0 estimator
(4.36) of Chapter 4 computed from the first `n` observations. -/
theorem vest_vHC0_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC0 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC0 (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHC0, normal_sandwich_eq x hn ω]
  simp only [vHC0, avarHat, omegaHat, sHat, homo_olsResid_eq y x hn ω]
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 *
    (x t ω a * x t ω b)) n]

omit mΩ in
/-- Hansen, §7.8 (p. 173): `V̂⁰_β = Q̂_XX⁻¹s² = nV̂⁰_β̂` with `V̂⁰_β̂ = (X'X)⁻¹s²` of (4.35). -/
theorem vest_vHom_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    olsS2L y x n ω • (sxx x n ω)⁻¹ =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHom (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHom, homo_olsS2_eq y x hn ω]
  exact (eq_2_6_2 y x hn ω).2

/-- Hansen, **Theorem 7.6** (p. 173): under Assumption 7.2, `Ω̂ →p Ω` and `V̂^HC0_β →p V_β`. -/
theorem theorem_7_6 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    PlimMat P (omegaHat y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (vHC0 y x) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hS := prop_2_4 hA.meas_y hA.meas_x hA.stationary hA.ergodic (setup_assumption26 h)
    (setup_g_memLp_two h _) (prop_2_1_a hA)
  exact ⟨hS, prop_2_1_c hA hS⟩

/-! ### The book's proof of (7.20) -/

omit [DecidableEq k] in
/-- Every coordinate of `x` is bounded by `‖x‖`. -/
theorem vest_abs_coord_le (v : EuclideanSpace ℝ k) (a : k) : |v a| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v a
  simpa [Real.norm_eq_abs] using h

omit [DecidableEq k] in
/-- `|xₐx_b| ≤ ‖x‖²`: every entry of `xx'` is bounded by `‖xx'‖ = ‖x‖²`. -/
theorem vest_abs_mul_coord_le (v : EuclideanSpace ℝ k) (a b : k) : |v a * v b| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (vest_abs_coord_le v a) (vest_abs_coord_le v b) (abs_nonneg _)
    (norm_nonneg _)

omit mΩ [DecidableEq k] in
/-- Hansen, (7.21), p. 172, entry by entry:
`|(n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²))ₐ_b| ≤ n⁻¹ Σ ‖Xᵢ‖²|êᵢ² − eᵢ²|`. -/
theorem eq_7_21 (x : ℕ → Ω → EuclideanSpace ℝ k) (u v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (a b : k) :
    |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * (u t ω - v t ω)| ≤
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 * |u t ω - v t ω| := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ => ?_)) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (vest_abs_mul_coord_le _ a b) (abs_nonneg _)

omit mΩ [DecidableEq k] in
/-- Hansen, (7.22), p. 172: `|êᵢ² − eᵢ²| ≤ 2|eᵢ|‖Xᵢ‖‖β̂ − β‖ + ‖Xᵢ‖²‖β̂ − β‖²`. -/
theorem eq_7_22 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2| ≤
      2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2 := by
  rw [eq_7_17 y x β βhat]
  have hi := abs_real_inner_le_norm (x t ω) (βhat - β)
  have hsq : inner ℝ (x t ω) (βhat - β) ^ 2 ≤ (‖x t ω‖ * ‖βhat - β‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc |olsErr y x β t ω ^ 2 - 2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β) +
          inner ℝ (x t ω) (βhat - β) ^ 2 - olsErr y x β t ω ^ 2|
        = |-(2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β)) +
          inner ℝ (x t ω) (βhat - β) ^ 2| := by ring_nf
    _ ≤ |2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β)| +
          |inner ℝ (x t ω) (βhat - β) ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
    _ ≤ 2 * |olsErr y x β t ω| * (‖x t ω‖ * ‖βhat - β‖) + (‖x t ω‖ * ‖βhat - β‖) ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (inner ℝ (x t ω) (βhat - β)))]
        exact add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) hsq
    _ = 2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2 := by
        ring

omit mΩ [DecidableEq k] in
/-- Hansen, (7.23), p. 172, entry by entry: with `d = ‖β̂ − β‖`,
`|(n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²))ₐ_b| ≤ 2(n⁻¹ Σ ‖Xᵢ‖³|eᵢ|)d + (n⁻¹ Σ ‖Xᵢ‖⁴)d²`. -/
theorem eq_7_23 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (a b : k) :
    |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b *
        ((y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2)| ≤
      2 * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 3 * |olsErr y x β t ω|) *
          ‖βhat - β‖ +
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 4) * ‖βhat - β‖ ^ 2 := by
  refine (eq_7_21 x (fun t ω => (y t ω - inner ℝ (x t ω) βhat) ^ 2)
    (fun t ω => olsErr y x β t ω ^ 2) n ω a b).trans ?_
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 *
          |(y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2|
        ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 *
          (2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (eq_7_22 y x β βhat t ω) (by positivity)) hn
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> ring

omit [DecidableEq k] in
/-- Hansen, p. 172 (Hölder's inequality (B.31)): under Assumption 7.2, `E‖X‖³|e| < ∞`. -/
theorem vest_holder_moment (h : Assumption72 P y x) (β : EuclideanSpace ℝ k) :
    Integrable (fun ω => ‖x 0 ω‖ ^ 3 * |olsErr y x β 0 ω|) P := by
  have := setup_holder_four
  have hx := h.x_four.norm
  have he := (setup_err_memLp_four h β).norm
  have h1 : MemLp (fun ω => ‖x 0 ω‖ * ‖x 0 ω‖) 2 P := hx.mul hx
  have h2 : MemLp (fun ω => ‖olsErr y x β 0 ω‖ * ‖x 0 ω‖) 2 P := he.mul hx
  have h3 := memLp_one_iff_integrable.1 (h2.mul h1 (r := 1))
  refine h3.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  ring

omit [DecidableEq k] in
/-- If `|Zₙ| ≤ Wₙ` and `Wₙ →p 0` then `Zₙ →p 0`. -/
theorem vest_tendstoInMeasure_of_abs_le {Z W : ℕ → Ω → ℝ} (h : ∀ n ω, |Z n ω| ≤ W n ω)
    (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hW ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  change ε ≤ dist (Z n ω) 0 at hω
  change ε ≤ dist (W n ω) 0
  rw [Real.dist_0_eq_abs] at hω ⊢
  exact hω.trans ((h n ω).trans (le_abs_self _))

/-- Hansen, (7.20), p. 172, by the book's argument (7.21)–(7.23): under Assumption 7.2,
`n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²) →p 0` (entry by entry). -/
theorem eq_7_20 [IsProbabilityMeasure P] (h : Assumption72 P y x) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b *
      ((y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 - olsErr y x (projCoef P y x) t ω ^ 2))
      atTop (fun _ => 0) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have hf3 : Measurable fun w : ℝ × EuclideanSpace ℝ k =>
      ‖w.2‖ ^ 3 * |w.1 - inner ℝ w.2 β| :=
    Continuous.measurable (by fun_prop)
  have hf4 : Measurable fun w : ℝ × EuclideanSpace ℝ k => ‖w.2‖ ^ 4 :=
    Continuous.measurable (by fun_prop)
  have hA3 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf3
    (vest_holder_moment h β)
  have hA4 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf4
    (h.x_four.integrable_norm_pow (by norm_num))
  have hd : TendstoInMeasure P (fun n ω => ‖olsB y x n ω - β‖) atTop (fun _ => 0) := by
    have h1 := prop_2_1_a hA
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr' (Eventually.of_forall fun n => ?_)
    congr 1
    ext ω
    simp [β]
  have hW := cmt_plim_add (cmt_plim_mul (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const
    (P := P) (tendsto_const_nhds (x := (2 : ℝ)))) hA3) hd) (cmt_plim_mul hA4 (cmt_plim_mul hd hd))
  simp only [mul_zero, add_zero] at hW
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) hW
  have h1 := eq_7_23 y x β (olsB y x n ω) n ω a b
  exact h1.trans (le_of_eq (by simp only [olsErr]; ring))

end Hansen.AsymptoticLeastSquares
