/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Leverage

/-!
# Alternative covariance matrix estimators: HC1, HC2, HC3

Hansen, *Econometrics* (2022), §7.9, pp. 173–174.

Defined: `V̂^HC1_β = (n/(n − k))V̂^HC0_β` (`vHC1`); `Ω̄ = n⁻¹ Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²`
(`omegaBar`) and `Ω̃ = n⁻¹ Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²` (`omegaTilde`), and
`V̂^HC2_β = Q̂_XX⁻¹Ω̄Q̂_XX⁻¹`, `V̂^HC3_β = Q̂_XX⁻¹Ω̃Q̂_XX⁻¹` (`vHC2`, `vHC3`), which are `n` times
Chapter 4's (4.37)–(4.39) (`ahc_vHC1_eq`, `ahc_vHC2_eq`, `ahc_vHC3_eq`).

Proved: **Theorem 7.7**, `Ω̃ →p Ω`, `Ω̄ →p Ω`, `V̂^HC1_β, V̂^HC2_β, V̂^HC3_β →p V_β`
(`theorem_7_7`), by the book's argument: each entry of `Ω̄ − Ω̂` (and `Ω̃ − Ω̂`) is bounded by
`(n⁻¹ Σ ‖Xᵢ‖²êᵢ²)·|(1 − h*_n)⁻¹ − 1|` (`ahc_entry_bound`, `ahc_weight_bound_one`,
`ahc_weight_bound_two`), where the average is `tr Ω̂ →p tr Ω` and `h*_n = o_p(1)` by (7.24).

Printed error (corrections 2): the text says `V̂^HC2_β` and `V̂^HC3_β` use `Ω̃` (weights
`(1 − hᵢᵢ)⁻²`) and `Ω̄` (weights `(1 − hᵢᵢ)⁻¹`) "respectively"; by (4.38)–(4.39) the pairing is
the reverse (HC2 uses `(1 − hᵢᵢ)⁻¹`, HC3 `(1 − hᵢᵢ)⁻²`). The definitions here follow (4.38)–(4.39);
Theorem 7.7 holds either way.
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- A leverage-weighted `Ω̂`: `n⁻¹ Σ wᵢ êᵢ² XᵢXᵢ'` with weights `wᵢ = w(hᵢᵢ)`. -/
noncomputable def omegaW (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ)
    (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    f (lev x n t ω) * (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 * (x t ω a * x t ω b)

/-- Hansen, p. 174: `Ω̄ = n⁻¹ Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²` (the HC2 weights of (4.38)). -/
noncomputable def omegaBar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  omegaW (fun h => (1 - h)⁻¹) y x

/-- Hansen, p. 174: `Ω̃ = n⁻¹ Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²` (the HC3 weights of (4.39)). -/
noncomputable def omegaTilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  omegaW (fun h => ((1 - h) ^ 2)⁻¹) y x

/-- Hansen, p. 174: `V̂^HC1_β = nV̂^HC1_β̂ = (n/(n − k))V̂^HC0_β`. -/
noncomputable def vHC1 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  ((n : ℝ) / ((n : ℝ) - Fintype.card k)) • vHC0 y x n ω

/-- Hansen, p. 174: `V̂^HC2_β = Q̂_XX⁻¹Ω̄Q̂_XX⁻¹`. -/
noncomputable def vHC2 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaBar y x)

/-- Hansen, p. 174: `V̂^HC3_β = Q̂_XX⁻¹Ω̃Q̂_XX⁻¹`. -/
noncomputable def vHC3 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaTilde y x)

omit mΩ in
/-- Hansen, p. 173: `V̂^HC1_β = nV̂^HC1_β̂` with (4.37). -/
theorem ahc_vHC1_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC1 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC1 (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHC1, smul_comm, ← vest_vHC0_eq y x hn ω, vHC1,
    Fintype.card_fin]

omit mΩ in
/-- The weighted sandwich `n(X'X)⁻¹(Σ f(hᵢᵢ)êᵢ²XᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹Ω_f Q̂_XX⁻¹`. -/
theorem ahc_sandwich_eq (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ}
    (hn : 0 < n) (ω : Ω) :
    (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω) (fun i =>
        f (Hayashi.FiniteSampleOLS.leverage (dataX x n ω) i) *
          Hayashi.FiniteSampleOLS.olsResid (dataX x n ω) (dataY y n ω) i ^ 2) =
      avarHat x (omegaW f y x) n ω := by
  rw [normal_sandwich_eq x hn ω]
  simp only [lev_eq_leverage x hn ω, homo_olsResid_eq y x hn ω, avarHat, omegaW]
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => f (lev x n t ω) *
    (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 * (x t ω a * x t ω b)) n]

omit mΩ in
/-- Hansen, p. 173: `V̂^HC2_β = nV̂^HC2_β̂` with (4.38). -/
theorem ahc_vHC2_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC2 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC2 (dataX x n ω) (dataY y n ω) :=
  (ahc_sandwich_eq (fun h => (1 - h)⁻¹) y x hn ω).symm

omit mΩ in
/-- Hansen, p. 173: `V̂^HC3_β = nV̂^HC3_β̂` with (4.39). -/
theorem ahc_vHC3_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC3 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC3 (dataX x n ω) (dataY y n ω) :=
  (ahc_sandwich_eq (fun h => ((1 - h) ^ 2)⁻¹) y x hn ω).symm

/-! ### The bound of p. 174 -/

omit [DecidableEq k] in
/-- `|xₐx_b| ≤ Σ_c x_c²`. -/
theorem ahc_abs_mul_le_sum (v : EuclideanSpace ℝ k) (a b : k) :
    |v a * v b| ≤ ∑ c, v c * v c := by
  have ha : v a * v a ≤ ∑ c, v c * v c :=
    Finset.single_le_sum (f := fun c => v c * v c) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ a)
  have hb : v b * v b ≤ ∑ c, v c * v c :=
    Finset.single_le_sum (f := fun c => v c * v c) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  have h2 : 2 * |v a * v b| ≤ v a * v a + v b * v b := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
  linarith

omit mΩ in
/-- Hansen, p. 174 (triangle inequality): if every weight satisfies `|wᵢ − 1| ≤ c` then every
entry of `n⁻¹ Σ wᵢêᵢ²XᵢXᵢ' − Ω̂` is bounded by `c · n⁻¹ Σ êᵢ²‖Xᵢ‖² = c · tr Ω̂`. -/
theorem ahc_entry_bound (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ)
    (ω : Ω) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ t < n, |f (lev x n t ω) - 1| ≤ c) (a b : k) :
    |omegaW f y x n ω a b - omegaHat y x n ω a b| ≤ c * ∑ d, omegaHat y x n ω d d := by
  set e : ℕ → ℝ := fun t => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 with he
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hL : omegaW f y x n ω a b - omegaHat y x n ω a b = (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, (f (lev x n t ω) - 1) * e t * (x t ω a * x t ω b) := by
    simp only [omegaW, omegaHat, sHat, Matrix.of_apply, he]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hR : c * ∑ d, omegaHat y x n ω d d = (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, c * e t * ∑ d, x t ω d * x t ω d := by
    simp only [omegaHat, sHat, Matrix.of_apply, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hL, hR, abs_mul, abs_of_nonneg hn0]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t ht => ?_)) hn0
  have het : 0 ≤ e t := sq_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg het]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hw t (Finset.mem_range.1 ht)) het)
    (ahc_abs_mul_le_sum _ a b) (abs_nonneg _) (mul_nonneg hc het)

/-- For `|h| ≤ m < 1`: `|(1 − h)⁻¹ − 1| ≤ m/(1 − m)`. -/
theorem ahc_weight_bound_one {h m : ℝ} (hh : |h| ≤ m) (hm : m < 1) :
    |(1 - h)⁻¹ - 1| ≤ m / (1 - m) := by
  have h1 : 0 < 1 - m := by linarith
  have h2 : 1 - m ≤ |1 - h| := by
    have := neg_abs_le h
    rw [abs_of_pos (by linarith [le_abs_self h] : (0 : ℝ) < 1 - h)]
    linarith [le_abs_self h]
  have hne : 1 - h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h2
    linarith
  rw [show (1 - h)⁻¹ - 1 = h / (1 - h) by field_simp; ring, abs_div]
  exact div_le_div₀ ((abs_nonneg h).trans hh) hh h1 h2

/-- For `|h| ≤ m < 1`: `|(1 − h)⁻² − 1| ≤ m(2 + m)/(1 − m)²`. -/
theorem ahc_weight_bound_two {h m : ℝ} (hh : |h| ≤ m) (hm : m < 1) :
    |((1 - h) ^ 2)⁻¹ - 1| ≤ m * (2 + m) / (1 - m) ^ 2 := by
  have h1 : 0 < 1 - m := by linarith
  have h2 : 1 - m ≤ 1 - h := by linarith [le_abs_self h]
  have hpos : 0 < 1 - h := lt_of_lt_of_le h1 h2
  have h3 : (1 - m) ^ 2 ≤ (1 - h) ^ 2 := pow_le_pow_left₀ h1.le h2 2
  have h4 : |h * (2 - h)| ≤ m * (2 + m) := by
    rw [abs_mul]
    have : |2 - h| ≤ 2 + m := by
      refine (abs_sub _ _).trans ?_
      rw [abs_two]
      linarith
    exact mul_le_mul hh this (abs_nonneg _) ((abs_nonneg h).trans hh)
  rw [show ((1 - h) ^ 2)⁻¹ - 1 = h * (2 - h) / (1 - h) ^ 2 by field_simp; ring, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (1 - h) ^ 2)]
  exact div_le_div₀ (by nlinarith [abs_nonneg h]) h4 (by positivity) h3

/-! ### Theorem 7.7 -/

/-- Hansen, p. 174: if the weights satisfy `|f(h) − 1| ≤ φ(m)` whenever `|h| ≤ m < 1/2`, with `φ`
continuous at `0` and `φ(0) = 0`, then under Assumption 7.2
`n⁻¹ Σ f(hᵢᵢ)êᵢ²XᵢXᵢ' →p Ω` (because `h*_n = o_p(1)` and `tr Ω̂ = O_p(1)`). -/
theorem ahc_plim_omegaW [IsProbabilityMeasure P] (h : Assumption72 P y x) (f φ : ℝ → ℝ)
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = 0)
    (hb : ∀ hh m : ℝ, |hh| ≤ m → m < 1 / 2 → |f hh - 1| ≤ φ m)
    (hφn : ∀ m : ℝ, 0 ≤ m → m < 1 / 2 → 0 ≤ φ m) :
    PlimMat P (omegaW f y x) (smat P y x (projCoef P y x)) := by
  have hΩ := (theorem_7_6 h).1
  have hlev := eq_7_24 h.toAssumption71
  have hE : Tendsto (fun n => P {ω | levMax x n ω < 1 / 2}ᶜ) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_dist.1 hlev) (1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have h2 : 1 / 2 ≤ levMax x n ω := not_lt.1 hω
    change 1 / 2 ≤ dist (levMax x n ω) 0
    rw [Real.dist_0_eq_abs]
    exact h2.trans (le_abs_self _)
  have htr : TendstoInMeasure P (fun n ω => ∑ d, omegaHat y x n ω d d) atTop
      (fun _ => ∑ d, smat P y x (projCoef P y x) d d) :=
    setup_plim_sum Finset.univ fun d _ => hΩ d d
  have hW := cmt_plim_mul (theorem_6_6 hlev hφ) htr
  rw [hφ0, zero_mul] at hW
  intro a b
  have hD : TendstoInMeasure P (fun n ω => omegaW f y x n ω a b - omegaHat y x n ω a b) atTop
      (fun _ => 0) := by
    refine lev_tendstoInMeasure_of_abs_le_on hE (fun n ω hω => ?_) hW
    have hω' : levMax x n ω < 1 / 2 := hω
    refine ahc_entry_bound f y x n ω (hφn _ (lev_maxNorm_nonneg _ n ω) hω') (fun t ht => ?_) a b
    refine hb _ _ ?_ hω'
    have h1 := maxbound_norm_le_maxNorm (fun t ω' => lev x n t ω') ht ω
    rwa [Real.norm_eq_abs] at h1
  have h2 := cmt_plim_add hD (hΩ a b)
  rw [zero_add] at h2
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp

/-- Hansen, **Theorem 7.7** (p. 174): under Assumption 7.2, `Ω̃ →p Ω`, `Ω̄ →p Ω`,
`V̂^HC1_β →p V_β`, `V̂^HC2_β →p V_β` and `V̂^HC3_β →p V_β`. -/
theorem theorem_7_7 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    PlimMat P (omegaTilde y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (omegaBar y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (vHC1 y x) (avar P y x (projCoef P y x)) ∧
      PlimMat P (vHC2 y x) (avar P y x (projCoef P y x)) ∧
      PlimMat P (vHC3 y x) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hT : PlimMat P (omegaTilde y x) (smat P y x (projCoef P y x)) :=
    ahc_plim_omegaW h _ (fun m => m * (2 + m) / (1 - m) ^ 2)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
      (fun hh m hhm hm => ahc_weight_bound_two hhm (by linarith))
      (fun m hm0 hm => div_nonneg (mul_nonneg hm0 (by linarith)) (sq_nonneg _))
  have hB : PlimMat P (omegaBar y x) (smat P y x (projCoef P y x)) :=
    ahc_plim_omegaW h _ (fun m => m / (1 - m))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
      (fun hh m hhm hm => ahc_weight_bound_one hhm (by linarith))
      (fun m hm0 hm => div_nonneg hm0 (by linarith))
  refine ⟨hT, hB, fun i j => ?_, prop_2_1_c hA hB, prop_2_1_c hA hT⟩
  have h1 := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (ols_tendsto_n_div (k := k))) ((theorem_7_6 h).2 i j)
  rw [one_mul] at h1
  exact h1

end Hansen.AsymptoticLeastSquares
