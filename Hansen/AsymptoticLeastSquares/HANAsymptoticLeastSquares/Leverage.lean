/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.VarianceEstimation
import EMFAsymptotics.MaxBound

/-!
# Uniformly consistent residuals and asymptotic leverage

Hansen, *Econometrics* (2022), §7.20, pp. 187–188, and §7.21, pp. 188–189.

Proved:
* (7.39) `êᵢ = eᵢ − Xᵢ'(β̂ − β)` and (7.40) `|êᵢ − eᵢ| ≤ ‖Xᵢ‖‖β̂ − β‖` (`eq_7_39`, `eq_7_40`),
  the bounded-regressor case `|êᵢ − eᵢ| ≤ B‖β̂ − β‖` (`lev_bounded_regressor`), and
  **Theorem 7.16**: under Assumption 7.2 and `E‖X‖ʳ < ∞`,
  `max_{i≤n} |êᵢ − eᵢ| = o_p(n^{−1/2+1/r})` (`theorem_7_16`, (7.41));
* the leverage `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ = n⁻¹Xᵢ'Q̂_XX⁻¹Xᵢ` (`lev`, `lev_eq_leverage`), the bound
  (7.42) in the form `|hᵢᵢ| ≤ n⁻¹ c_n max_{j≤n} ‖Xⱼ‖²` with `c_n = Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` (`eq_7_42`),
  and **Theorem 7.17**: `max_{i≤n} hᵢᵢ = o_p(n^{2/r−1})` (`theorem_7_17`), hence (7.24)
  `h*_n = max hᵢᵢ = o_p(1)` under Assumption 7.1 (`eq_7_24`).

Departure: the book bounds `hᵢᵢ` by the Quadratic Inequality with `λ_max((X'X)⁻¹) =
λ_min(X'X)⁻¹`; here the cruder constant `Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` (also `≥ λ_max(Q̂_XX⁻¹)`) is used,
whose convergence to `Σₐ_b |(Q_XX⁻¹)ₐ_b|` is the CMT applied to Theorem 7.1. The theorems
hold for every `r > 0` (the book states `r ≥ 2` for Theorem 7.17), and the maxima are of
`|êᵢ − eᵢ|` and `|hᵢᵢ|` over the first `n` observations (F4's `maxNorm`, Theorem 6.15).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit mΩ in
/-- `maxNorm` is nonnegative. -/
theorem lev_maxNorm_nonneg {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) : 0 ≤ maxNorm Y n ω :=
  NNReal.coe_nonneg _

omit mΩ in
/-- If every `‖Yᵢ‖`, `i < n`, is at most `c ≥ 0`, so is their maximum. -/
theorem lev_maxNorm_le {E : Type*} [NormedAddCommGroup E] {Y : ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i < n, ‖Y i ω‖ ≤ c) : maxNorm Y n ω ≤ c := by
  have h1 : ((Finset.range n).sup fun i => ‖Y i ω‖₊) ≤ ⟨c, hc⟩ :=
    Finset.sup_le fun i hi => by
      change ‖Y i ω‖ ≤ c
      exact h i (Finset.mem_range.1 hi)
  exact_mod_cast h1

omit mΩ in
/-- The maximum over no observations is `0`. -/
theorem lev_maxNorm_zero {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (ω : Ω) :
    maxNorm Y 0 ω = 0 := by
  simp [maxNorm]

omit [DecidableEq k] in
/-- If `|Zₙ| ≤ Wₙ` on events `Eₙ` with `P(Eₙᶜ) → 0` and `Wₙ →p 0`, then `Zₙ →p 0`. -/
theorem lev_tendstoInMeasure_of_abs_le_on {Z W : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0)) (h : ∀ n, ∀ ω ∈ E n, |Z n ω| ≤ W n ω)
    (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hW ⊢
  intro ε hε
  have h2 := (hW ε hε).add hE
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ dist (Z n ω) 0 at hω
  by_cases hω' : ω ∈ E n
  · left
    change ε ≤ dist (W n ω) 0
    rw [Real.dist_0_eq_abs] at hω ⊢
    exact hω.trans ((h n ω hω').trans (le_abs_self _))
  · exact Or.inr hω'

/-! ### Uniformly consistent residuals -/

omit mΩ [DecidableEq k] in
/-- Hansen, (7.39), p. 187: `êᵢ = Yᵢ − Xᵢ'β̂ = eᵢ − Xᵢ'(β̂ − β)`. -/
theorem eq_7_39 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (x t ω) βhat = olsErr y x β t ω - inner ℝ (x t ω) (βhat - β) :=
  eq_2_3_9 y x β βhat t ω

omit mΩ [DecidableEq k] in
/-- Hansen, (7.40), p. 187 (Schwarz inequality): `|êᵢ − eᵢ| = |Xᵢ'(β̂ − β)| ≤ ‖Xᵢ‖‖β̂ − β‖`. -/
theorem eq_7_40 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) - olsErr y x β t ω| ≤ ‖x t ω‖ * ‖βhat - β‖ := by
  rw [eq_7_39 y x β βhat, sub_sub_cancel_left, abs_neg]
  exact abs_real_inner_le_norm _ _

omit mΩ [DecidableEq k] in
/-- Hansen, p. 188: with a bounded regressor `‖Xᵢ‖ ≤ B`, `|êᵢ − eᵢ| ≤ B‖β̂ − β‖`. -/
theorem lev_bounded_regressor (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) {B : ℝ} (hB : ∀ t ω, ‖x t ω‖ ≤ B) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) - olsErr y x β t ω| ≤ B * ‖βhat - β‖ :=
  (eq_7_40 y x β βhat t ω).trans (mul_le_mul_of_nonneg_right (hB t ω) (norm_nonneg _))

/-- `max_{i<n} |êᵢ − eᵢ|` with the OLS residuals from the first `n` observations. -/
noncomputable def residMax (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  maxNorm (fun t ω' => (y t ω' - inner ℝ (x t ω') (olsB y x n ω')) - olsErr y x β t ω') n ω

omit mΩ in
/-- Hansen, p. 188: `max_{i≤n} |êᵢ − eᵢ| ≤ (max_{i≤n} ‖Xᵢ‖)‖β̂ − β‖`. -/
theorem lev_residMax_le (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    residMax y x β n ω ≤ maxNorm x n ω * ‖olsB y x n ω - β‖ :=
  lev_maxNorm_le (mul_nonneg (lev_maxNorm_nonneg x n ω) (norm_nonneg _)) fun i hi =>
    (eq_7_40 y x β (olsB y x n ω) i ω).trans (mul_le_mul_of_nonneg_right
      (maxbound_norm_le_maxNorm x hi ω) (norm_nonneg _))

/-- Hansen, **Theorem 7.16** (p. 188), (7.41): under Assumption 7.2 and `E‖X‖ʳ < ∞` (`r > 0`),
`max_{1≤i≤n} |êᵢ − eᵢ| = o_p(n^{−1/2+1/r})`. -/
theorem theorem_7_16 [IsProbabilityMeasure P] (h : Assumption72 P y x) {r : ℝ} (hr : 0 < r)
    (hX : Integrable (fun ω => ‖x 0 ω‖ ^ r) P) :
    Isop P (residMax y x (projCoef P y x)) (fun n => (n : ℝ) ^ (-(1 / 2) + 1 / r)) := by
  set β := projCoef P y x
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have h1 := theorem_6_15_randomSample hxS hr hX
  have h2 : IsOpOne P (fun (n : ℕ) ω => ‖√(n : ℝ) • (olsB y x n ω - β)‖) := by
    have h3 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
    exact fun ε hε => (h3 ε hε).imp fun M hM => by simpa using hM
  have h4 := stochorder_isop_mul_isOpOne h1 h2
  unfold Isop
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) h4
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [residMax, lev_maxNorm_zero, smul_zero, abs_zero]
    exact mul_nonneg (by simp) (norm_nonneg _)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : ((n : ℝ) ^ (-(1 / 2) + 1 / r))⁻¹ = (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) := by
      rw [← Real.rpow_neg hn'.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn']
      congr 1
      ring
    rw [smul_eq_mul, ha, abs_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ residMax y x β n ω from lev_maxNorm_nonneg _ n ω)), norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) * residMax y x β n ω
        ≤ (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) * (maxNorm x n ω * ‖olsB y x n ω - β‖) :=
          mul_le_mul_of_nonneg_left (lev_residMax_le y x β n ω) (by positivity)
      _ = (n : ℝ) ^ (-r⁻¹) * maxNorm x n ω * (√(n : ℝ) * ‖olsB y x n ω - β‖) := by ring

/-! ### Asymptotic leverage -/

/-- Hansen, (3.40) as used on p. 188: the leverage `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ = n⁻¹Xᵢ'Q̂_XX⁻¹Xᵢ` of
observation `i` in the regression on the first `n` observations. -/
noncomputable def lev (x : ℕ → Ω → EuclideanSpace ℝ k) (n t : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * inner ℝ (x t ω) (mulVecE (sxx x n ω)⁻¹ (x t ω))

/-- `h*_n = max_{i≤n} |hᵢᵢ|`. -/
noncomputable def levMax (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  maxNorm (fun t ω' => lev x n t ω') n ω

omit mΩ in
/-- `lev` is Chapter 3's leverage `Xᵢ'(X'X)⁻¹Xᵢ` of the data matrix of the first `n`
observations. -/
theorem lev_eq_leverage (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (i : Fin n) : Hayashi.FiniteSampleOLS.leverage (dataX x n ω) i = lev x n i ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Hayashi.FiniteSampleOLS.leverage, homo_XtX, homo_inv_smul hn', Matrix.smul_mulVec,
    dotProduct_smul, lev]
  simp only [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE]
  congr 1
  rw [dotProduct_comm]
  rfl

omit mΩ [DecidableEq k] in
/-- `|v'Av| ≤ (Σₐ_b |Aₐ_b|)‖v‖²`. -/
theorem lev_abs_quad_le (A : Matrix k k ℝ) (v : EuclideanSpace ℝ k) :
    |inner ℝ v (mulVecE A v)| ≤ (∑ a, ∑ b, |A a b|) * ‖v‖ ^ 2 := by
  have he : inner ℝ v (mulVecE A v) = ∑ a, ∑ b, v a * A a b * v b := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE, dotProduct,
      Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have h1 := vest_abs_mul_coord_le v a b
  calc |v a * A a b * v b| = |A a b| * |v a * v b| := by rw [abs_mul, abs_mul, abs_mul]; ring
    _ ≤ |A a b| * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

omit mΩ in
/-- Hansen, (7.42), p. 189, with the constant `c_n = Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` in place of
`λ_min(n⁻¹X'X)⁻¹`: `|hᵢᵢ| ≤ c_n n⁻¹ max_{j≤n} ‖Xⱼ‖²` for `i < n`. -/
theorem eq_7_42 (x : ℕ → Ω → EuclideanSpace ℝ k) {n t : ℕ} (ht : t < n) (ω : Ω) :
    |lev x n t ω| ≤ (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2) := by
  rw [lev, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have h1 := lev_abs_quad_le (sxx x n ω)⁻¹ (x t ω)
  have h2 : ‖x t ω‖ ^ 2 ≤ maxNorm x n ω ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (maxbound_norm_le_maxNorm x ht ω) 2
  have hc : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  calc (n : ℝ)⁻¹ * |inner ℝ (x t ω) (mulVecE (sxx x n ω)⁻¹ (x t ω))|
      ≤ (n : ℝ)⁻¹ * ((∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * maxNorm x n ω ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc))
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = _ := by ring

omit mΩ in
/-- `max_{i≤n} |hᵢᵢ| ≤ c_n n⁻¹ max_{j≤n} ‖Xⱼ‖²`. -/
theorem lev_levMax_le (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    levMax x n ω ≤ (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2) := by
  have hc : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  exact lev_maxNorm_le (by positivity) fun i hi => by
    rw [Real.norm_eq_abs]
    exact eq_7_42 x hi ω

/-- Hansen, **Theorem 7.17** (p. 189): if `Xᵢ` is i.i.d. with `Q_XX > 0` and `E‖X‖ʳ < ∞`
(`r > 0`; the book takes `r ≥ 2`), then `max_{1≤i≤n} hᵢᵢ = o_p(n^{2/r−1})` (stated for
`max |hᵢᵢ|`). -/
theorem theorem_7_17 [IsProbabilityMeasure P] (hxS : RandomSample P x) (hx2 : MemLp (x 0) 2 P)
    (hQ : (sigmaXX P x).PosDef) {r : ℝ} (hr : 0 < r)
    (hX : Integrable (fun ω => ‖x 0 ω‖ ^ r) P) :
    Isop P (levMax x) (fun n => (n : ℝ) ^ (2 / r - 1)) := by
  have hst := erg_randomSample hxS
  have hsxx : PlimMat P (sxx x) (sigmaXX P x) := fun a b =>
    (ergthm_second_moment hxS.measurable hst.1 hst.2 hx2 a b).2
  have hQi := cmt_plimMat_inv hsxx hQ.det_pos.ne'
  have hc : TendstoInMeasure P (fun n ω => ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) atTop
      (fun _ => ∑ a, ∑ b, |(sigmaXX P x)⁻¹ a b|) :=
    setup_plim_sum Finset.univ fun a _ => setup_plim_sum Finset.univ fun b _ =>
      theorem_6_6 (hQi a b) continuous_abs.continuousAt
  have h1 : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r⁻¹) * maxNorm x n ω) atTop
      (fun _ => 0) := theorem_6_15_randomSample hxS hr hX
  have h2 := cmt_plim_mul hc (cmt_plim_mul h1 h1)
  simp only [mul_zero] at h2
  unfold Isop
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) h2
  have hcn : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [levMax, lev_maxNorm_zero, smul_zero, abs_zero]
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : ((n : ℝ) ^ (2 / r - 1))⁻¹ * (n : ℝ)⁻¹ = ((n : ℝ) ^ (-r⁻¹)) ^ 2 := by
      rw [← Real.rpow_neg hn'.le, ← Real.rpow_neg_one, ← Real.rpow_add hn',
        ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
      congr 1
      push_cast
      ring
    dsimp only
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ levMax x n ω from lev_maxNorm_nonneg _ n ω))]
    calc ((n : ℝ) ^ (2 / r - 1))⁻¹ * levMax x n ω
        ≤ ((n : ℝ) ^ (2 / r - 1))⁻¹ * ((∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) *
            ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (lev_levMax_le x n ω) (by positivity)
      _ = (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) *
            ((((n : ℝ) ^ (2 / r - 1))⁻¹ * (n : ℝ)⁻¹) * maxNorm x n ω ^ 2) := by ring
      _ = _ := by rw [ha]; ring

/-- Hansen, (7.24), p. 174: under Assumption 7.1, `h*_n = max_{1≤i≤n} hᵢᵢ = o_p(1)`
(Theorem 7.17 with `r = 2`). -/
theorem eq_7_24 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (levMax x) atTop (fun _ => 0) := by
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have hX : Integrable (fun ω => ‖x 0 ω‖ ^ (2 : ℝ)) P := by
    have h1 := h.x_sq.integrable_norm_pow (p := 2) (by norm_num)
    exact h1.congr (Eventually.of_forall fun ω => (Real.rpow_two _).symm)
  have h1 := theorem_7_17 hxS h.x_sq h.posDef (by norm_num : (0 : ℝ) < 2) hX
  unfold Isop at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  dsimp only
  rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, inv_one, one_smul]

end Hansen.AsymptoticLeastSquares
