/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.Exercises
import HAYSerialCorrelation.EstimatingAR
import HAYSerialCorrelation.ForwardFX
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Chapter 6 Review Questions, §§6.1–6.5

Hayashi, *Econometrics* (2000), Review Questions for §§6.1–6.5 (pp. 375, 385–386, 391,
399–400, 405–406). Those proved in F5 (`Econometrics.ErgodicStationary`) or in other modules of
this project are listed in `docs/source-map.md`; here:

* 6.1.1 (Cauchy criterion for absolute summability, `review_6_1_1`), 6.1.4 (`1 − (3/4)z +
  (9/16)z²` is stable, `review_6_1_4`), 6.1.5 (Vieta, `review_6_1_5`);
* 6.2.1 (the least-squares projection of a stationary AR(1) on `1, y_{t−1}, y_{t−2}, …`:
  orthogonality of `ε_t`, `review_6_2_1`), 6.2.5 (the ARMA `ψ_j` follow the AR recursion from
  `j ≥ max(p, q + 1)`, `review_6_2_5`; ARMA(3,1) and ARMA(1,2): from `j = 3`);
* 6.4.1 (`Avar(φ̂) = σ²/γ₀ = 1 − φ²`, `review_6_4_1_a`; the inverse of `E(x_tx_t')` and
  `|E(x_tx_t')| = |V|`, `review_6_4_1_b`, `review_6_4_1_b_det`, `review_6_4_1_b_null`),
  6.4.2 (VAR(1) estimate, `review_6_4_2`);
* 6.5.1 (`Var(Σy_t) = 1'V1`, `review_6_5_1`), 6.5.3 (AR(1): `Avar(ȳ) = γ₀(1 + φ)/(1 − φ)`,
  `review_6_5_3`), 6.5.4 (long-run covariance of `(H₀ + H₁L)x_t`, `review_6_5_4`), 6.5.5 (the
  long-run variance of `ε_t − ε_{t−1}` is zero, `review_6_5_5`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

/-! ### §6.1 -/

/-- Hayashi, **Review Question 6.1.1** (p. 375): `{γ_j}` is absolutely summable iff
`Σ_{j=n}^{m−1} |γ_j| → 0` as `m, n → ∞` (the Cauchy criterion). -/
theorem review_6_1_1 (γ : ℕ → ℝ) :
    Summable (fun j => |γ j|) ↔
      ∀ e > 0, ∃ N, ∀ n m, N ≤ n → n ≤ m → ∑ j ∈ Finset.Ico n m, |γ j| < e := by
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, |γ j|
  have hS : ∀ n m, n ≤ m → ∑ j ∈ Finset.Ico n m, |γ j| = S m - S n := fun n m h =>
    Finset.sum_Ico_eq_sub _ h
  constructor
  · intro hs e he
    have hc : CauchySeq S := hs.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc e he
    refine ⟨N, fun n m hn hnm => ?_⟩
    rw [hS n m hnm]
    have := hN m (hn.trans hnm) n hn
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans_lt this
  · intro h
    have hc : CauchySeq S := by
      refine Metric.cauchySeq_iff.2 fun e he => ?_
      obtain ⟨N, hN⟩ := h e he
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 := hN n m hn hnm
        rw [hS n m hnm] at h1
        have h2 : 0 ≤ S m - S n := by
          rw [← hS n m hnm]
          exact Finset.sum_nonneg fun j _ => abs_nonneg _
        rw [abs_of_nonneg h2]
        exact h1
      · have h1 := hN m n hm hmn
        rw [hS m n hmn] at h1
        have h2 : 0 ≤ S n - S m := by
          rw [← hS m n hmn]
          exact Finset.sum_nonneg fun j _ => abs_nonneg _
        rw [abs_sub_comm, abs_of_nonneg h2]
        exact h1
    obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hc
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun j => abs_nonneg _) r).2 hr).summable

/-- Hayashi, **Review Question 6.1.4** (p. 375): `φ(z) = 1 − (3/4)z + (9/16)z²` satisfies the
stability condition: its roots `2(1 ± √3 i)/3` have modulus `4/3 > 1`. -/
theorem review_6_1_4 :
    IsStableAR 2 (fun i => if i = 1 then 3 / 4 else if i = 2 then -9 / 16 else 0) := by
  intro z hz
  simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton] at hz
  norm_num at hz
  have hre : 1 - 3 / 4 * z.re + 9 / 16 * (z.re * z.re - z.im * z.im) = 0 := by
    have h := congrArg Complex.re hz
    simp [pow_two] at h
    linarith
  have him : -(3 / 4 * z.im) + 9 / 16 * (z.re * z.im + z.im * z.re) = 0 := by
    have h := congrArg Complex.im hz
    simp [pow_two] at h
    linarith
  have hn : 1 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.1 (show z.im * (9 / 8 * z.re - 3 / 4) = 0 by linarith) with hb | ha
    · rw [hb] at hre
      nlinarith [sq_nonneg (3 / 4 * z.re - 1 / 2)]
    · have : z.re = 2 / 3 := by linarith
      rw [this] at hre ⊢
      nlinarith
  rw [← Complex.sq_norm] at hn
  nlinarith [norm_nonneg z]

/-- Hayashi, **Review Question 6.1.5** (p. 375): if `λ₁ ≠ λ₂` are the two roots of
`1 − φ₁z − φ₂z² = 0`, then `φ₁ = 1/λ₁ + 1/λ₂` and `φ₂ = −1/(λ₁λ₂)`. -/
theorem review_6_1_5 {K : Type*} [Field K] {φ₁ φ₂ l₁ l₂ : K} (h12 : l₁ ≠ l₂)
    (h₁ : 1 - φ₁ * l₁ - φ₂ * l₁ ^ 2 = 0) (h₂ : 1 - φ₁ * l₂ - φ₂ * l₂ ^ 2 = 0) :
    φ₁ = 1 / l₁ + 1 / l₂ ∧ φ₂ = -1 / (l₁ * l₂) := by
  have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.2 h12
  have hφ1 : φ₁ = -φ₂ * (l₁ + l₂) := by
    have : (l₁ - l₂) * (φ₁ + φ₂ * (l₁ + l₂)) = 0 := by linear_combination h₂ - h₁
    have := (mul_eq_zero.1 this).resolve_left hd
    linear_combination this
  have hprod : φ₂ * (l₁ * l₂) = -1 := by
    rw [hφ1] at h₁
    linear_combination h₁
  have hl₁ : l₁ ≠ 0 := by
    rintro rfl
    simp at hprod
  have hl₂ : l₂ ≠ 0 := by
    rintro rfl
    simp at hprod
  have hφ2 : φ₂ = -1 / (l₁ * l₂) := by
    field_simp
    linear_combination hprod
  refine ⟨?_, hφ2⟩
  rw [hφ1, hφ2]
  field_simp
  ring

/-! ### §6.2 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Review Question 6.2.1** (p. 385): for the covariance-stationary AR(1) solution
with `|φ| < 1`, the error `y_t − c − φy_{t−1} = ε_t` has mean zero and is orthogonal to every lag
`y_{t−j}` (`j ≥ 1`); hence `c + φy_{t−1}` is the least-squares projection
`E*(y_t | 1, y_{t−1})` (and also `E*(y_t | 1, y_{t−1}, y_{t−2})`), with coefficients that do not
depend on `t`. -/
theorem review_6_2_1 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) :
    ∫ ω, (y t ω - c - φ * y (t - 1) ω) ∂P = 0 ∧
      ∀ j : ℕ, 1 ≤ j → ∫ ω, (y t ω - c - φ * y (t - 1) ω) * y (t - j) ω ∂P = 0 := by
  have hae : (fun ω => y t ω - c - φ * y (t - 1) ω) =ᵐ[P] ε t := by
    filter_upwards [hsol t] with ω hω
    rw [hω]
    ring
  refine ⟨by rw [integral_congr_ae hae, hwn.2.1 t], fun j hj => ?_⟩
  have hb : inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) = 0 := by
    have := exercise_6_5_b hwn hy hφ hsol t j
    rw [this]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  rw [linproc_inner_eq_integral] at hb
  have hint1 : Integrable (fun ω => ε t ω * (y (t - j) ω - ∫ ω, y 0 ω ∂P)) P :=
    (hwn.1.1 t).integrable_mul ((hy.1 _).sub (memLp_const _))
  calc ∫ ω, (y t ω - c - φ * y (t - 1) ω) * y (t - j) ω ∂P
      = ∫ ω, ε t ω * (y (t - j) ω - ∫ ω, y 0 ω ∂P) + (∫ ω, y 0 ω ∂P) * ε t ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
        ring
    _ = 0 := by
        rw [integral_add hint1 (((hwn.1.1 t).integrable one_le_two).const_mul _),
          integral_const_mul, hwn.2.1 t, mul_zero, add_zero, ← hb]
        refine integral_congr_ae ?_
        filter_upwards [linproc_wn_centLift hwn t, linproc_centLift_ae hy.1 (t - j)]
          with ω h1 h2
        rw [h1, h2]

/-- Hayashi, **Review Question 6.2.5** (p. 386): the MA(∞) coefficients `ψ = φ(L)⁻¹θ(L)` of an
ARMA(p, q) follow the AR recursion `ψ_j = φ₁ψ_{j−1} + ⋯ + φ_pψ_{j−p}` for `j ≥ max(p, q + 1)`. -/
theorem review_6_2_5 (p q : ℕ) (φ θ : ℕ → ℝ) {j : ℕ} (hp : p ≤ j) (hq : q < j) :
    armaCoeff p q φ θ j =
      ∑ i ∈ Finset.range p, φ (i + 1) * armaCoeff p q φ θ (j - (i + 1)) := by
  have h := congrFun (arma_conv_arLag_coeff p q φ θ) j
  have hm : maLag q θ j = 0 := by simp [maLag, show j ≠ 0 by omega, show ¬ j ≤ q by omega]
  rw [hm, filtConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => arLag p φ a * armaCoeff p q φ θ b), Finset.sum_range_succ'] at h
  have hz : ∀ a ∈ Finset.range j, p ≤ a →
      arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) = 0 := fun a _ ha => by
    simp [arLag, show ¬ a + 1 ≤ p by omega]
  have hsplit : ∑ a ∈ Finset.range j, arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) =
      ∑ a ∈ Finset.range p, arLag p φ (a + 1) * armaCoeff p q φ θ (j - (a + 1)) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hp) fun a ha hna => ?_
    exact hz a ha (by simpa using hna)
  rw [hsplit] at h
  have hl : ∀ a ∈ Finset.range p, arLag p φ (a + 1) = -φ (a + 1) := fun a ha => by
    simp [arLag, show a + 1 ≤ p by simp at ha; omega]
  rw [Finset.sum_congr rfl fun a ha => by rw [hl a ha]] at h
  simp only [arLag, ↓reduceIte, one_mul, Nat.sub_zero, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- Hayashi, Review Question 6.2.5, the cases asked (answer `j = 3` for ARMA(1, 2)): for
ARMA(3, 1) and ARMA(1, 2) the recursion holds from `j = 3` on. -/
theorem review_6_2_5_cases (φ θ : ℕ → ℝ) (j : ℕ) (hj : 3 ≤ j) :
    armaCoeff 3 1 φ θ j = ∑ i ∈ Finset.range 3, φ (i + 1) * armaCoeff 3 1 φ θ (j - (i + 1)) ∧
      armaCoeff 1 2 φ θ j = ∑ i ∈ Finset.range 1, φ (i + 1) * armaCoeff 1 2 φ θ (j - (i + 1)) :=
  ⟨review_6_2_5 3 1 φ θ hj (by omega), review_6_2_5 1 2 φ θ (by omega) (by omega)⟩

/-! ### §6.4 -/

open Hayashi.LargeSampleTheory in
/-- Hayashi, **Review Question 6.4.1(a)** (p. 399): for the AR(1), `Avar(φ̂) = σ²` times the
`(2, 2)` element of `E(x_tx_t')⁻¹`, which is `σ²/γ₀ = 1 − φ²`. -/
theorem review_6_4_1_a {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {φ : ℝ} (hφ : |φ| < 1) (c : ℝ) :
    (autocov P ε 0 • (sigmaXX P (arXN 1 (fun _ => φ) c ε))⁻¹) 1 1 =
      autocov P ε 0 / autocov P (arY 1 (fun _ => φ) c ε) 0 ∧
      autocov P ε 0 / autocov P (arY 1 (fun _ => φ) c ε) 0 = 1 - φ ^ 2 := by
  obtain ⟨h00, -, -, -, hdet, hγ⟩ := eq_6_4_4 hε hind hid hwn hσ hφ c
  have hst := arma_stable_ar1 hφ
  constructor
  · rw [Matrix.smul_apply, Matrix.inv_def, hdet, Matrix.smul_apply, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h00, Ring.inverse_eq_inv', smul_eq_mul, smul_eq_mul]
    field_simp
  · have hcs := (arest_covstat hε hind hid hwn hst c).1
    have hsol : ∀ t, arY 1 (fun _ => φ) c ε t =ᵐ[P]
        fun ω => c + φ * arY 1 (fun _ => φ) c ε (t - 1) ω + ε t ω := fun t => by
      filter_upwards [(arest_basic hε hind hid hwn hst c).2.2.1 t] with ω hω
      rw [hω]
      simp [maLag]
    have h0 := (exercise_6_5_d hwn hcs hφ hsol).1
    have hφ2 : 0 < 1 - φ ^ 2 := by nlinarith [abs_nonneg φ, sq_abs φ]
    rw [h0]
    field_simp

/-- The vector of ones and the matrix `11'` used in Review Question 6.4.1(b). -/
def rqOnes (m : Type*) : Matrix m Unit ℝ := Matrix.of fun _ _ => 1

open Matrix in
/-- Hayashi, **Review Question 6.4.1(b)** (pp. 399–400): `E(x_tx_t') = [[1, μ1'], [μ1,
V + μ²11']]` has the same determinant as `V` (Schur complement), so `E(x_tx_t')` is nonsingular
if and only if `V` is. -/
theorem review_6_4_1_b_det {m : Type*} [Fintype m] [DecidableEq m] (μ : ℝ) (V : Matrix m m ℝ) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (μ • (rqOnes m)ᵀ) (μ • rqOnes m)
      (V + μ ^ 2 • (rqOnes m * (rqOnes m)ᵀ))).det = V.det := by
  rw [Matrix.det_fromBlocks_one₁₁]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, add_sub_cancel_right]

open Matrix in
/-- Hayashi, Review Question 6.4.1(b), p. 400: if `Vd = 0` then `E(x_tx_t')f = 0` with
`f = (−μ1'd, d')'`. -/
theorem review_6_4_1_b_null {m : Type*} [Fintype m] (μ : ℝ) (V : Matrix m m ℝ)
    (d : m → ℝ) (hd : V *ᵥ d = 0) :
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (μ • (rqOnes m)ᵀ) (μ • rqOnes m)
        (V + μ ^ 2 • (rqOnes m * (rqOnes m)ᵀ)) *ᵥ
      Sum.elim (fun _ => -μ * ∑ i, d i) d = 0 := by
  ext i
  rcases i with i | i
  · simp [rqOnes, Matrix.mulVec, dotProduct, Finset.mul_sum]
  · have hdi := congrFun hd i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hdi
    simp [rqOnes, Matrix.mulVec, dotProduct, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib, hdi, Finset.mul_sum, Matrix.mul_apply]
    ring_nf

open Matrix in
/-- Hayashi, **Review Question 6.4.2** (p. 400): the multivariate regression estimate of the
VAR(1) coefficient matrix, whose `m`-th row is the OLS coefficient vector of the `m`-th
equation, is `Â = (Σ y_ty_{t−1}')(Σ y_{t−1}y_{t−1}')⁻¹`: with `X` the matrix of lagged and `Y`
of current observations, `((X'X)⁻¹X'Y)' = Y'X(X'X)⁻¹`. -/
theorem review_6_4_2 {n M : ℕ} (X Y : Matrix (Fin n) (Fin M) ℝ) :
    ((Xᵀ * X)⁻¹ * Xᵀ * Y)ᵀ = Yᵀ * X * (Xᵀ * X)⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### §6.5 -/

/-- Hayashi, **Review Question 6.5.1** (p. 405): `Var(y₁ + ⋯ + y_n) = 1'V1` with
`V = (γ_{t−s})` the autocovariance matrix of `(y₁, …, y_n)`; hence `Var(√n ȳ) = 1'V1/n`. -/
theorem review_6_5_1 {y : ℤ → Ω → ℝ} (hy : IsCovStationary P y) (n : ℕ) :
    Var[fun ω => ∑ t ∈ Finset.range n, y t ω; P] =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, autocov P y ((t : ℤ) - s) := by
  have hm : AEMeasurable (fun ω => ∑ t ∈ Finset.range n, y t ω) P :=
    Finset.aemeasurable_fun_sum (f := fun (t : ℕ) => y t) _ fun t _ =>
      (hy.1 t).aestronglyMeasurable.aemeasurable
  rw [← covariance_self hm]
  rw [covariance_fun_sum_fun_sum' (X := fun (t : ℕ) ω => y t ω) (Y := fun (t : ℕ) ω => y t ω)
    (fun t _ => hy.1 t) (fun t _ => hy.1 t)]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
    linproc_cov_eq_autocov hy t s

/-- Hayashi, **Review Question 6.5.3** (p. 406): for the stationary AR(1) with `|φ| < 1` the
long-run variance (`Avar(ȳ)`, Proposition 6.10) is `Σ_j γ_j = γ₀(1 + φ)/(1 − φ)`; that
`ȳ →p μ` is Proposition 6.8(a) (F5 `prop_6_8_a`, since `γ_j → 0`). -/
theorem review_6_5_3 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : |φ| < 1)
    (μ : ℝ) :
    ∑' j : ℤ, autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
      autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) 0 * (1 + φ) / (1 - φ) := by
  set y := maInf P μ (fun k => φ ^ k) ε hwn.1.1
  have hψ : Summable fun k => |φ ^ k| := by
    simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  have hcs := (prop_6_1_a hwn hψ μ).1
  have hγ : ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := fun j => by
    have h1 := (eq_6_2_5 hwn hφ μ j).1
    have h0 := (eq_6_2_5 hwn hφ μ 0).1
    simp only [pow_zero, one_mul, Nat.cast_zero] at h0
    rw [h1, h0]
    ring
  have hφ1 : |φ| < 1 := hφ
  have hg : Summable fun n : ℕ => φ ^ n := summable_geometric_of_abs_lt_one hφ1
  have hneg : ∀ n : ℕ, autocov P y (-((n : ℤ) + 1)) = φ ^ (n + 1) * autocov P y 0 := by
    intro n
    rw [eq_2_2_2 hcs]
    have := hγ (n + 1)
    push_cast at this
    exact this
  rw [tsum_of_nat_of_neg_add_one ((hg.mul_right _).congr fun n => (hγ n).symm)
    (((hg.mul_left φ).mul_right (autocov P y 0)).congr fun n => by rw [hneg, pow_succ]; ring)]
  simp only [hγ, hneg]
  rw [tsum_mul_right, tsum_mul_right]
  have e : ∑' n : ℕ, φ ^ (n + 1) = φ / (1 - φ) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hφ1, div_eq_mul_inv]
  rw [e, tsum_geometric_of_abs_lt_one hφ1]
  have h1 : 1 - φ ≠ 0 := by
    intro h
    have : φ = 1 := by linarith
    rw [this, abs_one] at hφ
    exact lt_irrefl _ hφ
  field_simp

end Hayashi.SerialCorrelation
