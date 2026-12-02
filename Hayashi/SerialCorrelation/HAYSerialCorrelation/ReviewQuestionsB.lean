/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.ReviewQuestions
import HAYSerialCorrelation.HomoskedasticGMM
import HAYSerialCorrelation.GMMSerial

/-!
# Chapter 6 Review Questions, §§6.5–6.8

Hayashi, *Econometrics* (2000), Review Questions 6.5.4–6.5.5 (p. 406), 6.6.1–6.6.2 (p. 412),
6.7.1–6.7.5 (pp. 417–418) and 6.8.1–6.8.2 (pp. 427–428); 6.8.3 is (6.8.10), `eq_6_8_10`.

* 6.5.4: the long-run covariance matrix of `y_t = (H₀ + H₁L)x_t` is `(H₀ + H₁)G_x(1)(H₀ + H₁)'`
  (`review_6_5_4`, the summation of the filtered autocovariances); 6.5.5: the long-run variance
  of `ε_t − ε_{t−1}` is zero (`review_6_5_5`).
* 6.6.1: with `x_t = z_t` every GMM estimator, efficient or not, is OLS (`review_6_6_1`);
  6.6.2: the GMM estimator that ignores serial correlation (`Ŝ →p Γ₀`) is consistent
  (Chapter 3's `prop_3_1_a`) and asymptotically normal with `Avar = (Σ'Γ₀⁻¹Σ)⁻¹Σ'Γ₀⁻¹SΓ₀⁻¹Σ(…)⁻¹`
  (`gmms_normal_of_clt`), but not efficient in general (`review_6_6_2`).
* 6.7.1: (6.7.5) for `n = 3`, `q = 1` (`review_6_7_1`); 6.7.2: Sargan's statistic with serially
  correlated errors, `ε̂'X(X'Ω̂X)⁻¹X'ε̂` (`review_6_7_2`); 6.7.3: (6.7.9) need not reduce to OLS
  when `z_t ⊊ x_t` (`review_6_7_3`); 6.7.4: `Ω̂_{ts} = k(|t−s|)ε̂_tε̂_s` reproduces the kernel
  estimator without conditional homoskedasticity (`review_6_7_4`); 6.7.5: the two asymptotic
  variances and a configuration with `Avar(β̂_OLS) > Avar(β̂_GLS)` (`review_6_7_5_ols`,
  `review_6_7_5_gls`, `review_6_7_5_config`).
* 6.8.1: in the regression of `ε_t` on a constant, `S_xx = 1` and the OLS coefficient is `ε̄`,
  so the `t`-value is (6.8.7) (`review_6_8_1`, with `ffx_tratio_eq`); 6.8.2: under a random walk
  the identification condition fails (`review_6_8_2_rw`); for an AR(1) spot rate,
  `f_t = (1 + φ)c + φ²s_t` and `ε_t = η_{t+2} + φη_{t+1}` (`review_6_8_2_ar1`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM

/-! ### §6.5 -/

/-- Hayashi, **Review Question 6.5.4** (p. 406): for `y_t = H₀x_t + H₁x_{t−1}`, the
autocovariances are `Γ^y_j = H₀Γ_jH₀' + H₀Γ_{j+1}H₁' + H₁Γ_{j−1}H₀' + H₁Γ_jH₁'` (F5
`vlin_inner_vecFilt_gen`), and summing over `j ∈ ℤ` gives the long-run covariance matrix
`(H₀ + H₁)G_x(1)(H₀ + H₁)'`. -/
theorem review_6_5_4 {k : Type*} [Fintype k] (Γ : ℤ → Matrix k k ℝ)
    (hΓ : Summable Γ) (H₀ H₁ : Matrix k k ℝ) :
    ∑' j : ℤ, (H₀ * Γ j * H₀ᵀ + H₀ * Γ (j + 1) * H₁ᵀ + H₁ * Γ (j - 1) * H₀ᵀ +
      H₁ * Γ j * H₁ᵀ) = (H₀ + H₁) * (∑' j : ℤ, Γ j) * (H₀ + H₁)ᵀ := by
  classical
  have hs1 : Summable fun j : ℤ => Γ (j + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.2 hΓ
  have hs2 : Summable fun j : ℤ => Γ (j - 1) := (Equiv.subRight (1 : ℤ)).summable_iff.2 hΓ
  have t1 : ∑' j : ℤ, Γ (j + 1) = ∑' j : ℤ, Γ j := (Equiv.addRight (1 : ℤ)).tsum_eq Γ
  have t2 : ∑' j : ℤ, Γ (j - 1) = ∑' j : ℤ, Γ j := (Equiv.subRight (1 : ℤ)).tsum_eq Γ
  have L : ∀ (A B : Matrix k k ℝ) (f : ℤ → Matrix k k ℝ), Summable f →
      ∑' j, A * f j * B = A * (∑' j, f j) * B := fun A B f hf => by
    rw [Summable.tsum_mul_right _ (hf.mul_left A), Summable.tsum_mul_left _ hf]
  have S : ∀ (A B : Matrix k k ℝ) (f : ℤ → Matrix k k ℝ), Summable f →
      Summable fun j => A * f j * B := fun A B f hf => (hf.mul_left A).mul_right B
  rw [Summable.tsum_add ((S _ _ _ hΓ).add (S _ _ _ hs1) |>.add (S _ _ _ hs2)) (S _ _ _ hΓ),
    Summable.tsum_add ((S _ _ _ hΓ).add (S _ _ _ hs1)) (S _ _ _ hs2),
    Summable.tsum_add (S _ _ _ hΓ) (S _ _ _ hs1), L _ _ _ hΓ, L _ _ _ hs1, L _ _ _ hs2,
    L _ _ _ hΓ, t1, t2, Matrix.transpose_add]
  noncomm_ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Review Question 6.5.5** (p. 406): for `y_t = ε_t − ε_{t−1}` with white noise
`ε`, `γ₀ = 2σ²`, `γ₁ = −σ²`, `γ_j = 0` for `j ≥ 2`, so the long-run variance
`γ₀ + 2Σ_{j≥1}γ_j` is zero. -/
theorem review_6_5_5 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) :
    let y : ℤ → Ω → ℝ := fun t ω => 0 + ∑ k ∈ Finset.range (1 + 1),
      (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) k * ε (t - k) ω
    cov[y 0, y 0; P] = 2 * autocov P ε 0 ∧ cov[y 1, y 0; P] = -autocov P ε 0 ∧
      (∀ j : ℕ, 2 ≤ j → cov[y j, y 0; P] = 0) ∧
      cov[y 0, y 0; P] + 2 * cov[y 1, y 0; P] = 0 := by
  intro y
  have hθ : ∀ (j : ℕ), cov[y (0 + j), y 0; P] =
      if j ≤ 1 then autocov P ε 0 * ∑ k ∈ Finset.range (1 - j + 1),
        (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) (j + k) *
          (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) k else 0 :=
    fun j => eq_6_1_2 hwn 0 (fun k : ℕ => if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) 1 0 j
  have h0 : cov[y 0, y 0; P] = 2 * autocov P ε 0 := by
    have h := hθ 0
    simp [Finset.sum_range_succ] at h
    linarith
  have h1 : cov[y 1, y 0; P] = -autocov P ε 0 := by
    have h := hθ 1
    simp at h
    linarith
  refine ⟨h0, h1, fun j hj => ?_, by rw [h0, h1]; ring⟩
  have := hθ j
  simp only [zero_add] at this
  rw [this]
  exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-! ### §6.6 -/

variable {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [Fintype l] [DecidableEq l] in
/-- Hayashi, **Review Question 6.6.1** (p. 412): when `x_t = z_t` (`K = L`, `S_xz = S_xx`
nonsingular), the GMM estimator with any nonsingular weighting matrix, in particular the
efficient one, is `S_xx⁻¹s_xy`, the OLS estimator. -/
theorem review_6_6_1 (A W : Matrix k k ℝ) (b : EuclideanSpace ℝ k) (hA : A.det ≠ 0)
    (hW : W.det ≠ 0) : gmmCoef A W b = mulVecE A⁻¹ b := by
  have hAu := isUnit_iff_ne_zero.2 hA
  have hWu := isUnit_iff_ne_zero.2 hW
  have hAt : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have e : (Aᵀ * W * A)⁻¹ * Aᵀ * W = A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Aᵀ)⁻¹ Aᵀ W, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hWu, Matrix.mul_one]
  rw [gmmCoef, e]

/-- The matrix `[[1, 1/2], [1/2, 1]]` used in Review Questions 6.6.2 and 6.7.3. -/
noncomputable def rqS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

/-- The column `(1, 0)'`. -/
def rqA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- The inverse of `[[1, 1/2], [1/2, 1]]`. -/
theorem rq_inv_two : rqS⁻¹ = !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rqS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `(1, 0)S⁻¹(1, 0)' = 4/3`. -/
theorem rq_quad : rqAᵀ * rqS⁻¹ * rqA = (4 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [rq_inv_two]
  ext i j
  fin_cases i
  fin_cases j
  simp [rqA, Matrix.mul_apply, Fin.sum_univ_two]

/-- Hayashi, **Review Question 6.6.2** (p. 412): the GMM estimator that presumes no serial
correlation uses `Ŵ →p Γ₀⁻¹` instead of `S⁻¹`; it remains consistent and asymptotically normal
(`prop_3_1_a`, `gmms_normal_of_clt`), but it is not efficient in general: with
`Σ_xz = (1, 0)'`, `Γ₀ = I` and `S = [[1, 1/2], [1/2, 1]]`, its asymptotic variance is `1`
while the efficient bound `(Σ_xz'S⁻¹Σ_xz)⁻¹` is `3/4`. -/
theorem review_6_6_2 :
    sandwich rqA 1 rqS 0 0 = 1 ∧
      ((Matrix.transpose rqA * rqS⁻¹ * rqA)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 3 / 4 := by
  have hA : rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * rqA = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [rqA, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [sandwich, hA, inv_one]
    simp [rqA, rqS, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [rq_quad, homo_inv_smul (by norm_num), inv_one]
    simp

/-! ### §6.7 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Review Question 6.7.1** (p. 417): (6.7.5) for `n = 3`, `q = 1`:
`X'Ω̂X/3 = Γ̂₀ + Γ̂₁ + Γ̂₁'`. -/
theorem review_6_7_1 (x : ℕ → k → ℝ) (ω : ℕ → ℝ) :
    (3 : ℝ)⁻¹ • ((hgmmData x 3)ᵀ * omegaMat 3 (fun j => if j ≤ 1 then ω j else 0) *
      hgmmData x 3) = homGammaHat x 3 ω 0 + (homGammaHat x 3 ω 1 + (homGammaHat x 3 ω 1)ᵀ) := by
  have h := eq_6_7_7 x (n := 3) (q := 1) (by norm_num) ω
  simp only [Finset.Icc_self, Finset.sum_singleton] at h
  exact_mod_cast h

/-- Hayashi, **Review Question 6.7.2** (p. 417): Sargan's statistic generalised to serially
correlated errors: `J = n ĝ'Ŝ⁻¹ĝ` with `ĝ = X'ε̂/n` and `Ŝ = X'Ω̂X/n` equals
`ε̂'X(X'Ω̂X)⁻¹X'ε̂`. -/
theorem review_6_7_2 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) :
    (n : ℝ) * (((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)) ⬝ᵥ (((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹ *ᵥ
      ((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)))) = (Xᵀ *ᵥ e) ⬝ᵥ ((Xᵀ * Ωh * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [homo_inv_smul (inv_ne_zero hn'), inv_inv]
  have h1 : ((n : ℝ) • (Xᵀ * Ωh * X)⁻¹) *ᵥ ((n : ℝ)⁻¹ • (Xᵀ *ᵥ e)) =
      (Xᵀ * Ωh * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [h1, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]

/-- Hayashi, **Review Question 6.7.3** (p. 417): when `z_t` is a strict subset of `x_t`,
(6.7.9) need not reduce to `(Z'Z)⁻¹Z'y`: with `n = 2`, `X = I`, `Z = (1, 0)'`,
`Ω̂ = [[1, 1/2], [1/2, 1]]` and `y = (0, 1)'`, (6.7.9) is `−1/2` while OLS is `0`. -/
theorem review_6_7_3 :
    ((rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqS *
      (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqA)⁻¹ *ᵥ
      ((rqAᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * rqS *
        (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ ![0, 1])) 0 =
      -1 / 2 ∧ ((rqAᵀ * rqA)⁻¹ *ᵥ (rqAᵀ *ᵥ ![0, 1])) 0 = 0 := by
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  rw [rq_quad, homo_inv_smul (by norm_num), inv_one, rq_inv_two]
  constructor
  · simp [rqA, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [rqA, Matrix.mulVec, dotProduct]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Review Question 6.7.4** (p. 417): without conditional homoskedasticity, take
`Ω̂_{ts} = κ_{|t−s|}ε̂_tε̂_s` (`κ_j = 1 − j/q(n)` below `q(n)` and `0` beyond for the Bartlett
kernel); then `X'Ω̂X = κ₀Σ_tε̂_t²x_tx_t' +
Σ_{j≥1}κ_jΣ_{t≥j}ε̂_tε̂_{t−j}(x_tx_{t−j}' + x_{t−j}x_t')`,
i.e. `X'Ω̂X/n` is the kernel estimator (6.6.5) with `Γ̂_j = (1/n)Σε̂_tε̂_{t−j}x_tx_{t−j}'`. -/
theorem review_6_7_4 (x : ℕ → k → ℝ) (n : ℕ) (κ e : ℕ → ℝ) (a b : k) :
    ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n =>
        κ ((t : ℕ) - s + (s - t)) * e t * e s) * hgmmData x n) a b =
      κ 0 * ∑ t ∈ Finset.range n, e t * e t * (x t a * x t b) +
        ∑ j ∈ Finset.Ico 1 n, κ j * ∑ t ∈ Finset.Ico j n,
          e t * e (t - j) * (x t a * x (t - j) b + x (t - j) a * x t b) := by
  rw [hgmm_data_lag x n (fun t s => κ (t - s + (s - t)) * e t * e s) a b]
  simp only [Nat.sub_self, add_zero, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t ht => ?_
    have hjt : j ≤ t := (Finset.mem_Ico.1 ht).1
    have e1 : t - (t - j) + (t - j - t) = j := by omega
    have e2 : t - j - t + (t - (t - j)) = j := by omega
    rw [e1, e2]
    ring

/-- Hayashi, **Review Question 6.7.5** (p. 418), the OLS part: with AR(1) errors
(`ω_j = σ_η²φ^j/(1 − φ²)`), `Cov(z_t, z_{t−j}) = σ_z²ρ_j` and (6.7.3), `Γ_j = ω_jσ_z²ρ_j`, so
`Avar(β̂_OLS) = (Γ₀ + 2Σ_{j≥1}Γ_j)/σ_z⁴ = (σ_η²/σ_z²)(1 + 2Σ_{j≥1}φ^jρ_j)/(1 − φ²)`. -/
theorem review_6_7_5_ols {φ s2η s2z : ℝ} (hφ : φ ^ 2 ≠ 1) (hz : s2z ≠ 0) (ρ : ℕ → ℝ) :
    (s2η / (1 - φ ^ 2) * s2z * 1 + 2 * ∑' j : ℕ, s2η * φ ^ (j + 1) / (1 - φ ^ 2) * (s2z *
      ρ (j + 1))) / s2z ^ 2 =
      s2η / s2z * (1 + 2 * ∑' j : ℕ, φ ^ (j + 1) * ρ (j + 1)) / (1 - φ ^ 2) := by
  have h1 : 1 - φ ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  have e : ∑' j : ℕ, s2η * φ ^ (j + 1) / (1 - φ ^ 2) * (s2z * ρ (j + 1)) =
      s2η * s2z / (1 - φ ^ 2) * ∑' j : ℕ, φ ^ (j + 1) * ρ (j + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [e]
  field_simp

/-- Hayashi, **Review Question 6.7.5** (p. 418), the GLS part: the transformed regressor
`z_t − φz_{t−1}` has variance `σ_z²(1 + φ² − 2φρ₁)`, so
`Avar(β̂_GLS) = σ_η²/Var(z_t − φz_{t−1}) = (σ_η²/σ_z²)/(1 + φ² − 2φρ₁)`. -/
theorem review_6_7_5_gls {z₀ z₁ : Ω → ℝ} (h0 : MemLp z₀ 2 P) (h1 : MemLp z₁ 2 P) {s2z ρ₁ : ℝ}
    (hv0 : Var[z₀; P] = s2z) (hv1 : Var[z₁; P] = s2z) (hc : cov[z₀, z₁; P] = s2z * ρ₁)
    (φ : ℝ) : Var[fun ω => z₀ ω - φ * z₁ ω; P] = s2z * (1 + φ ^ 2 - 2 * φ * ρ₁) := by
  rw [variance_fun_sub h0 (h1.const_mul φ), hv0, covariance_const_mul_right,
    variance_const_mul, hv1, hc]
  ring

/-- Hayashi, Review Question 6.7.5 (p. 418), the configuration: with `φ = 1/2` and serially
uncorrelated regressors (`ρ_j = 0`, `j ≥ 1`), `Avar(β̂_OLS) = (4/3)σ_η²/σ_z² >
(4/5)σ_η²/σ_z² = Avar(β̂_GLS)`. This does not contradict the efficiency of OLS among GMM
estimators using `E(z_tε_t) = 0`: GLS exploits the different orthogonality conditions
`E(z_tη_t) = E(z_{t−1}η_t) = 0`. -/
theorem review_6_7_5_config {s2η s2z : ℝ} (hη : 0 < s2η) (hz : 0 < s2z) :
    s2η / s2z * (1 + 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * 0) / (1 - (1 / 2) ^ 2) >
      s2η / s2z / (1 + (1 / 2) ^ 2 - 2 * (1 / 2) * 0) := by
  simp only [mul_zero, tsum_zero]
  have : 0 < s2η / s2z := div_pos hη hz
  norm_num
  nlinarith

/-! ### §6.8 -/

/-- The constant regressor `x_t = 1`. -/
noncomputable def rqOne (Ω : Type*) : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

omit [MeasurableSpace Ω] in
/-- Hayashi, **Review Question 6.8.1** (p. 427): in the regression of `ε_t` on a constant
(`x_t = 1`), `S_xx = 1` (`n ≥ 1`) and the OLS estimate is the sample mean `ε̄`; so
`Avar(b)^ = Ŝ`, and with `Ŝ` from (6.6.4) with `q = 4` the `t`-value `b/√(Ŝ/n)` is (6.8.7)
(`ffx_tratio_eq`). -/
theorem review_6_8_1 (e : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    sxx (rqOne Ω) n ω = 1 ∧
      olsB e (rqOne Ω) n ω 0 = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, e t ω := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hS : sxx (rqOne Ω) n ω = 1 := by
    ext a b
    rw [setup_sxx_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [rqOne]
    field_simp
  refine ⟨hS, ?_⟩
  rw [olsB, hS, inv_one]
  simp [mulVecE, sxy, sampleMean, rqOne]

/-- Hayashi, **Review Question 6.8.2** (p. 427), random-walk case: if `f_t = s_t`, the regressors
of (6.8.9) are `(1, 0)'`, whose second-moment matrix `[[1, 0], [0, 0]]` is singular: the
identification condition fails. -/
theorem review_6_8_2_rw : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  simp [Matrix.det_fin_two]

omit [MeasurableSpace Ω] in
/-- Hayashi, **Review Question 6.8.2** (p. 427), AR(1) case: if `s_t = c + φs_{t−1} + η_t` and
`E(η_{t+1} | I_t) = E(η_{t+2} | I_t) = 0` with `s_t` known at `t`, then
`s_{t+2} = (1 + φ)c + φ²s_t + (η_{t+2} + φη_{t+1})` and the efficient forecast is
`f_t = E(s_{t+2} | I_t) = (1 + φ)c + φ²s_t`, with forecast error `η_{t+2} + φη_{t+1}`. -/
theorem review_6_8_2_ar1 {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {s η : ℤ → Ω → ℝ} {c φ : ℝ}
    (hs : ∀ t ω, s t ω = c + φ * s (t - 1) ω + η t ω) (t : ℤ)
    (hst : StronglyMeasurable[ℱ] (s t)) (hsi : Integrable (s t) Q)
    (h1 : Integrable (η (t + 1)) Q) (h2 : Integrable (η (t + 2)) Q)
    (he1 : Q[η (t + 1) | ℱ] =ᵐ[Q] 0) (he2 : Q[η (t + 2) | ℱ] =ᵐ[Q] 0) :
    (∀ ω, s (t + 2) ω = (1 + φ) * c + φ ^ 2 * s t ω + (η (t + 2) ω + φ * η (t + 1) ω)) ∧
      Q[s (t + 2) | ℱ] =ᵐ[Q] fun ω => (1 + φ) * c + φ ^ 2 * s t ω := by
  have hid : ∀ ω, s (t + 2) ω = (1 + φ) * c + φ ^ 2 * s t ω + (η (t + 2) ω + φ * η (t + 1) ω) :=
    fun ω => by
      rw [hs (t + 2), show t + 2 - 1 = t + 1 by ring, hs (t + 1), show t + 1 - 1 = t by ring]
      ring
  refine ⟨hid, ?_⟩
  have e : s (t + 2) = (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) +
      (η (t + 2) + φ • η (t + 1)) := by
    funext ω
    rw [hid ω]
    simp
  rw [e]
  have hA : Integrable (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) Q :=
    (integrable_const _).add (hsi.const_mul _)
  have hAm : StronglyMeasurable[ℱ] (fun ω => (1 + φ) * c + φ ^ 2 * s t ω) :=
    stronglyMeasurable_const.add (hst.const_mul _)
  refine (condExp_add hA (h2.add (h1.smul φ)) ℱ).trans ?_
  rw [condExp_of_stronglyMeasurable hℱ hAm hA]
  have hB : Q[η (t + 2) + φ • η (t + 1) | ℱ] =ᵐ[Q] 0 := by
    refine (condExp_add h2 (h1.smul φ) ℱ).trans ?_
    filter_upwards [condExp_smul φ (η (t + 1)) ℱ, he1, he2] with ω e0 e1 e2
    simp [e0, e1, e2]
  filter_upwards [hB] with ω hω
  simp [hω]

end Hayashi.SerialCorrelation
