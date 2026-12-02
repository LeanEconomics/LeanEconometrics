/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.TwoSLS
import EMFErgodicStationary.NeweyWest
import HAYSerialCorrelation.PraisWinsten

/-!
# Estimation under conditional homoskedasticity with serial correlation

Hayashi, *Econometrics* (2000), §6.7, pp. 413–416.

* (6.7.3) (`eq_6_7_3`): under conditional homoskedasticity (6.7.2),
  `E(ε_tε_{t−j} | x_t, x_{t−j}) = ω_j`, the autocovariances of `g_t = x_tε_t` factor as
  `Γ_j = ω_jE(x_tx_{t−j}')` (Law of Total Expectations).
* The data-matrix representation (6.7.5)–(6.7.6): for any weights `W_{ts}`,
  `X'WX = Σ_t W_{tt}x_tx_t' + Σ_{j≥1}Σ_{t≥j}(W_{t,t−j}x_tx_{t−j}' + W_{t−j,t}x_{t−j}x_t')`
  (`hgmm_data_lag`, by F5's regrouping `nw_double_sum_lag`). With the Toeplitz `Ω̂ = (ω̂_{|t−s|})`
  (`omegaMat`) of (6.7.7) or (6.7.8), `Ŝ = X'Ω̂X/n` is the truncated estimator (6.6.4) with the
  homoskedastic `Γ̂_j` of (6.7.4) (`homGammaHat`; `eq_6_7_7`), resp. the Bartlett estimator
  (`eq_6_7_8`).
* (6.7.9)–(6.7.10): the efficient GMM estimator with `Ŝ = X'Ω̂X/n` is
  `[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹Z'X(X'Ω̂X)⁻¹X'y` (`eq_6_7_9`), and its estimated asymptotic variance is
  `n[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹` (`eq_6_7_10`). With `x_t = z_t`, the estimator is OLS and the variance is
  `n(Z'Z)⁻¹(Z'Ω̂Z)(Z'Z)⁻¹` (`eq_6_7_11`).
* GLS (6.7.12), p. 416: for the transformed model `Cy = CZδ + Cε`,
  `E(z̃_tε̃_t) = Σ_s c²_{ts}E(z_sε_s) + Σ_{s≠v}c_{ts}c_{tv}E(z_sε_v)` (`eq_6_7_12`); the
  orthogonality conditions `E(z_tε_t) = 0` kill only the first sum, and the second need not
  vanish (`hgmm_gls_inconsistent`: a model with `E(z_tε_t) = 0` for all `t` and
  `E(z̃₂ε̃₂) = −φ ≠ 0` under the AR(1) transformation).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### (6.7.3) -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **(6.7.3)**, p. 413: under the conditional homoskedasticity (6.7.2),
`E(ε_tε_s | x_t, x_s) = ω`, the cross moment of `g_t = x_tε_t` and `g_s = x_sε_s` factors:
`E(ε_tε_s x_{ta}x_{sb}) = ω E(x_{ta}x_{sb})`, i.e. `Γ_j = ω_jE(x_tx_{t−j}')`. -/
theorem eq_6_7_3 [Finite k] {P : Measure Ω} [IsProbabilityMeasure P]
    {xt xs : Ω → EuclideanSpace ℝ k}
    {et es : Ω → ℝ} {ω : ℝ} (hxt : Measurable xt) (hxs : Measurable xs)
    (hint : Integrable (fun w => et w * es w) P) (a b : k)
    (hprod : Integrable (fun w => (xt w a * xs w b) * (et w * es w)) P)
    (hcond : P[fun w => et w * es w | MeasurableSpace.comap (fun w => (xt w, xs w)) inferInstance]
      =ᵐ[P] fun _ => ω) :
    ∫ w, (xt w a * xs w b) * (et w * es w) ∂P = ω * ∫ w, xt w a * xs w b ∂P := by
  set m := MeasurableSpace.comap (fun w => (xt w, xs w)) inferInstance
  have hm : m ≤ mΩ := (hxt.prodMk hxs).comap_le
  have hxm : StronglyMeasurable[m] fun w => xt w a * xs w b := by
    have h1 : Measurable[m] fun w => (xt w, xs w) := comap_measurable _
    have h2 : Measurable fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k => p.1 a * p.2 b :=
      ((covstat_measurable_coord a).comp measurable_fst).mul
        ((covstat_measurable_coord b).comp measurable_snd)
    exact (h2.comp h1).stronglyMeasurable
  have h1 : P[fun w => (xt w a * xs w b) * (et w * es w) | m] =ᵐ[P]
      fun w => (xt w a * xs w b) * P[fun w => et w * es w | m] w :=
    condExp_mul_of_stronglyMeasurable_left (m := m) hxm hprod hint
  rw [← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcond] with w hw
  simp only [hw]
  ring

/-! ### The data-matrix representation (6.7.5)–(6.7.8) -/

/-- Hayashi, (6.7.5): the `n × K` data matrix `X` with rows `x_t'` (`t = 0, …, n − 1`). -/
def hgmmData (x : ℕ → k → ℝ) (n : ℕ) : Matrix (Fin n) k ℝ := Matrix.of fun t a => x t a

/-- Hayashi, (6.7.6): the Toeplitz matrix `Ω̂ = (ω̂_{|t−s|})`. -/
def omegaMat (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun t s => w ((t : ℕ) - s + (s - t))

/-- The sample cross moment `Σ_{t=j}^{n−1} x_tx_{t−j}'`. -/
def hgmmCross (x : ℕ → k → ℝ) (n j : ℕ) : Matrix k k ℝ :=
  ∑ t ∈ Finset.Ico j n, Matrix.vecMulVec (x t) (x (t - j))

/-- Hayashi, **(6.7.4)**, p. 414: the homoskedastic estimate
`Γ̂_j = ((1/n)Σ_{t>j} ε̂_tε̂_{t−j})((1/n)Σ_{t>j} x_tx_{t−j}')`, here `ω̂_j · (1/n)Σ x_tx_{t−j}'`
for a given `ω̂_j`. -/
noncomputable def homGammaHat (x : ℕ → k → ℝ) (n : ℕ) (ω : ℕ → ℝ) (j : ℕ) : Matrix k k ℝ :=
  ω j • ((n : ℝ)⁻¹ • hgmmCross x n j)

/-- Hayashi, p. 414: `ω̂_j = (1/n)Σ_{t=j}^{n−1} ε̂_tε̂_{t−j}`. -/
noncomputable def omegaHat (e : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, e t * e (t - j)

omit [Fintype k] [DecidableEq k] in
/-- The quadratic form of the data matrix regrouped by lags, for any weights `W`:
`X'WX = Σ_t W_{tt}x_tx_t' + Σ_{j≥1}Σ_{t≥j}(W_{t,t−j}x_tx_{t−j}' + W_{t−j,t}x_{t−j}x_t')`. -/
theorem hgmm_data_lag (x : ℕ → k → ℝ) (n : ℕ) (W : ℕ → ℕ → ℝ) (a b : k) :
    ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n => W t s) * hgmmData x n) a b =
      ∑ t ∈ Finset.range n, W t t * (x t a * x t b) +
        ∑ j ∈ Finset.Ico 1 n, ∑ t ∈ Finset.Ico j n,
          (W t (t - j) * (x t a * x (t - j) b) + W (t - j) t * (x (t - j) a * x t b)) := by
  have h := nw_double_sum_lag (fun t s => W t s * (x t a * x s b)) n
  have e : ((hgmmData x n)ᵀ * Matrix.of (fun t s : Fin n => W t s) * hgmmData x n) a b =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, W t s * (x t a * x s b) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hgmmData, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ s ∈ Finset.range n, W t s * (x t a * x s b)) n]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun s => W t s * (x t a * x s b)) n]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, h]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (6.7.5)–(6.7.6), p. 414: for the Toeplitz `Ω̂ = (w_{|t−s|})`,
`X'Ω̂X = w₀Σ_t x_tx_t' + Σ_{j=1}^{n−1} w_j(A_j + A_j')` with `A_j = Σ_{t≥j} x_tx_{t−j}'`. -/
theorem eq_6_7_5 (x : ℕ → k → ℝ) (n : ℕ) (w : ℕ → ℝ) :
    (hgmmData x n)ᵀ * omegaMat n w * hgmmData x n =
      w 0 • hgmmCross x n 0 + ∑ j ∈ Finset.Ico 1 n,
        w j • (hgmmCross x n j + (hgmmCross x n j)ᵀ) := by
  ext a b
  have h := hgmm_data_lag x n (fun t s => w (t - s + (s - t))) a b
  have hO : omegaMat n w = Matrix.of (fun t s : Fin n => w ((t : ℕ) - s + (s - t))) := rfl
  rw [hO, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hgmmCross,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.range_eq_Ico, Nat.sub_zero,
    Nat.sub_self, add_zero]
  congr 1
  · rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hjt : j ≤ t := (Finset.mem_Ico.1 ht).1
    have e1 : t - (t - j) + (t - j - t) = j := by omega
    have e2 : t - j - t + (t - (t - j)) = j := by omega
    rw [e1, e2]
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **(6.7.7)**, p. 414: with `ω̂_j` for `j ≤ q` and `0` for `j > q` (`q < n`),
`X'Ω̂X/n = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`, the truncated estimator (6.6.4) with the homoskedastic
`Γ̂_j` of (6.7.4). -/
theorem eq_6_7_7 (x : ℕ → k → ℝ) {n q : ℕ} (hq : q < n) (ω : ℕ → ℝ) :
    (n : ℝ)⁻¹ • ((hgmmData x n)ᵀ * omegaMat n (fun j => if j ≤ q then ω j else 0) *
      hgmmData x n) =
      homGammaHat x n ω 0 + ∑ j ∈ Finset.Icc 1 q,
        (homGammaHat x n ω j + (homGammaHat x n ω j)ᵀ) := by
  rw [eq_6_7_5]
  have hsplit : Finset.Ico 1 n = Finset.Icc 1 q ∪ Finset.Ico (q + 1) n := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Ico (q + 1) n) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hz : ∑ j ∈ Finset.Ico (q + 1) n, (if j ≤ q then ω j else 0) •
      (hgmmCross x n j + (hgmmCross x n j)ᵀ) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have : ¬ j ≤ q := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [this]
  rw [hz, add_zero, smul_add, Finset.smul_sum]
  simp only [homGammaHat, Nat.zero_le, ↓reduceIte, Matrix.transpose_smul, smul_add]
  congr 1
  · rw [smul_comm]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ q := (Finset.mem_Icc.1 hj).2
    simp only [this, ↓reduceIte, smul_comm ((n : ℝ)⁻¹) (ω j)]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **(6.7.8)**, p. 414: with the Bartlett weights `ω̂_j(1 − j/q)` for `j ≤ q − 1`
and `0` beyond (`q ≤ n`), `X'Ω̂X/n = Γ̂₀ + Σ_{j=1}^{q−1}(1 − j/q)(Γ̂_j + Γ̂_j')`, the Bartlett
kernel estimator (6.6.5) with (6.6.7). -/
theorem eq_6_7_8 (x : ℕ → k → ℝ) {n q : ℕ} (hq : q ≤ n) (hq1 : 1 ≤ q) (ω : ℕ → ℝ) :
    (n : ℝ)⁻¹ • ((hgmmData x n)ᵀ *
      omegaMat n (fun j => if j + 1 ≤ q then (1 - (j : ℝ) / q) * ω j else 0) * hgmmData x n) =
      homGammaHat x n ω 0 + ∑ j ∈ Finset.Icc 1 (q - 1),
        (1 - (j : ℝ) / q) • (homGammaHat x n ω j + (homGammaHat x n ω j)ᵀ) := by
  have h := eq_6_7_7 x (n := n) (q := q - 1) (by omega)
    (fun j => (1 - (j : ℝ) / q) * ω j)
  have hw : (fun j => if j ≤ q - 1 then (1 - (j : ℝ) / q) * ω j else 0) =
      fun j => if j + 1 ≤ q then (1 - (j : ℝ) / q) * ω j else 0 := by
    funext j
    congr 1
    exact propext (by omega)
  rw [hw] at h
  rw [h]
  simp only [homGammaHat, Nat.cast_zero, zero_div, sub_zero, one_mul, Matrix.transpose_smul,
    smul_add, smul_smul, mul_assoc]

/-! ### Efficient GMM in data-matrix form (6.7.9)–(6.7.11) -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.9)**, p. 415: with `Ŝ = X'Ω̂X/n` (6.7.5), the efficient GMM estimator
`δ̂(Ŝ⁻¹)` computed from `S_xz = X'Z/n`, `s_xy = X'y/n` is
`[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹Z'X(X'Ω̂X)⁻¹X'y` (generalising (3.8.3′)). -/
theorem eq_6_7_9 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (Xᵀ * Z)) ((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (Xᵀ *ᵥ y))).ofLp =
      (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z)⁻¹ *ᵥ ((Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ) *ᵥ y) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [homo_inv_smul hn', tsls_gmmCoef_scale _ _ _ hn' (inv_ne_zero hn'), tsls_gmmCoef_gls]
  simp only [glsCoef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.10)**, p. 415: the estimated asymptotic variance of the efficient GMM
estimator, `[S_xz'Ŝ⁻¹S_xz]⁻¹` with `S_xz = X'Z/n` and `Ŝ = X'Ω̂X/n`, is
`n·[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹`. -/
theorem eq_6_7_10 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (Ωh : Matrix (Fin n) (Fin n) ℝ) :
    (((n : ℝ)⁻¹ • (Xᵀ * Z))ᵀ * ((n : ℝ)⁻¹ • (Xᵀ * Ωh * X))⁻¹ * ((n : ℝ)⁻¹ • (Xᵀ * Z)))⁻¹ =
      (n : ℝ) • (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z)⁻¹ := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [homo_inv_smul hn']
  have e : ((n : ℝ)⁻¹ • (Xᵀ * Z))ᵀ * ((n : ℝ)⁻¹⁻¹ • (Xᵀ * Ωh * X)⁻¹) *
      ((n : ℝ)⁻¹ • (Xᵀ * Z)) = (n : ℝ)⁻¹ • (Zᵀ * X * (Xᵀ * Ωh * X)⁻¹ * Xᵀ * Z) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 1
    field_simp
  rw [e, homo_inv_smul hn', inv_inv]

omit [DecidableEq m] in
/-- Hayashi, **(6.7.11)**, p. 415: when `x_t = z_t` (`X = Z`, `Z'Z` and `Z'Ω̂Z` nonsingular),
the efficient GMM estimator (6.7.9) is OLS, `(Z'Z)⁻¹Z'y`, and the matrix in (6.7.10) is
`(Z'Z)⁻¹(Z'Ω̂Z)(Z'Z)⁻¹`. -/
theorem eq_6_7_11 (Z : Matrix m l ℝ) (Ωh : Matrix m m ℝ) (y : m → ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (hΩ : (Zᵀ * Ωh * Z).det ≠ 0) :
    (Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ * Z)⁻¹ *ᵥ ((Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ) *ᵥ y) =
      (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) ∧
    (Zᵀ * Z * (Zᵀ * Ωh * Z)⁻¹ * Zᵀ * Z)⁻¹ = (Zᵀ * Z)⁻¹ * (Zᵀ * Ωh * Z) * (Zᵀ * Z)⁻¹ := by
  have hA := isUnit_iff_ne_zero.2 hZ
  have hB := isUnit_iff_ne_zero.2 hΩ
  set B := Zᵀ * Ωh * Z with hBdef
  set A := Zᵀ * Z with hAdef
  have e : A * B⁻¹ * Zᵀ * Z = A * B⁻¹ * A := by
    rw [hAdef]
    simp only [Matrix.mul_assoc]
  have hinv : (A * B⁻¹ * Zᵀ * Z)⁻¹ = A⁻¹ * B * A⁻¹ := by
    rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hB]
    exact (Matrix.mul_assoc _ _ _).symm
  refine ⟨?_, hinv⟩
  rw [hinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul,
    ← Matrix.mul_assoc B B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]

/-! ### GLS is not a GMM estimator (6.7.12) -/

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **(6.7.12)**, p. 416: for the `t`-th transformed observation
`z̃_t = Σ_s c_{ts}z_s`, `ε̃_t = Σ_v c_{tv}ε_v`,
`E(z̃_tε̃_t) = (a) + (b)`, `(a) = Σ_s c²_{ts}E(z_sε_s)`, `(b) = Σ_{s≠v} c_{ts}c_{tv}E(z_sε_v)`
(one coordinate of `z_t`). -/
theorem eq_6_7_12 {P : Measure Ω} (z ε : m → Ω → ℝ) (c : m → ℝ)
    (hint : ∀ s v, Integrable (fun ω => z s ω * ε v ω) P) :
    ∫ ω, (∑ s, c s * z s ω) * (∑ v, c v * ε v ω) ∂P =
      ∑ s, c s ^ 2 * ∫ ω, z s ω * ε s ω ∂P +
        ∑ s, ∑ v ∈ Finset.univ.erase s, c s * c v * ∫ ω, z s ω * ε v ω ∂P := by
  have e : ∀ ω, (∑ s, c s * z s ω) * (∑ v, c v * ε v ω) =
      ∑ s, ∑ v, c s * c v * (z s ω * ε v ω) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun v _ => (hint s v).const_mul _]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun v _ => (hint s v).const_mul _]
  simp only [integral_const_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  ring

/-- Hayashi, p. 416: GLS need not be consistent when the regressors are merely predetermined.
A model with `E(z_tε_t) = 0` for `t = 1, 2` (orthogonality) but `E(z₂ε₁) = 1`: after the AR(1)
transformation (6.7.13) with `φ ≠ 0`, the second transformed observation has
`E(z̃₂ε̃₂) = −φ ≠ 0` (term (b) of (6.7.12)), so the GLS orthogonality condition fails. -/
theorem hgmm_gls_inconsistent {φ : ℝ} (hφ : φ ≠ 0) :
    let z : Fin 2 → Unit → ℝ := ![fun _ => 0, fun _ => 1]
    let ε : Fin 2 → Unit → ℝ := ![fun _ => 1, fun _ => 0]
    (∀ s, ∫ ω, z s ω * ε s ω ∂(Measure.dirac ()) = 0) ∧
      ∫ ω, (∑ s, prwC 2 φ 1 s * z s ω) * (∑ v, prwC 2 φ 1 v * ε v ω) ∂(Measure.dirac ()) =
        -φ ∧ -φ ≠ 0 := by
  intro z ε
  refine ⟨fun s => ?_, ?_, neg_ne_zero.2 hφ⟩
  · fin_cases s <;> simp [z, ε]
  · simp [z, ε, Fin.sum_univ_two, prwC]

end Hayashi.SerialCorrelation
