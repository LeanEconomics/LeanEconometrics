/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Estimators
import Mathlib.Probability.Moments.Covariance
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite-sample moments, leave-one-out errors and variance estimators

Hansen, *Econometrics* (2022), §19.6 (19.3), §19.7 (19.4), §§19.11–19.12, §§19.15–19.16,
pp. 676–691. Conditioning on the regressors is modelled by fixing `X : Fin n → ℝ` (so the
kernel weights and `mᵢ = m(Xᵢ)` are constants) and letting the errors `eᵢ` be random with
`E[eᵢ] = 0`, `var[eᵢ] = σ²(Xᵢ)` and `cov[eᵢ, eⱼ] = 0` for `i ≠ j` (what independent sampling
gives conditionally on `X`), and `Yᵢ = mᵢ + eᵢ`.

* (19.3) `eq_19_3`: `E[m̂_nw(x) | X] = Σ K((Xᵢ − x)/h)m(Xᵢ)/Σ K((Xᵢ − x)/h)`.
* (19.4) `eq_19_4`: `var[m̂_nw(x) | X] = Σ K((Xᵢ − x)/h)²σ²(Xᵢ)/(Σ K((Xᵢ − x)/h))²`.
* p. 690: `β̂(x) = (Z'KZ)⁻¹Z'KY` has conditional mean `(Z'KZ)⁻¹Z'Km` and covariance
  `V_β̂ = (Z'KZ)⁻¹(Z'KDKZ)(Z'KZ)⁻¹` (`wls_cond_mean`, `wls_cond_cov`, `wls_sandwich`); the
  White-type estimator (19.18) is positive semidefinite (`eq_19_18_posSemidef`).
* §19.11: the leave-one-out NW estimator `m̃₋ᵢ` (`nwLoo`) does not depend on `Yᵢ`
  (`nwLoo_indep_obs`); `ẽᵢ = eᵢ + m(Xᵢ) − m̃₋ᵢ(Xᵢ)` (`looErr_decomp`); (19.11) the CV
  criterion `cvCrit`.
* (19.17) the NW conditional-variance estimator `sigma2Hat ≥ 0` (`sigma2Hat_nonneg`) and
  (19.19) the kernel density estimator `fHat ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- The NW estimator is a weighted average: `m̂(x) = Σ (Kᵢ/ΣKⱼ) Yᵢ`. -/
theorem nw_eq_sum (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) :
    nw K X Y x h = ∑ i, K ((X i - x) / h) / (∑ j, K ((X j - x) / h)) * Y i := by
  rw [nw, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of a linear estimator `Σ aᵢ(mᵢ + eᵢ)` with `E[eᵢ] = 0` is `Σ aᵢmᵢ`. -/
theorem fs_mean_linear {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (m a : Fin n → ℝ) :
    ∫ ω, ∑ i, a i * (m i + e i ω) ∂P = ∑ i, a i * m i := by
  have hi : ∀ i, Integrable (fun ω => a i * (m i + e i ω)) P := fun i =>
    ((integrable_const _).add (hint i)).const_mul _
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hint i), integral_const, h0 i]
  simp

/-- The covariance of two linear estimators with uncorrelated errors:
`cov[Σ aᵢYᵢ, Σ bᵢYᵢ] = Σ aᵢbᵢ var[eᵢ]`. -/
theorem fs_cov_linear {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P)
    (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0) (m a b : Fin n → ℝ) :
    cov[fun ω => ∑ i, a i * (m i + e i ω), fun ω => ∑ i, b i * (m i + e i ω); P] =
      ∑ i, a i * b i * Var[e i; P] := by
  have hX : ∀ (c : Fin n → ℝ) i, MemLp (fun ω => c i * (m i + e i ω)) 2 P := fun c i =>
    ((memLp_const (m i)).add (he i)).const_mul (c i)
  rw [covariance_fun_sum_fun_sum (X := fun i ω => a i * (m i + e i ω))
    (Y := fun i ω => b i * (m i + e i ω)) (hX a) (hX b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcov : ∀ j, cov[fun ω => a i * (m i + e i ω), fun ω => b j * (m j + e j ω); P] =
      a i * b j * cov[e i, e j; P] := fun j => by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_add_left ((he i).integrable one_le_two),
      covariance_const_add_right ((he j).integrable one_le_two)]
    ring
  simp only [hcov]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hunc i j (Ne.symm hj), mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), covariance_self (he i).aemeasurable]

/-- Hansen, (19.3), p. 676: conditionally on `X`, `E[m̂_nw(x)] = Σ Kᵢ m(Xᵢ)/Σ Kᵢ`. -/
theorem eq_19_3 (K : ℝ → ℝ) (X : Fin n → ℝ) (x h : ℝ) (m : Fin n → ℝ) {e : Fin n → Ω → ℝ}
    (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, nw K X (fun i => m i + e i ω) x h ∂P = nw K X m x h := by
  simp only [nw_eq_sum K X _ x h]
  exact fs_mean_linear hint h0 m _

/-- Hansen, (19.4), p. 679: conditionally on `X`, with `var[eᵢ] = σ²(Xᵢ)` and uncorrelated
errors, `var[m̂_nw(x)] = Σ Kᵢ²σ²(Xᵢ)/(Σ Kᵢ)²`. -/
theorem eq_19_4 (K : ℝ → ℝ) (X : Fin n → ℝ) (x h : ℝ) (m σ2 : Fin n → ℝ) {e : Fin n → Ω → ℝ}
    (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) :
    Var[fun ω => nw K X (fun i => m i + e i ω) x h; P] =
      (∑ i, K ((X i - x) / h) ^ 2 * σ2 i) / (∑ i, K ((X i - x) / h)) ^ 2 := by
  simp only [nw_eq_sum K X _ x h]
  have hmeas : AEMeasurable (fun ω => ∑ i, K ((X i - x) / h) / (∑ j, K ((X j - x) / h)) *
      (m i + e i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (((memLp_const (m i)).add (he i)).const_mul _).aemeasurable
  rw [← covariance_self hmeas, fs_cov_linear he hunc, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hvar i]; ring

/-! ### Local polynomial estimators: conditional mean and covariance (p. 690) -/

/-- The matrix `A = (Z'WZ)⁻¹Z'W` with `β̂ = AY`. -/
noncomputable def wlsMat {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  (Zᵀ * diagonal w * Z)⁻¹ * Zᵀ * diagonal w

/-- `β̂ = AY`. -/
theorem wlsCoef_eq_mulVec {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) :
    wlsCoef Z w Y = wlsMat Z w *ᵥ Y := by
  have e : (fun i => w i * Y i) = diagonal w *ᵥ Y := by funext i; simp [mulVec_diagonal]
  rw [wlsCoef, wlsMat, e, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, p. 690: conditionally on `X`, `E[β̂_j(x)] = ((Z'KZ)⁻¹Z'Km)_j`. -/
theorem wls_cond_mean {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w m : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0)
    (j : Fin k) :
    ∫ ω, wlsCoef Z w (fun i => m i + e i ω) j ∂P = wlsCoef Z w m j := by
  simp only [wlsCoef_eq_mulVec, mulVec, dotProduct]
  exact fs_mean_linear hint h0 m _

/-- Hansen, p. 690: conditionally on `X`, `cov[β̂_j, β̂_l] = (A D A')_{jl}` with
`D = diag{σ²(Xᵢ)}`. -/
theorem wls_cond_cov {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w m σ2 : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) (j l : Fin k) :
    cov[fun ω => wlsCoef Z w (fun i => m i + e i ω) j,
      fun ω => wlsCoef Z w (fun i => m i + e i ω) l; P] =
      (wlsMat Z w * diagonal σ2 * (wlsMat Z w)ᵀ) j l := by
  simp only [wlsCoef_eq_mulVec, mulVec, dotProduct]
  rw [fs_cov_linear he hunc]
  simp only [Matrix.mul_apply, diagonal_apply, transpose_apply, hvar, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 690: `A D A' = (Z'KZ)⁻¹(Z'KDKZ)(Z'KZ)⁻¹`. -/
theorem wls_sandwich {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w σ2 : Fin n → ℝ) :
    wlsMat Z w * diagonal σ2 * (wlsMat Z w)ᵀ =
      (Zᵀ * diagonal w * Z)⁻¹ * (Zᵀ * diagonal w * diagonal σ2 * diagonal w * Z) *
        (Zᵀ * diagonal w * Z)⁻¹ := by
  have hsym : (Zᵀ * diagonal w * Z)ᵀ = Zᵀ * diagonal w * Z := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [wlsMat, transpose_mul, transpose_mul, transpose_nonsing_inv, hsym, diagonal_transpose,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Hansen, (19.18), p. 690: the White-type covariance estimator
`(Z'KZ)⁻¹(Σ Kᵢ²ZᵢZᵢ'ẽᵢ²)(Z'KZ)⁻¹ = A diag(ẽ²) A'` is positive semidefinite. -/
theorem eq_19_18_posSemidef {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w et : Fin n → ℝ) :
    (wlsMat Z w * diagonal (fun i => et i ^ 2) * (wlsMat Z w)ᵀ).PosSemidef := by
  have hD : (diagonal (fun i => et i ^ 2)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i => sq_nonneg _
  have := hD.mul_mul_conjTranspose_same (wlsMat Z w)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-! ### Leave-one-out prediction errors and cross-validation (§§19.11–19.12) -/

/-- Hansen, p. 685: the leave-one-out NW estimator `m̃₋ᵢ(x) = Σ_{j≠i} KⱼYⱼ / Σ_{j≠i} Kⱼ`. -/
noncomputable def nwLoo (K : ℝ → ℝ) (X Y : Fin n → ℝ) (i : Fin n) (x h : ℝ) : ℝ :=
  (∑ j ∈ univ.erase i, K ((X j - x) / h) * Y j) / ∑ j ∈ univ.erase i, K ((X j - x) / h)

/-- Hansen, (19.10), p. 685: the leave-one-out prediction error `ẽᵢ = Yᵢ − m̃₋ᵢ(Xᵢ)`. -/
noncomputable def looErr (K : ℝ → ℝ) (X Y : Fin n → ℝ) (h : ℝ) (i : Fin n) : ℝ :=
  Y i - nwLoo K X Y i (X i) h

/-- Hansen, p. 685: `Ỹᵢ = m̃₋ᵢ(Xᵢ)` is not a function of `Yᵢ`. -/
theorem nwLoo_indep_obs (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (i : Fin n)
    (hY : ∀ j, j ≠ i → Y j = Y' j) (x h : ℝ) : nwLoo K X Y i x h = nwLoo K X Y' i x h := by
  unfold nwLoo
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [hY j (Finset.ne_of_mem_erase hj)]

/-- Hansen, p. 702 (proof of Theorem 19.7): with `Yⱼ = m(Xⱼ) + eⱼ`,
`ẽᵢ = eᵢ + m(Xᵢ) − m̃₋ᵢ(Xᵢ)`. -/
theorem looErr_decomp (K : ℝ → ℝ) (X : Fin n → ℝ) (m : ℝ → ℝ) (e : Fin n → ℝ) (h : ℝ)
    (i : Fin n) :
    looErr K X (fun j => m (X j) + e j) h i =
      e i + (m (X i) - nwLoo K X (fun j => m (X j) + e j) i (X i) h) := by
  unfold looErr; ring

/-- Hansen, (19.11), p. 685: the cross-validation criterion `CV(h) = n⁻¹ Σ ẽᵢ(h)²w(Xᵢ)`. -/
noncomputable def cvCrit (K : ℝ → ℝ) (X Y : Fin n → ℝ) (wt : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∑ i, looErr K X Y h i ^ 2 * wt (X i)) / n

/-- Hansen, (19.17), p. 690: the NW estimator of `σ²(x)` from the prediction errors. -/
noncomputable def sigma2Hat (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h b : ℝ) : ℝ :=
  nw K X (fun i => looErr K X Y h i ^ 2) x b

/-- Hansen, p. 690: the NW variance estimator (19.17) is nonnegative (for `K ≥ 0`). -/
theorem sigma2Hat_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (x h b : ℝ) :
    0 ≤ sigma2Hat K X Y x h b := by
  unfold sigma2Hat nw
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hK _) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => hK _)

/-- Hansen, (19.19), p. 691: the kernel density estimator `f̂(x) = (nb)⁻¹ Σ K((Xᵢ − x)/b)`. -/
noncomputable def fHat (K : ℝ → ℝ) (X : Fin n → ℝ) (x b : ℝ) : ℝ :=
  (∑ i, K ((X i - x) / b)) / (n * b)

/-- (19.19): `f̂(x) ≥ 0` for `K ≥ 0` and `b > 0`. -/
theorem fHat_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X : Fin n → ℝ) (x : ℝ) {b : ℝ}
    (hb : 0 < b) : 0 ≤ fHat K X x b :=
  div_nonneg (Finset.sum_nonneg fun i _ => hK _) (by positivity)

end Hansen.NonparametricRegression
