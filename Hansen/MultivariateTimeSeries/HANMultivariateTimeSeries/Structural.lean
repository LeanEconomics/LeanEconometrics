/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.MovingAverage
import EMFMatrixAlgebra.Decompositions

/-!
# Orthogonalised shocks and structural VARs (Hansen §§15.18–15.30, pp. 527–544)

Bruce E. Hansen, *Econometrics* (2022), §§15.18–15.30.

* §15.18 orthogonalised shocks: `Σ = BB′` gives `B⁻¹ΣB⁻¹′ = I` (`eq_15_15`); for innovations
  with `∫ e_ae_b = Σ_ab` the shocks `ε = B⁻¹e` satisfy `∫ ε_aε_b = δ_ab` (`svar_orth_shocks`,
  through the covariance rule `svar_cov_transform`). The Cholesky factor exists
  (`eq_15_16`, F1's `decomp_cholesky`) and is **unique for every `m`** (`svar_chol_unique`);
  `A = B⁻¹` is lower triangular (`eq_15_17`); square roots are not unique (`svar_sqrt_mul_orth`,
  `svar_sqrt_not_unique`).
* §15.19 `OIRF(h) = Θ_hB` (`oirf`, `svar_oirf_apply`, `svar_wold_shocks`, and the derivative
  of the projection with respect to `ε_t`, `svar_oirf_response`); the cumulative response
  `coirf` from `ℓ = 0`.
* §15.22 the forecast error decomposition: (15.18) as a variance for orthonormal shocks
  (`eq_15_18`, `svar_var_orth`), (15.20) (`eq_15_20`), `0 ≤ FE_ij(h) ≤ 1` and
  `Σ_j FE_ij(h) = 1` (`svar_fevd_nonneg`, `svar_fevd_le_one`, `svar_fevd_sum_one`,
  `svar_fev_pos`).
* §15.23 recursive identification: the last shock (impact column and the shock itself) does not
  depend on the ordering of the first `m − 1` variables (`svar_recursive_last`).
* §§15.25–15.26 SVARs: `AΣA′ = BB′` (`eq_15_23`, `svar_eq_15_23_alg`); the order-condition
  counts (`svar_order_count`) and a system satisfying the order condition that is not identified
  (`svar_order_rotation`, `svar_order_not_sufficient`); **identification of the Blanchard–Perotti
  system** by Hansen's IV argument (`svar_bp_identified`), and of Keating's system under a
  corrected condition (`svar_keating_identified`).
* §15.27 long-run restrictions: (15.25) (`eq_15_25`), existence and uniqueness of a lower
  triangular `C` (`svar_lr_exists`, `svar_lr_unique`), `B = A(1)C` (`svar_lr_B`) and
  `Σ_{h≥0} SIRF(h) = C` (`svar_sirf_sum`).
* §15.29 external instruments: the moment equations `A·E[Ze] = (E[Zε₁], 0, 0)′` (`eq_15_29`),
  the IV estimands `a₂₁ = −g₂/g₁`, `a₃₁ = −g₃/g₁` (`svar_proxy_iv`), `E[Ze] ∝ A⁻¹e₁`
  (`svar_proxy_col`).
* §15.30 dynamic factor models: the stacking identity (`eq_15_35`) and the static form
  (`svar_dfm_lag`, `eq_15_36`) for finite lag polynomials.

**Corrections.**
* p. 527: the third recursive equation is printed `e₃ = b₃₁ε₁ + b₃₁ε₂ + b₃₃ε₃`; the coefficient
  of `ε₂` is `b₃₂` (`svar_recursive_three`, `svar_recursive_three_printed_false`).
* p. 528: `COIRF(h) = Σ_{ℓ=1}^h OIRF(ℓ)` omits the impact response `B`; `coirf` sums from
  `ℓ = 0` (`svar_coirf_from_one`, `svar_coirf_from_one_ne`), as for `CIRF` in `MovingAverage`.
  The same applies to `C = Σ_{ℓ=1}^∞ Θ_ℓB` on p. 538 (`longRun_from_one`).
* p. 538: Keating's system is **not** identified by `a₃₁ ≠ 0` alone: with `a₄₁ = −1` the
  instrument `ε_AS` is irrelevant and two different parameter vectors with `a₃₁ = 1` give the
  same `Σ` (`svar_keating_printed_false`). The correct sufficient condition is
  `a₃₁ ≠ 0` and `a₄₁ ≠ −1` (`svar_keating_identified`); `a₃₁ = 0` also fails
  (`svar_keating_a31_zero`).
* p. 539: `C = chol(A(1)⁻¹ΣA(1)⁻¹)` lacks a transpose; the untransposed matrix need not be
  symmetric and then has no square root (`svar_lr_printed_false`); and `Σ_{ℓ=1}^∞ SIRF(h) = C`
  must start at `h = 0` (the printed sum is `C − A(1)C`: `svar_sirf_from_one`,
  `svar_sirf_from_one_ne`).
* p. 543: the stacked loading for `Λ(L)` with `ℓ` lags is `(Λ_0, …, Λ_ℓ)` (Hansen:
  `(Λ_1, …, Λ_ℓ)`) and `H` is `k × r(ℓ+1)` (Hansen: `k × rℓ`) (`eq_15_35`, `eq_15_36`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Orthogonalised shocks (§15.18) -/

/-- Hansen, (15.15), p. 527: if `Σ = BB′` with `B` invertible then `B⁻¹ΣB⁻¹′ = I`. -/
theorem eq_15_15 {Sg B : Matrix ι ι ℝ} (hB : IsUnit B.det) (hS : Sg = B * Bᵀ) :
    B⁻¹ * Sg * (B⁻¹)ᵀ = 1 := by
  subst hS
  have hBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hBt, Matrix.mul_one, Matrix.nonsing_inv_mul _ hB]

omit [DecidableEq ι] in
/-- Hansen, §15.18, p. 527: if the innovations have second moments `∫ e_a e_b = Σ_ab`, then
for any matrix `G` the transformed vector `Ge` has `∫ (Ge)_a (Ge)_b = (GΣG′)_ab`. -/
theorem svar_cov_transform {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} {Sg : Matrix ι ι ℝ}
    (hint : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b) (G : Matrix κ ι ℝ) (a b : κ) :
    ∫ ω, (G *ᵥ fun c => e c ω) a * (G *ᵥ fun c => e c ω) b ∂P = (G * Sg * Gᵀ) a b := by
  have h : ∀ ω, (G *ᵥ fun c => e c ω) a * (G *ᵥ fun c => e c ω) b =
      ∑ c, ∑ d, G a c * G b d * (e c ω * e d ω) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    (hint c d).const_mul _]
  have h2 : ∀ c, ∫ ω, ∑ d, G a c * G b d * (e c ω * e d ω) ∂P =
      ∑ d, G a c * G b d * Sg c d := by
    intro c
    rw [integral_finsetSum _ fun d _ => (hint c d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => by rw [integral_const_mul, hcov]
  simp_rw [h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

/-- Hansen, §15.18, p. 527: the orthogonalised shocks `ε = B⁻¹e` of innovations with
`∫ e_a e_b = Σ_ab`, `Σ = BB′`, are mutually uncorrelated with unit variances:
`∫ ε_a ε_b = δ_ab`. -/
theorem svar_orth_shocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} {Sg B : Matrix ι ι ℝ}
    (hint : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b) (hB : IsUnit B.det) (hS : Sg = B * Bᵀ)
    (a b : ι) :
    ∫ ω, (B⁻¹ *ᵥ fun c => e c ω) a * (B⁻¹ *ᵥ fun c => e c ω) b ∂P =
      (1 : Matrix ι ι ℝ) a b := by
  rw [svar_cov_transform hint hcov, eq_15_15 hB hS]

/-- Hansen, (15.16), p. 527: a positive definite `Σ` has a Cholesky factor `B = chol(Σ)`: lower
triangular with positive diagonal and `Σ = BB′` (F1's `decomp_cholesky`). -/
theorem eq_15_16 {m : ℕ} {Sg : Matrix (Fin m) (Fin m) ℝ} (hS : Sg.PosDef) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, B.IsLowerTriangular ∧ (∀ i, 0 < B i i) ∧ Sg = B * Bᵀ :=
  Econometrics.MatrixAlgebra.decomp_cholesky hS

/-- Hansen, (15.16), p. 527, uniqueness of `chol(Σ)` for any `m`: two lower triangular matrices
with positive diagonals and `LL′ = MM′` are equal. (`D = L⁻¹M` is lower triangular and equals
`L′M′⁻¹`, upper triangular, so it is diagonal; `DD′ = I` and `D_ii = M_ii/L_ii > 0` give
`D = I`.) -/
theorem svar_chol_unique {n : Type*} [Fintype n] [LinearOrder n] {L M : Matrix n n ℝ}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (hLp : ∀ i, 0 < L i i)
    (hMp : ∀ i, 0 < M i i) (h : L * Lᵀ = M * Mᵀ) : L = M := by
  classical
  have hLd : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLp i).ne'.isUnit
  have hMd : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact (Finset.prod_pos fun i _ => hMp i).ne'.isUnit
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  set D := L⁻¹ * M with hD
  have hLM : M = L * D := by
    rw [hD, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLd, Matrix.one_mul]
  have hDl : D.IsLowerTriangular := by
    have := L.invertibleOfIsUnitDet hLd
    exact (Matrix.blockTriangular_inv_of_blockTriangular hL).mul hM
  have hD2 : D = Lᵀ * (Mᵀ)⁻¹ := by
    calc D = L⁻¹ * M * (Mᵀ * (Mᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hMt, Matrix.mul_one]
      _ = L⁻¹ * (M * Mᵀ) * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * (Mᵀ)⁻¹ := by
        rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLd, Matrix.one_mul]
  have hDu : D.IsUpperTriangular := by
    have := Mᵀ.invertibleOfIsUnitDet hMt
    have hMtu : Mᵀ.IsUpperTriangular := hM.transpose
    have hLtu : Lᵀ.IsUpperTriangular := hL.transpose
    rw [hD2]
    exact hLtu.mul (Matrix.blockTriangular_inv_of_blockTriangular hMtu)
  have hoff : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hDl (OrderDual.toDual_lt_toDual.2 hlt)
    · exact hDu hlt
  have hdiag : ∀ i, M i i = L i i * D i i := by
    intro i
    rw [hLM, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff k i hk,
      mul_zero]) (fun hi => absurd (Finset.mem_univ i) hi)]
  have hDD : D * Dᵀ = 1 := by
    calc D * Dᵀ = L⁻¹ * (M * Mᵀ) * (L⁻¹)ᵀ := by
          rw [hD, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← h, eq_15_15 hLd rfl]
  have hD1 : D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hii := congrFun (congrFun hDD i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by
        rw [Matrix.transpose_apply, hoff i k (Ne.symm hk), zero_mul]) (fun hi =>
          absurd (Finset.mem_univ i) hi), Matrix.transpose_apply, Matrix.one_apply_eq] at hii
      have hpos : 0 < D i i := by
        have := hdiag i
        have hl := hLp i
        have hm := hMp i
        by_contra hneg
        have := not_lt.1 hneg
        nlinarith
      rw [Matrix.one_apply_eq]
      nlinarith
    · rw [hoff i j hij, Matrix.one_apply_ne hij]
  rw [hLM, hD1, Matrix.mul_one]

/-- Hansen, (15.17), p. 528: `A = B⁻¹` is lower triangular when `B` is (and invertible). -/
theorem eq_15_17 {n : Type*} [Fintype n] [LinearOrder n] {B : Matrix n n ℝ}
    (hB : B.IsLowerTriangular) (hBd : IsUnit B.det) : (B⁻¹).IsLowerTriangular := by
  classical
  have := B.invertibleOfIsUnitDet hBd
  exact Matrix.blockTriangular_inv_of_blockTriangular hB

/-- Hansen, (15.15) ⇔ (15.17), p. 528: `Ae = ε` with `A = B⁻¹` if and only if `e = Bε`. -/
theorem svar_ae_iff {B : Matrix ι ι ℝ} (hB : IsUnit B.det) (e ε : ι → ℝ) :
    B⁻¹ *ᵥ e = ε ↔ e = B *ᵥ ε := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §15.18, p. 527 (corrected): for a lower triangular `B` on three variables,
`e = Bε` reads `e₁ = b₁₁ε₁`, `e₂ = b₂₁ε₁ + b₂₂ε₂`, `e₃ = b₃₁ε₁ + b₃₂ε₂ + b₃₃ε₃`. Hansen prints
the coefficient of `ε₂` in `e₃` as `b₃₁` (`svar_recursive_three_printed_false`). -/
theorem svar_recursive_three {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsLowerTriangular)
    (ε : Fin 3 → ℝ) :
    (B *ᵥ ε) 0 = B 0 0 * ε 0 ∧ (B *ᵥ ε) 1 = B 1 0 * ε 0 + B 1 1 * ε 1 ∧
      (B *ᵥ ε) 2 = B 2 0 * ε 0 + B 2 1 * ε 1 + B 2 2 * ε 2 := by
  have h01 : B 0 1 = 0 := hB (by decide)
  have h02 : B 0 2 = 0 := hB (by decide)
  have h12 : B 1 2 = 0 := hB (by decide)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h12]

/-- Hansen, p. 527, prints `e₃ = b₃₁ε₁ + b₃₁ε₂ + b₃₃ε₃`; this fails for the lower triangular
`B = [[1, 0, 0], [0, 1, 0], [0, 1, 1]]` and `ε = (0, 1, 0)`. -/
theorem svar_recursive_three_printed_false :
    ¬ ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsLowerTriangular → ∀ ε : Fin 3 → ℝ,
      (B *ᵥ ε) 2 = B 2 0 * ε 0 + B 2 0 * ε 1 + B 2 2 * ε 2 := by
  intro h
  have hB : (!![1, 0, 0; 0, 1, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  have := h _ hB ![0, 1, 0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

/-- Hansen, §15.18, p. 527 ("there is not a unique square root"): if `B` is a square root of
`Σ` and `QQ′ = I` then `BQ` is also a square root: `(BQ)(BQ)′ = BB′`. -/
theorem svar_sqrt_mul_orth (B Q : Matrix ι ι ℝ) (hQ : Q * Qᵀ = 1) :
    (B * Q) * (B * Q)ᵀ = B * Bᵀ := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

/-- Hansen, §15.18, p. 527: an explicit example for `m = 2` of two different square roots of
the same `Σ = I`: `B = I` and the (non-triangular) permutation matrix `[[0, 1], [1, 0]]`. -/
theorem svar_sqrt_not_unique :
    ∃ B C : Matrix (Fin 2) (Fin 2) ℝ, B * Bᵀ = 1 ∧ C * Cᵀ = 1 ∧ B ≠ C := by
  refine ⟨1, !![0, 1; 1, 0], by simp, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this

/-! ### Orthogonalised impulse responses (§15.19) -/

/-- Hansen, §15.19, p. 528: the orthogonalised impulse response `OIRF(h) = Θ_hB = IRF(h)B`. -/
noncomputable def oirf (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  Θ h * B

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: `OIRF_ij(h) = θ_ih′b_j`, row `i` of `Θ_h` times column `j` of
`B`. -/
theorem svar_oirf_apply (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) (i j : ι) :
    oirf Θ B h i j = (fun k => Θ h i k) ⬝ᵥ fun k => B k j :=
  rfl

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: the Wold representation in the shocks: if `e_s = Bε_s` for all `s`
then `Σ_ℓ Θ_ℓe_{t−ℓ} = Σ_ℓ Θ_ℓBε_{t−ℓ}` (termwise, so no summability is needed). -/
theorem svar_wold_shocks (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) {e ε : ℤ → ι → ℝ}
    (he : ∀ s, e s = B *ᵥ ε s) (t : ℤ) :
    ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t - ℓ) = ∑' ℓ : ℕ, oirf Θ B ℓ *ᵥ ε (t - ℓ) := by
  refine tsum_congr fun ℓ => ?_
  rw [he, oirf, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528, `OIRF(h) = ∂P_t[Y_{t+h}]/∂ε_t′`: with innovations `e_s = Bε_s`,
changing the shock `ε_t` by `v` changes the projection `P_t[Y_{t+h}]` by `Θ_hBv`. -/
theorem svar_oirf_response {Θ : ℕ → Matrix ι ι ℝ} (B : Matrix ι ι ℝ) (μ : ι → ℝ)
    {ε : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ (h + ℓ) *ᵥ (B *ᵥ ε (t - ℓ))) (v : ι → ℝ) :
    maForecast Θ μ (fun s => B *ᵥ Function.update ε t (ε t + v) s) h t -
      maForecast Θ μ (fun s => B *ᵥ ε s) h t = oirf Θ B h *ᵥ v := by
  have e1 : (fun s => B *ᵥ Function.update ε t (ε t + v) s) =
      Function.update (fun s => B *ᵥ ε s) t ((fun s => B *ᵥ ε s) t + B *ᵥ v) := by
    funext s
    by_cases hs : s = t
    · subst hs
      simp [Matrix.mulVec_add]
    · simp [Function.update_of_ne hs]
  rw [e1, irf_eq_theta (e := fun s => B *ᵥ ε s) μ t h hS, oirf, Matrix.mulVec_mulVec]

/-- Hansen, §15.19, p. 528 (corrected): the cumulative orthogonalised impulse response
`COIRF(h) = Σ_{ℓ=0}^h OIRF(ℓ)`. Hansen prints the sum from `ℓ = 1`, which omits the impact
response `OIRF(0) = Θ_0B = B` (the same correction as for `CIRF`, `cirf`). -/
noncomputable def coirf (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  ∑ ℓ ∈ Finset.range (h + 1), oirf Θ B ℓ

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: `COIRF(h) = CIRF(h)B = Σ_{ℓ=0}^h Θ_ℓB`. -/
theorem svar_coirf_eq (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) :
    coirf Θ B h = cirf Θ h * B := by
  rw [coirf, cirf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Hansen, p. 528, the printed `COIRF(h) = Σ_{ℓ=1}^h OIRF(ℓ)`: when `Θ_0 = I` it equals
`COIRF(h) − B`, so it misses the impact response `B`. -/
theorem svar_coirf_from_one {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) (B : Matrix ι ι ℝ) (h : ℕ) :
    ∑ ℓ ∈ Finset.range h, oirf Θ B (ℓ + 1) = coirf Θ B h - B := by
  rw [coirf, Finset.sum_range_succ', oirf, hΘ, Matrix.one_mul, add_sub_cancel_right]

/-- Hansen, p. 528: the printed `COIRF` differs from the corrected one whenever `B ≠ 0`. -/
theorem svar_coirf_from_one_ne {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) {B : Matrix ι ι ℝ}
    (hB : B ≠ 0) (h : ℕ) : ∑ ℓ ∈ Finset.range h, oirf Θ B (ℓ + 1) ≠ coirf Θ B h := by
  rw [svar_coirf_from_one hΘ]
  intro h'
  exact hB (by simpa using h')

/-! ### Forecast error decomposition (§15.22) -/

/-- Hansen, (15.18), p. 530: the `h`-step forecast error variance of variable `i`,
`Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ)`, where `θ_i(ℓ)′` is row `i` of `Θ_ℓ`. -/
noncomputable def fevTotal (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range h, (fun k => Θ ℓ i k) ⬝ᵥ ((B * Bᵀ) *ᵥ fun k => Θ ℓ i k)

/-- Hansen, (15.19), p. 530: the contribution of shock `j`, `Σ_{ℓ<h} (θ_i(ℓ)′b_j)²`. -/
noncomputable def fevContrib (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    ℝ :=
  ∑ ℓ ∈ Finset.range h, ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2

/-- Hansen, §15.22, p. 531: the forecast error decomposition `FE_ij(h)`, the ratio of (15.19)
to (15.20). -/
noncomputable def fevd (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) : ℝ :=
  fevContrib Θ B i j h / ∑ j', fevContrib Θ B i j' h

omit [DecidableEq ι] in
/-- Hansen, (15.20), p. 531: `Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ) = Σ_j Σ_{ℓ<h} (θ_i(ℓ)′b_j)²`. -/
theorem eq_15_20 (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ) :
    fevTotal Θ B i h = ∑ j, fevContrib Θ B i j h := by
  unfold fevTotal fevContrib
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [dotProduct, sq]
  rfl

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: `FE_ij(h) ≥ 0`. -/
theorem svar_fevd_nonneg (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    0 ≤ fevd Θ B i j h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: `FE_ij(h) ≤ 1`. -/
theorem svar_fevd_le_one (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    fevd Θ B i j h ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun j' => fevContrib Θ B i j' h)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: the decomposition is exhaustive, `Σ_j FE_ij(h) = 1`, whenever the
forecast error variance (15.20) is positive. -/
theorem svar_fevd_sum_one (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ)
    (h0 : 0 < fevTotal Θ B i h) : ∑ j, fevd Θ B i j h = 1 := by
  rw [eq_15_20] at h0
  unfold fevd
  rw [← Finset.sum_div, div_self h0.ne']

/-- Hansen, §15.22, p. 531: the forecast error variance is positive for every `h ≥ 1` when
`Θ_0 = I` and `B` is invertible (the `ℓ = 0` term alone is `Σ_j B_ij² > 0`), so the row sums of
`FE(h)` are one. -/
theorem svar_fev_pos {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) {B : Matrix ι ι ℝ}
    (hB : IsUnit B.det) (i : ι) {h : ℕ} (hh : 0 < h) : 0 < fevTotal Θ B i h := by
  rw [eq_15_20]
  obtain ⟨j, hj⟩ : ∃ j, B i j ≠ 0 := by
    by_contra hc
    exact hB.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j => not_not.1 fun hj => hc ⟨j, hj⟩)
  have h1 : ((fun k => Θ 0 i k) ⬝ᵥ fun k => B k j) = B i j := by
    rw [hΘ]
    simp [dotProduct, Matrix.one_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j' => fevContrib Θ B i j' h)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun ℓ => ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hh))
  simp only [h1]
  positivity

/-- Hansen, §15.22, p. 530: for orthonormal shocks (`∫ x_k x_l = δ_kl`, a finite family),
`∫ (Σ_k c_kx_k)² = Σ_k c_k²`. -/
theorem svar_var_orth {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} {x : κ → Ω → ℝ} (hint : ∀ k l, Integrable (fun ω => x k ω * x l ω) P)
    (horth : ∀ k l, ∫ ω, x k ω * x l ω ∂P = (1 : Matrix κ κ ℝ) k l) (c : κ → ℝ) :
    ∫ ω, (∑ k, c k * x k ω) ^ 2 ∂P = ∑ k, c k ^ 2 := by
  have h := svar_cov_transform hint horth (Matrix.of fun (_ : Unit) k => c k) () ()
  rw [Matrix.mul_one] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at h
  simpa only [sq] using h

/-- Hansen, (15.18), p. 530: if the shocks `ε_{s,a}` are orthonormal across dates and
coordinates, the `h`-step forecast error of variable `i`, `Σ_{ℓ<h} θ_i(ℓ)′Bε_{t+h−ℓ}`, has
variance `Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ)`. -/
theorem eq_15_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℤ → ι → Ω → ℝ}
    (hint : ∀ s a s' b, Integrable (fun ω => ε s a ω * ε s' b ω) P)
    (horth : ∀ s a s' b, ∫ ω, ε s a ω * ε s' b ω ∂P = if s = s' ∧ a = b then 1 else 0)
    (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (t : ℤ) (h : ℕ) :
    ∫ ω, (∑ ℓ ∈ Finset.range h, ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i) ^ 2 ∂P =
      fevTotal Θ B i h := by
  have hx : ∀ ω, (∑ ℓ ∈ Finset.range h, ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i) =
      ∑ k : Fin h × ι, (Θ k.1 * B) i k.2 * ε (t + h - (k.1 : ℕ)) k.2 ω := by
    intro ω
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range
      (fun ℓ => ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i)]
    rfl
  simp_rw [hx]
  have horth' : ∀ k l : Fin h × ι, ∫ ω, ε (t + h - (k.1 : ℕ)) k.2 ω *
      ε (t + h - (l.1 : ℕ)) l.2 ω ∂P = (1 : Matrix (Fin h × ι) (Fin h × ι) ℝ) k l := by
    intro k l
    rw [horth]
    by_cases hkl : k = l
    · subst hkl
      simp
    · have hne : ¬ (t + h - ((k.1 : ℕ) : ℤ) = t + h - ((l.1 : ℕ) : ℤ) ∧ k.2 = l.2) :=
        fun ⟨h1, h2⟩ => hkl (Prod.ext (Fin.ext (by omega)) h2)
      simp only [hne, ↓reduceIte, Matrix.one_apply_ne hkl]
  rw [svar_var_orth (fun k l => hint _ _ _ _) horth' (fun k => (Θ k.1 * B) i k.2),
    eq_15_20, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fevContrib, ← Fin.sum_univ_eq_sum_range
    (fun ℓ => ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2)]
  rfl

/-! ### Structural VARs (§§15.25–15.26) -/

/-- Hansen, (15.23), p. 535: if the innovations satisfy `Ae_t = Bε_t` (15.21) pointwise, with
`∫ e_ae_b = Σ_ab` and orthonormal shocks `∫ ε_aε_b = δ_ab`, then `AΣA′ = BB′`. -/
theorem eq_15_23 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e ε : ι → Ω → ℝ}
    {Sg A B : Matrix ι ι ℝ} (hinte : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b)
    (hintε : ∀ a b, Integrable (fun ω => ε a ω * ε b ω) P)
    (horth : ∀ a b, ∫ ω, ε a ω * ε b ω ∂P = (1 : Matrix ι ι ℝ) a b)
    (hstr : ∀ ω, (A *ᵥ fun a => e a ω) = B *ᵥ fun a => ε a ω) : A * Sg * Aᵀ = B * Bᵀ := by
  ext a b
  rw [← svar_cov_transform hinte hcov A a b]
  have h := svar_cov_transform hintε horth B a b
  rw [Matrix.mul_one] at h
  rw [← h]
  simp_rw [hstr]

/-- Hansen, (15.23), p. 535, algebraic form: if `Σ = A⁻¹BB′A⁻¹′` (the covariance of
`e = A⁻¹Bε` with `var(ε) = I`) then `AΣA′ = BB′`. -/
theorem svar_eq_15_23_alg {Sg A B : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (hS : Sg = A⁻¹ * B * Bᵀ * (A⁻¹)ᵀ) : A * Sg * Aᵀ = B * Bᵀ := by
  subst hS
  calc A * (A⁻¹ * B * Bᵀ * (A⁻¹)ᵀ) * Aᵀ = (A * A⁻¹) * (B * Bᵀ) * (A * A⁻¹)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = B * Bᵀ := by rw [Matrix.mul_nonsing_inv _ hA]; simp

/-- Hansen, §15.25, p. 534, the counts for `m = 3`: `Σ` provides `m(m+1)/2 = 6` moments (the
entries on and above the diagonal), (15.22) has `6 + 9 = 15` free parameters (the off-diagonal
entries of `A` and all entries of `B`), so `15 − 6 = 9` restrictions are needed. -/
theorem svar_order_count :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≤ p.2).card = 6 ∧
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).card +
        Fintype.card (Fin 3 × Fin 3) = 15 ∧ 15 - 6 = 9 := by
  decide

/-- Hansen, §15.26, p. 537, "the order condition is necessary, but not sufficient": for `m = 2`
with `A = I` and the single restriction `b₁₁ = b₂₂`, there are `4 − 1 = 3 = m(m+1)/2` free
parameters, yet every rotation `B = [[c, s], [−s, c]]` with `c² + s² = 1` satisfies the
restriction and `AΣA′ = BB′` for the same `Σ = I`. -/
theorem svar_order_rotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    !![c, s; -s, c] 0 0 = !![c, s; -s, c] 1 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = !![c, s; -s, c] * (!![c, s; -s, c])ᵀ := by
  refine ⟨rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Hansen, §15.26, p. 537: so the system of the previous theorem is not identified: two
different `B` (the rotations with `(c, s) = (1, 0)` and `(0, 1)`) both satisfy `b₁₁ = b₂₂` and
`AΣA′ = BB′` for `A = I`, `Σ = I`. -/
theorem svar_order_not_sufficient :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ, B₁ ≠ B₂ ∧ B₁ 0 0 = B₁ 1 1 ∧ B₂ 0 0 = B₂ 1 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = B₁ * B₁ᵀ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = B₂ * B₂ᵀ := by
  obtain ⟨h1, h1'⟩ := svar_order_rotation 1 0 (by norm_num)
  obtain ⟨h2, h2'⟩ := svar_order_rotation 0 1 (by norm_num)
  refine ⟨_, _, ?_, h1, h2, h1', h2'⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- Hansen, §15.26, p. 537, the Blanchard–Perotti system `e₁ = ε₁`, `e₂ = κe₃ + b₂₁ε₁ + ε₂`,
`e₃ = −a₃₁e₁ − a₃₂e₂ + ε₃` (Hansen: `κ = 2.08`), i.e. `Ae = Bε` with
`A = [[1, 0, 0], [0, 1, −κ], [a₃₁, a₃₂, 1]]`, `B = [[1, 0, 0], [b₂₁, 1, 0], [0, 0, 1]]` and
`var(ε) = diag(σ₁², σ₂², σ₃²)`: the six equations `AΣA′ = BDB′` for a symmetric `Σ`. -/
theorem svar_bp_eqs {κ b x y s1 s2 s3 p q r u v w : ℝ}
    (h : !![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ =
      !![1, 0, 0; b, 1, 0; 0, 0, 1] * Matrix.diagonal ![s1, s2, s3] *
        (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ) :
    p = s1 ∧ q - κ * r = b * s1 ∧ (u - κ * v) - κ * (v - κ * w) = b ^ 2 * s1 + s2 ∧
      p * x + q * y + r = 0 ∧ x * (q - κ * r) + y * (u - κ * v) + (v - κ * w) = 0 ∧
      x * (p * x + q * y + r) + y * (q * x + u * y + v) + (r * x + v * y + w) = s3 := by
  have e : ∀ i j, (!![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
      (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ) i j = (!![1, 0, 0; b, 1, 0; 0, 0, 1] *
        Matrix.diagonal ![s1, s2, s3] * (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ) i j :=
    fun i j => by rw [h]
  have e00 := e 0 0
  have e10 := e 1 0
  have e11 := e 1 1
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    neg_smul, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
    Matrix.add_cons, Matrix.empty_add_empty, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
    Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_three, mul_one, Matrix.cons_val_one,
    mul_zero, Matrix.cons_val, Matrix.vecMul_diagonal, one_mul, zero_mul,
    mul_neg] at e00 e10 e11 e20 e21 e22
  refine ⟨by linear_combination e00, by linear_combination e10, by linear_combination e11,
    by linear_combination e20, by linear_combination e21, by linear_combination e22⟩

/-- Hansen, §15.26, p. 537, **the Blanchard–Perotti system is identified**: two parameter
vectors `(b₂₁, a₃₁, a₃₂, σ₁², σ₂², σ₃²)` generating the same symmetric `Σ` through
`AΣA′ = BDB′` are equal (for any calibrated `κ`, Hansen's `2.08`), provided `σ₁², σ₂² > 0`.
The proof follows Hansen's instrumental-variable argument: `σ₁² = Σ₁₁`; `b₂₁` is the regression
coefficient of `e₂ − κe₃` on `ε₁ = e₁`; and `(a₃₁, a₃₂)` solve the two IV moment equations with
instruments `(ε₁, ε₂)`, whose relevance determinant `Δ` satisfies
`Δ(1 + κa₃₂) = σ₁²σ₂² ≠ 0`. -/
theorem svar_bp_identified {κ b x y s1 s2 s3 b' x' y' s1' s2' s3' p q r u v w : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h : !![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ =
      !![1, 0, 0; b, 1, 0; 0, 0, 1] * Matrix.diagonal ![s1, s2, s3] *
        (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ)
    (h' : !![1, 0, 0; 0, 1, -κ; x', y', 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x', y', 1])ᵀ =
      !![1, 0, 0; b', 1, 0; 0, 0, 1] * Matrix.diagonal ![s1', s2', s3'] *
        (!![1, 0, 0; b', 1, 0; 0, 0, 1])ᵀ) :
    b = b' ∧ x = x' ∧ y = y' ∧ s1 = s1' ∧ s2 = s2' ∧ s3 = s3' := by
  obtain ⟨E00, E10, E11, E20, E21, E22⟩ := svar_bp_eqs h
  obtain ⟨F00, F10, F11, F20, F21, F22⟩ := svar_bp_eqs h'
  have hs1' : s1 = s1' := by rw [← E00, ← F00]
  subst hs1'
  have hb : b = b' := mul_right_cancel₀ hs1.ne' (by rw [← E10, ← F10])
  subst hb
  have hs2' : s2 = s2' := by linear_combination F11 - E11
  subst hs2'
  have hd : (1 + κ * y) * (u - κ * v) = b ^ 2 * s1 + s2 - κ * x * b * s1 := by
    linear_combination E11 + κ * E21 - κ * x * E10
  have hq : (1 + κ * y) * q = b * s1 - κ * x * s1 := by
    linear_combination E10 + κ * E20 - κ * x * E00
  have hΔ : (p * (u - κ * v) - q * (q - κ * r)) * (1 + κ * y) = s1 * s2 := by
    linear_combination p * hd - (q - κ * r) * hq + (b ^ 2 * s1 + s2 - κ * x * b * s1) * E00 -
      (b * s1 - κ * x * s1) * E10
  have hΔ0 : p * (u - κ * v) - q * (q - κ * r) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hΔ
    exact (mul_pos hs1 hs2).ne' hΔ.symm
  have hx : x = x' := by
    have : (p * (u - κ * v) - q * (q - κ * r)) * (x - x') = 0 := by
      linear_combination (u - κ * v) * (E20 - F20) - q * (E21 - F21)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hΔ0
    · linarith
  subst hx
  have hy : y = y' := by
    have : (p * (u - κ * v) - q * (q - κ * r)) * (y - y') = 0 := by
      linear_combination p * (E21 - F21) - (q - κ * r) * (E20 - F20)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hΔ0
    · linarith
  subst hy
  exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [← E22, ← F22]⟩

/-- Hansen, §15.26, pp. 537–538, Keating's system `Ae = ε`, `var(ε) = diag(σ₁², …, σ₄²)`, with
`e = (e_P, e_FF, e_M, e_GDP)`, `e_P = ε_AS`, `e_FF = a₂₃e_M + ε_MS`,
`e_M = a₃₁(e_P + e_GDP) + a₃₂e_FF + ε_MD`, `e_GDP = a₄₁e_P + a₄₂e_FF + a₄₃e_M + ε_IS`: the
equations `AΣA′ = D` (the rows `(i, j)` with `i ≤ j`) for a symmetric `Σ`. -/
theorem svar_keating_eqs {a23 a31 a32 a41 a42 a43 s1 s2 s3 s4 p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (h : !![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4]) :
    p0 = s1 ∧ p1 - a23 * p2 = 0 ∧ -a31 * p0 - a32 * p1 + p2 - a31 * p3 = 0 ∧
      -a41 * p0 - a42 * p1 - a43 * p2 + p3 = 0 ∧
      (u1 - a23 * u2) - a23 * (u2 - a23 * w2) = s2 ∧
      -a31 * (p1 - a23 * p2) - a32 * (u1 - a23 * u2) + (u2 - a23 * w2) -
        a31 * (u3 - a23 * w3) = 0 ∧
      -a41 * (p1 - a23 * p2) - a42 * (u1 - a23 * u2) - a43 * (u2 - a23 * w2) +
        (u3 - a23 * w3) = 0 ∧
      -a31 * (-a31 * p0 - a32 * p1 + p2 - a31 * p3) -
        a32 * (-a31 * p1 - a32 * u1 + u2 - a31 * u3) + (-a31 * p2 - a32 * u2 + w2 - a31 * w3) -
        a31 * (-a31 * p3 - a32 * u3 + w3 - a31 * z3) = s3 ∧
      -a41 * (-a31 * p0 - a32 * p1 + p2 - a31 * p3) -
        a42 * (-a31 * p1 - a32 * u1 + u2 - a31 * u3) -
        a43 * (-a31 * p2 - a32 * u2 + w2 - a31 * w3) +
        (-a31 * p3 - a32 * u3 + w3 - a31 * z3) = 0 ∧
      -a41 * (-a41 * p0 - a42 * p1 - a43 * p2 + p3) -
        a42 * (-a41 * p1 - a42 * u1 - a43 * u2 + u3) -
        a43 * (-a41 * p2 - a42 * u2 - a43 * w2 + w3) +
        (-a41 * p3 - a42 * u3 - a43 * w3 + z3) = s4 := by
  have e : ∀ i j, (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ) i j =
      Matrix.diagonal ![s1, s2, s3, s4] i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e11 := e 1 1
  have e12 := e 1 2
  have e13 := e 1 3
  have e22 := e 2 2
  have e23 := e 2 3
  have e33 := e 3 3
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    neg_smul, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
    Matrix.add_cons, Matrix.empty_add_empty, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
    Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_four, mul_one, Matrix.cons_val_one,
    mul_zero, Matrix.cons_val, Matrix.diagonal_apply_eq, mul_neg, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.diagonal_apply_ne,
    Fin.reduceEq] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e03, by linear_combination e11, by linear_combination e12,
    by linear_combination e13, by linear_combination e22, by linear_combination e23,
    by linear_combination e33⟩

/-- Hansen, §15.26, p. 538, **Keating's system, corrected identification condition**: two
parameter vectors `(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃, σ₁², …, σ₄²)` generating the same symmetric
`Σ` through `AΣA′ = D` are equal provided `σ₁², σ₂², σ₃² > 0`, `a₃₁ ≠ 0` **and `a₄₁ ≠ −1`**.
Hansen's IV argument: `e_P = ε_AS` is a relevant instrument for `e_M` in the `e_FF` equation iff
`Σ_{P,M} ≠ 0`, and `Σ_{P,M}·det A = a₃₁(1 + a₄₁)σ₁²`; the relevance determinant `R` of the
money-demand equation (instruments `ε_AS, ε_MS`) satisfies `R·det A = (1 + a₄₁)σ₁²σ₂²`; the
I-S equation is always identified (`Σ`-moments with `ε_MD` give `t·det A = σ₃²`). -/
theorem svar_keating_identified
    {a23 a31 a32 a41 a42 a43 s1 s2 s3 s4 a23' a31' a32' a41' a42' a43' s1' s2' s3' s4'
      p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (ha31 : a31 ≠ 0) (ha41 : a41 ≠ -1)
    (h : !![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4])
    (h' : !![1, 0, 0, 0; 0, 1, -a23', 0; -a31', -a32', 1, -a31'; -a41', -a42', -a43', 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23', 0; -a31', -a32', 1, -a31'; -a41', -a42', -a43', 1])ᵀ =
      Matrix.diagonal ![s1', s2', s3', s4']) :
    a23 = a23' ∧ a31 = a31' ∧ a32 = a32' ∧ a41 = a41' ∧ a42 = a42' ∧ a43 = a43' ∧
      s1 = s1' ∧ s2 = s2' ∧ s3 = s3' ∧ s4 = s4' := by
  obtain ⟨E00, E01, E02, E03, E11, E12, E13, E22, E23, E33⟩ := svar_keating_eqs h
  obtain ⟨F00, F01, F02, F03, F11, F12, F13, F22, F23, F33⟩ := svar_keating_eqs h'
  subst E00
  subst F00
  have hp2 : p2 * (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = a31 * (1 + a41) * p0 := by
    linear_combination E02 + (a32 + a31 * a42) * E01 + a31 * E03
  have hc : a31 * (1 + a41) * p0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha31 fun h0 => ha41 (by linarith)) hs1.ne'
  have hp2ne : p2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp2
    exact hc hp2.symm
  have ha23 : a23 = a23' := by
    have : (a23 - a23') * p2 = 0 := by linear_combination F01 - E01
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hp2ne
  subst ha23
  have hs2' : s2 = s2' := by linear_combination F11 - E11
  subst hs2'
  have hq2 : (u2 - a23 * w2) * (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) =
      s2 * (a32 + a31 * a42) := by
    linear_combination E12 + a31 * E13 + a31 * (1 + a41) * E01 + (a32 + a31 * a42) * E11
  have hR : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
      (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = (1 + a41) * p0 * s2 := by
    have hp3 : p3 = a41 * p0 + a42 * p1 + a43 * p2 := by linear_combination E03
    have hu3 : u3 = a23 * w3 + a41 * (p1 - a23 * p2) + a42 * (u1 - a23 * u2) +
        a43 * (u2 - a23 * w2) := by linear_combination E13
    have hu1 : u1 = s2 + 2 * a23 * u2 - a23 ^ 2 * w2 := by linear_combination E11
    have hp1 : p1 = a23 * p2 := by linear_combination E01
    subst hp3 hu3 hu1 hp1
    linear_combination (a43 * s2) * hp2 + ((1 + a41) * p0 * a23) * hq2
  have hRne : (p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hR
    exact mul_ne_zero (mul_ne_zero (fun h1 => ha41 (by linarith)) hs1.ne') hs2.ne' hR.symm
  have ha31' : a31 = a31' := by
    have : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
        (a31 - a31') = 0 := by
      linear_combination (u1 - a23 * u2) * (F02 - E02) - p1 * (F12 - E12)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · linarith
  subst ha31'
  have ha32' : a32 = a32' := by
    have : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
        (a32 - a32') = 0 := by
      linear_combination (p0 + p3) * (F12 - E12) - ((p1 - a23 * p2) + (u3 - a23 * w3)) *
        (F02 - E02)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · linarith
  subst ha32'
  have ht2 : (-a31 * p2 - a32 * u2 + w2 - a31 * w3) *
      (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = s3 := by
    linear_combination E22 + a31 * E23 + a31 * (1 + a41) * E02 + (a32 + a31 * a42) * E12
  have ht2ne : -a31 * p2 - a32 * u2 + w2 - a31 * w3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ht2
    exact hs3.ne' ht2.symm
  have hH : a23 * (a42 - a42') + (a43 - a43') = 0 := by
    have : (-a31 * p2 - a32 * u2 + w2 - a31 * w3) * (a23 * (a42 - a42') + (a43 - a43')) = 0 := by
      linear_combination F23 - E23 - (a41 - a41') * E02 - (a42 - a42') * E12
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 ht2ne
    · exact h0
  have ha42' : a42 = a42' := by
    have : (a42 - a42') * s2 = 0 := by
      linear_combination F13 - E13 - (a41 - a41') * E01 - (a42 - a42') * E11 -
        (u2 - a23 * w2) * hH
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hs2.ne'
  subst ha42'
  have ha43' : a43 = a43' := by linarith
  subst ha43'
  have ha41' : a41 = a41' := by
    have : (a41 - a41') * p0 = 0 := by linear_combination F03 - E03
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hs1.ne'
  subst ha41'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination F22 - E22,
    by linear_combination F33 - E33⟩

/-- Hansen, p. 538, prints "the system is identified if `a₃₁ ≠ 0`". This is false: with
`a₃₁ = 1 ≠ 0` and `a₄₁ = −1` the parameter vectors
`(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃; σ²) = (0, 1, 0, −1, 0, 0; 1, 1, 1, 1)` and
`(1, 1, −1, −1, −1/3, 1/3; 1, 3, 2, 2/3)` (the matrices `A` below are Keating's
`[[1, 0, 0, 0], [0, 1, −a₂₃, 0], [−a₃₁, −a₃₂, 1, −a₃₁], [−a₄₁, −a₄₂, −a₄₃, 1]]`) generate the
same `Σ`. With `a₄₁ = −1` nominal GDP `e_P + e_GDP` does not respond to `ε_AS`, so `ε_AS` is
an irrelevant instrument for `e_M` (the corrected condition is `svar_keating_identified`). -/
theorem svar_keating_printed_false :
    !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, -1; 1, 0, 0, 1] *
        !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 2, 1; -1, 0, 1, 2] *
        (!![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, -1; 1, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) ∧
    !![1, 0, 0, 0; 0, 1, -1, 0; -1, 1, 1, -1; 1, 1 / 3, -1 / 3, 1] *
        !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 2, 1; -1, 0, 1, 2] *
        (!![1, 0, 0, 0; 0, 1, -1, 0; -1, 1, 1, -1; 1, 1 / 3, -1 / 3, 1])ᵀ =
      (Matrix.diagonal ![1, 3, 2, 2 / 3] : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Hansen, p. 538: with `a₃₁ = 0` Keating's system is not identified either: the parameter
vectors `(a₂₃, a₃₂; σ²) = (0, 0; 1, 1, 1, 1)` and `(1, −1; 1, 2, 2, 1)` (all other
coefficients zero) both generate `Σ = I`. -/
theorem svar_keating_a31_zero :
    !![1, 0, 0, 0; 0, 1, -1, 0; 0, 1, 1, 0; 0, 0, 0, 1] * (1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (!![1, 0, 0, 0; 0, 1, -1, 0; 0, 1, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2, 1] : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-! ### Long-run restrictions (§15.27) -/

/-- Hansen, (15.25), p. 539: `C = A(1)⁻¹B` and `BB′ = Σ` imply
`CC′ = A(1)⁻¹ΣA(1)⁻¹′`. -/
theorem eq_15_25 {Sg A1 B C : Matrix ι ι ℝ} (hC : C = A1⁻¹ * B) (hS : B * Bᵀ = Sg) :
    C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ := by
  rw [hC, Matrix.transpose_mul, ← hS]
  simp only [Matrix.mul_assoc]

/-- Hansen, §15.27, p. 539: if `C` is lower triangular (with positive diagonal) it is the
Cholesky factor of `A(1)⁻¹ΣA(1)⁻¹′`, which exists for `Σ > 0`, `A(1)` invertible; and then
`B = A(1)C` is a square root of `Σ`. -/
theorem svar_lr_exists {m : ℕ} {Sg A1 : Matrix (Fin m) (Fin m) ℝ} (hS : Sg.PosDef)
    (hA : IsUnit A1.det) :
    ∃ C : Matrix (Fin m) (Fin m) ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧
      C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ ∧ (A1 * C) * (A1 * C)ᵀ = Sg := by
  have hinj : Function.Injective (A1⁻¹).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hA))
  have hpd : (A1⁻¹ * Sg * (A1⁻¹)ᵀ).PosDef := by
    have := hS.mul_mul_conjTranspose_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨C, hCl, hCp, hCS⟩ := Econometrics.MatrixAlgebra.decomp_cholesky hpd
  refine ⟨C, hCl, hCp, hCS.symm, ?_⟩
  calc A1 * C * (A1 * C)ᵀ = A1 * (C * Cᵀ) * A1ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (A1 * A1⁻¹) * Sg * (A1 * A1⁻¹)ᵀ := by
        rw [← hCS, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = Sg := by rw [Matrix.mul_nonsing_inv _ hA]; simp

/-- Hansen, §15.27, p. 539: the long-run identification is unique: two lower triangular `C`
with positive diagonals solving (15.25) are equal (`svar_chol_unique`). -/
theorem svar_lr_unique {n : Type*} [Fintype n] [LinearOrder n] {Sg A1 C C' : Matrix n n ℝ}
    (hC : C.IsLowerTriangular) (hC' : C'.IsLowerTriangular) (hCp : ∀ i, 0 < C i i)
    (hCp' : ∀ i, 0 < C' i i) (h : C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ)
    (h' : C' * C'ᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ) : C = C' :=
  svar_chol_unique hC hC' hCp hCp' (h.trans h'.symm)

/-- Hansen, §15.27, p. 539: from `C = A(1)⁻¹B`, the impact matrix is recovered as
`B = A(1)C`. -/
theorem svar_lr_B {A1 B C : Matrix ι ι ℝ} (hA : IsUnit A1.det) (hC : C = A1⁻¹ * B) :
    B = A1 * C := by
  rw [hC, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

/-- Hansen, p. 539, prints `C = chol(A(1)⁻¹ΣA(1)⁻¹)` and `Ĉ = chol(Â(1)⁻¹Σ̂Â(1)⁻¹)`, without
the transpose of (15.25). The untransposed matrix need not even be symmetric, so it has no
Cholesky factor: with `Σ = I` and `A(1)⁻¹ = [[1, 1], [0, 1]]`, `A(1)⁻¹ΣA(1)⁻¹ = [[1, 2],
[0, 1]]` is not of the form `CC′`. -/
theorem svar_lr_printed_false :
    ¬ ∃ C : Matrix (Fin 2) (Fin 2) ℝ, !![1, 1; 0, 1] * 1 * !![1, 1; 0, 1] = C * Cᵀ := by
  rintro ⟨C, hC⟩
  have h1 := congrFun (congrFun hC 0) 1
  have h2 := congrFun (congrFun hC 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  linarith

/-- Hansen, p. 539 (corrected): with `Σ_{h≥0} Θ_h = A(1)⁻¹`, the long-run structural response
is `Σ_{h≥0} SIRF(h) = Σ_{h≥0} Θ_hA(1)C = A(1)⁻¹A(1)C = C`. -/
theorem svar_sirf_sum {Θ : ℕ → Matrix ι ι ℝ} {A1 : Matrix ι ι ℝ} (hΘ : HasSum Θ A1⁻¹)
    (hA : IsUnit A1.det) (C : Matrix ι ι ℝ) : HasSum (fun h => Θ h * (A1 * C)) C := by
  have h := hΘ.mul_right (A1 * C)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul] at h

/-- Hansen, p. 539, prints `Σ_{ℓ=1}^∞ SIRF(h) = C`; with `Θ_0 = I` the sum from `h = 1` is
`C − A(1)C`. -/
theorem svar_sirf_from_one {Θ : ℕ → Matrix ι ι ℝ} {A1 : Matrix ι ι ℝ} (hΘ : HasSum Θ A1⁻¹)
    (hΘ0 : Θ 0 = 1) (hA : IsUnit A1.det) (C : Matrix ι ι ℝ) :
    HasSum (fun h => Θ (h + 1) * (A1 * C)) (C - A1 * C) := by
  have h := (hasSum_nat_add_iff' 1).2 (svar_sirf_sum hΘ hA C)
  rwa [Finset.sum_range_one, hΘ0, Matrix.one_mul] at h

/-- Hansen, p. 539: the printed sum `C − A(1)C` differs from `C` whenever `A(1)` and `C` are
invertible (`m ≥ 1`). -/
theorem svar_sirf_from_one_ne [Nonempty ι] {A1 C : Matrix ι ι ℝ} (hA : IsUnit A1.det)
    (hC : IsUnit C.det) : C - A1 * C ≠ C := by
  intro h
  have h0 : A1 * C = 0 := by
    have := congrArg (fun M => C - M) h
    simpa using this
  have := congrArg Matrix.det h0
  rw [Matrix.det_mul, Matrix.det_zero] at this
  exact (hA.mul hC).ne_zero this

/-! ### External instruments (§15.29) -/

/-- Hansen, (15.26)–(15.31), p. 541: with `e₁ + a₁₂e₂ + a₁₃e₃ = ε₁`,
`a₂₁e₁ + e₂ = ε₂ + b₂₃ε₃`, `a₃₁e₁ + e₃ = b₃₂ε₂ + ε₃` and an external instrument `Z` with
`E[Zε₂] = E[Zε₃] = 0` (15.30)–(15.31), the moments `g = E[Ze]` satisfy
`Ag = (E[Zε₁], 0, 0)′`. -/
theorem eq_15_29 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {e ε : Fin 3 → Ω → ℝ} {a12 a13 a21 a31 b23 b32 : ℝ}
    (hZe : ∀ i, Integrable (fun ω => Z ω * e i ω) P)
    (hZε : ∀ i, Integrable (fun ω => Z ω * ε i ω) P)
    (h26 : ∀ ω, e 0 ω + a12 * e 1 ω + a13 * e 2 ω = ε 0 ω)
    (h27 : ∀ ω, a21 * e 0 ω + e 1 ω = ε 1 ω + b23 * ε 2 ω)
    (h28 : ∀ ω, a31 * e 0 ω + e 2 ω = b32 * ε 1 ω + ε 2 ω)
    (h30 : ∫ ω, Z ω * ε 1 ω ∂P = 0) (h31 : ∫ ω, Z ω * ε 2 ω ∂P = 0) :
    (∫ ω, Z ω * e 0 ω ∂P) + a12 * (∫ ω, Z ω * e 1 ω ∂P) + a13 * (∫ ω, Z ω * e 2 ω ∂P) =
        ∫ ω, Z ω * ε 0 ω ∂P ∧
      a21 * (∫ ω, Z ω * e 0 ω ∂P) + (∫ ω, Z ω * e 1 ω ∂P) = 0 ∧
      a31 * (∫ ω, Z ω * e 0 ω ∂P) + (∫ ω, Z ω * e 2 ω ∂P) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have k : (fun ω => Z ω * ε 0 ω) = fun ω => Z ω * e 0 ω + a12 * (Z ω * e 1 ω) +
        a13 * (Z ω * e 2 ω) := by
      funext ω
      rw [← h26]
      ring
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [this, integral_add (f := fun ω => Z ω * e 0 ω + a12 * (Z ω * e 1 ω))
      ((hZe 0).add ((hZe 1).const_mul a12)) ((hZe 2).const_mul a13),
      integral_add (hZe 0) ((hZe 1).const_mul a12), integral_const_mul, integral_const_mul]
  · have k : (fun ω => a21 * (Z ω * e 0 ω) + Z ω * e 1 ω) = fun ω => Z ω * ε 1 ω +
        b23 * (Z ω * ε 2 ω) := by
      funext ω
      linear_combination Z ω * h27 ω
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [integral_add ((hZe 0).const_mul a21) (hZe 1), integral_add (hZε 1)
      ((hZε 2).const_mul b23), integral_const_mul, integral_const_mul, h30, h31] at this
    linarith
  · have k : (fun ω => a31 * (Z ω * e 0 ω) + Z ω * e 2 ω) = fun ω => b32 * (Z ω * ε 1 ω) +
        Z ω * ε 2 ω := by
      funext ω
      linear_combination Z ω * h28 ω
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [integral_add ((hZe 0).const_mul a31) (hZe 2), integral_add ((hZε 1).const_mul b32)
      (hZε 2), integral_const_mul, integral_const_mul, h30, h31] at this
    linarith

/-- Hansen, §15.29, pp. 541–542: the IV estimands. If `Ag = (c, 0, 0)′` for the matrix `A` of
(15.26)–(15.28) and the relevance condition `c = E[Zε₁] ≠ 0` (15.29) holds, then
`g₁ = E[Ze₁] ≠ 0` and `a₂₁ = −g₂/g₁`, `a₃₁ = −g₃/g₁` (the IV regressions of `e₂` and `e₃` on
`e₁` with instrument `Z`). -/
theorem svar_proxy_iv {a12 a13 a21 a31 c g0 g1 g2 : ℝ} (h0 : g0 + a12 * g1 + a13 * g2 = c)
    (h1 : a21 * g0 + g1 = 0) (h2 : a31 * g0 + g2 = 0) (hc : c ≠ 0) :
    g0 ≠ 0 ∧ a21 = -g1 / g0 ∧ a31 = -g2 / g0 := by
  have hg0 : g0 ≠ 0 := by
    intro hz
    subst hz
    apply hc
    rw [← h0]
    have e1 : g1 = 0 := by linarith
    have e2 : g2 = 0 := by linarith
    rw [e1, e2]
    ring
  refine ⟨hg0, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

/-- Hansen, §15.29, p. 541: `E[Ze]` is proportional to the first column of `A⁻¹`: if
`A *ᵥ g = (c, 0, 0)′` with `A` invertible then `g = c · A⁻¹e₁`. -/
theorem svar_proxy_col {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) {g : Fin 3 → ℝ}
    {c : ℝ} (hg : A *ᵥ g = ![c, 0, 0]) : g = c • (A⁻¹ *ᵥ ![1, 0, 0]) := by
  have hv : (![c, 0, 0] : Fin 3 → ℝ) = c • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp
  rw [← Matrix.mulVec_smul, ← hv, ← hg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA,
    Matrix.one_mulVec]

/-! ### Recursive identification of the last shock (§15.23) -/

/-- Hansen, §15.23, p. 532: **the last shock is identified by any ordering of the first `m − 1`
variables**. Let `L = chol(Σ)` and `M = chol(Σ_σ)` for `Σ_σ = Σ.submatrix σ σ`, the covariance
of the reordered innovations `e_{σ(1)}, …, e_{σ(m)}`, where `σ` fixes the last variable. Then
the impact responses to the last shock agree, `M_{a,m} = L_{σ(a),m}`, and so does the last
shock itself: the last row of `M⁻¹` is the last row of `L⁻¹` reindexed by `σ`, i.e.
`ε'_m = Σ_b (M⁻¹)_{mb}e_{σ(b)} = Σ_c (L⁻¹)_{mc}e_c = ε_m`. (Proof: `C = M` with rows reordered
back is a square root of `Σ`, `Q = L⁻¹C` is orthogonal, and its last column is
`(L⁻¹)_{mm}M_{mm}` times the last basis vector, so `Q` fixes it.) -/
theorem svar_recursive_last {n : ℕ} {Sg L M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ (Fin.last n) = Fin.last n)
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (hLp : ∀ i, 0 < L i i)
    (hMp : ∀ i, 0 < M i i) (hLS : Sg = L * Lᵀ) (hMS : Sg.submatrix σ σ = M * Mᵀ) :
    (∀ a, M a (Fin.last n) = L (σ a) (Fin.last n)) ∧
      ∀ b, M⁻¹ (Fin.last n) b = L⁻¹ (Fin.last n) (σ b) := by
  have hLd : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLp i).ne'.isUnit
  have hMd : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact (Finset.prod_pos fun i _ => hMp i).ne'.isUnit
  have hlt : ∀ i : Fin (n + 1), i ≠ Fin.last n → i < Fin.last n :=
    fun i hi => lt_of_le_of_ne (Fin.le_last i) hi
  have hLinv : (L⁻¹).IsLowerTriangular := eq_15_17 hL hLd
  have hLinv0 : ∀ i, i ≠ Fin.last n → L⁻¹ i (Fin.last n) = 0 :=
    fun i hi => hLinv (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  have hL0 : ∀ i, i ≠ Fin.last n → L i (Fin.last n) = 0 :=
    fun i hi => hL (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  have hM0 : ∀ i, i ≠ Fin.last n → M i (Fin.last n) = 0 :=
    fun i hi => hM (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  obtain ⟨C, hC⟩ : ∃ C, C = M.submatrix σ.symm id := ⟨_, rfl⟩
  have hCC : C * Cᵀ = Sg := by
    ext i j
    have := congrFun (congrFun hMS (σ.symm i)) (σ.symm j)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    rw [this, hC]
    simp [Matrix.mul_apply]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L⁻¹ * C := ⟨_, rfl⟩
  have hQQ : Q * Qᵀ = 1 := by
    rw [hQ, Matrix.transpose_mul]
    calc L⁻¹ * C * (Cᵀ * (L⁻¹)ᵀ) = L⁻¹ * (C * Cᵀ) * (L⁻¹)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, eq_15_15 hLd hLS]
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQQ
  have hLll : L⁻¹ (Fin.last n) (Fin.last n) * L (Fin.last n) (Fin.last n) = 1 := by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul L hLd) (Fin.last n)) (Fin.last n)
    rwa [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by rw [hL0 k hk, mul_zero]) (by simp), Matrix.one_apply_eq] at this
  have hCl : ∀ i, C i (Fin.last n) =
      if i = Fin.last n then M (Fin.last n) (Fin.last n) else 0 := by
    intro i
    rw [hC, Matrix.submatrix_apply, id]
    by_cases hi : i = Fin.last n
    · subst hi
      have : σ.symm (Fin.last n) = Fin.last n := (Equiv.symm_apply_eq σ).2 hσ.symm
      simp [this]
    · have : σ.symm i ≠ Fin.last n := fun h => hi (by rw [← σ.apply_symm_apply i, h, hσ])
      simp [hi, hM0 _ this]
  have hQl : ∀ i, Q i (Fin.last n) =
      if i = Fin.last n then L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n)
      else 0 := by
    intro i
    rw [hQ, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by simp [hCl k, hk]) (by simp), hCl (Fin.last n)]
    by_cases hi : i = Fin.last n
    · subst hi
      simp
    · simp [hi, hLinv0 i hi]
  have hsq : (L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n)) ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by simp [hQl k, hk]) (by simp), Matrix.transpose_apply, hQl,
      Matrix.one_apply_eq] at this
    simpa [sq] using this
  have hpos : 0 < L⁻¹ (Fin.last n) (Fin.last n) := by
    have := hLp (Fin.last n)
    by_contra hneg
    have := not_lt.1 hneg
    nlinarith
  have h1 : L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n) = 1 := by
    have hp : 0 < L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n) :=
      mul_pos hpos (hMp _)
    nlinarith
  have hMLl : M (Fin.last n) (Fin.last n) = L (Fin.last n) (Fin.last n) := by
    have : L⁻¹ (Fin.last n) (Fin.last n) *
        (M (Fin.last n) (Fin.last n) - L (Fin.last n) (Fin.last n)) = 0 := by
      linear_combination h1 - hLll
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨fun a => ?_, fun b => ?_⟩
  · by_cases ha : a = Fin.last n
    · rw [ha, hσ, hMLl]
    · have hσa : σ a ≠ Fin.last n := fun h => ha (σ.injective (h.trans hσ.symm))
      rw [hM0 a ha, hL0 _ hσa]
  · have hQrow : ∀ j, Q (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j
        (Fin.last n) := by
      intro j
      have := congrFun (congrFun hQtQ j) (Fin.last n)
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
        (fun k _ hk => by simp [hQl k, hk]) (by simp), Matrix.transpose_apply, hQl] at this
      simpa [h1] using this
    have hCinv : C * M⁻¹.submatrix id σ.symm = 1 := by
      rw [hC, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.mul_nonsing_inv _ hMd, Matrix.submatrix_one_equiv]
    have hLQ : L⁻¹ = Q * M⁻¹.submatrix id σ.symm := by
      rw [hQ, Matrix.mul_assoc, hCinv, Matrix.mul_one]
    rw [hLQ, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by rw [hQrow k, Matrix.one_apply_ne hk, zero_mul]) (by simp), hQrow,
      Matrix.one_apply_eq, one_mul]
    simp

/-! ### Dynamic factor models (§15.30) -/

/-- Hansen, (15.35), p. 543 (corrected): the distributed lag `Λ(L)F_t = Σ_{j=0}^ℓ Λ_jF_{t−j}`
is a static loading on the stacked factor `F̄_t = (F_t′, …, F_{t−ℓ}′)′`:
`Λ(L)F_t = Λ̄F̄_t` with `Λ̄ = (Λ_0, Λ_1, …, Λ_ℓ)`, a `k × r(ℓ+1)` matrix. Hansen writes
`(Λ_1, …, Λ_ℓ)`, omitting the contemporaneous loading `Λ_0` (the stacked vector has `ℓ + 1`
blocks). -/
theorem eq_15_35 {k r : Type*} [Fintype r] (ℓ : ℕ) (Lam : ℕ → Matrix k r ℝ)
    (F : ℤ → r → ℝ) (t : ℤ) :
    ∑ j ∈ Finset.range (ℓ + 1), Lam j *ᵥ F (t - j) =
      (Matrix.of fun a (s : Fin (ℓ + 1) × r) => Lam s.1 a s.2) *ᵥ
        fun s => F (t - (s.1 : ℕ)) s.2 := by
  ext a
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun j => (Lam j *ᵥ F (t - j)) a)]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]

/-- Hansen, §15.30, p. 543: the coefficients `H_n = Σ_{i+j=n} C_jΛD_i` of the product
`C(L)ΛD(L)` of finite lag polynomials `C(L) = Σ_{j≤p} C_jL^j` and `D(L) = Σ_{i≤q} D_iL^i`. -/
noncomputable def dfmH {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) (n : ℕ) : Matrix k r ℝ :=
  ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
    if i + j = n then C j * Lam * D i else 0

/-- Hansen, §15.30, p. 543: with `X_t = ΛF_t + u_t` (15.32), `F_t = D(L)v_t` and
`C(L)u_t = e_t` (finite lag polynomials, `D(L)` standing for `A(L)⁻¹` of (15.33) and `C(L)` for
`B(L)` of (15.34)), `C(L)X_t = C(L)ΛD(L)v_t + e_t = Σ_n H_nv_{t−n} + e_t`. -/
theorem svar_dfm_lag {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) {X u e : ℤ → k → ℝ} {F v : ℤ → r → ℝ}
    (hX : ∀ t, X t = Lam *ᵥ F t + u t)
    (hF : ∀ t, F t = ∑ i ∈ Finset.range (q + 1), D i *ᵥ v (t - i))
    (hu : ∀ t, ∑ j ∈ Finset.range (p + 1), C j *ᵥ u (t - j) = e t) (t : ℤ) :
    ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      ∑ n ∈ Finset.range (p + q + 1), dfmH p q C Lam D n *ᵥ v (t - n) + e t := by
  have hL : ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
        (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) + e t := by
    rw [← hu t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX, Matrix.mulVec_add, hF, Matrix.mulVec_sum, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 2
    push_cast
    ring
  have hR : ∑ n ∈ Finset.range (p + q + 1), dfmH p q C Lam D n *ᵥ v (t - n) =
      ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
        (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) := by
    simp only [dfmH, Matrix.sum_mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmem : i + j ∈ Finset.range (p + q + 1) := by
      simp only [Finset.mem_range] at hi hj ⊢
      omega
    have hite : ∀ n : ℕ, (if i + j = n then C j * Lam * D i else 0) *ᵥ v (t - n) =
        if i + j = n then (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) else 0 := by
      intro n
      split_ifs with h
      · subst h
        rfl
      · simp
    simp only [hite]
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [hL, hR]

/-- Hansen, (15.36), p. 543 (corrected): the static form of the dynamic factor model,
`C(L)X_t = HV_t + e_t` with `V_t = (v_t′, …, v_{t−p−q}′)′` stacking `p + q + 1` lags and
`H = (H_0, …, H_{p+q})`, a `k × r(p+q+1)` matrix (Hansen writes `k × rℓ` for a lag polynomial
`Λ(L)` with `ℓ` lags; the stacked vector has `ℓ + 1` blocks). -/
theorem eq_15_36 {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) {X u e : ℤ → k → ℝ} {F v : ℤ → r → ℝ}
    (hX : ∀ t, X t = Lam *ᵥ F t + u t)
    (hF : ∀ t, F t = ∑ i ∈ Finset.range (q + 1), D i *ᵥ v (t - i))
    (hu : ∀ t, ∑ j ∈ Finset.range (p + 1), C j *ᵥ u (t - j) = e t) (t : ℤ) :
    ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      (Matrix.of fun a (s : Fin (p + q + 1) × r) => dfmH p q C Lam D s.1 a s.2) *ᵥ
        (fun s => v (t - (s.1 : ℕ)) s.2) + e t := by
  rw [svar_dfm_lag p q C Lam D hX hF hu t, eq_15_35]

end Hansen.MultivariateTimeSeries
