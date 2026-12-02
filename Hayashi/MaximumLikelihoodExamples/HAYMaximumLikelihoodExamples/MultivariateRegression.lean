/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Calculus
import EMFMatrixAlgebra.Loewner
import EMFMatrixAlgebra.Eigen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian multivariate regression (Hayashi, §8.4, pp. 521–526)

The model `y_t = Π₀'x_t + v_t` (`M` equations, `K` common regressors), `v_t | x_t ~ N(0, Ω₀)`,
in data-matrix form: `Y` (`n × M`, rows `y_t'`), `X` (`n × K`, rows `x_t'`), `Π` (`K × M`), so
that row `t` of `Y − XΠ` is `(y_t − Π'x_t)'`.

* `eq_8_4_5`: the GMM/OLS estimator `Π̂ = (Σx_tx_t')⁻¹Σx_ty_t'`, column by column OLS.
* `mvrLogF`, `eq_8_4_6_7`: the Gaussian log density; `eq_8_4_8`, `eq_8_4_9` (Review Question
  8.4.1), `eq_8_4_11`: the objective in trace form `Qₙ = −(M/2)log(2π) + ½log|Ω⁻¹| −
  ½tr[Ω⁻¹Ω̂(Π)]`, `Ω̂(Π) = (1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'` ((8.4.10)).
* `mvr_logdet_trace` (p. 524, "An Inequality Involving Trace and Determinant"): for `A, B > 0`,
  `log|A| − tr(AB)` is maximised **uniquely** by `A = B⁻¹` (the maximum value is F1's
  `calc_logdet_trace_max`; uniqueness is new here, via `mvr_eq_one_of_logdet_trace`).
* `mvr_det_add_strict`: `|A + B| ≥ |A|` for `A > 0`, `B ≥ 0` (F1 `loewner_det_mono`), with equality
  only if `B = 0`.
* `eq_8_4_12_step1`, `eq_8_4_13`: for fixed `Π`, `Qₙ(Π, ·)` is uniquely maximised at `Ω̂(Π)`;
  the concentrated log likelihood is `−(M/2)log(2π) − ½log|Ω̂(Π)| − M/2`.
* `mvr_omegaHat_decomp`, `eq_8_4_14`: `Ω̂(Π) = Ω̂(Π̂) + (Π̂ − Π)'(X'X/n)(Π̂ − Π)`, so `|Ω̂(Π)|` is
  minimised by `Π̂` (Analytical Exercise 1), uniquely when `X'X` is nonsingular.
* `mvr_ml_eq_ols` (pp. 524–525): ML = OLS, `(Π̂, Ω̂(Π̂))` is the unique maximiser of `Qₙ` over
  `{(Π, Ω) : Ω symmetric positive definite}`; `mvr_ml_eq_ols_instance`: non-vacuity.

The Gaussian density (8.4.6) is the formula as printed (Mathlib has the multivariate Gaussian law
but not its Lebesgue density); see corrections.
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-! ### The likelihood -/

omit [Fintype M] [DecidableEq M] in
/-- **Hayashi, (8.4.4)–(8.4.5)**, p. 522: the GMM (OLS) estimator
`Π̂ = ((1/n)Σx_tx_t')⁻¹((1/n)Σx_ty_t') = (X'X)⁻¹X'Y`; its column `m` is the OLS coefficient
`π̂_m = (X'X)⁻¹X'y_m` of equation `m`. -/
theorem eq_8_4_5 {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) K ℝ) (Y : Matrix (Fin n) M ℝ)
    (hX : (Xᵀ * X).det ≠ 0) :
    ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * ((n : ℝ)⁻¹ • (Xᵀ * Y)) = (Xᵀ * X)⁻¹ * (Xᵀ * Y) ∧
      ∀ m, ((Xᵀ * X)⁻¹ * (Xᵀ * Y)).col m = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y.col m) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  refine ⟨?_, fun m => ?_⟩
  · have h := Matrix.inv_smul' (Xᵀ * X) (Units.mk0 ((n : ℝ)⁻¹) hn') (isUnit_iff_ne_zero.2 hX)
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] at h
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), one_smul]
  · ext k
    simp [col, mulVec, dotProduct, Matrix.mul_apply]

/-- Hayashi, (8.4.10), p. 523:
`Ω̂(Π) = (1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)' = (1/n)(Y − XΠ)'(Y − XΠ)`. -/
noncomputable def mvrOmegaHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) : Matrix M M ℝ :=
  (n : ℝ)⁻¹ • ((Y - X * Pm)ᵀ * (Y - X * Pm))

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- Row `t` of `Y − XΠ` is `y_t − Π'x_t`. -/
theorem mvr_resid_row {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (t : Fin n) : (Y - X * Pm) t = Y t - Pmᵀ *ᵥ X t := by
  ext m
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.4.10)**, p. 523: entry by entry,
`Ω̂(Π)ᵢⱼ = (1/n)Σ_t (y_t − Π'x_t)ᵢ(y_t − Π'x_t)ⱼ`. -/
theorem eq_8_4_10 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (i j : M) :
    mvrOmegaHat Y X Pm i j =
      (n : ℝ)⁻¹ * ∑ t, (Y t - Pmᵀ *ᵥ X t) i * (Y t - Pmᵀ *ᵥ X t) j := by
  simp only [mvrOmegaHat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mvr_resid_row]

/-- Hayashi, (8.4.6), p. 523: the `N(Π'x, Ω)` density
`(2π)^{−M/2}|Ω|^{−1/2}exp[−½(y − Π'x)'Ω⁻¹(y − Π'x)]`. -/
noncomputable def mvrDens (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card M : ℝ) / 2) * Om.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2) * ((y - Pmᵀ *ᵥ x) ⬝ᵥ (Om⁻¹ *ᵥ (y - Pmᵀ *ᵥ x))))

/-- Hayashi, (8.4.7), p. 523: the log conditional likelihood for observation `t`,
`−(M/2)log(2π) + ½log(|Ω⁻¹|) − ½(y − Π'x)'Ω⁻¹(y − Π'x)`. -/
noncomputable def mvrLogF (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2) * Real.log Om⁻¹.det -
    (1 / 2) * ((y - Pmᵀ *ᵥ x) ⬝ᵥ (Om⁻¹ *ᵥ (y - Pmᵀ *ᵥ x)))

omit [DecidableEq K] in
/-- **Hayashi, (8.4.6)–(8.4.7)**, p. 523: for `Ω > 0` the log of the density (8.4.6) is (8.4.7),
using `−log|Ω| = log|Ω⁻¹|`. -/
theorem eq_8_4_6_7 (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) {Om : Matrix M M ℝ}
    (hOm : Om.PosDef) : Real.log (mvrDens y x Pm Om) = mvrLogF y x Pm Om ∧
      -Real.log Om.det = Real.log Om⁻¹.det := by
  have hd := hOm.det_pos
  have hinv : Real.log Om⁻¹.det = -Real.log Om.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  refine ⟨?_, hinv.symm⟩
  rw [mvrDens, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hd, Real.log_exp, mvrLogF, hinv]
  ring

/-- Hayashi, (8.4.8), p. 523: the objective `Qₙ(Π, Ω) = (1/n)Σ_t log f(y_t | x_t; Π, Ω)`. -/
noncomputable def mvrQ {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, mvrLogF (Y t) (X t) Pm Om

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.4.9)** (Review Question 8.4.1, pp. 525–526):
`(1/(2n))Σ(y_t − Π'x_t)'Ω⁻¹(y_t − Π'x_t) = ½tr[Ω⁻¹Ω̂(Π)]` (scalar = its trace,
`tr(AB) = tr(BA)`). -/
theorem eq_8_4_9 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ) (Pm : Matrix K M ℝ)
    (A : Matrix M M ℝ) :
    (2 * n : ℝ)⁻¹ * ∑ t, (Y t - Pmᵀ *ᵥ X t) ⬝ᵥ (A *ᵥ (Y t - Pmᵀ *ᵥ X t)) =
      (1 / 2) * (A * mvrOmegaHat Y X Pm).trace := by
  set V := Y - X * Pm
  have hv : ∀ t, Y t - Pmᵀ *ᵥ X t = V t := fun t => (mvr_resid_row Y X Pm t).symm
  simp only [hv]
  have hR : (A * mvrOmegaHat Y X Pm).trace =
      (n : ℝ)⁻¹ * ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
    rw [mvrOmegaHat, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, V]
  have hL : ∑ t, V t ⬝ᵥ (A *ᵥ V t) = ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
    calc ∑ t, V t ⬝ᵥ (A *ᵥ V t) = ∑ t, ∑ i, ∑ j, V t i * (A i j * V t j) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ = ∑ i, ∑ t, ∑ j, V t i * (A i j * V t j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ t, V t i * (A i j * V t j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun t _ => by ring
  rw [hR, hL, mul_inv]
  ring

omit [DecidableEq K] in
/-- **Hayashi, (8.4.11)**, p. 523: `Qₙ(Π, Ω) = −(M/2)log(2π) + ½log(|Ω⁻¹|) − ½tr[Ω⁻¹Ω̂(Π)]`. -/
theorem eq_8_4_11 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) :
    mvrQ Y X Pm Om = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) +
      (1 / 2) * Real.log Om⁻¹.det - (1 / 2) * (Om⁻¹ * mvrOmegaHat Y X Pm).trace := by
  rw [← eq_8_4_9, mvrQ]
  simp only [mvrLogF, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### The trace–determinant inequality -/

/-- A positive definite `C` with `log|C| − tr C = −card` is the identity (all eigenvalues equal
one, since `log λ ≤ λ − 1` with equality only at `λ = 1`). -/
theorem mvr_eq_one_of_logdet_trace {C : Matrix M M ℝ} (hC : C.PosDef)
    (h : Real.log C.det - C.trace = -(Fintype.card M : ℝ)) : C = 1 := by
  have hH := hC.isHermitian
  rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues] at h
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [Real.log_prod (fun i _ => (hC.eigenvalues_pos i).ne'), ← Finset.sum_sub_distrib] at h
  have hle : ∀ i ∈ Finset.univ, Real.log (hH.eigenvalues i) - hH.eigenvalues i ≤ -1 :=
    fun i _ => by linarith [Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)]
  have hsum : ∑ i, (Real.log (hH.eigenvalues i) - hH.eigenvalues i) = ∑ _i : M, (-1 : ℝ) := by
    rw [h]
    simp
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  have h1 : ∀ i, hH.eigenvalues i = 1 := fun i => by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (hC.eigenvalues_pos i) hne
    linarith [heq i (Finset.mem_univ i)]
  have hdiag : diagonal hH.eigenvalues = 1 := by
    rw [show hH.eigenvalues = fun _ => (1 : ℝ) from funext h1]
    exact diagonal_one
  rw [(theorem_A_3 hH).1, hdiag, Matrix.mul_one]
  exact (eigen_H_orthonormal hH).2

/-- **Hayashi, p. 524** ("An Inequality Involving Trace and Determinant"; Johansen's Lemma A.6,
Magnus–Neudecker): for symmetric positive definite `A` and `B`,
`f(A) = log(|A|) − tr(AB)` is maximised uniquely by `A = B⁻¹`. The maximal value
`−log|B| − M` is F1's `calc_logdet_trace_max`; uniqueness is new here. -/
theorem mvr_logdet_trace {B : Matrix M M ℝ} (hB : B.PosDef) :
    IsGreatest {v | ∃ A : Matrix M M ℝ, A.PosDef ∧ v = Real.log A.det - (A * B).trace}
        (Real.log B⁻¹.det - (B⁻¹ * B).trace) ∧
      ∀ A : Matrix M M ℝ, A.PosDef →
        Real.log A.det - (A * B).trace = Real.log B⁻¹.det - (B⁻¹ * B).trace → A = B⁻¹ := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hval : Real.log B⁻¹.det - (B⁻¹ * B).trace = -Real.log B.det - Fintype.card M := by
    rw [nonsing_inv_mul B hBu, trace_one, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [hval]
  refine ⟨calc_logdet_trace_max hB, fun A hA hA' => ?_⟩
  have hBh := hB.isHermitian
  set S := psdSqrt hBh with hS
  have hSt : Sᵀ = S := loewner_sqrt_transpose hBh
  have hSS : S * S = B := loewner_sqrt_mul_self hB.posSemidef
  have hSdet : S.det ≠ 0 := loewner_sqrt_det_ne_zero hB
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
  have hC : (S * A * S).PosDef := by
    have := hA.conjTranspose_mul_mul_same (B := S) ?_
    · rwa [conjTranspose_eq_transpose_of_trivial, hSt] at this
    · exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hSu)
  have htr : (A * B).trace = (S * A * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have hdet : (S * A * S).det = A.det * B.det := by
    rw [det_mul, det_mul, ← hSS, det_mul]
    ring
  have hlog : Real.log (S * A * S).det = Real.log A.det + Real.log B.det := by
    rw [hdet, Real.log_mul hA.det_pos.ne' hB.det_pos.ne']
  have h1 : S * A * S = 1 := mvr_eq_one_of_logdet_trace hC (by rw [hlog, ← htr]; linarith)
  have hA1 : A = S⁻¹ * S⁻¹ := by
    calc A = S⁻¹ * (S * A * S) * S⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul,
            Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.mul_one]
      _ = S⁻¹ * S⁻¹ := by rw [h1, Matrix.mul_one]
  rw [hA1, ← hSS, Matrix.mul_inv_rev]

/-- Hayashi, Analytical Exercise 1, p. 552 ("Let `A` and `B` be two positive semidefinite
matrices of the same size. Then `|A + B| ≥ |A|`"), from F1's `loewner_det_mono` for `A > 0`, and
`|A| = 0 ≤ |A + B|` otherwise. -/
theorem mvr_det_add_le {A B : Matrix M M ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  by_cases hApd : A.PosDef
  · exact loewner_det_mono hApd (by rwa [add_sub_cancel_left])
  · have h0 : A.det = 0 := by
      by_contra h
      exact hApd (hA.posDef_iff_det_ne_zero.2 h)
    rw [h0]
    exact (hA.add hB).det_nonneg

/-- The strict form used in Analytical Exercise 3(c), p. 554: for `A > 0` and `B ≥ 0`,
`|A + B| = |A|` only if `B = 0`. -/
theorem mvr_det_add_strict {A B : Matrix M M ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (h : (A + B).det = A.det) : B = 0 := by
  have hAh := hA.isHermitian
  set S := psdSqrt hAh with hS
  have hSt : Sᵀ = S := loewner_sqrt_transpose hAh
  have hSS : S * S = A := loewner_sqrt_mul_self hA.posSemidef
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr (loewner_sqrt_det_ne_zero hA)
  set G := S⁻¹ * B * S⁻¹ with hG
  have hGpsd : G.PosSemidef := by
    have := hB.conjTranspose_mul_mul_same S⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSt] at this
  have hAB : A + B = S * (1 + G) * S := by
    rw [hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ hSu, Matrix.mul_one]
  have hdet1 : (1 + G).det = 1 := by
    have hA' : (S * S).det ≠ 0 := by rw [hSS]; exact hA.det_pos.ne'
    rw [hAB, det_mul, det_mul, ← hSS, det_mul] at h
    have : S.det * S.det ≠ 0 := by rwa [← det_mul]
    have h' : (1 + G).det * (S.det * S.det) = 1 * (S.det * S.det) := by linear_combination h
    exact mul_right_cancel₀ this h'
  have hGh := hGpsd.isHermitian
  obtain ⟨hdec, -⟩ := theorem_A_3 hGh
  obtain ⟨hHH, hHH'⟩ := eigen_H_orthonormal hGh
  set H := eigenH hGh
  have h1G : 1 + G = H * diagonal (fun i => 1 + hGh.eigenvalues i) * Hᵀ := by
    conv_lhs => rw [hdec, ← hHH']
    rw [show diagonal (fun i => 1 + hGh.eigenvalues i) = 1 + diagonal hGh.eigenvalues by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij, one_apply]]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hprod : ∏ i, (1 + hGh.eigenvalues i) = 1 := by
    rw [h1G, det_mul, det_mul, det_diagonal] at hdet1
    have hH1 : H.det * Hᵀ.det = 1 := by rw [← det_mul, hHH', det_one]
    linear_combination hdet1 - (∏ i, (1 + hGh.eigenvalues i)) * hH1
  have hpos : ∀ i, 0 < 1 + hGh.eigenvalues i := fun i => by
    linarith [hGpsd.eigenvalues_nonneg i]
  have hlog : ∑ i, Real.log (1 + hGh.eigenvalues i) = 0 := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), hprod, Real.log_one]
  have hz : ∀ i, hGh.eigenvalues i = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Real.log_nonneg (by linarith [hGpsd.eigenvalues_nonneg i]))).1 hlog i (Finset.mem_univ i)
    have := Real.eq_one_of_pos_of_log_eq_zero (hpos i) h0
    linarith
  have hG0 : G = 0 := by
    rw [hdec, show hGh.eigenvalues = fun _ => 0 from funext hz, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul]
  calc B = S * G * S := by
        rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul,
          Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.mul_one]
    _ = 0 := by rw [hG0, Matrix.mul_zero, Matrix.zero_mul]

/-- Hayashi, Analytical Exercise 3(c), p. 554 (needed hypothesis): the strict form of
`|A + B| ≥ |A|` (equality only if `B = 0`) requires `A` positive definite; for positive
semidefinite `A = B = diag(1, 0)`, `|A + B| = |A| = 0` with `B ≠ 0`. -/
theorem mvr_det_add_strict_needs_posDef :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef ∧ B.PosSemidef ∧ B ≠ 0 ∧
      (A + B).det = A.det := by
  refine ⟨diagonal ![1, 0], diagonal ![1, 0],
    PosSemidef.diagonal fun i => by fin_cases i <;> simp,
    PosSemidef.diagonal fun i => by fin_cases i <;> simp, fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp at this
  · rw [diagonal_add, det_diagonal, det_diagonal]
    simp [Fin.prod_univ_two]

/-! ### Maximising the likelihood: ML = OLS -/

/-- The OLS (GMM) estimator `Π̂ = (X'X)⁻¹X'Y` of (8.4.5). -/
noncomputable def mvrPiHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ) :
    Matrix K M ℝ :=
  (Xᵀ * X)⁻¹ * (Xᵀ * Y)

omit [Fintype M] [DecidableEq M] in
/-- The normal equations `X'(Y − XΠ̂) = 0` (`Σx_tv̂_t' = 0`). -/
theorem mvr_normal_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) : Xᵀ * (Y - X * mvrPiHat Y X) = 0 := by
  rw [Matrix.mul_sub, mvrPiHat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul, sub_self]

omit [Fintype M] [DecidableEq M] in
/-- Hayashi, Analytical Exercise 1, p. 551 ("add and subtract"): with `v̂_t = y_t − Π̂'x_t`,
`Ω̂(Π) = Ω̂(Π̂) + (Π̂ − Π)'(X'X/n)(Π̂ − Π)`. -/
theorem mvr_omegaHat_decomp {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    mvrOmegaHat Y X Pm = mvrOmegaHat Y X (mvrPiHat Y X) +
      (n : ℝ)⁻¹ • ((mvrPiHat Y X - Pm)ᵀ * (Xᵀ * X) * (mvrPiHat Y X - Pm)) := by
  set V := Y - X * mvrPiHat Y X
  set D := mvrPiHat Y X - Pm
  have hN : Xᵀ * V = 0 := mvr_normal_eq Y X hX
  have hN' : Vᵀ * X = 0 := by rw [← transpose_transpose X, ← transpose_mul, hN, transpose_zero]
  have e : Y - X * Pm = V + X * D := by
    simp only [V, D, Matrix.mul_sub]
    abel
  rw [mvrOmegaHat, mvrOmegaHat, e, ← smul_add]
  congr 1
  rw [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc Vᵀ, hN', Matrix.zero_mul, Matrix.mul_assoc Dᵀ Xᵀ V, hN, Matrix.mul_zero]
  simp only [V, zero_add, add_zero, Matrix.mul_assoc]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `Ω̂(Π)` is positive semidefinite (a Gram matrix). -/
theorem mvr_omegaHat_psd [Finite M] {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) : (mvrOmegaHat Y X Pm).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Y - X * Pm)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by positivity)

omit [DecidableEq K] in
/-- **Hayashi, (8.4.12)**, Step 1, p. 524: for fixed `Π` with `Ω̂(Π)` positive definite, the
objective `Qₙ(Π, Ω)` (over symmetric positive definite `Ω`) is maximised uniquely by
`Ω = Ω̂(Π)` (`mvr_logdet_trace` with `A = Ω⁻¹`, `B = Ω̂(Π)`). -/
theorem eq_8_4_12_step1 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (hB : (mvrOmegaHat Y X Pm).PosDef) {Om : Matrix M M ℝ}
    (hOm : Om.PosDef) :
    mvrQ Y X Pm Om ≤ mvrQ Y X Pm (mvrOmegaHat Y X Pm) ∧
      (mvrQ Y X Pm Om = mvrQ Y X Pm (mvrOmegaHat Y X Pm) → Om = mvrOmegaHat Y X Pm) := by
  obtain ⟨hmax, huniq⟩ := mvr_logdet_trace hB
  have hle := hmax.2 ⟨Om⁻¹, hOm.inv, rfl⟩
  rw [eq_8_4_11 hn, eq_8_4_11 hn]
  refine ⟨by linarith, fun he => ?_⟩
  have h1 : Om⁻¹ = (mvrOmegaHat Y X Pm)⁻¹ := huniq _ hOm.inv (by linarith)
  have hu1 : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm.det_pos.ne'
  have hu2 : IsUnit (mvrOmegaHat Y X Pm).det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  rw [← nonsing_inv_nonsing_inv Om hu1, h1, nonsing_inv_nonsing_inv _ hu2]

omit [DecidableEq K] in
/-- **Hayashi, (8.4.13)**, p. 525: the concentrated log likelihood
`Qₙ*(Π) = Qₙ(Π, Ω̂(Π)) = −(M/2)log(2π) − ½log(|Ω̂(Π)|) − M/2`. -/
theorem eq_8_4_13 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (hB : (mvrOmegaHat Y X Pm).PosDef) :
    mvrQ Y X Pm (mvrOmegaHat Y X Pm) = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log (mvrOmegaHat Y X Pm).det - (Fintype.card M : ℝ) / 2 := by
  have hu : IsUnit (mvrOmegaHat Y X Pm).det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  rw [eq_8_4_11 hn, nonsing_inv_mul _ hu, trace_one, det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_inv]
  ring

/-- **Hayashi, (8.4.14)** and Analytical Exercise 1, pp. 525 and 551: `|Ω̂(Π)| ≥ |Ω̂(Π̂)|` for every
`Π`, so the OLS `Π̂` minimises `|Ω̂(Π)|`; when `Ω̂(Π̂)` is positive definite the minimiser is
unique. -/
theorem eq_8_4_14 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤ (mvrOmegaHat Y X Pm).det ∧
      ((mvrOmegaHat Y X (mvrPiHat Y X)).PosDef →
        (mvrOmegaHat Y X Pm).det = (mvrOmegaHat Y X (mvrPiHat Y X)).det →
        Pm = mvrPiHat Y X) := by
  set D := mvrPiHat Y X - Pm
  have hpsd : ((n : ℝ)⁻¹ • (Dᵀ * (Xᵀ * X) * D)).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (X * D)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ] at h
    rw [Matrix.mul_assoc]
    exact h.smul (by positivity)
  rw [mvr_omegaHat_decomp Y X hX Pm]
  refine ⟨mvr_det_add_le (mvr_omegaHat_psd Y X _) hpsd, fun hpd he => ?_⟩
  have h0 := mvr_det_add_strict hpd hpsd he
  by_cases hn : (n : ℝ)⁻¹ = 0
  · -- `n = 0`: then `X'X` is the zero `K × K` matrix, nonsingular only if `K` is empty
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    have hK : IsEmpty K := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨k⟩ := hne
      apply hX
      have hz : Xᵀ * X = 0 := by ext i j; simp [Matrix.mul_apply]
      have : Nonempty K := ⟨k⟩
      rw [hz, det_zero]
    ext k m
    exact isEmptyElim k
  · rw [smul_eq_zero_iff_right hn] at h0
    have hXD : X * D = 0 := by
      have h' : (X * D)ᴴ * (X * D) = 0 := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc]
        exact h0
      exact conjTranspose_mul_self_eq_zero.1 h'
    have hD : D = 0 := by
      have : (Xᵀ * X)⁻¹ * (Xᵀ * (X * D)) = D := by
        rw [← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hX),
          Matrix.one_mul]
      rw [← this, hXD, Matrix.mul_zero, Matrix.mul_zero]
    exact (sub_eq_zero.1 hD).symm

/-- **Hayashi, §8.4, "Maximizing the Likelihood Function"** (pp. 524–525): ML = OLS. If `n ≥ 1`,
`X'X` is nonsingular and `Ω̂(Π̂)` is positive definite, then `(Π̂, Ω̂(Π̂))` maximises
`Qₙ(Π, Ω)` over `{(Π, Ω) : Ω symmetric positive definite}` ((8.4.12)), and it is the unique
maximiser. -/
theorem mvr_ml_eq_ols {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hpd : (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef) :
    (∀ (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ), Om.PosDef →
      mvrQ Y X Pm Om ≤ mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X))) ∧
    ∀ (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ), Om.PosDef →
      mvrQ Y X Pm Om = mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) →
      Pm = mvrPiHat Y X ∧ Om = mvrOmegaHat Y X (mvrPiHat Y X) := by
  have hpdPi : ∀ Pm, (mvrOmegaHat Y X Pm).PosDef := fun Pm => by
    rw [mvr_omegaHat_decomp Y X hX Pm]
    refine loewner_posDef_add hpd ?_
    have h := posSemidef_conjTranspose_mul_self (X * (mvrPiHat Y X - Pm))
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ] at h
    rw [Matrix.mul_assoc]
    exact h.smul (by positivity)
  have hdet : ∀ Pm, Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤
      Real.log (mvrOmegaHat Y X Pm).det := fun Pm =>
    Real.log_le_log hpd.det_pos (eq_8_4_14 Y X hX Pm).1
  refine ⟨fun Pm Om hOm => ?_, fun Pm Om hOm he => ?_⟩
  · have h1 := (eq_8_4_12_step1 hn Y X Pm (hpdPi Pm) hOm).1
    rw [eq_8_4_13 hn Y X Pm (hpdPi Pm)] at h1
    rw [eq_8_4_13 hn Y X _ hpd]
    linarith [hdet Pm]
  · obtain ⟨h1, h1u⟩ := eq_8_4_12_step1 hn Y X Pm (hpdPi Pm) hOm
    rw [eq_8_4_13 hn Y X Pm (hpdPi Pm)] at h1 h1u
    rw [eq_8_4_13 hn Y X _ hpd] at he
    have hlog : Real.log (mvrOmegaHat Y X Pm).det =
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det := by linarith [hdet Pm]
    have hdeq := Real.log_injOn_pos (hpdPi Pm).det_pos hpd.det_pos hlog
    have hPm := (eq_8_4_14 Y X hX Pm).2 hpd hdeq
    refine ⟨hPm, ?_⟩
    rw [← hPm]
    exact h1u (by rw [hlog]; exact he)

/-- Non-vacuity of `mvr_ml_eq_ols`: one equation, an intercept, `n = 2`, `y = (1, −1)'`:
`X'X = 2`, `Π̂ = 0`, `Ω̂(Π̂) = 1`. -/
theorem mvr_ml_eq_ols_instance :
    ∃ (Y : Matrix (Fin 2) (Fin 1) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      (Xᵀ * X).det ≠ 0 ∧ (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef := by
  set X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  set Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun t _ => if t = 0 then 1 else -1
  have hXY : Xᵀ * Y = 0 := by
    ext i j
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hPi : mvrPiHat Y X = 0 := by rw [mvrPiHat, hXY, Matrix.mul_zero]
  have hO : mvrOmegaHat Y X (mvrPiHat Y X) = 1 := by
    rw [hPi]
    ext i j
    fin_cases i
    fin_cases j
    simp [mvrOmegaHat, X, Y, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨Y, X, ?_, by rw [hO]; exact PosDef.one⟩
  rw [Matrix.det_unique]
  simp [X, Matrix.mul_apply]

end Hayashi.MaximumLikelihoodExamples
