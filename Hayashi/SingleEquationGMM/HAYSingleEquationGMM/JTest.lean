/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Efficiency

/-!
# Hansen's test of overidentifying restrictions

Hayashi, *Econometrics* (2000), §3.6, pp. 217–218, with Analytical Exercises 5–6 (p. 246) and
Review Questions 3.6.1–3.6.2 (p. 221).

Proved:
* (3.6.1): `J(δ, Ŝ⁻¹) = n ḡ'Ŝ⁻¹ḡ →d χ²(K)` (`eq_3_6_1`);
* **Analytical Exercise 5**: (a) `gₙ(δ̂(Ŝ⁻¹)) = B̂ḡ`, `B̂ = I_K − S_xz(S_xz'Ŝ⁻¹S_xz)⁻¹S_xz'Ŝ⁻¹`,
  and (3.6.2) (`exercise_3_5_a`, `eq_3_6_2`); (b) with `C'C = Ŝ⁻¹`, `A = CS_xz`:
  `B̂'Ŝ⁻¹B̂ = C'MC`, `M = I_K − A(A'A)⁻¹A'` symmetric idempotent of rank `K − L`
  (`exercise_3_5_b`); (c) `v = √n Ĉḡ →d N(0, I_K)` for `Ĉ →p C₀`, `C₀'C₀ = S⁻¹`
  (`exercise_3_5_c`); (d) `J = v'Mv` (`exercise_3_5_d`), whose limit is `χ²(K − L)`;
* **Proposition 3.6** (Hansen's `J` test): under Assumptions 3.1–3.5 with `K > L` and a
  consistent `Ŝ`, `J(δ̂(Ŝ⁻¹), Ŝ⁻¹) →d χ²(K − L)` (`prop_3_6`); in fact for two different
  consistent estimators of `S` in the estimator and in the distance (**Review Question 3.6.1**,
  `review_3_6_1`). The limit law is identified through the whitening `C₀u ~ N(0, I)` of
  `u ~ N(0, S)` and F3's `gq_quadForm_idempotent` (`jtest_limit_law`);
* **Analytical Exercise 6** (`exercise_3_6`) and **Review Question 3.6.2** (`review_3_6_2`).

The book states the limit as `χ²(K − L)` without excluding `K = L`; there `J = 0` whenever
`S_xz` is nonsingular (Review Question 3.4.2) and `χ²(0)` would have to be read as the point mass
at `0`. Proposition 3.6 is proved for `K > L`.
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators
open scoped MatrixOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, (3.6.2), p. 218: `B = I_K − A(A'WA)⁻¹A'W` (with `A = S_xz`, `W = Ŝ⁻¹` it is `B̂`). -/
noncomputable def bMat (A : Matrix k l ℝ) (W : Matrix k k ℝ) : Matrix k k ℝ :=
  1 - A * (A.transpose * W * A)⁻¹ * A.transpose * W

/-- Hayashi, Proposition 3.6 (p. 217): Hansen's statistic
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n·gₙ(δ̂(Ŝ⁻¹))'Ŝ⁻¹gₙ(δ̂(Ŝ⁻¹))`, here with possibly different estimates `S̃` in the
estimator and `Ŝ` in the distance (Review Question 3.6.1); `jHansen y z x Ŝ Ŝ` is the book's. -/
noncomputable def jHansen (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gmmJ y z x (fun n ω => (Shat n ω)⁻¹) n ω (gmmEst y z x (fun n ω => (Stil n ω)⁻¹) n ω)

/-! ### Algebra -/

/-- `BA = 0` when `A'WA` is nonsingular. -/
theorem jtest_bMat_mul (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) : bMat A W * A = 0 := by
  rw [bMat, Matrix.sub_mul, Matrix.one_mul]
  have : A * (A.transpose * W * A)⁻¹ * A.transpose * W * A =
      A * ((A.transpose * W * A)⁻¹ * A.transpose * W * A) := by simp only [Matrix.mul_assoc]
  rw [this, galg_M_mul A W hQ, Matrix.mul_one, sub_self]

/-- Hayashi, **Analytical Exercise 5(a)** (p. 246), algebra: the residual moments at the GMM
estimator are `b − Aδ̂ = Bb`, and `= Bḡ` when `b = Aδ + ḡ` and `A'WA` is nonsingular. -/
theorem jtest_resid (A : Matrix k l ℝ) (W : Matrix k k ℝ) (hQ : (A.transpose * W * A).det ≠ 0)
    (δ : EuclideanSpace ℝ l) (g : EuclideanSpace ℝ k) :
    (mulVecE A δ + g) - mulVecE A (gmmCoef A W (mulVecE A δ + g)) = mulVecE (bMat A W) g := by
  have h1 : (mulVecE A δ + g) - mulVecE A (gmmCoef A W (mulVecE A δ + g)) =
      mulVecE (bMat A W) (mulVecE A δ + g) := by
    rw [gmmCoef, an_mulVecE_mulVecE, bMat, slutsky_mulVecE_sub, an_one_mulVecE]
    simp only [Matrix.mul_assoc]
  rw [h1, trin_mulVecE_add, an_mulVecE_mulVecE, jtest_bMat_mul A W hQ]
  simp [mulVecE]

omit mΩ in
/-- Hayashi, **Analytical Exercise 5(a)** (p. 246): on samples where `S_xz'Ŝ⁻¹S_xz` is
nonsingular, `gₙ(δ̂(Ŝ⁻¹)) = B̂ḡ`. -/
theorem exercise_3_5_a (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    gnG y z x n ω (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) := by
  rw [eq_3_4_2, gmmEst, eq_3_4_9 y z x δ n ω]
  exact jtest_resid _ _ hQ δ _

omit mΩ in
/-- Hayashi, (3.6.2), p. 218: `√n gₙ(δ̂(Ŝ⁻¹)) = B̂√nḡ` (when `S_xz'Ŝ⁻¹S_xz` is nonsingular). -/
theorem eq_3_6_2 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    √(n : ℝ) • gnG y z x n ω (gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (√(n : ℝ) • gbarG y z x δ n ω) := by
  rw [exercise_3_5_a y z x δ Shat n ω hQ, ols_mulVecE_smul]

/-- Hayashi, **Analytical Exercise 5(b)** (p. 246): if `C` is nonsingular with `C'C = W` (the
book's `W = Ŝ⁻¹`) and `A = CS_xz` has `A'A` nonsingular, then `B'WB = C'MC` with
`M = I_K − A(A'A)⁻¹A'` (F1's `annMat A`), and `M` is symmetric idempotent of rank `K − L`
("the rank of an idempotent matrix equals its trace"). -/
theorem exercise_3_5_b (Sxz : Matrix k l ℝ) {W C : Matrix k k ℝ} (hCC : C.transpose * C = W)
    (hA : ((C * Sxz).transpose * (C * Sxz)).det ≠ 0) :
    (bMat Sxz W).transpose * W * bMat Sxz W = C.transpose * annMat (C * Sxz) * C ∧
      (annMat (C * Sxz)).transpose = annMat (C * Sxz) ∧
      annMat (C * Sxz) * annMat (C * Sxz) = annMat (C * Sxz) ∧
      ((annMat (C * Sxz)).rank : ℝ) = Fintype.card k - Fintype.card l := by
  refine ⟨?_, idem_annMat_transpose _, idem_annMat_idempotent _ hA, idem_rank_annMat _ hA⟩
  have hQ : (C * Sxz).transpose * (C * Sxz) = Sxz.transpose * W * Sxz := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  -- `CB = MC`
  have hCB : C * bMat Sxz W = annMat (C * Sxz) * C := by
    rw [bMat, annMat, projMat, hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, ← hCC, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have h1 : (bMat Sxz W).transpose * W * bMat Sxz W =
      (C * bMat Sxz W).transpose * (C * bMat Sxz W) := by
    rw [Matrix.transpose_mul, ← hCC]
    simp only [Matrix.mul_assoc]
  rw [h1, hCB, Matrix.transpose_mul, idem_annMat_transpose]
  have h2 : C.transpose * annMat (C * Sxz) * (annMat (C * Sxz) * C) =
      C.transpose * (annMat (C * Sxz) * annMat (C * Sxz)) * C := by
    simp only [Matrix.mul_assoc]
  rw [h2, idem_annMat_idempotent _ hA]

omit [DecidableEq k] in
/-- `J` as a quadratic form in `√nḡ`: `n(Bg)'W(Bg) = (√n g)'(B'WB)(√n g)`. -/
theorem jtest_quad (B W : Matrix k k ℝ) (g : EuclideanSpace ℝ k) (n : ℕ) :
    (n : ℝ) * inner ℝ (mulVecE B g) (mulVecE W (mulVecE B g)) =
      inner ℝ (√(n : ℝ) • g) (mulVecE (B.transpose * W * B) (√(n : ℝ) • g)) := by
  rw [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg n), slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

/-! ### The limit law -/

/-- The limit law of Proposition 3.6: if `u ~ N(0, S)` with `S` positive definite, `C₀` is
nonsingular with `C₀'C₀ = S⁻¹`, and `M` is symmetric idempotent of rank `r ≥ 1`, then
`u'(C₀'MC₀)u ~ χ²(r)` (whitening `C₀u ~ N(0, I)` and F3's `gq_quadForm_idempotent`). -/
theorem jtest_limit_law {S C₀ M : Matrix k k ℝ} (hS : S.PosDef) (hC : C₀.det ≠ 0)
    (hCC : C₀.transpose * C₀ = S⁻¹) (hMt : M.transpose = M) (hMM : M * M = M)
    (hr : 0 < M.rank) :
    HasLaw (fun u : EuclideanSpace ℝ k => inner ℝ u (mulVecE (C₀.transpose * M * C₀) u))
      (chiSq M.rank) (multivariateGaussian 0 S) := by
  have hCu : IsUnit C₀.det := isUnit_iff_ne_zero.2 hC
  have hCi : IsUnit C₀⁻¹.det := Matrix.isUnit_nonsing_inv_det_iff.2 hCu
  have hSeq : S = C₀⁻¹ * C₀⁻¹.transpose := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hCC,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]
  have hw := gq_whitening (A := C₀⁻¹) hCi (e := id) (by rw [← hSeq]; exact HasLaw.id)
  rw [Matrix.nonsing_inv_nonsing_inv _ hCu] at hw
  have h := gq_quadForm_idempotent hw ((loewner_isHermitian_iff M).2 hMt) hMM hr
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [id, galg_inner_eq, mulVecE]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

/-! ### Proposition 3.6 -/

omit [DecidableEq l] in
/-- Hayashi, (3.6.1), p. 217: under Assumptions 3.1–3.5 and `Ŝ →p S`, the distance at the true
`δ`, `J(δ, Ŝ⁻¹) = n ḡ'Ŝ⁻¹ḡ = (√nḡ)'Ŝ⁻¹(√nḡ)`, is asymptotically `χ²(K)` (Lemma 2.4(d)). -/
theorem eq_3_6_1 [Nonempty k] [IsProbabilityMeasure (chiSq (Fintype.card k))]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (fun n ω => gmmJ y z x (fun n ω => (Shat n ω)⁻¹) n ω δ) atTop id
      (fun _ => P) (chiSq (Fintype.card k)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (Shat n ω)⁻¹ (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp (hSm n)).prodMk hv))))
      |>.aemeasurable
  have hW := test_wald_core (gset_smat_posDef h5) (gset_clt h h5.mds h5.g_sq) hS hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [gmmJ, gnG, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq l] in
/-- Hayashi, **Analytical Exercise 5(c)** (p. 246): if `Ĉ →p C₀` with `C₀` nonsingular and
`C₀'C₀ = S⁻¹`, then under Assumptions 3.1–3.5 `v = √n Ĉḡ →d N(0, I_K)`. -/
theorem exercise_3_5_c {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Chat : ℕ → Ω → Matrix k k ℝ} (hCm : ∀ n, Measurable (Chat n)) {C₀ : Matrix k k ℝ}
    (hC : PlimMat P Chat C₀) (hC₀ : C₀.det ≠ 0) (hCC : C₀.transpose * C₀ = (smatG P y z x δ)⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => mulVecE (Chat n ω) (√(n : ℝ) • gbarG y z x δ n ω))
      atTop id (fun _ => P) (multivariateGaussian 0 1) := by
  have hSpd := gset_smat_posDef h5
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (Chat n ω)
      (√(n : ℝ) • gbarG y z x δ n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hCm n).prodMk
      ((gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul
        (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hSpd.posSemidef (gset_clt h h5.mds h5.g_sq) hC hm
  have hCu : IsUnit C₀.det := isUnit_iff_ne_zero.2 hC₀
  have hCt : IsUnit C₀.transpose.det := by rwa [Matrix.det_transpose]
  have hI : C₀ * smatG P y z x δ * C₀.transpose = 1 := by
    have hSeq : smatG P y z x δ = C₀⁻¹ * C₀.transpose⁻¹ := by
      rw [← Matrix.mul_inv_rev, hCC,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hSpd.det_pos.ne')]
    rw [hSeq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCu, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hCt]
  rwa [hI] at h1

omit mΩ in
/-- Hayashi, **Analytical Exercise 5(d)** (p. 246): with `v = √n Cḡ` and `M` as in part (b),
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = v'Mv` (when `S_xz'Ŝ⁻¹S_xz` is nonsingular); its limit is `χ²(K − L)`
(`prop_3_6`). -/
theorem exercise_3_5_d (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω) {C : Matrix k k ℝ} (hCC : C.transpose * C = (Shat n ω)⁻¹)
    (hA : ((C * sxz x z n ω).transpose * (C * sxz x z n ω)).det ≠ 0) :
    jHansen y z x Shat Shat n ω =
      inner ℝ (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))
        (mulVecE (annMat (C * sxz x z n ω)) (mulVecE C (√(n : ℝ) • gbarG y z x δ n ω))) := by
  have hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0 := by
    have e : (C * sxz x z n ω).transpose * (C * sxz x z n ω) =
        (sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω := by
      rw [Matrix.transpose_mul, ← hCC]
      simp only [Matrix.mul_assoc]
    rwa [← e]
  obtain ⟨hb, -⟩ := exercise_3_5_b (sxz x z n ω) hCC hA
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, jtest_quad, hb, slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

/-- `N̂ = B̃'Ŝ⁻¹B̃`, the matrix of `J` as a quadratic form in `√nḡ`. -/
noncomputable def nHat (x : ℕ → Ω → EuclideanSpace ℝ k) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (Stil Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  (bMat (sxz x z n ω) (Stil n ω)⁻¹).transpose * (Shat n ω)⁻¹ * bMat (sxz x z n ω) (Stil n ω)⁻¹

/-- The core of Proposition 3.6: under Assumptions 3.1–3.4, with `S` and `Σ_xz'S⁻¹Σ_xz`
nonsingular and `S̃, Ŝ →p S`, `J(δ̂(S̃⁻¹), Ŝ⁻¹) − (√nḡ)'N̂(√nḡ) →p 0` (the difference vanishes
unless `S_xz'S̃⁻¹S_xz` is singular), `N̂ = B̃'Ŝ⁻¹B̃ →p N = B'S⁻¹B`, and `N̂` and `J` are
measurable. -/
theorem jtest_J_approx {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) {S : Matrix k k ℝ}
    (hSd : S.det ≠ 0) (hG : ((sigmaXZ P x z).transpose * S⁻¹ * sigmaXZ P x z).det ≠ 0)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil S) (hS : PlimMat P Shat S)
    (hSm : ∀ n, Measurable (Shat n)) (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInMeasure P (fun n ω => jHansen y z x Stil Shat n ω - inner ℝ
      (√(n : ℝ) • gbarG y z x δ n ω) (mulVecE (nHat x z Stil Shat n ω)
        (√(n : ℝ) • gbarG y z x δ n ω))) atTop 0 ∧
    PlimMat P (nHat x z Stil Shat) ((bMat (sigmaXZ P x z) S⁻¹).transpose * S⁻¹ *
      bMat (sigmaXZ P x z) S⁻¹) ∧
    (∀ n, Measurable (nHat x z Stil Shat n)) ∧ (∀ n, Measurable (jHansen y z x Stil Shat n)) := by
  set Sg := sigmaXZ P x z
  have hA := gset_plim_sxz h
  have hSi := cmt_plimMat_inv hS hSd
  have hSti := cmt_plimMat_inv hSt hSd
  have hB : PlimMat P (fun n ω => bMat (sxz x z n ω) (Stil n ω)⁻¹) (bMat Sg S⁻¹) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (hA)
      (cmt_plimMat_inv (gasy_plim_Q hA hSti) hG)) (gasy_plimMat_transpose hA)) hSti
    intro i j
    have := gasy_plim_sub ((gasy_plimMat_const (P := P) (1 : Matrix k k ℝ)) i j) (h1 i j)
    exact this
  have hN := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hB) hSi) hB
  have hNm : ∀ n, Measurable (nHat x z Stil Shat n) := fun n => by
    have hAm := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAm.eval_matrix
    have hWi : Measurable fun ω => (Stil n ω)⁻¹ := setup_measurable_inv.comp (hStm n)
    have hPm : Measurable fun ω => sxz x z n ω * ((sxz x z n ω).transpose * (Stil n ω)⁻¹ *
        sxz x z n ω)⁻¹ * (sxz x z n ω).transpose * (Stil n ω)⁻¹ :=
      setup_measurable_matMul (setup_measurable_matMul
        (setup_measurable_matMul hAm (setup_measurable_inv.comp (setup_measurable_matMul
          (setup_measurable_matMul hAt hWi) hAm))) hAt) hWi
    have hBm : Measurable fun ω => bMat (sxz x z n ω) (Stil n ω)⁻¹ :=
      Measurable.of_eval_matrix _ fun i j => measurable_const.sub hPm.eval_matrix
    exact setup_measurable_matMul (setup_measurable_matMul
      (Measurable.of_eval_matrix _ fun i j => hBm.eval_matrix)
      (setup_measurable_inv.comp (hSm n))) hBm
  have hJm : ∀ n, Measurable (jHansen y z x Stil Shat n) := fun n => by
    have hd := gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x
      (fun n => setup_measurable_inv.comp (hStm n)) n
    have hg : Measurable fun ω => gnG y z x n ω (gmmEst y z x (fun n ω => (Stil n ω)⁻¹) n ω) := by
      simp only [eq_3_4_2]
      exact (setup_measurable_sxy h.meas_y h.meas_x n).sub (setup_measurable_mulVecE.comp
        ((gset_measurable_sxz h.meas_x h.meas_z n).prodMk hd))
    exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hg.prodMk (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
        (hSm n)).prodMk hg))))
  refine ⟨?_, hN, hNm, hJm⟩
  have hbad := review_3_4_5 hA hSti hG
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
  change ((sxz x z n ω).transpose * (Stil n ω)⁻¹ * sxz x z n ω).det = 0
  by_contra hne
  apply hω
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Stil n ω hne, jtest_quad, nHat, sub_self]

/-- The limit law of `J`: with `S` positive definite and `Σ_xz` of full column rank `L < K`,
`u'(B'S⁻¹B)u ~ χ²(K − L)` for `u ~ N(0, S)`. -/
theorem jtest_law {S : Matrix k k ℝ} (hS : S.PosDef) {Sg : Matrix k l ℝ}
    (hr : Sg.rank = Fintype.card l) (hKL : Fintype.card l < Fintype.card k) :
    HasLaw (fun u : EuclideanSpace ℝ k =>
      inner ℝ u (mulVecE ((bMat Sg S⁻¹).transpose * S⁻¹ * bMat Sg S⁻¹) u))
      (chiSq (Fintype.card k - Fintype.card l)) (multivariateGaussian 0 S) := by
  have hG := (gasy_QW_posDef hS.inv hr).det_pos.ne'
  obtain ⟨C₀, hC₀, hCC⟩ := gEff_exists_C hS
  have hAA : ((C₀ * Sg).transpose * (C₀ * Sg)).det ≠ 0 := by
    have e : (C₀ * Sg).transpose * (C₀ * Sg) = Sg.transpose * S⁻¹ * Sg := by
      rw [Matrix.transpose_mul, ← hCC]
      simp only [Matrix.mul_assoc]
    rwa [e]
  obtain ⟨hNeq, hMt, hMM, hrk⟩ := exercise_3_5_b Sg hCC hAA
  have hrk' : (annMat (C₀ * Sg)).rank = Fintype.card k - Fintype.card l := by
    have : ((annMat (C₀ * Sg)).rank : ℝ) = ((Fintype.card k - Fintype.card l : ℕ) : ℝ) := by
      rw [hrk, Nat.cast_sub hKL.le]
    exact_mod_cast this
  have hlaw := jtest_limit_law hS hC₀ hCC hMt hMM (by rw [hrk']; omega)
  rwa [← hNeq, hrk'] at hlaw

/-- Hayashi, **Proposition 3.6** in the generality of **Review Question 3.6.1** (pp. 217, 221):
under Assumptions 3.1–3.5 with `K > L`, for any two consistent (measurable) estimators `S̃` and
`Ŝ` of `S`, `J(δ̂(S̃⁻¹), Ŝ⁻¹) →d χ²(K − L)`. -/
theorem review_3_6_1 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Stil Shat : ℕ → Ω → Matrix k k ℝ} (hSt : PlimMat P Stil (smatG P y z x δ))
    (hS : PlimMat P Shat (smatG P y z x δ)) (hSm : ∀ n, Measurable (Shat n))
    (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (jHansen y z x Stil Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  obtain ⟨happ, hN, hNm, hJm⟩ := jtest_J_approx h h5.S_nonsing hG hSt hS hSm hStm
  have hqm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • gbarG y z x δ n ω)
      (mulVecE (nHat x z Stil Shat n ω) (√(n : ℝ) • gbarG y z x δ n ω))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • gbarG y z x δ n ω :=
      (gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))
    exact ((continuous_fst.inner continuous_snd).measurable.comp (hv.prodMk
      (setup_measurable_mulVecE.comp ((hNm n).prodMk hv)))).aemeasurable
  have h1 := slutsky_quadForm (gset_clt h h5.mds h5.g_sq) hN hqm
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 (jtest_law hSpd h.rank hKL)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ fun n => (hJm n).aemeasurable
  exact happ

/-- Hayashi, **Proposition 3.6** (Hansen's test of overidentifying restrictions, p. 217): under
Assumptions 3.1–3.5 with `K > L` and a consistent (measurable) `Ŝ`,
`J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n·gₙ(δ̂(Ŝ⁻¹))'Ŝ⁻¹gₙ(δ̂(Ŝ⁻¹)) →d χ²(K − L)`. -/
theorem prop_3_6 [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (jHansen y z x Shat Shat) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) :=
  review_3_6_1 hKL h h5 hS hS hSm hSm

omit mΩ in
/-- Hayashi, **Analytical Exercise 6** (p. 246): `J(δ̂(Ŝ⁻¹), Ŝ⁻¹) = n s_xy'B̂'Ŝ⁻¹B̂s_xy`, because
`B̂ḡ = B̂s_xy` (`B̂S_xz = 0`), when `S_xz'Ŝ⁻¹S_xz` is nonsingular. -/
theorem exercise_3_6 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω)
    (hQ : ((sxz x z n ω).transpose * (Shat n ω)⁻¹ * sxz x z n ω).det ≠ 0) :
    mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) =
        mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω) ∧
      jHansen y z x Shat Shat n ω = (n : ℝ) * inner ℝ (sxy y x n ω)
        (mulVecE ((bMat (sxz x z n ω) (Shat n ω)⁻¹).transpose * (Shat n ω)⁻¹ *
          bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω)) := by
  have hBg : mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (gbarG y z x δ n ω) =
      mulVecE (bMat (sxz x z n ω) (Shat n ω)⁻¹) (sxy y x n ω) := by
    rw [eq_3_4_9 y z x δ n ω, trin_mulVecE_add, an_mulVecE_mulVecE, jtest_bMat_mul _ _ hQ]
    simp [mulVecE]
  refine ⟨hBg, ?_⟩
  rw [jHansen, gmmJ, exercise_3_5_a y z x δ Shat n ω hQ, hBg, slutsky_inner_mulVecE]
  simp only [an_mulVecE_mulVecE, Matrix.mul_assoc]

omit [DecidableEq k] in
/-- Hayashi, **Review Question 3.6.2** (p. 221): `J(δ̂(W), W) = n·s_xy'W(s_xy − S_xzδ̂(W))` for
any `W` with `S_xz'WS_xz` nonsingular (by the first-order condition (3.4.7)); with `W = Ŝ⁻¹` it
is the book's `n·s_xy'Ŝ⁻¹(s_xy − S_xzδ̂(Ŝ⁻¹))`. -/
theorem review_3_6_2 (c : ℝ) (A : Matrix k l ℝ) (W : Matrix k k ℝ)
    (hQ : (A.transpose * W * A).det ≠ 0) (b : EuclideanSpace ℝ k) :
    jStat c A W b (gmmCoef A W b) =
      c * inner ℝ b (mulVecE W (b - mulVecE A (gmmCoef A W b))) := by
  rw [jStat, inner_sub_left]
  have h0 : inner ℝ (mulVecE A (gmmCoef A W b)) (mulVecE W (b - mulVecE A (gmmCoef A W b))) =
      0 := by
    rw [slutsky_inner_mulVecE, an_mulVecE_mulVecE]
    have := galg_foc_resid A W hQ b
    rw [galg_inner_eq]
    simp only [mulVecE, WithLp.ofLp_toLp, WithLp.ofLp_sub]
    rw [← Matrix.mulVec_mulVec, this, dotProduct_zero]
  rw [h0, sub_zero]

end Hayashi.SingleEquationGMM
