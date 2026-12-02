/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.LagSeries
import HAYCointegration.CointRank
import Mathlib.Analysis.Complex.Basic

/-!
# The Granger representation theorem

Hayashi, *Econometrics* (2000), §10.2, pp. 636–639: "That the same I(0) process has the VMA,
VAR, and VECM representations is known as the **Granger Representation Theorem**" (p. 639). The
book names the theorem and derives only the necessary conditions (10.2.17)–(10.2.21); here it is
proved in its finite-order VAR form (Johansen 1995, Theorem 4.2):

Let `Φ(L)` be an `n × n` matrix lag polynomial with `Φ(0)` nonsingular (for the VAR
(10.2.12), `Φ(0) = I_n`), written as `Φ(L) = Φ(1)L + (1 − L)Φ*(L)` (for the VAR,
`Φ*(L) = I_n − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}` by the VECM algebra (10.2.22)–(10.2.24),
`HAYCointegration.VAR`). Suppose

* the reduced rank condition (10.2.21) `Φ(1) = BA'` with `A`, `B` of full column rank `h`;
* every root of `|Φ(z)| = 0` is `z = 1` or lies outside the unit circle;
* `|B⊥'Φ*(1)A⊥| ≠ 0` for `n × (n − h)` matrices `A⊥`, `B⊥` of full column rank with
  `A'A⊥ = 0`, `B'B⊥ = 0` (the usual rank condition).

Then (`granger_representation`) there is a unique matrix power series `Ψ(L)` with
`Φ(L)Ψ(L) = (1 − L)I_n` (10.2.17); its coefficients are bounded by a geometric sequence, so it is
one-summable (10.1.3); `Ψ₀ = I_n` when `Φ(0) = I_n`; `rank Ψ(1) = n − h` and the cointegrating
space `{a : a'Ψ(1) = 0'}` is exactly the column space of `A`, so the cointegration rank is `h`.
That is, `Δξ_t = Ψ(L)ε_t` is a cointegrated I(1) system whose cointegrating vectors are the
columns of `A`. The proof factors `P Φ(L) Q = N(L) diag(I_h, (1 − L)I_{n−h})` with
`P = [B'; B⊥']`, `Q = [A, A⊥]`, shows that `|N(z)|` has no root in the closed unit disc (the rank
condition handles `z = 1`), and inverts `|N(L)|` with geometric bounds (F5's
`filt_inv_coeff_bound` via `serGeom_inv_poly`).

The book's necessary conditions are also proved without its appeal to the Engle–Yoo
factorisation (10.2.19): if `Φ(L)Ψ(L) = (1 − L)I` with one-summable `Ψ` and
`rank Ψ(1) = n − h`, then `rank Φ(1) = h` (`eq_10_2_20`), using only the Beveridge–Nelson
identity (`lag_bn_identity`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Module

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-! ### Auxiliary linear algebra -/

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- A square matrix of full rank is nonsingular. -/
theorem gr_det_ne_zero_of_rank {M : Matrix κ κ ℝ} (h : M.rank = Fintype.card κ) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, h, Module.finrank_fintype_fun_eq_card] at hk
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨v, by simpa using hMv, hv⟩
  have := mt Submodule.finrank_eq_zero.1 hne
  omega

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- Full column rank makes the Gram matrix `A'A` nonsingular. -/
theorem gr_gram_det {A : Matrix ι κ ℝ} (hA : A.rank = Fintype.card κ) : (Aᵀ * A).det ≠ 0 :=
  gr_det_ne_zero_of_rank (by rw [Matrix.rank_transpose_mul_self, hA])

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- `B'B` is invertible: `(B'B)⁻¹B'B = I`. -/
theorem gr_gram_inv_mul {B : Matrix ι κ ℝ} (hB : B.rank = Fintype.card κ) :
    (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 :=
  Matrix.nonsing_inv_mul _ (Ne.isUnit (gr_gram_det hB))

/-- `[B'; B⊥']` has the right inverse `[B(B'B)⁻¹, B⊥(B⊥'B⊥)⁻¹]`, hence it is a two-sided
inverse. -/
theorem gr_rows_inv (e : ι ≃ κ ⊕ μ) {B : Matrix ι κ ℝ} {Bp : Matrix ι μ ℝ}
    (hB : B.rank = Fintype.card κ) (hBp : Bp.rank = Fintype.card μ) (hBBp : Bᵀ * Bp = 0) :
    fromRows Bᵀ Bpᵀ * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) = 1 ∧
      fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) * fromRows Bᵀ Bpᵀ = 1 := by
  have h1 : fromRows Bᵀ Bpᵀ * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) = 1 := by
    have hBpB : Bpᵀ * B = 0 := by
      have := congrArg Matrix.transpose hBBp
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [fromRows_mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hBBp, hBpB, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_nonsing_inv _ (Ne.isUnit (gr_gram_det hB)),
      Matrix.mul_nonsing_inv _ (Ne.isUnit (gr_gram_det hBp)), fromBlocks_one]
  exact ⟨h1, (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).2 h1⟩

/-! ### Evaluation of polynomial matrices -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_C_eval (M : Matrix ι κ ℝ) (z : ℝ) :
    (M.map Polynomial.C).map (Polynomial.eval z) = M := by
  ext; simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_C_ev (M : Matrix ι κ ℝ) (z : ℂ) :
    (M.map Polynomial.C).map (Polynomial.eval₂RingHom Complex.ofRealHom z) =
      M.map Complex.ofRealHom := by
  ext; simp

/-- A polynomial evaluates at `1` to the sum of its coefficients. -/
theorem ser_tsum_coe (p : Polynomial ℝ) : ∑' j, coeff j (p : ℝ⟦X⟧) = p.eval 1 := by
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun j hj => by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega)]
  rw [Polynomial.eval_eq_sum_range]
  simp [Polynomial.coeff_coe]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- `Φ(1)` for a matrix lag polynomial. -/
theorem lagOne_map_coe (N : Matrix ι κ (Polynomial ℝ)) :
    lagOne (N.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧)) =
      N.map (Polynomial.eval 1) := by
  ext k l
  rw [lagOne_apply]
  exact ser_tsum_coe (N k l)

/-! ### The factorisation `PΦ(L)Q = N(L)D(L)` -/

/-- The polynomial matrix `N(L)` of the factorisation. -/
noncomputable def grN (Φ Φs : Matrix ι ι (Polynomial ℝ)) (A B : Matrix ι κ ℝ)
    (Ap Bp : Matrix ι μ ℝ) : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks (Bᵀ.map Polynomial.C * Φ * A.map Polynomial.C)
    (Bᵀ.map Polynomial.C * Φs * Ap.map Polynomial.C)
    (Bpᵀ.map Polynomial.C * Φ * A.map Polynomial.C)
    (Bpᵀ.map Polynomial.C * Φs * Ap.map Polynomial.C)

/-- `D(L) = diag(I_h, (1 − L)I_{n−h})`. -/
noncomputable def grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks 1 0 0 ((1 - Polynomial.X : Polynomial ℝ) • 1)

/-- `D̃(L) = diag((1 − L)I_h, I_{n−h})`, so that `D(L)D̃(L) = (1 − L)I`. -/
noncomputable def grDt : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks ((1 - Polynomial.X : Polynomial ℝ) • 1) 0 0 1

omit [Fintype ι] [DecidableEq ι] in
theorem gr_D_mul_Dt : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)) * grDt =
    (1 - Polynomial.X : Polynomial ℝ) • 1 := by
  rw [grD, grDt, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  simp

omit [DecidableEq ι] in
/-- `PΦ(L)Q = N(L)D(L)`, from `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`, `Φ(1) = BA'`, `A'A⊥ = 0`. -/
theorem gr_factor {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    {Ap Bp : Matrix ι μ ℝ} (hAAp : Aᵀ * Ap = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    (fromRows Bᵀ Bpᵀ).map Polynomial.C * Φ * (fromCols A Ap).map Polynomial.C =
      grN Φ Φs A B Ap Bp * grD := by
  have hΦAp : Φ * Ap.map Polynomial.C =
      (1 - Polynomial.X : Polynomial ℝ) • (Φs * Ap.map Polynomial.C) := by
    have h0 : (B * Aᵀ).map Polynomial.C * Ap.map Polynomial.C = 0 := by
      rw [← Matrix.map_mul, Matrix.mul_assoc, hAAp, Matrix.mul_zero,
        Matrix.map_zero _ (map_zero Polynomial.C)]
    rw [hdec]
    simp only [Matrix.add_mul, Matrix.smul_mul, h0, smul_zero, zero_add]
  rw [fromRows_map, fromCols_map, fromRows_mul, fromRows_mul_fromCols, grN, grD,
    fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul]
  rw [Matrix.mul_assoc (Bᵀ.map Polynomial.C) Φ (Ap.map Polynomial.C), hΦAp,
    Matrix.mul_assoc (Bpᵀ.map Polynomial.C) Φ (Ap.map Polynomial.C), hΦAp]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- `[A, A⊥]` has the left inverse `[(A'A)⁻¹A'; (A⊥'A⊥)⁻¹A⊥']`, hence a two-sided inverse. -/
theorem gr_cols_inv [DecidableEq κ] [DecidableEq μ] [DecidableEq ι] (e : ι ≃ κ ⊕ μ)
    {A : Matrix ι κ ℝ} {Ap : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hAp : Ap.rank = Fintype.card μ) (hAAp : Aᵀ * Ap = 0) :
    fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols A Ap = 1 ∧
      fromCols A Ap * fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) = 1 := by
  have h1 : fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols A Ap = 1 := by
    have hApA : Apᵀ * A = 0 := by
      have := congrArg Matrix.transpose hAAp
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [fromRows_mul_fromCols, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, hAAp, hApA, Matrix.mul_zero, Matrix.mul_zero,
      gr_gram_inv_mul hA, gr_gram_inv_mul hAp, fromBlocks_one]
  exact ⟨h1, (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).2 h1⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_smul_one {α : Type*} [DecidableEq α] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) : ((r • (1 : Matrix α α R)).map f) = f r • (1 : Matrix α α S) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `Φ(1) = BA'` from `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`. -/
theorem gr_eval_one {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    Φ.map (Polynomial.eval 1) = B * Aᵀ := by
  rw [hdec]
  ext k l
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, sub_self, zero_mul, add_zero, one_mul]

/-- The polynomial identity `Φ(L)W(L) = (1 − L)|N(L)| I` with
`W(L) = Q D̃(L) adj N(L) P`. -/
theorem gr_poly_identity (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hB : B.rank = Fintype.card κ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    Φ * ((fromCols A Ap).map Polynomial.C * grDt (κ := κ) (μ := μ) *
      adjugate (grN Φ Φs A B Ap Bp) * (fromRows Bᵀ Bpᵀ).map Polynomial.C) =
      ((1 - Polynomial.X) * (grN Φ Φs A B Ap Bp).det) • (1 : Matrix ι ι (Polynomial ℝ)) := by
  set N := grN Φ Φs A B Ap Bp
  set Pc := (fromRows Bᵀ Bpᵀ).map Polynomial.C
  set Qc := (fromCols A Ap).map Polynomial.C
  set Rc := (fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)).map Polynomial.C
  have hRP : Rc * Pc = 1 := by
    rw [← Matrix.map_mul, (gr_rows_inv e hB hBp hBBp).2, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΦQ : Φ * Qc = Rc * (N * grD) := by
    rw [← gr_factor hAAp hdec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRP, Matrix.one_mul]
  calc Φ * (Qc * grDt (κ := κ) (μ := μ) * adjugate N * Pc) =
        (Φ * Qc) * grDt (κ := κ) (μ := μ) * adjugate N * Pc := by
        simp only [Matrix.mul_assoc]
    _ = Rc * (N * (grD * grDt)) * adjugate N * Pc := by
        rw [hΦQ]; simp only [Matrix.mul_assoc]
    _ = ((1 - Polynomial.X) * N.det) • (1 : Matrix ι ι (Polynomial ℝ)) := by
        rw [gr_D_mul_Dt]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [Matrix.mul_assoc Rc N (adjugate N), Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, hRP, smul_smul]

/-- `N(0) = PQ` is nonsingular, so `|N(L)|` has a nonzero constant term. -/
theorem gr_N_coeff_zero (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0) (hΦ0 : Φ.map (Polynomial.eval 0) = 1)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    (grN Φ Φs A B Ap Bp).det.coeff 0 ≠ 0 := by
  set N := grN Φ Φs A B Ap Bp
  have hfac := congrArg (fun M => M.map (Polynomial.evalRingHom 0)) (gr_factor (Bp := Bp) hAAp hdec)
  simp only [Matrix.map_mul] at hfac
  simp only [Polynomial.coe_evalRingHom, gr_map_C_eval, hΦ0, Matrix.mul_one] at hfac
  have hD0 : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)).map (Polynomial.eval 0) = 1 := by
    rw [grD, fromBlocks_map, ← fromBlocks_one]
    congr 1
    · ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  rw [hD0, Matrix.mul_one] at hfac
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, ← hfac]
  obtain ⟨_, hRP⟩ := gr_rows_inv e hB hBp hBBp
  obtain ⟨_, hQQ⟩ := gr_cols_inv e hA hAp hAAp
  refine Matrix.det_ne_zero_of_right_inverse (B := fromRows ((Aᵀ * A)⁻¹ * Aᵀ)
    ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)) ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromCols A Ap), hQQ, Matrix.one_mul]
  exact (gr_rows_inv e hB hBp hBBp).1

omit [DecidableEq ι] in
/-- `N(1) = [[B'BA'A, B'Φ*(1)A⊥], [0, B⊥'Φ*(1)A⊥]]` is nonsingular under the rank condition. -/
theorem gr_N_one_det {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    {Ap Bp : Matrix ι μ ℝ} (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ((grN Φ Φs A B Ap Bp).map (Polynomial.evalRingHom 1)).det ≠ 0 := by
  have hBpB : Bpᵀ * B = 0 := by
    have := congrArg Matrix.transpose hBBp
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have h1 := gr_eval_one hdec
  rw [grN, fromBlocks_map]
  simp only [Matrix.map_mul]
  simp only [Polynomial.coe_evalRingHom, gr_map_C_eval, h1]
  have h21 : Bpᵀ * (B * Aᵀ) * A = 0 := by
    rw [← Matrix.mul_assoc, hBpB, Matrix.zero_mul, Matrix.zero_mul]
  have h11 : Bᵀ * (B * Aᵀ) * A = (Bᵀ * B) * (Aᵀ * A) := by simp only [Matrix.mul_assoc]
  rw [h21, h11, det_fromBlocks_zero₂₁, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (gr_gram_det hB) (gr_gram_det hA)) hG

/-- Under the root and rank conditions, `|N(z)| ≠ 0` on the closed unit disc. -/
theorem gr_N_roots (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hroots : ∀ z : ℂ, (Φ.map (Polynomial.eval₂RingHom Complex.ofRealHom z)).det = 0 →
      z = 1 ∨ 1 < ‖z‖)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ∀ z : ℂ, ((grN Φ Φs A B Ap Bp).det.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖ := by
  intro z hz
  by_contra hlt
  have hle : ‖z‖ ≤ 1 := not_lt.1 hlt
  set N := grN Φ Φs A B Ap Bp with hN
  set ev := Polynomial.eval₂RingHom Complex.ofRealHom z with hev
  have hdet : (N.map ev).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hev, Polynomial.coe_eval₂RingHom,
      ← Polynomial.eval_map]
    exact hz
  by_cases hz1 : z = 1
  · apply gr_N_one_det hA hB hBBp hdec hG
    have e1 : N.map ev = (N.map (Polynomial.evalRingHom 1)).map Complex.ofRealHom := by
      ext i j
      simp only [Matrix.map_apply, hev, hz1, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_evalRingHom]
      rw [show (1 : ℂ) = Complex.ofRealHom 1 by simp, Polynomial.eval₂_at_apply]
    rw [e1, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    exact (_root_.map_eq_zero _).1 hdet
  · obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
    set P := (fromRows Bᵀ Bpᵀ).map Complex.ofRealHom
    set Q := (fromCols A Ap).map Complex.ofRealHom
    set R := (fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)).map Complex.ofRealHom
    set Q' := (fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ)).map Complex.ofRealHom
    have hRP : R * P = 1 := by
      rw [← Matrix.map_mul, (gr_rows_inv e hB hBp hBBp).2,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hQ'Q : Q' * Q = 1 := by
      rw [← Matrix.map_mul, (gr_cols_inv e hA hAp hAAp).1,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hfac := congrArg (fun M => M.map ev) (gr_factor (Bp := Bp) hAAp hdec)
    simp only [Matrix.map_mul] at hfac
    simp only [hev, gr_map_C_ev] at hfac
    have hD : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)).map ev =
        fromBlocks 1 0 0 ((1 - z) • 1) := by
      rw [grD, fromBlocks_map, gr_map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
      simp [hev]
    rw [hD] at hfac
    set w : κ ⊕ μ → ℂ := Sum.elim (v ∘ Sum.inl) ((1 - z)⁻¹ • (v ∘ Sum.inr)) with hw
    have hDw : fromBlocks 1 0 0 ((1 - z) • (1 : Matrix μ μ ℂ)) *ᵥ w = v := by
      ext (i | i)
      · simp [hw, fromBlocks_mulVec]
      · simp [hw, fromBlocks_mulVec, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h1z]
    have hw0 : w ≠ 0 := fun h0 => hv (by rw [← hDw, h0, Matrix.mulVec_zero])
    set u := Q *ᵥ w
    have hu0 : u ≠ 0 := fun h0 => hw0 (by
      rw [← Matrix.one_mulVec w, ← hQ'Q, ← Matrix.mulVec_mulVec]
      change Q' *ᵥ u = 0
      rw [h0, Matrix.mulVec_zero])
    have hPΦu : P *ᵥ ((Φ.map ev) *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfac, ← Matrix.mulVec_mulVec, hDw, hNv]
    have hΦu : (Φ.map ev) *ᵥ u = 0 := by
      rw [← Matrix.one_mulVec ((Φ.map ev) *ᵥ u), ← hRP, ← Matrix.mulVec_mulVec, hPΦu,
        Matrix.mulVec_zero]
    have hΦdet : (Φ.map ev).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu0, hΦu⟩
    rcases hroots z hΦdet with h | h
    · exact hz1 h
    · exact absurd h hlt

omit [DecidableEq κ] in
/-- **The Granger representation theorem** (Hayashi, p. 639; Johansen 1995, Theorem 4.2), in
the finite-order VAR form. Let `Φ(L)` be a matrix lag polynomial with `Φ(0) = I_n`, written as
`Φ(L) = Φ(1)L + (1 − L)Φ*(L)` with the reduced rank condition (10.2.21) `Φ(1) = BA'`
(`A`, `B` of full column rank `h = card κ`), all roots of `|Φ(z)| = 0` equal to `1` or outside
the unit circle, and `|B⊥'Φ*(1)A⊥| ≠ 0` for full-column-rank `A⊥`, `B⊥` (`n − h = card μ`
columns) with `A'A⊥ = 0`, `B'B⊥ = 0`. Then the VMA representation exists and is unique:
there is exactly one `Ψ(L)` with `Φ(L)Ψ(L) = (1 − L)I_n` (10.2.17); it has geometrically bounded,
hence one-summable, coefficients (10.1.3), `Ψ₀ = I_n`, `rank Ψ(1) = n − h` (10.1.22), the
cointegration rank is `h`, and the cointegrating vectors (`a'Ψ(1) = 0'`, (10.1.20)) are exactly
the vectors `Ac`, i.e. the columns of `A` span the cointegrating space. -/
theorem granger_representation (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0) (hΦ0 : Φ.map (Polynomial.eval 0) = 1)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hroots : ∀ z : ℂ, (Φ.map (Polynomial.eval₂RingHom Complex.ofRealHom z)).det = 0 →
      z = 1 ∨ 1 < ‖z‖)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      Φ.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      (∀ Ψ' : Matrix ι ι ℝ⟦X⟧,
        Φ.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ' =
          (1 - X : ℝ⟦X⟧) • 1 → Ψ' = Ψ) ∧
      LagGeom Ψ ∧ LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧
      (lagOne Ψ).rank = Fintype.card μ ∧ cointRank (lagOne Ψ) = Fintype.card κ ∧
      ∀ a : ι → ℝ, a ᵥ* lagOne Ψ = 0 ↔ ∃ c, A *ᵥ c = a := by
  classical
  set toPS : Polynomial ℝ →+* ℝ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom with htoPS
  have hcoe : ∀ p : Polynomial ℝ, toPS p = (p : ℝ⟦X⟧) := fun p => rfl
  set N := grN Φ Φs A B Ap Bp with hN
  set d := N.det with hd
  have hd0 : d.coeff 0 ≠ 0 := gr_N_coeff_zero e hA hB hAp hBp hAAp hBBp hΦ0 hdec
  have hgd : SerGeom ((d : ℝ⟦X⟧)⁻¹) :=
    serGeom_inv_poly hd0 (gr_N_roots e hA hB hAp hBp hAAp hBBp hdec hroots hG)
  set W := (fromCols A Ap).map Polynomial.C * grDt (κ := κ) (μ := μ) * adjugate N *
    (fromRows Bᵀ Bpᵀ).map Polynomial.C with hW
  have hΦW : Φ * W = ((1 - Polynomial.X) * d) • (1 : Matrix ι ι (Polynomial ℝ)) :=
    gr_poly_identity e hB hBp hAAp hBBp hdec
  set Ψ := (d : ℝ⟦X⟧)⁻¹ • W.map toPS with hΨ
  have hdc : constantCoeff (d : ℝ⟦X⟧) ≠ 0 := by rw [Polynomial.constantCoeff_coe]; exact hd0
  have hΦΨ : Φ.map toPS * Ψ = (1 - X : ℝ⟦X⟧) • 1 := by
    rw [hΨ, Matrix.mul_smul, ← Matrix.map_mul, hΦW, gr_map_smul_one, smul_smul, map_mul, map_sub,
      map_one, hcoe, hcoe, Polynomial.coe_X, mul_comm ((1 : ℝ⟦X⟧) - X), ← mul_assoc,
      PowerSeries.inv_mul_cancel _ hdc, one_mul]
  -- uniqueness
  have hdetΦ : constantCoeff ((Φ.det : Polynomial ℝ) : ℝ⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      Polynomial.coe_evalRingHom, hΦ0, Matrix.det_one]
    exact one_ne_zero
  have hL : (((Φ.det : Polynomial ℝ) : ℝ⟦X⟧)⁻¹ • (adjugate Φ).map toPS) * Φ.map toPS = 1 := by
    rw [Matrix.smul_mul, ← Matrix.map_mul, Matrix.adjugate_mul, gr_map_smul_one, smul_smul, hcoe,
      PowerSeries.inv_mul_cancel _ hdetΦ, one_smul]
  have huniq : ∀ Ψ' : Matrix ι ι ℝ⟦X⟧, Φ.map toPS * Ψ' = (1 - X : ℝ⟦X⟧) • 1 → Ψ' = Ψ := by
    intro Ψ' h'
    rw [← Matrix.one_mul Ψ', ← hL, Matrix.mul_assoc, h', ← hΦΨ, ← Matrix.mul_assoc, hL,
      Matrix.one_mul]
  -- geometric bounds
  have hgeom : LagGeom Ψ := lagGeom_smul hgd (lagGeom_map_coe W)
  have hos : LagOneSummable Ψ := lagGeom_oneSummable hgeom
  have hΦos : LagOneSummable (Φ.map toPS) := lagGeom_oneSummable (lagGeom_map_coe Φ)
  -- Ψ₀ = I
  have hΨ0 : lagCoeff 0 Ψ = 1 := by
    have h := congrArg (fun M => M.map (constantCoeff (R := ℝ))) hΦΨ
    simp only [Matrix.map_mul] at h
    have hΦc : (Φ.map toPS).map (constantCoeff (R := ℝ)) = 1 := by
      ext k l
      have := congrFun (congrFun hΦ0 k) l
      simp only [Matrix.map_apply] at this ⊢
      rw [← this, hcoe, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [hΦc, Matrix.one_mul, gr_map_smul_one] at h
    simp only [map_sub, map_one, constantCoeff_X, sub_zero, one_smul] at h
    ext k l
    have := congrFun (congrFun h k) l
    simp only [Matrix.map_apply] at this
    rw [lagCoeff, Matrix.of_apply, coeff_zero_eq_constantCoeff_apply, this]
  -- the rank of Ψ(1) and the cointegrating space
  have hΦ1 : lagOne (Φ.map toPS) = B * Aᵀ := by
    rw [lagOne_map_coe]; exact gr_eval_one hdec
  have hz := lag_eval_zero (lagOneSummable_abs hΦos) (lagOneSummable_abs hos) hΦΨ
  have hbn := lag_bn_identity hΦos hos hΦΨ
  rw [hΦ1] at hz hbn
  set Ψ1 := lagOne Ψ with hΨ1
  set Y := lagOne (lagBN (Φ.map toPS))
  set Z := lagOne (lagBN Ψ)
  have hBpB : Bpᵀ * B = 0 := by
    have := congrArg Matrix.transpose hBBp
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hAΨ : Aᵀ * Ψ1 = 0 := by
    calc Aᵀ * Ψ1 = ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Aᵀ * Ψ1) := by
          rw [gr_gram_inv_mul hB, Matrix.one_mul]
      _ = ((Bᵀ * B)⁻¹ * Bᵀ) * (B * Aᵀ * Ψ1) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.mul_zero]
  have hBpΨ : Bpᵀ * (Y * Ψ1) = Bpᵀ := by
    have h0 : Bpᵀ * (B * Aᵀ * Z) = 0 := by
      rw [Matrix.mul_assoc B, ← Matrix.mul_assoc, hBpB, Matrix.zero_mul]
    calc Bpᵀ * (Y * Ψ1) = Bpᵀ * (B * Aᵀ * Z + Y * Ψ1) := by rw [Matrix.mul_add, h0, zero_add]
      _ = Bpᵀ := by rw [hbn, Matrix.mul_one]
  have hcard : Fintype.card ι = Fintype.card κ + Fintype.card μ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hge : Fintype.card μ ≤ Ψ1.rank := by
    calc Fintype.card μ = (Bpᵀ * (Y * Ψ1)).rank := by rw [hBpΨ, Matrix.rank_transpose, hBp]
      _ ≤ (Y * Ψ1).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Ψ1.rank := Matrix.rank_mul_le_right _ _
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAΨ
  rw [Matrix.rank_transpose, hA] at hle
  have hrank : Ψ1.rank = Fintype.card μ := by omega
  have hcr : cointRank Ψ1 = Fintype.card κ := by
    have := coint_rank_add_leftKer Ψ1
    rw [cointRank]; omega
  have hsub : LinearMap.range A.mulVecLin ≤ leftKer Ψ1 := by
    rintro _ ⟨c, rfl⟩
    rw [mem_leftKer, Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      hAΨ, Matrix.vecMul_zero]
  have heq := Submodule.eq_of_le_of_finrank_eq hsub (by rw [← Matrix.rank, hA, ← hcr, cointRank])
  refine ⟨Ψ, hΦΨ, huniq, hgeom, hos, hΨ0, hrank, hcr, fun a => ?_⟩
  rw [← mem_leftKer, ← heq, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]

end Hayashi.Cointegration
