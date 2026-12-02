/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.Examples
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Review Questions for §§10.1–10.2

Hayashi, *Econometrics* (2000), pp. 632–633 and 642–643. (Review Questions 10.1.4 and 10.1.5 are
`review_10_1_4` and `review_10_1_5` in `HAYCointegration.CointRank`.)

* 10.1.1: with `γ = 0` the long-run variance of `Δy₁ + Δy₂` is `Ω₂₂ > 0` (`review_10_1_1`).
* 10.1.2: the common-trend representation `Ψ(1)w_t = Fτ_t` with `Var(Δτ_t)` positive definite
  (`review_10_1_2`).
* 10.2.1: (a) the rows of `Ψ₂(1)` are linearly independent (`review_10_2_1_a`); (b) `Ψ*(L)` is
  absolutely summable (`review_10_2_1_b`); (c) in Example 10.3, `Ψ*₀ = [[1, −γ], [0, 1]]`, which
  is not diagonal iff `γ ≠ 0` (`review_10_2_1_c`; the printed question omits `γ ≠ 0`).
* 10.2.2: from the triangular representation back to the VMA (`review_10_2_2`).
* 10.2.3: `B = (γ, 0)'`, `A = (1/γ, −1)'` also factor `Φ(1)` when `γ ≠ 0`, with the same
  error-correction term (`review_10_2_3`); false for `γ = 0` (`review_10_2_3_counterexample`).
* 10.2.4: `|Φ(z)| = (1 − z)²(1 − ρz)` (`review_10_2_4_det`); its roots are `1` (double) and
  `1/ρ`, outside the unit circle, when `0 < |ρ| < 1`, but only `z = 1` when `ρ = 0`
  (`review_10_2_4_roots`, `review_10_2_4_rho_zero`); the system is not I(1): no absolutely
  summable `Ψ(L)` solves `Φ(L)Ψ(L) = (1 − L)I` (`review_10_2_4_not_I1`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Finset Module

/-- Hayashi, **Review Question 10.1.1** (p. 632): in Example 10.2 with `γ = 0`
(`Ψ(1) = [[0, 0], [0, 1]]`), the long-run variance of `Δy_{1t} + Δy_{2t}`,
`(1, 1)Ψ(1)ΩΨ(1)'(1, 1)' = Ω₂₂`, is positive, so `y_{1t} + y_{2t}` is I(1). -/
theorem review_10_1_1 {Ω : Matrix (Fin 2) (Fin 2) ℝ} (hΩ : Ω.PosDef) :
    ![1, 1] ⬝ᵥ ((!![0, 0; 0, 1] * Ω * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ
      ![1, 1]) = Ω 1 1 ∧ 0 < Ω 1 1 := by
  refine ⟨?_, hΩ.diag_pos⟩
  simp [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Hayashi, **Review Question 10.1.2** (pp. 632–633), the Stock–Watson common-trend
representation: if `G` is nonsingular (inverse `G⁻¹ = Gi`) with `Ψ(1)G = [F ⋮ 0]`, then
`Ψ(1)w_t = Fτ_t` with `τ_t` the first `n − h` elements of `G⁻¹w_t`, and
`Var(Δτ_t) = [G⁻¹ΩG⁻¹']₁₁` is positive definite. -/
theorem review_10_1_2 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq μ] {C : Matrix ι ι ℝ} {G : Matrix ι (κ ⊕ μ) ℝ}
    {Gi : Matrix (κ ⊕ μ) ι ℝ} (hGGi : G * Gi = 1) (hGiG : Gi * G = 1) {F : Matrix ι κ ℝ}
    (hCG : C * G = Matrix.fromCols F 0) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (w : ι → ℝ) :
    C *ᵥ w = F *ᵥ (fun k => (Gi *ᵥ w) (Sum.inl k)) ∧
      ((Gi * Ω * Giᵀ).submatrix Sum.inl Sum.inl).PosDef := by
  refine ⟨?_, ?_⟩
  · calc C *ᵥ w = (C * G) *ᵥ (Gi *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hGGi, Matrix.mul_one]
      _ = F *ᵥ (fun k => (Gi *ᵥ w) (Sum.inl k)) := by
          rw [hCG, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]; rfl
  · have hinj : Function.Injective Gi.vecMul := fun x y hxy => by
      have hxy' : x ᵥ* Gi = y ᵥ* Gi := hxy
      have := congrArg (fun v => v ᵥ* G) hxy'
      simpa only [Matrix.vecMul_vecMul, hGiG, Matrix.vecMul_one] using this
    have hP := hΩ.mul_mul_conjTranspose_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hP
    exact hP.submatrix Sum.inl_injective

/-- Hayashi, **Review Question 10.2.1(a)** (p. 642): in the triangular representation
(variables `y = (y₁, y₂)`, `A = [I_h; −Γ]` collecting `h` cointegrating vectors, cointegration rank
`h`), the rows of `Ψ₂(1)` (the last `n − h` rows of `Ψ(1)`) are linearly independent: otherwise
`(0', b')` would be a further cointegrating vector and the rank would be at least `h + 1`. -/
theorem review_10_2_1_a {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    {Ψ1 : Matrix (κ ⊕ ν) (κ ⊕ ν) ℝ} (Γ : Matrix ν κ ℝ)
    (hA : ∀ k, Sum.elim (Pi.single k 1) (fun m => -Γ m k) ᵥ* Ψ1 = 0)
    (hrank : cointRank Ψ1 = Fintype.card κ) :
    LinearIndependent ℝ fun m => Ψ1 (Sum.inr m) := by
  set a : κ → κ ⊕ ν → ℝ := fun k => Sum.elim (Pi.single k 1) (fun m => -Γ m k) with ha
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := congrFun hg (Sum.inl k)
    simpa [ha, Finset.sum_apply, Pi.single_apply] using this
  have hsub : Submodule.span ℝ (Set.range a) ≤ leftKer Ψ1 := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (mem_leftKer _ _).2 (hA k)
  have heq := Submodule.eq_of_le_of_finrank_eq hsub (by
    rw [finrank_span_eq_card hli, ← hrank, cointRank])
  rw [← coint_sub_not_iff Ψ1 Sum.inr]
  intro b hb
  have hv : (Sum.elim 0 b : κ ⊕ ν → ℝ) ∈ leftKer Ψ1 := by
    rw [mem_leftKer]
    ext j
    have := congrFun hb j
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using this
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  have hc0 : ∀ k, c k = 0 := fun k => by
    have := congrFun hc (Sum.inl k)
    simpa [ha, Finset.sum_apply, Pi.single_apply] using this
  have := hc.symm
  simp only [hc0, zero_smul, Finset.sum_const_zero] at this
  funext m
  simpa using congrFun this (Sum.inr m)

/-- Hayashi, **Review Question 10.2.1(b)** (p. 642): `Ψ*₁(L) = (I_h, −Γ')α(L)` (10.2.40) is
absolutely summable (as is `Ψ₂(L)`), since `α(L)` is under one-summability. -/
theorem review_10_2_1_b {ι κ : Type*} [Fintype ι] {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ)
    (M : Matrix κ ι ℝ) : LagAbsSummable (M.map C * lagBN Ψ) ∧ LagAbsSummable Ψ :=
  ⟨lagAbs_mul (lagAbs_const M) (lagBN_abs hΨ), lagOneSummable_abs hΨ⟩

/-- Hayashi, **Review Question 10.2.1(c)** (p. 642): for Example 10.3, `z*_t = (1, −γ)η_t` with
`η_t = α₀ε_t`, `α₀ = −Ψ₁` (10.1.17), and `u_{2t} = ε_{2t}`, so `Ψ*₀ = [[1, −γ], [0, 1]]`. It is
not diagonal iff `γ ≠ 0` (the printed question omits this condition: for `γ = 0`, `Ψ*₀ = I`). -/
theorem review_10_2_1_c (γ : ℝ) :
    ![1, -γ] ᵥ* lagCoeff 0 (lagBN (exPsi γ)) = ![1, -γ] ∧
      lagCoeff 0 (exPsi γ) 1 = ![0, 1] ∧
      (¬ (!![1, -γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsDiag ↔ γ ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [example_10_2_alpha]
    ext i; fin_cases i <;> simp [exPsi1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [lagCoeff, exPsi_coeff]
  · constructor
    · intro h hγ
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro hγ hdiag
      exact hγ (by simpa using hdiag (i := 0) (j := 1) (by decide))

/-- Hayashi, **Review Question 10.2.2** (p. 642): from the triangular representation (10.2.11),
`y_{1t} = μ + γy_{2t} + (ε_{1t} − γε_{2t})`, `Δy_{2t} = δ₂ + ε_{2t}`, first differencing gives
the VMA (10.1.12) with `δ₁ = γδ₂`: `Δy_{1t} = γδ₂ + ε_{1t} − ε_{1,t−1} + γε_{2,t−1}`. -/
theorem review_10_2_2 {γ μ δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 t = μ + γ * y2 t + (e1 t - γ * e2 t))
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (t : ℕ) :
    y1 (t + 1) - y1 t = γ * δ2 + e1 (t + 1) - e1 t + γ * e2 t := by
  rw [h1, h1]
  linear_combination γ * h2 t

/-- Hayashi, **Review Question 10.2.3** (p. 642): for `γ ≠ 0`, `B = (γ, 0)'`, `A = (1/γ, −1)'`
is an alternative decomposition of `Φ(1) = [[1, −γ], [0, 0]]`, and its error-correction term
`B(A'y_{t−1})` equals that of (10.2.32). -/
theorem review_10_2_3 {γ : ℝ} (hγ : γ ≠ 0) (y : Fin 2 → ℝ) :
    (!![γ; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1 / γ; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ =
        !![1, -γ; 0, 0] ∧
      (!![γ; 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
          ((!![1 / γ; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ y) =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
          ((!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hγ]
  · ext i; fin_cases i <;> first | (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; done) |
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp)

/-- Hayashi, Review Question 10.2.3: the alternative decomposition needs `γ ≠ 0`; for `γ = 0`,
`B = (0, 0)'` and `BA' = 0 ≠ Φ(1)`. -/
theorem review_10_2_3_counterexample :
    (!![0; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1 / 0; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ ≠
      !![1, -0; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at this

/-- The VAR polynomial of Review Question 10.2.4: `Φ(L) = diag(1 − 2L + L², 1 − ρL, 1)`. -/
noncomputable def rq4Phi (ρ : ℝ) : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) :=
  Matrix.diagonal ![(1 - Polynomial.X) ^ 2, 1 - Polynomial.C ρ * Polynomial.X, 1]

/-- Hayashi, **Review Question 10.2.4** (p. 643): `|Φ(z)| = (1 − z)²(1 − ρz)`. -/
theorem review_10_2_4_det (ρ : ℝ) :
    (rq4Phi ρ).det = (1 - Polynomial.X) ^ 2 * (1 - Polynomial.C ρ * Polynomial.X) := by
  rw [rq4Phi, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Review Question 10.2.4: for `0 < |ρ| < 1`, `|Φ(z)| = 0` has the double unit root and the root
`1/ρ` outside the unit circle, and no other roots. -/
theorem review_10_2_4_roots {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (z : ℂ) :
    (((rq4Phi ρ).det.map Complex.ofRealHom).eval z = 0 ↔ z = 1 ∨ z = (ρ : ℂ)⁻¹) ∧
      1 < ‖((ρ : ℂ)⁻¹)‖ := by
  refine ⟨?_, ?_⟩
  · rw [review_10_2_4_det]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, pow_eq_zero_iff (two_ne_zero), sub_eq_zero]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · right; exact eq_inv_of_mul_eq_one_right h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · right; rw [h]; simp [hρc]
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact one_lt_inv_iff₀.2 ⟨abs_pos.2 hρ0, hρ1⟩

/-- Review Question 10.2.4: "three roots" needs `ρ ≠ 0` (which `|ρ| < 1` allows): for `ρ = 0`,
`|Φ(z)| = (1 − z)²` and `z = 1` is the only root. -/
theorem review_10_2_4_rho_zero (z : ℂ) :
    ((rq4Phi 0).det.map Complex.ofRealHom).eval z = 0 ↔ z = 1 := by
  rw [review_10_2_4_det]
  simp only [map_zero, zero_mul, sub_zero, mul_one, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_comm]

/-- Hayashi, **Review Question 10.2.4** (p. 643) and p. 637: the system is not I(1): no
absolutely summable `Ψ(L)` satisfies `Φ(L)Ψ(L) = (1 − L)I₃` (its `(1, 1)` element would be
`(1 − L)⁻¹ = 1 + L + L² + ⋯`), although `Φ(z)` has unit roots and (for `ρ ≠ 0`) one root
outside the unit circle. -/
theorem review_10_2_4_not_I1 (ρ : ℝ) (Ψ : Matrix (Fin 3) (Fin 3) ℝ⟦X⟧) (hΨ : LagAbsSummable Ψ)
    (h : (rq4Phi ρ).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
      (1 - X : ℝ⟦X⟧) • 1) : False := by
  have h00 := congrFun (congrFun h 0) 0
  simp only [rq4Phi, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.cons_val_zero, map_pow, map_sub,
    map_one] at h00
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at h00
  have hne : (1 - X : ℝ⟦X⟧) ≠ 0 := fun h0 => by
    have := congrArg (coeff 0) h0
    simp at this
  have h1 : (1 - X : ℝ⟦X⟧) * Ψ 0 0 = 1 := by
    have : (1 - X : ℝ⟦X⟧) * ((1 - X) * Ψ 0 0) = (1 - X) * 1 := by
      rw [← mul_assoc, ← sq, h00, mul_one]
    exact mul_left_cancel₀ hne this
  have hc : ∀ j, coeff j (Ψ 0 0) = 1 := by
    intro j
    induction j with
    | zero =>
      have := congrArg (coeff 0) h1
      simpa [sub_mul] using this
    | succ n ih =>
      have := congrArg (coeff (n + 1)) h1
      simp [sub_mul, coeff_succ_X_mul, ih] at this
      linarith
  have := (hΨ 0 0).tendsto_atTop_zero
  simp only [hc, abs_one] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Hayashi.Cointegration
