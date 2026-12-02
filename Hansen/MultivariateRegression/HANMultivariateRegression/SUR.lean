/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateRegression.Systems
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Seemingly unrelated regression

Hansen, *Econometrics* (2022), §§11.7–11.8, pp. 313–316, with Exercises 11.9, 11.10 and 11.12.

Defined: the GLS/SUR estimator `(X̄'(Iₙ ⊗ W)X̄)⁻¹X̄'(Iₙ ⊗ W)Y` at a weight `W` (`sysGLSv`; GLS at
`W = Σ⁻¹`, (11.16)–(11.17); SUR at `W = Σ̂⁻¹`, (11.18)), and the expectation of a random matrix
taken entrywise (`sysE`).

Proved:
* (11.16) = (11.17): `X̄'(Iₙ ⊗ Σ⁻¹)X̄ = ∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ` and `X̄'(Iₙ ⊗ Σ⁻¹)Y = ∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ`
  (`eq_11_17`); least squares on the data premultiplied by `Σ^{-1/2}` is GLS (`eq_11_16`,
  Exercise 11.9; any `R` with `R'R = Σ⁻¹`);
* §11.8: SUR equals least squares with common regressors, for every nonsingular weight
  (`sur_eq_ols_common`), and with a diagonal weight for any regressors (`sur_eq_ols_diag`);
* **Theorem 11.5** (`theorem_11_5`): `V*_β = E[X̄'Σ⁻¹X̄]⁻¹ ≤ Q⁻¹E[X̄'ΣX̄]Q⁻¹ = V_β` in the Loewner
  order, through the inequality of the hint to Exercise 11.12,
  `E[X̄'X̄]E[X̄'Σ⁻¹X̄]⁻¹E[X̄'X̄] ≤ E[X̄'ΣX̄]` (`sur_hint_ineq`), a matrix Cauchy–Schwarz inequality.
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {kk : ι → Type*}
  [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)]

/-- Hansen, (11.16)–(11.18), pp. 313–314: the GLS estimator at weight `W`,
`(X̄'(Iₙ ⊗ W)X̄)⁻¹X̄'(Iₙ ⊗ W)y` (GLS at `W = Σ⁻¹`; SUR at `W = Σ̂⁻¹`). -/
noncomputable def sysGLSv (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ)
    (y : n × ι → ℝ) : (Σ j, kk j) → ℝ :=
  ((sysX X)ᵀ * obsBlock (fun _ => W) * sysX X)⁻¹ *ᵥ (((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ y)

omit [∀ j, DecidableEq (kk j)] [∀ j, Fintype (kk j)] in
/-- `X̄'(Iₙ ⊗ W)y = ∑ᵢ X̄ᵢ'W yᵢ`. -/
theorem sur_moment_sum (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (y : n × ι → ℝ) :
    ((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ y =
      ∑ i, ((sysXi X i)ᵀ * W) *ᵥ fun j => y (i, j) := by
  rw [← mulVec_mulVec, sys_moment_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec]
  congr 1
  ext j
  simp only [obsBlock, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Hansen, (11.17) = (11.16)** (pp. 313–314, Exercise 11.10): the GLS estimator in vector
form equals `(∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ)⁻¹(∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ)`. -/
theorem eq_11_17 (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (Y : Matrix n ι ℝ) :
    sysGLSv X W (sysY Y) =
      (∑ i, (sysXi X i)ᵀ * W * sysXi X i)⁻¹ *ᵥ ∑ i, ((sysXi X i)ᵀ * W) *ᵥ Y i := by
  rw [sysGLSv, sys_sandwich_sum, sur_moment_sum]
  rfl

/-- **Hansen, (11.16)** (p. 313, Exercise 11.9): least squares applied to the transformed
system `RYᵢ = RX̄ᵢβ + Reᵢ`, with `R'R = Σ⁻¹` (e.g. `R = Σ^{-1/2}`), is the GLS estimator
`(∑ᵢ X̄ᵢ'Σ⁻¹X̄ᵢ)⁻¹(∑ᵢ X̄ᵢ'Σ⁻¹Yᵢ)`. -/
theorem eq_11_16 (X : (j : ι) → Matrix n (kk j) ℝ) (R W : Matrix ι ι ℝ) (hR : Rᵀ * R = W)
    (Y : Matrix n ι ℝ) :
    (∑ i, (R * sysXi X i)ᵀ * (R * sysXi X i))⁻¹ *ᵥ ∑ i, (R * sysXi X i)ᵀ *ᵥ (R *ᵥ Y i) =
      sysGLSv X W (sysY Y) := by
  rw [eq_11_17]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, transpose_mul, Matrix.mul_assoc, hR]

/-- If `A` is nonsingular and `Ab = c` then `A⁻¹c = b`. -/
theorem sur_inv_mulVec_of {q : Type*} [Fintype q] [DecidableEq q] {A : Matrix q q ℝ}
    (hA : A.det ≠ 0) {b c : q → ℝ} (h : A *ᵥ b = c) : A⁻¹ *ᵥ c = b := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

omit [∀ j, DecidableEq (kk j)] in
/-- The GLS normal equations at the stacked equation-by-equation OLS coefficients:
`(X̄'(I ⊗ W)(y − X̄b))_{(j,a)} = ∑_{j'} W_{jj'} ∑ᵢ X_{jia}(y_{ij'} − X_{j'i}'b_{j'})`. -/
theorem sur_resid_apply (X : (j : ι) → Matrix n (kk j) ℝ) (W : Matrix ι ι ℝ) (y : n × ι → ℝ)
    (b : (Σ j, kk j) → ℝ) (j : ι) (a : kk j) :
    (((sysX X)ᵀ * obsBlock (fun _ => W)) *ᵥ (y - sysX X *ᵥ b)) ⟨j, a⟩ =
      ∑ j', W j j' * ∑ i, X j i a * (y (i, j') - X j' i ⬝ᵥ partVec b j') := by
  rw [sur_moment_sum, Finset.sum_apply]
  have hxi : ∀ i (v : ι → ℝ), ((sysXi X i)ᵀ *ᵥ v) ⟨j, a⟩ = X j i a * v j := by
    intro i v
    simp only [mulVec, dotProduct, transpose_apply, sys_xi_apply, ite_mul, zero_mul]
    simp
  simp only [← mulVec_mulVec, hxi, Pi.sub_apply, sys_mulVec_apply]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (kk j)] in
/-- The OLS normal equations of one equation: `Xⱼ'(Yⱼ − Xⱼβ̂ⱼ) = 0`. -/
theorem sur_ols_normal {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (a : k) :
    ∑ i, X i a * (y i - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 := by
  have h1 : Xᵀ *ᵥ (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = Xᵀ *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  have h : Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 := by
    rw [mulVec_sub, h1, sub_self]
  have e : ∑ i, X i a * (y i - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) =
      (Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)))) a := by
    simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply]
  rw [e, h, Pi.zero_apply]

/-- **Hansen, §11.8** (p. 315): with common regressors `Xⱼ = X` the SUR (GLS) estimator equals
least squares for every nonsingular weight `W` (in particular `W = Σ̂⁻¹`). -/
theorem sur_eq_ols_common {k : Type*} [Fintype k] [DecidableEq k] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (W : Matrix ι ι ℝ)
    (hW : ((sysX (fun _ : ι => Xc))ᵀ * obsBlock (fun _ => W) * sysX (fun _ : ι => Xc)).det ≠ 0)
    (Y : Matrix n ι ℝ) :
    sysGLSv (fun _ : ι => Xc) W (sysY Y) = sysLS (fun _ : ι => Xc) Y := by
  refine sur_inv_mulVec_of hW ?_
  have h0 : ((sysX fun _ : ι => Xc)ᵀ * obsBlock (fun _ => W)) *ᵥ
      (sysY Y - sysX (fun _ : ι => Xc) *ᵥ sysLS (fun _ : ι => Xc) Y) = 0 := by
    ext ⟨j, a⟩
    rw [sur_resid_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [(eq_11_4 _ Y fun _ => hX).2 j']
    simp only [eqOLS, sysY]
    rw [sur_ols_normal Xc hX (fun i => Y i j') a, mul_zero]
  rw [mulVec_sub, sub_eq_zero] at h0
  rw [← mulVec_mulVec]
  exact h0.symm

/-- **Hansen, §11.8** (p. 316): with a diagonal weight `W = diag(w₁, …, w_m)`, `wⱼ ≠ 0` (for
example `Σ = diag(σ₁², …, σ_m²)` and `W = Σ⁻¹`), the GLS estimator equals equation-by-equation
least squares for any regressors. -/
theorem sur_eq_ols_diag (X : (j : ι) → Matrix n (kk j) ℝ) (hX : ∀ j, ((X j)ᵀ * X j).det ≠ 0)
    (w : ι → ℝ)
    (hW : ((sysX X)ᵀ * obsBlock (fun _ => diagonal w) * sysX X).det ≠ 0) (Y : Matrix n ι ℝ) :
    sysGLSv X (diagonal w) (sysY Y) = sysLS X Y := by
  refine sur_inv_mulVec_of hW ?_
  have h0 : ((sysX X)ᵀ * obsBlock (fun _ => diagonal w)) *ᵥ (sysY Y - sysX X *ᵥ sysLS X Y) =
      0 := by
    ext ⟨j, a⟩
    rw [sur_resid_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hj : j = j'
    · subst hj
      rw [(eq_11_4 _ Y hX).2 j]
      simp only [eqOLS, sysY]
      rw [sur_ols_normal (X j) (hX j) (fun i => Y i j) a, mul_zero]
    · rw [diagonal_apply_ne _ hj, zero_mul]
  rw [mulVec_sub, sub_eq_zero] at h0
  rw [← mulVec_mulVec]
  exact h0.symm

omit [Fintype n] [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, §11.8 (p. 316): for a diagonal matrix `diag(w₁, …, w_m)`,
`diag(w)X̄ᵢ = X̄ᵢ diag(w₁I_{k₁}, …, w_mI_{k_m})`; with `Σ = diag(σ₁², …, σ_m²)`,
`Σ^{-1/2} = diag(σⱼ⁻¹)` gives the weights `wⱼ = σⱼ⁻¹` (the book prints `σⱼ^{-1/2}`). -/
theorem sur_diag_scaling (X : (j : ι) → Matrix n (kk j) ℝ) (w : ι → ℝ) (i : n)
    [∀ j, DecidableEq (kk j)] :
    diagonal w * sysXi X i =
      sysXi X i * blockDiagonal' fun j => w j • (1 : Matrix (kk j) (kk j) ℝ) := by
  ext j ⟨l, a⟩
  rw [diagonal_mul, mul_apply, Fintype.sum_sigma, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single a]
    · by_cases h : l = j
      · subst h; simp [sys_xi_apply, mul_comm]
      · simp [sys_xi_apply, h]
    · intro b _ hb; simp [one_apply_ne hb]
    · simp
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ hl', mul_zero]
  · simp

/-- **Hansen, §11.8, printed scaling refuted** (p. 316): for `Σ = diag(σ₁², …, σ_m²)` the
diagonal entries of `Σ^{-1/2}` are `σⱼ⁻¹ = (√(σⱼ²))⁻¹`, not `σⱼ^{-1/2} = (√σⱼ)⁻¹`: at `σⱼ = 4`
these are `1/4` and `1/2`. -/
theorem sur_diag_printed_false : ¬ ∀ σ : ℝ, 0 < σ → (√(σ ^ 2))⁻¹ = (√σ)⁻¹ := by
  intro h
  have h4 := h 4 (by norm_num)
  rw [Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h4
  norm_num at h4

/-! ### Theorem 11.5: efficiency of SUR -/

/-- The expectation `E[A]` of a random matrix, entrywise. -/
noncomputable def sysE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p q : Type*}
    (A : Ω → Matrix p q ℝ) : Matrix p q ℝ :=
  Matrix.of fun a b => ∫ ω, A ω a b ∂P

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- `x'E[A]y = E[x'Ay]` for a random matrix with integrable entries. -/
theorem sur_quad_sysE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    {A : Ω → Matrix q q ℝ} (hA : ∀ a b, Integrable (fun ω => A ω a b) P) (x y : q → ℝ) :
    x ⬝ᵥ (sysE P A *ᵥ y) = ∫ ω, x ⬝ᵥ (A ω *ᵥ y) ∂P := by
  simp only [sysE, dotProduct, mulVec, of_apply]
  rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ =>
    ((hA a b).mul_const _)).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun b _ => (hA a b).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

omit [Fintype n] [DecidableEq n] [DecidableEq ι] in
/-- The entries of `X̄'MX̄` are integrable when the entries of `X̄` are square integrable. -/
theorem sur_integrable_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*}
    {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    (M : Matrix ι ι ℝ) (a b : q) : Integrable (fun ω => ((X ω)ᵀ * M * X ω) a b) P := by
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  refine integrable_finsetSum _ fun j' _ => integrable_finsetSum _ fun j _ => ?_
  have h := (hX j a).integrable_mul (hX j' b)
  have : (fun ω => X ω j a * M j j' * X ω j' b) = fun ω => M j j' * (X ω j a * X ω j' b) := by
    funext ω; ring
  rw [this]
  exact h.const_mul _

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- `u'Σu − 2u'v + v'Σ⁻¹v = (u − Σ⁻¹v)'Σ(u − Σ⁻¹v) ≥ 0` for `Σ > 0`. -/
theorem sur_pointwise_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (u v : ι → ℝ) [Fintype ι]
    [DecidableEq ι] :
    0 ≤ u ⬝ᵥ (S *ᵥ u) - 2 * (u ⬝ᵥ v) + v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have h := hS.posSemidef.dotProduct_mulVec_nonneg (u - S⁻¹ *ᵥ v)
  simp only [star_trivial] at h
  have e : (u - S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (u - S⁻¹ *ᵥ v)) =
      u ⬝ᵥ (S *ᵥ u) - 2 * (u ⬝ᵥ v) + v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    have h1 : S *ᵥ (S⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
    have h2 : S⁻¹ *ᵥ v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSt, h1, dotProduct_comm]
    rw [mulVec_sub, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2]
    rw [dotProduct_comm (S⁻¹ *ᵥ v) v]
    ring
  linarith

/-- **Hansen, hint to Exercise 11.12** (p. 331), a matrix Cauchy–Schwarz inequality:
`E[X̄'X̄](E[X̄'Σ⁻¹X̄])⁻¹E[X̄'X̄] ≤ E[X̄'ΣX̄]` for `Σ > 0`. -/
theorem sur_hint_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    [DecidableEq q] {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (sysE P (fun ω => (X ω)ᵀ * S * X ω) -
      sysE P (fun ω => (X ω)ᵀ * X ω) * (sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω))⁻¹ *
        sysE P (fun ω => (X ω)ᵀ * X ω)).PosSemidef := by
  set Q := sysE P (fun ω => (X ω)ᵀ * X ω)
  set Qs := sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω)
  set Om := sysE P (fun ω => (X ω)ᵀ * S * X ω)
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have hSit : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hsym : ∀ M : Matrix ι ι ℝ, Mᵀ = M →
      (sysE P (fun ω => (X ω)ᵀ * M * X ω))ᵀ = sysE P (fun ω => (X ω)ᵀ * M * X ω) := by
    intro M hM
    ext a b
    simp only [sysE, transpose_apply, of_apply]
    congr 1
    funext ω
    rw [← transpose_apply ((X ω)ᵀ * M * X ω), transpose_mul, transpose_mul, transpose_transpose,
      hM, Matrix.mul_assoc]
  have hQt : Qᵀ = Q := by
    have := hsym 1 transpose_one
    simp only [Matrix.mul_one] at this
    exact this
  have hQst : Qsᵀ = Qs := hsym _ hSit
  have hOmt : Omᵀ = Om := hsym _ hSt
  have hQsit : Qs⁻¹ᵀ = Qs⁻¹ := by rw [transpose_nonsing_inv, hQst]
  have hint1 : ∀ a b, Integrable (fun ω => ((X ω)ᵀ * X ω) a b) P := by
    intro a b
    have := sur_integrable_sandwich hX 1 a b
    simpa only [Matrix.mul_one] using this
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, transpose_mul, hOmt,
      hQt, hQsit, Matrix.mul_assoc]
  simp only [star_trivial]
  set w := Qs⁻¹ *ᵥ (Q *ᵥ z)
  have hQsu : IsUnit Qs.det ∨ ¬ IsUnit Qs.det := em _
  -- `z'QQs⁻¹Qz = z'Qw = w'Qs w` (when `Qs` is singular both `Qs⁻¹ = 0` sides vanish)
  have hzQw : z ⬝ᵥ ((Q * Qs⁻¹ * Q) *ᵥ z) = z ⬝ᵥ (Q *ᵥ w) := by
    simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  have hwQw : w ⬝ᵥ (Qs *ᵥ w) = z ⬝ᵥ (Q *ᵥ w) := by
    rcases hQsu with hu | hu
    · have : Qs *ᵥ w = Q *ᵥ z := by
        simp only [w, mulVec_mulVec]
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
      rw [this, dotProduct_mulVec, ← mulVec_transpose, hQt, dotProduct_comm]
    · have : Qs⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ hu
      simp [w, this]
  have hA1 := sur_integrable_sandwich hX S
  have hA2 := hint1
  have hA3 := sur_integrable_sandwich hX S⁻¹
  have hI : ∀ (A : Ω → Matrix q q ℝ), (∀ a b, Integrable (fun ω => A ω a b) P) →
      ∀ x y : q → ℝ, Integrable (fun ω => x ⬝ᵥ (A ω *ᵥ y)) P := by
    intro A hA x y
    simp only [dotProduct, mulVec]
    exact integrable_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ =>
      (hA a b).mul_const _).const_mul _
  have key : z ⬝ᵥ ((Om - Q * Qs⁻¹ * Q) *ᵥ z) =
      ∫ ω, (z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) - 2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w)) +
        w ⬝ᵥ (((X ω)ᵀ * S⁻¹ * X ω) *ᵥ w)) ∂P := by
    have hf : Integrable (fun ω => z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) -
        2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w))) P :=
      (hI _ hA1 z z).sub ((hI _ hA2 z w).const_mul 2)
    have h2 : Integrable (fun ω => 2 * (z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w))) P :=
      (hI _ hA2 z w).const_mul 2
    have q1 : ∫ ω, z ⬝ᵥ (((X ω)ᵀ * S * X ω) *ᵥ z) ∂P = z ⬝ᵥ (Om *ᵥ z) :=
      (sur_quad_sysE hA1 z z).symm
    have q2 : ∫ ω, z ⬝ᵥ (((X ω)ᵀ * X ω) *ᵥ w) ∂P = z ⬝ᵥ (Q *ᵥ w) :=
      (sur_quad_sysE hA2 z w).symm
    have q3 : ∫ ω, w ⬝ᵥ (((X ω)ᵀ * S⁻¹ * X ω) *ᵥ w) ∂P = w ⬝ᵥ (Qs *ᵥ w) :=
      (sur_quad_sysE hA3 w w).symm
    symm
    rw [integral_add hf (hI _ hA3 w w), integral_sub (hI _ hA1 z z) h2, integral_const_mul,
      q1, q2, q3, sub_mulVec, dotProduct_sub, hzQw, hwQw]
    ring
  rw [key]
  refine integral_nonneg fun ω => ?_
  have h := sur_pointwise_nonneg hS (X ω *ᵥ z) (X ω *ᵥ w)
  have e : ∀ (M : Matrix ι ι ℝ) (x y : q → ℝ),
      x ⬝ᵥ (((X ω)ᵀ * M * X ω) *ᵥ y) = (X ω *ᵥ x) ⬝ᵥ (M *ᵥ (X ω *ᵥ y)) := by
    intro M x y
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e2 := e 1 z w
  simp only [Matrix.mul_one, one_mulVec] at e2
  rw [e S z z, e2, e S⁻¹ w w]
  exact h

/-- **Hansen, Theorem 11.5** (p. 314, Exercise 11.12): if `Σ > 0` and `Q = E[X̄'X̄]`,
`E[X̄'Σ⁻¹X̄]` are nonsingular, then `V*_β = (E[X̄'Σ⁻¹X̄])⁻¹ ≤ Q⁻¹E[X̄'ΣX̄]Q⁻¹ = V_β` (the latter
the homoskedastic `V_β` of (11.10)), so SUR is asymptotically at least as efficient as least
squares. -/
theorem theorem_11_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Type*} [Fintype q]
    [DecidableEq q] {X : Ω → Matrix ι q ℝ} (hX : ∀ j a, MemLp (fun ω => X ω j a) 2 P)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hQ : (sysE P (fun ω => (X ω)ᵀ * X ω)).det ≠ 0) :
    ((sysE P (fun ω => (X ω)ᵀ * X ω))⁻¹ * sysE P (fun ω => (X ω)ᵀ * S * X ω) *
        (sysE P (fun ω => (X ω)ᵀ * X ω))⁻¹ -
      (sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω))⁻¹).PosSemidef := by
  set Q := sysE P (fun ω => (X ω)ᵀ * X ω)
  set Qs := sysE P (fun ω => (X ω)ᵀ * S⁻¹ * X ω)
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hQt : Qᵀ = Q := by
    ext a b
    simp only [Q, sysE, transpose_apply, of_apply, mul_apply]
    exact integral_congr_ae (ae_of_all _ fun ω => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h := (sur_hint_ineq hX hS).mul_mul_conjTranspose_same Q⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hQt, Matrix.mul_sub,
    Matrix.sub_mul] at h
  have e : Q⁻¹ * (Q * Qs⁻¹ * Q) * Q⁻¹ = Qs⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv _ hQu, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hQu,
      Matrix.one_mul]
  rw [e] at h
  exact h

end Hansen.MultivariateRegression
