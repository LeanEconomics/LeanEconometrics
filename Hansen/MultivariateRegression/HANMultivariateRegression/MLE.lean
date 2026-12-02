/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateRegression.SUR
import HAYMaximumLikelihoodExamples.MultivariateRegression

/-!
# Gaussian maximum likelihood for regression systems

Hansen, *Econometrics* (2022), §11.9, pp. 316–317. With `e ~ N(0, Σ)` independent of the
regressors and `S = Σ⁻¹`, the log-likelihood of the sample is
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2) log det S − ½ ∑ᵢ (Yᵢ − X̄ᵢβ)'S(Yᵢ − X̄ᵢβ)` (`sysLogLik`).

Proved:
* `∑ᵢ rᵢ'Srᵢ = n tr(SΣ̂(β))` (`mle_rss_trace`), so `ℓₙ = const + (n/2)(log det S − tr(SΣ̂(β)))`
  (`mle_loglik_trace`);
* the first-order condition in `β`: for fixed `S` the residual sum of squares decomposes as
  `RSS(β) = RSS(β̂(S)) + (β − β̂(S))'G(β − β̂(S))` around the GLS estimator `β̂(S)`
  (`mle_rss_decomp`), so `β̂(S)` is the unique maximiser of `ℓₙ(·, S)` when `G` is positive
  definite (`mle_beta_step`);
* the first-order condition in `S`: `Σ̂(β)⁻¹` is the unique maximiser of `ℓₙ(β, ·)` (Hayashi's
  `mvr_logdet_trace`) (`mle_sigma_step`);
* **§11.9**: a maximum-likelihood estimator `(β̂, Ŝ)` satisfies `β̂ = β̂_GLS(Ŝ)`,
  `Ŝ⁻¹ = Σ̂(β̂)`, the fixed point of iterated SUR (`mle_eq_iterated_sur`); with common regressors
  `β̂_mle = β̂_ols` and `Σ̂_mle = Σ̂_ols` (`mle_common`).

Hansen's "first-order conditions" via the matrix derivatives of Appendix A.20 are replaced by
the corresponding exact maximisation statements (the derivative of `log det` is F1's
`calc_logdet_posDef`; the maximisation argument needs no calculus).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory Econometrics.MatrixAlgebra

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {kk : ι → Type*}
  [∀ j, Fintype (kk j)] [∀ j, DecidableEq (kk j)]

/-- The residual `rᵢ(β) = Yᵢ − X̄ᵢβ`. -/
def sysResid (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (b : (Σ j, kk j) → ℝ) (i : n) :
    ι → ℝ :=
  Y i - sysXi X i *ᵥ b

/-- The weighted residual sum of squares `∑ᵢ rᵢ(β)'S rᵢ(β)`. -/
def sysRSS (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (b : (Σ j, kk j) → ℝ)
    (S : Matrix ι ι ℝ) : ℝ :=
  ∑ i, sysResid X Y b i ⬝ᵥ (S *ᵥ sysResid X Y b i)

/-- Hansen, p. 316: the Gaussian log-likelihood
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2) log det S − ½ ∑ᵢ (Yᵢ − X̄ᵢβ)'S(Yᵢ − X̄ᵢβ)`. -/
noncomputable def sysLogLik (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  -((Fintype.card n : ℝ) * Fintype.card ι / 2) * Real.log (2 * Real.pi) +
    (Fintype.card n : ℝ) / 2 * Real.log S.det - sysRSS X Y b S / 2

/-- The GLS weight matrix `G(S) = ∑ᵢ X̄ᵢ'SX̄ᵢ`. -/
def sysG (X : (j : ι) → Matrix n (kk j) ℝ) (S : Matrix ι ι ℝ) :
    Matrix (Σ j, kk j) (Σ j, kk j) ℝ :=
  ∑ i, (sysXi X i)ᵀ * S * sysXi X i

omit [DecidableEq n] [DecidableEq ι] [∀ j, DecidableEq (kk j)] in
/-- `tr(S rr') = r'Sr`. -/
theorem mle_trace_vecMulVec (S : Matrix ι ι ℝ) (r : ι → ℝ) :
    (S * vecMulVec r r).trace = r ⬝ᵥ (S *ᵥ r) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, p. 316: `∑ᵢ rᵢ'Srᵢ = n tr(SΣ̂(β))` with `Σ̂(β) = n⁻¹∑ᵢ rᵢrᵢ'` (for `n ≥ 1`). -/
theorem mle_rss_trace [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) :
    sysRSS X Y b S = (Fintype.card n : ℝ) * (S * sysSigmaHat X Y b).trace := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sysSigmaHat, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul, Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun i _ => (mle_trace_vecMulVec S _).symm

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, p. 316, the log-likelihood in trace form:
`ℓₙ(β, S) = −(nm/2) log(2π) + (n/2)(log det S − tr(SΣ̂(β)))`. -/
theorem mle_loglik_trace [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (S : Matrix ι ι ℝ) :
    sysLogLik X Y b S = -((Fintype.card n : ℝ) * Fintype.card ι / 2) * Real.log (2 * Real.pi) +
      (Fintype.card n : ℝ) / 2 * (Real.log S.det - (S * sysSigmaHat X Y b).trace) := by
  rw [sysLogLik, mle_rss_trace]
  ring

/-- The GLS normal equations: `∑ᵢ X̄ᵢ'S(Yᵢ − X̄ᵢβ̂(S)) = 0`. -/
theorem mle_normal_eq (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) (S : Matrix ι ι ℝ)
    (hG : (sysG X S).det ≠ 0) :
    ∑ i, ((sysXi X i)ᵀ * S) *ᵥ sysResid X Y (sysGLSv X S (sysY Y)) i = 0 := by
  have hb := eq_11_17 X S Y
  simp only [sysResid, mulVec_sub, Finset.sum_sub_distrib, mulVec_mulVec, ← sum_mulVec]
  rw [hb]
  change _ - sysG X S *ᵥ ((sysG X S)⁻¹ *ᵥ _) = 0
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG), one_mulVec, sub_self]

/-- Hansen, §11.9, the first-order condition in `β`: for `S` symmetric and `G(S)` nonsingular,
`RSS(β) = RSS(β̂(S)) + (β − β̂(S))'G(S)(β − β̂(S))`, with `β̂(S)` the GLS estimator. -/
theorem mle_rss_decomp (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) {S : Matrix ι ι ℝ}
    (hSt : Sᵀ = S) (hG : (sysG X S).det ≠ 0) (b : (Σ j, kk j) → ℝ) :
    sysRSS X Y b S = sysRSS X Y (sysGLSv X S (sysY Y)) S +
      (b - sysGLSv X S (sysY Y)) ⬝ᵥ (sysG X S *ᵥ (b - sysGLSv X S (sysY Y))) := by
  set bg := sysGLSv X S (sysY Y)
  set d := b - bg
  have hN := mle_normal_eq X Y S hG
  have hr : ∀ i, sysResid X Y b i = sysResid X Y bg i - sysXi X i *ᵥ d := by
    intro i
    simp only [sysResid, d, mulVec_sub]
    abel
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hSt, dotProduct_comm]
  have hcross : ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) = 0 := by
    have : ∀ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) =
        d ⬝ᵥ (((sysXi X i)ᵀ * S) *ᵥ sysResid X Y bg i) := by
      intro i
      symm
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [Finset.sum_congr rfl fun i _ => this i, ← dotProduct_sum, hN, dotProduct_zero]
  have hquad : ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ (sysXi X i *ᵥ d)) = d ⬝ᵥ (sysG X S *ᵥ d) := by
    simp only [sysG, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec d, vecMul_transpose]
  simp only [sysRSS, hr, mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib]
  rw [← hquad]
  have h2 : ∑ i, sysResid X Y bg i ⬝ᵥ (S *ᵥ (sysXi X i *ᵥ d)) =
      ∑ i, (sysXi X i *ᵥ d) ⬝ᵥ (S *ᵥ sysResid X Y bg i) :=
    Finset.sum_congr rfl fun i _ => hsym _ _
  rw [h2, hcross]
  ring

/-- Hansen, §11.9, the `β`-step: for `S` symmetric with `G(S) > 0`, the GLS estimator `β̂(S)`
maximises `ℓₙ(·, S)`, uniquely. -/
theorem mle_beta_step (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ) {S : Matrix ι ι ℝ}
    (hSt : Sᵀ = S) (hG : (sysG X S).PosDef) (b : (Σ j, kk j) → ℝ) :
    sysLogLik X Y b S ≤ sysLogLik X Y (sysGLSv X S (sysY Y)) S ∧
      (sysLogLik X Y b S = sysLogLik X Y (sysGLSv X S (sysY Y)) S →
        b = sysGLSv X S (sysY Y)) := by
  have hd := mle_rss_decomp X Y hSt hG.det_pos.ne' b
  have hq : 0 ≤ (b - sysGLSv X S (sysY Y)) ⬝ᵥ
      (sysG X S *ᵥ (b - sysGLSv X S (sysY Y))) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (b - sysGLSv X S (sysY Y))
  refine ⟨?_, fun h => ?_⟩
  · simp only [sysLogLik, hd]; linarith
  · simp only [sysLogLik, hd] at h
    by_contra hne
    have hpos := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    linarith

omit [DecidableEq n] [∀ j, DecidableEq (kk j)] in
/-- Hansen, §11.9, the `S`-step: if `Σ̂(β) > 0` then `S = Σ̂(β)⁻¹` maximises `ℓₙ(β, ·)` over
positive definite `S`, uniquely (Hayashi's `mvr_logdet_trace`). -/
theorem mle_sigma_step [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    (b : (Σ j, kk j) → ℝ) (hSg : (sysSigmaHat X Y b).PosDef) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    sysLogLik X Y b A ≤ sysLogLik X Y b (sysSigmaHat X Y b)⁻¹ ∧
      (sysLogLik X Y b A = sysLogLik X Y b (sysSigmaHat X Y b)⁻¹ →
        A = (sysSigmaHat X Y b)⁻¹) := by
  obtain ⟨⟨-, hmax⟩, huniq⟩ := Hayashi.MaximumLikelihoodExamples.mvr_logdet_trace hSg
  have hle := hmax ⟨A, hA, rfl⟩
  have hn : (0 : ℝ) < Fintype.card n / 2 := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    linarith
  simp only [mle_loglik_trace]
  refine ⟨by nlinarith, fun h => huniq A hA ?_⟩
  have h' := add_left_cancel h
  exact mul_left_cancel₀ hn.ne' h'

/-- **Hansen, §11.9** (p. 316): a Gaussian maximum-likelihood estimator `(β̂, Ŝ)` (maximising
`ℓₙ` over `β` and positive definite `S`), with `Ŝ > 0`, `G(Ŝ) > 0` and `Σ̂(β̂) > 0`, satisfies
`β̂ = (∑ᵢ X̄ᵢ'Σ̂⁻¹X̄ᵢ)⁻¹∑ᵢ X̄ᵢ'Σ̂⁻¹Yᵢ` and `Ŝ = Σ̂(β̂)⁻¹`: the MLE is a fixed point of iterated
SUR. -/
theorem mle_eq_iterated_sur [Nonempty n] (X : (j : ι) → Matrix n (kk j) ℝ) (Y : Matrix n ι ℝ)
    {bh : (Σ j, kk j) → ℝ} {Sh : Matrix ι ι ℝ}
    (hmax : ∀ b A, A.PosDef → sysLogLik X Y b A ≤ sysLogLik X Y bh Sh) (hSh : Sh.PosDef)
    (hG : (sysG X Sh).PosDef) (hSg : (sysSigmaHat X Y bh).PosDef) :
    bh = sysGLSv X Sh (sysY Y) ∧ Sh = (sysSigmaHat X Y bh)⁻¹ := by
  have hSt : Shᵀ = Sh := hSh.isHermitian.eq
  obtain ⟨hb1, hb2⟩ := mle_beta_step X Y hSt hG bh
  obtain ⟨hs1, hs2⟩ := mle_sigma_step X Y bh hSg hSh
  have e1 := hmax (sysGLSv X Sh (sysY Y)) Sh hSh
  have e2 := hmax bh (sysSigmaHat X Y bh)⁻¹ hSg.inv
  exact ⟨hb2 (le_antisymm hb1 e1), hs2 (le_antisymm hs1 e2)⟩

omit [DecidableEq n] in
/-- **Hansen, §11.9** (p. 316): with common regressors `X̄ᵢ = Iₘ ⊗ Xᵢ'` the maximum-likelihood
estimator is least squares: `β̂_mle = β̂_ols` and `Σ̂_mle = Ŝ⁻¹ = Σ̂_ols`. -/
theorem mle_common [Nonempty n] {k : Type*} [Fintype k] [DecidableEq k] (Xc : Matrix n k ℝ)
    (hX : (Xcᵀ * Xc).det ≠ 0) (Y : Matrix n ι ℝ) {bh : (Σ _ : ι, k) → ℝ} {Sh : Matrix ι ι ℝ}
    (hmax : ∀ b A, A.PosDef →
      sysLogLik (fun _ : ι => Xc) Y b A ≤ sysLogLik (fun _ : ι => Xc) Y bh Sh)
    (hSh : Sh.PosDef) (hG : (sysG (fun _ : ι => Xc) Sh).PosDef)
    (hSg : (sysSigmaHat (fun _ : ι => Xc) Y bh).PosDef) :
    bh = sysLS (fun _ : ι => Xc) Y ∧
      Sh⁻¹ = sysSigmaHat (fun _ : ι => Xc) Y (sysLS (fun _ : ι => Xc) Y) := by
  classical
  obtain ⟨h1, h2⟩ := mle_eq_iterated_sur _ Y hmax hSh hG hSg
  have hW : ((sysX (fun _ : ι => Xc))ᵀ * obsBlock (fun _ => Sh) *
      sysX (fun _ : ι => Xc)).det ≠ 0 := by
    rw [sys_sandwich_sum]; exact hG.det_pos.ne'
  have hb : bh = sysLS (fun _ : ι => Xc) Y := h1.trans (sur_eq_ols_common Xc hX Sh hW Y)
  refine ⟨hb, ?_⟩
  rw [h2, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSg.det_pos.ne'), hb]

end Hansen.MultivariateRegression
