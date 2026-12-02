/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.FIML
import EMFMatrixAlgebra.Idempotent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Limited-information maximum likelihood (Hayashi, §8.6, pp. 538–543)

* `eq_8_6_3`: the equation of interest `y_m = γ'ỹ + β'x̃ + ε_m` together with the reduced-form
  equations `ỹ = Π̃'x + ṽ` is the complete system `Γ̄ȳ + B̄x = ε̄` with `Γ̄ = [1 −γ'; 0 I]`;
  `eq_8_6_5`: `|Γ̄| = 1`; `eq_8_6_6`: the LIML objective is the FIML objective with
  `log|Γ̄|² = 0`.
* `kClass`, `eq_8_6_9`: the `k`-class estimator `[Z'(I − kM)Z]⁻¹Z'(I − kM)y`; `kclass_ols`
  (`k = 0` is OLS) and `kclass_tsls` (`k = 1` is 2SLS, (3.8.3′)).
* `liml_W_sub`: `W̃ − W = [y : Ỹ]'(P − P̃)[y : Ỹ]` is positive semidefinite when the included
  instruments are among the instruments (`X̃ = XC`), so the smallest root `k` of `W̃W⁻¹`
  (as the minimum of the variance ratio `b'W̃b/b'Wb`, `limlK`) satisfies `k ≥ 1`
  (`liml_k_ge_one`), and `k = 1` (`LR = n log k = 0`) when `W̃ − W` is singular
  (`liml_k_eq_one`).

Not formalised (Hayashi cites them): that the LIML estimator is the `k`-class estimator with this
`k` and that `LR = n log k` (8.6.12) (derivation in Davidson–MacKinnon 1993, pp. 645–649); that
`k = 1` in the just-identified case (Davidson–MacKinnon p. 647); the asymptotic equivalence of
LIML and 2SLS (Amemiya 1985, §7.3.4); the finite-sample moment facts of p. 542.
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra

variable {Mm K : Type*} [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K]

/-- Hayashi, (8.6.4), p. 539: `Γ̄ = [1 −γ'; 0 I]` for the system of `1 + Mₘ` equations
(rows and columns indexed by `Unit ⊕ Mₘ`, the first being `y_m`). -/
def limlGamma (γ : Mm → ℝ) : Matrix (Unit ⊕ Mm) (Unit ⊕ Mm) ℝ :=
  fromBlocks 1 (Matrix.of fun _ j => -γ j) 0 1

/-- Hayashi, (8.6.4), p. 539: `B̄ = [−β̄'; −Π̃']`, `β̄ = (β', 0')'` padding the included
predetermined variables to `x`. -/
def limlB (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) : Matrix (Unit ⊕ Mm) K ℝ :=
  Matrix.of (Sum.elim (fun _ => -bbar) fun j => -Ptᵀ j)

omit [DecidableEq K] in
/-- **Hayashi, (8.6.1)–(8.6.3)**, pp. 538–539: the first row of `Γ̄ȳ + B̄x` is
`y_m − γ'ỹ − β̄'x` (the structural equation (8.6.1)) and the other rows are `ỹ − Π̃'x`
(the reduced-form equations (8.6.2)). -/
theorem eq_8_6_3 (γ : Mm → ℝ) (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) (ym : ℝ) (yt : Mm → ℝ)
    (x : K → ℝ) :
    (limlGamma γ *ᵥ Sum.elim (fun _ => ym) yt + limlB bbar Pt *ᵥ x) (Sum.inl ()) =
        ym - γ ⬝ᵥ yt - bbar ⬝ᵥ x ∧
      ∀ j, (limlGamma γ *ᵥ Sum.elim (fun _ => ym) yt + limlB bbar Pt *ᵥ x) (Sum.inr j) =
        yt j - (Ptᵀ *ᵥ x) j := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [limlGamma, limlB, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.univ_unit, Finset.sum_singleton, one_apply_eq, one_mul, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · simp only [limlGamma, limlB, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.univ_unit, Finset.sum_singleton, Matrix.zero_apply, zero_mul, zero_add, one_apply,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, transpose_apply]
    ring

omit [DecidableEq K] in
/-- **Hayashi, (8.6.5)**, p. 539: `|Γ̄| = 1 ≠ 0`, so (8.6.3) is a complete system. -/
theorem eq_8_6_5 (γ : Mm → ℝ) : (limlGamma γ).det = 1 := by
  rw [limlGamma, det_fromBlocks_zero₂₁, det_one, det_one, one_mul]

omit [DecidableEq K] in
/-- **Hayashi, (8.6.6)**, p. 539: with `|Γ̄| = 1`, the FIML log likelihood (8.5.19) of the
system (8.6.3) is `−((1 + Mₘ)/2)log(2π) − ½log|Σ̄| − ½(Γ̄ȳ + B̄x)'Σ̄⁻¹(Γ̄ȳ + B̄x)`: the LIML
objective (8.6.6) is the average of these terms. -/
theorem eq_8_6_6 (γ : Mm → ℝ) (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) (yb : Unit ⊕ Mm → ℝ)
    (x : K → ℝ) (S : Matrix (Unit ⊕ Mm) (Unit ⊕ Mm) ℝ) :
    fimlLogF yb x (limlGamma γ) (limlB bbar Pt) S =
      -((Fintype.card (Unit ⊕ Mm) : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
        (1 / 2) * ((limlGamma γ *ᵥ yb + limlB bbar Pt *ᵥ x) ⬝ᵥ
          (S⁻¹ *ᵥ (limlGamma γ *ᵥ yb + limlB bbar Pt *ᵥ x))) := by
  rw [fimlLogF, eq_8_6_5, one_pow, Real.log_one, mul_zero, add_zero]

/-! ### The `k`-class estimator -/

/-- Hayashi, (8.6.9), p. 541: the `k`-class estimator `[Z'(I − kM)Z]⁻¹Z'(I − kM)y`,
`M = I − X(X'X)⁻¹X'` (F1's `annMat`). -/
noncomputable def kClass {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (k : ℝ) (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) : L → ℝ :=
  (Zᵀ * (1 - k • annMat X) * Z)⁻¹ *ᵥ (Zᵀ *ᵥ ((1 - k • annMat X) *ᵥ y))

omit [Fintype Mm] [DecidableEq Mm] in
/-- **Hayashi, p. 541**: the OLS estimator is the `k`-class estimator with `k = 0`. -/
theorem kclass_ols {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) :
    kClass 0 Z X y = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) := by
  simp [kClass]

omit [Fintype Mm] [DecidableEq Mm] in
/-- **Hayashi, p. 541** (with (3.8.3′), p. 230): the 2SLS estimator
`[Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y = (Z'PZ)⁻¹Z'Py` is the `k`-class estimator with `k = 1`; hence
LIML = 2SLS numerically when its `k` equals one (the just-identified case). -/
theorem kclass_tsls {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) :
    kClass 1 Z X y = (Zᵀ * projMat X * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (projMat X *ᵥ y)) ∧
      (Zᵀ * projMat X * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (projMat X *ᵥ y)) =
        (Zᵀ * X * (Xᵀ * X)⁻¹ * Xᵀ * Z)⁻¹ *ᵥ ((Zᵀ * X * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ y) := by
  have h : (1 : Matrix n n ℝ) - (1 : ℝ) • annMat X = projMat X := by
    rw [one_smul, annMat, sub_sub_cancel]
  refine ⟨by rw [kClass, h], ?_⟩
  simp only [projMat, Matrix.mul_assoc, mulVec_mulVec]

/-! ### The LIML `k` -/

/-- Hayashi, (8.6.10), p. 541: the LIML `k`, the smallest characteristic root of `W̃W⁻¹`, as the
minimum of the variance ratio `b'W̃b/b'Wb` over `b ≠ 0` (the two agree for `W` positive
definite, the generalised Rayleigh principle, F1's `GenEigen`/`Rayleigh`). -/
noncomputable def limlK {ι : Type*} [Fintype ι] (Wt W : Matrix ι ι ℝ) : ℝ :=
  sInf {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (Wt *ᵥ b) / b ⬝ᵥ (W *ᵥ b)}

omit [Fintype Mm] [DecidableEq Mm] in
/-- Hayashi, (8.6.11), p. 541: with `X̃ = XC` (the included predetermined variables are among
the instruments), `W̃ − W = [y : Ỹ]'(M̃ − M)[y : Ỹ] = (PM̃[y : Ỹ])'(PM̃[y : Ỹ])` is positive
semidefinite, `W̃ = [y : Ỹ]'M̃[y : Ỹ]`, `W = [y : Ỹ]'M[y : Ỹ]`. -/
theorem liml_W_sub {n Kt ι : Type*} [Fintype n] [DecidableEq n] [Fintype Kt] [DecidableEq Kt]
    [Finite ι] (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix K Kt ℝ)
    (hXt : ((X * C)ᵀ * (X * C)).det ≠ 0) (Yb : Matrix n ι ℝ) :
    Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb =
        (projMat X * annMat (X * C) * Yb)ᵀ * (projMat X * annMat (X * C) * Yb) ∧
      (Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb).PosSemidef := by
  have hPP : projMat X * projMat (X * C) = projMat (X * C) := by
    have hPX : projMat X * (X * C) = X * C := by
      rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]
    have e : projMat (X * C) = (X * C) * (((X * C)ᵀ * (X * C))⁻¹ * (X * C)ᵀ) := by
      rw [projMat, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, hPX]
  have hPtP : projMat (X * C) * projMat X = projMat (X * C) := by
    have h := congrArg transpose hPP
    rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose] at h
  have hPi : projMat X * projMat X = projMat X := idem_projMat_idempotent X hX
  have hPti : projMat (X * C) * projMat (X * C) = projMat (X * C) :=
    idem_projMat_idempotent (X * C) hXt
  have hkey : annMat (X * C) - annMat X =
      (projMat X * annMat (X * C))ᵀ * (projMat X * annMat (X * C)) := by
    rw [transpose_mul, idem_annMat_transpose, idem_projMat_transpose,
      show annMat (X * C) * projMat X * (projMat X * annMat (X * C)) =
        annMat (X * C) * (projMat X * projMat X) * annMat (X * C) by
        simp only [Matrix.mul_assoc], hPi]
    simp only [annMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPtP,
      hPP, hPti]
    abel
  have e : Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb =
      (projMat X * annMat (X * C) * Yb)ᵀ * (projMat X * annMat (X * C) * Yb) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hkey, transpose_mul (projMat X * annMat (X * C))]
    simp only [Matrix.mul_assoc]
  refine ⟨e, ?_⟩
  rw [e]
  have h := posSemidef_conjTranspose_mul_self (projMat X * annMat (X * C) * Yb)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- Hayashi, p. 541: if `W` is positive definite and `W̃ − W` positive semidefinite, every variance
ratio is at least one, so `k ≥ 1` (hence `LR = n log k ≥ 0`). -/
theorem liml_k_ge_one {ι : Type*} [Fintype ι] [Nonempty ι] {Wt W : Matrix ι ι ℝ}
    (hW : W.PosDef) (h : (Wt - W).PosSemidef) : 1 ≤ limlK Wt W := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_csInf ⟨_, Pi.single i 1, by simp, rfl⟩ ?_
  rintro r ⟨b, hb, rfl⟩
  have hpos := hW.dotProduct_mulVec_pos hb
  simp only [star_trivial] at hpos
  have hq := h.dotProduct_mulVec_nonneg b
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hq
  rw [le_div_iff₀ hpos]
  linarith

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- Hayashi, (8.6.12), p. 541: if moreover `(W̃ − W)b = 0` for some `b ≠ 0` (`W̃ − W` singular,
which is what happens in the just-identified case), then `k = 1` and `LR = n log k = 0`. -/
theorem liml_k_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {Wt W : Matrix ι ι ℝ}
    (hW : W.PosDef) (h : (Wt - W).PosSemidef) {b : ι → ℝ} (hb : b ≠ 0)
    (hb0 : (Wt - W) *ᵥ b = 0) (n : ℝ) : limlK Wt W = 1 ∧ n * Real.log (limlK Wt W) = 0 := by
  have hpos := hW.dotProduct_mulVec_pos hb
  simp only [star_trivial] at hpos
  have heq : b ⬝ᵥ (Wt *ᵥ b) = b ⬝ᵥ (W *ᵥ b) := by
    have := congrArg (b ⬝ᵥ ·) hb0
    simp only [sub_mulVec, dotProduct_sub, dotProduct_zero] at this
    linarith
  have hk : limlK Wt W = 1 := le_antisymm
    (csInf_le ⟨1, fun r ⟨b', hb', hr⟩ => by
      have := liml_k_ge_one hW h
      have hpos' := hW.dotProduct_mulVec_pos hb'
      simp only [star_trivial] at hpos'
      have hq := h.dotProduct_mulVec_nonneg b'
      simp only [star_trivial, sub_mulVec, dotProduct_sub] at hq
      rw [hr, le_div_iff₀ hpos']
      linarith⟩ ⟨b, hb, by rw [heq, div_self hpos.ne']⟩)
    (liml_k_ge_one hW h)
  rw [hk, Real.log_one, mul_zero]
  exact ⟨rfl, rfl⟩

/-- The selection of the included predetermined variables `x̃` from `x = (x̃', x₂')'`. -/
def limlSel (Kt K2 : Type*) [DecidableEq Kt] [DecidableEq K2] : Matrix (Kt ⊕ K2) Kt ℝ :=
  Matrix.of fun a j => if a = Sum.inl j then 1 else 0

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- **Hayashi, p. 541** ("`k = 1` in this case", cited to Davidson–MacKinnon, p. 647): if the
equation is just identified, i.e. the number of excluded predetermined variables equals the
number `Mₘ` of included endogenous variables (`K = Lₘ`), then `W̃ − W = (PM̃[y : Ỹ])'(PM̃[y : Ỹ])`
is singular (`X'M̃[y : Ỹ]` has at most `Mₘ` nonzero rows, as `X̃'M̃ = 0`, against `1 + Mₘ`
columns), so `k = 1` and `LR = n log k = 0`. -/
theorem liml_just_identified {n Kt K2 Mt : Type*} [Fintype n] [DecidableEq n] [Fintype Kt]
    [DecidableEq Kt] [Fintype K2] [DecidableEq K2] [Fintype Mt]
    (hcard : Fintype.card K2 = Fintype.card Mt) (X : Matrix n (Kt ⊕ K2) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hXt : ((X * limlSel Kt K2)ᵀ * (X * limlSel Kt K2)).det ≠ 0)
    (Yb : Matrix n (Unit ⊕ Mt) ℝ) (hW : (Ybᵀ * annMat X * Yb).PosDef) (nn : ℝ) :
    limlK (Ybᵀ * annMat (X * limlSel Kt K2) * Yb) (Ybᵀ * annMat X * Yb) = 1 ∧
      nn * Real.log (limlK (Ybᵀ * annMat (X * limlSel Kt K2) * Yb) (Ybᵀ * annMat X * Yb)) = 0 := by
  classical
  set S := limlSel Kt K2
  set Mt' := annMat (X * S)
  obtain ⟨heq, hpsd⟩ := liml_W_sub X hX S hXt Yb
  have hXS : ∀ t j, (X * S) t j = X t (Sum.inl j) := fun t j => by
    simp [S, limlSel, Matrix.mul_apply]
  have hM0 : (X * S)ᵀ * Mt' = 0 := by
    have h := idem_annMat_mul_self (X * S) hXt
    have h' := congrArg transpose h
    rwa [transpose_mul, idem_annMat_transpose, transpose_zero] at h'
  have hrow : ∀ j c, (Xᵀ * Mt' * Yb) (Sum.inl j) c = 0 := fun j c => by
    have : (Xᵀ * Mt' * Yb) (Sum.inl j) c = ((X * S)ᵀ * Mt' * Yb) j c := by
      simp only [Matrix.mul_apply, transpose_apply, hXS]
    rw [this, hM0, Matrix.zero_mul, Matrix.zero_apply]
  set F : Matrix K2 (Unit ⊕ Mt) ℝ := Matrix.of fun k c => (Xᵀ * Mt' * Yb) (Sum.inr k) c
  have hdim : Module.finrank ℝ (K2 → ℝ) < Module.finrank ℝ (Unit ⊕ Mt → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨b, hbker, hb⟩ := Submodule.ne_bot_iff _ |>.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toLin' F) hdim)
  have hFb : F *ᵥ b = 0 := by simpa using hbker
  have hAb : (Xᵀ * Mt' * Yb) *ᵥ b = 0 := by
    funext a
    cases a with
    | inl j => simp [mulVec, dotProduct, hrow]
    | inr k => simpa [F, mulVec, dotProduct] using congrFun hFb k
  have hGb : (projMat X * Mt' * Yb) *ᵥ b = 0 := by
    rw [show projMat X * Mt' * Yb = X * (Xᵀ * X)⁻¹ * (Xᵀ * Mt' * Yb) by
      simp only [projMat, Matrix.mul_assoc], ← mulVec_mulVec, hAb, mulVec_zero]
  have hb0 : (Ybᵀ * Mt' * Yb - Ybᵀ * annMat X * Yb) *ᵥ b = 0 := by
    rw [heq, ← mulVec_mulVec, hGb, mulVec_zero]
  exact liml_k_eq_one hW hpsd hb hb0 nn

end Hayashi.MaximumLikelihoodExamples
