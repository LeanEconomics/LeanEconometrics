/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Propositions
import HAYSingleEquationGMM.Testing

/-!
# The Hausman test: random versus fixed effects

Hayashi, *Econometrics* (2000), (5.2.18)–(5.2.22) and Proposition 5.2, pp. 334–335, and
Appendix 5.A, pp. 346–349.

The fixed-effects estimator uses only the orthogonality conditions (5.2.6); the random-effects
estimator `δ̂_RE = (β̂_RE', γ̂_RE')'` (Chapter 4's `reEst`, efficient by Proposition 4.7) uses all
of (5.1.8). The Hausman statistic compares `q̂ = β̂_FE − β̂_RE` (5.2.20), `β̂_RE = D'δ̂_RE` with
`D = [I_p ⋮ 0]'` (`hausD`).

**The algebra.** With `S = E(gᵢgᵢ')`, `Σ_xz = E(Zᵢ ⊗ xᵢ)` and `A = E(F̃ᵢ'F̃ᵢ)`, write
`G = A'(Q ⊗ I_K)` (`F̃ᵢ'η̃ᵢ = Ggᵢ`, Exercise 7(a)); the structure `QZᵢ = (QFᵢ ⋮ 0)` behind
(5.A.4) is `GΣ_xz = AD'` (`haus_struct`). For any such `S, Σ, G, A, D`,
`(A⁻¹G − D'M)S(A⁻¹G − D'M)' = A⁻¹GSG'A⁻¹ − D'(Σ'S⁻¹Σ)⁻¹D` with
`M = (Σ'S⁻¹Σ)⁻¹Σ'S⁻¹` (`haus_alg`): this is the Hausman principle (5.2.21),
`Avar(q̂) = Avar(β̂_FE) − Avar(β̂_RE)`, and also the finite-sample identity behind
"(5.A.9) equals `Avar̂(β̂_FE) − D'Avar̂(δ̂_RE)D`".

**Newey's Lemma A.5** (cited by the book, proved here, `haus_newey_lemma_A5`): if the columns
of `C` form a basis of the null space of `A` and `B` has full column rank, then
`rank(AB) = rank[C ⋮ B] − #cols(C)`.

**Corrections.** (i) Appendix 5.A's proof that `Avar(q̂)` is nonsingular uses the arrangement
`xᵢ = (fᵢ₁', …, f_{iM}', bᵢ')'` of distinct variables (5.A.12); without it the claim is false:
with `M = 2`, `fᵢ = (ξᵢ, −ξᵢ)'`, `xᵢ = (ξᵢ, 1)` and `Σ = I₂`, every assumption of the
error-components model and (5.1.15) hold but `Avar(q̂) = 0` (`haus_counterexample`, in
`Instance`). Under the
arrangement (and `M ≥ 2`) it is positive definite (`appendix_5_A_posDef`). (ii) The appendix's
`B S B` in (5.A.7), (5.A.9) and `B(Q ⊗ Σ_xx⁻¹)Σ_xzD` in (5.A.10) should carry the transpose
`B'`; we use `B'`. (iii) "The Hausman statistic is nonnegative in any finite sample" holds when
`Avar̂(β̂_FE)` uses `V̂ = QΣ̂Q` with the same `Σ̂` as `δ̂_RE` (`haus_H_nonneg`); with an
unrelated consistent `V̂` (e.g. the FE residual covariance (5.2.9)) the difference of the two
variance estimates can be negative definite (`haus_diff_not_psd`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM
open Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-! ### Newey's Lemma A.5 -/

/-- **Newey (1985), Lemma A.5** (cited in Hayashi, Appendix 5.A, footnote 8, p. 348): let `A`
be `k × ℓ`, `B` `ℓ × m` of rank `m`, and `C` `ℓ × n` whose columns form a basis of the null
space of `A`. Then `rank(AB) = rank[C ⋮ B] − n`. -/
theorem haus_newey_lemma_A5 {r s t u : Type*} [Fintype s] [Fintype t] [Fintype u]
    (A : Matrix r s ℝ) (B : Matrix s t ℝ) (C : Matrix s u ℝ) (hC : C.rank = Fintype.card u)
    (hB : B.rank = Fintype.card t)
    (hker : ∀ v, A *ᵥ v = 0 ↔ v ∈ LinearMap.range C.mulVecLin) :
    (A * B).rank + Fintype.card u = (Matrix.fromCols C B).rank := by
  set V := LinearMap.range B.mulVecLin
  set W := LinearMap.range C.mulVecLin
  have hW : LinearMap.ker A.mulVecLin = W := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker]
  have hAB : (A * B).rank = Module.finrank ℝ (V.map A.mulVecLin) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hCB : (Matrix.fromCols C B).rank = Module.finrank ℝ (W ⊔ V : Submodule ℝ (s → ℝ)) := by
    have hr : LinearMap.range (Matrix.fromCols C B).mulVecLin = W ⊔ V := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_sup, W, V]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨_, ⟨w ∘ Sum.inl, rfl⟩, _, ⟨w ∘ Sum.inr, rfl⟩,
          (Matrix.fromCols_mulVec _ _ _).symm⟩
      · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        exact ⟨Sum.elim a b, Matrix.fromCols_mulVec_sumElim _ _ _ _⟩
    rw [Matrix.rank, hr]
  have hrn : Module.finrank ℝ (V.map A.mulVecLin) +
      Module.finrank ℝ (V ⊓ W : Submodule ℝ (s → ℝ)) = Module.finrank ℝ V := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin.domRestrict V)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, hW] at h
    have e : Module.finrank ℝ ((W.comap V.subtype : Submodule ℝ V)) =
        Module.finrank ℝ (V ⊓ W : Submodule ℝ (s → ℝ)) := by
      rw [← Submodule.map_comap_subtype]
      exact (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq
    rw [e] at h
    exact h
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W V
  have hVr : Module.finrank ℝ V = Fintype.card t := hB
  have hWr : Module.finrank ℝ W = Fintype.card u := hC
  rw [inf_comm] at hsup
  rw [hAB, hCB]
  omega

/-! ### The Hausman principle -/

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **(5.2.21)** and Appendix 5.A (the "straightforward but lengthy matrix calculation",
p. 348), as an identity: let `S` be symmetric nonsingular, `Σ'S⁻¹Σ` nonsingular, `A` symmetric
nonsingular and `GΣ = AD'`. With `V = (Σ'S⁻¹Σ)⁻¹` and `M = VΣ'S⁻¹`,
`(A⁻¹G − D'M)S(A⁻¹G − D'M)' = A⁻¹GSG'A⁻¹ − D'VD`. -/
theorem haus_alg {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    [Fintype p] [DecidableEq p] {S : Matrix K K ℝ} (hS : S.det ≠ 0) (hSt : Sᵀ = S)
    {Sz : Matrix K L ℝ} (hV : (Szᵀ * S⁻¹ * Sz).det ≠ 0) {A : Matrix p p ℝ} (hA : A.det ≠ 0)
    (hAt : Aᵀ = A) (G : Matrix p K ℝ) (D : Matrix L p ℝ) (hGS : G * Sz = A * Dᵀ) :
    (A⁻¹ * G - Dᵀ * ((Szᵀ * S⁻¹ * Sz)⁻¹ * Szᵀ * S⁻¹)) * S *
        (A⁻¹ * G - Dᵀ * ((Szᵀ * S⁻¹ * Sz)⁻¹ * Szᵀ * S⁻¹))ᵀ =
      A⁻¹ * (G * S * Gᵀ) * A⁻¹ - Dᵀ * (Szᵀ * S⁻¹ * Sz)⁻¹ * D := by
  set V := (Szᵀ * S⁻¹ * Sz)⁻¹ with hVdef
  have hSi : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hVt : Vᵀ = V := by
    rw [hVdef, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_mul, hSi,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hAi : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS)
  have hVV : V * (Szᵀ * S⁻¹ * Sz) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV)
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
  -- the three blocks
  have hMt : (V * Szᵀ * S⁻¹)ᵀ = S⁻¹ * (Sz * V) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSi, hVt, Matrix.transpose_transpose]
  have h1 : (V * Szᵀ * S⁻¹) * S * (V * Szᵀ * S⁻¹)ᵀ = V := by
    rw [hMt]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S, hSS', Matrix.one_mul, ← Matrix.mul_assoc S⁻¹ Sz,
      ← Matrix.mul_assoc Szᵀ, ← Matrix.mul_assoc V, ← Matrix.mul_assoc Szᵀ S⁻¹, hVV,
      Matrix.one_mul]
  have h2 : (A⁻¹ * G) * S * (V * Szᵀ * S⁻¹)ᵀ = Dᵀ * V := by
    rw [hMt]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S⁻¹, hSS, Matrix.one_mul, ← Matrix.mul_assoc G Sz, hGS]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A⁻¹ A, hAA, Matrix.one_mul]
  have h3 : (V * Szᵀ * S⁻¹) * S * (A⁻¹ * G)ᵀ = V * D := by
    rw [Matrix.transpose_mul, hAi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S, hSS', Matrix.one_mul, ← Matrix.mul_assoc Szᵀ Gᵀ,
      ← Matrix.transpose_mul, hGS, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.mul_one]
  set M := V * Szᵀ * S⁻¹
  rw [Matrix.transpose_sub, Matrix.transpose_mul (Dᵀ) M, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have e1 : A⁻¹ * G * S * (A⁻¹ * G)ᵀ = A⁻¹ * (G * S * Gᵀ) * A⁻¹ := by
    rw [Matrix.transpose_mul, hAi]; simp only [Matrix.mul_assoc]
  have e2 : A⁻¹ * G * S * (Mᵀ * D) = Dᵀ * V * D := by
    have := congrArg (· * D) h2
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have e3 : Dᵀ * M * S * (A⁻¹ * G)ᵀ = Dᵀ * V * D := by
    have := congrArg (Dᵀ * ·) h3
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have e4 : Dᵀ * M * S * (Mᵀ * D) = Dᵀ * V * D := by
    have := congrArg (fun Y => Dᵀ * Y * D) h1
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  rw [e1, e2, e3, e4]
  abel

/-! ### The structure of `Σ_xz` -/

/-- The `MK × #γ` matrix stacking `M` copies of `B` (`bᵢ = B'xᵢ` in every equation). -/
def ecBst (ι : Type*) (B : Matrix k q ℝ) : Matrix (Σ _ : ι, k) q ℝ :=
  Matrix.of fun r c => B r.2 c

/-- Hayashi, (5.A.13)–(5.A.14), p. 349: `H = (D₁', …, D_M')'` stacking `Dₘ = [Aₘ ⋮ B]`
(`zᵢₘ = Dₘ'xᵢ`), so that `Σ_xz = (I_M ⊗ Σ_xx)H`. -/
def ecH (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) : Matrix (Σ _ : ι, k) (p ⊕ q) ℝ :=
  Matrix.fromCols (ecAst A) (ecBst ι B)

/-- Hayashi, p. 347: `D = [I_p ⋮ 0]'` (`L × p`), with `F̃ᵢ = ZᵢD` and `β = D'δ`. -/
def hausD (p q : Type*) [DecidableEq p] : Matrix (p ⊕ q) p ℝ := Matrix.fromRows 1 0

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [DecidableEq q] in
/-- `D'δ = β`. -/
theorem haus_hausD_delta (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) :
    mulVecE (hausD p q)ᵀ (ecDelta β γ) = β := by
  ext a
  simp [hausD, ecDelta, mulVecE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]

omit [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
omit [Fintype ι] [DecidableEq ι] [Fintype k] in
/-- The rows of `H`: `H₍ₘ,ₗ₎ = (Dₘ)ₗ`. -/
theorem haus_H_apply (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (m : ι) (l : k) (c : p ⊕ q) :
    ecH A B ⟨m, l⟩ c = ecD A B m l c := by
  rcases c with b | c <;> rfl

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [Fintype p] [Fintype q] [MeasurableSpace O] in
/-- Hayashi, (5.A.14), p. 349: `Σ_xz = E(Zᵢ ⊗ xᵢ) = (I_M ⊗ E(xᵢxᵢ'))H`. -/
theorem haus_Sxz_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) :
    ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) =
      kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X)) * ecH A B := by
  classical
  have hxx : ∀ a b, Integrable (fun ω => ecX xO X 0 ω a * ecX xO X 0 ω b) P := fun a b =>
    (lln_memLp_two_coord hx a).integrable_mul (lln_memLp_two_coord hx b)
  ext ⟨m, j⟩ c
  have h : sigmaXZ P (ecX xO X) (surZ (ll := fun _ => p ⊕ q) (ecD A B) (ecX xO X) m) =
      sigmaXX P (ecX xO X) * ecD A B m := by
    have h0 := sur_sigmaXZ_lin hxx (1 : Matrix k k ℝ) (ecD A B m)
    simp only [sur_mulVecE_one, Matrix.transpose_one, Matrix.one_mul] at h0
    exact h0
  rw [idn_kron_mul_apply]
  simp only [ccSigmaXZ, Matrix.of_apply, ecZ, h, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, haus_H_apply]

omit [DecidableEq p] [DecidableEq q] in
omit mΩ [DecidableEq k] [Fintype p] [Fintype q] [MeasurableSpace O] in
/-- The sample analogue: `S_xz = (I_M ⊗ S_xx)H`. -/
theorem haus_sxz_eq (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (n : ℕ) (ω : Ω) :
    ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω =
      kronS (1 : Matrix ι ι ℝ) (sxx (ecX xO X) n ω) * ecH A B := by
  ext ⟨m, j⟩ c
  have h : sxz (ecX xO X) (surZ (ll := fun _ => p ⊕ q) (ecD A B) (ecX xO X) m) n ω =
      sxx (ecX xO X) n ω * ecD A B m := sur_sxz (ecX xO X) (ecD A B m) n ω
  rw [idn_kron_mul_apply]
  simp only [ccSxz, Matrix.of_apply, ecZ, h, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, haus_H_apply]

omit [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
/-- `(Q ⊗ I_K)` kills the common regressors: `(Q ⊗ I)(1_M ⊗ B) = 0`. -/
theorem haus_kronQ_Bst [Nonempty ι] [DecidableEq k] (B : Matrix k q ℝ) :
    kronS (withinQ ι) (1 : Matrix k k ℝ) * ecBst ι B = 0 := by
  ext ⟨m, j⟩ c
  have hQ := congrFun (within_Q_mulVec_one (ι := ι)) m
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hQ
  simp only [kronS, ecBst, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.zero_apply, ← Finset.sum_mul, hQ]

omit [DecidableEq k] [DecidableEq q] in
omit [Fintype q] in
/-- Hayashi, (5.A.4), p. 347: since `QZᵢ = (QFᵢ ⋮ 0)`, `A'(Q ⊗ I)(I ⊗ T)H = [A'(Q ⊗ I)(I ⊗ T)
(Q ⊗ I)A ⋮ 0] = (A'(Q ⊗ I)(I ⊗ T)(Q ⊗ I)A)D'` for symmetric `T` (`T = E(xᵢxᵢ')` gives
`GΣ_xz = AD'`, `T = S_xx` its sample analogue). -/
theorem haus_struct [Nonempty ι] (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (T : Matrix k k ℝ) :
    (ecAq A)ᵀ * (kronS (1 : Matrix ι ι ℝ) T * ecH A B) =
      ((ecAq A)ᵀ * kronS (1 : Matrix ι ι ℝ) T * ecAq A) * (hausD p q)ᵀ := by
  classical
  set Qk := kronS (withinQ ι) (1 : Matrix k k ℝ)
  have hAq : ecAq A = Qk * ecAst A := idn_Aq_eq A
  have hQt : Qkᵀ = Qk := by rw [kronS_transpose, within_Q_transpose, Matrix.transpose_one]
  have hQQ : Qk * Qk = Qk := by rw [kronS_mul, within_Q_idem, Matrix.one_mul]
  have hcomm : Qk * kronS (1 : Matrix ι ι ℝ) T = kronS 1 T * Qk := by
    rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hAqt : (ecAq A)ᵀ = (ecAst A)ᵀ * Qk := by rw [hAq, Matrix.transpose_mul, hQt]
  have hD : (hausD p q)ᵀ = Matrix.fromCols (1 : Matrix p p ℝ) 0 := by
    rw [hausD, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero]
  rw [hD, Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero, ecH, Matrix.mul_fromCols,
    Matrix.mul_fromCols]
  congr 1
  · have e1 : Qk * kronS (1 : Matrix ι ι ℝ) T * Qk = kronS 1 T * Qk := by
      rw [hcomm, Matrix.mul_assoc, hQQ]
    rw [hAqt, hAq, show (ecAst A)ᵀ * Qk * kronS 1 T * (Qk * ecAst A) =
      (ecAst A)ᵀ * (Qk * kronS 1 T * Qk) * ecAst A by simp only [Matrix.mul_assoc], e1,
      ← hcomm]
    simp only [Matrix.mul_assoc]
  · rw [hAqt, Matrix.mul_assoc, ← Matrix.mul_assoc Qk, hcomm, Matrix.mul_assoc,
      haus_kronQ_Bst, Matrix.mul_zero, Matrix.mul_zero]

/-! ### Appendix 5.A: `Avar(q̂)` is nonsingular under the arrangement (5.A.12) -/

/-- Hayashi, (5.A.12)–(5.A.13), p. 348: the arrangement `xᵢ = (fᵢ₁', …, f_{iM}', bᵢ')'` of the
distinct variables; `Aₘ` picks `fᵢₘ` (the `(m, ·)` block). -/
def arrA (ι p q : Type*) [DecidableEq ι] [DecidableEq p] : ι → Matrix ((Σ _ : ι, p) ⊕ q) p ℝ :=
  fun m => Matrix.of fun j a => Sum.elim (fun r => if r.1 = m ∧ r.2 = a then 1 else 0)
    (fun _ => 0) j

/-- Hayashi, (5.A.12)–(5.A.13), p. 348: `B` picks `bᵢ` (the last block) out of `xᵢ`. -/
def arrB (ι p q : Type*) [DecidableEq q] : Matrix ((Σ _ : ι, p) ⊕ q) q ℝ :=
  Matrix.of fun j c => Sum.elim (fun _ => 0) (fun c' => if c' = c then 1 else 0) j

omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
omit [DecidableEq ι] in
/-- `(V ⊗ I)v` entrywise. -/
theorem haus_kron1_mulVec {K : Type*} [Fintype K] [DecidableEq K] (U : Matrix ι ι ℝ)
    (v : (Σ _ : ι, K) → ℝ) (m : ι) (j : K) :
    (kronS U (1 : Matrix K K ℝ) *ᵥ v) ⟨m, j⟩ = ∑ m', U m m' * v ⟨m', j⟩ := by
  simp [kronS, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.one_apply]

omit [Fintype ι] [Fintype k] [DecidableEq k] [Fintype q] in
/-- `(Hu)₍ₘ,(h,a)₎ = [h = m]u_a` under the arrangement. -/
theorem haus_arr_H_inl [Fintype q] (u : p ⊕ q → ℝ) (m h : ι) (a : p) :
    (ecH (arrA ι p q) (arrB ι p q) *ᵥ u) ⟨m, Sum.inl ⟨h, a⟩⟩ =
      if h = m then u (Sum.inl a) else 0 := by
  simp [ecH, ecAst, ecBst, arrA, arrB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype k] [DecidableEq k] [Fintype p] in
/-- `(Hu)₍ₘ,c₎ = u_c` for the common regressors. -/
theorem haus_arr_H_inr [Fintype p] (u : p ⊕ q → ℝ) (m : ι) (c : q) :
    (ecH (arrA ι p q) (arrB ι p q) *ᵥ u) ⟨m, Sum.inr c⟩ = u (Sum.inr c) := by
  simp [ecH, ecAst, ecBst, arrA, arrB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols]

omit [Fintype k] [DecidableEq k] [Fintype q] in
omit [DecidableEq q] in
/-- `((Q ⊗ I)Aw)₍ₘ,(h,a)₎ = qₘₕw_a` under the arrangement. -/
theorem haus_arr_Aq_inl (w : p → ℝ) (m h : ι) (a : p) :
    (ecAq (arrA ι p q) *ᵥ w) ⟨m, Sum.inl ⟨h, a⟩⟩ = withinQ ι m h * w a := by
  simp only [ecAq, arrA, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl]
  simp [ite_and]

omit [Fintype k] [DecidableEq k] [Fintype q] in
omit [DecidableEq q] in
/-- `((Q ⊗ I)Aw)₍ₘ,c₎ = 0` for the common regressors. -/
theorem haus_arr_Aq_inr (w : p → ℝ) (m : ι) (c : q) :
    (ecAq (arrA ι p q) *ᵥ w) ⟨m, Sum.inr c⟩ = 0 := by
  simp [ecAq, arrA, Matrix.mulVec, dotProduct]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **(5.A.15)**, p. 349: under the arrangement (5.A.12) the columns of
`[(U ⊗ I_K)H ⋮ (Q ⊗ I_K)A]` are linearly independent whenever `U1_M ≠ 0` (for `U = Σ⁻¹`) and
`M ≥ 2` ("unless `Σ⁻¹` is proportional to `Q`", which is impossible as `rank Σ⁻¹ = M ≠ M − 1 =
rank Q`). -/
theorem appendix_5_A_15 (hM : 2 ≤ Fintype.card ι) (U : Matrix ι ι ℝ)
    (hU : U *ᵥ (fun _ => (1 : ℝ)) ≠ 0) (u : p ⊕ q → ℝ) (w : p → ℝ)
    (h : kronS U (1 : Matrix ((Σ _ : ι, p) ⊕ q) ((Σ _ : ι, p) ⊕ q) ℝ) *ᵥ
      (ecH (arrA ι p q) (arrB ι p q) *ᵥ u) + ecAq (arrA ι p q) *ᵥ w = 0) :
    u = 0 ∧ w = 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hrow : ∀ m h' a, U m h' * u (Sum.inl a) + withinQ ι m h' * w a = 0 := fun m h' a => by
    have := congrFun h ⟨m, Sum.inl ⟨h', a⟩⟩
    rw [Pi.add_apply, haus_kron1_mulVec, haus_arr_Aq_inl, Pi.zero_apply] at this
    simp only [haus_arr_H_inl, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at this
    exact this
  have hrow' : ∀ m c, (U *ᵥ fun _ => (1 : ℝ)) m * u (Sum.inr c) = 0 := fun m c => by
    have := congrFun h ⟨m, Sum.inr c⟩
    rw [Pi.add_apply, haus_kron1_mulVec, haus_arr_Aq_inr, Pi.zero_apply, add_zero] at this
    simp only [haus_arr_H_inr] at this
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    simpa using this
  obtain ⟨m₀, hm₀⟩ : ∃ m, (U *ᵥ fun _ => (1 : ℝ)) m ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU (funext hc)
  have hQ1 := within_Q_mulVec_one (ι := ι)
  have hua : ∀ a, u (Sum.inl a) = 0 := fun a => by
    have hs : ∑ h', (U m₀ h' * u (Sum.inl a) + withinQ ι m₀ h' * w a) = 0 :=
      Finset.sum_eq_zero fun h' _ => hrow m₀ h' a
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    have h1 : ∑ h', withinQ ι m₀ h' = 0 := by
      have := congrFun hQ1 m₀
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ h', U m₀ h' = (U *ᵥ fun _ => (1 : ℝ)) m₀ := by
      simp [Matrix.mulVec, dotProduct]
    rw [h1, zero_mul, add_zero, h2] at hs
    exact (mul_eq_zero.1 hs).resolve_left hm₀
  have hwa : ∀ a, w a = 0 := fun a => by
    obtain ⟨m, h', hmh⟩ : ∃ m h', withinQ ι m h' ≠ 0 := by
      by_contra hc
      push Not at hc
      exact within_Q_ne_zero hM (funext fun m => funext fun h' => hc m h')
    have := hrow m h' a
    rw [hua a, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hmh
  refine ⟨funext fun c => ?_, funext hwa⟩
  rcases c with a | c
  · exact hua a
  · exact (mul_eq_zero.1 (hrow' m₀ c)).resolve_left hm₀

omit [Fintype ι] [Fintype k] [DecidableEq k] in
/-- Under the arrangement `H` has full column rank: `(Hu)₍ₘ,(m,a)₎ = u_a`, `(Hu)₍ₘ,c₎ = u_c`. -/
theorem haus_arr_H_rank [Finite ι] [Nonempty ι] :
    (ecH (arrA ι p q) (arrB ι p q)).rank = Fintype.card (p ⊕ q) := by
  have := Fintype.ofFinite ι
  rw [loewner_rank_eq_card_iff_injective]
  intro u v huv
  obtain ⟨m⟩ := ‹Nonempty ι›
  funext c
  rcases c with a | c
  · have := congrFun huv ⟨m, Sum.inl ⟨m, a⟩⟩
    simpa [haus_arr_H_inl] using this
  · have := congrFun huv ⟨m, Sum.inr c⟩
    simpa [haus_arr_H_inr] using this

omit [Fintype k] [DecidableEq k] [Fintype q] in
omit [DecidableEq q] in
/-- Under the arrangement `(Q ⊗ I_K)A` has full column rank when `M ≥ 2`. -/
theorem haus_arr_Aq_rank [Finite q] (hM : 2 ≤ Fintype.card ι) :
    (ecAq (arrA ι p q)).rank = Fintype.card p := by
  have := Fintype.ofFinite q
  rw [loewner_rank_eq_card_iff_injective]
  obtain ⟨m, h', hmh⟩ : ∃ m h', withinQ ι m h' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact within_Q_ne_zero hM (funext fun m => funext fun h' => hc m h')
  intro u v huv
  funext a
  have := congrFun huv ⟨m, Sum.inl ⟨h', a⟩⟩
  rw [haus_arr_Aq_inl, haus_arr_Aq_inl] at this
  exact mul_left_cancel₀ hmh this

/-- Hayashi, **Appendix 5.A** (pp. 346–349), the nonsingularity of `Avar(q̂)` (5.A.7) under the
arrangement (5.A.12) and `M ≥ 2`. With `S = Σ ⊗ T` (`T = E(xᵢxᵢ')`), `Σ_xz = (I_M ⊗ T)H`,
`A = A'(Q ⊗ I)(I_M ⊗ T)(Q ⊗ I)A = E(F̃ᵢ'F̃ᵢ)` and
`M_q = A⁻¹A'(Q ⊗ I) − D'(Σ_xz'S⁻¹Σ_xz)⁻¹Σ_xz'S⁻¹`, `M_qSM_q'` is positive definite. The proof is
the book's: `M_q' = B'(Q ⊗ I)AA⁻¹` with `B = I − Σ_xz(Σ_xz'S⁻¹Σ_xz)⁻¹Σ_xz'S⁻¹`, the columns of
`S⁻¹Σ_xz` span the null space of `B'`, so by Newey's Lemma A.5 `rank M_q' =
rank[S⁻¹Σ_xz ⋮ (Q ⊗ I)A] − L = (L + p) − L` by (5.A.15). -/
theorem appendix_5_A_posDef (hM : 2 ≤ Fintype.card ι) {σ : Matrix ι ι ℝ} (hσ : σ.det ≠ 0)
    {T : Matrix ((Σ _ : ι, p) ⊕ q) ((Σ _ : ι, p) ⊕ q) ℝ} (hT : T.PosDef)
    (hST : (kronS σ T).PosDef) :
    ((((ecAq (arrA ι p q))ᵀ * kronS (1 : Matrix ι ι ℝ) T * ecAq (arrA ι p q))⁻¹ *
        (ecAq (arrA ι p q))ᵀ - (hausD p q)ᵀ *
        (((kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q))ᵀ * (kronS σ T)⁻¹ *
          (kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q)))⁻¹ *
          (kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q))ᵀ * (kronS σ T)⁻¹)) *
      kronS σ T *
      ((((ecAq (arrA ι p q))ᵀ * kronS (1 : Matrix ι ι ℝ) T * ecAq (arrA ι p q))⁻¹ *
        (ecAq (arrA ι p q))ᵀ - (hausD p q)ᵀ *
        (((kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q))ᵀ * (kronS σ T)⁻¹ *
          (kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q)))⁻¹ *
          (kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q))ᵀ *
            (kronS σ T)⁻¹))ᵀ)).PosDef := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hstruct0 := haus_struct (arrA ι p q) (arrB ι p q) T
  generalize hS : kronS σ T = S
  generalize hSz : kronS (1 : Matrix ι ι ℝ) T * ecH (arrA ι p q) (arrB ι p q) = Sz
    at hstruct0 ⊢
  generalize hAq : ecAq (arrA ι p q) = Aq at hstruct0 ⊢
  generalize hAF : Aqᵀ * kronS (1 : Matrix ι ι ℝ) T * Aq = AF at hstruct0 ⊢
  set V := (Szᵀ * S⁻¹ * Sz)⁻¹ with hVdef
  set M := V * Szᵀ * S⁻¹ with hMdef
  have hSpd : S.PosDef := hS ▸ hST
  have hSdet := hSpd.det_pos.ne'
  have hTdet := hT.det_pos.ne'
  have hk1 : (kronS (1 : Matrix ι ι ℝ) T).det ≠ 0 := idn_kron_one_det hTdet
  have hSzr : Sz.rank = Fintype.card (p ⊕ q) := by
    rw [← hSz, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hk1, haus_arr_H_rank]
  have hVpd : (Szᵀ * S⁻¹ * Sz).PosDef := (theorem_A_4_1 _ _).2 hSpd.inv hSzr
  have hVdet := hVpd.det_pos.ne'
  have hAqr : Aq.rank = Fintype.card p := hAq ▸ haus_arr_Aq_rank hM
  have hAFpd : AF.PosDef :=
    hAF ▸ (theorem_A_4_1 _ _).2 (kronS_posDef Matrix.PosDef.one hT) hAqr
  have hAFdet := hAFpd.det_pos.ne'
  have hAFt : AFᵀ = AF := (loewner_isHermitian_iff _).1 hAFpd.isHermitian
  have hSt : Sᵀ = S := (loewner_isHermitian_iff _).1 hSpd.isHermitian
  have hSi : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hVt : Vᵀ = V := by
    rw [hVdef, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_mul, hSi,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hstruct : Aqᵀ * Sz = AF * (hausD p q)ᵀ := hstruct0
  -- `M_q = A⁻¹A'(Q ⊗ I)B` with `B = I − Σ_xzM`
  set Bk := (1 : Matrix (Σ _ : ι, (Σ _ : ι, p) ⊕ q) (Σ _ : ι, (Σ _ : ι, p) ⊕ q) ℝ) - Sz * M
    with hBk
  have hMq : AF⁻¹ * Aqᵀ - (hausD p q)ᵀ * M = AF⁻¹ * Aqᵀ * Bk := by
    rw [hBk, Matrix.mul_sub, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_assoc AF⁻¹ Aqᵀ (Sz * M), ← Matrix.mul_assoc Aqᵀ Sz M, hstruct,
      ← Matrix.mul_assoc AF⁻¹ (AF * (hausD p q)ᵀ) M, ← Matrix.mul_assoc AF⁻¹ AF,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hAFdet), Matrix.one_mul]
  have hMt : Mᵀ = S⁻¹ * Sz * V := by
    rw [hMdef, Matrix.transpose_mul, Matrix.transpose_mul, hSi, hVt, Matrix.transpose_transpose,
      ← Matrix.mul_assoc]
  have hBkt : Bkᵀ = 1 - S⁻¹ * Sz * (V * Szᵀ) := by
    rw [hBk, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hMt]
    simp only [Matrix.mul_assoc]
  -- Newey's lemma with `A = B'`, `B = (Q ⊗ I)A`, `C = S⁻¹Σ_xz`
  have hCr : (S⁻¹ * Sz).rank = Fintype.card (p ⊕ q) := by
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hSpd.inv.det_pos.ne', hSzr]
  have hVV : V * (Szᵀ * S⁻¹ * Sz) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hVdet)
  have hker : ∀ v, Bkᵀ *ᵥ v = 0 ↔ v ∈ LinearMap.range (S⁻¹ * Sz).mulVecLin := by
    intro v
    rw [hBkt, LinearMap.mem_range]
    constructor
    · intro h0
      refine ⟨(V * Szᵀ) *ᵥ v, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact h0.symm
    · rintro ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        show S⁻¹ * Sz * (V * Szᵀ) * (S⁻¹ * Sz) = S⁻¹ * Sz * (V * (Szᵀ * S⁻¹ * Sz)) by
          simp only [Matrix.mul_assoc], hVV, Matrix.mul_one, sub_self]
  have hnewey := haus_newey_lemma_A5 Bkᵀ Aq (S⁻¹ * Sz) hCr hAqr hker
  -- `[S⁻¹Σ_xz ⋮ (Q ⊗ I)A]` has full column rank by (5.A.15)
  have hSinv : S⁻¹ = kronS σ⁻¹ T⁻¹ := by rw [← hS]; exact kronS_inv hσ hTdet
  have hC : S⁻¹ * Sz = kronS σ⁻¹ (1 : Matrix ((Σ _ : ι, p) ⊕ q) ((Σ _ : ι, p) ⊕ q) ℝ) *
      ecH (arrA ι p q) (arrB ι p q) := by
    rw [hSinv, ← hSz, ← Matrix.mul_assoc, kronS_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hTdet)]
  have hU : σ⁻¹ *ᵥ (fun _ => (1 : ℝ)) ≠ 0 := by
    intro h0
    have hinj := (Matrix.mulVec_injective_iff_isUnit).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (show σ⁻¹.det ≠ 0 by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hσ)))
    have := hinj (h0.trans (Matrix.mulVec_zero _).symm)
    obtain ⟨m⟩ := hne
    simpa using congrFun this m
  have hfull : (Matrix.fromCols (S⁻¹ * Sz) Aq).rank = Fintype.card ((p ⊕ q) ⊕ p) := by
    rw [loewner_rank_eq_card_iff_injective]
    intro v w hvw
    have h0 : Matrix.fromCols (S⁻¹ * Sz) Aq *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    rw [Matrix.fromCols_mulVec, hC, ← Matrix.mulVec_mulVec, ← hAq] at h0
    obtain ⟨hu, hw⟩ := appendix_5_A_15 hM σ⁻¹ hU _ _ h0
    funext c
    rcases c with c | c
    · simpa [sub_eq_zero] using congrFun hu c
    · simpa [sub_eq_zero] using congrFun hw c
  have hBA : (Bkᵀ * Aq).rank = Fintype.card p := by
    rw [hfull] at hnewey
    simp only [Fintype.card_sum] at hnewey
    omega
  -- `M_q' = B'(Q ⊗ I)A A⁻¹` has rank `p`
  have hMqt : (AF⁻¹ * Aqᵀ * Bk)ᵀ = Bkᵀ * Aq * AF⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hAFt, Matrix.mul_assoc]
  have hrank : (AF⁻¹ * Aqᵀ * Bk)ᵀ.rank = Fintype.card p := by
    rw [hMqt, Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((isUnit_iff_ne_zero).2 hAFpd.inv.det_pos.ne'), hBA]
  have := (theorem_A_4_1 S (AF⁻¹ * Aqᵀ * Bk)ᵀ).2 hSpd hrank
  rw [Matrix.transpose_transpose] at this
  rw [hMq]
  exact this

/-! ### The asymptotic distribution of `q̂` -/

/-- Hayashi, **(5.2.20)**, p. 334: `q̂ = β̂_FE − β̂_RE`, `β̂_RE = D'δ̂_RE` the `β`-part of the
random-effects estimator (4.6.8′) computed with the estimate `Σ̂`. -/
noncomputable def hausQ (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (X : ℕ → Ω → O) (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ p :=
  ecFE yO xO A X n ω - mulVecE (hausD p q)ᵀ (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh n ω)

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [MeasurableSpace O] in
/-- `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` at every date. -/
theorem haus_Fv_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) (t : ℕ) (ω : Ω) :
    feFv (ecFt A (xO (X t ω))) (ecEt yO xO αO A B β γ (X t ω)) =
      mulVecE (ecAq A)ᵀ (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
        (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) t ω) := by
  rw [ecEt, exercise_5_7_a]
  congr 1
  ext r
  rw [ec_meG_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [DecidableEq p] [Fintype q]
  [DecidableEq q] [MeasurableSpace O] in
omit mΩ in
/-- The sample mean of `MYᵢ` is `M` times the sample mean of `Yᵢ`. -/
theorem haus_sampleMean_mulVecE {K : Type*} [Fintype K] (M : Matrix p K ℝ)
    (Y : ℕ → Ω → EuclideanSpace ℝ K) (n : ℕ) (ω : Ω) :
    sampleMean (fun i ω => mulVecE M (Y i ω)) n ω = mulVecE M (sampleMean Y n ω) := by
  ext a
  simp only [sampleMean, mulVecE, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, WithLp.ofLp_toLp,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [MeasurableSpace O] in
/-- The fixed-effects moment `(1/n)ΣF̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)ḡ` with Chapter 4's `ḡ`. -/
theorem haus_gFE_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) :
    feSFy (fun i ω => ecFt A (xO (X i ω))) (fun i ω => ecEt yO xO αO A B β γ (X i ω)) n ω =
      mulVecE (ecAq A)ᵀ (meGbar (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
        (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) n ω) := by
  rw [feSFy, meGbar, ← haus_sampleMean_mulVecE]
  simp only [haus_Fv_eq yO xO αO A B β γ X]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [MeasurableSpace O] in
/-- Convergence in probability of differences of random matrices. -/
theorem haus_plimMat_sub {r s : Type*} {P : Measure Ω} {X Y : ℕ → Ω → Matrix r s ℝ}
    {X₀ Y₀ : Matrix r s ℝ} (hX : PlimMat P X X₀) (hY : PlimMat P Y Y₀) :
    PlimMat P (fun n ω => X n ω - Y n ω) (X₀ - Y₀) := fun i j =>
  theorem_6_6_pair (g := fun z : ℝ × ℝ => z.1 - z.2) (hX i j) (hY i j)
    (continuous_fst.sub continuous_snd).continuousAt

/-- Hayashi, (5.A.6)–(5.A.7), p. 348: the matrix `M_q = A⁻¹G − D'(Σ'S⁻¹Σ)⁻¹Σ'S⁻¹` with
`√n q̂ = M_q√n ḡ + o_p(1)`; `Avar(q̂) = M_qSM_q'`. -/
noncomputable def hausMq {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (S : Matrix K K ℝ) (Sz : Matrix K L ℝ) (AF : Matrix p p ℝ) (G : Matrix p K ℝ)
    (D : Matrix L p ℝ) : Matrix p K ℝ :=
  AF⁻¹ * G - Dᵀ * ((Szᵀ * S⁻¹ * Sz)⁻¹ * Szᵀ * S⁻¹)

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [DecidableEq p] [Fintype q]
  [DecidableEq q] [MeasurableSpace O] in
omit [Fintype p] in
/-- `(A − B)v = Av − Bv`, `(AB)v = A(Bv)`, `A(cv) = c(Av)` for `mulVecE`. -/
theorem haus_mulVecE_rules {K L : Type*} [Fintype K] [Fintype L] (A₁ A₂ : Matrix p K ℝ)
    (B : Matrix K L ℝ) (v w : EuclideanSpace ℝ K) (u : EuclideanSpace ℝ L) (c : ℝ) :
    mulVecE (A₁ - A₂) v = mulVecE A₁ v - mulVecE A₂ v ∧
      mulVecE (A₁ * B) u = mulVecE A₁ (mulVecE B u) ∧
      mulVecE A₁ (c • v) = c • mulVecE A₁ v ∧
      mulVecE A₁ (v + w) = mulVecE A₁ v + mulVecE A₁ w ∧
      mulVecE A₁ (v - w) = mulVecE A₁ v - mulVecE A₁ w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext a <;>
    simp [mulVecE, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_sub]

/-- Hayashi, p. 335 ("it is easy to prove that `√n q̂` is asymptotically normal") and (5.A.6)–
(5.A.7): in the error-components model with (5.1.15) and a consistent measurable `Σ̂`,
`√n q̂ →d N(0, M_qSM_q')`, where `S = E(gᵢgᵢ')`, `Σ_xz = E(Zᵢ ⊗ xᵢ)`, `A = E(F̃ᵢ'F̃ᵢ)`,
`G = A'(Q ⊗ I_K)`. -/
theorem haus_q_normal [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • hausQ yO xO A B X Sh n ω) atTop id
      (fun _ => P) (multivariateGaussian 0
        (hausMq (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ))
          (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))
          (feA P (fun o => ecFt A (xO o)) X) (ecAq A)ᵀ (hausD p q) *
        meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ) *
        (hausMq (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ))
          (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))
          (feA P (fun o => ecFt A (xO o)) X) (ecAq A)ᵀ (hausD p q))ᵀ)) := by
  obtain ⟨h1, h4, h5, h7⟩ := review_5_1_1 h
  have L := cc_linGMM h1 h4 h5
  have hfm := prop_feModel_of_ecModel h hfe
  obtain ⟨hFF, -, -⟩ := prop_integrable hfm
  have hF := prop_measurable_Ft h.meas_x A
  have hAn := feasy_plim_SFF h.iid hF (fun m a b => hFF m a m b)
  have hAdet := prop_feA_det hfm
  have hAi := cmt_plimMat_inv hAn hAdet
  have hint : ∀ a b, Integrable (fun ω => ecX xO X 0 ω a * ecX xO X 0 ω b) P := fun a b =>
    (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hSeq := eq_4_5_9 (xc := ecX xO X) hxt h.g_sq h.homo
  set S0 := meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) with hS0
  have hW : PlimMat P (fun n ω => (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹) S0⁻¹ := by
    rw [hSeq]
    exact cmt_plimMat_inv (cc_plim_kronS h1 hint hSh) (by rw [← hSeq]; exact h.S_nonsing)
  have hQ := (lgmm_G_posDef L).det_pos.ne'
  have hMre := gasy_plim_M L.plim_A hW hQ
  have hMq := haus_plimMat_sub (cmt_plimMat_mul hAi (gasy_plimMat_const (ecAq A)ᵀ))
    (cmt_plimMat_mul (gasy_plimMat_const (hausD p q)ᵀ) hMre)
  set Mhat : ℕ → Ω → Matrix p (Σ _ : ι, k) ℝ := fun n ω =>
    (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)⁻¹ * (ecAq A)ᵀ - (hausD p q)ᵀ *
      (((ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)ᵀ *
        (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ *
        ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)⁻¹ *
        (ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)ᵀ *
        (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹) with hMhat
  have hMhm : ∀ n, Measurable (Mhat n) := fun n => by
    have hA := L.meas_A n
    have hAt := lgmm_measurable_transpose hA
    have hWm : Measurable fun ω => (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ :=
      setup_measurable_inv.comp (cc_measurable_kronS hxt hShm n)
    refine Measurable.of_eval_matrix _ fun a r => ?_
    refine Measurable.sub ?_ ?_
    · exact (setup_measurable_matMul (setup_measurable_inv.comp
        (feasy_measurable_SFF h.iid.measurable hF n)) measurable_const).eval_matrix
    · exact (setup_measurable_matMul measurable_const (setup_measurable_matMul
        (setup_measurable_matMul (setup_measurable_inv.comp (setup_measurable_matMul
          (setup_measurable_matMul hAt hWm) hA)) hAt) hWm)).eval_matrix
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (Mhat n ω)
      (√(n : ℝ) • meGbar (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
        (fun _ => ecX xO X) (fun _ => ecDelta β γ) n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hMhm n).prodMk
      ((L.meas_g n).fun_const_smul _))).aemeasurable
  have hlim := lemma_2_4_c_gaussian L.S_posDef.posSemidef L.clt hMq hm
  have r1 := setup_plim_inv_mul_sub hAn hAdet (fun n => √(n : ℝ)) β
  have r2 := gasy_plim_remainder L.plim_A hW hQ (fun n => √(n : ℝ)) (ecDelta β γ)
  have r2' := setup_plim_mulVecE (gasy_plimMat_const (hausD p q)ᵀ) r2
  have r := theorem_6_6_pair (g := fun z : EuclideanSpace ℝ p × EuclideanSpace ℝ p =>
    z.1 - z.2) r1 r2' (continuous_fst.sub continuous_snd).continuousAt
  have hyt : ∀ i, Measurable fun ω => withinQ ι *ᵥ yO (X i ω) := fun i =>
    feasy_measurable_mulVec measurable_const (h.meas_y.comp (h.iid.measurable i))
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • hausQ yO xO A B X Sh n ω) P := fun n => by
    have h1m := feasy_measurable_est h.iid.measurable hF hyt n
    have h2m : Measurable (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh n) :=
      lgmm_measurable_est L (fun n => setup_measurable_inv.comp
        (cc_measurable_kronS hxt hShm n)) n
    exact (((h1m.sub ((slutsky_continuous_mulVecE _).measurable.comp h2m))).fun_const_smul
      _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlim ?_ hYm
  refine r.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · -- the pointwise algebra of (5.A.6)
    have eFE := feasy_decomp (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => ecEt yO xO αO A B β γ (X i ω)) β n ω
    rw [← prop_ecFE_eq yO xO αO A B β γ X, haus_gFE_eq yO xO αO A B β γ X] at eFE
    have eRE := galg_coef_sub (ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)
      (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ (ecDelta β γ)
      (meGbar (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
        (fun _ => ecX xO X) (fun _ => ecDelta β γ) n ω)
    rw [← L.sampling n ω] at eRE
    have e1 := eq_add_of_sub_eq' eFE
    have e2 : reEst (ecY yO X) (ecD A B) (ecX xO X) Sh n ω = ecDelta β γ + _ :=
      eq_add_of_sub_eq' eRE
    have hβ : ∀ a, ((hausD p q)ᵀ *ᵥ (ecDelta β γ).ofLp) a = β a := fun a => by
      have := congrArg (fun v : EuclideanSpace ℝ p => v a) (haus_hausD_delta β γ)
      simpa [mulVecE] using this
    simp only [Pi.sub_apply, hausQ, hMhat, e1, e2]
    ext a
    simp only [mulVecE, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hβ]
    ring
  · exact Eventually.of_forall fun _ => by
      ext a
      simp [mulVecE]

/-- Hayashi, **(5.2.21)**, p. 335, and Appendix 5.A, p. 348 (the "straightforward but lengthy
matrix calculation"): `Avar(q̂) = M_qSM_q' = Avar(β̂_FE) − D'Avar(δ̂_RE)D`, with
`Avar(β̂_FE) = [E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹` (5.2.23) and
`Avar(δ̂_RE) = (Σ_xz'S⁻¹Σ_xz)⁻¹`, so the asymptotic covariance of `β̂_FE` and `β̂_RE` need not be
incorporated (the Hausman principle). -/
theorem eq_5_2_21 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A) :
    hausMq (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ))
          (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))
          (feA P (fun o => ecFt A (xO o)) X) (ecAq A)ᵀ (hausD p q) *
        meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ) *
        (hausMq (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ))
          (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))
          (feA P (fun o => ecFt A (xO o)) X) (ecAq A)ᵀ (hausD p q))ᵀ =
      (feA P (fun o => ecFt A (xO o)) X)⁻¹ *
          feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
          (feA P (fun o => ecFt A (xO o)) X)⁻¹ -
        (hausD p q)ᵀ * ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))ᵀ *
          (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
            (fun _ => ecX xO X) (fun _ => ecDelta β γ))⁻¹ *
          ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))⁻¹ * hausD p q := by
  obtain ⟨h1, h4, h5, -⟩ := review_5_1_1 h
  have L := cc_linGMM h1 h4 h5
  have hfm := prop_feModel_of_ecModel h hfe
  have hSt := ols_sigmaXX_transpose P (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q)
    (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ))
  have hGS : (ecAq A)ᵀ * ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) =
      feA P (fun o => ecFt A (xO o)) X * (hausD p q)ᵀ := by
    rw [haus_Sxz_eq h.x_sq, idn_feA_eq h.x_sq]
    exact haus_struct A B _
  rw [hausMq, haus_alg h.S_nonsing hSt (lgmm_G_posDef L).det_pos.ne' (prop_feA_det hfm)
    (feasy_feA_transpose _ _ _) _ _ hGS, prop_feS_eq hfm, Matrix.transpose_transpose]

/-- Hayashi, p. 335: the estimate of `Avar(q̂)`, the difference of the estimates (5.2.8) of
`Avar(β̂_FE)` — computed with `V̂ = QΣ̂Q`, the residual covariance implied by the `Σ̂` used for
`δ̂_RE` — and of the `β`-block of (4.6.10) for `Avar(δ̂_RE)`. -/
noncomputable def hausAvarHat (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (X : ℕ → Ω → O) (Sh : ℕ → Ω → Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    Matrix p p ℝ :=
  (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)⁻¹ *
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (ecFt A (xO (X i ω)))ᵀ *
        (withinQ ι * Sh n ω * withinQ ι) * ecFt A (xO (X i ω))) *
      (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)⁻¹ -
    (hausD p q)ᵀ * ((ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)ᵀ *
      (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ *
      ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)⁻¹ * hausD p q

/-- Hayashi, p. 335: in the error-components model (with (5.1.15) and `Σ̂ →p Σ`), the estimate
`Avar̂(q̂)` is consistent for `Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D`. -/
theorem haus_avar_consistent [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    PlimMat P (hausAvarHat xO A B X Sh)
      ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
          feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
          (feA P (fun o => ecFt A (xO o)) X)⁻¹ -
        (hausD p q)ᵀ * ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))ᵀ *
          (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
            (fun _ => ecX xO X) (fun _ => ecDelta β γ))⁻¹ *
          ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))⁻¹ * hausD p q) := by
  obtain ⟨h1, h4, h5, -⟩ := review_5_1_1 h
  have L := cc_linGMM h1 h4 h5
  have hfm := prop_feModel_of_ecModel h hfe
  obtain ⟨hFF, -, -⟩ := prop_integrable hfm
  have hF := prop_measurable_Ft h.meas_x A
  have hAi := cmt_plimMat_inv (feasy_plim_SFF h.iid hF (fun m a b => hFF m a m b))
    (prop_feA_det hfm)
  have hint : ∀ a b, Integrable (fun ω => ecX xO X 0 ω a * ecX xO X 0 ω b) P := fun a b =>
    (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hSeq := eq_4_5_9 (xc := ecX xO X) hxt h.g_sq h.homo
  have hS : PlimMat P (fun n ω => kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
        (fun _ => ecX xO X) (fun _ => ecDelta β γ)) := by
    rw [hSeq]; exact cc_plim_kronS h1 hint hSh
  have hRE := (lgmm_eff_avar L hS).2
  have hQSQ : PlimMat P (fun n ω => withinQ ι * Sh n ω * withinQ ι)
      (withinQ ι * σ * withinQ ι) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const _) hSh) (gasy_plimMat_const _)
  have hmean : ∀ m a h' b, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ecFt A (xO (X i ω)) m a * ecFt A (xO (X i ω)) h' b) atTop
      (fun _ => ∫ ω, ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h' b ∂P) :=
    fun m a h' b => (theorem_6_2 h.iid ((hF.eval_matrix).mul hF.eval_matrix) (hFF m a h' b)).1
  have hmid : PlimMat P (fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (ecFt A (xO (X i ω)))ᵀ * (withinQ ι * Sh n ω * withinQ ι) * ecFt A (xO (X i ω)))
      (feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X) := by
    intro a b
    have hconv := setup_plim_sum Finset.univ fun h' _ => setup_plim_sum Finset.univ fun m _ =>
      cmt_plim_mul (hQSQ m h') (hmean m a h' b)
    have hl := feasy_feFVF_apply (X := X) (FO := fun o => ecFt A (xO o)) hFF
      (withinQ ι * σ * withinQ ι) a b
    rw [← hl] at hconv
    refine hconv.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    exact (feasy_middle_apply (fun i ω => ecFt A (xO (X i ω))) _ n ω a b).symm
  rw [← (eq_5_2_11 hfm h.homo).2] at hmid
  exact haus_plimMat_sub (cmt_plimMat_mul (cmt_plimMat_mul hAi hmid) hAi)
    (cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const _) hRE) (gasy_plimMat_const _))

/-- `q̂` and `Avar̂(q̂)` are measurable. -/
theorem haus_measurable [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) {Sh : ℕ → Ω → Matrix ι ι ℝ}
    (hShm : ∀ n, Measurable (Sh n)) (n : ℕ) :
    Measurable (hausQ yO xO A B X Sh n) ∧ Measurable (hausAvarHat xO A B X Sh n) := by
  obtain ⟨h1, h4, h5, -⟩ := review_5_1_1 h
  have L := cc_linGMM h1 h4 h5
  have hF := prop_measurable_Ft h.meas_x A
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hyt : ∀ i, Measurable fun ω => withinQ ι *ᵥ yO (X i ω) := fun i =>
    feasy_measurable_mulVec measurable_const (h.meas_y.comp (h.iid.measurable i))
  have hA := L.meas_A n
  have hAt := lgmm_measurable_transpose hA
  have hWm : Measurable fun ω => (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ :=
    setup_measurable_inv.comp (cc_measurable_kronS hxt hShm n)
  have hAinv := setup_measurable_inv.comp (feasy_measurable_SFF h.iid.measurable hF n)
  refine ⟨?_, ?_⟩
  · exact (feasy_measurable_est h.iid.measurable hF hyt n).sub
      ((slutsky_continuous_mulVecE _).measurable.comp
        (lgmm_measurable_est L (fun n => setup_measurable_inv.comp
          (cc_measurable_kronS hxt hShm n)) n))
  · have hmid : Measurable fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (ecFt A (xO (X i ω)))ᵀ * (withinQ ι * Sh n ω * withinQ ι) * ecFt A (xO (X i ω)) := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [feasy_middle_apply (fun i ω => ecFt A (xO (X i ω)))]
      refine Finset.measurable_sum _ fun h' _ => Finset.measurable_sum _ fun m _ => ?_
      exact ((setup_measurable_matMul (setup_measurable_matMul measurable_const (hShm n))
        measurable_const).eval_matrix).mul (measurable_const.mul
          (Finset.measurable_sum _ fun i _ =>
            ((hF.comp (h.iid.measurable i)).eval_matrix).mul
              ((hF.comp (h.iid.measurable i)).eval_matrix)))
    have h1 := setup_measurable_matMul (setup_measurable_matMul hAinv hmid) hAinv
    have h2 := setup_measurable_matMul (setup_measurable_matMul
        (measurable_const (a := (hausD p q)ᵀ))
        (setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt hWm)
          hA))) (measurable_const (a := hausD p q))
    exact Measurable.of_eval_matrix _ fun a b => h1.eval_matrix.sub h2.eval_matrix

/-- Hayashi, **Proposition 5.2** (Hausman specification test, p. 335): in the error-components
model with (5.1.15) and a consistent `Σ̂`, if `Avar(q̂)` is positive definite (see
`appendix_5_A_posDef` and the counterexample `haus_counterexample` for when it is), the Hausman
statistic `H = n·q̂'(Avar̂(q̂))⁻¹q̂` (5.2.22) is asymptotically `χ²(#β)`. -/
theorem prop_5_2 [Nonempty ι] [Nonempty k] [Nonempty p]
    [IsProbabilityMeasure (chiSq (Fintype.card p))] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n))
    (hV : ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
          feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
          (feA P (fun o => ecFt A (xO o)) X)⁻¹ -
        (hausD p q)ᵀ * ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))ᵀ *
          (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
            (fun _ => ecX xO X) (fun _ => ecDelta β γ))⁻¹ *
          ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X))⁻¹ *
          hausD p q).PosDef) :
    TendstoInDistribution (waldLin (1 : Matrix p p ℝ) 0 (hausQ yO xO A B X Sh)
      (hausAvarHat xO A B X Sh)) atTop id (fun _ => P) (chiSq (Fintype.card p)) := by
  have hb := haus_q_normal h hfe hSh hShm
  rw [eq_5_2_21 h hfe] at hb
  refine gtest_wald (θ := 0) (fun n => (haus_measurable h hShm n).1) hV
    (by simpa only [sub_zero] using hb)
    (haus_avar_consistent h hfe hSh) (fun n => (haus_measurable h hShm n).2) 1
    ((basic_rank_eq_card_iff _).2 (by simp)) 0 ?_
  ext a
  simp [mulVecE]

/-- Hayashi, **Proposition 5.2** under the arrangement of Appendix 5.A (pp. 348–349): if
`xᵢ = (fᵢ₁', …, f_{iM}', bᵢ')'` consists of the distinct regressors (`Aₘ`, `B` the selection
matrices of (5.A.13)) and `M ≥ 2`, then `Avar(q̂)` is positive definite and the Hausman statistic
is asymptotically `χ²(#β)`. -/
theorem prop_5_2_arranged [Nonempty ι] [Nonempty p]
    [IsProbabilityMeasure (chiSq (Fintype.card p))] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ ((Σ _ : ι, p) ⊕ q)}
    {αO : O → ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (hM : 2 ≤ Fintype.card ι)
    (h : ECModel P X yO xO αO (arrA ι p q) (arrB ι p q) β γ σ)
    (hfe : FEIdent P xO X (arrA ι p q))
    {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (waldLin (1 : Matrix p p ℝ) 0
      (hausQ yO xO (arrA ι p q) (arrB ι p q) X Sh)
      (hausAvarHat xO (arrA ι p q) (arrB ι p q) X Sh)) atTop id (fun _ => P)
      (chiSq (Fintype.card p)) := by
  have hk : Nonempty ((Σ _ : ι, p) ⊕ q) := by
    obtain ⟨m⟩ := ‹Nonempty ι›; obtain ⟨a⟩ := ‹Nonempty p›; exact ⟨Sum.inl ⟨m, a⟩⟩
  refine prop_5_2 h hfe hSh hShm ?_
  obtain ⟨h1, -, h5, h7⟩ := review_5_1_1 h
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hSpd := me_smat_posDef h5
  have hSeq := eq_4_5_9 (xc := ecX xO X) hxt h.g_sq h.homo
  obtain ⟨hσ, -⟩ := tsls_nonsingular hxt h5 h7
  have hT := prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing
  rw [← eq_5_2_21 h hfe, hausMq, hSeq, haus_Sxz_eq h.x_sq, idn_feA_eq h.x_sq]
  rw [hSeq] at hSpd
  exact appendix_5_A_posDef hM hσ hT hSpd

/-! ### Nonnegativity of the Hausman statistic in finite samples -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] [MeasurableSpace O] in
omit mΩ in
/-- `(1/n)Σᵢ(Σⱼuⱼxᵢⱼ)(Σₗvₗxᵢₗ) = ΣⱼΣₗ uⱼ(S_xx)ⱼₗvₗ`. -/
theorem haus_mean_bilin (x : ℕ → Ω → EuclideanSpace ℝ k) (u v : k → ℝ) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (∑ j, u j * x i ω j) * (∑ l, v l * x i ω l) =
      ∑ j, ∑ l, u j * sxx x n ω j l * v l := by
  simp only [setup_sxx_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq p] [Fintype q] [DecidableEq q] in
omit [DecidableEq k] [Fintype p] [MeasurableSpace O] in
omit mΩ in
/-- The sample analogue of `idn_feFVF_eq` ("the disappearance of `x`"):
`(1/n)ΣF̃ᵢ'VF̃ᵢ = A'(Q ⊗ I)[V ⊗ S_xx](Q ⊗ I)A`. -/
theorem haus_middle_eq (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O) (A : ι → Matrix k p ℝ)
    (V : Matrix ι ι ℝ) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (ecFt A (xO (X i ω)))ᵀ * V * ecFt A (xO (X i ω)) =
      (ecAq A)ᵀ * kronS V (sxx (ecX xO X) n ω) * ecAq A := by
  ext a b
  rw [feasy_middle_apply (fun i ω => ecFt A (xO (X i ω))), idn_quad_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h' _ => ?_
  congr 1
  simp only [idn_Ft_apply]
  exact haus_mean_bilin (ecX xO X) _ _ n ω

omit [Fintype q] [DecidableEq q] in
omit [DecidableEq p] in
omit [DecidableEq k] [Fintype p] [MeasurableSpace O] in
omit mΩ in
/-- `(1/n)ΣF̃ᵢ'F̃ᵢ = A'(Q ⊗ I)[I ⊗ S_xx](Q ⊗ I)A`. -/
theorem haus_SFF_eq (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O) (A : ι → Matrix k p ℝ)
    (n : ℕ) (ω : Ω) :
    feSFF (fun i ω => ecFt A (xO (X i ω))) n ω =
      (ecAq A)ᵀ * kronS (1 : Matrix ι ι ℝ) (sxx (ecX xO X) n ω) * ecAq A := by
  rw [← haus_middle_eq]
  simp [feSFF, sampleMeanMat, Matrix.mul_one]

omit [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, Appendix 5.A, p. 348: "(5.A.9) equals `Avar̂(β̂_FE) − D'Avar̂(δ̂_RE)D`. In any finite
sample, (5.A.9) is positive semidefinite. So the Hausman statistic is guaranteed to be
nonnegative" — precisely: on every sample with `Σ̂` and `S_xx` positive definite and
`(1/n)ΣF̃ᵢ'F̃ᵢ`, `S_xz'(Σ̂ ⊗ S_xx)⁻¹S_xz` nonsingular, `Avar̂(q̂)` (computed with `V̂ = QΣ̂Q`) is
`M̂_qŜM̂_q'`, positive semidefinite, and `H ≥ 0`. -/
theorem haus_H_nonneg [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (X : ℕ → Ω → O) (Sh : ℕ → Ω → Matrix ι ι ℝ)
    (n : ℕ) (ω : Ω) (hSig : (Sh n ω).PosDef) (hxx : (sxx (ecX xO X) n ω).PosDef)
    (hA : (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω).det ≠ 0)
    (hV : ((ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)ᵀ *
      (kronS (Sh n ω) (sxx (ecX xO X) n ω))⁻¹ *
      ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω).det ≠ 0) :
    (hausAvarHat xO A B X Sh n ω).PosSemidef ∧
      0 ≤ waldLin (1 : Matrix p p ℝ) 0 (hausQ yO xO A B X Sh) (hausAvarHat xO A B X Sh) n ω := by
  have hSpd : (kronS (Sh n ω) (sxx (ecX xO X) n ω)).PosDef := kronS_posDef hSig hxx
  have hSt : (kronS (Sh n ω) (sxx (ecX xO X) n ω))ᵀ = kronS (Sh n ω) (sxx (ecX xO X) n ω) :=
    (loewner_isHermitian_iff _).1 hSpd.isHermitian
  have hAt : (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)ᵀ =
      feSFF (fun i ω => ecFt A (xO (X i ω))) n ω := by
    rw [haus_SFF_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      kronS_transpose, Matrix.transpose_one, sur_sxx_transpose, Matrix.mul_assoc]
  have hGS : (ecAq A)ᵀ * ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω =
      feSFF (fun i ω => ecFt A (xO (X i ω))) n ω * (hausD p q)ᵀ := by
    rw [haus_sxz_eq, haus_SFF_eq]
    exact haus_struct A B _
  have hmid : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (ecFt A (xO (X i ω)))ᵀ *
      (withinQ ι * Sh n ω * withinQ ι) * ecFt A (xO (X i ω)) =
      (ecAq A)ᵀ * kronS (Sh n ω) (sxx (ecX xO X) n ω) * ((ecAq A)ᵀ)ᵀ := by
    rw [haus_middle_eq, prop_absorb, Matrix.transpose_transpose]
  have halg := haus_alg hSpd.det_pos.ne' hSt hV hA hAt (ecAq A)ᵀ (hausD p q) hGS
  have heq : hausAvarHat xO A B X Sh n ω =
      hausMq (kronS (Sh n ω) (sxx (ecX xO X) n ω))
        (ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)
        (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω) (ecAq A)ᵀ (hausD p q) *
      kronS (Sh n ω) (sxx (ecX xO X) n ω) *
      (hausMq (kronS (Sh n ω) (sxx (ecX xO X) n ω))
        (ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)
        (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω) (ecAq A)ᵀ (hausD p q))ᵀ := by
    rw [hausMq, halg, hausAvarHat, hmid]
  have hpsd : (hausAvarHat xO A B X Sh n ω).PosSemidef := by
    rw [heq]
    have := (theorem_A_4_1 _ (hausMq (kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (ccSxz (kk := fun _ => k) (fun _ => ecX xO X) (ecZ A B xO X) n ω)
      (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω) (ecAq A)ᵀ (hausD p q))ᵀ).1
      hSpd.posSemidef
    rwa [Matrix.transpose_transpose] at this
  refine ⟨hpsd, ?_⟩
  rw [waldLin, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  refine mul_nonneg (Nat.cast_nonneg n) ?_
  set u := mulVecE (1 : Matrix p p ℝ) (hausQ yO xO A B X Sh n ω) - 0
  by_cases hdet : (hausAvarHat xO A B X Sh n ω).det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero]; exact not_not.2 hdet)]
    have : mulVecE (0 : Matrix p p ℝ) u = 0 := by ext a; simp [mulVecE]
    rw [this, inner_zero_right]
  · have hpd := (hpsd.posDef_iff_det_ne_zero).2 hdet
    rw [galg_inner_eq]
    have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg u.ofLp
    simpa [mulVecE] using this

/-- Correction to Hayashi, p. 335 ("the Hausman statistic … is guaranteed to be nonnegative for
any sample"): this needs `Avar̂(β̂_FE)` to use `V̂ = QΣ̂Q` with the `Σ̂` of `δ̂_RE`
(`haus_H_nonneg`). With separately estimated variances the difference need not be positive
semidefinite. Take `M = 2`, one regressor and one observation with `xᵢ = 1`, `fᵢ = (1, 0)'`, so
`F̃ᵢ = (1/2, −1/2)'`, `V̂ = Q` in (5.2.8) and `Σ̂ = 3I` in (4.6.10): then
`Avar̂(β̂_FE) − Avar̂(β̂_RE) = 2 − 3 = −1`. -/
theorem haus_diff_not_psd :
    let Ft : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; -1 / 2]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    (Ftᵀ * Ft)⁻¹ * (Ftᵀ * withinQ (Fin 2) * Ft) * (Ftᵀ * Ft)⁻¹ -
        (Zᵀ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Z)⁻¹ = !![-1] ∧
      ¬ ((Ftᵀ * Ft)⁻¹ * (Ftᵀ * withinQ (Fin 2) * Ft) * (Ftᵀ * Ft)⁻¹ -
        (Zᵀ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Z)⁻¹).PosSemidef := by
  intro Ft Z
  have h1 : Ftᵀ * Ft = !![1 / 2] := by
    ext i j; fin_cases i; fin_cases j; simp [Ft, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h1i : (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![2] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have h2 : Ftᵀ * withinQ (Fin 2) * Ft = !![1 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp [Ft, Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply]; norm_num
  have h3 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 3 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num)
  have h4 : Zᵀ * ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Z = !![1 / 3] := by
    ext i j; fin_cases i; fin_cases j; simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  have h4i : (!![1 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hval : (Ftᵀ * Ft)⁻¹ * (Ftᵀ * withinQ (Fin 2) * Ft) * (Ftᵀ * Ft)⁻¹ -
      (Zᵀ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Z)⁻¹ = !![-1] := by
    rw [h1, h1i, h2, h3, h4, h4i]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  refine ⟨hval, fun hpsd => ?_⟩
  rw [hval] at hpsd
  have := hpsd.dotProduct_mulVec_nonneg ![1]
  norm_num [Matrix.mulVec, dotProduct] at this

end Hayashi.PanelData
