/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Cointegrating vectors, the cointegration rank, and its linear algebra

Hayashi, *Econometrics* (2000), §10.1, pp. 629–632, Review Questions 10.1.4–10.1.5 (p. 633),
and the reordering behind the triangular representation (10.2.6) (p. 635).

For an I(1) system with long-run impact matrix `Ψ(1)` (the `Ψ1` below), the stochastic trend of
`a'y_t` is `a'Ψ(1)(ε₁ + ⋯ + ε_t)` ((10.1.19)); `a ≠ 0` is a cointegrating vector iff
`a'Ψ(1) = 0'` ((10.1.20); the stochastic characterisation of Definition 10.1 is
`HAYCointegration.Definition`). The cointegrating space is the left kernel of `Ψ(1)`
(`leftKer`) and the cointegration rank `h` its dimension (`cointRank`).

* **(10.1.22)** `rank Ψ(1) = n − h` (`eq_10_1_22`); `h < n` (`coint_rank_lt`).
* Long-run variance `Ψ(1)ΩΨ(1)'` is positive definite iff `Ψ(1)` is nonsingular iff `y` is not
  cointegrated (`coint_lrv_posDef_iff`, `coint_not_iff_lrv_posDef`), and then every element of
  `y` is individually I(1) (`coint_lrv_diag_pos`). For a subsystem (rows `e : κ → ι`):
  not cointegrated iff those rows of `Ψ(1)` are linearly independent iff its long-run variance
  is positive definite (`coint_sub_not_iff`, `coint_sub_lrv_posDef_iff`).
* If `y₁` is cointegrated with the rest, the rest is cointegrated iff `h > 1`
  (`coint_rest_iff`).
* **(10.1.23)–(10.1.25)**: if every cointegrating vector annihilates `δ`, then `δ` lies in the
  column space of `Ψ(1)` and `rank[δ ⋮ Ψ(1)] = n − h` (`eq_10_1_25_mem`, `eq_10_1_25`).
* Review Questions 10.1.4 (`review_10_1_4`) and 10.1.5 (`review_10_1_5`).
* (10.2.6): any `n × h` matrix of `h` linearly independent cointegrating vectors can be
  renormalised (right multiplication by a nonsingular `F`, Review Question 10.1.5) so that, after
  reordering the variables, its top block is `I_h` (`eq_10_2_6`; Hamilton 1994, pp. 576–577).
-/

namespace Hayashi.Cointegration

open Matrix Module

variable {ι κ : Type*} [Fintype ι]

/-- The left kernel `{a : a'M = 0'}` of a matrix. -/
def leftKer [Fintype κ] (M : Matrix ι κ ℝ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker Mᵀ.mulVecLin

omit [Fintype ι] in
theorem mem_leftKer [Fintype κ] [Fintype ι] (M : Matrix ι κ ℝ) (a : ι → ℝ) :
    a ∈ leftKer M ↔ a ᵥ* M = 0 := by
  rw [leftKer, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]

/-- Rank–nullity for the left kernel: `rank M + dim{a : a'M = 0} = n`. -/
theorem coint_rank_add_leftKer [Fintype κ] (M : Matrix ι κ ℝ) :
    M.rank + finrank ℝ (leftKer M) = Fintype.card ι := by
  rw [← Matrix.rank_transpose M, Matrix.rank, leftKer,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- Hayashi, (10.1.20) and Definition 10.1, p. 629: `a` is a cointegrating vector of the I(1)
system with long-run impact `Ψ(1)` if `a ≠ 0` and `a'Ψ(1) = 0'`. -/
def IsCointVec (Ψ1 : Matrix ι ι ℝ) (a : ι → ℝ) : Prop :=
  a ≠ 0 ∧ a ᵥ* Ψ1 = 0

/-- Hayashi, p. 630: the cointegration rank `h`, the number of linearly independent
cointegrating vectors (the dimension of the cointegrating space `leftKer Ψ(1)`). -/
noncomputable def cointRank (Ψ1 : Matrix ι ι ℝ) : ℕ :=
  finrank ℝ (leftKer Ψ1)

/-- Hayashi, **(10.1.22)**, p. 630: `rank Ψ(1) = n − h`. -/
theorem eq_10_1_22 (Ψ1 : Matrix ι ι ℝ) : Ψ1.rank = Fintype.card ι - cointRank Ψ1 := by
  have := coint_rank_add_leftKer Ψ1
  rw [cointRank]
  omega

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Hayashi, p. 631 (`h < n`): since `Ψ(1) ≠ 0` (10.1.4), the cointegration rank is less
than `n`. -/
theorem coint_rank_lt {Ψ1 : Matrix ι ι ℝ} (h : Ψ1 ≠ 0) : cointRank Ψ1 < Fintype.card ι := by
  classical
  by_contra hge
  apply h
  have hle : cointRank Ψ1 ≤ Fintype.card ι := by
    have := coint_rank_add_leftKer Ψ1; rw [cointRank]; omega
  have htop : leftKer Ψ1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card]; exact le_antisymm hle (not_lt.1 hge))
  ext k l
  have hk : Pi.single k 1 ∈ leftKer Ψ1 := htop ▸ Submodule.mem_top
  rw [mem_leftKer, single_one_vecMul] at hk
  exact congrFun hk l

/-- Hayashi, p. 631: `y` is not cointegrated (`h = 0`) iff `Ψ(1)` is nonsingular. -/
theorem coint_not_iff_det (Ψ1 : Matrix ι ι ℝ) : cointRank Ψ1 = 0 ↔ Ψ1.det ≠ 0 := by
  rw [cointRank, Submodule.finrank_eq_zero, ← not_iff_not, not_not,
    ← Matrix.exists_vecMul_eq_zero_iff, ← Ne, Submodule.ne_bot_iff]
  simp only [mem_leftKer]
  constructor
  · rintro ⟨a, ha, h0⟩; exact ⟨a, h0, ha⟩
  · rintro ⟨a, h0, ha⟩; exact ⟨a, ha, h0⟩

omit [DecidableEq ι] in
/-- Hayashi, p. 631: for positive definite `Ω`, the long-run variance `MΩM'` of `Mε` is
positive definite iff the rows of `M` admit no nontrivial vanishing combination. -/
theorem coint_lrv_posDef_iff [Fintype κ] (M : Matrix κ ι ℝ) {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.PosDef) : (M * Ω * Mᵀ).PosDef ↔ ∀ b, b ᵥ* M = 0 → b = 0 := by
  constructor
  · intro hP b hb
    by_contra hne
    have h1 := hP.dotProduct_mulVec_pos hne
    have h0 : (M * Ω * Mᵀ) *ᵥ b = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, hb, Matrix.mulVec_zero]
    rw [h0, dotProduct_zero] at h1
    exact lt_irrefl 0 h1
  · intro h
    have hinj : Function.Injective M.vecMul := fun x y hxy => by
      have hxy' : x ᵥ* M = y ᵥ* M := hxy
      have := h (x - y) (by rw [Matrix.sub_vecMul, hxy', sub_self])
      exact sub_eq_zero.1 this
    have := hΩ.mul_mul_conjTranspose_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq ι] in
/-- Hayashi, p. 631: with `Ω` positive definite, `y` is not cointegrated iff the long-run
variance matrix `Ψ(1)ΩΨ(1)'` of `Δy` is positive definite. -/
theorem coint_not_iff_lrv_posDef {Ψ1 Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    cointRank Ψ1 = 0 ↔ (Ψ1 * Ω * Ψ1ᵀ).PosDef := by
  classical
  rw [coint_lrv_posDef_iff Ψ1 hΩ, coint_not_iff_det, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · intro h b hb; by_contra hne; exact h ⟨b, hne, hb⟩
  · rintro h ⟨b, hne, hb⟩; exact hne (h b hb)

omit [DecidableEq ι] in
/-- Hayashi, p. 631: if `y` is not cointegrated, the long-run variance of every element of `Δy`
is positive, so each element is individually I(1). -/
theorem coint_lrv_diag_pos {Ψ1 Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (h0 : cointRank Ψ1 = 0)
    (k : ι) : 0 < (Ψ1 * Ω * Ψ1ᵀ) k k := by
  classical
  exact ((coint_not_iff_lrv_posDef hΩ).1 h0).diag_pos

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, p. 630: a subsystem (the variables `e k`, e.g. the last `n − 1` elements `y₂`) is
not cointegrated (no `b ≠ 0` with `(0, b')Ψ(1) = 0'`, i.e. `b'Ψ₂(1) = 0'` for the rows `Ψ₂(1)`
of `Ψ(1)`) iff the rows `Ψ₂(1)` are linearly independent. -/
theorem coint_sub_not_iff [Fintype κ] (Ψ1 : Matrix ι ι ℝ) (e : κ → ι) :
    (∀ b, b ᵥ* Ψ1.submatrix e id = 0 → b = 0) ↔ LinearIndependent ℝ fun k => Ψ1 (e k) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have := h g (by rw [Matrix.vecMul_eq_sum]; exact hg)
    exact fun k => congrFun this k
  · intro h b hb
    funext k
    exact h b (by rw [Matrix.vecMul_eq_sum] at hb; exact hb) k

omit [DecidableEq ι] in
/-- Hayashi, p. 631: the long-run variance `Ψ₂(1)ΩΨ₂(1)'` of `Δy₂` is positive definite iff the
rows of `Ψ₂(1)` are linearly independent, i.e. iff `y₂` is not cointegrated. -/
theorem coint_sub_lrv_posDef_iff [Fintype κ] (Ψ1 : Matrix ι ι ℝ) (e : κ → ι)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    ((Ψ1.submatrix e id * Ω * (Ψ1.submatrix e id)ᵀ).PosDef ↔
      LinearIndependent ℝ fun k => Ψ1 (e k)) ∧
      ((Ψ1.submatrix e id * Ω * (Ψ1.submatrix e id)ᵀ).PosDef ↔
        ∀ b : κ → ℝ, b ᵥ* Ψ1.submatrix e id = 0 → b = 0) := by
  exact ⟨(coint_lrv_posDef_iff _ hΩ).trans (coint_sub_not_iff Ψ1 e), coint_lrv_posDef_iff _ hΩ⟩

omit [DecidableEq ι] in
/-- Hayashi, p. 632: suppose `y_{i₀}` is cointegrated with the other variables (a cointegrating
vector `a₁` with `a₁(i₀) ≠ 0`). Then the remaining variables are cointegrated (there is a
cointegrating vector with `i₀`-th element `0`) iff `h > 1`. -/
theorem coint_rest_iff {Ψ1 : Matrix ι ι ℝ} {a1 : ι → ℝ} {i0 : ι} (ha1 : IsCointVec Ψ1 a1)
    (hi0 : a1 i0 ≠ 0) : (∃ b, IsCointVec Ψ1 b ∧ b i0 = 0) ↔ 1 < cointRank Ψ1 := by
  constructor
  · rintro ⟨b, hb, hb0⟩
    have hli : LinearIndependent ℝ ![a1, b] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrFun hst i0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0, mul_zero, add_zero,
        Pi.zero_apply] at h0
      have hs : s = 0 := (mul_eq_zero.1 h0).resolve_right hi0
      subst hs
      simp only [zero_smul, zero_add] at hst
      exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hb.1⟩
    have hsub : Submodule.span ℝ (Set.range ![a1, b]) ≤ leftKer Ψ1 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa [mem_leftKer] using ha1.2
      · simpa [mem_leftKer] using hb.2
    have h2 := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin] at h2
    rw [cointRank]; omega
  · intro h
    set f : leftKer Ψ1 →ₗ[ℝ] ℝ := (LinearMap.proj i0).comp (leftKer Ψ1).subtype with hf
    have hr : finrank ℝ (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
    have hk := LinearMap.finrank_range_add_finrank_ker f
    have hpos : 0 < finrank ℝ (LinearMap.ker f) := by rw [cointRank] at h; omega
    have hne : LinearMap.ker f ≠ ⊥ := fun hb => by
      rw [hb, finrank_bot] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨(x : ι → ℝ), ⟨fun h0 => hx0 (Subtype.ext h0), (mem_leftKer _ _).1 x.2⟩, ?_⟩
    simpa [hf] using hx

omit [DecidableEq ι] in
/-- Hayashi, **(10.1.23)–(10.1.25)**, p. 630: if every cointegrating vector also eliminates the
deterministic trend (`a'Ψ(1) = 0' ⇒ a'δ = 0`), then `rank[δ ⋮ Ψ(1)] = n − h`. -/
theorem eq_10_1_25 {Ψ1 : Matrix ι ι ℝ} {δ : ι → ℝ} (h : ∀ a, a ᵥ* Ψ1 = 0 → a ⬝ᵥ δ = 0) :
    (Matrix.fromCols (Matrix.replicateCol Unit δ) Ψ1).rank =
      Fintype.card ι - cointRank Ψ1 := by
  have e : leftKer (Matrix.fromCols (Matrix.replicateCol Unit δ) Ψ1) = leftKer Ψ1 := by
    ext a
    simp only [mem_leftKer, Matrix.vecMul_fromCols, Matrix.mulVec_replicateCol_eq_const]
    constructor
    · intro ha
      ext j
      simpa using congrFun ha (Sum.inr j)
    · intro ha
      rw [ha, h a ha]
      ext (_ | _) <;> rfl
  have := coint_rank_add_leftKer (Matrix.fromCols (Matrix.replicateCol Unit δ) Ψ1)
  rw [e] at this
  rw [cointRank]
  omega

omit [DecidableEq ι] in
/-- Hayashi, p. 630: under (10.1.23) for all cointegrating vectors, `δ` is a linear combination
of the columns of `Ψ(1)`. -/
theorem eq_10_1_25_mem {Ψ1 : Matrix ι ι ℝ} {δ : ι → ℝ} (h : ∀ a, a ᵥ* Ψ1 = 0 → a ⬝ᵥ δ = 0) :
    ∃ x, Ψ1 *ᵥ x = δ := by
  set M := Matrix.fromCols (Matrix.replicateCol Unit δ) Ψ1 with hM
  have hle : LinearMap.range Ψ1.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim 0 x, ?_⟩
    simp [hM]
  have hrk : M.rank = Ψ1.rank := by rw [eq_10_1_25 h, eq_10_1_22]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [← Matrix.rank, ← Matrix.rank, hrk])
  have hδ : δ ∈ LinearMap.range M.mulVecLin :=
    ⟨Sum.elim (fun _ => 1) 0, by
      ext k
      simp [hM, Matrix.mulVec, dotProduct]⟩
  rw [← heq] at hδ
  obtain ⟨x, hx⟩ := hδ
  exact ⟨x, hx⟩

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 10.1.4** (p. 633): if the `i₀`-th element of `y` carries no
stochastic trend (its row of `Ψ(1)` vanishes, so the unit vector `e_{i₀}` is a cointegrating
vector), the cointegration rank is at least `1`. -/
theorem review_10_1_4 {Ψ1 : Matrix ι ι ℝ} {i0 : ι} (h : Ψ1 i0 = 0) : 1 ≤ cointRank Ψ1 := by
  classical
  have hmem : (Pi.single i0 1 : ι → ℝ) ∈ leftKer Ψ1 := by
    rw [mem_leftKer, single_one_vecMul]; exact h
  have hne : leftKer Ψ1 ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨_, hmem, fun h0 => by simpa using congrFun h0 i0⟩
  rw [cointRank, Nat.one_le_iff_ne_zero]
  intro h0
  exact hne (Submodule.finrank_eq_zero.1 h0)

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 10.1.5** (p. 633): if the `h` columns of `A` are linearly
independent cointegrating vectors and `F` is `h × h` nonsingular, the columns of `AF` are again
`h` linearly independent cointegrating vectors. -/
theorem review_10_1_5 {h : ℕ} {Ψ1 : Matrix ι ι ℝ} {A : Matrix ι (Fin h) ℝ}
    (hA : A.rank = h) (hcoint : Aᵀ * Ψ1 = 0) {F : Matrix (Fin h) (Fin h) ℝ} (hF : F.det ≠ 0) :
    (A * F).rank = h ∧ (A * F)ᵀ * Ψ1 = 0 := by
  refine ⟨by rw [Matrix.rank_mul_eq_left_of_det_ne_zero F A hF, hA], ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, hcoint, Matrix.mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, **(10.2.6)**, p. 635 (Hamilton 1994, pp. 576–577): given `h` linearly independent
vectors (the columns of `A₀`, rank `h`), there are `h` distinct variables `σ(1), …, σ(h)` and a
nonsingular `F` such that the rows `σ(i)` of `A = A₀F` form `I_h`. After reordering the
variables so that these come first, `A = [I_h; −Γ]`. -/
theorem eq_10_2_6 [Finite ι] {h : ℕ} (A0 : Matrix ι (Fin h) ℝ) (hA : A0.rank = h) :
    ∃ σ : Fin h → ι, Function.Injective σ ∧ ∃ F : Matrix (Fin h) (Fin h) ℝ, F.det ≠ 0 ∧
      ∀ i j, (A0 * F) (σ i) j = if i = j then 1 else 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ A0.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = h := by
    rw [← finrank_span_eq_card hli, hsp, ← Matrix.rank_eq_finrank_span_row, hA]
  set e := Fintype.equivFinOfCardEq hcard
  set σ : Fin h → ι := a ∘ e.symm with hσ
  have hσi : Function.Injective σ := ha.comp e.symm.injective
  set S : Matrix (Fin h) (Fin h) ℝ := A0.submatrix σ id with hS
  have hSli : LinearIndependent ℝ fun i => S i := hli.comp e.symm e.symm.injective
  have hSu : IsUnit S := Matrix.linearIndependent_rows_iff_isUnit.1 hSli
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSu
  refine ⟨σ, hσi, S⁻¹, ?_, fun i j => ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_det S hSd).ne_zero
  · change (S * S⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv S hSd, Matrix.one_apply]

end Hayashi.Cointegration
