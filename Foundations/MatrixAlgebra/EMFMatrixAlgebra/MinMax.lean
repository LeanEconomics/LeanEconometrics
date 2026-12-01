/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.GenEigen
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Courant–Fischer, Poincaré separation, and determinant extrema

Hansen (2022), §A.15, pp. 969–970, the determinant bullets (cited by the book to Magnus and
Neudecker 2019, Thm 11.15), proved here through the Poincaré separation theorem.

* A dimension count (`minmax_exists_kernel`): fewer linear constraints than free coordinates
  leave a nonzero solution.
* Courant–Fischer bounds on restricted supports (`minmax_quad_le`, `minmax_quad_ge`).
* **Poincaré separation** (`minmax_poincare`): for `X'X = I_ℓ` the ordered eigenvalues `μⱼ` of
  `X'AX` satisfy `λ_{k−ℓ+j} ≤ μⱼ ≤ λⱼ`.
* Determinant extrema for `A > 0` (`minmax_det_max`, `minmax_det_min`):
  `max_{X'X=I_ℓ} det(X'AX) = λ₁⋯λ_ℓ`, `min = λ_{k−ℓ+1}⋯λₖ`, attained at the corresponding
  eigenvectors.
* The `I − A` bullets (`minmax_det_one_sub_max`, `minmax_det_one_sub_min`): with `A ≥ 0` and
  `I − A ≥ 0`, `max det(X'(I − A)X) = ∏(1 − λ_{k−ℓ+j})` and `min = ∏(1 − λⱼ)`. Hansen states
  them under `A > 0` only; they need `I − A ≥ 0` (otherwise the factors `1 − λ` can be negative
  and the product order reverses) — the setting of canonical correlations, where they are used.
  Counterexample: `A = diag(3, 3, 1/2)`, `ℓ = 2` (`minmax_det_one_sub_printed_false`).
* The generalised versions (p. 970) by the change of variables `X = B^{-1/2}Y`
  (`minmax_gen_transfer`): `max/min_{X'BX=I} det(X'AX)` (`minmax_gen_det`), the Ky Fan minimum
  (`minmax_gen_kyFan_min`), and the `I − A` bullets, which must read `B − A`
  (`minmax_gen_det_one_sub`; counterexample `minmax_gen_det_one_sub_printed_false`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- The dimension count: for a matrix `N` (rows `U`, columns `l`) and a set `T` of columns with
`|U| < |T|`, there is a nonzero `c` supported on `T` with `Nc = 0`. -/
theorem minmax_exists_kernel {l : Type*} [Fintype l] (N : Matrix k l ℝ)
    (T : Finset l) (U : Finset k) (hTU : U.card < T.card) :
    ∃ c : l → ℝ, c ≠ 0 ∧ (∀ t ∉ T, c t = 0) ∧ ∀ u ∈ U, (N *ᵥ c) u = 0 := by
  classical
  set M : Matrix U T ℝ := fun u t => N u t
  have hlt : Module.finrank ℝ (U → ℝ) < Module.finrank ℝ (T → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hTU
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  rw [LinearMap.mem_ker, mulVecLin_apply] at hd
  refine ⟨fun t => if h : t ∈ T then d ⟨t, h⟩ else 0, ?_, ?_, ?_⟩
  · intro h0
    apply hd0
    ext ⟨t, ht⟩
    have := congrFun h0 t
    simp only [ht, dite_true, Pi.zero_apply] at this
    exact this
  · intro t ht
    simp [ht]
  · intro u hu
    have hsum : (N *ᵥ fun t => if h : t ∈ T then d ⟨t, h⟩ else 0) u =
        ∑ t : T, N u t * d t := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun t _ ht => by simp [ht]),
        ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [t.2]
    rw [hsum]
    exact congrFun hd ⟨u, hu⟩

/-- Courant–Fischer on a restricted support: if `(H'x)ₘ = 0` for `m ∈ U` and `λₘ ≤ c` off `U`,
then `x'Ax ≤ c·x'x`. -/
theorem minmax_quad_le {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (U : Finset k)
    (hx : ∀ m ∈ U, ((eigenH hA)ᵀ *ᵥ x) m = 0) (c : ℝ) (hc : ∀ m ∉ U, hA.eigenvalues m ≤ c) :
    x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : m ∈ U
  · rw [hx m hm]; simp
  · exact mul_le_mul_of_nonneg_right (hc m hm) (sq_nonneg _)

/-- Courant–Fischer on a restricted support: if `(H'x)ₘ = 0` for `m ∈ U` and `λₘ ≥ c` off `U`,
then `x'Ax ≥ c·x'x`. -/
theorem minmax_quad_ge {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (U : Finset k)
    (hx : ∀ m ∈ U, ((eigenH hA)ᵀ *ᵥ x) m = 0) (c : ℝ) (hc : ∀ m ∉ U, c ≤ hA.eigenvalues m) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : m ∈ U
  · rw [hx m hm]; simp
  · exact mul_le_mul_of_nonneg_right (hc m hm) (sq_nonneg _)

omit [DecidableEq k] in
/-- An orthonormal `k × ℓ` matrix has `ℓ ≤ k`. -/
theorem minmax_card_le {ℓ : ℕ} (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    ℓ ≤ Fintype.card k := by
  have h := rank_transpose_mul_self X
  rw [hX, rank_one, Fintype.card_fin] at h
  rw [h]
  exact rank_le_card_height X

omit [DecidableEq k] in
/-- Transport of quadratic forms: `y'(M'AM)y = (My)'A(My)`. -/
theorem minmax_quad_transport {l : Type*} [Fintype l] (M : Matrix k l ℝ) (A : Matrix k k ℝ)
    (y : l → ℝ) : y ⬝ᵥ ((Mᵀ * A * M) *ᵥ y) = (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq k] in
/-- Counting through a bijection: `|{b : p(e⁻¹b)}| = |{a : p a}|`. -/
theorem minmax_card_filter_equiv {α : Type*} [Fintype α] (e : α ≃ k) (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun b => p (e.symm b))).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]

/-- The indices `a ≥ i` of `Fin n` number `n − i`. -/
theorem minmax_card_filter_ge {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter (fun a : Fin n => i ≤ (a : ℕ))).card = n - i := by
  have e : Finset.univ.filter (fun a : Fin n => i ≤ (a : ℕ)) =
      Finset.univ.filter (fun a : Fin n => n - (n - i) ≤ (a : ℕ)) :=
    Finset.filter_congr fun a _ => by rw [Nat.sub_sub_self hi]
  rw [e, extrema_filter_ge_eq_map (Nat.sub_le n i), Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- **Poincaré separation** (the core of Hansen's §A.15 determinant bullets): for symmetric `A`
and `X'X = I_ℓ`, the ordered eigenvalues `μ₁ ≥ ⋯ ≥ μ_ℓ` of `X'AX` satisfy
`λ_{k−ℓ+j} ≤ μⱼ ≤ λⱼ`. -/
theorem minmax_poincare {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) (hB : (Xᵀ * A * X).IsHermitian)
    (j : Fin (Fintype.card (Fin ℓ))) :
    hA.eigenvalues₀ ⟨Fintype.card k - ℓ + j,
        by have := minmax_card_le X hX; have := j.isLt; simp at this; omega⟩ ≤
        hB.eigenvalues₀ j ∧
      hB.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨j,
        by have := minmax_card_le X hX; have := j.isLt; simp at this; omega⟩ := by
  have hℓ := minmax_card_le X hX
  have hcard : Fintype.card (Fin ℓ) = ℓ := Fintype.card_fin ℓ
  have hj : (j : ℕ) < ℓ := by have := j.isLt; omega
  obtain ⟨hG1, -⟩ := eigen_H_orthonormal hB
  set G := eigenH hB with hGdef
  set H := eigenH hA with hHdef
  -- the common step: from a nonzero `c` with the right support to an inequality
  have step : ∀ (T : Finset (Fin ℓ)) (U : Finset k) (lo hi : ℝ), U.card < T.card →
      (∀ t ∈ T, lo ≤ hB.eigenvalues t) → (∀ m ∉ U, hA.eigenvalues m ≤ hi) → lo ≤ hi := by
    intro T U lo hi hTU hT hU
    obtain ⟨c, hc0, hcT, hcU⟩ := minmax_exists_kernel (Hᵀ * X * G) T U hTU
    have hGc : Gᵀ *ᵥ (G *ᵥ c) = c := by rw [mulVec_mulVec, hG1, one_mulVec]
    have hyy : (G *ᵥ c) ⬝ᵥ (G *ᵥ c) = c ⬝ᵥ c := by
      have := minmax_quad_transport G 1 c
      rw [Matrix.mul_one, hG1, one_mulVec, one_mulVec] at this
      exact this.symm
    have hxx : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (X *ᵥ (G *ᵥ c)) = c ⬝ᵥ c := by
      have := minmax_quad_transport X 1 (G *ᵥ c)
      rw [Matrix.mul_one, hX, one_mulVec, one_mulVec] at this
      rw [← this, hyy]
    have hpos : 0 < c ⬝ᵥ c := extrema_dot_self_pos hc0
    have h1 : lo * (c ⬝ᵥ c) ≤ (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) := by
      rw [← minmax_quad_transport, ← hyy]
      refine minmax_quad_ge hB (G *ᵥ c) Tᶜ (fun m hm => ?_) lo (fun m hm => ?_)
      · rw [hGc]; exact hcT m (Finset.mem_compl.mp hm)
      · exact hT m (by simpa using hm)
    have h2 : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) ≤ hi * (c ⬝ᵥ c) := by
      rw [← hxx]
      refine minmax_quad_le hA _ U (fun m hm => ?_) hi hU
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hcU m hm
    exact le_of_mul_le_mul_right (h1.trans h2) hpos
  have step2 : ∀ (T : Finset (Fin ℓ)) (U : Finset k) (lo hi : ℝ), U.card < T.card →
      (∀ t ∈ T, hB.eigenvalues t ≤ hi) → (∀ m ∉ U, lo ≤ hA.eigenvalues m) → lo ≤ hi := by
    intro T U lo hi hTU hT hU
    obtain ⟨c, hc0, hcT, hcU⟩ := minmax_exists_kernel (Hᵀ * X * G) T U hTU
    have hGc : Gᵀ *ᵥ (G *ᵥ c) = c := by rw [mulVec_mulVec, hG1, one_mulVec]
    have hyy : (G *ᵥ c) ⬝ᵥ (G *ᵥ c) = c ⬝ᵥ c := by
      have := minmax_quad_transport G 1 c
      rw [Matrix.mul_one, hG1, one_mulVec, one_mulVec] at this
      exact this.symm
    have hxx : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (X *ᵥ (G *ᵥ c)) = c ⬝ᵥ c := by
      have := minmax_quad_transport X 1 (G *ᵥ c)
      rw [Matrix.mul_one, hX, one_mulVec, one_mulVec] at this
      rw [← this, hyy]
    have hpos : 0 < c ⬝ᵥ c := extrema_dot_self_pos hc0
    have h1 : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) ≤ hi * (c ⬝ᵥ c) := by
      rw [← minmax_quad_transport, ← hyy]
      refine minmax_quad_le hB (G *ᵥ c) Tᶜ (fun m hm => ?_) hi (fun m hm => ?_)
      · rw [hGc]; exact hcT m (Finset.mem_compl.mp hm)
      · exact hT m (by simpa using hm)
    have h2 : lo * (c ⬝ᵥ c) ≤ (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) := by
      rw [← hxx]
      refine minmax_quad_ge hA _ U (fun m hm => ?_) lo hU
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hcU m hm
    exact le_of_mul_le_mul_right (h2.trans h1) hpos
  have eA : ∀ m, hA.eigenvalues m = hA.eigenvalues₀ ((eigenIdx k).symm m) := fun m => rfl
  have eB : ∀ t, hB.eigenvalues t = hB.eigenvalues₀ ((eigenIdx (Fin ℓ)).symm t) := fun t => rfl
  constructor
  · -- lower bound: `T = {μ-indices ≥ j}`, `U = {λ-indices > k − ℓ + j}`
    refine step2 (Finset.univ.filter fun t => (j : ℕ) ≤ ((eigenIdx (Fin ℓ)).symm t : ℕ))
      (Finset.univ.filter fun m => Fintype.card k - ℓ + j + 1 ≤ ((eigenIdx k).symm m : ℕ))
      _ _ ?_ ?_ ?_
    · rw [minmax_card_filter_equiv (eigenIdx (Fin ℓ)) (fun a => (j : ℕ) ≤ (a : ℕ)),
        minmax_card_filter_equiv (eigenIdx k)
          (fun a => Fintype.card k - ℓ + j + 1 ≤ (a : ℕ)),
        minmax_card_filter_ge (by omega), minmax_card_filter_ge (by omega)]
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [eB]
      exact hB.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr ht)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
      rw [eA]
      exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp; omega))
  · -- upper bound: `T = {μ-indices ≤ j}`, `U = {λ-indices < j}`
    refine step (Finset.univ.filter fun t => ((eigenIdx (Fin ℓ)).symm t : ℕ) < j + 1)
      (Finset.univ.filter fun m => ((eigenIdx k).symm m : ℕ) < j) _ _ ?_ ?_ ?_
    · rw [minmax_card_filter_equiv (eigenIdx (Fin ℓ)) (fun a => (a : ℕ) < j + 1),
        minmax_card_filter_equiv (eigenIdx k) (fun a => (a : ℕ) < j),
        extrema_card_filter_lt (by omega), extrema_card_filter_lt (by omega)]
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [eB]
      exact hB.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by omega))
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      rw [eA]
      exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp; omega))

/-- The determinant of a symmetric matrix is the product of its ordered eigenvalues. -/
theorem minmax_det_eq_prod₀ {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) : B.det = ∏ j, hB.eigenvalues₀ j := by
  rw [hB.det_eq_prod_eigenvalues, ← Equiv.prod_comp (eigenIdx n)]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_congr rfl fun j _ => (eigen_eigenvalues_eigenIdx hB j).1

/-- `det(I − B) = ∏(1 − μⱼ)` for symmetric `B`. -/
theorem minmax_det_one_sub {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) : (1 - B).det = ∏ j, (1 - hB.eigenvalues₀ j) := by
  obtain ⟨-, h₂⟩ := eigen_H_orthonormal hB
  have hd : diagonal (fun i => 1 - hB.eigenvalues i) = 1 - diagonal hB.eigenvalues := by
    ext a b
    by_cases h : a = b <;> simp [one_apply, h]
  have e : 1 - B = eigenH hB * diagonal (fun i => 1 - hB.eigenvalues i) * (eigenH hB)ᵀ := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h₂, ← (theorem_A_3 hB).1]
  have hdet1 : (eigenH hB).det * (eigenH hB)ᵀ.det = 1 := by
    rw [← det_mul, h₂, det_one]
  rw [e, det_mul, det_mul, det_diagonal]
  calc (eigenH hB).det * (∏ i, (1 - hB.eigenvalues i)) * (eigenH hB)ᵀ.det
      = ((eigenH hB).det * (eigenH hB)ᵀ.det) * ∏ i, (1 - hB.eigenvalues i) := by ring
    _ = ∏ j, (1 - hB.eigenvalues₀ j) := by
      rw [hdet1, one_mul, ← Equiv.prod_comp (eigenIdx n)]
      exact Finset.prod_congr rfl fun j _ => by rw [(eigen_eigenvalues_eigenIdx hB j).1]

omit [DecidableEq k] in
/-- An off-diagonal entry of `X'AX`: `(X'AX)ₐ_b = xₐ'Ax_b` for the columns of `X`. -/
theorem minmax_entry {l : Type*} (A : Matrix k k ℝ) (X : Matrix k l ℝ) (a b : l) :
    (Xᵀ * A * X) a b = (fun i => X i a) ⬝ᵥ (A *ᵥ fun i => X i b) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Selected ordered eigenvectors diagonalise `A`: for injective `f`,
`[h_{f(1)} ⋯ h_{f(ℓ)}]' A [h_{f(1)} ⋯ h_{f(ℓ)}] = diag(λ_{f(j)})`. -/
theorem minmax_eigvec_diag {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (f : Fin ℓ → Fin (Fintype.card k)) (hf : Function.Injective f) :
    (Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * A * (Matrix.of fun i j => eigenVec hA (f j) i) =
      diagonal fun j => hA.eigenvalues₀ (f j) := by
  ext a b
  rw [minmax_entry]
  simp only [of_apply]
  rw [show (fun i => eigenVec hA (f b) i) = eigenVec hA (f b) from rfl, eigen_eigenVec_mulVec,
    dotProduct_smul, show (fun i => eigenVec hA (f a) i) = eigenVec hA (f a) from rfl,
    eigen_eigenVec_dotProduct, diagonal_apply]
  simp only [hf.eq_iff, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- Hansen, §A.15, p. 969, fifth bullet: for `A > 0` and `ℓ ≤ k`,
`max_{X'X=I_ℓ} det(X'AX) = λ₁⋯λ_ℓ`, attained at `X = [h₁ ⋯ h_ℓ]`. -/
theorem minmax_det_max {A : Matrix k k ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        hA.isHermitian.eigenvalues₀ j) := by
  have hAh := hA.isHermitian
  have hP : ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
      hAh.eigenvalues₀ j = ∏ j : Fin ℓ, hAh.eigenvalues₀ (Fin.castLE hℓ j) := by
    rw [extrema_filter_lt_eq_map hℓ, Finset.prod_map]
    rfl
  rw [hP]
  refine ⟨⟨_, (extrema_eigvec_matrix hAh _ (Fin.castLE_injective hℓ)).1, ?_⟩, ?_⟩
  · rw [minmax_eigvec_diag hAh _ (Fin.castLE_injective hℓ), det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      rw [loewner_isHermitian_iff] at hAh ⊢
      rw [transpose_mul, transpose_mul, transpose_transpose, hAh, Matrix.mul_assoc]
    have hBpsd : (Xᵀ * A * X).PosSemidef := (theorem_A_4_1 A X).1 hA.posSemidef
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_det_eq_prod₀ hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · rw [← (eigen_eigenvalues_eigenIdx hB _).1]
      exact hBpsd.eigenvalues_nonneg _
    · have := (minmax_poincare hAh X hX hB (i.cast hcard)).2
      refine this.trans (le_of_eq ?_)
      congr 1

/-- Hansen, §A.15, p. 969, sixth bullet: for `A > 0` and `ℓ ≤ k`,
`min_{X'X=I_ℓ} det(X'AX) = λ_{k−ℓ+1}⋯λₖ`, attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. -/
theorem minmax_det_min {A : Matrix k k ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.isHermitian.eigenvalues₀ j) := by
  have hAh := hA.isHermitian
  have hP : ∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), hAh.eigenvalues₀ j =
      ∏ j : Fin ℓ, hAh.eigenvalues₀ (extremaShift hℓ j) := by
    rw [extrema_filter_ge_eq_map hℓ, Finset.prod_map]
  rw [hP]
  refine ⟨⟨_, (extrema_eigvec_matrix hAh _ (extremaShift hℓ).injective).1, ?_⟩, ?_⟩
  · rw [minmax_eigvec_diag hAh _ (extremaShift hℓ).injective, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      rw [loewner_isHermitian_iff] at hAh ⊢
      rw [transpose_mul, transpose_mul, transpose_transpose, hAh, Matrix.mul_assoc]
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_det_eq_prod₀ hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · rw [← (eigen_eigenvalues_eigenIdx hAh _).1]
      exact (hA.eigenvalues_pos _).le
    · have := (minmax_poincare hAh X hX hB (i.cast hcard)).1
      refine (le_of_eq ?_).trans this
      congr 1

/-- `X'(I − A)X = I − X'AX` for `X'X = I`. -/
theorem minmax_one_sub_congr {ℓ : ℕ} (A : Matrix k k ℝ) (X : Matrix k (Fin ℓ) ℝ)
    (hX : Xᵀ * X = 1) : Xᵀ * (1 - A) * X = 1 - Xᵀ * A * X := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX]

/-- `I − diag(d) = diag(1 − d)`. -/
theorem minmax_one_sub_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    1 - diagonal d = diagonal fun i => 1 - d i := by
  ext a b
  by_cases h : a = b <;> simp [one_apply, h]

/-- Hansen, §A.15, p. 969, seventh bullet, corrected: for symmetric `A` with `I − A ≥ 0` and
`ℓ ≤ k`, `max_{X'X=I_ℓ} det(X'(I − A)X) = ∏ (1 − λ_{k−ℓ+j})` over the `ℓ` smallest eigenvalues,
attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. (Hansen assumes `A > 0`; the bound needs `I − A ≥ 0`.) -/
theorem minmax_det_one_sub_max {A : Matrix k k ℝ} (hA : A.IsHermitian) (hIA : (1 - A).PosSemidef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        (1 - hA.eigenvalues₀ j)) := by
  have hP : ∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), (1 - hA.eigenvalues₀ j) =
      ∏ j : Fin ℓ, (1 - hA.eigenvalues₀ (extremaShift hℓ j)) := by
    rw [extrema_filter_ge_eq_map hℓ, Finset.prod_map]
  rw [hP]
  obtain ⟨h1, -⟩ := extrema_eigvec_matrix hA _ (extremaShift hℓ).injective
  refine ⟨⟨_, h1, ?_⟩, ?_⟩
  · rw [minmax_one_sub_congr A _ h1, minmax_eigvec_diag hA _ (extremaShift hℓ).injective,
      minmax_one_sub_diagonal, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      have hAs := (loewner_isHermitian_iff A).mp hA
      rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_transpose, hAs,
        Matrix.mul_assoc]
    have hIB : (1 - Xᵀ * A * X).PosSemidef := by
      rw [← minmax_one_sub_congr A X hX]
      exact (theorem_A_4_1 (1 - A) X).1 hIA
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_one_sub_congr A X hX, minmax_det_one_sub hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · have h0 := hIB.dotProduct_mulVec_nonneg (eigenVec hB (i.cast hcard))
      rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, eigen_eigenVec_quad,
        eigen_eigenVec_dotProduct] at h0
      simpa using h0
    · have := (minmax_poincare hA X hX hB (i.cast hcard)).1
      have e : hA.eigenvalues₀ (extremaShift hℓ i) = hA.eigenvalues₀ ⟨Fintype.card k - ℓ +
          (i.cast hcard : ℕ), by have := i.isLt; simp; omega⟩ := by
        congr 1
      rw [e]
      linarith

/-- Hansen, §A.15, p. 969, eighth bullet, corrected: for symmetric `A` with `I − A ≥ 0` and
`ℓ ≤ k`, `min_{X'X=I_ℓ} det(X'(I − A)X) = ∏ (1 − λⱼ)` over the `ℓ` largest eigenvalues, attained
at `X = [h₁ ⋯ h_ℓ]`. -/
theorem minmax_det_one_sub_min {A : Matrix k k ℝ} (hA : A.IsHermitian) (hIA : (1 - A).PosSemidef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        (1 - hA.eigenvalues₀ j)) := by
  have hP : ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
      (1 - hA.eigenvalues₀ j) = ∏ j : Fin ℓ, (1 - hA.eigenvalues₀ (Fin.castLE hℓ j)) := by
    rw [extrema_filter_lt_eq_map hℓ, Finset.prod_map]
    rfl
  rw [hP]
  obtain ⟨h1, -⟩ := extrema_eigvec_matrix hA _ (Fin.castLE_injective hℓ)
  refine ⟨⟨_, h1, ?_⟩, ?_⟩
  · rw [minmax_one_sub_congr A _ h1, minmax_eigvec_diag hA _ (Fin.castLE_injective hℓ),
      minmax_one_sub_diagonal, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      have hAs := (loewner_isHermitian_iff A).mp hA
      rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_transpose, hAs,
        Matrix.mul_assoc]
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_one_sub_congr A X hX, minmax_det_one_sub hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · have h0 := hIA.dotProduct_mulVec_nonneg (eigenVec hA (Fin.castLE hℓ i))
      rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, eigen_eigenVec_quad,
        eigen_eigenVec_dotProduct] at h0
      simpa using h0
    · have := (minmax_poincare hA X hX hB (i.cast hcard)).2
      have e : hA.eigenvalues₀ (Fin.castLE hℓ i) = hA.eigenvalues₀ ⟨(i.cast hcard : ℕ),
          by have := i.isLt; simp; omega⟩ := by
        congr 1
      rw [e]
      linarith

/-! ### Generalised determinant extrema -/

/-- The change of variables `X = B^{-1/2}Y`: for `B > 0` and any function `F` of `X'AX`,
`{F(X'AX) : X'BX = I} = {F(Y'CY) : Y'Y = I}` with `C = B^{-1/2}AB^{-1/2}`. -/
theorem minmax_gen_transfer {B : Matrix k k ℝ} (hB : B.PosDef) (A : Matrix k k ℝ) {ℓ : ℕ}
    (F : Matrix (Fin ℓ) (Fin ℓ) ℝ → ℝ) :
    {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = F (Xᵀ * A * X)} =
      {q | ∃ Y : Matrix k (Fin ℓ) ℝ, Yᵀ * Y = 1 ∧ q = F (Yᵀ * genC hB A * Y)} := by
  obtain ⟨hSt, -, hTBT, hSu⟩ := geneig_sqrt_facts hB
  set T := (psdSqrt hB.isHermitian)⁻¹
  set S := psdSqrt hB.isHermitian
  have hT : Tᵀ = T := by rw [transpose_nonsing_inv, hSt]
  have key : ∀ (Y : Matrix k (Fin ℓ) ℝ) (M : Matrix k k ℝ),
      (T * Y)ᵀ * M * (T * Y) = Yᵀ * (T * M * T) * Y := by
    intro Y M
    rw [transpose_mul, hT]
    simp only [Matrix.mul_assoc]
  have hTS : ∀ X : Matrix k (Fin ℓ) ℝ, T * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul]
  ext q
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨S * X, ?_, ?_⟩
    · have e := key (S * X) B
      rw [hTS, hTBT, Matrix.mul_one] at e
      rw [← e, hX]
    · have e := key (S * X) A
      rw [hTS] at e
      rw [e]
      rfl
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨T * Y, by rw [key, hTBT, Matrix.mul_one, hY], by rw [key]; rfl⟩

/-- `B^{-1/2}AB^{-1/2} > 0` when `A > 0`. -/
theorem minmax_genC_posDef {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.PosDef) : (genC hB A).PosDef := by
  obtain ⟨hSt, -, -, hSu⟩ := geneig_sqrt_facts hB
  have hT : ((psdSqrt hB.isHermitian)⁻¹)ᵀ = (psdSqrt hB.isHermitian)⁻¹ := by
    rw [transpose_nonsing_inv, hSt]
  have hTu : IsUnit ((psdSqrt hB.isHermitian)⁻¹).det := by
    rw [det_nonsing_inv]; exact hSu.ringInverse
  have := (theorem_A_4_1 A (psdSqrt hB.isHermitian)⁻¹).2 hA
    ((basic_rank_eq_card_iff _).mpr (isUnit_iff_ne_zero.mp hTu))
  rwa [hT] at this

/-- Hansen, §A.15, p. 970 (generalised determinant extrema): for `A > 0`, `B > 0` and `ℓ ≤ k`,
`max_{X'BX=I_ℓ} det(X'AX) = μ₁⋯μ_ℓ` and `min = μ_{k−ℓ+1}⋯μₖ` (the generalised eigenvalues). -/
theorem minmax_gen_det {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ} (hA : A.PosDef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          genEig hB hA.isHermitian j) ∧
      IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
          genEig hB hA.isHermitian j) := by
  rw [minmax_gen_transfer hB A (fun M => M.det)]
  exact ⟨minmax_det_max (minmax_genC_posDef hB hA) hℓ, minmax_det_min (minmax_genC_posDef hB hA) hℓ⟩

/-- Hansen, §A.15, p. 969, seventh bullet as printed (under `A > 0` only) is false: for
`A = diag(3, 3, 1/2)`, `k = 3`, `ℓ = 2`, the claimed maximum `(1 − λ₂)(1 − λ₃) = −1` is exceeded
by `X = [e₁ e₂]`, which gives `det(X'(I − A)X) = 4`. -/
theorem minmax_det_one_sub_printed_false :
    ¬ ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef),
      IsGreatest {q | ∃ X : Matrix (Fin 3) (Fin 2) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) => 3 - 2 ≤ (j : ℕ)),
          (1 - hA.isHermitian.eigenvalues₀ j)) := by
  intro h
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![3, 3, 1 / 2] with hAdef
  have hApd : A.PosDef := by
    rw [hAdef, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hAh := hApd.isHermitian
  -- every eigenvalue is a diagonal entry
  have hmem : ∀ i, hAh.eigenvalues i = 3 ∨ hAh.eigenvalues i = 1 / 2 := by
    intro i
    have hv := eigen_mulVec_col hAh i
    have hne : (fun m => eigenH hAh m i) ≠ 0 := by
      intro h0
      have := eigen_col_dotProduct hAh i i
      rw [h0] at this
      simp at this
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    have := congrFun hv m
    simp only [hAdef, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    have e : ![(3 : ℝ), 3, 1 / 2] m = hAh.eigenvalues i := mul_right_cancel₀ hm this
    fin_cases m <;> simp at e <;> [left; left; right] <;> linarith
  have htr : ∑ i, hAh.eigenvalues i = 13 / 2 := by
    have := hAh.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this, hAdef, trace_diagonal, Fin.sum_univ_three]
    norm_num
  set l := hAh.eigenvalues₀ with hl
  have hmem₀ : ∀ j, l j = 3 ∨ l j = 1 / 2 := fun j => by
    rw [hl, ← (eigen_eigenvalues_eigenIdx hAh j).1]; exact hmem _
  have hsum₀ : l 0 + l 1 + l 2 = 13 / 2 := by
    rw [← htr, ← Equiv.sum_comp (eigenIdx (Fin 3))]
    simp only [(eigen_eigenvalues_eigenIdx hAh _).1]
    exact (Fin.sum_univ_three _).symm
  have h01 : l 1 ≤ l 0 := hAh.eigenvalues₀_antitone (by decide)
  have h12 : l 2 ≤ l 1 := hAh.eigenvalues₀_antitone (by decide)
  have hl1 : l 1 = 3 := by
    rcases hmem₀ 0 with h0 | h0 <;> rcases hmem₀ 1 with h1 | h1 <;>
      rcases hmem₀ 2 with h2 | h2 <;> linarith
  have hl2 : l 2 = 1 / 2 := by
    rcases hmem₀ 0 with h0 | h0 <;> rcases hmem₀ 1 with h1 | h1 <;>
      rcases hmem₀ 2 with h2 | h2 <;> linarith
  have hclaim := (h A hApd).2
  have hval : (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) => 3 - 2 ≤ (j : ℕ)),
      (1 - hApd.isHermitian.eigenvalues₀ j)) = -1 := by
    rw [Finset.prod_filter]
    change (∏ j : Fin 3, if 3 - 2 ≤ (j : ℕ) then 1 - l j else 1) = -1
    rw [Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    have e : (1 - l 1) * (1 - l 2) = -1 := by rw [hl1, hl2]; norm_num
    exact e
  set X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0] with hX
  have hXX : Xᵀ * X = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hX, mul_apply, Fin.sum_univ_three]
  have hdet : (Xᵀ * (1 - A) * X).det = 4 := by
    rw [det_fin_two]
    simp [hX, hAdef, mul_apply, Fin.sum_univ_three, Matrix.one_apply, diagonal_apply]
    norm_num
  have := hclaim ⟨X, hXX, hdet.symm⟩
  rw [hval] at this
  norm_num at this

/-- Hansen, §A.15, p. 970 (generalised Ky Fan, minimum): for symmetric `A`, `B > 0` and `ℓ ≤ k`,
`min_{X'BX=I_ℓ} tr(X'AX) = μ_{k−ℓ+1} + ⋯ + μₖ`. -/
theorem minmax_gen_kyFan_min {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        genEig hB hA j) := by
  rw [minmax_gen_transfer hB A (fun M => M.trace)]
  exact extrema_kyFan_min (geneig_genC_isHermitian hB hA) hℓ

/-- Hansen, §A.15, p. 970, the generalised `I − A` bullets, corrected: the matrix in the
determinant must be `B − A`, not `I − A`. For symmetric `A`, `B > 0` with `B − A ≥ 0` and
`ℓ ≤ k`, `max_{X'BX=I_ℓ} det(X'(B − A)X) = ∏(1 − μ_{k−ℓ+j})` and `min = ∏(1 − μⱼ)`. -/
theorem minmax_gen_det_one_sub {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (hBA : (B - A).PosSemidef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), (1 - genEig hB hA j)) ∧
      IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          (1 - genEig hB hA j)) := by
  have hC := geneig_genC_isHermitian hB hA
  have hset : {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det} =
      {q | ∃ Y : Matrix k (Fin ℓ) ℝ, Yᵀ * Y = 1 ∧ q = (Yᵀ * (1 - genC hB A) * Y).det} := by
    have e1 : {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det} =
        {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (1 - Xᵀ * A * X).det} := by
      ext q
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact ⟨X, hX, by rw [Matrix.mul_sub, Matrix.sub_mul, hX]⟩
      · rintro ⟨X, hX, rfl⟩
        exact ⟨X, hX, by rw [Matrix.mul_sub, Matrix.sub_mul, hX]⟩
    rw [e1, minmax_gen_transfer hB A (fun M => (1 - M).det)]
    ext q
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y, hY, by rw [minmax_one_sub_congr _ Y hY]⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y, hY, by rw [minmax_one_sub_congr _ Y hY]⟩
  have hIC : (1 - genC hB A).PosSemidef := by
    obtain ⟨hSt, -, hTBT, -⟩ := geneig_sqrt_facts hB
    have hT : ((psdSqrt hB.isHermitian)⁻¹)ᵀ = (psdSqrt hB.isHermitian)⁻¹ := by
      rw [transpose_nonsing_inv, hSt]
    have := (theorem_A_4_1 (B - A) (psdSqrt hB.isHermitian)⁻¹).1 hBA
    rw [hT, Matrix.mul_sub, Matrix.sub_mul, hTBT] at this
    exact this
  rw [hset]
  exact ⟨minmax_det_one_sub_max hC hIC hℓ, minmax_det_one_sub_min hC hIC hℓ⟩

/-- Hansen, §A.15, p. 970, the generalised `I − A` bullet as printed is false: for `k = ℓ = 1`,
`B = 2`, `A = 1`, the only feasible value of `det(x'(I − A)x)` is `0`, while the printed maximum
`1 − μ₁` equals `1/2` (`μ₁ = 1/2` solves `det(2μ − 1) = 0`). -/
theorem minmax_gen_det_one_sub_printed_false :
    ¬ ∀ (B A : Matrix (Fin 1) (Fin 1) ℝ) (hB : B.PosDef) (hA : A.IsHermitian),
      IsGreatest {q | ∃ X : Matrix (Fin 1) (Fin 1) ℝ, Xᵀ * B * X = 1 ∧
          q = (Xᵀ * (1 - A) * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card (Fin 1)) => Fintype.card (Fin 1) - 1 ≤ (j : ℕ)),
          (1 - genEig hB hA j)) := by
  intro h
  have hB : (!![(2 : ℝ)]).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext a b; fin_cases a; fin_cases b; simp
    · have : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; simpa using h0)
      simp [dotProduct, mulVec]
      have := mul_self_pos.mpr this
      nlinarith
  have hA : (!![(1 : ℝ)]).IsHermitian := by ext a b; fin_cases a; fin_cases b; simp
  obtain ⟨⟨X, -, hq⟩, -⟩ := h _ _ hB hA
  have hμ : (genEig hB hA 0 • !![(2 : ℝ)] - !![(1 : ℝ)]).det = 0 :=
    (geneig_det_eq_zero_iff hB hA _).mpr ⟨0, rfl⟩
  rw [det_unique] at hμ
  simp only [Fin.isValue, smul_of, smul_cons, smul_eq_mul, smul_empty, Fin.default_eq_zero,
    Matrix.sub_apply, of_apply, cons_val', cons_val_fin_one] at hμ
  have hμ' : genEig hB hA 0 = 1 / 2 := by linarith
  have hzero : (Xᵀ * (1 - !![(1 : ℝ)]) * X).det = 0 := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) - !![1] = 0 by ext a b; fin_cases a; fin_cases b; simp,
      Matrix.mul_zero, Matrix.zero_mul, det_unique]
    simp
  rw [hzero] at hq
  have hprod : (∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card (Fin 1)) => Fintype.card (Fin 1) - 1 ≤ (j : ℕ)),
      (1 - genEig hB hA j)) = 1 - genEig hB hA 0 := by
    rw [Finset.prod_filter]
    change (∏ j : Fin 1, if 1 - 1 ≤ (j : ℕ) then 1 - genEig hB hA j else 1) =
      1 - genEig hB hA 0
    rw [Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, le_refl, ↓reduceIte, Nat.sub_self]
    rfl
  rw [hprod, hμ'] at hq
  norm_num at hq

end Econometrics.MatrixAlgebra
