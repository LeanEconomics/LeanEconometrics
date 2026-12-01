/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Loewner

/-!
# Extrema of quadratic forms: Rayleigh quotients and Ky Fan

Hansen (2022), §A.15, p. 969, first four bullets: for real symmetric `A` with ordered eigenvalues
`λ₁ ≥ ⋯ ≥ λₖ` (Mathlib's `eigenvalues₀`) and ordered eigenvectors `hⱼ` (`eigenVec`),

* `max_{x'x=1} x'Ax = max_x x'Ax/x'x = λ₁`, attained at `h₁` (`extrema_rayleigh_max`), and
  `min = λₖ` at `hₖ` (`extrema_rayleigh_min`);
* Ky Fan: `max_{X'X=I_ℓ} tr(X'AX) = λ₁ + ⋯ + λ_ℓ`, attained at `[h₁ ⋯ h_ℓ]`
  (`extrema_kyFan_max`), and `min = λ_{k−ℓ+1} + ⋯ + λₖ` at the last `ℓ` eigenvectors
  (`extrema_kyFan_min`); with the unnormalised form `tr((X'X)⁻¹X'AX)` over full-column-rank `X`
  (`extrema_kyFan_ratio`).

The book cites Magnus and Neudecker (2019, Thm 11.13); the proofs here are self-contained:
`tr(X'AX) = ∑ᵢ λᵢ wᵢ` with weights `wᵢ = ((H'X)(H'X)')ᵢᵢ ∈ [0, 1]` summing to `ℓ` (the diagonal
of a symmetric idempotent matrix, `extrema_diag_le_one`), and an elementary rearrangement bound
(`extrema_weighted_sum_le`, `extrema_weighted_sum_ge`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `x'x > 0` for `x ≠ 0`. -/
theorem extrema_dot_self_pos {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- The basic Rayleigh bounds: if every eigenvalue lies in `[lo, hi]` then
`lo·x'x ≤ x'Ax ≤ hi·x'x`. -/
theorem extrema_quad_bounds {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hA.eigenvalues i) (hhi : ∀ i, hA.eigenvalues i ≤ hi) :
    lo * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ hi * (x ⬝ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)

/-- Every eigenvalue lies between the smallest and the largest ordered eigenvalue. -/
theorem extrema_eigenvalues_le {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (hk : 0 < Fintype.card k) (i : k) :
    hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ hA.eigenvalues i ∧
      hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, hk⟩ := by
  obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
  rw [(eigen_eigenvalues_eigenIdx hA j).1]
  exact ⟨hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)),
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩

/-- Hansen, §A.15, p. 969, first bullet: `max_{x'x=1} x'Ax = max_{x≠0} x'Ax/x'x = λ₁`, with
solution `x = h₁`. -/
theorem extrema_rayleigh_max {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)} (hA.eigenvalues₀ ⟨0, hk⟩) ∧
      (∀ x : k → ℝ, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x) ≤ hA.eigenvalues₀ ⟨0, hk⟩) ∧
      eigenVec hA ⟨0, hk⟩ ⬝ᵥ eigenVec hA ⟨0, hk⟩ = 1 ∧
      eigenVec hA ⟨0, hk⟩ ⬝ᵥ (A *ᵥ eigenVec hA ⟨0, hk⟩) = hA.eigenvalues₀ ⟨0, hk⟩ := by
  have hb := fun x => (extrema_quad_bounds hA x _ _ (fun i => (extrema_eigenvalues_le hA hk i).1)
    (fun i => (extrema_eigenvalues_le hA hk i).2)).2
  have hv1 : eigenVec hA ⟨0, hk⟩ ⬝ᵥ eigenVec hA ⟨0, hk⟩ = 1 := by
    simp [eigen_eigenVec_dotProduct]
  refine ⟨⟨⟨_, hv1, (eigen_eigenVec_quad hA _).symm⟩, ?_⟩, ?_, hv1, eigen_eigenVec_quad hA _⟩
  · rintro q ⟨x, hx, rfl⟩
    have := hb x
    rwa [hx, mul_one] at this
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := extrema_dot_self_pos hx
    rw [div_le_iff₀ hpos]
    exact hb x

/-- Hansen, §A.15, p. 969, second bullet: `min_{x'x=1} x'Ax = min_{x≠0} x'Ax/x'x = λₖ`, with
solution `x = hₖ`. -/
theorem extrema_rayleigh_min {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsLeast {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)}
        (hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩) ∧
      (∀ x : k → ℝ, x ≠ 0 →
        hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x)) ∧
      eigenVec hA ⟨Fintype.card k - 1, by omega⟩ ⬝ᵥ
          (A *ᵥ eigenVec hA ⟨Fintype.card k - 1, by omega⟩) =
        hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ := by
  have hb := fun x => (extrema_quad_bounds hA x _ _ (fun i => (extrema_eigenvalues_le hA hk i).1)
    (fun i => (extrema_eigenvalues_le hA hk i).2)).1
  have hv1 : eigenVec hA ⟨Fintype.card k - 1, by omega⟩ ⬝ᵥ
      eigenVec hA ⟨Fintype.card k - 1, by omega⟩ = 1 := by
    simp [eigen_eigenVec_dotProduct]
  refine ⟨⟨⟨_, hv1, (eigen_eigenVec_quad hA _).symm⟩, ?_⟩, ?_, eigen_eigenVec_quad hA _⟩
  · rintro q ⟨x, hx, rfl⟩
    have := hb x
    rwa [hx, mul_one] at this
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := extrema_dot_self_pos hx
    rw [le_div_iff₀ hpos]
    exact hb x

/-! ### Ky Fan -/

/-- The first `ℓ` indices of `Fin m` number `ℓ`. -/
theorem extrema_card_filter_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    (Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ)).card = ℓ := by
  have : Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ) =
      Finset.univ.map (Fin.castLEEmb hℓ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h
      exact ⟨⟨j, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The rearrangement bound behind Ky Fan: for decreasing `λ` and weights `wⱼ ∈ [0, 1]` with
`∑ wⱼ = ℓ`, `∑ⱼ λⱼwⱼ ≤ λ₁ + ⋯ + λ_ℓ`. -/
theorem extrema_weighted_sum_le {m ℓ : ℕ} (hℓ : ℓ ≤ m) (lam : Fin m → ℝ) (hlam : Antitone lam)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hsum : ∑ j, w j = ℓ) :
    ∑ j, lam j * w j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ), lam j := by
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · subst h0
    have hw : ∀ j, w j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp (by simpa using hsum) j
        (Finset.mem_univ j)
      exact this
    simp [hw]
  · set t := lam ⟨ℓ - 1, by omega⟩
    have hind : ∑ j : Fin m, (if (j : ℕ) < ℓ then (1 : ℝ) else 0) = ℓ := by
      rw [← Finset.sum_filter, Finset.sum_const, extrema_card_filter_lt hℓ, nsmul_eq_mul,
        mul_one]
    have hterm : ∀ j : Fin m, lam j * w j ≤
        (if (j : ℕ) < ℓ then lam j else 0) + t * (w j - if (j : ℕ) < ℓ then 1 else 0) := by
      intro j
      split_ifs with hj
      · have : t ≤ lam j := hlam (Fin.mk_le_mk.mpr (by omega))
        nlinarith [hw1 j]
      · have : lam j ≤ t := hlam (Fin.mk_le_mk.mpr (by omega))
        nlinarith [hw0 j]
    calc ∑ j, lam j * w j
        ≤ ∑ j : Fin m, ((if (j : ℕ) < ℓ then lam j else 0) +
            t * (w j - if (j : ℕ) < ℓ then 1 else 0)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ), lam j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hind,
          sub_self, mul_zero, add_zero, Finset.sum_filter]

/-- The lower rearrangement bound: for decreasing `λ` and weights `wⱼ ∈ [0, 1]` with
`∑ wⱼ = ℓ`, `∑ⱼ λⱼwⱼ ≥ λ_{m−ℓ+1} + ⋯ + λₘ`. -/
theorem extrema_weighted_sum_ge {m ℓ : ℕ} (hℓ : ℓ ≤ m) (lam : Fin m → ℝ) (hlam : Antitone lam)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hsum : ∑ j, w j = ℓ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)), lam j ≤ ∑ j, lam j * w j := by
  have h := extrema_weighted_sum_le (Nat.sub_le m ℓ) lam hlam (fun j => 1 - w j)
    (fun j => by linarith [hw1 j]) (fun j => by linarith [hw0 j])
    (by rw [Finset.sum_sub_distrib, hsum]; simp [Nat.cast_sub hℓ])
  have hsplit : ∑ j, lam j = ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < m - ℓ), lam j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)), lam j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < m - ℓ)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

omit [DecidableEq k] in
/-- The diagonal of a symmetric idempotent matrix lies in `[0, 1]`. -/
theorem extrema_diag_le_one {P : Matrix k k ℝ} (hP : P.IsHermitian) (hPP : P * P = P) (i : k) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  classical
  have h1 := eq_A_5 hP hPP (Pi.single i 1)
  have h0 := (idem_posSemidef hP hPP).diag_nonneg (i := i)
  refine ⟨h0, ?_⟩
  simpa [mulVec_single, dotProduct_single] using h1

/-- Ky Fan's identity: for `X'X = I_ℓ`, `tr(X'AX) = ∑ᵢ λᵢ wᵢ` with
`wᵢ = ∑ⱼ (H'X)ᵢⱼ² ∈ [0, 1]` and `∑ᵢ wᵢ = ℓ`. -/
theorem extrema_trace_weights {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    (Xᵀ * A * X).trace = ∑ i, hA.eigenvalues i * ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ∧
      (∀ i, 0 ≤ ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ∧ ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ≤ 1) ∧
      ∑ i, ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 = ℓ := by
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hA
  set Y := (eigenH hA)ᵀ * X with hY
  have hYY : Yᵀ * Y = 1 := by
    rw [hY, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (eigenH hA),
      h₂, Matrix.one_mul, hX]
  have hdiag : ∀ i, (Y * Yᵀ) i i = ∑ j, Y i j ^ 2 := by
    intro i
    simp [mul_apply, sq]
  have hP : (Y * Yᵀ).IsHermitian := by
    rw [loewner_isHermitian_iff, transpose_mul, transpose_transpose]
  have hPP : Y * Yᵀ * (Y * Yᵀ) = Y * Yᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hYY, Matrix.one_mul]
  refine ⟨?_, fun i => by rw [← hdiag]; exact extrema_diag_le_one hP hPP i, ?_⟩
  · have hAe := (theorem_A_3 hA).1
    calc (Xᵀ * A * X).trace
        = (Xᵀ * (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ) * X).trace := by
          rw [← hAe]
      _ = (Yᵀ * diagonal hA.eigenvalues * Y).trace := by
          rw [hY, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = ∑ i, hA.eigenvalues i * ∑ j, Y i j ^ 2 := by
          simp only [trace, diag, mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  · have := congrArg trace hYY
    rw [trace_mul_comm, trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag]
    exact Finset.sum_congr rfl fun i _ => (hdiag i).symm

omit [DecidableEq k] in
/-- A diagonal entry of `X'AX` is the quadratic form in the corresponding column of `X`. -/
theorem extrema_quad_entry {l : Type*} (A : Matrix k k ℝ) (X : Matrix k l ℝ)
    (j : l) : (Xᵀ * A * X) j j = (fun a => X a j) ⬝ᵥ (A *ᵥ fun a => X a j) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The matrix of selected ordered eigenvectors `X = [h_{f(1)} ⋯ h_{f(ℓ)}]` (for injective `f`)
satisfies `X'X = I_ℓ` and `tr(X'AX) = ∑ⱼ λ_{f(j)}`. -/
theorem extrema_eigvec_matrix {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (f : Fin ℓ → Fin (Fintype.card k)) (hf : Function.Injective f) :
    (Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * (Matrix.of fun i j => eigenVec hA (f j) i) = 1 ∧
      ((Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * A *
        (Matrix.of fun i j => eigenVec hA (f j) i)).trace = ∑ j, hA.eigenvalues₀ (f j) := by
  constructor
  · ext a b
    rw [mul_apply, one_apply]
    have := eigen_eigenVec_dotProduct hA (f a) (f b)
    simp only [hf.eq_iff] at this
    rw [← this]
    rfl
  · simp only [trace, diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extrema_quad_entry]
    exact eigen_eigenVec_quad hA (f j)

/-- The first `ℓ` indices of `Fin m` are the image of `Fin ℓ`. -/
theorem extrema_filter_lt_eq_map {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ) = Finset.univ.map (Fin.castLEEmb hℓ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  constructor
  · intro h
    exact ⟨⟨j, h⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.isLt

/-- The shift `j ↦ m − ℓ + j` of `Fin ℓ` onto the last `ℓ` indices of `Fin m`. -/
def extremaShift {m ℓ : ℕ} (hℓ : ℓ ≤ m) : Fin ℓ ↪ Fin m :=
  ⟨fun j => ⟨m - ℓ + j, by have := j.isLt; omega⟩, by
    intro a b h
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

omit [Fintype k] [DecidableEq k] in
/-- The value of the shift. -/
theorem extrema_extremaShift_val {m ℓ : ℕ} (hℓ : ℓ ≤ m) (j : Fin ℓ) :
    ((extremaShift hℓ j : Fin m) : ℕ) = m - ℓ + j := rfl

/-- The last `ℓ` indices of `Fin m` are the image of `Fin ℓ` under `j ↦ m − ℓ + j`. -/
theorem extrema_filter_ge_eq_map {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)) =
      Finset.univ.map (extremaShift hℓ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    refine ⟨⟨j - (m - ℓ), by omega⟩, Fin.ext ?_⟩
    rw [extrema_extremaShift_val]
    simp only
    omega
  · rintro ⟨i, rfl⟩
    rw [extrema_extremaShift_val]
    omega

/-- Ky Fan's two bounds for any `X'X = I_ℓ`. -/
theorem extrema_kyFan_bounds {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j ≤ (Xᵀ * A * X).trace ∧
      (Xᵀ * A * X).trace ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          hA.eigenvalues₀ j := by
  obtain ⟨htr, hw, hsum⟩ := extrema_trace_weights hA X hX
  set w := fun i => ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 with hwdef
  have htr' : (Xᵀ * A * X).trace = ∑ j, hA.eigenvalues₀ j * w (eigenIdx k j) := by
    rw [htr, ← Equiv.sum_comp (eigenIdx k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(eigen_eigenvalues_eigenIdx hA j).1]
  have hsum' : ∑ j, w (eigenIdx k j) = ℓ := by
    rw [Equiv.sum_comp (eigenIdx k) w]
    exact hsum
  rw [htr']
  exact ⟨extrema_weighted_sum_ge hℓ _ hA.eigenvalues₀_antitone _ (fun j => (hw _).1)
      (fun j => (hw _).2) hsum',
    extrema_weighted_sum_le hℓ _ hA.eigenvalues₀_antitone _ (fun j => (hw _).1)
      (fun j => (hw _).2) hsum'⟩

/-- Hansen, §A.15, p. 969, third bullet (Ky Fan): for `ℓ ≤ k`,
`max_{X'X=I_ℓ} tr(X'AX) = λ₁ + ⋯ + λ_ℓ`, attained at `X = [h₁ ⋯ h_ℓ]`. -/
theorem extrema_kyFan_max {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        hA.eigenvalues₀ j) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := extrema_eigvec_matrix hA (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
    refine ⟨_, h1, ?_⟩
    rw [h2, extrema_filter_lt_eq_map hℓ, Finset.sum_map]
    rfl
  · rintro q ⟨X, hX, rfl⟩
    exact (extrema_kyFan_bounds hA hℓ X hX).2

/-- Hansen, §A.15, p. 969, fourth bullet (Ky Fan): for `ℓ ≤ k`,
`min_{X'X=I_ℓ} tr(X'AX) = λ_{k−ℓ+1} + ⋯ + λₖ`, attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. -/
theorem extrema_kyFan_min {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := extrema_eigvec_matrix hA (extremaShift hℓ) (extremaShift hℓ).injective
    refine ⟨_, h1, ?_⟩
    rw [h2, extrema_filter_ge_eq_map hℓ, Finset.sum_map]
  · rintro q ⟨X, hX, rfl⟩
    exact (extrema_kyFan_bounds hA hℓ X hX).1

/-- Hansen, §A.15, p. 969, the unnormalised Ky Fan forms: for `X` with `X'X` nonsingular,
`tr((X'X)⁻¹X'AX)` lies between the sums of the bottom and the top `ℓ` eigenvalues (and the
bounds are attained by the normalised maximisers of `extrema_kyFan_max`/`min`). -/
theorem extrema_kyFan_ratio {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) (X : Matrix k (Fin ℓ) ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j ≤ ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace ∧
      ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          hA.eigenvalues₀ j := by
  have hinj : Function.Injective X.mulVec := by
    intro a b hab
    apply (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hX)))
    rw [← mulVec_mulVec, ← mulVec_mulVec, hab]
  have hS : (Xᵀ * X).PosDef := by
    have := (theorem_A_4_1 (1 : Matrix k k ℝ) X).2 PosDef.one
      ((loewner_rank_eq_card_iff_injective X).mpr hinj)
    simpa using this
  set R := psdSqrt hS.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = Xᵀ * X := loewner_sqrt_mul_self hS.posSemidef
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr (loewner_sqrt_det_ne_zero hS)
  set Y := X * R⁻¹ with hY
  have hYY : Yᵀ * Y = 1 := by
    rw [hY, transpose_mul, transpose_nonsing_inv, hRt, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ,
      ← hRR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul R hRu, Matrix.one_mul,
      mul_nonsing_inv R hRu]
  have htr : ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace = (Yᵀ * A * Y).trace := by
    rw [hY, ← hRR, Matrix.mul_inv_rev, transpose_mul, transpose_nonsing_inv, hRt]
    rw [show R⁻¹ * R⁻¹ * (Xᵀ * A * X) = R⁻¹ * (R⁻¹ * (Xᵀ * A * X)) by
      rw [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact extrema_kyFan_bounds hA hℓ Y hYY

end Econometrics.MatrixAlgebra
