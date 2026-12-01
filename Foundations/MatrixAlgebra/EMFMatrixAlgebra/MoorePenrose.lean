/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Idempotent

/-!
# The Moore–Penrose inverse and generalised inverses

Hansen (2022), §A.6, p. 962 (definition, existence, uniqueness, the block example), Theorem A.4.7
(p. 965), §A.11 (`A⁻ = A` for symmetric idempotent `A`), and the generalised-inverse facts used
by Hansen's Hausman statistic (§9.15, p. 236). Mathlib has no pseudoinverse; this module is new
infrastructure.

* `IsMoorePenrose A X`: the four Penrose equations `AXA = A`, `XAX = X`, `(AX)' = AX`,
  `(XA)' = XA`. Uniqueness: `mp_unique`.
* Existence, via the spectral theorem: for symmetric `A`, `symPinv hA = HΛ⁻H'` with
  `Λ⁻ = diag(λᵢ⁻¹)` (`0⁻¹ = 0`) is the Moore–Penrose inverse (`theorem_A_4_7`); for general `A`,
  `pinv A = (A'A)⁻A'` (`mp_pinv_isMoorePenrose`).
* Examples: the block example `[A₁₁ 0; 0 0]⁻ = [A₁₁⁻¹ 0; 0 0]` (`mp_block_example`),
  `A⁻ = A` for symmetric idempotent `A` (`mp_idempotent`), `(aa')⁻ = aa'/(a'a)²`
  (`mp_vecMulVec`), and `A⁻ = A⁻¹` for nonsingular `A`.
* Generalised inverses `AGA = A` (`IsGenInverse`): `x'Gx` is the same for every generalised
  inverse when `x` lies in the column space of symmetric `A` (`mp_quadForm_invariant`).

Correction (Hansen, p. 236): `(VR(R'VR)⁻¹R'V)⁻ = R(R'VR)⁻¹R'` is false for the Moore–Penrose
inverse (`mp_hausman_printed_false`, with `V = diag(1, 2)`, `R = (1, 1)'`); `R(R'VR)⁻¹R'` is a
reflexive generalised inverse (`mp_hausman_reflexive`), and the Hausman quadratic form is the same
for it as for the Moore–Penrose inverse (`mp_hausman_quadForm`), so the statistic `H` is right.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Hansen, §A.6, p. 962: `X` is the Moore–Penrose generalised inverse of `A` when
`AXA = A`, `XAX = X`, and `AX` and `XA` are symmetric. -/
def IsMoorePenrose (A : Matrix m n ℝ) (X : Matrix n m ℝ) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A

/-- A generalised inverse (`{1}`-inverse) of `A`: `AGA = A`. -/
def IsGenInverse (A : Matrix m n ℝ) (G : Matrix n m ℝ) : Prop := A * G * A = A

omit [DecidableEq m] [DecidableEq n] in
/-- Hansen, §A.6, p. 962: the Moore–Penrose inverse is unique. -/
theorem mp_unique {A : Matrix m n ℝ} {X Y : Matrix n m ℝ} (hX : IsMoorePenrose A X)
    (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have e1 : X = X * A * Y := by
    calc X = X * (A * X) := by rw [← Matrix.mul_assoc, hX2]
      _ = X * (A * X)ᵀ := by rw [hX3]
      _ = X * ((A * Y * A) * X)ᵀ := by rw [hY1]
      _ = X * ((A * X)ᵀ * (A * Y)ᵀ) := by
          rw [show A * Y * A * X = (A * Y) * (A * X) by simp only [Matrix.mul_assoc],
            transpose_mul]
      _ = X * (A * X * (A * Y)) := by rw [hX3, hY3]
      _ = X * A * Y := by
          simp only [← Matrix.mul_assoc]
          rw [hX2]
  have e2 : Y = X * A * Y := by
    calc Y = (Y * A) * Y := by rw [hY2]
      _ = (Y * A)ᵀ * Y := by rw [hY4]
      _ = (Y * (A * X * A))ᵀ * Y := by rw [hX1]
      _ = ((X * A)ᵀ * (Y * A)ᵀ) * Y := by
          rw [show Y * (A * X * A) = (Y * A) * (X * A) by simp only [Matrix.mul_assoc],
            transpose_mul]
      _ = (X * A * (Y * A)) * Y := by rw [hX4, hY4]
      _ = X * A * Y := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Y A Y, hY2]
  rw [e1, ← e2]

/-- The Moore–Penrose inverse of a real symmetric matrix through its spectral decomposition,
`HΛ⁻H'` with `Λ⁻ = diag(λᵢ⁻¹)` (`0⁻¹ = 0`). -/
noncomputable def symPinv {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ

omit [Fintype n] [DecidableEq n] in
/-- `x x⁻¹ x = x` for every real `x`. -/
theorem mp_mul_inv_mul (x : ℝ) : x * x⁻¹ * x = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

omit [Fintype n] [DecidableEq n] in
/-- `x⁻¹ x x⁻¹ = x⁻¹` for every real `x`. -/
theorem mp_inv_mul_inv (x : ℝ) : x⁻¹ * x * x⁻¹ = x⁻¹ := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- The Penrose equations from a factorisation: if `A = HDH'` with `H'H = I`, `DED = D`,
`EDE = E` and `DE`, `ED` symmetric, then `HEH'` is the Moore–Penrose inverse of `A`. -/
theorem mp_of_decomp (A H D E : Matrix n n ℝ) (h₁ : Hᵀ * H = 1) (hAe : A = H * D * Hᵀ)
    (hDED : D * E * D = D) (hEDE : E * D * E = E) (hDE : (D * E)ᵀ = D * E)
    (hED : (E * D)ᵀ = E * D) : IsMoorePenrose A (H * E * Hᵀ) := by
  subst hAe
  have hH : ∀ X : Matrix n n ℝ, Hᵀ * (H * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hDED' : ∀ X : Matrix n n ℝ, D * (E * (D * X)) = D * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDED]
  have hEDE' : ∀ X : Matrix n n ℝ, E * (D * (E * X)) = E * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEDE]
  have eAX : H * D * Hᵀ * (H * E * Hᵀ) = H * (D * E) * Hᵀ := by
    simp only [Matrix.mul_assoc, hH]
  have eXA : H * E * Hᵀ * (H * D * Hᵀ) = H * (E * D) * Hᵀ := by
    simp only [Matrix.mul_assoc, hH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, hH, hDED']
  · simp only [Matrix.mul_assoc, hH, hEDE']
  · rw [eAX, transpose_mul, transpose_mul, transpose_transpose, hDE]
    simp only [Matrix.mul_assoc]
  · rw [eXA, transpose_mul, transpose_mul, transpose_transpose, hED]
    simp only [Matrix.mul_assoc]

/-- **Theorem A.4.7** (Hansen, p. 965): for real symmetric `A` (in the book `A ≥ 0` of rank `r`),
the Moore–Penrose inverse is `A⁻ = HΛ⁻H'` with `Λ⁻ = diag(λ₁⁻¹, …, λᵣ⁻¹, 0, …, 0)`: the
reciprocals of the nonzero eigenvalues and zeros elsewhere. -/
theorem theorem_A_4_7 {A : Matrix n n ℝ} (hA : A.IsHermitian) : IsMoorePenrose A (symPinv hA) :=
  mp_of_decomp A (eigenH hA) (diagonal hA.eigenvalues) (diagonal fun i => (hA.eigenvalues i)⁻¹)
    (eigen_H_orthonormal hA).1 (theorem_A_3 hA).1
    (by simp only [diagonal_mul_diagonal, mp_mul_inv_mul])
    (by simp only [diagonal_mul_diagonal, mp_inv_mul_inv])
    (by rw [diagonal_mul_diagonal, diagonal_transpose])
    (by rw [diagonal_mul_diagonal, diagonal_transpose])

/-- Hansen, Theorem A.4.7, p. 965: the diagonal of `Λ⁻` is zero exactly where `λᵢ = 0`, so the
number of nonzero entries of `Λ⁻` is `rank A`. -/
theorem mp_symPinv_diag_rank {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Fintype.card {i // (hA.eigenvalues i)⁻¹ ≠ 0} = A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_congr inv_eq_zero)

/-- `symPinv hA` is symmetric. -/
theorem mp_symPinv_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (symPinv hA)ᵀ = symPinv hA := by
  rw [symPinv, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- `A'A` is symmetric. -/
theorem mp_gram_isHermitian (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

/-- The Moore–Penrose inverse of a general real matrix, `A⁻ = (A'A)⁻A'`. -/
noncomputable def pinv (A : Matrix m n ℝ) : Matrix n m ℝ := symPinv (mp_gram_isHermitian A) * Aᵀ

omit [DecidableEq m] in
/-- Hansen, §A.6, p. 962: for any real matrix `A` the Moore–Penrose generalised inverse exists:
`pinv A = (A'A)⁻A'` satisfies the four Penrose equations. -/
theorem mp_pinv_isMoorePenrose (A : Matrix m n ℝ) : IsMoorePenrose A (pinv A) := by
  have hS := mp_gram_isHermitian A
  obtain ⟨s1, s2, -, s4⟩ := theorem_A_4_7 hS
  have hT : (symPinv hS)ᵀ = symPinv hS := mp_symPinv_transpose hS
  have hAM : Aᵀ * (A * (symPinv hS * (Aᵀ * A)) - A) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Aᵀ * A), s1, sub_self]
  have hAP : A * (symPinv hS * (Aᵀ * A)) = A := by
    have hMt : (A * (symPinv hS * (Aᵀ * A)) - A)ᵀ =
        (symPinv hS * (Aᵀ * A))ᵀ * Aᵀ - Aᵀ := by rw [transpose_sub, transpose_mul]
    have h0 : (A * (symPinv hS * (Aᵀ * A)) - A)ᴴ * (A * (symPinv hS * (Aᵀ * A)) - A) = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, hMt, Matrix.sub_mul,
        Matrix.mul_assoc (symPinv hS * (Aᵀ * A))ᵀ Aᵀ, hAM, Matrix.mul_zero, sub_zero]
    exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change A * (symPinv hS * Aᵀ) * A = A
    rw [Matrix.mul_assoc, Matrix.mul_assoc (symPinv hS) Aᵀ A]
    exact hAP
  · change symPinv hS * Aᵀ * A * (symPinv hS * Aᵀ) = symPinv hS * Aᵀ
    calc symPinv hS * Aᵀ * A * (symPinv hS * Aᵀ)
        = (symPinv hS * (Aᵀ * A) * symPinv hS) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = symPinv hS * Aᵀ := by rw [s2]
  · change (A * (symPinv hS * Aᵀ))ᵀ = A * (symPinv hS * Aᵀ)
    rw [transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  · change (symPinv hS * Aᵀ * A)ᵀ = symPinv hS * Aᵀ * A
    rw [Matrix.mul_assoc]
    exact s4

omit [DecidableEq m] in
/-- `pinv A` is the Moore–Penrose inverse: any `X` satisfying the Penrose equations equals it. -/
theorem mp_eq_pinv {A : Matrix m n ℝ} {X : Matrix n m ℝ} (hX : IsMoorePenrose A X) :
    X = pinv A :=
  mp_unique hX (mp_pinv_isMoorePenrose A)

/-- Hansen, §A.6, p. 962: the Moore–Penrose inverse of a nonsingular matrix is its inverse. -/
theorem mp_of_det_ne_zero (A : Matrix n n ℝ) (hA : A.det ≠ 0) : IsMoorePenrose A A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_nonsing_inv A hu, Matrix.one_mul]
  · rw [nonsing_inv_mul A hu, Matrix.one_mul]
  · rw [mul_nonsing_inv A hu, transpose_one]
  · rw [nonsing_inv_mul A hu, transpose_one]

omit [DecidableEq n] in
/-- Hansen, §A.6, p. 962, the example: if `A₁₁` is nonsingular,
`[A₁₁ 0; 0 0]⁻ = [A₁₁⁻¹ 0; 0 0]`. -/
theorem mp_block_example (A₁₁ : Matrix m m ℝ) (h₁₁ : A₁₁.det ≠ 0) :
    IsMoorePenrose (fromBlocks A₁₁ 0 0 (0 : Matrix n n ℝ)) (fromBlocks A₁₁⁻¹ 0 0 0) := by
  classical
  have hu : IsUnit A₁₁.det := isUnit_iff_ne_zero.mpr h₁₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, fromBlocks_transpose, mul_nonsing_inv A₁₁ hu,
      nonsing_inv_mul A₁₁ hu]

omit [DecidableEq n] in
/-- Hansen, §A.11, p. 966: a symmetric idempotent matrix is its own Moore–Penrose inverse,
`A⁻ = A`. -/
theorem mp_idempotent {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) :
    IsMoorePenrose A A := by
  have hsymm : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hAA, hsymm]

omit [DecidableEq n] in
/-- The Moore–Penrose inverse of a rank-one `aa'` (`a ≠ 0`) is `aa'/(a'a)²` (used for Hansen,
Exercise 13.26). -/
theorem mp_vecMulVec (a : n → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    IsMoorePenrose (vecMulVec a a) (((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) := by
  have hsq : vecMulVec a a * vecMulVec a a = (a ⬝ᵥ a) • vecMulVec a a := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hcube : vecMulVec a a * vecMulVec a a * vecMulVec a a =
      (a ⬝ᵥ a) ^ 2 • vecMulVec a a := by
    rw [hsq, Matrix.smul_mul, hsq, smul_smul, sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha),
      one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [Matrix.mul_smul, hsq, transpose_smul, transpose_smul, transpose_vecMulVec]
  · rw [Matrix.smul_mul, hsq, transpose_smul, transpose_smul, transpose_vecMulVec]

/-! ### Generalised inverses -/

omit [DecidableEq m] [DecidableEq n] in
/-- A Moore–Penrose inverse is a generalised inverse. -/
theorem mp_isGenInverse {A : Matrix m n ℝ} {X : Matrix n m ℝ} (hX : IsMoorePenrose A X) :
    IsGenInverse A X := hX.1

omit [DecidableEq n] in
/-- The quadratic form `x'Gx` does not depend on the generalised inverse `G` of a square `A` when
`x` lies in both the column space and the row space of `A`: if `x = Ay = A'z` then
`x'Gx = z'Ay`. -/
theorem mp_quadForm_invariant_general {A G : Matrix n n ℝ} (hG : IsGenInverse A G)
    (x y z : n → ℝ) (hy : x = A *ᵥ y) (hz : x = Aᵀ *ᵥ z) : x ⬝ᵥ (G *ᵥ x) = z ⬝ᵥ (A *ᵥ y) := by
  have e : x ⬝ᵥ (G *ᵥ x) = (Aᵀ *ᵥ z) ⬝ᵥ (G *ᵥ (A *ᵥ y)) := by rw [← hz, ← hy]
  rw [e, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hG]

omit [DecidableEq n] in
/-- Hansen, §9.15, p. 236 (the step behind the Hausman statistic): for symmetric `A` and `x` in
its column space, `x'Gx` is the same for every generalised inverse `G` of `A`. -/
theorem mp_quadForm_invariant {A : Matrix n n ℝ} (hA : Aᵀ = A) {G₁ G₂ : Matrix n n ℝ}
    (h₁ : IsGenInverse A G₁) (h₂ : IsGenInverse A G₂) (x : n → ℝ) (hx : ∃ y, x = A *ᵥ y) :
    x ⬝ᵥ (G₁ *ᵥ x) = x ⬝ᵥ (G₂ *ᵥ x) := by
  obtain ⟨y, rfl⟩ := hx
  have hz : A *ᵥ y = Aᵀ *ᵥ y := by rw [hA]
  rw [mp_quadForm_invariant_general h₁ _ y y rfl hz,
    mp_quadForm_invariant_general h₂ _ y y rfl hz]

omit [DecidableEq n] in
/-- Hansen, §9.15, p. 236: for `V > 0` and `R` with `R'VR` nonsingular, `R(R'VR)⁻¹R'` is a
reflexive generalised inverse of `A = VR(R'VR)⁻¹R'V`: `AGA = A` and `GAG = G`. -/
theorem mp_hausman_reflexive {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix n n ℝ)
    (R : Matrix n q ℝ) (hR : (Rᵀ * V * R).det ≠ 0) :
    IsGenInverse (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) (R * (Rᵀ * V * R)⁻¹ * Rᵀ) ∧
      R * (Rᵀ * V * R)⁻¹ * Rᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) * (R * (Rᵀ * V * R)⁻¹ * Rᵀ) =
        R * (Rᵀ * V * R)⁻¹ * Rᵀ := by
  have hu : IsUnit (Rᵀ * V * R).det := isUnit_iff_ne_zero.mpr hR
  have key : (Rᵀ * V * R)⁻¹ * (Rᵀ * V * R) = 1 := nonsing_inv_mul _ hu
  constructor
  · change V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * (R * (Rᵀ * V * R)⁻¹ * Rᵀ) *
        (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) = V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V
    calc _ = V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) *
          (Rᵀ * V * R)⁻¹ * Rᵀ * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, Matrix.mul_one, Matrix.mul_one]
  · calc _ = R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) *
          (Rᵀ * V * R)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, Matrix.mul_one, Matrix.mul_one]

/-- Hansen, §9.15, p. 236, as printed: "(VR(R'VR)⁻¹R'V)⁻ = R(R'VR)⁻¹R'" with `⁻` the
Moore–Penrose inverse is false: for `V = diag(1, 2)` and `R = (1, 1)'` the product `AG` is not
symmetric. -/
theorem mp_hausman_printed_false :
    ¬ ∀ (V : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 1) ℝ), V.PosDef →
      (Rᵀ * V * R).det ≠ 0 →
      IsMoorePenrose (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) (R * (Rᵀ * V * R)⁻¹ * Rᵀ) := by
  intro h
  set V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2] with hVdef
  set R : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1] with hRdef
  have hRVR : Rᵀ * V * R = !![3] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, R, mul_apply, Fin.sum_univ_two, diagonal_apply]
    norm_num
  have hinv : (Rᵀ * V * R)⁻¹ = !![1 / 3] := by
    rw [hRVR]
    apply inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hVpd : V.PosDef := by
    rw [hVdef, posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  have hdet : (Rᵀ * V * R).det ≠ 0 := by
    rw [hRVR]
    simp
  have h3 := (h V R hVpd hdet).2.2.1
  rw [hinv] at h3
  have e := congrFun (congrFun h3 0) 1
  simp [V, R, mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct] at e
  norm_num at e

/-- Hansen, §9.15, p. 236: the Hausman quadratic form is unaffected — for symmetric `V`, `x` in
the column space of `A = VR(R'VR)⁻¹R'V`, `x'R(R'VR)⁻¹R'x = x'A⁻x` with `A⁻` the
Moore–Penrose inverse. -/
theorem mp_hausman_quadForm {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix n n ℝ)
    (hV : Vᵀ = V) (R : Matrix n q ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (x : n → ℝ)
    (hx : ∃ y, x = (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ y) :
    x ⬝ᵥ ((R * (Rᵀ * V * R)⁻¹ * Rᵀ) *ᵥ x) =
      x ⬝ᵥ (pinv (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ x) := by
  have hsymm : (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V)ᵀ = V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
    simp only [transpose_mul, transpose_transpose, hV, transpose_nonsing_inv, Matrix.mul_assoc]
  exact mp_quadForm_invariant hsymm (mp_hausman_reflexive V R hR).1
    (mp_pinv_isMoorePenrose _).1 x hx

end Econometrics.MatrixAlgebra
