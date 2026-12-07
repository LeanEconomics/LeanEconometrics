import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Loewner
import HAYLargeSampleTheory.Setup
import EMFAsymptotics.CLT
import EMFAsymptotics.Slutsky
import HAYFiniteSampleOLS.Partitioned
import HAYFiniteSampleOLS.Moments
import HAYMultipleEquationGMM.CommonCoefficients
import HAYMultipleEquationGMM.SUR
import HAYLargeSampleTheory.Instance
import HAYMultipleEquationGMM.Exercises
import HAYSingleEquationGMM.Homoskedasticity
import HAYMultipleEquationGMM.FIVE
import HAYSingleEquationGMM.Testing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.ConditionalExpectation
import HAYMultipleEquationGMM.Instance
import EMFSamplingDistributions.CondExpIndep
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The within transformation

Hayashi, *Econometrics* (2000), §5.1, p. 327, and Analytical Exercise 2 (pp. 352–355).

The periods (equations) of the panel are an arbitrary finite type `ι` with `M = card ι`
elements. The *within* (group-mean) transformation is the annihilator of `1_M`,
`Q = I_M − 1_M(1_M'1_M)⁻¹1_M' = I_M − (1/M)1_M1_M'` (5.1.10) (`withinQ`). We prove that `Q` is
F1's annihilator `annMat` of the column of ones (`eq_5_1_10`), that it is symmetric and
idempotent with `Q1_M = 0`, `1_M'Q = 0`, trace and rank `M − 1`, and that `Qy` is the vector of
deviations from the group mean (5.1.11) (`eq_5_1_11`); its null space is spanned by `1_M`.

The key matrix fact of Analytical Exercise 2 is (11): if `C` is `M × (M − 1)` of full column
rank with `C'1_M = 0` (condition (8)), then `C(C'C)⁻¹C' = Q` (`exercise_5_2_11`). We prove it
for any column index type `κ` with `card κ + 1 = M`: `P = C(C'C)⁻¹C'` satisfies `PQ = QP = P`,
so `Q − P` is symmetric idempotent with trace `(M − 1) − (M − 1) = 0`, hence zero. Exercise
2(a) (the first-difference matrix and `Q` with its last column dropped satisfy (8):
`exercise_5_2_a_diff`, `exercise_5_2_a_trunc`) and 2(i) (invariance under `C ↦ CA`:
`exercise_5_2_i`) are proved here as well.
-/

namespace Hayashi.PanelData

open Matrix Econometrics.MatrixAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hayashi, p. 327: the vector of ones `1_M` as an `M × 1` matrix. -/
def onesCol (ι : Type*) : Matrix ι Unit ℝ := Matrix.of fun _ _ => 1

/-- Hayashi, (5.1.10), p. 327: the `M × M` matrix `1_M1_M'` of ones. -/
def onesMat (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- Hayashi, **(5.1.10)**, p. 327: the within transformation `Q = I_M − (1/M)1_M1_M'`, the
annihilator associated with `1_M`. -/
noncomputable def withinQ (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • onesMat ι

/-- The entries of `Q`: `q_mh = δ_mh − 1/M`. -/
theorem within_Q_apply (m h : ι) :
    withinQ ι m h = (if m = h then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [withinQ, onesMat, Matrix.one_apply]

omit [DecidableEq ι] in
/-- `(1_M1_M')(1_M1_M') = M·1_M1_M'`. -/
theorem within_onesMat_mul_self : onesMat ι * onesMat ι = (Fintype.card ι : ℝ) • onesMat ι := by
  ext m h
  simp [onesMat, Matrix.mul_apply]

/-- `Q` is symmetric. -/
theorem within_Q_transpose : (withinQ ι)ᵀ = withinQ ι := by
  ext m h
  rw [transpose_apply, within_Q_apply, within_Q_apply]
  by_cases hmh : m = h
  · subst hmh; rfl
  · simp [hmh, Ne.symm hmh]

/-- `Q` is idempotent. -/
theorem within_Q_idem : withinQ ι * withinQ ι = withinQ ι := by
  by_cases hc : (Fintype.card ι : ℝ) = 0
  · simp [withinQ, hc]
  · simp only [withinQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, within_onesMat_mul_self, smul_smul]
    rw [inv_mul_cancel₀ hc, one_smul, sub_self, smul_zero, sub_zero]

/-- Hayashi, **(5.1.11)**, p. 327: `Qy` is the vector of deviations from the group mean,
`(Qy)ₘ = yₘ − ȳ` with `ȳ = (1/M)Σₘ yₘ`. -/
theorem eq_5_1_11 (v : ι → ℝ) (m : ι) :
    (withinQ ι *ᵥ v) m = v m - (∑ h, v h) / Fintype.card ι := by
  rw [withinQ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [onesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
  ring

/-- Hayashi, p. 330: `Q1_M = 0`. -/
theorem within_Q_mulVec_one [Nonempty ι] : withinQ ι *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext m
  rw [eq_5_1_11]
  simp [hc]

/-- Hayashi, p. 334: `1_M'Q = 0'`. -/
theorem within_vecMul_Q_one [Nonempty ι] : (fun _ => (1 : ℝ)) ᵥ* withinQ ι = 0 := by
  rw [← Matrix.mulVec_transpose, within_Q_transpose, within_Q_mulVec_one]

/-- `Q(1_M1_M') = 0`. -/
theorem within_Q_mul_onesMat [Nonempty ι] : withinQ ι * onesMat ι = 0 := by
  ext m h
  have := congrFun (within_Q_mulVec_one (ι := ι)) m
  simpa [onesMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- `(1_M1_M')Q = 0`. -/
theorem within_onesMat_mul_Q [Nonempty ι] : onesMat ι * withinQ ι = 0 := by
  have h := congrArg Matrix.transpose (within_Q_mul_onesMat (ι := ι))
  rwa [Matrix.transpose_mul, within_Q_transpose, show (onesMat ι)ᵀ = onesMat ι from rfl,
    Matrix.transpose_zero] at h

/-- Hayashi, **(5.1.10)**, p. 327: `Q = I_M − 1_M(1_M'1_M)⁻¹1_M'` is F1's annihilator of the
column of ones. -/
theorem eq_5_1_10 [Nonempty ι] : withinQ ι = annMat (onesCol ι) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hg : (onesCol ι)ᵀ * onesCol ι = Matrix.of fun _ _ => (Fintype.card ι : ℝ) := by
    ext a b
    simp [onesCol, Matrix.mul_apply]
  have hinv : ((onesCol ι)ᵀ * onesCol ι)⁻¹ = Matrix.of fun _ _ => (Fintype.card ι : ℝ)⁻¹ := by
    rw [hg]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    simp [Matrix.mul_apply, hc]
  rw [annMat, projMat, hinv, withinQ]
  congr 1
  ext m h
  simp [onesCol, onesMat, Matrix.mul_apply]

omit [DecidableEq ι] in
/-- `1_M'1_M = M` is nonsingular (as a `1 × 1` matrix) when `M ≥ 1`. -/
theorem within_onesCol_gram [Nonempty ι] : ((onesCol ι)ᵀ * onesCol ι).det ≠ 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Matrix.det_unique]
  simp [onesCol, Matrix.mul_apply, hc]

/-- `tr Q = M − 1`. -/
theorem within_Q_trace [Nonempty ι] : (withinQ ι).trace = Fintype.card ι - 1 := by
  rw [eq_5_1_10, idem_trace_annMat _ within_onesCol_gram]
  simp

/-- `rank Q = M − 1` (rank equals trace for symmetric idempotent matrices). -/
theorem within_Q_rank [Nonempty ι] : ((withinQ ι).rank : ℝ) = Fintype.card ι - 1 := by
  rw [eq_5_1_10, idem_rank_annMat _ within_onesCol_gram]
  simp

/-- `Q` is positive semi-definite. -/
theorem within_Q_posSemidef [Nonempty ι] : (withinQ ι).PosSemidef := by
  rw [eq_5_1_10]
  exact (idem_projMat_annMat_posSemidef _ within_onesCol_gram).2

/-- `Q ≠ 0` when `M ≥ 2`. -/
theorem within_Q_ne_zero (h2 : 2 ≤ Fintype.card ι) : withinQ ι ≠ 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨m⟩ := hne
  intro h0
  have h := congrFun (congrFun h0 m) m
  rw [within_Q_apply, Matrix.zero_apply] at h
  simp only [↓reduceIte, sub_eq_zero] at h
  have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  have : (Fintype.card ι : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hc
  linarith

/-- The null space of `Q` is spanned by `1_M`: `Qv = 0` iff `v` is constant. -/
theorem within_Q_mulVec_eq_zero_iff [Nonempty ι] (v : ι → ℝ) :
    withinQ ι *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ => c := by
  constructor
  · intro h
    refine ⟨(∑ h, v h) / Fintype.card ι, funext fun m => ?_⟩
    have := congrFun h m
    rw [eq_5_1_11, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · rintro ⟨c, rfl⟩
    have e : (fun _ : ι => c) = c • (fun _ : ι => (1 : ℝ)) := by ext; simp
    rw [e, Matrix.mulVec_smul, within_Q_mulVec_one, smul_zero]

/-- `Qv = v` iff the entries of `v` sum to zero. -/
theorem within_Q_mulVec_eq_self_iff [Nonempty ι] (v : ι → ℝ) :
    withinQ ι *ᵥ v = v ↔ ∑ h, v h = 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · intro h
    obtain ⟨m⟩ := ‹Nonempty ι›
    have := congrFun h m
    rw [eq_5_1_11] at this
    have h2 : (∑ h, v h) / Fintype.card ι = 0 := by linarith
    rwa [div_eq_zero_iff, or_iff_left hc] at h2
  · intro h
    ext m
    rw [eq_5_1_11, h, zero_div, sub_zero]

/-! ### Analytical Exercise 2: `C(C'C)⁻¹C' = Q` -/

omit [DecidableEq ι] in
/-- A symmetric idempotent matrix with zero trace is zero. -/
theorem within_eq_zero_of_idem_trace {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hAA : A * A = A)
    (htr : A.trace = 0) : A = 0 := by
  have hsum : ∑ i, ∑ j, A i j ^ 2 = 0 := by
    have h1 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hA j) i
      rw [transpose_apply] at this
      rw [← this, sq]
    rw [← h1, hAA, htr]
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).1 hsum i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).1 hi j
    (Finset.mem_univ _)
  simpa using hij

/-- Hayashi, Analytical Exercise 2, **(11)**, p. 353: if `C` (`M × (M − 1)`) has full column rank
and `C'1_M = 0` (condition (8)), then `C(C'C)⁻¹C' = Q`. The column index is any finite type
`κ` with `card κ + 1 = M`. -/
theorem exercise_5_2_11 {κ : Type*} [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι) : projMat C = withinQ ι := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hJC : onesMat ι * C = 0 := by
    ext m j
    have := congrFun h1 j
    simpa [onesMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hCJ : Cᵀ * onesMat ι = 0 := by
    have h := congrArg Matrix.transpose hJC
    rwa [Matrix.transpose_mul, show (onesMat ι)ᵀ = onesMat ι from rfl,
      Matrix.transpose_zero] at h
  set P := projMat C with hP
  have hPQ : P * withinQ ι = P := by
    rw [hP, projMat, withinQ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_assoc (C * _), hCJ, Matrix.mul_zero, smul_zero, sub_zero]
  have hQP : withinQ ι * P = P := by
    rw [hP, projMat, withinQ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJC, Matrix.zero_mul, Matrix.zero_mul, smul_zero,
      sub_zero]
  have hPP : P * P = P := idem_projMat_idempotent C hC
  have hR : (withinQ ι - P)ᵀ = withinQ ι - P := by
    rw [Matrix.transpose_sub, within_Q_transpose, hP, idem_projMat_transpose]
  have hRR : (withinQ ι - P) * (withinQ ι - P) = withinQ ι - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, within_Q_idem, hQP, hPQ, hPP]
    abel
  have htr : (withinQ ι - P).trace = 0 := by
    rw [Matrix.trace_sub, within_Q_trace, hP, idem_trace_projMat C hC]
    have : (Fintype.card ι : ℝ) = Fintype.card κ + 1 := by exact_mod_cast hcard.symm
    rw [this]
    ring
  have := within_eq_zero_of_idem_trace hR hRR htr
  exact (sub_eq_zero.1 this).symm

omit [DecidableEq ι] in
/-- Hayashi, Analytical Exercise 2(i), p. 355: if `C` satisfies (8) and `A` is nonsingular, then
`B = CA` satisfies (8), and `B(B'B)⁻¹B' = C(C'C)⁻¹C'`, so nothing in the exercise depends on the
choice of `C`. -/
theorem exercise_5_2_i {κ : Type*} [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (A : Matrix κ κ ℝ)
    (hA : A.det ≠ 0) :
    ((C * A)ᵀ * (C * A)).det ≠ 0 ∧ (C * A)ᵀ *ᵥ (fun _ => (1 : ℝ)) = 0 ∧
      projMat (C * A) = projMat C := by
  refine ⟨?_, ?_, idem_projMat_mul_right C A hA⟩
  · rw [Matrix.transpose_mul, show Aᵀ * Cᵀ * (C * A) = Aᵀ * (Cᵀ * C) * A by
      simp only [Matrix.mul_assoc], Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hA hC) hA
  · rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-! ### Analytical Exercise 2(a): two matrices satisfying (8) -/

/-- Hayashi, Analytical Exercise 2, p. 352: the `M × (M − 1)` matrix of first differences
(column `j` has `−1` in row `j` and `1` in row `j + 1`), with `M = n + 1`. -/
def firstDiff (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j.succ then 1 else 0) - (if i = j.castSucc then 1 else 0)

/-- The first-difference matrix applied to `v`, through the zero-padded sequence `u`. -/
theorem within_firstDiff_mulVec (n : ℕ) (v : Fin n → ℝ) (j : Fin n) :
    (firstDiff n *ᵥ v) j.succ = v j - (if h : (j : ℕ) + 1 < n then v ⟨j + 1, h⟩ else 0) := by
  simp only [firstDiff, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun b _ hb => by
        have hne : ¬ j.succ = b.succ := fun h => hb (Fin.succ_injective _ h).symm
        simp only [hne, ↓reduceIte]) (by simp)]
    simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨j + 1, h⟩ (fun b _ hb => by
          have hne : ¬ j.succ = b.castSucc := fun hc => hb (by
            ext
            have := congrArg Fin.val hc
            have h1 : (b.castSucc : ℕ) = b := rfl
            have h2 : ((⟨j + 1, h⟩ : Fin n) : ℕ) = j + 1 := rfl
            have h3 : (j.succ : ℕ) = j + 1 := rfl
            omega)
          simp only [hne, ↓reduceIte]) (by simp)]
      have he : j.succ = (⟨j + 1, h⟩ : Fin n).castSucc := by ext; simp
      simp [he]
    · refine Finset.sum_eq_zero fun b _ => ?_
      have hne : ¬ j.succ = b.castSucc := fun hc => by
        have := congrArg Fin.val hc
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        have := b.isLt
        omega
      simp only [hne, ↓reduceIte]

/-- The first entry of the first-difference transform is `−v₀`. -/
theorem within_firstDiff_mulVec_zero (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (firstDiff (n + 1) *ᵥ v) 0 = -v 0 := by
  simp only [firstDiff, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero fun b _ => by
      have hne : ¬ (0 : Fin (n + 2)) = b.succ := (Fin.succ_ne_zero b).symm
      simp only [hne, ↓reduceIte],
    Finset.sum_eq_single (0 : Fin (n + 1)) (fun b _ hb => by
      have hne : ¬ (0 : Fin (n + 2)) = b.castSucc := fun hc => hb (by
        ext
        have := congrArg Fin.val hc
        simp only [Fin.val_zero, Fin.val_castSucc] at this
        simp only [Fin.val_zero]
        omega)
      simp only [hne, ↓reduceIte]) (by simp)]
  simp

/-- Hayashi, Analytical Exercise 2(a), p. 352: the first-difference matrix satisfies (8): it has
full column rank and `C'1_M = 0`. -/
theorem exercise_5_2_a_diff (n : ℕ) :
    ((firstDiff n)ᵀ * firstDiff n).det ≠ 0 ∧
      (firstDiff n)ᵀ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [idem_gram_det_ne_zero_iff, loewner_rank_eq_card_iff_injective]
    suffices h : ∀ v, firstDiff n *ᵥ v = 0 → v = 0 by
      intro v w hvw
      exact sub_eq_zero.1 (h _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
    intro v hv'
    cases n with
    | zero => exact funext fun j => j.elim0
    | succ n =>
      -- `v j = 0` by induction on `j`
      have key : ∀ j : ℕ, (hj : j < n + 1) → v ⟨j, hj⟩ = 0 := by
        intro j
        induction j with
        | zero =>
          intro hj
          have := congrFun hv' 0
          rw [within_firstDiff_mulVec_zero, Pi.zero_apply, neg_eq_zero] at this
          exact this
        | succ j ih =>
          intro hj
          have := congrFun hv' (Fin.succ ⟨j, by omega⟩)
          rw [within_firstDiff_mulVec, Pi.zero_apply] at this
          simp only [hj, ↓reduceDIte, ih (by omega), zero_sub, neg_eq_zero] at this
          exact this
      exact funext fun j => key j j.isLt
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, firstDiff, Matrix.of_apply,
      mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply, sub_self]

/-- Hayashi, Analytical Exercise 2, p. 352: `Q` with its last column dropped. -/
noncomputable def truncQ (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => withinQ (Fin (n + 1)) i j.castSucc

/-- `Q` with its last column dropped, applied to `v`, is `Q` applied to `v` padded with a zero. -/
theorem within_truncQ_mulVec (n : ℕ) (v : Fin n → ℝ) :
    truncQ n *ᵥ v = withinQ (Fin (n + 1)) *ᵥ Fin.snoc v 0 := by
  ext i
  simp only [truncQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]

/-- Hayashi, Analytical Exercise 2(a), p. 352: `Q` with its last column dropped satisfies (8). -/
theorem exercise_5_2_a_trunc (n : ℕ) :
    ((truncQ n)ᵀ * truncQ n).det ≠ 0 ∧ (truncQ n)ᵀ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [idem_gram_det_ne_zero_iff, loewner_rank_eq_card_iff_injective]
    suffices h : ∀ v, truncQ n *ᵥ v = 0 → v = 0 by
      intro v w hvw
      exact sub_eq_zero.1 (h _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
    intro v hv'
    rw [within_truncQ_mulVec, within_Q_mulVec_eq_zero_iff] at hv'
    obtain ⟨c, hc⟩ := hv'
    have hlast := congrFun hc (Fin.last n)
    rw [Fin.snoc_last] at hlast
    ext j
    have := congrFun hc j.castSucc
    rw [Fin.snoc_castSucc, ← hlast] at this
    exact this
  · ext j
    have := congrFun (within_vecMul_Q_one (ι := Fin (n + 1))) j.castSucc
    simpa [truncQ, Matrix.mulVec, Matrix.vecMul, dotProduct] using this

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Large-sample theory of the fixed-effects estimator

Hayashi, *Econometrics* (2000), §5.2, pp. 330–336, and §5.3, p. 340: the estimator (5.2.4) and
its sampling error (5.2.5), and the asymptotic theory behind Propositions 5.1, 5.3 and 5.4.

The sample is i.i.d. across individuals `i` (F4's `RandomSample` of an observation `Xᵢ` in an
arbitrary measurable space `O`). The transformed regressors `F̃ᵢ = F̃(Xᵢ)` (`M × #β`) and the
transformed errors `η̃ᵢ = η̃(Xᵢ)` are measurable functions of the observation, and
`ỹᵢ = F̃ᵢβ + η̃ᵢ` (5.2.1). This covers the balanced panel (`F̃ = QF`, `η̃ = Qη`, Proposition 5.1)
and the unbalanced panel (`F̃ = QᵢFᵢ` with the annihilator of the selection vector, Proposition
5.4) at once. The fixed-effects estimator is `β̂ = ((1/n)Σ F̃ᵢ'F̃ᵢ)⁻¹(1/n)Σ F̃ᵢ'ỹᵢ` (`feEstT`).

Proved, by Kolmogorov's strong law and the Lindeberg–Levy central limit theorem (F4):
* the sampling identity `(1/n)ΣF̃ᵢ'ỹᵢ = ((1/n)ΣF̃ᵢ'F̃ᵢ)β + (1/n)ΣF̃ᵢ'η̃ᵢ` and (5.2.5)
  (`feasy_sampling`, `eq_5_2_5_generic`);
* consistency when `E(F̃ᵢ'η̃ᵢ) = 0` and `E(F̃ᵢ'F̃ᵢ)` is nonsingular (`feasy_consistent`);
* asymptotic normality with `Avar(β̂) = [E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹` (5.2.23)
  (`feasy_normal`); the middle matrix need only be positive semi-definite;
* the plim of `(1/n)Σ(aᵢ − Bᵢdₙ)(aᵢ − Bᵢdₙ)'` when `dₙ →p 0` (`feasy_resid_plim`), which gives
  the consistency of `V̂` (5.2.9) (`feasy_plim_Vhat`) and of the robust estimate (5.2.24)
  (`feasy_robust_avar`), and of the homoskedastic estimate (5.2.8) (`feasy_homo_avar`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι p O : Type*} [Fintype ι] [Fintype p]
  [DecidableEq p] [MeasurableSpace O]

/-! ### The estimator -/

/-- `F̃ᵢ'v` as a Euclidean vector. -/
noncomputable def feFv (F : Matrix ι p ℝ) (v : ι → ℝ) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 (Fᵀ *ᵥ v)

/-- Hayashi, (5.2.4), p. 330: `(1/n)Σᵢ F̃ᵢ'F̃ᵢ`. -/
noncomputable def feSFF (Ft : ℕ → Ω → Matrix ι p ℝ) (n : ℕ) (ω : Ω) : Matrix p p ℝ :=
  sampleMeanMat (fun i ω => (Ft i ω)ᵀ * Ft i ω) n ω

/-- Hayashi, (5.2.4), p. 330: `(1/n)Σᵢ F̃ᵢ'ỹᵢ`. -/
noncomputable def feSFy (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ p :=
  sampleMean (fun i ω => feFv (Ft i ω) (yt i ω)) n ω

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator on transformed data,
`β̂ = ((1/n)Σᵢ F̃ᵢ'F̃ᵢ)⁻¹(1/n)Σᵢ F̃ᵢ'ỹᵢ` (`0` if the matrix is singular). -/
noncomputable def feEstT (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ p :=
  mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft yt n ω)

/-- `E(F̃ᵢ'F̃ᵢ)`. -/
noncomputable def feA (P : Measure Ω) (FO : O → Matrix ι p ℝ) (X : ℕ → Ω → O) :
    Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, ((FO (X 0 ω))ᵀ * FO (X 0 ω)) a b ∂P

/-- `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)`. -/
noncomputable def feS (P : Measure Ω) (FO : O → Matrix ι p ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a *
    feFv (FO (X 0 ω)) (eO (X 0 ω)) b ∂P

/-! ### Algebra -/

omit [DecidableEq p] in
omit [Fintype p] in
/-- Coordinates of `F'v`. -/
theorem feasy_feFv_apply (F : Matrix ι p ℝ) (v : ι → ℝ) (a : p) :
    feFv F v a = ∑ m, F m a * v m := by
  simp [feFv, Matrix.mulVec, dotProduct]

omit [DecidableEq p] in
/-- `F'(Fβ + η) = (F'F)β + F'η`. -/
theorem feasy_feFv_add (F : Matrix ι p ℝ) (β : EuclideanSpace ℝ p) (e : ι → ℝ) :
    feFv F (F *ᵥ β.ofLp + e) = mulVecE (Fᵀ * F) β + feFv F e := by
  simp only [feFv, mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rfl

omit [Fintype ι] [DecidableEq p] in
omit mΩ in
/-- The sample mean of `Mᵢβ` is `((1/n)ΣMᵢ)β`. -/
theorem feasy_sampleMean_mulVecE {q : Type*} [Fintype q] (M : ℕ → Ω → Matrix q p ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    sampleMean (fun i ω => mulVecE (M i ω) β) n ω = mulVecE (sampleMeanMat M n ω) β := by
  ext a
  simp only [sampleMean, sampleMeanMat, mulVecE, PiLp.smul_apply, smul_eq_mul,
    Matrix.smul_mulVec, Matrix.sum_mulVec, WithLp.ofLp_toLp]
  rw [WithLp.ofLp_sum]
  simp [Finset.sum_apply]

omit [Fintype ι] [Fintype p] [DecidableEq p] in
omit mΩ in
/-- The sample mean of a sum. -/
theorem feasy_sampleMean_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleMean (fun i ω => Y i ω + Z i ω) n ω = sampleMean Y n ω + sampleMean Z n ω := by
  simp [sampleMean, Finset.sum_add_distrib, smul_add]

omit [DecidableEq p] in
omit mΩ in
/-- Hayashi, (5.2.1)–(5.2.5), p. 331: with `ỹᵢ = F̃ᵢβ + η̃ᵢ`,
`(1/n)ΣF̃ᵢ'ỹᵢ = ((1/n)ΣF̃ᵢ'F̃ᵢ)β + (1/n)ΣF̃ᵢ'η̃ᵢ`. -/
theorem feasy_sampling (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    feSFy Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω =
      mulVecE (feSFF Ft n ω) β + feSFy Ft et n ω := by
  simp only [feSFy, feasy_feFv_add, feasy_sampleMean_add, feasy_sampleMean_mulVecE, feSFF]

omit mΩ in
/-- Hayashi, **(5.2.5)**, p. 331: the sampling error
`β̂ − β = ((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹(1/n)ΣF̃ᵢ'η̃ᵢ` on samples with `ΣF̃ᵢ'F̃ᵢ` nonsingular. -/
theorem eq_5_2_5_generic (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) (hA : (feSFF Ft n ω).det ≠ 0) :
    feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β =
      mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft et n ω) := by
  rw [feEstT, feasy_sampling]
  ext a
  simp [mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]

omit mΩ in
/-- The decomposition `β̂ − β = Â⁻¹ḡ + (Â⁻¹Â − I)β`, valid on every sample. -/
theorem feasy_decomp (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β =
      mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft et n ω) +
        mulVecE ((feSFF Ft n ω)⁻¹ * feSFF Ft n ω - 1) β := by
  rw [feEstT, feasy_sampling]
  ext a
  simp only [mulVecE, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add,
    Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.sub_apply]
  ring

/-! ### Limits -/

omit [Fintype ι] [DecidableEq p] in
/-- `A(cv) = c(Av)`. -/
theorem feasy_mulVecE_smul (A : Matrix ι p ℝ) (c : ℝ) (v : EuclideanSpace ℝ p) :
    mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit [Fintype ι] [DecidableEq p] in
/-- `ω ↦ A(ω)v(ω)` is measurable. -/
theorem feasy_measurable_mulVec {q : Type*} {A : Ω → Matrix q p ℝ} (hA : Measurable A)
    {v : Ω → p → ℝ} (hv : Measurable v) : Measurable fun ω => A ω *ᵥ v ω := by
  refine measurable_pi_iff.2 fun m => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun a _ => hA.eval_matrix.mul ((measurable_pi_apply a).comp hv)

omit [DecidableEq p] in
omit [Fintype p] in
/-- `F̃ᵢ'F̃ᵢ` is a measurable function of the observation. -/
theorem feasy_measurable_FF {FO : O → Matrix ι p ℝ} (hF : Measurable FO) :
    Measurable fun o => (FO o)ᵀ * FO o :=
  setup_measurable_matMul (Measurable.of_eval_matrix _ fun _ _ => hF.eval_matrix) hF

omit [DecidableEq p] [Fintype p] in
/-- `F̃ᵢ'η̃ᵢ` is a measurable function of the observation. -/
theorem feasy_measurable_Fv [Finite p] {FO : O → Matrix ι p ℝ} (hF : Measurable FO)
    {eO : O → ι → ℝ} (he : Measurable eO) : Measurable fun o => feFv (FO o) (eO o) := by
  have := Fintype.ofFinite p
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine measurable_pi_iff.2 fun a => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun m _ =>
    (hF.eval_matrix).mul ((measurable_pi_apply m).comp he)

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The entries of `F̃'F̃` are integrable when the products `f̃ₘₐf̃ₕᵦ` are. -/
theorem feasy_integrable_FF {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P) (a b : p) :
    Integrable (fun ω => ((FO (X 0 ω))ᵀ * FO (X 0 ω)) a b) P := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact integrable_finsetSum _ fun m _ => hFF m a b

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The coordinates of `F̃'η̃` are integrable when the products `f̃ₘₐη̃ₘ` are. -/
theorem feasy_integrable_Fv {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (a : p) : Integrable (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω)) a) P := by
  simp only [feasy_feFv_apply]
  exact integrable_finsetSum _ fun m _ => hFe m a

omit [DecidableEq p] in
omit [Fintype p] in
/-- `(1/n)ΣF̃ᵢ'F̃ᵢ →p E(F̃ᵢ'F̃ᵢ)` (Kolmogorov's strong law, element by element). -/
theorem feasy_plim_SFF {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P) :
    PlimMat P (feSFF (fun i ω => FO (X i ω))) (feA P FO X) := fun a b =>
  (lln_matrix hX (M := fun o => (FO o)ᵀ * FO o)
    (fun _ _ => (feasy_measurable_FF hF).eval_matrix) (feasy_integrable_FF hFF) a b).2

omit [DecidableEq p] in
/-- `(1/n)ΣF̃ᵢ'η̃ᵢ →p E(F̃ᵢ'η̃ᵢ)`. -/
theorem feasy_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P) :
    TendstoInMeasure P (feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω))) atTop
      (fun _ => ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) :=
  (theorem_6_2 hX (feasy_measurable_Fv hF he)
    (Integrable.of_eval_piLp fun a => feasy_integrable_Fv hFe a)).1

omit [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Under the orthogonality `E(F̃ᵢ'η̃ᵢ) = 0` the mean vanishes. -/
theorem feasy_mean_zero {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0) :
    ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
  ext a
  have hint := Integrable.of_eval_piLp (μ := P) fun a => feasy_integrable_Fv hFe a
  rw [show (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) a =
      ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P from
    clt_integral_euclidean_apply hint a, horth a]
  rfl

/-- **Consistency** of the fixed-effects estimator (Hayashi, Propositions 5.1(a), 5.3(a) and
5.4, pp. 331, 336, 340): for an i.i.d. sample with `E(F̃ᵢ'η̃ᵢ) = 0` and `E(F̃ᵢ'F̃ᵢ)`
nonsingular, `β̂ →p β`. -/
theorem feasy_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω))) atTop (fun _ => β) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have hAn := feasy_plim_SFF hX hF hFF
  have hg := feasy_plim_gbar hX hF he hFe
  rw [feasy_mean_zero hFe horth] at hg
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv hAn hA) hg
  have h2 := setup_plim_inv_mul_sub hAn hA (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, feasy_decomp]
  · ext a
    simp [mulVecE]

omit [DecidableEq p] in
omit [Fintype p] in
/-- `(1/n)ΣF̃ᵢ'F̃ᵢ` is measurable. -/
theorem feasy_measurable_SFF {X : ℕ → Ω → O} (hX : ∀ i, Measurable (X i))
    {FO : O → Matrix ι p ℝ} (hF : Measurable FO) (n : ℕ) :
    Measurable (feSFF (fun i ω => FO (X i ω)) n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [feSFF, lln_sampleMeanMat_apply]
  exact randomSample_measurable_sampleMean
    (fun i => ((feasy_measurable_FF hF).eval_matrix).comp (hX i)) n

/-- The fixed-effects estimator is measurable. -/
theorem feasy_measurable_est {X : ℕ → Ω → O} (hX : ∀ i, Measurable (X i))
    {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {yt : ℕ → Ω → ι → ℝ}
    (hy : ∀ i, Measurable (yt i)) (n : ℕ) :
    Measurable (feEstT (fun i ω => FO (X i ω)) yt n) := by
  have hv : ∀ i, Measurable fun ω => feFv (FO (X i ω)) (yt i ω) := fun i => by
    have h := feasy_measurable_Fv (O := O × (ι → ℝ)) (FO := fun o => FO o.1) (eO := fun o => o.2)
      (hF.comp measurable_fst) measurable_snd
    exact h.comp ((hX i).prodMk (hy i))
  exact setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
    (feasy_measurable_SFF hX hF n)).prodMk (randomSample_measurable_sampleMean hv n))

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- `E(F̃'F̃)` is symmetric. -/
theorem feasy_feA_transpose (P : Measure Ω) (FO : O → Matrix ι p ℝ) (X : ℕ → Ω → O) :
    (feA P FO X)ᵀ = feA P FO X := by
  ext a b
  simp only [feA, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
  exact integral_congr_ae (ae_of_all _ fun ω => Finset.sum_congr rfl fun m _ => mul_comm _ _)

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- With `E(F̃'η̃) = 0` the covariance matrix of `F̃'η̃` is `E(F̃'η̃η̃'F̃)`. -/
theorem feasy_covMat_eq {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0) :
    covMat P (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω))) = feS P FO eO X := by
  ext a b
  simp only [covMat, feS, Matrix.of_apply, horth, sub_zero]

/-- **Asymptotic normality** of the fixed-effects estimator (Hayashi, Propositions 5.1(a),
5.3(a) and 5.4, (5.2.23), pp. 331, 336, 340): for an i.i.d. sample with `E(F̃ᵢ'η̃ᵢ) = 0`,
`E(F̃ᵢ'F̃ᵢ)` nonsingular and `E‖F̃ᵢ'η̃ᵢ‖² < ∞`,
`√n(β̂ − β) →d N(0, [E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹)`. -/
theorem feasy_normal {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hL : MemLp (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω))) 2 P)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P FO X)⁻¹ * feS P FO eO X * (feA P FO X)⁻¹)) := by
  have hY : RandomSample P (fun i ω => feFv (FO (X i ω)) (eO (X i ω))) :=
    hX.comp (feasy_measurable_Fv hF he)
  have hmean : ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
    ext a
    have hint := hL.integrable one_le_two
    rw [clt_integral_euclidean_apply hint a, horth a]
    rfl
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (feS P FO eO X)) := by
    have h := theorem_6_3 hY hL
    beta_reduce at h
    rw [hmean, feasy_covMat_eq horth] at h
    simp only [sub_zero] at h
    unfold feSFy
    exact h
  have hS : (feS P FO eO X).PosSemidef := by
    rw [← feasy_covMat_eq horth]
    exact clt_covMat_posSemidef hL
  have hAn := feasy_plim_SFF hX hF hFF
  have hAi := cmt_plimMat_inv hAn hA
  have hgm : ∀ n, Measurable (feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n) :=
    fun n => randomSample_measurable_sampleMean hY.measurable n
  have hAim : ∀ n, Measurable fun ω => (feSFF (fun i ω => FO (X i ω)) n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (feasy_measurable_SFF hX.measurable hF n)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (feSFF (fun i ω => FO (X i ω)) n ω)⁻¹
      (√(n : ℝ) • feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω)) P := fun n => by
    have h2 : Measurable fun ω =>
        √(n : ℝ) • feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω :=
      (hgm n).fun_const_smul _
    exact (setup_measurable_mulVecE.comp ((hAim n).prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hAi hm
  rw [Matrix.transpose_nonsing_inv, feasy_feA_transpose] at h1
  have h2 := setup_plim_inv_mul_sub hAn hA (fun n => √(n : ℝ)) β
  have hyt : ∀ i, Measurable fun ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω) := fun i =>
    (feasy_measurable_mulVec (hF.comp (hX.measurable i)) measurable_const).add
      (he.comp (hX.measurable i))
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β)) P := fun n => by
    have h3 := feasy_measurable_est hX.measurable hF hyt n
    exact ((h3.sub measurable_const).fun_const_smul _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hYm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, feasy_decomp, smul_add, feasy_mulVecE_smul]
  abel

/-! ### Residual second moments -/

/-- The stacked vector `wᵢ = (aᵢ, vec Bᵢ)`. -/
def feW {q r : Type*} (a : q → ℝ) (B : Matrix q r ℝ) : q ⊕ (q × r) → ℝ :=
  Sum.elim a fun c => B c.1 c.2

/-- The selection-and-shift matrix `L(d)` with `L(d)wᵢ = aᵢ − Bᵢd`. -/
def feL {q r : Type*} [DecidableEq q] (d : r → ℝ) : Matrix q (q ⊕ (q × r)) ℝ :=
  Matrix.of fun j c => Sum.elim (fun j' => if j = j' then 1 else 0)
    (fun c' => if j = c'.1 then -d c'.2 else 0) c

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- `L(d)w = a − Bd`. -/
theorem feasy_feL_mulVec {q r : Type*} [Fintype q] [Fintype r] [DecidableEq q] (d : r → ℝ)
    (a : q → ℝ) (B : Matrix q r ℝ) : feL d *ᵥ feW a B = a - B *ᵥ d := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [feL, feW, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib, mul_comm]

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- `L(0)ML(0)'` picks the `(a, a)` block. -/
theorem feasy_feL_zero {q r : Type*} [Fintype q] [Fintype r] [DecidableEq q]
    (M : Matrix (q ⊕ (q × r)) (q ⊕ (q × r)) ℝ) :
    feL (0 : r → ℝ) * M * (feL (0 : r → ℝ))ᵀ = Matrix.of fun j l => M (Sum.inl j) (Sum.inl l) := by
  ext j l
  simp [feL, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply]

/-- **Residual second moments**: for an i.i.d. sample of `(aᵢ, Bᵢ)` with finite second moments
and `dₙ →p 0`, `(1/n)Σᵢ(aᵢ − Bᵢdₙ)(aᵢ − Bᵢdₙ)' →p E(aᵢaᵢ')`. -/
theorem feasy_resid_plim {q r : Type*} [Finite q] [Fintype r]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O} (hX : RandomSample P X)
    {aO : O → q → ℝ} (ha : Measurable aO) {BO : O → Matrix q r ℝ} (hB : Measurable BO)
    (haa : ∀ j l, Integrable (fun ω => aO (X 0 ω) j * aO (X 0 ω) l) P)
    (hab : ∀ j l b, Integrable (fun ω => aO (X 0 ω) j * BO (X 0 ω) l b) P)
    (hbb : ∀ j a l b, Integrable (fun ω => BO (X 0 ω) j a * BO (X 0 ω) l b) P)
    {d : ℕ → Ω → r → ℝ} (hd : ∀ b, TendstoInMeasure P (fun n ω => d n ω b) atTop (fun _ => 0)) :
    PlimMat P (fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ range n,
        vecMulVec (aO (X i ω) - BO (X i ω) *ᵥ d n ω) (aO (X i ω) - BO (X i ω) *ᵥ d n ω))
      (Matrix.of fun j l => ∫ ω, aO (X 0 ω) j * aO (X 0 ω) l ∂P) := by
  classical
  have := Fintype.ofFinite q
  have hwm : Measurable fun o => feW (aO o) (BO o) := by
    refine measurable_pi_iff.2 fun c => ?_
    rcases c with j | ⟨j, b⟩
    · exact (measurable_pi_apply j).comp ha
    · exact hB.eval_matrix
  have hM : ∀ c c', Measurable fun o => vecMulVec (feW (aO o) (BO o)) (feW (aO o) (BO o)) c c' :=
    fun c c' => ((measurable_pi_apply c).comp hwm).mul ((measurable_pi_apply c').comp hwm)
  have hint : ∀ c c', Integrable (fun ω => vecMulVec (feW (aO (X 0 ω)) (BO (X 0 ω)))
      (feW (aO (X 0 ω)) (BO (X 0 ω))) c c') P := by
    intro c c'
    simp only [vecMulVec_apply]
    rcases c with j | ⟨j, a⟩ <;> rcases c' with l | ⟨l, b⟩
    · exact haa j l
    · exact hab j l b
    · simpa [feW, mul_comm] using hab l j a
    · exact hbb j a l b
  have hWW : PlimMat P (sampleMeanMat (fun i ω => vecMulVec (feW (aO (X i ω)) (BO (X i ω)))
      (feW (aO (X i ω)) (BO (X i ω)))))
      (Matrix.of fun c c' => ∫ ω, vecMulVec (feW (aO (X 0 ω)) (BO (X 0 ω)))
        (feW (aO (X 0 ω)) (BO (X 0 ω))) c c' ∂P) := fun c c' =>
    (lln_matrix hX (M := fun o => vecMulVec (feW (aO o) (BO o)) (feW (aO o) (BO o)))
      (fun c c' => hM c c') hint c c').2
  have hL : PlimMat P (fun n ω => feL (q := q) (d n ω)) (feL (0 : r → ℝ)) := by
    intro j c
    rcases c with j' | ⟨j', b⟩
    · simp only [feL, Matrix.of_apply, Sum.elim_inl]
      exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
    · simp only [feL, Matrix.of_apply, Sum.elim_inr]
      by_cases hj : j = j'
      · simp only [hj, ↓reduceIte, Pi.zero_apply, neg_zero]
        have := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
          (tendsto_const_nhds (x := (-1 : ℝ)))) (hd b)
        simpa using this
      · simp only [hj, ↓reduceIte]
        exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hLt : PlimMat P (fun n ω => (feL (q := q) (d n ω))ᵀ) (feL (0 : r → ℝ))ᵀ :=
    fun c j => hL j c
  have h := cmt_plimMat_mul (cmt_plimMat_mul hL hWW) hLt
  rw [feasy_feL_zero] at h
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [sampleMeanMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, Matrix.vecMul_transpose, feasy_feL_mulVec]
  · exact Eventually.of_forall fun _ => by simp [vecMulVec_apply, feW]

/-! ### Estimating the asymptotic variance -/

/-- The fixed-effects residuals `η̂ᵢ = ỹᵢ − F̃ᵢβ̂` (Hayashi, (5.2.9) and (5.2.24)). -/
noncomputable def feResid (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n i : ℕ) (ω : Ω) :
    ι → ℝ :=
  yt i ω - Ft i ω *ᵥ (feEstT Ft yt n ω).ofLp

/-- Hayashi, **(5.2.9)**, p. 332: `V̂ = (1/n)Σᵢ(ỹᵢ − F̃ᵢβ̂)(ỹᵢ − F̃ᵢβ̂)'`. -/
noncomputable def feVhat (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, vecMulVec (feResid Ft yt n i ω) (feResid Ft yt n i ω)

/-- Hayashi, **(5.2.8)**, p. 331: `Avar̂(β̂) = Â⁻¹((1/n)ΣF̃ᵢ'V̂F̃ᵢ)Â⁻¹`, `Â = (1/n)ΣF̃ᵢ'F̃ᵢ`. -/
noncomputable def feAvarHomo (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : Matrix p p ℝ :=
  (feSFF Ft n ω)⁻¹ * ((n : ℝ)⁻¹ • ∑ i ∈ range n, (Ft i ω)ᵀ * feVhat Ft yt n ω * Ft i ω) *
    (feSFF Ft n ω)⁻¹

/-- Hayashi, **(5.2.24)**, p. 336: the middle matrix `(1/n)Σᵢ F̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ`. -/
noncomputable def feSrob (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix p p ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, vecMulVec ((Ft i ω)ᵀ *ᵥ feResid Ft yt n i ω)
    ((Ft i ω)ᵀ *ᵥ feResid Ft yt n i ω)

/-- Hayashi, **(5.2.24)**, p. 336: `Avar̂(β̂) = Â⁻¹((1/n)ΣF̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ)Â⁻¹`. -/
noncomputable def feAvarRob (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : Matrix p p ℝ :=
  (feSFF Ft n ω)⁻¹ * feSrob Ft yt n ω * (feSFF Ft n ω)⁻¹

/-- `E(η̃ᵢη̃ᵢ')`. -/
noncomputable def feV (P : Measure Ω) (eO : O → ι → ℝ) (X : ℕ → Ω → O) : Matrix ι ι ℝ :=
  Matrix.of fun m h => ∫ ω, eO (X 0 ω) m * eO (X 0 ω) h ∂P

/-- `E(F̃ᵢ'VF̃ᵢ)` for a constant `V`. -/
noncomputable def feFVF (P : Measure Ω) (FO : O → Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → O) : Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, ((FO (X 0 ω))ᵀ * V * FO (X 0 ω)) a b ∂P

omit [Fintype p] [DecidableEq p] in
omit mΩ in
/-- With `ỹᵢ = F̃ᵢβ + η̃ᵢ` the residual is `η̂ᵢ = η̃ᵢ − F̃ᵢ(β̂ − β)`. -/
theorem feasy_resid_eq [Fintype p] (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n i : ℕ) (ω : Ω) [DecidableEq p] :
    feResid Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n i ω = et i ω - Ft i ω *ᵥ
      (feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β).ofLp := by
  rw [feResid, WithLp.ofLp_sub, Matrix.mulVec_sub]
  abel

/-- The coordinates of `β̂ − β` converge to zero in probability. -/
theorem feasy_coord_plim {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) (b : p) :
    TendstoInMeasure P (fun n ω => (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β).ofLp b) atTop (fun _ => 0) := by
  have h := feasy_consistent hX hF he hFF hFe horth hA β
  rw [modes_tendstoInMeasure_iff_sub, modes_tendstoInMeasure_euclidean_iff] at h
  simpa using h b

/-- Hayashi, Review Question 5.2.5 and **(5.2.9)**, p. 332: `V̂ →p E(η̃ᵢη̃ᵢ')` (with
`E(f̃ᵢₘₐf̃ᵢₕᵦ)`, `E(f̃ᵢₘₐη̃ᵢₕ)` and `E(η̃ᵢₘη̃ᵢₕ)` finite). -/
theorem feasy_plim_Vhat {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (hFe : ∀ m h a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h) P)
    (hee : ∀ m h, Integrable (fun ω => eO (X 0 ω) m * eO (X 0 ω) h) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feVhat (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      (feV P eO X) := by
  have hd := feasy_coord_plim hX hF he (fun m a b => hFF m a m b) (fun m a => hFe m m a) horth hA β
  have h := feasy_resid_plim hX he hF hee (fun j l b => by simpa [mul_comm] using hFe l j b)
    hFF hd
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [feVhat, feasy_resid_eq]
  · exact Eventually.of_forall fun _ => rfl

/-- Hayashi, **(5.2.24)** and Proposition 5.3(b), p. 336: under the fourth-moment conditions
(the finiteness of `E(f̃ₘₐη̃ₘf̃ₕᵦη̃ₕ)`, `E(f̃ₘₐη̃ₘf̃ₕᵦf̃ₕ꜀)`, `E(f̃ₘₐf̃ₘᵦf̃ₕ꜀f̃ₕ_d)`), the middle
matrix `(1/n)ΣF̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ →p E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)`. -/
theorem feasy_plim_Srob {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * FO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b *
      (FO (X 0 ω) h c * FO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feSrob (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      (feS P FO eO X) := by
  have hd := feasy_coord_plim hX hF he hFF hFe horth hA β
  have hFt : Measurable fun o => (FO o)ᵀ := Measurable.of_eval_matrix _ fun _ _ => hF.eval_matrix
  have ha : Measurable fun o => (FO o)ᵀ *ᵥ eO o := feasy_measurable_mulVec hFt he
  have hB : Measurable fun o => (FO o)ᵀ * FO o := feasy_measurable_FF hF
  have haa : ∀ j l, Integrable (fun ω => ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) j *
      ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) l) P := fun j l => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ee m h j l
  have hab : ∀ j l b, Integrable (fun ω => ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) j *
      ((FO (X 0 ω))ᵀ * FO (X 0 ω)) l b) P := fun j l b => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ef m h j l b
  have hbb : ∀ j a l b, Integrable (fun ω => ((FO (X 0 ω))ᵀ * FO (X 0 ω)) j a *
      ((FO (X 0 ω))ᵀ * FO (X 0 ω)) l b) P := fun j a l b => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ff m h j a l b
  have h := feasy_resid_plim hX ha hB haa hab hbb hd
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [feSrob, feasy_resid_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  · exact Eventually.of_forall fun _ => by simp [feS, feFv]

/-- Hayashi, **Proposition 5.3(b)** core (p. 336): the robust estimate (5.2.24) is consistent
for `[E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹`. -/
theorem feasy_robust_avar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * FO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b *
      (FO (X 0 ω) h c * FO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feAvarRob (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      ((feA P FO X)⁻¹ * feS P FO eO X * (feA P FO X)⁻¹) := by
  have hAi := cmt_plimMat_inv (feasy_plim_SFF hX hF hFF) hA
  exact cmt_plimMat_mul (cmt_plimMat_mul hAi
    (feasy_plim_Srob hX hF he hFF hFe h4ee h4ef h4ff horth hA β)) hAi

omit [Fintype p] [DecidableEq p] in
omit mΩ in
/-- The middle of (5.2.8): `(1/n)Σ F̃ᵢ'V̂F̃ᵢ = Σₕ Σₘ V̂ₘₕ (1/n)Σᵢ f̃ᵢₘf̃ᵢₕ'`. -/
theorem feasy_middle_apply (Ft : ℕ → Ω → Matrix ι p ℝ) (V : Matrix ι ι ℝ) (n : ℕ) (ω : Ω)
    (a b : p) : ((n : ℝ)⁻¹ • ∑ i ∈ range n, (Ft i ω)ᵀ * V * Ft i ω) a b =
      ∑ h, ∑ m, V m h * ((n : ℝ)⁻¹ * ∑ i ∈ range n, Ft i ω m a * Ft i ω h b) := by
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype p] [DecidableEq p] [MeasurableSpace O] in
/-- `E(F̃'VF̃) = Σₕ Σₘ Vₘₕ E(f̃ₘf̃ₕ')`. -/
theorem feasy_feFVF_apply {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (V : Matrix ι ι ℝ) (a b : p) :
    feFVF P FO V X a b = ∑ h, ∑ m, V m h * ∫ ω, FO (X 0 ω) m a * FO (X 0 ω) h b ∂P := by
  have e : ∀ ω, ((FO (X 0 ω))ᵀ * V * FO (X 0 ω)) a b =
      ∑ h, ∑ m, V m h * (FO (X 0 ω) m a * FO (X 0 ω) h b) := fun ω => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [feFVF, Matrix.of_apply, e]
  have hi : ∀ h m, Integrable (fun ω => V m h * (FO (X 0 ω) m a * FO (X 0 ω) h b)) P :=
    fun h m => (hFF m a h b).const_mul _
  refine (integral_finsetSum _ fun h _ => integrable_finsetSum _ fun m _ => hi h m).trans ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  refine (integral_finsetSum _ fun m _ => hi h m).trans ?_
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- Hayashi, **Proposition 5.1(b)** core (p. 331): the estimate (5.2.8) with `V̂` of (5.2.9)
converges to `[E(F̃'F̃)]⁻¹E(F̃'VF̃)[E(F̃'F̃)]⁻¹` with `V = E(η̃ᵢη̃ᵢ')`. -/
theorem feasy_homo_avar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (hFe : ∀ m h a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h) P)
    (hee : ∀ m h, Integrable (fun ω => eO (X 0 ω) m * eO (X 0 ω) h) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feAvarHomo (fun i ω => FO (X i ω))
        (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      ((feA P FO X)⁻¹ * feFVF P FO (feV P eO X) X * (feA P FO X)⁻¹) := by
  have hAi := cmt_plimMat_inv (feasy_plim_SFF hX hF (fun m a b => hFF m a m b)) hA
  have hV := feasy_plim_Vhat hX hF he hFF hFe hee horth hA β
  have hmean : ∀ m a h b, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, FO (X i ω) m a * FO (X i ω) h b) atTop
      (fun _ => ∫ ω, FO (X 0 ω) m a * FO (X 0 ω) h b ∂P) := fun m a h b =>
    (theorem_6_2 hX ((hF.eval_matrix).mul hF.eval_matrix) (hFF m a h b)).1
  have hmid : PlimMat P (fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ range n, (FO (X i ω))ᵀ *
      feVhat (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω *
        FO (X i ω)) (feFVF P FO (feV P eO X) X) := by
    intro a b
    have hconv := setup_plim_sum Finset.univ fun h _ => setup_plim_sum Finset.univ fun m _ =>
      cmt_plim_mul (hV m h) (hmean m a h b)
    rw [← feasy_feFVF_apply hFF] at hconv
    refine hconv.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    exact (feasy_middle_apply (fun i ω => FO (X i ω)) _ n ω a b).symm
  exact cmt_plimMat_mul (cmt_plimMat_mul hAi hmid) hAi

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The fixed-effects estimator: finite-sample algebra

Hayashi, *Econometrics* (2000), §5.2, pp. 330–334, and Analytical Exercise 1, pp. 349–352.

A panel of `n` groups is indexed by an arbitrary finite type `N`, the periods by `ι`
(`M = card ι`). Group `i` has the `M × #β` regressor matrix `Fᵢ` and the dependent vector `yᵢ`.
The pooled sample (5.2.3) stacks the groups over the index `N × ι` (`pStack`, `vStack`).

Proved:
* (5.2.1)–(5.2.2): `Q` removes everything constant over `m`, in particular `1_M·αᵢ` and
  `1_M·bᵢ'γ` (`eq_5_2_1`); the transformed equations sum to zero (`fe_sum_transformed`);
* (5.2.4): the fixed-effects estimator `(ΣFᵢ'QFᵢ)⁻¹ΣFᵢ'Qyᵢ` (`feCoef`) is pooled OLS on the
  transformed sample (`eq_5_2_4`), and its sampling error is (5.2.5) (`eq_5_2_5`);
* (5.2.15): the SSR of the within regression (`feSSR`, `eq_5_2_15`); the `t`-value
  overstatement on p. 334 (`fe_tvalue_overstatement`);
* **Analytical Exercise 1** (fixed effects = LSDV): with `D = Iₙ ⊗ 1_M` (`lsdvD`),
  `M_D = Iₙ ⊗ Q` (`exercise_5_1_MD`); the `β`-block of OLS on `W = [D ⋮ F]` is the fixed-effects
  estimator (`exercise_5_1_a`, by Frisch–Waugh–Lovell, Chapter 1's `fwl_coef_y`); the dummy
  coefficients are `aᵢ = ȳᵢ − f̄ᵢ'β̂_FE` (`exercise_5_1_b`); the LSDV and within residuals, hence
  SSRs, coincide (`exercise_5_1_c_ssr`); and under the classical assumptions for (3) (fixed `W`,
  `E(η) = 0`, `Var(η) = σ²I`), `a`, `b` are unbiased with `Var(b) = σ²(ΣFᵢ'QFᵢ)⁻¹` and
  `SSR/(Mn − n − #β)` is unbiased for `σ²` (`exercise_5_1_c_unbiased`, `exercise_5_1_c_var`,
  `exercise_5_1_c_s2`), the finite-sample counterpart of (5.2.17).
-/

namespace Hayashi.PanelData

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {N ι p : Type*} [Fintype N] [Fintype ι] [Fintype p] [DecidableEq N] [DecidableEq ι]
  [DecidableEq p]

/-- Hayashi, (5.2.3), p. 330: the pooled `Mn × #β` matrix stacking `G₁, …, Gₙ`. -/
def pStack (G : N → Matrix ι p ℝ) : Matrix (N × ι) p ℝ := Matrix.of fun c a => G c.1 c.2 a

/-- Hayashi, (5.2.3), p. 330: the pooled `Mn`-vector stacking `v₁, …, vₙ`. -/
def vStack (v : N → ι → ℝ) : N × ι → ℝ := fun c => v c.1 c.2

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator `(ΣᵢFᵢ'QFᵢ)⁻¹ΣᵢFᵢ'Qyᵢ` (the sums
replace the sample means, whose factors `1/n` cancel). -/
noncomputable def feCoef (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) : p → ℝ :=
  (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ *ᵥ ∑ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ y i)

/-- Hayashi, **(5.2.15)**, p. 333: the SSR of the within regression at `b`,
`Σᵢ(ỹᵢ − F̃ᵢb)'(ỹᵢ − F̃ᵢb)`. -/
noncomputable def feSSR (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) (b : p → ℝ) : ℝ :=
  ∑ i, (withinQ ι *ᵥ y i - (withinQ ι * F i) *ᵥ b) ⬝ᵥ (withinQ ι *ᵥ y i - (withinQ ι * F i) *ᵥ b)

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'H` for stacked matrices is `ΣᵢGᵢ'Hᵢ`. -/
theorem fe_pStack_mul {r : Type*} (G : N → Matrix ι p ℝ) (H : N → Matrix ι r ℝ) [Fintype ι] :
    (pStack G)ᵀ * pStack H = ∑ i, (G i)ᵀ * H i := by
  ext a b
  simp [pStack, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'G` for the stacked matrix is `ΣᵢGᵢ'Gᵢ`. -/
theorem fe_pStack_gram (G : N → Matrix ι p ℝ) [Fintype ι] :
    (pStack G)ᵀ * pStack G = ∑ i, (G i)ᵀ * G i := by
  ext a b
  simp [pStack, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq N] [DecidableEq ι] [DecidableEq p] in
omit [Fintype p] in
/-- `G'v` for stacked `G` and `v` is `ΣᵢGᵢ'vᵢ`. -/
theorem fe_pStack_mulVec (G : N → Matrix ι p ℝ) (v : N → ι → ℝ) [Fintype ι] :
    (pStack G)ᵀ *ᵥ vStack v = ∑ i, (G i)ᵀ *ᵥ v i := by
  ext a
  simp [pStack, vStack, Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type]

omit [DecidableEq N] [DecidableEq p] [Fintype p] in
/-- `(QG)'(QG) = G'QG` and `(QG)'(Qv) = G'Qv`. -/
theorem fe_Q_gram (G : Matrix ι p ℝ) (v : ι → ℝ) :
    (withinQ ι * G)ᵀ * (withinQ ι * G) = Gᵀ * withinQ ι * G ∧
      (withinQ ι * G)ᵀ *ᵥ (withinQ ι *ᵥ v) = Gᵀ *ᵥ (withinQ ι *ᵥ v) := by
  constructor
  · rw [Matrix.transpose_mul, within_Q_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (withinQ ι), within_Q_idem, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, within_Q_transpose, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec v (withinQ ι) (withinQ ι), within_Q_idem]

omit [Fintype N] [DecidableEq N] [DecidableEq p] in
/-- Hayashi, **(5.2.1)–(5.2.2)**, p. 330: since `Q1_M = 0`, multiplying
`yᵢ = Fᵢβ + 1_M·cᵢ + ηᵢ` (with `cᵢ = bᵢ'γ + αᵢ`) by `Q` gives `ỹᵢ = F̃ᵢβ + η̃ᵢ`: the fixed effect
and the common regressors drop out. -/
theorem eq_5_2_1 [Nonempty ι] (F : Matrix ι p ℝ) (β : p → ℝ) (c : ℝ) (η : ι → ℝ) :
    withinQ ι *ᵥ (F *ᵥ β + (fun _ => c) + η) = (withinQ ι * F) *ᵥ β + withinQ ι *ᵥ η := by
  have h1 : withinQ ι *ᵥ (fun _ => c) = 0 :=
    (within_Q_mulVec_eq_zero_iff _).2 ⟨c, rfl⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, add_zero, Matrix.mulVec_mulVec]

omit [Fintype N] [DecidableEq N] [DecidableEq p] [Fintype p] in
/-- Hayashi, p. 334: the `M` transformed equations sum to zero, `1_M'ỹᵢ = 0` and `1_M'F̃ᵢ = 0'`,
so the effective pooled sample size is `Mn − n`. -/
theorem fe_sum_transformed [Nonempty ι] (F : Matrix ι p ℝ) (y : ι → ℝ) :
    ∑ m, (withinQ ι *ᵥ y) m = 0 ∧ (fun _ => (1 : ℝ)) ᵥ* (withinQ ι * F) = 0 := by
  refine ⟨?_, ?_⟩
  · have h : (fun _ => (1 : ℝ)) ⬝ᵥ (withinQ ι *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, within_vecMul_Q_one, zero_dotProduct]
    simpa [dotProduct] using h
  · rw [← Matrix.vecMul_vecMul, within_vecMul_Q_one, Matrix.zero_vecMul]

omit [DecidableEq N] in
/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator is OLS on the pooled transformed
sample `(ỹ, F̃)` of size `Mn`. -/
theorem eq_5_2_4 (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) :
    feCoef F y = olsCoef (pStack fun i => withinQ ι * F i) (vStack fun i => withinQ ι *ᵥ y i) := by
  rw [olsCoef, fe_pStack_gram, fe_pStack_mulVec, feCoef,
    Finset.sum_congr rfl fun i _ => (fe_Q_gram (F i) (y i)).1,
    Finset.sum_congr rfl fun i _ => (fe_Q_gram (F i) (y i)).2]

omit [DecidableEq N] in
/-- Hayashi, **(5.2.5)**, p. 331: with `yᵢ = Fᵢβ + 1_M·cᵢ + ηᵢ`, the sampling error is
`β̂_FE − β = (ΣFᵢ'QFᵢ)⁻¹ΣFᵢ'Qηᵢ` (when `ΣFᵢ'QFᵢ` is nonsingular). -/
theorem eq_5_2_5 [Nonempty ι] (F : N → Matrix ι p ℝ) (β : p → ℝ) (c : N → ℝ)
    (η : N → ι → ℝ) (hA : (∑ i, (F i)ᵀ * withinQ ι * F i).det ≠ 0) :
    feCoef F (fun i => F i *ᵥ β + (fun _ => c i) + η i) - β =
      (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ *ᵥ ∑ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ η i) := by
  have e : ∀ i, (F i)ᵀ *ᵥ (withinQ ι *ᵥ (F i *ᵥ β + (fun _ => c i) + η i)) =
      ((F i)ᵀ * withinQ ι * F i) *ᵥ β + (F i)ᵀ *ᵥ (withinQ ι *ᵥ η i) := fun i => by
    rw [eq_5_2_1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [feCoef]
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Matrix.sum_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  abel

omit [DecidableEq N] [DecidableEq p] in
/-- Hayashi, (5.2.15), p. 333: the within SSR is the SSR of the pooled regression of `ỹ` on
`F̃`. -/
theorem eq_5_2_15 (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) (b : p → ℝ) :
    feSSR F y b = ssr (pStack fun i => withinQ ι * F i) (vStack fun i => withinQ ι *ᵥ y i) b := by
  simp only [feSSR, ssr, dotProduct, Fintype.sum_prod_type, vStack, Pi.sub_apply]
  rfl

/-- Hayashi, p. 334: with `M = 3`, `n = 1000`, `#β = 5`, using `SSR/(Mn − #β)` instead of
`SSR/(Mn − n − #β)` overstates the `t`-values by the factor `√(2995/1995)`, "about 23%"
(in fact `22.5%`). -/
theorem fe_tvalue_overstatement :
    (3 * 1000 - 5 : ℝ) = 2995 ∧ (3 * 1000 - 1000 - 5 : ℝ) = 1995 ∧
      0.22 < Real.sqrt (2995 / 1995) - 1 ∧ Real.sqrt (2995 / 1995) - 1 < 0.23 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ### Analytical Exercise 1: fixed effects as LSDV -/

/-- Hayashi, Analytical Exercise 1, (2), p. 350: the `Mn × n` dummy matrix `D = Iₙ ⊗ 1_M`. -/
def lsdvD (N ι : Type*) [DecidableEq N] : Matrix (N × ι) N ℝ :=
  Matrix.of fun c j => if c.1 = j then 1 else 0

omit [Fintype N] [DecidableEq ι] [Fintype p] [DecidableEq p] in
/-- `D'D = M·Iₙ`. -/
theorem lsdv_gram [Fintype N] : (lsdvD N ι)ᵀ * lsdvD N ι = (Fintype.card ι : ℝ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [lsdvD, Matrix.mul_apply, Fintype.sum_prod_type]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [lsdvD, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h1 : c.1 = i
    · simp [h1, hij]
    · simp [h1]

omit [DecidableEq p] [Fintype p] in
omit [DecidableEq ι] in
/-- `D'D` is nonsingular when `M ≥ 1`. -/
theorem lsdv_gram_det [Nonempty ι] : ((lsdvD N ι)ᵀ * lsdvD N ι).det ≠ 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lsdv_gram, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hc

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, Analytical Exercise 1(a), p. 351: `M_D = I_Mn − D(D'D)⁻¹D' = Iₙ ⊗ Q`. -/
theorem exercise_5_1_MD [Nonempty ι] :
    annMat (lsdvD N ι) = Matrix.of fun c c' => if c.1 = c'.1 then withinQ ι c.2 c'.2 else 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinv : ((Fintype.card ι : ℝ) • (1 : Matrix N N ℝ))⁻¹ = (Fintype.card ι : ℝ)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul])
  rw [annMat, projMat, lsdv_gram, hinv]
  ext c c'
  by_cases h : c.1 = c'.1
  · by_cases h2 : c.2 = c'.2
    · have : c = c' := Prod.ext h h2
      subst this
      simp [lsdvD, Matrix.mul_apply, within_Q_apply]
    · have hne : c ≠ c' := fun he => h2 (congrArg Prod.snd he)
      simp [lsdvD, Matrix.mul_apply, within_Q_apply, hne, h, h2]
  · have hne : c ≠ c' := fun he => h (congrArg Prod.fst he)
    simp [lsdvD, Matrix.mul_apply, hne, h]

omit [DecidableEq p] in
omit [Fintype p] in
/-- `M_D` applied to stacked data is the within transformation group by group. -/
theorem lsdv_MD_stack [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ) :
    annMat (lsdvD N ι) * pStack F = pStack (fun i => withinQ ι * F i) ∧
      annMat (lsdvD N ι) *ᵥ vStack y = vStack (fun i => withinQ ι *ᵥ y i) := by
  rw [exercise_5_1_MD]
  constructor
  · ext c a
    simp only [Matrix.mul_apply, Matrix.of_apply, pStack, Fintype.sum_prod_type, ite_mul,
      zero_mul]
    simp
  · ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vStack, Fintype.sum_prod_type,
      ite_mul, zero_mul]
    simp

/-- Hayashi, **Analytical Exercise 1(a)**, pp. 350–351: in the LSDV regression of `y` on
`W = [D ⋮ F]`, the last `#β` OLS coefficients are the fixed-effects estimator (5.2.4)
(Frisch–Waugh–Lovell: regress `M_Dy` on `M_DF`, and `M_D = Iₙ ⊗ Q`). -/
theorem exercise_5_1_a [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0) :
    (fun j => olsCoef (fromCols (lsdvD N ι) (pStack F)) (vStack y) (Sum.inr j)) = feCoef F y := by
  rw [(fwl _ _ lsdv_gram_det hW (vStack y)).1, (lsdv_MD_stack F y).1, (lsdv_MD_stack F y).2,
    eq_5_2_4]

/-- Hayashi, **Analytical Exercise 1(b)**, p. 351: the OLS estimate of the fixed effect is
`aᵢ = ȳᵢ − ((1/M)Σₘ fᵢₘ)'β̂_FE` (from the normal equations for `α`). -/
theorem exercise_5_1_b [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (i : N) :
    olsCoef (fromCols (lsdvD N ι) (pStack F)) (vStack y) (Sum.inl i) =
      (∑ m, y i m) / Fintype.card ι -
        (fun a => (∑ m, F i m a) / Fintype.card ι) ⬝ᵥ feCoef F y := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set W := fromCols (lsdvD N ι) (pStack F)
  set θ := olsCoef W (vStack y)
  have hne := (eq_1_2_3 W hW (vStack y)).2
  have hb : (fun j => θ (Sum.inr j)) = feCoef F y := exercise_5_1_a F y hW
  have hfit : ∀ m, (W *ᵥ θ) (i, m) = θ (Sum.inl i) + F i m ⬝ᵥ feCoef F y := fun m => by
    rw [← hb]
    simp [W, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lsdvD, pStack, Matrix.fromCols]
  have hD : ∀ r : N × ι → ℝ, (Wᵀ *ᵥ r) (Sum.inl i) = ∑ m, r (i, m) := fun r => by
    simp only [W, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lsdvD, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun m _ => by simp [hb])
      (by simp)]
    simp
  have hi := congrFun hne (Sum.inl i)
  rw [hD] at hi
  have hres : ∀ m, olsResid W (vStack y) (i, m) =
      y i m - (θ (Sum.inl i) + F i m ⬝ᵥ feCoef F y) := fun m => by
    rw [olsResid, Pi.sub_apply, hfit m]
    rfl
  simp only [hres, Pi.zero_apply] at hi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_eq_zero] at hi
  have hdot : (fun a => (∑ m, F i m a) / Fintype.card ι) ⬝ᵥ feCoef F y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ m, F i m ⬝ᵥ feCoef F y := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hdot]
  field_simp
  linarith

/-- Hayashi, **Analytical Exercise 1(c)**, p. 352: the SSR of the LSDV regression (3) is the
SSR (5.2.15) of the within regression at `β̂_FE` (the residuals coincide). -/
theorem exercise_5_1_c_ssr [Nonempty ι] (F : N → Matrix ι p ℝ) (y : N → ι → ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0) :
    olsResid (fromCols (lsdvD N ι) (pStack F)) (vStack y) ⬝ᵥ
        olsResid (fromCols (lsdvD N ι) (pStack F)) (vStack y) =
      feSSR F y (feCoef F y) := by
  rw [← (fwl _ _ lsdv_gram_det hW (vStack y)).2, (lsdv_MD_stack F y).1, (lsdv_MD_stack F y).2,
    eq_5_2_15, ssr, olsResid, ← eq_5_2_4]

omit [DecidableEq ι] in
/-- Hayashi, **Analytical Exercise 1(c)**, p. 352 (small-sample theory): if the LSDV regressors
`W` are treated as fixed with full column rank and `E(η) = 0`, the OLS estimators `(a, b)` of
`(α, β)` are unbiased. -/
theorem exercise_5_1_c_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} (hint : ∀ c, MeasureTheory.Integrable (fun ω => η ω c) P)
    (hmean : ∀ c, ∫ ω, η ω c ∂P = 0) :
    meanVec P (fun ω => olsCoef (fromCols (lsdvD N ι) (pStack F))
      (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω)) = θ :=
  prop_1_1_a _ hW θ hint hmean

/-- Hayashi, **Analytical Exercise 1(c)**, p. 352: under the classical assumptions for (3)
(fixed `W` of full column rank, `E(η) = 0`, `Var(η) = σ²I_Mn`), `Var(b) = σ²(ΣᵢFᵢ'QFᵢ)⁻¹`, `n`
times the usual pooled-OLS variance of (5.2.14). -/
theorem exercise_5_1_c_var [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (hA : (∑ i, (F i)ᵀ * withinQ ι * F i).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} {σ2 : ℝ} (hη : ErrorMoments (N × ι) P η σ2 1) :
    (varMat P (fun ω => olsCoef (fromCols (lsdvD N ι) (pStack F))
      (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω))).toBlocks₂₂ =
      σ2 • (∑ i, (F i)ᵀ * withinQ ι * F i)⁻¹ := by
  have hgram : (pStack F)ᵀ * annMat (lsdvD N ι) * pStack F = ∑ i, (F i)ᵀ * withinQ ι * F i := by
    rw [Matrix.mul_assoc, (lsdv_MD_stack F (fun _ _ => 0)).1, fe_pStack_mul]
    simp only [Matrix.mul_assoc]
  rw [prop_1_1_b _ hW θ hη]
  have hblk := (idem_fwl_inv_block (lsdvD N ι) (pStack F) lsdv_gram_det (by rwa [hgram])).2
  rw [hgram] at hblk
  ext a b
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.smul_apply, ← hblk]

/-- Hayashi, **Analytical Exercise 1(c)** and (5.2.17), pp. 334, 352: under the classical
assumptions for (3), `SSR/(Mn − n − #β)` is unbiased for `σ²` (Chapter 1's Proposition 1.2
applied to the LSDV regression, which has `n + #β` regressors). -/
theorem exercise_5_1_c_s2 {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (F : N → Matrix ι p ℝ)
    (hW : ((fromCols (lsdvD N ι) (pStack F))ᵀ * fromCols (lsdvD N ι) (pStack F)).det ≠ 0)
    (θ : N ⊕ p → ℝ) {η : Ω → N × ι → ℝ} {σ2 : ℝ} (hη : ErrorMoments (N × ι) P η σ2 1)
    (hnk : Fintype.card N + Fintype.card p < Fintype.card N * Fintype.card ι) :
    ∫ ω, olsS2 (fromCols (lsdvD N ι) (pStack F)) (fromCols (lsdvD N ι) (pStack F) *ᵥ θ + η ω)
      ∂P = σ2 ∧
    ((Fintype.card (N × ι) : ℝ) - Fintype.card (N ⊕ p) =
      Fintype.card ι * Fintype.card N - Fintype.card N - Fintype.card p) := by
  refine ⟨prop_1_2 _ hW θ hη (by simpa [Fintype.card_sum, Fintype.card_prod] using hnk), ?_⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
  ring

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The error-components model

Hayashi, *Econometrics* (2000), §5.1, pp. 324–329.

The panel is an i.i.d. sample (5.1.2) of an observation `Xᵢ` in a measurable space `O`, from
which the dependent vector `yᵢ` (`M` periods, indexed by a finite type `ι`), the vector `xᵢ` of
all the regressors' variables (`K` entries, indexed by `k`) and the individual effect `αᵢ` are
read off by measurable maps. The `m`-th row of the regressors is `zᵢₘ' = (fᵢₘ', bᵢ')` with
`fᵢₘ = Aₘ'xᵢ` (`Fᵢ = (I_M ⊗ xᵢ')A`, Analytical Exercise 6) and the common regressors
`bᵢ = B'xᵢ`: `zᵢₘ = Dₘ'xᵢ` with `Dₘ = [Aₘ ⋮ B]` (`ecD`). This is exactly the multiple-equation
model of Chapter 4 with common coefficients `δ = (β', γ')'` and the SUR assumption
(`HAYMultipleEquationGMM`'s `surZ`), applied to the sequences `yᵢₘ`, `xᵢ`. The error is
`εᵢₘ = yᵢₘ − fᵢₘ'β − bᵢ'γ` (`ecEps`) and `ηᵢₘ = εᵢₘ − αᵢ` (`ecEta`) (5.1.1″), (5.1.7).

The **error-components model** (`ECModel`) collects (5.1.2), the orthogonality conditions
(5.1.8a)–(5.1.8b) (stated with `xᵢ`, the union of the `zᵢₘ`, as in (5.1.3)), (5.1.4)
(Assumption 4.4′), (5.1.5) (Assumption 4.7) and (5.1.6) (`E(gᵢgᵢ')` nonsingular), together
with the finite second moments the book takes for granted.

Proved:
* `εᵢₘ` is Chapter 4's error (`ec_olsErr`); (5.1.8) implies the cross orthogonality (5.1.3)
  (`ec_orth_eps`);
* **Review Question 5.1.1**: the error-components model satisfies all the assumptions of
  Proposition 4.7 (`review_5_1_1`), so the random-effects estimator is consistent,
  asymptotically normal and efficient with `Avar(δ̂_RE) = [ΣΣσᵐʰE(zᵢₘzᵢₕ')]⁻¹`
  (`ec_prop_4_7`);
* (5.1.6) ⇔ (5.1.6′) under (5.1.5) (`eq_5_1_6'`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-! ### Data -/

/-- Hayashi, (5.1.1′), p. 325: the dependent variables `yᵢₘ` as Chapter 4's sequences. -/
def ecY (yO : O → ι → ℝ) (X : ℕ → Ω → O) : ι → ℕ → Ω → ℝ := fun m t ω => yO (X t ω) m

/-- Hayashi, (5.1.3), p. 324: `xᵢ`, the union of the regressors' variables. -/
def ecX (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O) : ℕ → Ω → EuclideanSpace ℝ k :=
  fun t ω => xO (X t ω)

/-- Hayashi, (5.1.12), p. 328: `zᵢₘ = (fᵢₘ', bᵢ')' = Dₘ'xᵢ` with `Dₘ = [Aₘ ⋮ B]`. -/
def ecD (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) : ι → Matrix k (p ⊕ q) ℝ :=
  fun m => Matrix.fromCols (A m) B

/-- Hayashi, (5.1.12), p. 328: the regressors `zᵢₘ = Dₘ'xᵢ` (Chapter 4's SUR form). -/
noncomputable def ecZ (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (xO : O → EuclideanSpace ℝ k)
    (X : ℕ → Ω → O) : ι → ℕ → Ω → EuclideanSpace ℝ (p ⊕ q) :=
  surZ (ll := fun _ => p ⊕ q) (ecD A B) (ecX xO X)

/-- Hayashi, p. 328: the coefficient vector `δ = (β', γ')'`. -/
def ecDelta (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) : EuclideanSpace ℝ (p ⊕ q) :=
  WithLp.toLp 2 (Sum.elim β.ofLp γ.ofLp)

/-- Hayashi, Analytical Exercise 6(a), p. 357: `Fᵢ = (I_M ⊗ xᵢ')A`, whose `m`-th row is
`fᵢₘ' = (Aₘ'xᵢ)'`. -/
def ecF (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) : Matrix ι p ℝ :=
  Matrix.of fun m a => ((A m)ᵀ *ᵥ x.ofLp) a

/-- Hayashi, (5.1.1″), p. 329: the composite error `εᵢₘ = yᵢₘ − fᵢₘ'β − bᵢ'γ`. -/
def ecEps (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (m : ι) : ℝ :=
  yO o m - ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp - (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp

/-- Hayashi, (5.1.7), p. 324: the second error component `ηᵢₘ = εᵢₘ − αᵢ`. -/
def ecEta (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (m : ι) : ℝ :=
  ecEps yO xO A B β γ o m - αO o

omit [Fintype ι] [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `zᵢₘ'δ = fᵢₘ'β + bᵢ'γ`. -/
theorem ec_inner_z (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (x : EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (m : ι) :
    inner ℝ (mulVecE (ecD A B m)ᵀ x) (ecDelta β γ) =
      ((A m)ᵀ *ᵥ x.ofLp) ⬝ᵥ β.ofLp + (Bᵀ *ᵥ x.ofLp) ⬝ᵥ γ.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE, ecD, ecDelta,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [Fintype ι] [MeasurableSpace O] in
/-- Hayashi, (5.1.1″), p. 329: `εᵢₘ` is Chapter 4's error `yᵢₘ − zᵢₘ'δ` (`olsErr`). -/
theorem ec_olsErr (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (m : ι) (t : ℕ) (ω : Ω) :
    olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω = ecEps yO xO A B β γ (X t ω) m := by
  rw [olsErr, ecZ, surZ, ecX, ec_inner_z, ecEps, ecY]
  ring

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [Fintype ι] [MeasurableSpace O] in
/-- Hayashi, (4.5.8), p. 277, in the panel: `gᵢ = εᵢ ⊗ xᵢ`, entrywise `εᵢₘxᵢⱼ`. -/
theorem ec_meG_apply (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (t : ℕ) (ω : Ω) (r : Σ _ : ι, k) :
    meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
      (fun _ => ecDelta β γ) t ω r = ecEps yO xO A B β γ (X t ω) r.1 * xO (X t ω) r.2 := by
  rw [me_G_apply]
  simp only [gmmG, PiLp.smul_apply, smul_eq_mul, ec_olsErr]
  rfl

/-! ### The model -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
  (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
  (γ : EuclideanSpace ℝ q) (σ : Matrix ι ι ℝ) in
/-- Hayashi, **the error-components model** (p. 329): (5.1.1″) (built into `ecEps`, `ecEta`),
(5.1.2) i.i.d. sampling, (5.1.8a)–(5.1.8b) `E(xᵢαᵢ) = 0`, `E(xᵢηᵢₘ) = 0` for all `m` (the
"SUR assumption with two error components", with `xᵢ` the union of the `zᵢₘ`), (5.1.4)
(Assumption 4.4′), (5.1.5) (`E(εᵢₘεᵢₕ | xᵢ) = σₘₕ`, Assumption 4.7 with `xᵢₘ = xᵢₕ = xᵢ`) and
(5.1.6) (`E(gᵢgᵢ')` finite and nonsingular, `gᵢ = εᵢ ⊗ xᵢ`); `xᵢ`, `αᵢ` and `εᵢ` have finite
second moments. -/
structure ECModel : Prop where
  /-- (5.1.2): `{Xᵢ}` is i.i.d. -/
  iid : RandomSample P X
  /-- `yᵢ` is measurable. -/
  meas_y : Measurable yO
  /-- `xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `αᵢ` is measurable. -/
  meas_α : Measurable αO
  /-- `E‖xᵢ‖² < ∞`. -/
  x_sq : MemLp (fun ω => xO (X 0 ω)) 2 P
  /-- `E(αᵢ²) < ∞`. -/
  α_sq : MemLp (fun ω => αO (X 0 ω)) 2 P
  /-- `E(εᵢₘ²) < ∞`. -/
  eps_sq : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P
  /-- (5.1.8a): `E(xᵢⱼαᵢ) = 0`. -/
  orth_α : ∀ j, ∫ ω, xO (X 0 ω) j * αO (X 0 ω) ∂P = 0
  /-- (5.1.8b): `E(xᵢⱼηᵢₘ) = 0` for all `m`. -/
  orth_η : ∀ m j, ∫ ω, xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m ∂P = 0
  /-- (5.1.4): `E(Zᵢ ⊗ xᵢ)` has full column rank. -/
  ident : Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)
  /-- (5.1.5): conditional homoskedasticity. -/
  homo : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P
  /-- (5.1.6): `E(gᵢgᵢ')` is nonsingular. -/
  S_nonsing : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0

/-! ### Moments -/

omit [DecidableEq ι] [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [Fintype ι] in
/-- `εᵢₘ` is a measurable function of the observation. -/
theorem ec_measurable_eps {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} (hy : Measurable yO)
    (hx : Measurable xO) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
    (γ : EuclideanSpace ℝ q) (m : ι) : Measurable fun o => ecEps yO xO A B β γ o m := by
  have hxv : Measurable fun o => (xO o).ofLp := (PiLp.continuous_ofLp 2 _).measurable.comp hx
  have h1 : Measurable fun o => ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp :=
    (Continuous.dotProduct ((continuous_const.matrix_mulVec continuous_id)) continuous_const
      ).measurable.comp hxv
  have h2 : Measurable fun o => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp :=
    (Continuous.dotProduct ((continuous_const.matrix_mulVec continuous_id)) continuous_const
      ).measurable.comp hxv
  exact (((measurable_pi_apply m).comp hy).sub h1).sub h2

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, (5.1.3), p. 324: (5.1.8a)–(5.1.8b) imply the orthogonality conditions
`E(xᵢⱼεᵢₘ) = 0` for all `m` (cross orthogonalities included). -/
theorem ec_orth_eps {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) (m : ι) (j : k) :
    ∫ ω, xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m ∂P = 0 := by
  have hxj := lln_memLp_two_coord h.x_sq j
  have hα : Integrable (fun ω => xO (X 0 ω) j * αO (X 0 ω)) P := hxj.integrable_mul h.α_sq
  have hε : Integrable (fun ω => xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m) P :=
    hxj.integrable_mul (h.eps_sq m)
  have hη : Integrable (fun ω => xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m) P := by
    simp only [ecEta, mul_sub]
    exact hε.sub hα
  have e : (fun ω => xO (X 0 ω) j * ecEps yO xO A B β γ (X 0 ω) m) =
      fun ω => xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) m + xO (X 0 ω) j * αO (X 0 ω) := by
    funext ω
    simp only [ecEta]
    ring
  rw [e, integral_add hη hα, h.orth_η m j, h.orth_α j, add_zero]

/-! ### Review Question 5.1.1: the assumptions of Proposition 4.7 -/

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Review Question 5.1.1** (p. 329): under (5.1.1)–(5.1.6) (the error-components
model) the conditions of Proposition 4.7 hold: Assumptions 4.1′–4.3 (`MEAssumptions`, with
i.i.d. data ergodic stationary by F5's `erg_randomSample`), 4.4′, 4.5 (the i.i.d. `gᵢ` with mean
zero form an m.d.s.) and 4.7, with `xᵢₘ = xᵢ` and `zᵢₘ = Dₘ'xᵢ` (the SUR assumption). -/
theorem review_5_1_1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) :
    MEAssumptions (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) ∧
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) ∧
    Assumption45 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) ∧
    Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ := by
  have hXm := h.iid.measurable
  have hxt : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (hXm t)
  have hzt : ∀ m t, Measurable (ecZ A B xO X m t) := fun m t =>
    (slutsky_continuous_mulVecE _).measurable.comp (hxt t)
  have hyt : ∀ m t, Measurable (ecY yO X m t) := fun m t =>
    (measurable_pi_apply m).comp (h.meas_y.comp (hXm t))
  -- the joint observation `wᵢ` and `gᵢ` are functions of `Xᵢ`
  set wmap : O → (m : ι) → ℝ × EuclideanSpace ℝ (p ⊕ q) × EuclideanSpace ℝ k :=
    fun o m => (yO o m, mulVecE (ecD A B m)ᵀ (xO o), xO o) with hwmap
  have hwm : Measurable wmap := by
    refine measurable_pi_iff.2 fun m => ?_
    exact ((measurable_pi_apply m).comp h.meas_y).prodMk
      (((slutsky_continuous_mulVecE _).measurable.comp h.meas_x).prodMk h.meas_x)
  have hW : RandomSample P (meW (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X)) := h.iid.comp hwm
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hG : RandomSample P (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ)) :=
    hW.comp (me_measurable_Gmap (kk := fun _ => k) (ll := fun _ => p ⊕ q) _)
  have hxj : ∀ j, MemLp (fun ω => xO (X 0 ω) j) 2 P := fun j => lln_memLp_two_coord h.x_sq j
  have hG0 : ∀ r : Σ _ : ι, k, ∫ ω, meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω r ∂P = 0 := fun r => by
    simp only [ec_meG_apply]
    rw [← ec_orth_eps h r.1 r.2]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hGint : Integrable (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
      (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) P :=
    h.g_sq.integrable one_le_two
  refine ⟨⟨hyt, hzt, fun _ => hxt, hst, herg, fun m a b => ?_, fun m => ?_, fun m t a => ?_⟩,
    h.ident, ⟨⟨_, inst_mdsVec_of_iid hG hGint hG0⟩, h.g_sq, h.S_nonsing⟩, h.homo⟩
  · -- `E(xᵢₐzᵢₘᵦ)` exists
    have e : (fun ω => ecX xO X 0 ω a * ecZ A B xO X m 0 ω b) =
        fun ω => ∑ j, ecD A B m j b * (xO (X 0 ω) a * xO (X 0 ω) j) := by
      funext ω
      simp only [ecX, ecZ, surZ, mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        WithLp.ofLp_toLp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact integrable_finsetSum _ fun j _ => ((hxj a).integrable_mul (hxj j)).const_mul _
  · -- `E(gᵢ)` exists
    refine Integrable.of_eval_piLp fun a => ?_
    have := (lln_memLp_two_coord h.g_sq (⟨m, a⟩ : Σ _ : ι, k)).integrable one_le_two
    refine this.congr (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [me_G_apply]
  · -- the orthogonality conditions at every date, by identical distribution
    have hf : Measurable fun o => (xO o) a * ecEps yO xO A B β γ o m :=
      ((covstat_measurable_coord a).comp h.meas_x).mul
        (ec_measurable_eps h.meas_y h.meas_x A B β γ m)
    have hid := ((h.iid.identDistrib t).comp hf).integral_eq
    simp only [Function.comp_def] at hid
    have e : (fun ω => ecX xO X t ω a * olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω) =
        fun ω => xO (X t ω) a * ecEps yO xO A B β γ (X t ω) m := by
      funext ω
      rw [ec_olsErr]
      rfl
    change ∫ ω, ecX xO X t ω a * olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω ∂P = 0
    rw [e, hid, ec_orth_eps h m a]

/-- Hayashi, §5.1, p. 324 (with Review Question 5.1.1 and Proposition 4.7, p. 290): in the
error-components model with a consistent (measurable) `Σ̂`, the random-effects estimator
`δ̂_RE` (4.6.8′) is consistent, asymptotically normal with
`Avar(δ̂_RE) = [ΣₘΣₕσᵐʰE(zᵢₘzᵢₕ')]⁻¹`, and efficient: no GMM estimator with a symmetric weight
`W` (`Σ_xz'WΣ_xz` nonsingular) has a smaller asymptotic variance. -/
theorem ec_prop_4_7 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) {Sh : ℕ → Ω → Matrix ι ι ℝ}
    (hSh : PlimMat P Sh σ) (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh) atTop
      (fun _ => ecDelta β γ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (reEst (ecY yO X) (ecD A B) (ecX xO X) Sh n ω - ecDelta β γ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (ecZ A B xO X m) (ecZ A B xO X h))⁻¹) ∧
    (∀ W : Matrix (Σ _ : ι, k) (Σ _ : ι, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)) W
          (kronS σ (sigmaXX P (ecX xO X))) - (∑ m, ∑ h, σ⁻¹ m h •
        sigmaXZ P (ecZ A B xO X m) (ecZ A B xO X h))⁻¹).PosSemidef) := by
  obtain ⟨h1, h4, h5, h7⟩ := review_5_1_1 h
  exact prop_4_7_a h1 h4 h5 h7 hSh hShm

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.1.6′)**, p. 324: under conditional homoskedasticity (5.1.5), `E(gᵢgᵢ') = Σ ⊗
E(xᵢxᵢ')`, so (5.1.6) holds if and only if `Σ` and `E(xᵢxᵢ')` are both nonsingular. -/
theorem eq_5_1_6' [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {σ : Matrix ι ι ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (hX : ∀ t, Measurable (X t)) (hx : Measurable xO)
    (hg2 : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0 ↔
    σ.det ≠ 0 ∧ (sigmaXX P (ecX xO X)).det ≠ 0 := by
  rw [eq_4_5_9 (xc := ecX xO X) (fun t => hx.comp (hX t)) hg2 h47, kronS_det]
  constructor
  · intro h0
    exact ⟨fun hs => h0 (by rw [hs, zero_pow Fintype.card_ne_zero, zero_mul]),
      fun hs => h0 (by rw [hs, zero_pow Fintype.card_ne_zero, mul_zero])⟩
  · rintro ⟨h1, h2⟩
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification of the fixed-effects estimator

Hayashi, *Econometrics* (2000), (5.1.15), p. 328, and Analytical Exercises 5, 6 and 7,
pp. 356–358 (the "optional" nonsingularity proofs of Propositions 5.1 and 5.3).

The regressors are `Fᵢ = (I_M ⊗ xᵢ')A` (Exercise 6(a)): `fᵢₘ = Aₘ'xᵢ`. With `A` the stacked
`MK × #β` matrix, the transformed regressors are `F̃ᵢ = QFᵢ`, whose `(m, a)` entry is
`Σⱼ [(Q ⊗ I_K)A]₍ₘ,ⱼ₎ₐ xᵢⱼ` (`idn_Ft_apply`); `(Q ⊗ I_K)A` is `ecAq A`. All the population
matrices of the fixed-effects estimator are then quadratic forms in `(Q ⊗ I_K)A`:
* (Exercise 6(b) hint) `E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_QFx_eq`);
* `E(F̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)[I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_feA_eq`), and, for a constant
  `V`, `E(F̃ᵢ'VF̃ᵢ) = A'(Q ⊗ I_K)[V ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_feFVF_eq`);
* (Exercise 7(a)) `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with `gᵢ = εᵢ ⊗ xᵢ` (`exercise_5_7_a`), so
  `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` (`idn_feS_eq`).

Proved: Exercise 5(a) with its hint (`exercise_5_5_a`, `exercise_5_5_a_hint`), 5(b)
(`exercise_5_5_b`), Exercise 6 (`exercise_5_6_a`, `exercise_5_6_b`) and Exercise 7(b)
(`exercise_5_7_b`): (5.1.15) and (5.1.6) make `E(F̃'F̃)`, `E[F̃'E(η̃η̃')F̃]` and `E(F̃'η̃η̃'F̃)`
positive definite. Exercise 5(c) is in `GMMInterpretation`.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-- Hayashi, Analytical Exercise 6, p. 357: `(Q ⊗ I_K)A`, with `A` (`MK × #β`) stacking the
`Aₘ`; its `((m, j), a)` entry is `Σₕ qₘₕ(Aₕ)ⱼₐ`. -/
noncomputable def ecAq (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ :=
  Matrix.of fun r a => ∑ h, withinQ ι r.1 h * A h r.2 a

/-- Hayashi, (5.2.2), p. 330: the transformed regressors `F̃ᵢ = QFᵢ`. -/
noncomputable def ecFt (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) : Matrix ι p ℝ :=
  withinQ ι * ecF A x

/-- Hayashi, (5.1.15), p. 328: `E(QFᵢ ⊗ xᵢ)` (`MK × #β`), with `((m, j), a)` entry
`E[(QFᵢ)ₘₐxᵢⱼ]`. -/
noncomputable def ecQFx (P : Measure Ω) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ :=
  Matrix.of fun r a => ∫ ω, ecFt A (xO (X 0 ω)) r.1 a * xO (X 0 ω) r.2 ∂P

/-- Hayashi, **(5.1.15)**, p. 328: the identification condition for fixed-effects estimation,
`E(QFᵢ ⊗ xᵢ)` has full column rank. -/
def FEIdent (P : Measure Ω) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) : Prop :=
  (ecQFx P xO X A).rank = Fintype.card p

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
/-- The entries of `F̃ᵢ`: `(QFᵢ)ₘₐ = Σⱼ [(Q ⊗ I_K)A]₍ₘ,ⱼ₎ₐ xᵢⱼ`. -/
theorem idn_Ft_apply (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) (m : ι) (a : p) :
    ecFt A x m a = ∑ j, ecAq A ⟨m, j⟩ a * x j := by
  simp only [ecFt, ecF, ecAq, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring

omit [Fintype p] [DecidableEq p] in
/-- `(Q ⊗ I_K)` fixes `(Q ⊗ I_K)A`. -/
theorem idn_kronQ_Aq (A : ι → Matrix k p ℝ) :
    exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAq A = ecAq A := by
  ext ⟨m, j⟩ a
  have h1 : (exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAq A) ⟨m, j⟩ a =
      ∑ h, withinQ ι m h * ecAq A ⟨h, j⟩ a := by
    simp [exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
  rw [h1]
  simp only [ecAq, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, within_Q_idem]

omit [DecidableEq k] [DecidableEq p] in
/-- `E[(Σⱼuⱼxⱼ)(Σₗvₗxₗ)] = Σⱼ Σₗ uⱼvₗE(xⱼxₗ)`. -/
theorem idn_integral_bilin {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (u v : k → ℝ) :
    ∫ ω, (∑ j, u j * x ω j) * (∑ l, v l * x ω l) ∂P =
      ∑ j, ∑ l, u j * v l * ∫ ω, x ω j * x ω l ∂P := by
  have hjl : ∀ j l, Integrable (fun ω => u j * v l * (x ω j * x ω l)) P := fun j l =>
    ((lln_memLp_two_coord hx j).integrable_mul (lln_memLp_two_coord hx l)).const_mul _
  have e : ∀ ω, (∑ j, u j * x ω j) * (∑ l, v l * x ω l) =
      ∑ j, ∑ l, u j * v l * (x ω j * x ω l) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hjl j l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hjl j l]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

omit [DecidableEq k] [DecidableEq p] in
/-- `E[(Σₗuₗxₗ)xⱼ] = Σₗ uₗE(xₗxⱼ)`. -/
theorem idn_integral_lin {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (u : k → ℝ) (j : k) :
    ∫ ω, (∑ l, u l * x ω l) * x ω j ∂P = ∑ l, u l * ∫ ω, x ω l * x ω j ∂P := by
  have hl : ∀ l, Integrable (fun ω => u l * (x ω l * x ω j)) P := fun l =>
    ((lln_memLp_two_coord hx l).integrable_mul (lln_memLp_two_coord hx j)).const_mul _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun l _ => hl l]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [DecidableEq ι] in
/-- `([V ⊗ S]Aq)` entrywise. -/
theorem idn_kron_mul_apply (Aq : Matrix (Σ _ : ι, k) p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ)
    (m : ι) (j : k) (a : p) :
    (kronS V S * Aq) ⟨m, j⟩ a = ∑ h, V m h * ∑ l, S j l * Aq ⟨h, l⟩ a := by
  simp only [kronS, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
omit [DecidableEq ι] in
/-- `(Aq'[V ⊗ S]Aq)` entrywise. -/
theorem idn_quad_apply (Aq : Matrix (Σ _ : ι, k) p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ)
    (a b : p) : (Aqᵀ * kronS V S * Aq) a b =
      ∑ m, ∑ h, V m h * ∑ j, ∑ l, Aq ⟨m, j⟩ a * S j l * Aq ⟨h, l⟩ b := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, idn_kron_mul_apply, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- Hayashi, Analytical Exercise 6(b), hint (p. 358):
`E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`. -/
theorem idn_QFx_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    ecQFx P xO X A = kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X)) * ecAq A := by
  ext ⟨m, j⟩ a
  rw [idn_kron_mul_apply]
  simp only [ecQFx, Matrix.of_apply, idn_Ft_apply, idn_integral_lin hx, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [sigmaXX, ecX, Matrix.of_apply]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(F̃ᵢ'VF̃ᵢ) = A'(Q ⊗ I_K)[V ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` for a constant `V`. -/
theorem idn_feFVF_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (V : Matrix ι ι ℝ) :
    feFVF P (fun o => ecFt A (xO o)) V X =
      (ecAq A)ᵀ * kronS V (sigmaXX P (ecX xO X)) * ecAq A := by
  ext a b
  rw [idn_quad_apply]
  have e : ∀ ω, ((ecFt A (xO (X 0 ω)))ᵀ * V * ecFt A (xO (X 0 ω))) a b =
      ∑ m, ∑ h, V m h * ((∑ j, ecAq A ⟨m, j⟩ a * xO (X 0 ω) j) *
        (∑ l, ecAq A ⟨h, l⟩ b * xO (X 0 ω) l)) := fun ω => by
    have e' : ((ecFt A (xO (X 0 ω)))ᵀ * V * ecFt A (xO (X 0 ω))) a b =
        ∑ m, ∑ h, V m h * (ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
    rw [e']
    simp only [idn_Ft_apply]
  have hi : ∀ m h, Integrable (fun ω => V m h * ((∑ j, ecAq A ⟨m, j⟩ a * xO (X 0 ω) j) *
      (∑ l, ecAq A ⟨h, l⟩ b * xO (X 0 ω) l))) P := fun m h => by
    refine Integrable.const_mul ?_ _
    simp only [Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (((lln_memLp_two_coord hx j).const_mul (ecAq A ⟨m, j⟩ a)).integrable_mul
        ((lln_memLp_two_coord hx l).const_mul (ecAq A ⟨h, l⟩ b)))
  simp only [feFVF, Matrix.of_apply, e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hi m h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => hi m h]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_const_mul, idn_integral_bilin hx]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [sigmaXX, ecX, Matrix.of_apply]
  ring

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(F̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)[I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`. -/
theorem idn_feA_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    feA P (fun o => ecFt A (xO o)) X =
      (ecAq A)ᵀ * kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X)) * ecAq A := by
  rw [← idn_feFVF_eq hx A 1]
  ext a b
  simp only [feA, feFVF, Matrix.of_apply, Matrix.mul_one]

/-! ### Analytical Exercise 6 -/

/-- Hayashi, Analytical Exercise 6, p. 357: the stacked `MK × #β` matrix `A = (A₁', …, A_M')'`
with `Aₘ` picking `fᵢₘ` out of `xᵢ`. -/
def ecAst (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ := Matrix.of fun r a => A r.1 r.2 a

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Analytical Exercise 6(a)**, p. 357: `Fᵢ = (I_M ⊗ xᵢ')A`. -/
theorem exercise_5_6_a [DecidableEq ι] (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) (m : ι)
    (a : p) :
    ecF A x m a = (exKron (1 : Matrix ι ι ℝ) (Matrix.of fun (_ : Unit) j => x j) * ecAst A)
      ⟨m, ()⟩ a := by
  simp [ecF, ecAst, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply,
    Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype p] [DecidableEq p] in
/-- `(Q ⊗ I_K)A` is `Q ⊗ I_K` times the stacked `A`. -/
theorem idn_Aq_eq (A : ι → Matrix k p ℝ) :
    ecAq A = exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAst A := by
  ext ⟨m, j⟩ a
  simp [ecAq, ecAst, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]

omit [DecidableEq p] in
/-- `I_M ⊗ E(xᵢxᵢ')` is nonsingular when `E(xᵢxᵢ')` is. -/
theorem idn_kron_one_det {S : Matrix k k ℝ} (hS : S.det ≠ 0) :
    (kronS (1 : Matrix ι ι ℝ) S).det ≠ 0 := by
  rw [kronS_det, Matrix.det_one, one_pow, one_mul]
  exact pow_ne_zero _ hS

omit [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 6(b)**, pp. 357–358: when `E(xᵢxᵢ')` is nonsingular, the rank
condition (5.1.15) can be written as `rank[(Q ⊗ I_K)A] = #β` (the hint:
`E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`, `idn_QFx_eq`). -/
theorem exercise_5_6_b {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).det ≠ 0) :
    FEIdent P xO X A ↔ (ecAq A).rank = Fintype.card p := by
  rw [FEIdent, idn_QFx_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (idn_kron_one_det hxx)]

/-! ### Analytical Exercise 5(a) -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(fᵢₘₐxᵢⱼ) = (Aₘ'E(xᵢxᵢ'))ₐⱼ` and `E(fᵢₘₐfᵢₕᵦ) = (Aₘ'E(xᵢxᵢ')Aₕ)ₐᵦ`. -/
theorem idn_moments_f {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m h : ι) :
    (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) m a * xO (X 0 ω) j ∂P) =
        (A m)ᵀ * sigmaXX P (ecX xO X) ∧
      (Matrix.of fun a b => ∫ ω, ecF A (xO (X 0 ω)) m a * ecF A (xO (X 0 ω)) h b ∂P) =
        (A m)ᵀ * sigmaXX P (ecX xO X) * A h := by
  have hF : ∀ ω (g : ι) (c : p), ecF A (xO (X 0 ω)) g c = ∑ j, A g j c * xO (X 0 ω) j :=
    fun ω g c => by simp [ecF, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · ext a j
    simp only [Matrix.of_apply, hF, idn_integral_lin hx, Matrix.mul_apply, Matrix.transpose_apply,
      sigmaXX, ecX]
  · ext a b
    simp only [Matrix.of_apply, hF]
    rw [idn_integral_bilin hx]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sigmaXX, ecX, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [DecidableEq ι] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Hayashi, Analytical Exercise 5(a), hint (p. 356): since the elements of `fᵢₘ` are among
those of `xᵢ`, `E(fᵢₘfᵢₕ') = E(fᵢₘxᵢ')[E(xᵢxᵢ')]⁻¹E(xᵢfᵢₕ')` (with `E(xᵢxᵢ')` nonsingular). -/
theorem exercise_5_5_a_hint {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).det ≠ 0) (m h : ι) :
    (Matrix.of fun a b => ∫ ω, ecF A (xO (X 0 ω)) m a * ecF A (xO (X 0 ω)) h b ∂P) =
      (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) m a * xO (X 0 ω) j ∂P) *
        (sigmaXX P (ecX xO X))⁻¹ *
        (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) h a * xO (X 0 ω) j ∂P)ᵀ := by
  rw [(idn_moments_f hx A m h).2, (idn_moments_f hx A m m).1, (idn_moments_f hx A h h).1,
    Matrix.transpose_mul, Matrix.transpose_transpose, ols_sigmaXX_transpose,
    Matrix.mul_assoc ((A m)ᵀ * _), ← Matrix.mul_assoc _ (sigmaXX P (ecX xO X)),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hxx), Matrix.one_mul]

omit [DecidableEq p] [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 5(a)**, pp. 356–357: under (5.1.15) with `E(xᵢxᵢ')` positive
definite, `E(F̃ᵢ'F̃ᵢ)` is positive definite (hence invertible), and
`E(F̃ᵢ'F̃ᵢ) = E(QFᵢ ⊗ xᵢ)'(I_M ⊗ [E(xᵢxᵢ')]⁻¹)E(QFᵢ ⊗ xᵢ)`. -/
theorem exercise_5_5_a {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).PosDef) (hid : FEIdent P xO X A) :
    (feA P (fun o => ecFt A (xO o)) X).PosDef ∧
      feA P (fun o => ecFt A (xO o)) X = (ecQFx P xO X A)ᵀ *
        kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X))⁻¹ * ecQFx P xO X A := by
  have hdet := hxx.det_pos.ne'
  have hrank := (exercise_5_6_b hx A hdet).1 hid
  refine ⟨?_, ?_⟩
  · rw [idn_feA_eq hx]
    exact (theorem_A_4_1 _ _).2 (kronS_posDef Matrix.PosDef.one hxx) hrank
  · set S := sigmaXX P (ecX xO X)
    have hk : kronS (1 : Matrix ι ι ℝ) S⁻¹ * kronS 1 S = 1 := by
      rw [kronS_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
        kronS_one]
    have ht : (kronS (1 : Matrix ι ι ℝ) S * ecAq A)ᵀ = (ecAq A)ᵀ * kronS 1 S := by
      rw [Matrix.transpose_mul, kronS_transpose, Matrix.transpose_one, ols_sigmaXX_transpose]
    rw [idn_feA_eq hx, idn_QFx_eq hx, ht]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronS 1 S⁻¹), hk, Matrix.one_mul]

/-! ### Analytical Exercise 7 -/

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 7(a)**, p. 358: `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with
`gᵢ = εᵢ ⊗ xᵢ` (the fixed effect drops out since `Q1_M = 0`). -/
theorem exercise_5_7_a [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
    (γ : EuclideanSpace ℝ q) (o : O) :
    feFv (ecFt A (xO o)) (withinQ ι *ᵥ fun m => ecEta yO xO αO A B β γ o m) =
      mulVecE (ecAq A)ᵀ (WithLp.toLp 2 fun r => ecEps yO xO A B β γ o r.1 * xO o r.2) := by
  have hQη : withinQ ι *ᵥ (fun m => ecEta yO xO αO A B β γ o m) =
      withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m := by
    have e : (fun m => ecEta yO xO αO A B β γ o m) =
        (fun m => ecEps yO xO A B β γ o m) - fun _ => αO o := by
      funext m; simp [ecEta]
    rw [e, Matrix.mulVec_sub, (within_Q_mulVec_eq_zero_iff _).2 ⟨αO o, rfl⟩, sub_zero]
  rw [hQη]
  have hft : (ecFt A (xO o))ᵀ *ᵥ (withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m) =
      (ecFt A (xO o))ᵀ *ᵥ fun m => ecEps yO xO A B β γ o m := by
    rw [ecFt, Matrix.transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      within_Q_idem]
  ext a
  simp only [feFv, hft, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, idn_Ft_apply, Fintype.sum_sigma, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype p] [DecidableEq p] in
/-- `E[(Mg)(Mg)'] = M E(gg') M'` for a square-integrable random vector `g`. -/
theorem idn_integral_quad {κ : Type*} [Fintype κ] {P : Measure Ω}
    {g : Ω → EuclideanSpace ℝ κ} (hg : MemLp g 2 P) (M : Matrix p κ ℝ) :
    (Matrix.of fun a b => ∫ ω, mulVecE M (g ω) a * mulVecE M (g ω) b ∂P) =
      M * (Matrix.of fun r r' => ∫ ω, g ω r * g ω r' ∂P) * Mᵀ := by
  ext a b
  have hi : ∀ r r', Integrable (fun ω => M a r * M b r' * (g ω r * g ω r')) P := fun r r' =>
    ((lln_memLp_two_coord hg r).integrable_mul (lln_memLp_two_coord hg r')).const_mul _
  have e : ∀ ω, mulVecE M (g ω) a * mulVecE M (g ω) b =
      ∑ r, ∑ r', M a r * M b r' * (g ω r * g ω r') := fun ω => by
    simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
  rw [Matrix.of_apply]
  simp_rw [e]
  rw [integral_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun r' _ => hi r r']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum Finset.univ fun r' _ => hi r r']
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_const_mul]
  ring

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Propositions 5.1 and 5.3

Hayashi, *Econometrics* (2000), §5.2, pp. 330–336.

In the error-components data of `ErrorComponents` (`Fᵢ = (I_M ⊗ xᵢ')A`), the transformed
regressors are `F̃ᵢ = QFᵢ` (`ecFt`) and the transformed errors `η̃ᵢ = Qηᵢ` (`ecEt`); `Qyᵢ =
F̃ᵢβ + η̃ᵢ` (5.2.1) (`prop_Qy`), so the fixed-effects estimator (5.2.4) of the data (`ecFE`) is
the estimator of `Asymptotics` applied to `(F̃ᵢ, η̃ᵢ)`.

`FEModel` holds the hypotheses of Proposition 5.1 without (5.1.5): (5.1.1″), (5.1.2), (5.1.4),
(5.1.6) and (5.1.15), with the orthogonality conditions relaxed to (5.2.6)
`E(fᵢₘ·ηᵢₕ) = 0` for all `m, h`, and finite second moments. An error-components model satisfying
(5.1.15) is such a model (`prop_feModel_of_ecModel`).

Proved:
* (5.2.10) `E(F̃ᵢ'η̃ᵢ) = 0` (`eq_5_2_10`); (5.1.6) implies `E(xᵢxᵢ')` positive definite
  (`prop_sigmaXX_posDef`);
* **Analytical Exercise 7(b)**: `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` is positive
  definite (`prop_feS_eq`, `exercise_5_7_b`);
* (5.2.11) under conditional homoskedasticity `E(η̃ᵢη̃ᵢ' | xᵢ) = E(η̃ᵢη̃ᵢ') = QΣQ` and
  `E(F̃'η̃η̃'F̃) = E[F̃'E(η̃η̃')F̃]` (`eq_5_2_11`); **Analytical Exercise 5(b)**
  (`exercise_5_5_b`);
* **Proposition 5.1** (`prop_5_1_a`, `prop_5_1_b`) and **Proposition 5.3** (`prop_5_3_a`,
  `prop_5_3_b`);
* the spherical case (5.2.12)–(5.2.14) (`eq_5_2_12`, `eq_5_2_13`, `eq_5_2_14`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-- Hayashi, (5.2.2), p. 330: the transformed error `η̃ᵢ = Qηᵢ`. -/
noncomputable def ecEt (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) : ι → ℝ :=
  withinQ ι *ᵥ fun m => ecEta yO xO αO A B β γ o m

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator computed from the data,
`((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹(1/n)ΣF̃ᵢ'Qyᵢ`. -/
noncomputable def ecFE (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ)
    (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ p :=
  feEstT (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, **(5.2.1)**, p. 330: `Qyᵢ = F̃ᵢβ + η̃ᵢ` (the fixed effect and the common
regressors are wiped out by `Q`). -/
theorem prop_Qy [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) :
    withinQ ι *ᵥ yO o = ecFt A (xO o) *ᵥ β.ofLp + ecEt yO xO αO A B β γ o := by
  have e : yO o = ecF A (xO o) *ᵥ β.ofLp +
      (fun _ => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) +
        fun m => ecEta yO xO αO A B β γ o m := by
    funext m
    simp only [ecEta, ecEps, ecF, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    ring
  rw [ecEt, ecFt, e, eq_5_2_1]

omit [DecidableEq k] [DecidableEq q] in
omit mΩ in
omit [MeasurableSpace O] in
/-- The data's fixed-effects estimator is the estimator on `(F̃ᵢ, η̃ᵢ)` with `ỹᵢ = F̃ᵢβ + η̃ᵢ`. -/
theorem prop_ecFE_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) :
    (ecFE yO xO A X : ℕ → Ω → EuclideanSpace ℝ p) = feEstT (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) := by
  funext n ω
  simp only [ecFE, prop_Qy yO xO αO A B β γ]

variable (P : Measure Ω) (X : ℕ → Ω → O) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
  (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
  (γ : EuclideanSpace ℝ q) in
/-- Hayashi, the hypotheses of **Proposition 5.3** (p. 336), i.e. those of Proposition 5.1
(p. 331) without (5.1.5): (5.1.1″), (5.1.2), (5.1.4), (5.1.6), (5.1.15), and the orthogonality
conditions (5.2.6) `E(fᵢₘ·ηᵢₕ) = 0` for all `m, h` in place of the SUR assumption (5.1.8b);
with finite second moments of `xᵢ`, `αᵢ` and `εᵢ`. -/
structure FEModel : Prop where
  /-- (5.1.2): `{Xᵢ}` is i.i.d. -/
  iid : RandomSample P X
  /-- `yᵢ` is measurable. -/
  meas_y : Measurable yO
  /-- `xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `αᵢ` is measurable. -/
  meas_α : Measurable αO
  /-- `E‖xᵢ‖² < ∞`. -/
  x_sq : MemLp (fun ω => xO (X 0 ω)) 2 P
  /-- `E(αᵢ²) < ∞`. -/
  α_sq : MemLp (fun ω => αO (X 0 ω)) 2 P
  /-- `E(εᵢₘ²) < ∞`. -/
  eps_sq : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P
  /-- (5.2.6): `E(fᵢₘₐηᵢₕ) = 0` for all `m, h`. -/
  orth : ∀ m h a, ∫ ω, ecF A (xO (X 0 ω)) m a * ecEta yO xO αO A B β γ (X 0 ω) h ∂P = 0
  /-- (5.1.4): `E(Zᵢ ⊗ xᵢ)` has full column rank. -/
  ident_RE : Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P
  /-- (5.1.6): `E(gᵢgᵢ')` is nonsingular. -/
  S_nonsing : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0
  /-- (5.1.15): `E(QFᵢ ⊗ xᵢ)` has full column rank. -/
  ident : FEIdent P xO X A

/-! ### Moments -/


omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- The coordinates of `xᵢ` are square integrable. -/
theorem prop_memLp_x {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (j : k) : MemLp (fun ω => xO (X 0 ω) j) 2 P :=
  lln_memLp_two_coord hx j

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace O] in
/-- `ηᵢₘ = εᵢₘ − αᵢ` is square integrable. -/
theorem prop_memLp_eta {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hε : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P) (m : ι) :
    MemLp (fun ω => ecEta yO xO αO A B β γ (X 0 ω) m) 2 P :=
  (hε m).sub hα

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The entries of `F̃ᵢ = QFᵢ` are square integrable. -/
theorem prop_memLp_Ft {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m : ι) (a : p) :
    MemLp (fun ω => ecFt A (xO (X 0 ω)) m a) 2 P := by
  simp only [idn_Ft_apply]
  exact memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype ι] [DecidableEq ι] [Fintype p] [MeasurableSpace O] in
/-- The entries of `Fᵢ` are square integrable. -/
theorem prop_memLp_F {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m : ι) (a : p) :
    MemLp (fun ω => ecF A (xO (X 0 ω)) m a) 2 P := by
  have e : (fun ω => ecF A (xO (X 0 ω)) m a) = fun ω => ∑ j, A m j a * xO (X 0 ω) j := by
    funext ω; simp [ecF, Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- The entries of `η̃ᵢ = Qηᵢ` are square integrable. -/
theorem prop_memLp_Et {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hε : ∀ m, MemLp (fun ω => ecEps yO xO A B β γ (X 0 ω) m) 2 P) (h : ι) :
    MemLp (fun ω => ecEt yO xO αO A B β γ (X 0 ω) h) 2 P := by
  simp only [ecEt, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun g _ => (prop_memLp_eta hα hε g).const_mul _

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
/-- `F̃ᵢ` is a measurable function of the observation. -/
theorem prop_measurable_Ft {xO : O → EuclideanSpace ℝ k} (hx : Measurable xO)
    (A : ι → Matrix k p ℝ) : Measurable fun o => ecFt A (xO o) := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [idn_Ft_apply]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((covstat_measurable_coord j).comp hx)

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `η̃ᵢ` is a measurable function of the observation. -/
theorem prop_measurable_Et {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    (hy : Measurable yO) (hx : Measurable xO) (hα : Measurable αO) (A : ι → Matrix k p ℝ)
    (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) :
    Measurable (ecEt yO xO αO A B β γ) := by
  refine measurable_pi_iff.2 fun h => ?_
  simp only [ecEt, Matrix.mulVec, dotProduct, ecEta]
  exact Finset.measurable_sum _ fun g _ =>
    measurable_const.mul ((ec_measurable_eps hy hx A B β γ g).sub hα)

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- `Qηᵢ = Qεᵢ`: the fixed effect drops out. -/
theorem prop_Qeta [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (o : O) :
    ecEt yO xO αO A B β γ o = withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m := by
  have e : (fun m => ecEta yO xO αO A B β γ o m) =
      (fun m => ecEps yO xO A B β γ o m) - fun _ => αO o := by
    funext m; simp [ecEta]
  rw [ecEt, e, Matrix.mulVec_sub, (within_Q_mulVec_eq_zero_iff _).2 ⟨αO o, rfl⟩, sub_zero]

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit mΩ [MeasurableSpace O] in
/-- `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with Chapter 4's `gᵢ` (Exercise 7(a)). -/
theorem prop_Fv_eq [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q)
    (X : ℕ → Ω → O) (ω : Ω) :
    feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) =
      mulVecE (ecAq A)ᵀ (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X)
        (ecZ A B xO X) (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω) := by
  rw [ecEt, exercise_5_7_a]
  congr 1
  ext r
  rw [ec_meG_apply]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.10)**, p. 332: under (5.2.6), `E(F̃ᵢ'η̃ᵢ) = E(Fᵢ'Qηᵢ) =
ΣₘΣₕ qₘₕE(fᵢₘηᵢₕ) = 0`. -/
theorem eq_5_2_10 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ)
    (a : p) :
    ∫ ω, feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) a ∂P = 0 := by
  have e : ∀ ω, feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω)) a =
      ∑ g, ∑ h, withinQ ι g h *
        (ecF A (xO (X 0 ω)) g a * ecEta yO xO αO A B β γ (X 0 ω) h) := fun ω => by
    have hq := (fe_Q_gram (ecF A (xO (X 0 ω)))
      (fun m => ecEta yO xO αO A B β γ (X 0 ω) m)).2
    simp only [feFv, ecEt, ecFt, hq, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  have hi : ∀ g h', Integrable (fun ω => withinQ ι g h' *
      (ecF A (xO (X 0 ω)) g a * ecEta yO xO αO A B β γ (X 0 ω) h')) P := fun g h' =>
    ((prop_memLp_F h.x_sq A g a).integrable_mul
      (prop_memLp_eta h.α_sq h.eps_sq h')).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun h' _ => hi g h']
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [integral_finsetSum _ fun h' _ => hi g h']
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [integral_const_mul, h.orth g h' a, mul_zero]

omit [DecidableEq p] [DecidableEq q] in
/-- `F̃ᵢ'η̃ᵢ` is square integrable (as `A'(Q ⊗ I_K)gᵢ` with `E‖gᵢ‖² < ∞`). -/
theorem prop_memLp_Fv [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    MemLp (fun ω => feFv (ecFt A (xO (X 0 ω))) (ecEt yO xO αO A B β γ (X 0 ω))) 2 P := by
  simp only [prop_Fv_eq yO xO αO A B β γ X]
  refine MemLp.of_eval_piLp fun a => ?_
  simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun r _ => (lln_memLp_two_coord h.g_sq r).const_mul _

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Analytical Exercise 7 (p. 358): `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A`. -/
theorem prop_feS_eq [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X =
      (ecAq A)ᵀ * meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
        (fun _ => ecX xO X) (fun _ => ecDelta β γ) * ecAq A := by
  have h1 := idn_integral_quad h.g_sq (ecAq A)ᵀ
  rw [Matrix.transpose_transpose] at h1
  unfold meSmat
  rw [← h1]
  ext a b
  simp only [feS, Matrix.of_apply, prop_Fv_eq yO xO αO A B β γ X]

/-! ### Nonsingularity -/

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
/-- `ΣⱼΣₗ vⱼvₗMⱼₗ = v'Mv`. -/
theorem prop_quad_eq (M : Matrix k k ℝ) (v : k → ℝ) :
    ∑ j, ∑ l, v j * v l * M j l = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, p. 324 (with (5.1.6)): if `E(gᵢgᵢ')` is nonsingular, `gᵢ = εᵢ ⊗ xᵢ`, then
`E(xᵢxᵢ')` is positive definite: a nonzero `v` with `v'xᵢ = 0` almost surely would give
`E(gᵢgᵢ')(eₘ ⊗ v) = 0`. -/
theorem prop_sigmaXX_posDef [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (hx : MemLp (fun ω => xO (X 0 ω)) 2 P)
    (hg : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0) 2 P)
    (hS : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).det ≠ 0) :
    (sigmaXX P (ecX xO X)).PosDef := by
  set g := meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
    (fun _ => ecX xO X) (fun _ => ecDelta β γ) with hgdef
  have hPSD : (sigmaXX P (ecX xO X)).PosSemidef := homo3_sigmaXX_posSemidef (x := ecX xO X) hx
  rw [hPSD.posDef_iff_det_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set u : Ω → ℝ := fun ω => ∑ j, v j * xO (X 0 ω) j with hu
  have hu2 : MemLp u 2 P := memLp_finsetSum _ fun j _ => (lln_memLp_two_coord hx j).const_mul _
  have hq : ∫ ω, u ω * u ω ∂P = 0 := by
    rw [hu, idn_integral_bilin hx]
    change ∑ j, ∑ l, v j * v l * sigmaXX P (ecX xO X) j l = 0
    rw [prop_quad_eq, hv, dotProduct_zero]
  have hu0 : u =ᵐ[P] 0 := by
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (u ω))
      (hu2.integrable_mul hu2)).1 hq
    filter_upwards [h2] with ω hω
    exact mul_self_eq_zero.1 hω
  set m₀ := Classical.arbitrary ι
  set w : (Σ _ : ι, k) → ℝ := fun r => if r.1 = m₀ then v r.2 else 0 with hw
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv0
    funext j
    have := congrFun h0 ⟨m₀, j⟩
    simpa [hw] using this
  apply hS
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, funext fun r => ?_⟩
  have hgw : ∀ ω, ∑ r', g 0 ω r' * w r' = ecEps yO xO A B β γ (X 0 ω) m₀ * u ω := fun ω => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single m₀ (fun b _ hb => Finset.sum_eq_zero fun j _ => by
      simp [hw, hb]) (by simp)]
    simp only [hw, hu, Finset.mul_sum, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgdef, ec_meG_apply]
    ring
  have hi : ∀ r', Integrable (fun ω => g 0 ω r * g 0 ω r' * w r') P := fun r' =>
    ((lln_memLp_two_coord hg r).integrable_mul (lln_memLp_two_coord hg r')).mul_const _
  simp only [Matrix.mulVec, dotProduct, meSmat, Matrix.of_apply, Pi.zero_apply]
  rw [← hgdef]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun r' _ => hi r']
  have e : (fun ω => ∑ r', g 0 ω r * g 0 ω r' * w r') =ᵐ[P] fun _ => 0 := by
    filter_upwards [hu0] with ω hω
    simp only [mul_assoc, ← Finset.mul_sum, hgw, hω, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae e, integral_zero]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 7(b)**, p. 358: under (5.1.6) and (5.1.15),
`E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` is positive definite. -/
theorem exercise_5_7_b [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X).PosDef := by
  have hSpsd : (meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ)).PosSemidef :=
    homo3_sigmaXX_posSemidef h.g_sq
  have hSpd := (hSpsd.posDef_iff_det_ne_zero).2 h.S_nonsing
  have hrank := (exercise_5_6_b h.x_sq A
    (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing).det_pos.ne').1 h.ident
  rw [prop_feS_eq h]
  exact (theorem_A_4_1 _ _).2 hSpd hrank

omit [DecidableEq k] [DecidableEq p] [Fintype p] in
/-- `A'(Q ⊗ I_K)[QVQ ⊗ S](Q ⊗ I_K)A = A'(Q ⊗ I_K)[V ⊗ S](Q ⊗ I_K)A`. -/
theorem prop_absorb (A : ι → Matrix k p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ) :
    (ecAq A)ᵀ * kronS (withinQ ι * V * withinQ ι) S * ecAq A =
      (ecAq A)ᵀ * kronS V S * ecAq A := by
  classical
  have hk : kronS (withinQ ι * V * withinQ ι) S =
      kronS (withinQ ι) 1 * kronS V S * kronS (withinQ ι) 1 := by
    rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one]
  have hQA : kronS (withinQ ι) (1 : Matrix k k ℝ) * ecAq A = ecAq A := idn_kronQ_Aq A
  have hAQ : (ecAq A)ᵀ * kronS (withinQ ι) (1 : Matrix k k ℝ) = (ecAq A)ᵀ := by
    have := congrArg Matrix.transpose hQA
    rwa [Matrix.transpose_mul, kronS_transpose, within_Q_transpose, Matrix.transpose_one] at this
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQ, Matrix.mul_assoc, hQA]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.11)**, p. 332: under conditional homoskedasticity (5.1.5),
`E(η̃ᵢη̃ᵢ') = QE(εᵢεᵢ')Q = QΣQ` and `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ]`, so the asymptotic
variance of Proposition 5.1 is (5.2.7). -/
theorem eq_5_2_11 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    feV P (ecEt yO xO αO A B β γ) X = withinQ ι * σ * withinQ ι ∧
    feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X =
      feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X := by
  have hx : ∀ t, Measurable (ecX xO X t) := fun t => h.meas_x.comp (h.iid.measurable t)
  have hσ := homo_sigma_eq (kk := fun _ => k) (ll := fun _ => p ⊕ q) (fun _ => hx) h47
  refine ⟨?_, ?_⟩
  · have hε2 : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEps yO xO A B β γ (X 0 ω) m :
        EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => h.eps_sq m
    have h1 := idn_integral_quad hε2 (withinQ ι)
    have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
        ecEps yO xO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
        (WithLp.toLp 2 fun m => ecEps yO xO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
        σ := by
      rw [← hσ]
      ext m h'
      simp only [meSigma, Matrix.of_apply, ec_olsErr]
    rw [hs, within_Q_transpose] at h1
    rw [← h1]
    ext m h'
    simp only [feV, Matrix.of_apply, prop_Qeta yO xO αO A B β γ]
    rfl
  · rw [prop_feS_eq h, idn_feFVF_eq h.x_sq, prop_absorb,
      eq_4_5_9 (xc := ecX xO X) hx h.g_sq h47]

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 5(b)**, p. 357: under (5.1.5), (5.1.6) and (5.1.15),
`E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ] = E(QFᵢ ⊗ xᵢ)'(Σ ⊗ [E(xᵢxᵢ')]⁻¹)E(QFᵢ ⊗ xᵢ)` is positive definite. -/
theorem exercise_5_5_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    (feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X).PosDef ∧
      feFVF P (fun o => ecFt A (xO o)) (withinQ ι * σ * withinQ ι) X =
        (ecQFx P xO X A)ᵀ * kronS σ (sigmaXX P (ecX xO X))⁻¹ * ecQFx P xO X A := by
  refine ⟨(eq_5_2_11 h h47).2 ▸ exercise_5_7_b h, ?_⟩
  have hdet := (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing).det_pos.ne'
  set S := sigmaXX P (ecX xO X)
  have ht : (kronS (1 : Matrix ι ι ℝ) S * ecAq A)ᵀ = (ecAq A)ᵀ * kronS 1 S := by
    rw [Matrix.transpose_mul, kronS_transpose, Matrix.transpose_one, ols_sigmaXX_transpose]
  have hk : kronS (1 : Matrix ι ι ℝ) S * kronS σ S⁻¹ * kronS 1 S = kronS σ S := by
    rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
  rw [idn_feFVF_eq h.x_sq, prop_absorb, idn_QFx_eq h.x_sq, ht]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (kronS 1 S), ← Matrix.mul_assoc (kronS 1 S * kronS σ S⁻¹), hk]

/-! ### Propositions 5.1 and 5.3 -/

omit [DecidableEq p] [DecidableEq q] in
/-- The second moments used by the fixed-effects asymptotics exist in `FEModel`. -/
theorem prop_integrable [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (∀ m a h' b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h' b) P) ∧
    (∀ m h' a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) h') P) ∧
    (∀ m h', Integrable (fun ω => ecEt yO xO αO A B β γ (X 0 ω) m *
      ecEt yO xO αO A B β γ (X 0 ω) h') P) :=
  ⟨fun m a h' b => (prop_memLp_Ft h.x_sq A m a).integrable_mul (prop_memLp_Ft h.x_sq A h' b),
    fun m h' a => (prop_memLp_Ft h.x_sq A m a).integrable_mul
      (prop_memLp_Et h.α_sq h.eps_sq h'),
    fun m h' => (prop_memLp_Et h.α_sq h.eps_sq m).integrable_mul
      (prop_memLp_Et h.α_sq h.eps_sq h')⟩

omit [DecidableEq q] in
/-- `E(F̃ᵢ'F̃ᵢ)` is nonsingular in `FEModel` (Analytical Exercise 5(a)). -/
theorem prop_feA_det [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) :
    (feA P (fun o => ecFt A (xO o)) X).det ≠ 0 :=
  (exercise_5_5_a h.x_sq A (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing)
    h.ident).1.det_pos.ne'

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.3(a)** (p. 336): without conditional homoskedasticity, the
fixed-effects estimator (5.2.4) is consistent and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)[E(F̃ᵢ'F̃ᵢ)]⁻¹` (5.2.23), and this asymptotic variance
is positive definite (Analytical Exercises 5(a), 7). -/
theorem prop_5_3_a [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (ecFE yO xO A X n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹)) ∧
    ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹).PosDef := by
  obtain ⟨hFF, hFe, -⟩ := prop_integrable h
  have hF := prop_measurable_Ft h.meas_x A
  have he := prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ
  have hApd := (exercise_5_5_a h.x_sq A (prop_sigmaXX_posDef h.x_sq h.g_sq h.S_nonsing)
    h.ident).1
  rw [prop_ecFE_eq yO xO αO A B β γ X]
  refine ⟨feasy_consistent h.iid hF he (fun m a b => hFF m a m b) (fun m a => hFe m m a)
      (eq_5_2_10 h) (prop_feA_det h) β,
    feasy_normal h.iid hF he (fun m a b => hFF m a m b) (eq_5_2_10 h) (prop_memLp_Fv h)
      (prop_feA_det h) β, ?_⟩
  have := (theorem_A_4_1 _ (feA P (fun o => ecFt A (xO o)) X)⁻¹).2 (exercise_5_7_b h)
    ((basic_rank_eq_card_iff _).2 hApd.inv.det_pos.ne')
  rwa [Matrix.transpose_nonsing_inv, feasy_feA_transpose] at this

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.3(b)** (p. 336): under the fourth-moment conditions (an adaptation
of Assumption 4.6), the estimate (5.2.24) built from the fixed-effects residuals
`η̂ᵢ = ỹᵢ − F̃ᵢβ̂_FE` is consistent for (5.2.23). -/
theorem prop_5_3_b [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ)
    (h4ee : ∀ m h' a b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) m *
      (ecFt A (xO (X 0 ω)) h' b * ecEt yO xO αO A B β γ (X 0 ω) h')) P)
    (h4ef : ∀ m h' a b c, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecEt yO xO αO A B β γ (X 0 ω) m * (ecFt A (xO (X 0 ω)) h' b * ecFt A (xO (X 0 ω)) h' c)) P)
    (h4ff : ∀ m h' a b c d, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a *
      ecFt A (xO (X 0 ω)) m b * (ecFt A (xO (X 0 ω)) h' c * ecFt A (xO (X 0 ω)) h' d)) P) :
    PlimMat P (feAvarRob (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feS P (fun o => ecFt A (xO o)) (ecEt yO xO αO A B β γ) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, hFe, -⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  rw [hyt]
  exact feasy_robust_avar h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) (fun m a b => hFF m a m b)
    (fun m a => hFe m m a) h4ee h4ef h4ff (eq_5_2_10 h) (prop_feA_det h) β

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.1(a)** (p. 331): under conditional homoskedasticity (5.1.5) the
fixed-effects estimator is consistent and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ][E(F̃ᵢ'F̃ᵢ)]⁻¹` (5.2.7), `E(η̃ᵢη̃ᵢ') = QΣQ`. -/
theorem prop_5_1_a [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : FEModel P X yO xO αO A B β γ)
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) P (ecY yO X) (ecZ A B xO X)
      (fun _ => ecX xO X) (fun _ => ecDelta β γ) σ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (ecFE yO xO A X n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹)) := by
  obtain ⟨h1, h2, -⟩ := prop_5_3_a h
  obtain ⟨hV, hS⟩ := eq_5_2_11 h h47
  rw [hS, ← hV] at h2
  exact ⟨h1, h2⟩

omit [DecidableEq q] in
/-- Hayashi, **Proposition 5.1(b)** (p. 331): under (5.1.5), the estimate (5.2.8) with the
residual covariance `V̂` of (5.2.9) is consistent for (5.2.7). -/
theorem prop_5_1_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    PlimMat P (feAvarHomo (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      ((feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  rw [hyt]
  exact feasy_homo_avar h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β

/-! ### The spherical case and the SSR (Analytical Exercise 3) -/

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **(5.2.12)**, p. 333: if `E(ηᵢηᵢ') = σ_η²I_M` then `E(η̃ᵢη̃ᵢ') = σ_η²Q`. -/
theorem eq_5_2_12 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) :
    feV P (ecEt yO xO αO A B β γ) X = s • withinQ ι := by
  have hη : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m :
      EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => prop_memLp_eta h.α_sq h.eps_sq m
  have h1 := idn_integral_quad hη (withinQ ι)
  have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
      ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
      (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
      s • 1 := by
    ext m h'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    exact hsph m h'
  rw [hs, within_Q_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, within_Q_idem]
    at h1
  rw [← h1]
  rfl

omit [DecidableEq k] [DecidableEq p] in
omit [DecidableEq ι] [Fintype p] [MeasurableSpace O] in
/-- `E(F̃ᵢ'(sV)F̃ᵢ) = s·E(F̃ᵢ'VF̃ᵢ)`. -/
theorem prop_feFVF_smul (P : Measure Ω) (FO : O → Matrix ι p ℝ) (V : Matrix ι ι ℝ) (s : ℝ)
    (X : ℕ → Ω → O) : feFVF P FO (s • V) X = s • feFVF P FO V X := by
  ext a b
  simp only [feFVF, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    smul_eq_mul, integral_const_mul]

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- `E(F̃ᵢ'QF̃ᵢ) = E(F̃ᵢ'F̃ᵢ)` since `QF̃ᵢ = F̃ᵢ`. -/
theorem prop_feFVF_Q {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    feFVF P (fun o => ecFt A (xO o)) (withinQ ι) X = feA P (fun o => ecFt A (xO o)) X := by
  rw [idn_feFVF_eq hx, idn_feA_eq hx, ← prop_absorb A 1, Matrix.mul_one, within_Q_idem]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.13)**, p. 333: if `E(η̃ᵢη̃ᵢ') = σ_η²Q` (the spherical case (5.2.12)), the
asymptotic variance (5.2.7) simplifies to `σ_η²[E(F̃ᵢ'F̃ᵢ)]⁻¹`. -/
theorem eq_5_2_13 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hV : feV P (ecEt yO xO αO A B β γ) X = s • withinQ ι) :
    (feA P (fun o => ecFt A (xO o)) X)⁻¹ *
        feFVF P (fun o => ecFt A (xO o)) (feV P (ecEt yO xO αO A B β γ) X) X *
        (feA P (fun o => ecFt A (xO o)) X)⁻¹ = s • (feA P (fun o => ecFt A (xO o)) X)⁻¹ := by
  rw [hV, prop_feFVF_smul, prop_feFVF_Q h.x_sq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (prop_feA_det h)), Matrix.one_mul]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.14)**, p. 333: if `σ̂²_η →p σ²_η`, then
`σ̂²_η·((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹ →p σ²_η[E(F̃ᵢ'F̃ᵢ)]⁻¹`, the spherical asymptotic variance (5.2.13). -/
theorem eq_5_2_14 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ} {sh : ℕ → Ω → ℝ}
    (hs : TendstoInMeasure P sh atTop (fun _ => s)) :
    PlimMat P (fun n ω => sh n ω • (feSFF (fun i ω => ecFt A (xO (X i ω))) n ω)⁻¹)
      (s • (feA P (fun o => ecFt A (xO o)) X)⁻¹) := by
  obtain ⟨hFF, -, -⟩ := prop_integrable h
  have hAi := cmt_plimMat_inv (feasy_plim_SFF h.iid (prop_measurable_Ft h.meas_x A)
    (fun m a b => hFF m a m b)) (prop_feA_det h)
  exact fun a b => cmt_plim_mul hs (hAi a b)

/-- Hayashi, (5.2.15), p. 333: `SSR = Σᵢ(ỹᵢ − F̃ᵢβ̂_FE)'(ỹᵢ − F̃ᵢβ̂_FE)` for a sample of size
`n`. -/
noncomputable def feSSRn (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  ∑ i ∈ Finset.range n, feResid Ft yt n i ω ⬝ᵥ feResid Ft yt n i ω

omit [DecidableEq ι] in
omit mΩ in
/-- `SSR/n = tr V̂`. -/
theorem prop_SSR_trace (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    feSSRn Ft yt n ω / n = ∑ m, feVhat Ft yt n ω m m := by
  simp only [feSSRn, feVhat, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    smul_eq_mul, dotProduct, ← Finset.mul_sum, div_eq_inv_mul]
  rw [Finset.sum_comm]

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 3**, pp. 355–356: in the error-components model with the
spherical assumption `E(ηᵢηᵢ') = σ_η²I_M`, `plim SSR/n = (M − 1)σ_η²`. -/
theorem exercise_5_3 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) :
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω / n) atTop
      (fun _ => ((Fintype.card ι : ℝ) - 1) * s) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  have hyt : (fun i ω => withinQ ι *ᵥ yO (X i ω)) = fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp +
      ecEt yO xO αO A B β γ (X i ω) := by
    funext i ω; exact prop_Qy yO xO αO A B β γ (X i ω)
  have hV := feasy_plim_Vhat h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β
  rw [eq_5_2_12 h hsph] at hV
  have htr := setup_plim_sum Finset.univ fun m _ => hV m m
  have hlim : ∑ m, (s • withinQ ι) m m = ((Fintype.card ι : ℝ) - 1) * s := by
    have := within_Q_trace (ι := ι)
    simp only [Matrix.trace, Matrix.diag] at this
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, this]
    ring
  rw [hlim] at htr
  rw [hyt]
  refine htr.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun _ => rfl)
  exact (prop_SSR_trace _ _ n ω).symm

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Analytical Exercise 3, hint (p. 355): with `vᵢ = C'yᵢ − C'Fᵢβ` (`C'1_M = 0`) and
`E(ηᵢηᵢ') = σ_η²I`, `E(vᵢvᵢ') = σ_η²C'C`. -/
theorem exercise_5_3_hint {κ : Type*} [Finite κ] {P : Measure Ω} {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h' ∂P =
      if m = h' then s else 0) (C : Matrix ι κ ℝ) (hC : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    (Matrix.of fun a b => ∫ ω, (Cᵀ *ᵥ (yO (X 0 ω) - ecF A (xO (X 0 ω)) *ᵥ β.ofLp)) a *
      (Cᵀ *ᵥ (yO (X 0 ω) - ecF A (xO (X 0 ω)) *ᵥ β.ofLp)) b ∂P) = s • (Cᵀ * C) := by
  have := Fintype.ofFinite κ
  have hv : ∀ o, Cᵀ *ᵥ (yO o - ecF A (xO o) *ᵥ β.ofLp) =
      Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m := fun o => by
    have e : yO o - ecF A (xO o) *ᵥ β.ofLp = (fun m => ecEta yO xO αO A B β γ o m) +
        ((Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) • fun _ => (1 : ℝ) := by
      funext m
      simp only [ecEta, ecEps, ecF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, hC, smul_zero, add_zero]
  have hη : MemLp (fun ω => (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m :
      EuclideanSpace ℝ ι)) 2 P := MemLp.of_eval_piLp fun m => prop_memLp_eta h.α_sq h.eps_sq m
  have h1 := idn_integral_quad hη Cᵀ
  have hs : (Matrix.of fun r r' => ∫ ω, (WithLp.toLp 2 fun m =>
      ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r *
      (WithLp.toLp 2 fun m => ecEta yO xO αO A B β γ (X 0 ω) m : EuclideanSpace ℝ ι) r' ∂P) =
      s • 1 := by
    ext m h'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    exact hsph m h'
  rw [hs, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
  rw [← h1]
  ext a b
  simp only [Matrix.of_apply, hv]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [MeasurableSpace O] in
/-- If `Sₙ/n →p L` then `Sₙ/(an − c) →p L/a` for `a > 0`. -/
theorem prop_div_affine {P : Measure Ω} {S : ℕ → Ω → ℝ} {L : ℝ}
    (hS : TendstoInMeasure P (fun n ω => S n ω / n) atTop (fun _ => L)) {a c : ℝ} (ha : 0 < a) :
    TendstoInMeasure P (fun n ω => S n ω / (a * n - c)) atTop (fun _ => L / a) := by
  have hdet : Tendsto (fun n : ℕ => (n : ℝ) / (a * n - c)) atTop (𝓝 (1 / a)) := by
    have h1 : Tendsto (fun n : ℕ => a - c / (n : ℝ)) atTop (𝓝 (a - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [sub_zero] at h1
    have h2 := h1.inv₀ ha.ne'
    rw [← one_div] at h2
    refine (h2.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only []
    rw [← one_div, show a - c / (n : ℝ) = (a * n - c) / n by field_simp, one_div_div]
  have h := cmt_plim_mul hS (modes_tendstoInMeasure_of_tendsto_const (P := P) hdet)
  rw [show L * (1 / a) = L / a by ring] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
    (Eventually.of_forall fun _ => rfl)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [div_mul_div_cancel₀ hn0]

omit [DecidableEq q] in
/-- Hayashi, **(5.2.16)–(5.2.17)**, p. 334 (with Analytical Exercise 3): under the spherical
assumption, `SSR/(Mn − n − #β)` and `SSR/(Mn − n)` are consistent for `σ_η²`, while the usual
pooled-OLS estimate `SSR/(Mn − #β)` converges to `(M − 1)σ_η²/M`, so it is not consistent when
`σ_η² ≠ 0`. -/
theorem eq_5_2_17 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) {s : ℝ}
    (hsph : ∀ m h', ∫ ω, ecEta yO xO αO A B β γ (X 0 ω) m * ecEta yO xO αO A B β γ (X 0 ω) h'
      ∂P = if m = h' then s else 0) (hM : 2 ≤ Fintype.card ι) :
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - n - Fintype.card p)) atTop (fun _ => s) ∧
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - n)) atTop (fun _ => s) ∧
    TendstoInMeasure P (fun n ω => feSSRn (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω /
        ((Fintype.card ι : ℝ) * n - Fintype.card p)) atTop
      (fun _ => ((Fintype.card ι : ℝ) - 1) * s / Fintype.card ι) := by
  have h3 := exercise_5_3 h hsph
  have hM1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hM
    linarith
  have hM0 : (0 : ℝ) < Fintype.card ι := by linarith
  have e1 : ∀ n : ℕ, (Fintype.card ι : ℝ) * n - n - Fintype.card p =
      ((Fintype.card ι : ℝ) - 1) * n - Fintype.card p := fun n => by ring
  have e2 : ∀ n : ℕ, (Fintype.card ι : ℝ) * n - n = ((Fintype.card ι : ℝ) - 1) * n - 0 :=
    fun n => by ring
  have hs : ((Fintype.card ι : ℝ) - 1) * s / ((Fintype.card ι : ℝ) - 1) = s := by
    field_simp
  refine ⟨?_, ?_, prop_div_affine h3 hM0⟩
  · simp only [e1]
    rw [← hs]
    exact prop_div_affine h3 hM1
  · simp only [e2]
    rw [← hs]
    exact prop_div_affine h3 hM1

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, p. 331: the error-components model with (5.1.15) satisfies the hypotheses of
Propositions 5.1 and 5.3: (5.1.8b) `E(xᵢⱼηᵢₕ) = 0` implies (5.2.6) `E(fᵢₘₐηᵢₕ) = 0` because the
elements of `fᵢₘ` are among those of `xᵢ`. -/
theorem prop_feModel_of_ecModel {P : Measure Ω} {X : ℕ → Ω → O} {yO : O → ι → ℝ}
    {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ}
    {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ}
    (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A) :
    FEModel P X yO xO αO A B β γ := by
  refine ⟨h.iid, h.meas_y, h.meas_x, h.meas_α, h.x_sq, h.α_sq, h.eps_sq, fun m h' a => ?_,
    h.ident, h.g_sq, h.S_nonsing, hfe⟩
  have e : (fun ω => ecF A (xO (X 0 ω)) m a * ecEta yO xO αO A B β γ (X 0 ω) h') =
      fun ω => ∑ j, A m j a * (xO (X 0 ω) j * ecEta yO xO αO A B β γ (X 0 ω) h') := by
    funext ω
    simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ j, Integrable (fun ω => A m j a * (xO (X 0 ω) j *
      ecEta yO xO αO A B β γ (X 0 ω) h')) P := fun j =>
    ((lln_memLp_two_coord h.x_sq j).integrable_mul
      (prop_memLp_eta h.α_sq h.eps_sq h')).const_mul _
  rw [e, integral_finsetSum _ fun j _ => hi j]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, h.orth_η h' j, mul_zero]

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Application: international differences in growth rates

Hayashi, *Econometrics* (2000), §5.4, pp. 342–346, with footnote 6 and Review Questions 5.4.1–
5.4.2.

Proved:
* (5.4.1)–(5.4.3): every solution of `d log q/dt = λ(log q* − log q)` satisfies
  `log q(tₘ) = (1 − ρ)log q* + ρ log q(tₘ₋₁)` with `ρ = exp[−λ(tₘ − tₘ₋₁)]` (`eq_5_4_2`), and
  `ρ < 1` when `λ > 0` (`growth_rho_lt_one`);
* (5.4.5): with `A(t) = A(0)e^{gt}`, `log q(t) = log(Y/L) − log A(0) − gt` (`eq_5_4_5`);
* (5.4.6)–(5.4.7) and (5.4.6′) (`eq_5_4_6`, `eq_5_4_6'`); (5.4.8)–(5.4.9) (`eq_5_4_8`);
* footnote 6: measurement error turns the error into the moving average `ηᵢₘ − ρηᵢ,ₘ₋₁`
  (`growth_footnote_6`); (5.4.11): first differences (`eq_5_4_11`);
* **Review Question 5.4.1**: the growth rate need not be constant over time (`review_5_4_1`);
* **Review Question 5.4.2**: (a) the two-equation system in the common-coefficient form
  (`review_5_4_2_a`); (b) if `Cov(sᵢₘ, yᵢₘ − yᵢ,ₘ₋₁) = 0` for both `m`, `Σ_xz` does not have full
  column rank (`review_5_4_2_b`).
The empirical work (Penn World Table, the estimates of `λ`) is not formalised.
-/

namespace Hayashi.PanelData

open Real Matrix

/-- Hayashi, **(5.4.1)–(5.4.3)**, p. 342: if `u = log q` solves `u' = λ(c − u)` (`c = log q*`),
then for any two dates `log q(tₘ) = (1 − ρ)c + ρ log q(tₘ₋₁)` with `ρ = exp[−λ(tₘ − tₘ₋₁)]`. -/
theorem eq_5_4_2 {u : ℝ → ℝ} {lam c : ℝ} (hu : ∀ t, HasDerivAt u (lam * (c - u t)) t)
    (s t : ℝ) :
    u t = (1 - Real.exp (-lam * (t - s))) * c + Real.exp (-lam * (t - s)) * u s := by
  have hdw : ∀ t, HasDerivAt (fun t => (u t - c) * Real.exp (lam * t)) 0 t := fun t => by
    have h1 := ((hu t).sub_const c).mul (((hasDerivAt_id' t).const_mul lam).exp)
    convert h1 using 1
    ring
  have hconst : (u t - c) * Real.exp (lam * t) = (u s - c) * Real.exp (lam * s) :=
    is_const_of_deriv_eq_zero (fun t => (hdw t).differentiableAt)
      (fun t => (hdw t).deriv) t s
  have hexp : Real.exp (-lam * (t - s)) * Real.exp (lam * t) = Real.exp (lam * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have key : u t - c = Real.exp (-lam * (t - s)) * (u s - c) := by
    apply mul_right_cancel₀ hpos.ne'
    rw [hconst, show Real.exp (-lam * (t - s)) * (u s - c) * Real.exp (lam * t) =
      (u s - c) * (Real.exp (-lam * (t - s)) * Real.exp (lam * t)) by ring, hexp]
  linarith [key]

/-- Hayashi, (5.4.3), p. 342: `ρ = exp[−λ(tₘ − tₘ₋₁)] < 1` when `λ > 0` and `tₘ > tₘ₋₁` (so the
level of output has a negative effect on subsequent growth, p. 343). -/
theorem growth_rho_lt_one {lam s t : ℝ} (hlam : 0 < lam) (hst : s < t) :
    Real.exp (-lam * (t - s)) < 1 ∧ 0 < Real.exp (-lam * (t - s)) := by
  refine ⟨?_, Real.exp_pos _⟩
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- Hayashi, **(5.4.4)–(5.4.5)**, p. 342: with `q = Y/(AL)` and `A(t) = A(0)e^{gt}`,
`log q(t) = log(Y(t)/L(t)) − log A(0) − gt`. -/
theorem eq_5_4_5 {Y L A0 g t : ℝ} (hY : 0 < Y) (hL : 0 < L) (hA : 0 < A0) :
    Real.log (Y / (A0 * Real.exp (g * t) * L)) = Real.log (Y / L) - Real.log A0 - g * t := by
  rw [Real.log_div hY.ne' (by positivity), Real.log_mul (by positivity) hL.ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hY.ne' hL.ne']
  ring

/-- Hayashi, **(5.4.6)–(5.4.7)**, p. 343: substituting (5.4.5) into (5.4.2):
`log(Y/L)(tₘ) = ρ·log(Y/L)(tₘ₋₁) + (1 − ρ)[log q* + log A(0)] + φₘ` with
`φₘ = g(tₘ − ρtₘ₋₁)`; here `r(t) = log(Y(t)/L(t)) = log q(t) + log A(0) + gt`. -/
theorem eq_5_4_6 {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = ρ * r s + (1 - ρ) * (c + a) + g * (t - ρ * s) := by
  rw [hr, hr, hu]
  ring

/-- Hayashi, **(5.4.6′)**, p. 343: the growth form,
`log(Y/L)(tₘ) − log(Y/L)(tₘ₋₁) = (ρ − 1)log(Y/L)(tₘ₋₁) + (1 − ρ)[log q* + log A(0)] + φₘ`. -/
theorem eq_5_4_6' {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t - r s = (ρ - 1) * r s + (1 - ρ) * (c + a) + g * (t - ρ * s) := by
  rw [eq_5_4_6 hr hu]
  ring

/-- Hayashi, **(5.4.8)–(5.4.9)**, p. 343: with common `λ` and `g`, (5.4.6) for country `i` is
`yᵢₘ = φₘ + ρyᵢ,ₘ₋₁ + αᵢ` with `αᵢ = (1 − ρ)(log q*ᵢ + log Aᵢ(0))`. -/
theorem eq_5_4_8 {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = g * (t - ρ * s) + ρ * r s + (1 - ρ) * (c + a) := by
  rw [eq_5_4_6 hr hu]
  ring

/-- Hayashi, footnote 6, p. 344: if log potential output `xᵢₘ` satisfies (5.4.8) and log actual
output is `yᵢₘ = xᵢₘ + ηᵢₘ`, then `yᵢₘ = φₘ + ρyᵢ,ₘ₋₁ + αᵢ + (ηᵢₘ − ρηᵢ,ₘ₋₁)`: (5.4.10) with a
moving-average error (and the regressor `yᵢ,ₘ₋₁` correlated with it). -/
theorem growth_footnote_6 {x η : ℕ → ℝ} {φ : ℕ → ℝ} {ρ α : ℝ}
    (hx : ∀ m, x (m + 1) = φ (m + 1) + ρ * x m + α) (m : ℕ) :
    x (m + 1) + η (m + 1) =
      φ (m + 1) + ρ * (x m + η m) + α + (η (m + 1) - ρ * η m) := by
  rw [hx]
  ring

/-- Hayashi, **(5.4.11)**, p. 345: first differencing (5.4.10) removes `αᵢ`:
`yᵢ,ₘ₊₁ − yᵢₘ = μₘ + (yᵢₘ − yᵢ,ₘ₋₁)ρ + (ηᵢ,ₘ₊₁ − ηᵢₘ)` with `μₘ = φₘ₊₁ − φₘ`. -/
theorem eq_5_4_11 {y η φ : ℕ → ℝ} {ρ α : ℝ}
    (hy : ∀ m, y (m + 1) = φ (m + 1) + ρ * y m + α + η (m + 1)) (m : ℕ) :
    y (m + 2) - y (m + 1) =
      (φ (m + 2) - φ (m + 1)) + (y (m + 1) - y m) * ρ + (η (m + 2) - η (m + 1)) := by
  rw [hy (m + 1), hy m]
  ring

/-- Hayashi, **Review Question 5.4.1**, p. 346: the growth rate of technical progress need not be
constant over time: with `A(t) = A(0)e^{G(t)}` for any `G`, (5.4.6) holds with
`φₘ = G(tₘ) − ρG(tₘ₋₁)`. -/
theorem review_5_4_1 {u r G : ℝ → ℝ} {c a ρ s t : ℝ} (hr : ∀ t, r t = u t + a + G t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = ρ * r s + (1 - ρ) * (c + a) + (G t - ρ * G s) := by
  rw [hr, hr, hu]
  ring

/-- Hayashi, **Review Question 5.4.2(a)**, p. 346: with `M = 3`, (5.4.11) is the two-equation
common-coefficient system `yᵢₘ' = zᵢₘ'δ + εᵢₘ` with `yᵢ₁' = yᵢ₂ − yᵢ₁`, `yᵢ₂' = yᵢ₃ − yᵢ₂`,
`zᵢ₁ = (1, 0, yᵢ₁ − yᵢ₀)'`, `zᵢ₂ = (0, 1, yᵢ₂ − yᵢ₁)'`, `δ = (μ₁, μ₂, ρ)'`. -/
theorem review_5_4_2_a {y η φ : ℕ → ℝ} {ρ α : ℝ}
    (hy : ∀ m, y (m + 1) = φ (m + 1) + ρ * y m + α + η (m + 1)) :
    y 2 - y 1 = ![1, 0, y 1 - y 0] ⬝ᵥ ![φ 2 - φ 1, φ 3 - φ 2, ρ] + (η 2 - η 1) ∧
      y 3 - y 2 = ![0, 1, y 2 - y 1] ⬝ᵥ ![φ 2 - φ 1, φ 3 - φ 2, ρ] + (η 3 - η 2) := by
  refine ⟨?_, ?_⟩
  · have := eq_5_4_11 hy 0
    norm_num [dotProduct, Fin.sum_univ_three] at this ⊢
    linarith
  · have := eq_5_4_11 hy 1
    norm_num [dotProduct, Fin.sum_univ_three] at this ⊢
    linarith

/-- Hayashi, **Review Question 5.4.2(b)**, p. 346: with the instruments `xᵢₘ = (1, sᵢₘ)'`, if
`Cov(sᵢₘ, yᵢₘ − yᵢ,ₘ₋₁) = 0` (`E[sᵢₘΔyᵢₘ] = E(sᵢₘ)E(Δyᵢₘ)`) for `m = 1, 2`, the `4 × 3` matrix
`Σ_xz` of the hint has the nonzero null vector `(E Δyᵢ₁, E Δyᵢ₂, −1)'`, so it does not have full
column rank and the system is not identified. -/
theorem review_5_4_2_b (e₁ e₂ s₁ s₂ : ℝ) :
    let Sxz : Matrix (Fin 4) (Fin 3) ℝ :=
      !![1, 0, e₁; s₁, 0, s₁ * e₁; 0, 1, e₂; 0, s₂, s₂ * e₂]
    Sxz *ᵥ ![e₁, e₂, -1] = 0 ∧ Sxz.rank < 3 := by
  intro Sxz
  have hker : Sxz *ᵥ ![e₁, e₂, -1] = 0 := by
    ext i; fin_cases i <;> simp [Sxz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨hker, ?_⟩
  have hle := Sxz.rank_le_card_width
  simp only [Fintype.card_fin] at hle
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinj : Function.Injective Sxz.mulVec :=
    (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective Sxz).1 (by simpa using heq)
  have := hinj (hker.trans (Matrix.mulVec_zero _).symm)
  have h3 := congrFun this 2
  simp at h3

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Nickell bias of fixed effects in a dynamic panel

Hayashi, *Econometrics* (2000), Analytical Exercise 4, p. 356, and §5.4, p. 345.

The dynamic model `yᵢₘ = αᵢ + ρyᵢ,ₘ₋₁ + ηᵢₘ` (`m = 1, …, M`) with `E(αᵢηᵢₘ) = 0`,
`E(yᵢ₀ηᵢₘ) = 0`, `E(ηᵢₘηᵢₕ) = 0` (`m ≠ h`) and `E(ηᵢₘ²) = σ²`. Periods are indexed by `ℕ`
(`y 0` is the initial condition); the model's `M` equations by `Fin M` (equation `m` has
dependent variable `y (m + 1)`, regressor `y m` and error `η (m + 1)`).

Proved:
* (a) the system in the form (5.1.1″): `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'`, no `bᵢ` (`exercise_5_4_a`);
* the hint of (b): `yᵢₘ = Σⱼ<ₘ ρʲηᵢ,ₘ₋ⱼ + (Σⱼ<ₘ ρʲ)αᵢ + ρᵐyᵢ₀` (`exercise_5_4_hint`);
* (b) `E(yᵢₘηᵢₕ) = 0` for `m < h` and (c) `E(yᵢₘηᵢₕ) = ρ^{m−h}σ²` for `m ≥ h`
  (`exercise_5_4_b`, `exercise_5_4_c`);
* (c) `E(Fᵢ'Qηᵢ) = −(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)²` exactly (`exercise_5_4_c_bias`; the
  survey's numerical check agrees; Hansen's (17.86) is the business of the Hansen project);
  `(M − 1) − Mρ + ρ^M > 0` for `ρ < 1`, `M ≥ 2` (`nickell_pos`);
* (d) in an i.i.d. sample, the fixed-effects estimator converges in probability to
  `ρ + E(F̃'F̃)⁻¹E(F̃'η̃) ≠ ρ`, so it is inconsistent (`exercise_5_4_d`): the cross orthogonalities
  of (5.2.6) fail (`E(ηᵢₕyᵢₘ) ≠ 0` for `m ≥ h`);
* p. 345: `E(yᵢ₁ηᵢ₁) = Var(ηᵢ₁) ≠ 0` (`nickell_p345`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

/-- Hayashi, Analytical Exercise 4, p. 356: the path of the dynamic model,
`y 0 = yᵢ₀`, `y (m + 1) = α + ρ·y m + η (m + 1)`. -/
def nickY (y0 α ρ : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | m + 1 => α + ρ * nickY y0 α ρ η m + η (m + 1)

/-- Hayashi, Analytical Exercise 4(b), hint: `yₘ = ηₘ + ρηₘ₋₁ + ⋯ + ρ^{m−1}η₁ +
((1 − ρᵐ)/(1 − ρ))α + ρᵐy₀`, with `(1 − ρᵐ)/(1 − ρ)` written as `Σⱼ<ₘ ρʲ`. -/
theorem exercise_5_4_hint (y0 α ρ : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 α ρ η m = ∑ j ∈ range m, ρ ^ j * η (m - j) + (∑ j ∈ range m, ρ ^ j) * α +
      ρ ^ m * y0 := by
  induction m with
  | zero => simp [nickY]
  | succ m ih =>
    rw [nickY, ih, sum_range_succ', sum_range_succ']
    have e : ∀ j ∈ range m, ρ ^ (j + 1) * η (m + 1 - (j + 1)) = ρ * (ρ ^ j * η (m - j)) :=
      fun j _ => by rw [Nat.add_sub_add_right, pow_succ]; ring
    rw [sum_congr rfl e, ← mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    rw [show ∑ j ∈ range m, ρ ^ j * ρ = ρ * ∑ j ∈ range m, ρ ^ j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _]
    ring

/-- `(1 − ρᵐ)/(1 − ρ) = Σⱼ<ₘ ρʲ` for `ρ ≠ 1`. -/
theorem nickell_geom (ρ : ℝ) (hρ : ρ ≠ 1) (m : ℕ) :
    ∑ j ∈ range m, ρ ^ j = (1 - ρ ^ m) / (1 - ρ) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  rw [geom_sum_eq hρ, div_eq_div_iff (sub_ne_zero.2 hρ) h1]
  ring

/-- `Σₘ<M Σⱼ<ₘ ρʲ = [(M − 1) − Mρ + ρ^M]/(1 − ρ)²` for `ρ ≠ 1`. -/
theorem nickell_double_sum (ρ : ℝ) (hρ : ρ ≠ 1) (M : ℕ) :
    ∑ m ∈ range M, ∑ j ∈ range m, ρ ^ j =
      (((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2 := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, nickell_geom ρ hρ]
    field_simp
    push_cast
    ring

/-- `(M − 1) − Mρ + ρ^M = (1 − ρ)²Σₘ<M Σⱼ<ₘ ρʲ > 0` for `ρ < 1` and `M ≥ 2` (each inner sum
with `m ≥ 1` is positive since `Σⱼ<ₘ ρʲ = (1 − ρᵐ)/(1 − ρ)` and for `ρ ≤ −1` the partial sums
are still positive at even and odd lengths); here proved for `|ρ| < 1`. -/
theorem nickell_pos {ρ : ℝ} (hρ : |ρ| < 1) {M : ℕ} (hM : 2 ≤ M) :
    0 < ((M : ℝ) - 1) - M * ρ + ρ ^ M := by
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  have hpos : (0 : ℝ) < (1 - ρ) ^ 2 := by
    have : ρ < 1 := (abs_lt.1 hρ).2
    positivity
  have hs := nickell_double_sum ρ hρ1 M
  have hsum : 0 < ∑ m ∈ range M, ∑ j ∈ range m, ρ ^ j := by
    have hterm : ∀ m ∈ range M, 0 ≤ ∑ j ∈ range m, ρ ^ j := fun m _ => by
      rw [nickell_geom ρ hρ1]
      have h1 : 0 < 1 - ρ := by linarith [(abs_lt.1 hρ).2]
      have h2 : |ρ ^ m| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) hρ.le
      exact div_nonneg (by linarith [(abs_le.1 h2).2]) h1.le
    have h2 : (1 : ℕ) ∈ range M := mem_range.2 (by omega)
    have hpos2 : 0 < ∑ j ∈ range 1, ρ ^ j := by simp
    exact lt_of_lt_of_le hpos2 (single_le_sum hterm h2)
  rw [hs] at hsum
  exact (div_pos_iff_of_pos_right hpos).1 hsum

/-! ### Moments -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The path is square integrable when `y₀`, `α` and the `ηⱼ` are. -/
theorem nickell_memLp {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} (hY0 : MemLp Y0 2 P)
    (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P) (ρ : ℝ) (m : ℕ) :
    MemLp (fun ω => nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m) 2 P := by
  induction m with
  | zero => simpa [nickY] using hY0
  | succ m ih => exact (hα.add (ih.const_mul ρ)).add (hη (m + 1))

/-- Hayashi, **Analytical Exercise 4(b)–(c)**, p. 356: with `E(αηₕ) = 0`, `E(y₀ηₕ) = 0` and
`E(ηₘηₕ) = σ²·[m = h]` (`m, h ≥ 1`), `E(yₘηₕ) = ρ^{m−h}σ²` if `h ≤ m` and `0` if `m < h`. -/
theorem exercise_5_4_bc {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m h : ℕ) (hh : 1 ≤ h) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P =
      if h ≤ m then ρ ^ (m - h) * σ2 else 0 := by
  have e : ∀ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω =
      ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω) +
        (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω) + ρ ^ m * (Y0 ω * η h ω) := fun ω => by
    rw [exercise_5_4_hint, add_mul, add_mul, sum_mul]
    simp only [mul_assoc]
  have hi : ∀ j, Integrable (fun ω => ρ ^ j * (η (m - j) ω * η h ω)) P := fun j =>
    ((hη _).integrable_mul (hη h)).const_mul _
  simp_rw [e]
  have hs : Integrable (fun ω => ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω)) P :=
    integrable_finsetSum _ fun j _ => hi j
  have ha : Integrable (fun ω => (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω)) P :=
    (hα.integrable_mul (hη h)).const_mul _
  have hy : Integrable (fun ω => ρ ^ m * (Y0 ω * η h ω)) P :=
    (hY0.integrable_mul (hη h)).const_mul _
  have hsa : Integrable (fun ω => ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω) +
      (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω)) P := hs.add ha
  rw [integral_add hsa hy, integral_add hs ha, integral_const_mul, integral_const_mul,
    hαη h hh, hy0η h hh, mul_zero, mul_zero, add_zero, add_zero,
    integral_finsetSum _ fun j _ => hi j]
  have hterm : ∀ j ∈ range m, ∫ ω, ρ ^ j * (η (m - j) ω * η h ω) ∂P =
      if j = m - h then (if h ≤ m then ρ ^ (m - h) * σ2 else 0) else 0 := fun j hj => by
    rw [mem_range] at hj
    rw [integral_const_mul, hηη (m - j) h (by omega) hh]
    by_cases hjm : j = m - h
    · subst hjm
      by_cases hle : h ≤ m
      · have hmh : m - (m - h) = h := by omega
        simp [hmh, hle, mul_comm]
      · have hmh : m - (m - h) ≠ h := by omega
        simp [hmh, hle]
    · have hne : m - j ≠ h := by omega
      simp [hne, hjm]
  rw [sum_congr rfl hterm, sum_ite_eq']
  by_cases hle : h ≤ m
  · have hmem : m - h ∈ range m := mem_range.2 (by omega)
    simp [hmem, hle]
  · simp [hle]

/-- Hayashi, **Analytical Exercise 4(b)**, p. 356: `E(yᵢₘηᵢₕ) = 0` if `m < h`. -/
theorem exercise_5_4_b {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m < h) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P = 0 := by
  rw [exercise_5_4_bc hY0 hα hη hαη hy0η hηη m h (by omega)]
  simp only [show ¬ h ≤ m by omega, ↓reduceIte]

/-- Hayashi, **Analytical Exercise 4(c)**, p. 356: `E(yᵢₘηᵢₕ) = ρ^{m−h}σ²` if `1 ≤ h ≤ m`. -/
theorem exercise_5_4_c {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hh : 1 ≤ h) (hmh : h ≤ m) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P = ρ ^ (m - h) * σ2 := by
  rw [exercise_5_4_bc hY0 hα hη hαη hy0η hηη m h hh]
  simp only [hmh, ↓reduceIte]

/-- Hayashi, p. 345: in the first equation `E(yᵢ₁ηᵢ₁) = Var(ηᵢ₁)`, so `yᵢ₁` (a regressor of the
second equation) is correlated with `ηᵢ₁` and the cross orthogonalities fail. -/
theorem nickell_p345 {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) 1 * η 1 ω ∂P = σ2 := by
  rw [exercise_5_4_c hY0 hα hη hαη hy0η hηη le_rfl le_rfl]
  simp

/-- Hayashi, **Analytical Exercise 4(c)** (optional part), p. 356: with `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'`
and `ηᵢ = (ηᵢ₁, …, ηᵢM)'`, `E(Fᵢ'Qηᵢ) = ΣₘΣₕ qₘₕE(yᵢₘηᵢ,ₕ₊₁) =
−(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)²` exactly (`ρ ≠ 1`). -/
theorem exercise_5_4_c_bias {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {M : ℕ} (hρ : ρ ≠ 1) :
    ∑ m : Fin M, ∑ h : Fin M, withinQ (Fin M) m h *
        ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (h + 1) ω ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) := by
  have hc : ∀ m h : ℕ, ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (h + 1) ω ∂P =
      if h + 1 ≤ m then ρ ^ (m - (h + 1)) * σ2 else 0 := fun m h =>
    exercise_5_4_bc hY0 hα hη hαη hy0η hηη m (h + 1) (by omega)
  simp only [hc, within_Q_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hdiag : ∀ m : Fin M, (if (m : ℕ) + 1 ≤ m then ρ ^ ((m : ℕ) - ((m : ℕ) + 1)) * σ2 else 0)
      = 0 := fun m => by simp
  simp only [hdiag, Finset.sum_const_zero, zero_sub]
  have hinner : ∀ m : ℕ, m ≤ M → ∑ h : Fin M,
      (if (h : ℕ) + 1 ≤ m then ρ ^ (m - ((h : ℕ) + 1)) * σ2 else 0) =
        σ2 * ∑ j ∈ range m, ρ ^ j := fun m hm => by
    rw [Fin.sum_univ_eq_sum_range (fun h => if h + 1 ≤ m then ρ ^ (m - (h + 1)) * σ2 else 0),
      ← Finset.sum_filter]
    have hf : (range M).filter (fun h => h + 1 ≤ m) = range m := by
      ext h; simp only [mem_filter, mem_range]; omega
    rw [hf, ← Finset.sum_mul, mul_comm]
    congr 1
    rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun j hj => by
      rw [mem_range] at hj; congr 1; omega
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ h : Fin M,
      (if (h : ℕ) + 1 ≤ m then ρ ^ (m - ((h : ℕ) + 1)) * σ2 else 0)),
    Finset.sum_congr rfl fun m hm => hinner m (mem_range.1 hm).le, ← Finset.mul_sum,
    nickell_double_sum ρ hρ M, Fintype.card_fin]
  ring

/-- Hayashi, **Analytical Exercise 4(a)**, p. 356 (answer p. 364): the dynamic model in the form
(5.1.1″): `yᵢ = Fᵢρ + 1_M·αᵢ + ηᵢ` with `yᵢ = (yᵢ₁, …, yᵢM)'`, `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'` and no
`bᵢ`. -/
theorem exercise_5_4_a (y0 α ρ : ℝ) (η : ℕ → ℝ) (M : ℕ) :
    (fun m : Fin M => nickY y0 α ρ η (m + 1)) =
      (Matrix.of fun (m : Fin M) (_ : Unit) => nickY y0 α ρ η m) *ᵥ (fun _ => ρ) +
        (fun _ : Fin M => α) + fun m : Fin M => η ((m : ℕ) + 1) := by
  funext m
  simp only [nickY, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton]
  ring

/-- The fixed-effects estimator converges to `β + E(F̃'F̃)⁻¹E(F̃'η̃)` (whatever the mean of
`F̃ᵢ'η̃ᵢ`): the probability limit behind Analytical Exercise 4(d). -/
theorem nickell_plim_bias {ι p O : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω))) atTop
      (fun _ => β + mulVecE (feA P FO X)⁻¹ (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P)) := by
  have hAn := feasy_plim_SFF hX hF hFF
  have hg := feasy_plim_gbar hX hF he hFe
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv hAn hA) hg
  have h2 := setup_plim_inv_mul_sub hAn hA (fun _ => 1) β
  have h3 := cmt_plim_add (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := β))) (cmt_plim_add h1 h2)
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · rw [one_smul, ← feasy_decomp]
    abel
  · ext a
    simp [mulVecE]

/-- A sequence converging in probability to `β + c` with `c ≠ 0` does not converge to `β`. -/
theorem nickell_not_tendsto {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → E} {β c : E} (hc : c ≠ 0)
    (h : TendstoInMeasure P Z atTop (fun _ => β + c)) :
    ¬ TendstoInMeasure P Z atTop (fun _ => β) := by
  intro h'
  have hae := tendstoInMeasure_ae_unique h h'
  obtain ⟨ω, hω⟩ := hae.exists
  exact hc (by simpa using hω)

/-- The path is a measurable function of `(y₀, α, η)`. -/
theorem nickell_measurable {O : Type*} [MeasurableSpace O] {Y0O αO : O → ℝ} {ηO : O → ℕ → ℝ}
    (hY0 : Measurable Y0O) (hα : Measurable αO) (hη : ∀ j, Measurable fun o => ηO o j) (ρ : ℝ)
    (m : ℕ) : Measurable fun o => nickY (Y0O o) (αO o) ρ (ηO o) m := by
  induction m with
  | zero => simpa [nickY] using hY0
  | succ m ih => exact (hα.add (ih.const_mul ρ)).add (hη (m + 1))

/-- The regressor matrix `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'` of the dynamic model. -/
def nickF {O : Type*} (M : ℕ) (Y0O αO : O → ℝ) (ηO : O → ℕ → ℝ) (ρ : ℝ) (o : O) :
    Matrix (Fin M) Unit ℝ :=
  Matrix.of fun m _ => nickY (Y0O o) (αO o) ρ (ηO o) m

/-- Hayashi, **Analytical Exercise 4(d)**, p. 356 (answer p. 364): in an i.i.d. sample of the
dynamic model with `|ρ| < 1`, `M ≥ 2`, `σ² ≠ 0` and `E(F̃ᵢ'F̃ᵢ)` nonsingular,
`E(Fᵢ'Qηᵢ) = −(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)² ≠ 0`, so the fixed-effects estimator of `ρ`
converges in probability to `ρ + E(F̃'F̃)⁻¹E(F'Qη) ≠ ρ`: it is inconsistent. The assumption of
Proposition 5.1 that fails is (5.2.6): `E(ηᵢₕyᵢₘ) ≠ 0` for `m ≥ h` (`exercise_5_4_c`). -/
theorem exercise_5_4_d {O : Type*} [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O αO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 ρ : ℝ}
    {M : ℕ} (hY0m : Measurable Y0O) (hαm : Measurable αO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, αO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hM : 2 ≤ M) (hρ : |ρ| < 1) (hσ : σ2 ≠ 0)
    (hA : (feA P (fun o => withinQ (Fin M) * nickF M Y0O αO ηO ρ o) X).det ≠ 0) :
    ∫ ω, feFv (withinQ (Fin M) * nickF M Y0O αO ηO ρ (X 0 ω))
        (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) ∧
    ¬ TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) * nickF M Y0O αO ηO ρ (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (Y0O (X i ω)) (αO (X i ω)) ρ (ηO (X i ω)) ((m : ℕ) + 1))) atTop
      (fun _ => (WithLp.toLp 2 fun _ => ρ : EuclideanSpace ℝ Unit)) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  set FO : O → Matrix (Fin M) Unit ℝ := fun o => withinQ (Fin M) * nickF M Y0O αO ηO ρ o
  set eO : O → Fin M → ℝ := fun o => withinQ (Fin M) *ᵥ fun h : Fin M => ηO o ((h : ℕ) + 1)
  have hym : ∀ m, Measurable fun o => nickY (Y0O o) (αO o) ρ (ηO o) m :=
    nickell_measurable hY0m hαm hηm ρ
  have hF : Measurable FO := by
    refine Measurable.of_eval_matrix _ fun m a => ?_
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hym h)
  have he : Measurable eO := by
    refine measurable_pi_iff.2 fun m => ?_
    simp only [eO, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hηm _)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hα hη ρ
  have hFL : ∀ m a, MemLp (fun ω => FO (X 0 ω) m a) 2 P := fun m a => by
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact memLp_finsetSum _ fun h _ => (hyL h).const_mul _
  have heL : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P := fun m => by
    simp only [eO, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun h _ => (hη _).const_mul _
  have hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P :=
    fun m a b => (hFL m a).integrable_mul (hFL m b)
  have hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P :=
    fun m a => (hFL m a).integrable_mul (heL m)
  -- the mean of `F̃'η̃`
  have hmean : ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) := by
    rw [← exercise_5_4_c_bias (η := fun j ω => ηO (X 0 ω) j) hY0 hα hη hαη hy0η hηη hρ1]
    have e : ∀ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) () = ∑ m : Fin M, ∑ h : Fin M,
        withinQ (Fin M) m h * (nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m *
          ηO (X 0 ω) ((h : ℕ) + 1)) := fun ω => by
      simp only [FO, eO, feFv, (fe_Q_gram (nickF M Y0O αO ηO ρ (X 0 ω))
        (fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1))).2]
      simp only [nickF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
    simp_rw [e]
    have hi : ∀ m h : Fin M, Integrable (fun ω => withinQ (Fin M) m h *
        (nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m * ηO (X 0 ω) ((h : ℕ) + 1))) P :=
      fun m h => ((hyL m).integrable_mul (hη _)).const_mul _
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hi m h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun h _ => hi m h]
    exact Finset.sum_congr rfl fun h _ => integral_const_mul _ _
  refine ⟨hmean, ?_⟩
  have hβ : (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
      nickY (Y0O (X i ω)) (αO (X i ω)) ρ (ηO (X i ω)) ((m : ℕ) + 1)) =
      fun i ω => FO (X i ω) *ᵥ (WithLp.toLp 2 fun _ => ρ : EuclideanSpace ℝ Unit).ofLp +
        eO (X i ω) := by
    funext i ω
    rw [exercise_5_4_a]
    exact eq_5_2_1 _ _ _ _
  rw [hβ]
  have hval : (-(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2)) ≠ 0 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have h1 := nickell_pos hρ hM
    have h2 : (0 : ℝ) < (1 - ρ) ^ 2 := by
      have : ρ < 1 := (abs_lt.1 hρ).2
      positivity
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hσ hMpos.ne')) (div_pos h1 h2).ne'
  have hm0 : (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) ≠ 0 := by
    intro h0
    apply hval
    rw [← hmean]
    have hint := Integrable.of_eval_piLp (μ := P) fun a => feasy_integrable_Fv hFe a
    rw [← clt_integral_euclidean_apply hint (), h0]
    rfl
  have hc : mulVecE (feA P FO X)⁻¹ (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) ≠ 0 := by
    intro h0
    apply hm0
    have hinj := (Matrix.mulVec_injective_iff_isUnit).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (show (feA P FO X)⁻¹.det ≠ 0 by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA)))
    ext a
    have := congrArg WithLp.ofLp h0
    simp only [mulVecE, WithLp.ofLp_toLp] at this
    have h2 := hinj (this.trans (Matrix.mulVec_zero _).symm)
    simpa using congrFun h2 a
  exact nickell_not_tendsto hc (nickell_plim_bias hX hF he hFF hFe hA _)

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Unbalanced panels

Hayashi, *Econometrics* (2000), §5.3, pp. 337–341.

Group `i` is observed in the periods `m` with `dᵢₘ = 1` (5.3.1); `Mᵢ = Σₘ dᵢₘ` (5.3.2); missing
rows of `yᵢ`, `Fᵢ`, `ηᵢ` are filled with zeros (5.3.3), and the model is
`yᵢ = Fᵢβ + dᵢ·bᵢ'γ + dᵢ·αᵢ + ηᵢ` (5.3.4). The transformation is the annihilator of `dᵢ`,
`Q = I_M − dᵢ(dᵢ'dᵢ)⁻¹dᵢ'` (5.3.5) (`annihD`), which depends on `i`.

Proved:
* `Q` is symmetric and idempotent with `Qdᵢ = 0`, `Q = I_M − (1/Mᵢ)dᵢdᵢ'`, reducing to (5.1.10)
  for a balanced panel (`unb_annihD_one`, `unb_annihD_idem`, `unb_annihD_mulVec_self`,
  `eq_5_3_5`); `Qyᵢ` is the vector of deviations from the mean of the available observations
  (5.3.6) (`eq_5_3_6`);
* (5.3.8)–(5.3.10): under no selectivity bias (5.3.7) `E(fᵢₘηᵢₕ | dᵢ) = 0`,
  `E(Fᵢ'Qηᵢ) = 0` (`eq_5_3_10`);
* **Proposition 5.4** (`prop_5_4_a`, `prop_5_4_b`): the conclusions of Proposition 5.3;
* Correction: the proof of Proposition 5.4 needs `E(F̃ᵢ'F̃ᵢ)` nonsingular with the `i`-specific
  `Q`, which (5.1.15) with the balanced `Q` does not give: a group observed in one period only
  has `F̃ᵢ = 0` (`unb_single_obs`) although the balanced `Q` does not annihilate its `Fᵢ`
  (`unb_balanced_Q_ne`); `UnbModel` assumes it. The asymptotic normality holds even if
  `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is singular (`feasy_normal` needs it positive semi-definite only);
* **Review Questions 5.3.1–5.3.3** (`review_5_3_1`, `review_5_3_2`, `review_5_3_3_ab`,
  `review_5_3_3_c`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι p O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype p] [DecidableEq p] [MeasurableSpace O]

/-- Hayashi, **(5.3.5)**, p. 339: the annihilator of `dᵢ`, `Q = I_M − dᵢ(dᵢ'dᵢ)⁻¹dᵢ'`. -/
noncomputable def annihD (d : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (d ⬝ᵥ d)⁻¹ • vecMulVec d d

/-- The entries of the annihilator. -/
theorem unb_annihD_apply (d : ι → ℝ) (m h : ι) :
    annihD d m h = (if m = h then 1 else 0) - (d ⬝ᵥ d)⁻¹ * (d m * d h) := by
  simp [annihD, Matrix.one_apply, vecMulVec_apply]

/-- For a balanced panel (`dᵢ = 1_M`) the annihilator is (5.1.10). -/
theorem unb_annihD_one : annihD (fun _ : ι => (1 : ℝ)) = withinQ ι := by
  ext m h
  rw [unb_annihD_apply, within_Q_apply]
  simp [dotProduct]

/-- `Q` is symmetric. -/
theorem unb_annihD_transpose (d : ι → ℝ) : (annihD d)ᵀ = annihD d := by
  ext m h
  simp only [transpose_apply, unb_annihD_apply, mul_comm (d h)]
  by_cases hmh : m = h
  · subst hmh; rfl
  · simp [hmh, Ne.symm hmh]

/-- `Qdᵢ = 0`. -/
theorem unb_annihD_mulVec_self (d : ι → ℝ) : annihD d *ᵥ d = 0 := by
  by_cases hd : d ⬝ᵥ d = 0
  · have : d = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => mul_self_nonneg (d m))).1 hd
      funext m; exact mul_self_eq_zero.1 (this m (Finset.mem_univ m))
    subst this; simp
  · rw [annihD, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    ext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Pi.zero_apply]
    field_simp
    ring

/-- `Q` is idempotent. -/
theorem unb_annihD_idem (d : ι → ℝ) : annihD d * annihD d = annihD d := by
  by_cases hd : d ⬝ᵥ d = 0
  · simp [annihD, hd]
  · have hvv : vecMulVec d d * vecMulVec d d = (d ⬝ᵥ d) • vecMulVec d d := by
      ext m h
      simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [annihD, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hvv, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul, sub_self, smul_zero, sub_zero]

/-- Hayashi, **(5.3.5)**, p. 339: with `dᵢₘ ∈ {0, 1}`, `dᵢ'dᵢ = Mᵢ` and
`Q = I_M − (1/Mᵢ)dᵢdᵢ'`. -/
theorem eq_5_3_5 (d : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1) :
    d ⬝ᵥ d = ∑ m, d m ∧ annihD d = 1 - (∑ m, d m)⁻¹ • vecMulVec d d := by
  have e : d ⬝ᵥ d = ∑ m, d m :=
    Finset.sum_congr rfl fun m _ => by rcases hd m with h | h <;> simp [h]
  exact ⟨e, by rw [annihD, e]⟩

/-- Hayashi, **(5.3.6)**, p. 339: if missing entries of `yᵢ` are zero (5.3.3), then
`(Qyᵢ)ₘ = dᵢₘyᵢₘ − dᵢₘȳᵢ` with `ȳᵢ = (1/Mᵢ)dᵢ'yᵢ` the mean over the available observations. -/
theorem eq_5_3_6 (d y : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1) (hy : ∀ m, d m = 0 → y m = 0)
    (m : ι) :
    (annihD d *ᵥ y) m = d m * y m - d m * ((d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ y)) := by
  have hdy : y m = d m * y m := by
    rcases hd m with h | h
    · simp [h, hy m h]
    · simp [h]
  simp only [Matrix.mulVec, dotProduct, unb_annihD_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hdy, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Hayashi, **Review Question 5.3.1** (p. 341): for `dᵢ = (1, 0, 1)'`,
`Q = [[1/2, 0, −1/2], [0, 1, 0], [−1/2, 0, 1/2]]`. -/
theorem review_5_3_1 :
    annihD ![(1 : ℝ), 0, 1] = !![1 / 2, 0, -1 / 2; 0, 1, 0; -1 / 2, 0, 1 / 2] := by
  ext m h
  fin_cases m <;> fin_cases h <;>
    simp [unb_annihD_apply, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Entries of `Q` are measurable functions of `dᵢ`. -/
theorem unb_measurable_annihD_apply (m h : ι) : Measurable fun d : ι → ℝ => annihD d m h := by
  simp only [unb_annihD_apply, dotProduct]
  exact measurable_const.sub ((Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply k).mul (measurable_pi_apply k)).inv.mul
    ((measurable_pi_apply m).mul (measurable_pi_apply h)))

/-- Entries of `Q` are bounded by `2`. -/
theorem unb_annihD_abs_le (d : ι → ℝ) (m h : ι) : |annihD d m h| ≤ 2 := by
  rw [unb_annihD_apply]
  have h1 : |(if m = h then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have hsq : ∀ g, d g * d g ≤ d ⬝ᵥ d := fun g =>
    Finset.single_le_sum (f := fun k => d k * d k) (fun k _ => mul_self_nonneg (d k))
      (Finset.mem_univ g)
  have h2 : |(d ⬝ᵥ d)⁻¹ * (d m * d h)| ≤ 1 := by
    have hnn : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun k _ => mul_self_nonneg (d k)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      have hm := hsq m
      have hh := hsq h
      have : |d m * d h| ≤ (d m * d m + d h * d h) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (d m + d h), sq_nonneg (d m - d h)]
      linarith
  calc |(if m = h then (1 : ℝ) else 0) - (d ⬝ᵥ d)⁻¹ * (d m * d h)|
      ≤ |(if m = h then (1 : ℝ) else 0)| + |(d ⬝ᵥ d)⁻¹ * (d m * d h)| := abs_sub _ _
    _ ≤ 2 := by linarith

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **(5.3.8)**, p. 340: if the missing rows of `Fᵢ` and `ηᵢ` are filled with zeros
(5.3.3), then `(Fᵢ'Qηᵢ)ₐ = Σₘ Σₕ q_mh dᵢₘ dᵢₕ fᵢₘₐ ηᵢₕ`. -/
theorem eq_5_3_8 (d : ι → ℝ) (F : Matrix ι p ℝ) (e : ι → ℝ) (hd : ∀ m, d m = 0 ∨ d m = 1)
    (hF : ∀ m a, d m = 0 → F m a = 0) (he : ∀ m, d m = 0 → e m = 0) (a : p) :
    (Fᵀ *ᵥ (annihD d *ᵥ e)) a = ∑ m, ∑ h, annihD d m h * d m * d h * F m a * e h := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
  rcases hd m with hm | hm
  · simp [hm, hF m a hm]
  rcases hd h with hh | hh
  · simp [hh, he h hh]
  rw [hm, hh]
  ring

omit [Fintype p] [DecidableEq p] in
/-- `F̃ᵢ'Qη̃ᵢ` in terms of the untransformed data: `(QFᵢ)'(Qηᵢ) = Fᵢ'Qηᵢ`. -/
theorem unb_Fv_eq (d : ι → ℝ) (F : Matrix ι p ℝ) (e : ι → ℝ) :
    feFv (annihD d * F) (annihD d *ᵥ e) = feFv F (annihD d *ᵥ e) := by
  simp only [feFv, Matrix.transpose_mul, unb_annihD_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, unb_annihD_idem]

/-- Hayashi, **(5.3.10)**, p. 341: under no selectivity bias (5.3.7),
`E(q_mh fᵢₘₐ ηᵢₕ) = E[q_mh E(fᵢₘₐηᵢₕ | dᵢ)] = 0`, since `q_mh` is a function of `dᵢ`. -/
theorem eq_5_3_10 {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ι → ℝ} (hD : Measurable D)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hns : P[Y | MeasurableSpace.comap D inferInstance] =ᵐ[P] 0) (m h : ι) :
    ∫ ω, annihD (D ω) m h * Y ω ∂P = 0 := by
  have hm : MeasurableSpace.comap D inferInstance ≤ mΩ := hD.comap_le
  have hf : StronglyMeasurable[MeasurableSpace.comap D inferInstance]
      (fun ω => annihD (D ω) m h) :=
    ((unb_measurable_annihD_apply m h).comp (comap_measurable D)).stronglyMeasurable
  have hfY : Integrable ((fun ω => annihD (D ω) m h) * Y) P :=
    hY.bdd_mul (c := 2) ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfY hY
  calc ∫ ω, annihD (D ω) m h * Y ω ∂P
      = ∫ ω, ((fun ω => annihD (D ω) m h) * Y) ω ∂P := rfl
    _ = ∫ ω, (P[(fun ω => annihD (D ω) m h) * Y | MeasurableSpace.comap D inferInstance]) ω ∂P :=
        (integral_condExp hm).symm
    _ = ∫ ω, ((fun ω => annihD (D ω) m h) *
          P[Y | MeasurableSpace.comap D inferInstance]) ω ∂P := integral_congr_ae hpull
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (hns.mono fun ω hω => by simp [hω])
    _ = 0 := integral_zero _ _

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **(5.3.9)**, p. 340, and the conclusion `E(Fᵢ'Qηᵢ) = 0` (p. 340): under no
selectivity bias (5.3.7), the orthogonality condition of the fixed-effects estimator holds
with the `i`-specific `Q` of (5.3.5). -/
theorem eq_5_3_9 {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ι → ℝ} (hD : Measurable D)
    {F : Ω → Matrix ι p ℝ} {e : Ω → ι → ℝ}
    (hFe : ∀ m h a, Integrable (fun ω => F ω m a * e ω h) P)
    (hns : ∀ m h a, P[fun ω => F ω m a * e ω h | MeasurableSpace.comap D inferInstance]
      =ᵐ[P] 0) (a : p) :
    ∫ ω, feFv (annihD (D ω) * F ω) (annihD (D ω) *ᵥ e ω) a ∂P = 0 := by
  have hexp : ∀ ω, feFv (annihD (D ω) * F ω) (annihD (D ω) *ᵥ e ω) a =
      ∑ m, ∑ h, annihD (D ω) m h * (F ω m a * e ω h) := fun ω => by
    rw [unb_Fv_eq]
    simp only [feFv, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
  have hint : ∀ m h, Integrable (fun ω => annihD (D ω) m h * (F ω m a * e ω h)) P :=
    fun m h => (hFe m h a).bdd_mul (c := 2)
      ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)
  simp only [hexp]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hint m h]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => hint m h]
  exact Finset.sum_eq_zero fun h _ => eq_5_3_10 hD (hFe m h a) (hns m h a) m h

/-- A bounded `Q` entry times a square-integrable variable is square integrable. -/
theorem unb_memLp_mul {P : Measure Ω} {D : Ω → ι → ℝ} (hD : Measurable D) (m h : ι)
    {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp (fun ω => annihD (D ω) m h * f ω) 2 P :=
  (memLp_top_of_bound ((unb_measurable_annihD_apply m h).comp hD).aestronglyMeasurable 2
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m h)).fun_mul
    hf

/-! ### Proposition 5.4 -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (dO : O → ι → ℝ) (FO : O → Matrix ι p ℝ)
  (eO : O → ι → ℝ) (cO : O → ℝ) (yO : O → ι → ℝ) (β : EuclideanSpace ℝ p)

/-- Hayashi, **Proposition 5.4** hypotheses (p. 340): the error-components model with
missing observations. `dᵢₘ ∈ {0, 1}` flags availability (5.3.1); missing rows of `Fᵢ` and
`ηᵢ` are zero (5.3.3); `yᵢ = Fᵢβ + cᵢdᵢ + ηᵢ` (5.3.4) with `cᵢ = bᵢ'γ + αᵢ` the
time-invariant part; the sample is i.i.d. (5.1.2); second moments are finite; there is no
selectivity bias (5.3.7); `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is finite (the analogue of (5.1.6)); and
`E(F̃ᵢ'F̃ᵢ)` is nonsingular (the identification condition the proof actually uses, see
`unb_single_obs`). -/
structure UnbModel : Prop where
  /-- (5.1.2): `{Xᵢ}` is i.i.d. -/
  iid : RandomSample P X
  /-- `dᵢ` is measurable. -/
  meas_d : Measurable dO
  /-- `Fᵢ` is measurable. -/
  meas_F : Measurable FO
  /-- `ηᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- (5.3.1): `dᵢₘ ∈ {0, 1}`. -/
  d01 : ∀ o m, dO o m = 0 ∨ dO o m = 1
  /-- (5.3.3): missing rows of `Fᵢ` are zero. -/
  fill_F : ∀ o m a, dO o m = 0 → FO o m a = 0
  /-- (5.3.3): missing entries of `ηᵢ` are zero. -/
  fill_e : ∀ o m, dO o m = 0 → eO o m = 0
  /-- (5.3.4): `yᵢ = Fᵢβ + cᵢdᵢ + ηᵢ`. -/
  model : ∀ o, yO o = FO o *ᵥ β.ofLp + cO o • dO o + eO o
  /-- `E(fᵢₘₐ²) < ∞`. -/
  F_sq : ∀ m a, MemLp (fun ω => FO (X 0 ω) m a) 2 P
  /-- `E(ηᵢₘ²) < ∞`. -/
  e_sq : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P
  /-- (5.3.7), no selectivity bias: `E(fᵢₘₐηᵢₕ | dᵢ) = 0`. -/
  no_select : ∀ m h a, P[fun ω => FO (X 0 ω) m a * eO (X 0 ω) h |
    MeasurableSpace.comap (fun ω => dO (X 0 ω)) inferInstance] =ᵐ[P] 0
  /-- `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` is finite. -/
  g_sq : MemLp (fun ω => feFv (FO (X 0 ω)) (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω))) 2 P
  /-- `E(F̃ᵢ'F̃ᵢ)` is nonsingular. -/
  ident : (feA P (fun o => annihD (dO o) * FO o) X).det ≠ 0

omit [Fintype p] [DecidableEq p] in
/-- `F̃ᵢ = QFᵢ` is a measurable function of the observation. -/
theorem unb_measurable_Ft {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} (hd : Measurable dO)
    (hF : Measurable FO) : Measurable fun o => annihD (dO o) * FO o := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    ((unb_measurable_annihD_apply m k).comp hd).mul hF.eval_matrix

/-- `η̃ᵢ = Qηᵢ` is a measurable function of the observation. -/
theorem unb_measurable_Et {dO : O → ι → ℝ} {eO : O → ι → ℝ} (hd : Measurable dO)
    (he : Measurable eO) : Measurable fun o => annihD (dO o) *ᵥ eO o :=
  feasy_measurable_mulVec (Measurable.of_eval_matrix _ fun m h =>
    (unb_measurable_annihD_apply m h).comp hd) he

omit [DecidableEq p] [MeasurableSpace O] in
/-- Under (5.3.4), `Qyᵢ = F̃ᵢβ + η̃ᵢ`, because `Qdᵢ = 0`. -/
theorem unb_Qy {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p}
    (hmodel : ∀ o, yO o = FO o *ᵥ β.ofLp + cO o • dO o + eO o) (o : O) :
    annihD (dO o) *ᵥ yO o = (annihD (dO o) * FO o) *ᵥ β.ofLp + annihD (dO o) *ᵥ eO o := by
  rw [hmodel, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    unb_annihD_mulVec_self, smul_zero, add_zero, Matrix.mulVec_mulVec]

/-- The integrability facts behind Proposition 5.4. -/
theorem unb_integrable {P : Measure Ω} {X : ℕ → Ω → O} {dO : O → ι → ℝ}
    {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ} {yO : O → ι → ℝ}
    {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β) :
    (∀ m a b, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) m b) P) ∧
    (∀ m a, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m) P) ∧
    (∀ m h' a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h') P) := by
  have hD : Measurable fun ω => dO (X 0 ω) := h.meas_d.comp (h.iid.measurable 0)
  have hF : ∀ m a, MemLp (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a) 2 P :=
    fun m a => by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun k _ => unb_memLp_mul hD m k (h.F_sq k a)
  have he : ∀ m, MemLp (fun ω => (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m) 2 P := fun m => by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => unb_memLp_mul hD m k (h.e_sq k)
  exact ⟨fun m a b => (hF m a).integrable_mul (hF m b),
    fun m a => (hF m a).integrable_mul (he m),
    fun m h' a => (h.F_sq m a).integrable_mul (h.e_sq h')⟩

/-- Hayashi, **Proposition 5.4** (p. 340), the conclusions of Proposition 5.3(a): for an
unbalanced panel with `Q` given by (5.3.5), the fixed-effects estimator (5.2.4) is consistent
and asymptotically normal with
`Avar(β̂_FE) = [E(F̃ᵢ'F̃ᵢ)]⁻¹E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)[E(F̃ᵢ'F̃ᵢ)]⁻¹`. -/
theorem prop_5_4_a {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β) :
    TendstoInMeasure P (feEstT (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
      (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω))) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (feEstT (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
        (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P (fun o => annihD (dO o) * FO o) X)⁻¹ *
        feS P (fun o => annihD (dO o) * FO o) (fun o => annihD (dO o) *ᵥ eO o) X *
        (feA P (fun o => annihD (dO o) * FO o) X)⁻¹)) := by
  obtain ⟨hFF, hFe, hFe0⟩ := unb_integrable h
  have hF := unb_measurable_Ft h.meas_d h.meas_F
  have he := unb_measurable_Et h.meas_d h.meas_e
  have horth : ∀ a, ∫ ω, feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) a ∂P = 0 := fun a =>
    eq_5_3_9 (D := fun ω => dO (X 0 ω)) (h.meas_d.comp (h.iid.measurable 0)) hFe0
      h.no_select a
  have hL : MemLp (fun ω => feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω))) 2 P := by
    simp only [unb_Fv_eq]
    exact h.g_sq
  have hyt : (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) = fun i ω =>
      (annihD (dO (X i ω)) * FO (X i ω)) *ᵥ β.ofLp + annihD (dO (X i ω)) *ᵥ eO (X i ω) := by
    funext i ω
    exact unb_Qy h.model (X i ω)
  rw [hyt]
  exact ⟨feasy_consistent h.iid hF he hFF hFe horth h.ident β,
    feasy_normal h.iid hF he hFF horth hL h.ident β⟩

/-- Hayashi, **Proposition 5.4** (p. 340), the conclusion of Proposition 5.3(b): under the
fourth-moment conditions, the robust estimate (5.2.24) built from the fixed-effects residuals
is consistent for the asymptotic variance. -/
theorem prop_5_4_b {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {dO : O → ι → ℝ} {FO : O → Matrix ι p ℝ} {eO : O → ι → ℝ} {cO : O → ℝ}
    {yO : O → ι → ℝ} {β : EuclideanSpace ℝ p} (h : UnbModel P X dO FO eO cO yO β)
    (h4ee : ∀ m h' a b, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' b *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) h')) P)
    (h4ef : ∀ m h' a b c, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) m * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' b *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) h' c)) P)
    (h4ff : ∀ m h' a b c d, Integrable (fun ω => (annihD (dO (X 0 ω)) * FO (X 0 ω)) m a *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) m b * ((annihD (dO (X 0 ω)) * FO (X 0 ω)) h' c *
      (annihD (dO (X 0 ω)) * FO (X 0 ω)) h' d)) P) :
    PlimMat P (feAvarRob (fun i ω => annihD (dO (X i ω)) * FO (X i ω))
      (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)))
      ((feA P (fun o => annihD (dO o) * FO o) X)⁻¹ *
        feS P (fun o => annihD (dO o) * FO o) (fun o => annihD (dO o) *ᵥ eO o) X *
        (feA P (fun o => annihD (dO o) * FO o) X)⁻¹) := by
  obtain ⟨hFF, hFe, hFe0⟩ := unb_integrable h
  have horth : ∀ a, ∫ ω, feFv (annihD (dO (X 0 ω)) * FO (X 0 ω))
      (annihD (dO (X 0 ω)) *ᵥ eO (X 0 ω)) a ∂P = 0 := fun a =>
    eq_5_3_9 (D := fun ω => dO (X 0 ω)) (h.meas_d.comp (h.iid.measurable 0)) hFe0
      h.no_select a
  have hyt : (fun i ω => annihD (dO (X i ω)) *ᵥ yO (X i ω)) = fun i ω =>
      (annihD (dO (X i ω)) * FO (X i ω)) *ᵥ β.ofLp + annihD (dO (X i ω)) *ᵥ eO (X i ω) := by
    funext i ω
    exact unb_Qy h.model (X i ω)
  rw [hyt]
  exact feasy_robust_avar h.iid (unb_measurable_Ft h.meas_d h.meas_F)
    (unb_measurable_Et h.meas_d h.meas_e) hFF hFe h4ee h4ef h4ff horth h.ident β

/-! ### Identification: a correction -/

omit [Fintype p] [DecidableEq p] in
/-- Correction to Proposition 5.4: a group observed in one period only (`dᵢ = eₘ₀`, the other
rows of `Fᵢ` zero by (5.3.3)) has `F̃ᵢ = QFᵢ = 0`. If every group is of this kind,
`E(F̃ᵢ'F̃ᵢ) = 0`, although (5.1.15) — stated with the balanced `Q` of (5.1.10) — can hold
(`unb_balanced_Q_ne`). So (5.1.15) does not deliver the nonsingularity of `E(F̃ᵢ'F̃ᵢ)` that
the proof of Proposition 5.4 uses; `UnbModel` assumes it directly. -/
theorem unb_single_obs (m0 : ι) (F : Matrix ι p ℝ) (hF : ∀ m a, m ≠ m0 → F m a = 0) :
    annihD (Pi.single m0 1) * F = 0 := by
  ext m a
  rw [Matrix.mul_apply, Finset.sum_eq_single m0 (fun k _ hk => by simp [hF k a hk])
    (fun h => absurd (Finset.mem_univ m0) h)]
  rw [unb_annihD_apply]
  by_cases hm : m = m0
  · subst hm; simp [dotProduct, Pi.single_apply]
  · simp [hm, dotProduct]

/-- With the balanced `Q` of (5.1.10), the same `Fᵢ` (here `M = 2`, `fᵢ₁ = 1`, `fᵢ₂ = 0`) is not
annihilated: `QFᵢ ≠ 0`. -/
theorem unb_balanced_Q_ne : withinQ (Fin 2) * !![(1 : ℝ); 0] ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, within_Q_apply, Fin.sum_univ_two] at this
  norm_num at this

/-! ### Review Questions 5.3.2 and 5.3.3 -/

/-- The `Mᵢ × M` selection matrix that keeps the available rows `s : κ → ι`. -/
def unbSel {κ : Type*} (s : κ → ι) : Matrix κ ι ℝ :=
  Matrix.of fun k m => if s k = m then 1 else 0

/-- The availability indicator `dᵢ` of the rows `s`. -/
def unbInd {κ : Type*} [Fintype κ] (s : κ → ι) : ι → ℝ :=
  fun m => if ∃ k, s k = m then 1 else 0

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- Filled rows are recovered from the compressed ones: `S'(SF) = F`. -/
theorem unb_sel_mul {κ : Type*} [Fintype κ] {s : κ → ι} (hs : Function.Injective s)
    (F : Matrix ι p ℝ) (hF : ∀ m a, (¬∃ k, s k = m) → F m a = 0) :
    (unbSel s)ᵀ * F.submatrix s id = F := by
  ext m a
  simp only [Matrix.mul_apply, transpose_apply, unbSel, of_apply, submatrix_apply, id, ite_mul,
    one_mul, zero_mul]
  by_cases hm : ∃ k, s k = m
  · obtain ⟨k0, rfl⟩ := hm
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hs.ne hb])
      (fun h => absurd (Finset.mem_univ k0) h)]
    simp
  · rw [hF m a hm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [show ¬ s k = m from fun h => hm ⟨k, h⟩, ↓reduceIte]

omit [Fintype ι] in
/-- Filled vectors are recovered from the compressed ones: `S'(Sy) = y`. -/
theorem unb_sel_mulVec {κ : Type*} [Fintype κ] {s : κ → ι} (hs : Function.Injective s)
    (y : ι → ℝ) (hy : ∀ m, (¬∃ k, s k = m) → y m = 0) :
    (unbSel s)ᵀ *ᵥ (fun k => y (s k)) = y := by
  ext m
  simp only [Matrix.mulVec, dotProduct, transpose_apply, unbSel, of_apply, ite_mul, one_mul,
    zero_mul]
  by_cases hm : ∃ k, s k = m
  · obtain ⟨k0, rfl⟩ := hm
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hs.ne hb])
      (fun h => absurd (Finset.mem_univ k0) h)]
    simp
  · rw [hy m hm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [show ¬ s k = m from fun h => hm ⟨k, h⟩, ↓reduceIte]

/-- `S Q S' = Q*`: the annihilator of `dᵢ`, restricted to the available rows, is the
annihilator of `dᵢ* = 1_{Mᵢ}`. -/
theorem unb_sel_Q {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ι}
    (hs : Function.Injective s) :
    unbSel s * annihD (unbInd s) * (unbSel s)ᵀ = withinQ κ := by
  have hdd : unbInd s ⬝ᵥ unbInd s = Fintype.card κ := by
    have e : (Finset.univ.filter fun m => ∃ k, s k = m) = Finset.univ.image s := by
      ext m; simp [eq_comm]
    have hsq : ∀ i, unbInd s i * unbInd s i = unbInd s i := fun i => by
      unfold unbInd; split_ifs <;> simp
    simp only [dotProduct, hsq]
    unfold unbInd
    rw [Finset.sum_boole, e, Finset.card_image_of_injective _ hs, Finset.card_univ]
  ext k l
  simp only [Matrix.mul_apply, transpose_apply, unbSel, of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [unb_annihD_apply, within_Q_apply, hdd]
  have h1 : ∀ j, unbInd s (s j) = 1 := fun j => by simp [unbInd]
  simp only [h1, hs.eq_iff]
  ring

omit [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.3.2** (p. 341): compressing the data. With `yᵢ*`, `Fᵢ*` the
available rows (`Mᵢ` of them) and `Q*` the annihilator of `dᵢ* = 1_{Mᵢ}`, the summands of
(5.2.4) are unchanged: `(Q*Fᵢ*)'(Q*Fᵢ*) = F̃ᵢ'F̃ᵢ` and `(Q*Fᵢ*)'(Q*yᵢ*) = F̃ᵢ'ỹᵢ`; so the
fixed-effects estimator can be written in terms of the starred matrices and vectors. -/
theorem review_5_3_2 {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ι}
    (hs : Function.Injective s) (F : Matrix ι p ℝ) (y : ι → ℝ)
    (hF : ∀ m a, (¬∃ k, s k = m) → F m a = 0) (hy : ∀ m, (¬∃ k, s k = m) → y m = 0) :
    (withinQ κ * F.submatrix s id)ᵀ * (withinQ κ * F.submatrix s id) =
      (annihD (unbInd s) * F)ᵀ * (annihD (unbInd s) * F) ∧
    (withinQ κ * F.submatrix s id)ᵀ *ᵥ (withinQ κ *ᵥ fun k => y (s k)) =
      (annihD (unbInd s) * F)ᵀ *ᵥ (annihD (unbInd s) *ᵥ y) := by
  have hQ := unb_sel_Q (ι := ι) hs
  have hF' := unb_sel_mul hs F hF
  have hy' := unb_sel_mulVec hs y hy
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, unb_annihD_transpose, within_Q_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (withinQ κ), within_Q_idem, Matrix.mul_assoc,
      ← Matrix.mul_assoc (annihD _), unb_annihD_idem]
    conv_rhs => rw [← hF']
    rw [← hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, unb_annihD_transpose, within_Q_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, within_Q_idem,
      Matrix.mul_assoc, unb_annihD_idem]
    conv_rhs => rw [← hF', ← hy']
    rw [← hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.3.3(a)–(b)** (p. 341): pooled OLS in levels (4.6.11′) on an
unbalanced panel, with the missing rows of `yᵢ` and `Zᵢ` zeroed out, is
`δ̂ = (Σᵢ Zᵢ'Zᵢ)⁻¹Σᵢ Zᵢ'yᵢ`; under `E(Zᵢ'εᵢ) = 0` and `E(Zᵢ'Zᵢ)` nonsingular it is consistent and
asymptotically normal with `Avar(δ̂) = [E(Zᵢ'Zᵢ)]⁻¹E(Zᵢ'εᵢεᵢ'Zᵢ)[E(Zᵢ'Zᵢ)]⁻¹` (the zeroed rows
contribute nothing). -/
theorem review_5_3_3_ab {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hZZ : ∀ m a b, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (ZO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hL : MemLp (fun ω => feFv (ZO (X 0 ω)) (eO (X 0 ω))) 2 P)
    (hA : (feA P ZO X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => ZO (X i ω))
      (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω))) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (feEstT (fun i ω => ZO (X i ω))
      (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)) n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P ZO X)⁻¹ * feS P ZO eO X * (feA P ZO X)⁻¹)) :=
  ⟨feasy_consistent hX hZ he hZZ hZe horth hA δ, feasy_normal hX hZ he hZZ horth hL hA δ⟩

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.3.3(c)** (p. 341): replacing `F̃ᵢ` by `Zᵢ`, `Q` by `I_M` and `η̃ᵢ`
by `εᵢ` in Proposition 5.3(b), the robust estimate built from the pooled-OLS residuals is
consistent for the asymptotic variance. -/
theorem review_5_3_3_c {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hZZ : ∀ m a b, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m *
      (ZO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => ZO (X 0 ω) m a * eO (X 0 ω) m *
      (ZO (X 0 ω) h b * ZO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => ZO (X 0 ω) m a * ZO (X 0 ω) m b *
      (ZO (X 0 ω) h c * ZO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (ZO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P ZO X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    PlimMat P (feAvarRob (fun i ω => ZO (X i ω)) (fun i ω => ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)))
      ((feA P ZO X)⁻¹ * feS P ZO eO X * (feA P ZO X)⁻¹) :=
  feasy_robust_avar hX hZ he hZZ hZe h4ee h4ef h4ff horth hA δ

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The GMM interpretation of fixed effects

Hayashi, *Econometrics* (2000), Analytical Exercise 2 (pp. 352–355) and Analytical
Exercise 5(c) (p. 357).

`C` is an `M × (M − 1)` matrix of full column rank with `C'1_M = 0` (condition (8)).
Premultiplying the `M` equations (5.1.1″) by `C'` gives the `M − 1` equations
`ŷᵢ = F̂ᵢβ + η̂ᵢ` (9), with `ŷᵢ = C'yᵢ`, `F̂ᵢ = C'Fᵢ` and `η̂ᵢ = C'ηᵢ`. The `j`-th row of `F̂ᵢ` is
`Âⱼ'xᵢ` with `Âⱼ = Σₘ cₘⱼAₘ` (`gmA`), so the transformed system is again an error-components
model, now with no time-invariant regressors (`B = 0` with no columns), no individual effect,
and error covariance `C'ΣC`.

Proved:
* **Ex. 2(b)**: `ŷᵢ = F̂ᵢβ + η̂ᵢ` (`exercise_5_2_b`), and `η̂ᵢ = C'ηᵢ = C'εᵢ` (`gm_eta`);
* **Ex. 2(c)**: the transformed system satisfies all the assumptions of the error-components
  model (`exercise_5_2_c`); its identification condition is equivalent to (5.1.15)
  (`gm_ident_iff`), and `E(ĝᵢĝᵢ') = (C'ΣC) ⊗ E(xᵢxᵢ')` (`exercise_5_2_c_S`);
* **Ex. 2(d), (h)**: the GMM estimator (7) with `Ŵ = (C'C)⁻¹ ⊗ S_xx⁻¹` (10), or with
  `Ψ̂ = σ̂²C'C` (16), is numerically the fixed-effects estimator (`exercise_5_2_d`,
  `exercise_5_2_h`); under (15), `Ψ = σ²C'C` and `σ̂²C'C` is consistent (`exercise_5_2_h_psi`);
* **Ex. 2(e)**: the efficient GMM estimator is (12) (`exercise_5_2_e_formula`), it is
  consistent, asymptotically normal and efficient (`exercise_5_2_e`), and its asymptotic
  variance is `[E(F̂ᵢ'Ψ⁻¹F̂ᵢ)]⁻¹` (13) (`exercise_5_2_e_avar`);
* **Ex. 2(f)**: `Ψ̂` of (14) is consistent (`exercise_5_2_f`);
* **Ex. 2(g)**: Sargan's statistic is asymptotically `χ²(K(M − 1) − #β)` (`exercise_5_2_g`);
* **Ex. 5(c)**: `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)` is positive definite (`exercise_5_5_c`).

The `p ⊕ Empty`-indexed coefficient of the transformed model is `β` with an empty `γ`; the
block identities `gm_block_SFF`, `gm_block_SFy` translate.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM
open Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι κ k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [MeasurableSpace O]

/-! ### The transformed system -/

/-- Hayashi, Ex. 2(b), p. 352: the `j`-th row of `F̂ᵢ = C'Fᵢ` is `Âⱼ'xᵢ` with `Âⱼ = Σₘ cₘⱼAₘ`. -/
def gmA (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) : κ → Matrix k p ℝ :=
  fun j => Matrix.of fun l a => ∑ m, C m j * A m l a

/-- Hayashi, Ex. 2(b), p. 352: `ŷᵢ = C'yᵢ`. -/
def gmY (C : Matrix ι κ ℝ) (yO : O → ι → ℝ) : O → κ → ℝ := fun o => Cᵀ *ᵥ yO o

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- `F̂ᵢ = C'Fᵢ`. -/
theorem gm_F (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) :
    ecF (gmA C A) x = Cᵀ * ecF A x := by
  ext j a
  simp only [ecF, gmA, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- `C'1_M = 0` columnwise: `Σₘ cₘⱼ = 0`. -/
theorem gm_colsum {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (j : κ) :
    ∑ m, C m j = 0 := by
  have := congrFun h1 j
  simpa [Matrix.mulVec, dotProduct] using this

omit [Fintype κ] [DecidableEq κ] in
/-- `C'Q = C'` when `C'1_M = 0`. -/
theorem gm_CtQ {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    Cᵀ * withinQ ι = Cᵀ := by
  ext j m
  simp only [Matrix.mul_apply, within_Q_apply, Matrix.transpose_apply, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_mul, gm_colsum h1 j, zero_mul, sub_zero]

omit [DecidableEq q] [MeasurableSpace O] in
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] in
/-- The composite error of the transformed system: `ε̂ᵢⱼ = Σₘ cₘⱼεᵢₘ`, i.e. `ε̂ᵢ = C'εᵢ`. -/
theorem gm_eps {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (j : κ) :
    ecEps (gmY C yO) xO (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
  have hF : ∀ (A' : ι → Matrix k p ℝ) m, ((A' m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp =
      (ecF A' (xO o) *ᵥ β.ofLp) m := fun A' m => rfl
  have hF' : ((gmA C A j)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp =
      (ecF (gmA C A) (xO o) *ᵥ β.ofLp) j := rfl
  simp only [ecEps, hF, hF', gm_F, ← Matrix.mulVec_mulVec, gmY, Matrix.transpose_zero,
    Matrix.zero_mulVec, zero_dotProduct, sub_zero, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, gm_colsum h1 j, zero_mul]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace O] in
/-- Hayashi, Ex. 2(c) hint, p. 353: `η̂ᵢ = C'ηᵢ = C'εᵢ` (since `εᵢ = 1_M·αᵢ + ηᵢ`). -/
theorem gm_eta {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (j : κ) :
    ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEta yO xO αO A B β γ o m ∧
    ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
  have e2 : ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
    rw [ecEta, gm_eps h1 yO xO A B β γ o j, sub_zero]
  refine ⟨e2.trans ?_, e2⟩
  have e3 : ∀ m, ecEps yO xO A B β γ o m = ecEta yO xO αO A B β γ o m + αO o := fun m => by
    simp [ecEta]
  simp only [e3, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, gm_colsum h1 j, zero_mul,
    add_zero]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 2(b)** (p. 352): premultiplying (5.1.1″) by `C'` gives the
`M − 1` equations `ŷᵢ = F̂ᵢβ + η̂ᵢ` (9), `ŷᵢ = C'yᵢ`, `F̂ᵢ = C'Fᵢ`, `η̂ᵢ = C'ηᵢ`: the fixed effect
and the time-invariant regressors drop out. -/
theorem exercise_5_2_b {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) :
    gmY C yO o = (Cᵀ * ecF A (xO o)) *ᵥ β.ofLp +
      Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m := by
  ext j
  have h := (gm_eta h1 yO xO αO A B β γ o j).1
  have e : ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      gmY C yO o j - ((Cᵀ * ecF A (xO o)) *ᵥ β.ofLp) j := by
    simp only [ecEta, ecEps, Matrix.transpose_zero, Matrix.zero_mulVec, zero_dotProduct,
      sub_zero]
    rw [← gm_F]
    rfl
  have hη : (Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m) j =
      ∑ m, C m j * ecEta yO xO αO A B β γ o m := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.add_apply, hη, ← h, e]
  ring

/-! ### Analytical Exercise 2(c): the transformed system is an error-components model -/

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- `Â` stacked: `E(F̂ᵢ ⊗ xᵢ)`'s coefficient matrix is `(C' ⊗ I_K)A`. -/
theorem gm_Ast (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) :
    ecAst (gmA C A) = exKron Cᵀ (1 : Matrix k k ℝ) * ecAst A := by
  ext ⟨j, l⟩ a
  simp [ecAst, gmA, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]

omit [DecidableEq p] in
/-- Hayashi, Ex. 2(c) hint (answer sheet), p. 353: `(C' ⊗ I_K)A` and `(Q ⊗ I_K)A` have the same
rank, because `Q ⊗ I = (C(C'C)⁻¹ ⊗ I)(C' ⊗ I)` and `C' ⊗ I = (C' ⊗ I)(Q ⊗ I)`. -/
theorem gm_rank_eq {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (M : Matrix (Σ _ : ι, k) p ℝ) :
    (exKron Cᵀ (1 : Matrix k k ℝ) * M).rank =
      (exKron (withinQ ι) (1 : Matrix k k ℝ) * M).rank := by
  have e1 : exKron (withinQ ι) (1 : Matrix k k ℝ) =
      exKron (C * (Cᵀ * C)⁻¹) (1 : Matrix k k ℝ) * exKron Cᵀ (1 : Matrix k k ℝ) := by
    rw [ex_kron_mul, Matrix.mul_one, ← exercise_5_2_11 C hC h1 hcard, projMat]
  have e2 : exKron Cᵀ (1 : Matrix k k ℝ) =
      exKron Cᵀ (1 : Matrix k k ℝ) * exKron (withinQ ι) (1 : Matrix k k ℝ) := by
    rw [ex_kron_mul, Matrix.mul_one, gm_CtQ h1]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [e2, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  · conv_lhs => rw [e1, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _

omit [DecidableEq p] in
/-- A matrix with an extra empty block of columns has the rank of the matrix. -/
theorem gm_rank_fromCols_empty {r : Type*} (M : Matrix r p ℝ)
    (N : Matrix r Empty ℝ) : (Matrix.fromCols M N).rank = M.rank := by
  have e : Matrix.fromCols M N = M.submatrix (Equiv.refl r) (Equiv.sumEmpty p Empty) := by
    ext i c
    rcases c with a | e
    · rfl
    · exact e.elim
  rw [e, Matrix.rank_submatrix]

omit [MeasurableSpace O] in
omit [DecidableEq p] in
/-- Hayashi, Ex. 2(c), p. 353: the identification condition of the transformed system,
`E(F̂ᵢ ⊗ xᵢ)` of full column rank, is equivalent to (5.1.15) (given `E(xᵢxᵢ')` nonsingular). -/
theorem gm_ident_iff {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (hxx : (sigmaXX P (ecX xO X)).det ≠ 0)
    (A : ι → Matrix k p ℝ) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) ↔ FEIdent P xO X A := by
  rw [Assumption44', haus_Sxz_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _
    (idn_kron_one_det hxx), ecH, gm_rank_fromCols_empty, gm_Ast, gm_rank_eq hC h1 hcard,
    ← idn_Aq_eq, exercise_5_6_b hx A hxx]
  simp

omit [DecidableEq ι] in
/-- `(C' ⊗ I_K)ᵀ` acts injectively when `C` has full column rank. -/
theorem gm_vecMul_injective {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) :
    Function.Injective (exKron Cᵀ (1 : Matrix k k ℝ)).vecMul := by
  intro v w hvw
  simp only at hvw
  have h0 : (v - w) ᵥ* exKron Cᵀ (1 : Matrix k k ℝ) = 0 := by
    rw [Matrix.sub_vecMul, hvw, sub_self]
  have hl : ∀ l, (fun j => (v - w) ⟨j, l⟩) = 0 := fun l => by
    have hCw : C *ᵥ (fun j => (v - w) ⟨j, l⟩) = 0 := by
      ext m
      have := congrFun h0 ⟨m, l⟩
      simpa [Matrix.vecMul, dotProduct, exKron, Fintype.sum_sigma, Matrix.one_apply,
        Matrix.mulVec, mul_comm] using this
    refine Matrix.eq_zero_of_mulVec_eq_zero hC ?_
    rw [← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_zero]
  funext r
  have := congrFun (hl r.2) r.1
  exact sub_eq_zero.1 this

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(c)** (p. 353): if `{yᵢ, Zᵢ}` satisfies the assumptions of
the error-components model (5.1.1″), (5.1.2), (5.1.8), (5.1.4)–(5.1.6), and (5.1.15) holds,
then `{ŷᵢ, F̂ᵢ}` satisfies the assumptions of the random-effects model for the `M − 1` equation
system (9): it is i.i.d., `E(η̂ᵢ ⊗ xᵢ) = 0`, `E(F̂ᵢ ⊗ xᵢ)` has full column rank,
`E(η̂ᵢη̂ᵢ' | xᵢ) = C'ΣC` and `E(ĝᵢĝᵢ')` is nonsingular. -/
theorem exercise_5_2_c [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    ECModel P X (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0
      (Cᵀ * σ * C) := by
  have hxx : (sigmaXX P (ecX xO X)).det ≠ 0 :=
    ((eq_5_1_6' h.iid.measurable h.meas_x h.g_sq h.homo).1 h.S_nonsing).2
  have hη : ∀ m, MemLp (fun ω => ecEta yO xO αO A B β γ (X 0 ω) m) 2 P :=
    prop_memLp_eta h.α_sq h.eps_sq
  have hxc : ∀ l, MemLp (fun ω => xO (X 0 ω) l) 2 P := lln_memLp_two_coord h.x_sq
  -- the products `ε̂ᵢⱼε̂ᵢₕ` as combinations of the `εᵢₘεᵢₘ'`
  have hprod : ∀ (j h' : κ) (t : ℕ),
      (fun ω => olsErr (ecY (gmY C yO) X j) (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecDelta β 0) t ω * olsErr (ecY (gmY C yO) X h')
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h') (ecDelta β 0) t ω) =
      ∑ m, ∑ m', (C m j * C m' h') • fun ω =>
        olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω *
          olsErr (ecY yO X m') (ecZ A B xO X m') (ecDelta β γ) t ω := by
    intro j h' t
    funext ω
    simp only [ec_olsErr, gm_eps h1 yO xO A B β γ, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  refine ⟨h.iid, feasy_measurable_mulVec measurable_const h.meas_y, h.meas_x,
    measurable_const, h.x_sq, memLp_const 0, fun j => ?_, fun j => by simp, fun j l => ?_,
    (gm_ident_iff h.x_sq hxx A hC h1 hcard).2 hfe, fun j h' t => ?_, ?_, ?_⟩
  · -- `E(ε̂ᵢⱼ²) < ∞`
    simp only [gm_eps h1 yO xO A B β γ]
    exact memLp_finsetSum _ fun m _ => (h.eps_sq m).const_mul _
  · -- `E(xᵢₗη̂ᵢⱼ) = 0`
    have hg := fun o => (gm_eta h1 yO xO αO A B β γ o j).1
    simp only [hg, Finset.mul_sum]
    have hi : ∀ m, Integrable (fun ω => xO (X 0 ω) l * (C m j *
        ecEta yO xO αO A B β γ (X 0 ω) m)) P := fun m => by
      simp only [mul_left_comm (xO _ l)]
      exact ((hxc l).integrable_mul (hη m)).const_mul _
    rw [integral_finsetSum _ fun m _ => hi m]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [mul_left_comm (xO _ l)]
    rw [integral_const_mul, h.orth_η m l, mul_zero]
  · -- conditional homoskedasticity with `C'ΣC`
    obtain hH := fun m m' => h.homo m m' t
    refine ⟨?_, ?_⟩
    · rw [hprod]
      exact integrable_finsetSum' _ fun m _ => integrable_finsetSum' _ fun m' _ =>
        (hH m m').1.smul _
    · rw [hprod]
      set e : ι → ι → Ω → ℝ := fun m m' ω =>
        olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω *
          olsErr (ecY yO X m') (ecZ A B xO X m') (ecDelta β γ) t ω with he
      set 𝓜 := MeasurableSpace.comap (fun ω => (ecX xO X t ω, ecX xO X t ω))
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ k × EuclideanSpace ℝ k)) with h𝓜
      change P[∑ m, ∑ m', (C m j * C m' h') • e m m' | 𝓜] =ᵐ[P]
        fun _ => (Cᵀ * σ * C) j h'
      have hi : ∀ m m', Integrable (e m m') P := fun m m' => (hH m m').1
      have hc : ∀ m m', P[e m m' | 𝓜] =ᵐ[P] fun _ => σ m m' := fun m m' => (hH m m').2
      have A1 := condExp_finsetSum (μ := P) (s := Finset.univ)
        (f := fun m => ∑ m', (C m j * C m' h') • e m m')
        (fun m _ => integrable_finsetSum' _ fun m' _ => (hi m m').smul _) 𝓜
      have A2 := fun m => condExp_finsetSum (μ := P) (s := Finset.univ)
        (f := fun m' => (C m j * C m' h') • e m m') (fun m' _ => (hi m m').smul _) 𝓜
      have A3 := fun m m' => condExp_smul (μ := P) (C m j * C m' h') (e m m') 𝓜
      filter_upwards [A1, ae_all_iff.2 A2, ae_all_iff.2 fun m => ae_all_iff.2 (A3 m),
        ae_all_iff.2 fun m => ae_all_iff.2 (hc m)] with ω e1 e2 e3 e4
      rw [e1, Finset.sum_apply]
      simp only [e2, Finset.sum_apply, e3, Pi.smul_apply, e4, smul_eq_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  · -- `E(ĝᵢĝᵢ') < ∞`
    refine MemLp.of_eval_piLp fun r => ?_
    simp only [ec_meG_apply, gm_eps h1 yO xO A B β γ, Finset.sum_mul, mul_assoc]
    refine memLp_finsetSum _ fun m _ => ?_
    have := (lln_memLp_two_coord h.g_sq ⟨m, r.2⟩).const_mul (C m r.1)
    simpa only [ec_meG_apply] using this
  · -- `E(ĝᵢĝᵢ') = (C' ⊗ I)E(gᵢgᵢ')(C ⊗ I)` is positive definite
    have hg : ∀ ω, meG (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) (ecY (gmY C yO) X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
        (fun _ => ecDelta β 0) 0 ω = mulVecE (exKron Cᵀ (1 : Matrix k k ℝ))
        (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω) := fun ω => by
      ext r
      simp only [ec_meG_apply, gm_eps h1 yO xO A B β γ, mulVecE, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, exKron, Matrix.of_apply, Fintype.sum_sigma,
        Matrix.transpose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hS := me_smat_posDef (review_5_1_1 h).2.2.1
    have hpd := hS.mul_mul_conjTranspose_same (gm_vecMul_injective (k := k) hC)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
    unfold meSmat at hpd
    rw [← idn_integral_quad h.g_sq] at hpd
    have e : meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) P (ecY (gmY C yO) X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
        (fun _ => ecDelta β 0) = Matrix.of fun a b => ∫ ω,
          mulVecE (exKron Cᵀ (1 : Matrix k k ℝ)) (meG (kk := fun _ => k)
            (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
            (fun _ => ecDelta β γ) 0 ω) a *
          mulVecE (exKron Cᵀ (1 : Matrix k k ℝ)) (meG (kk := fun _ => k)
            (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
            (fun _ => ecDelta β γ) 0 ω) b ∂P := by
      ext a b
      simp only [meSmat, Matrix.of_apply]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hg])
    rw [e]
    exact hpd.det_pos.ne'

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Ex. 2(c), p. 353: `E(ĝᵢĝᵢ') = E(η̂ᵢη̂ᵢ') ⊗ E(xᵢxᵢ')` with `E(η̂ᵢη̂ᵢ') = C'ΣC`, so its
nonsingularity is that of `E(xᵢxᵢ')` (and of `C'ΣC`). -/
theorem exercise_5_2_c_S [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) P (ecY (gmY C yO) X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
      (fun _ => ecDelta β 0) = kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X)) := by
  have h' := exercise_5_2_c h hfe hC h1 hcard
  exact eq_4_5_9 (fun t => h'.meas_x.comp (h'.iid.measurable t)) h'.g_sq h'.homo

/-! ### Block identities -/

omit mΩ [Fintype ι] [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] [MeasurableSpace O] in
/-- The `β`-coordinates of `ẑᵢⱼ = Dⱼ'xᵢ` are the `j`-th row of `Fᵢ`. -/
theorem gm_z_inl (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (xO : O → EuclideanSpace ℝ k)
    (X : ℕ → Ω → O) (m : ι) (t : ℕ) (ω : Ω) (a : p) :
    ecZ A B xO X m t ω (Sum.inl a) = ecF A (xO (X t ω)) m a := by
  simp [ecZ, surZ, ecX, mulVecE, ecD, ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Reordering a triple sum. -/
theorem gm_sum3 {α β γ : Type*} [Fintype β] [Fintype γ] (s : Finset α) (f : α → β → γ → ℝ) :
    ∑ t ∈ s, ∑ h, ∑ j, f t h j = ∑ j, ∑ h, ∑ t ∈ s, f t h j :=
  calc ∑ t ∈ s, ∑ h, ∑ j, f t h j = ∑ h, ∑ t ∈ s, ∑ j, f t h j := Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ t ∈ s, f t h j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ h, ∑ t ∈ s, f t h j := Finset.sum_comm

omit mΩ [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- Hayashi, (4.6.8) for the transformed system: `ΣⱼΣₕ wʲʰ(1/n)Σᵢẑᵢⱼẑᵢₕ'` restricted to the `β`
block is `(1/n)ΣᵢF̂ᵢ'WF̂ᵢ`. -/
theorem gm_block_SFF {l : Type*} {z : κ → ℕ → Ω → EuclideanSpace ℝ l} (e : p → l)
    (G : ℕ → Matrix κ p ℝ) (ω : Ω) (hz : ∀ j t a, z j t ω (e a) = G t j a)
    (W : Matrix κ κ ℝ) (n : ℕ) :
    (∑ j, ∑ h, W j h • sxz (z j) (z h) n ω).submatrix e e =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (G t)ᵀ * W * G t := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    gset_sxz_apply, hz, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [gm_sum3]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun t _ => by ring

omit mΩ [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- Hayashi, (4.6.8) for the transformed system: `ΣⱼΣₕ wʲʰ(1/n)Σᵢẑᵢⱼŷᵢₕ` restricted to the `β`
block is `(1/n)ΣᵢF̂ᵢ'Wŷᵢ`. -/
theorem gm_block_SFy {l : Type*} [Fintype l] {z : κ → ℕ → Ω → EuclideanSpace ℝ l}
    {yh : κ → ℕ → Ω → ℝ} (e : p → l) (G : ℕ → Matrix κ p ℝ) (yv : ℕ → κ → ℝ) (ω : Ω)
    (hz : ∀ j t a, z j t ω (e a) = G t j a) (hy : ∀ h t, yh h t ω = yv t h)
    (W : Matrix κ κ ℝ) (n : ℕ) (a : p) :
    (∑ j, ∑ h, W j h • (sxy (yh h) (z j) n ω).ofLp) (e a) =
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (G t)ᵀ *ᵥ (W *ᵥ yv t)) a := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sxy, sampleMean, WithLp.ofLp_smul,
    WithLp.ofLp_sum, hz, hy, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [gm_sum3]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun t _ => by ring

/-- With no `γ`, the `β` block of `M⁻¹v` is `(M_ββ)⁻¹v_β`. -/
theorem gm_inl_inv (M : Matrix (p ⊕ Empty) (p ⊕ Empty) ℝ) (v : p ⊕ Empty → ℝ) (a : p) :
    mulVecE M⁻¹ (WithLp.toLp 2 v) (Sum.inl a) =
      ((M.submatrix Sum.inl Sum.inl)⁻¹ *ᵥ fun b => v (Sum.inl b)) a := by
  have e : M.submatrix Sum.inl Sum.inl = M.submatrix (Equiv.sumEmpty p Empty).symm
      (Equiv.sumEmpty p Empty).symm := rfl
  rw [e, Matrix.inv_submatrix_equiv]
  simp [mulVecE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `(c⁻¹M)⁻¹(c⁻¹v) = M⁻¹v` for `c ≠ 0`. -/
theorem gm_inv_smul_mulVec {c : ℝ} (hc : c ≠ 0) (M : Matrix p p ℝ) (v : p → ℝ) :
    (c⁻¹ • M)⁻¹ *ᵥ (c⁻¹ • v) = M⁻¹ *ᵥ v := by
  by_cases hM : IsUnit M.det
  · have e : (c⁻¹ • M)⁻¹ = c • M⁻¹ := by
      have := Matrix.inv_smul' (A := M) (k := Units.mk0 c⁻¹ (inv_ne_zero hc)) hM
      simpa [Units.smul_def] using this
    rw [e, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · have h2 : ¬IsUnit (c⁻¹ • M).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hM
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ h2]
    simp

omit [MeasurableSpace O] in
omit mΩ in
/-- The random-effects estimator of the transformed system with `Σ̂ = c·C'C` (`c ≠ 0`) is the
fixed-effects estimator (on samples with `S_xx` nonsingular). -/
theorem gm_re_fe {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    {c : ℝ} (hc : c ≠ 0) (n : ℕ) (ω : Ω) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun _ _ => c • (Cᵀ * C)) n ω (Sum.inl a) = ecFE yO xO A X n ω a := by
  have hS : (c • (Cᵀ * C)).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hC
  have hW : (c • (Cᵀ * C))⁻¹ = c⁻¹ • (Cᵀ * C)⁻¹ := by
    have := Matrix.inv_smul' (A := Cᵀ * C) (k := Units.mk0 c hc) (isUnit_iff_ne_zero.2 hC)
    simpa [Units.smul_def] using this
  have hP : C * (Cᵀ * C)⁻¹ * Cᵀ = withinQ ι := exercise_5_2_11 C hC h1 hcard
  have hG : ∀ (F : Matrix ι p ℝ), (Cᵀ * F)ᵀ * (c⁻¹ • (Cᵀ * C)⁻¹) * (Cᵀ * F) =
      c⁻¹ • ((withinQ ι * F)ᵀ * (withinQ ι * F)) := fun F => by
    rw [(fe_Q_gram F 0).1, ← hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have hv : ∀ (F : Matrix ι p ℝ) (y : ι → ℝ), (Cᵀ * F)ᵀ *ᵥ ((c⁻¹ • (Cᵀ * C)⁻¹) *ᵥ (Cᵀ *ᵥ y)) =
      c⁻¹ • ((withinQ ι * F)ᵀ *ᵥ (withinQ ι *ᵥ y)) := fun F y => by
    rw [(fe_Q_gram F y).2, ← hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.smul_mul]
  rw [reEst_eq _ _ _ _ n ω hS hxx, gm_inl_inv]
  have hz : ∀ j t b, surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) j t ω (Sum.inl b) = (Cᵀ * ecF A (xO (X t ω))) j b := fun j t b => by
    rw [← gm_F]; exact gm_z_inl (gmA C A) 0 xO X j t ω b
  have hM := gm_block_SFF Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) ω hz
    ((c • (Cᵀ * C))⁻¹) n
  have hy : ∀ h t, ecY (gmY C yO) X h t ω = (Cᵀ *ᵥ yO (X t ω)) h := fun h t => rfl
  have hM' : (∑ m, ∑ h, (c • (Cᵀ * C))⁻¹ m h • sxz (surZ (ll := fun _ => p ⊕ Empty)
      (ecD (gmA C A) 0) (ecX xO X) m) (surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) 0)
      (ecX xO X) h) n ω).submatrix Sum.inl Sum.inl =
      c⁻¹ • feSFF (fun i ω => ecFt A (xO (X i ω))) n ω := by
    rw [hM, hW]
    simp only [hG, feSFF, sampleMeanMat, ecFt, Finset.smul_sum, smul_comm c⁻¹]
  have hv' : (fun b => (∑ m, ∑ h, (c • (Cᵀ * C))⁻¹ m h • (sxy (ecY (gmY C yO) X h)
      (surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) 0) (ecX xO X) m) n ω).ofLp)
      (Sum.inl b)) = c⁻¹ • (feSFy (fun i ω => ecFt A (xO (X i ω)))
        (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω).ofLp := by
    funext b
    rw [gm_block_SFy Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω)))
      (fun t => Cᵀ *ᵥ yO (X t ω)) ω hz hy, hW]
    simp only [hv, feSFy, sampleMean, feFv, ecFt, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hM', hv', gm_inv_smul_mulVec hc]
  rfl

omit [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(d)** (p. 353): the fixed-effects estimator (5.2.4) is the
GMM estimator (7) for the transformed system with `S_xz = (1/n)ΣF̂ᵢ ⊗ xᵢ`, `s_xy = (1/n)Σŷᵢ ⊗ xᵢ`
and `Ŵ = (C'C)⁻¹ ⊗ S_xx⁻¹` (10) — the random-effects form (4.6.8) with `Σ̂ = C'C`, in which
`xᵢ` disappears. -/
theorem exercise_5_2_d {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    (n : ℕ) (ω : Ω) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun _ _ => Cᵀ * C) n ω (Sum.inl a) = ecFE yO xO A X n ω a := by
  have := gm_re_fe hC h1 hcard yO xO A X one_ne_zero n ω hxx a
  simpa only [one_smul] using this

omit [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(h)** (p. 354): with `Ψ̂ = σ̂²C'C` (16) (`σ̂² ≠ 0`), the
efficient GMM estimator (12) is numerically the fixed-effects estimator. -/
theorem exercise_5_2_h {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    (s2 : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (hs : s2 n ω ≠ 0) (hxx : (sxx (ecX xO X) n ω).det ≠ 0)
    (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun n ω => s2 n ω • (Cᵀ * C)) n ω (Sum.inl a) = ecFE yO xO A X n ω a :=
  gm_re_fe hC h1 hcard yO xO A X hs n ω hxx a

omit [Fintype κ] [DecidableEq κ] in
/-- Hayashi, Ex. 2(h), (15)–(16) (p. 354): if `E(ηᵢηᵢ') = σ²I_M` then
`Ψ = E(η̂ᵢη̂ᵢ') = C'E(ηᵢηᵢ')C = σ²C'C`, and `σ̂² →p σ²` gives `Ψ̂ = σ̂²C'C →p Ψ`. -/
theorem exercise_5_2_h_psi {P : Measure Ω} (C : Matrix ι κ ℝ) {s2 : ℕ → Ω → ℝ} {σ2 : ℝ}
    (hs : TendstoInMeasure P s2 atTop (fun _ => σ2)) :
    Cᵀ * (σ2 • (1 : Matrix ι ι ℝ)) * C = σ2 • (Cᵀ * C) ∧
      PlimMat P (fun n ω => s2 n ω • (Cᵀ * C)) (σ2 • (Cᵀ * C)) := by
  refine ⟨by simp [Matrix.mul_smul, Matrix.smul_mul], fun a b => ?_⟩
  have := cmt_plim_mul hs (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (Cᵀ * C) a b)))
  simpa only [Matrix.smul_apply, smul_eq_mul] using this

/-! ### Analytical Exercise 2(e)–(g): efficient GMM on the transformed system -/

omit [DecidableEq ι] [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(e)**, (12) (p. 354): the efficient GMM estimator of the
transformed system is `β̂ = ((1/n)ΣF̂ᵢ'Ψ̂⁻¹F̂ᵢ)⁻¹(1/n)ΣF̂ᵢ'Ψ̂⁻¹ŷᵢ` (on samples with `Ψ̂`, `S_xx`
nonsingular). -/
theorem exercise_5_2_e_formula {C : Matrix ι κ ℝ} (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (Sh : ℕ → Ω → Matrix κ κ ℝ) (n : ℕ) (ω : Ω)
    (hS : (Sh n ω).det ≠ 0) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X) Sh n ω
      (Sum.inl a) = (((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (Cᵀ * ecF A (xO (X t ω)))ᵀ *
        (Sh n ω)⁻¹ * (Cᵀ * ecF A (xO (X t ω))))⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
          (Cᵀ * ecF A (xO (X t ω)))ᵀ *ᵥ ((Sh n ω)⁻¹ *ᵥ (Cᵀ *ᵥ yO (X t ω))))) a := by
  have hz : ∀ j t b, surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) j t ω (Sum.inl b) = (Cᵀ * ecF A (xO (X t ω))) j b := fun j t b => by
    rw [← gm_F]; exact gm_z_inl (gmA C A) 0 xO X j t ω b
  rw [reEst_eq _ _ _ _ n ω hS hxx, gm_inl_inv,
    gm_block_SFF Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) ω hz]
  congr 2
  funext b
  exact gm_block_SFy Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) (fun t => Cᵀ *ᵥ yO (X t ω)) ω
    hz (fun _ _ => rfl) _ n b

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(e)** (p. 354): applying Proposition 4.7 to the `M − 1`
equations (9), the efficient GMM (random-effects) estimator with `Ψ̂ →p Ψ = C'ΣC` is consistent
and asymptotically normal, and efficient among GMM estimators for (9). -/
theorem exercise_5_2_e [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k}
    {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p}
    {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ)
    (hfe : FEIdent P xO X A) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    {Sh : ℕ → Ω → Matrix κ κ ℝ} (hSh : PlimMat P Sh (Cᵀ * σ * C))
    (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) Sh) atTop (fun _ => ecDelta β 0) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (reEst (ecY (gmY C yO) X)
      (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X) Sh n ω - ecDelta β 0)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' •
        sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹) ∧
    (∀ W : Matrix (Σ _ : κ, k) (Σ _ : κ, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)) W
          (kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X))) - (∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' •
        sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹).PosSemidef) :=
  ec_prop_4_7 (exercise_5_2_c h hfe hC h1 hcard) hSh hShm

omit [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- `(G'WG)ₐᵦ = ΣⱼΣₕ gⱼₐwⱼₕgₕᵦ`. -/
theorem gm_quad_apply (G : Matrix κ p ℝ) (W : Matrix κ κ ℝ) (a b : p) :
    (Gᵀ * W * G) a b = ∑ j, ∑ h, G j a * W j h * G h b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 2(e)**, (13) (p. 354): the `β` block of
`ΣⱼΣₕψʲʰE(ẑᵢⱼẑᵢₕ')` is `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)`, so `Avar(β̂) = [E(F̂ᵢ'Ψ⁻¹F̂ᵢ)]⁻¹`. -/
theorem exercise_5_2_e_avar {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (C : Matrix ι κ ℝ)
    (Ψ : Matrix κ κ ℝ) :
    (∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h')).submatrix Sum.inl Sum.inl =
      (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P) ∧
    ((∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹).submatrix Sum.inl Sum.inl =
      (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P)⁻¹ := by
  have hG : ∀ j a, MemLp (fun ω => (Cᵀ * ecF A (xO (X 0 ω))) j a) 2 P := fun j a => by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun m _ => (prop_memLp_F hx A m a).const_mul _
  have e1 : (∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h')).submatrix Sum.inl Sum.inl =
      Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P := by
    ext a b
    have hi : ∀ j h', Integrable (fun ω => (Cᵀ * ecF A (xO (X 0 ω))) j a * Ψ⁻¹ j h' *
        (Cᵀ * ecF A (xO (X 0 ω))) h' b) P := fun j h' => by
      simp only [mul_comm _ (Ψ⁻¹ j h'), mul_assoc]
      exact ((hG j a).integrable_mul (hG h' b)).const_mul _
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      sigmaXZ, Matrix.of_apply, gm_z_inl, gm_F, gm_quad_apply]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h' _ => hi j h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun h' _ => hi j h']
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  refine ⟨e1, ?_⟩
  rw [← e1]
  have e : ∀ (M : Matrix (p ⊕ Empty) (p ⊕ Empty) ℝ), M.submatrix Sum.inl Sum.inl =
      M.submatrix (Equiv.sumEmpty p Empty).symm (Equiv.sumEmpty p Empty).symm := fun _ => rfl
  rw [e, e, Matrix.inv_submatrix_equiv]

omit [DecidableEq q] in
omit [DecidableEq p] in
/-- Hayashi, **Analytical Exercise 5(c)** (p. 357): `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)` in (13) is positive definite
(hence nonsingular), because `E(F̂ᵢ ⊗ xᵢ)` has full column rank (Ex. 2(c)). -/
theorem exercise_5_5_c [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k}
    {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p}
    {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ)
    (hfe : FEIdent P xO X A) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * (Cᵀ * σ * C)⁻¹ *
      (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P).PosDef := by
  classical
  have h' := exercise_5_2_c h hfe hC h1 hcard
  obtain ⟨hm1, h4, h5, h7⟩ := review_5_1_1 h'
  have hS := me_smat_posDef h5
  rw [exercise_5_2_c_S h hfe hC h1 hcard] at hS
  have hdet := (eq_5_1_6' h'.iid.measurable h'.meas_x h'.g_sq h'.homo).1 h'.S_nonsing
  have hxx : ∀ a b, Integrable (fun ω => ecX xO X 0 ω a * ecX xO X 0 ω b) P := fun a b =>
    (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  have e9 := eq_4_6_9 (D := ecD (gmA C A) (0 : Matrix k Empty ℝ)) hxx hdet.2 hdet.1
  have hinj := (loewner_rank_eq_card_iff_injective _).1 h4
  have hpd := hS.inv.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
  have e9' : (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).transpose *
      (kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X)))⁻¹ * ccSigmaXZ (kk := fun _ => k) P
        (fun _ => ecX xO X) (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) =
      ∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h') := e9
  rw [e9'] at hpd
  rw [← (exercise_5_2_e_avar h.x_sq A C (Cᵀ * σ * C)).1]
  exact hpd.submatrix Sum.inl_injective

/-- Hayashi, (14) (p. 354): `Ψ̂ = (1/n)Σᵢ(ŷᵢ − F̂ᵢβ̂_FE)(ŷᵢ − F̂ᵢβ̂_FE)'`. -/
noncomputable def gmPsiHat (C : Matrix ι κ ℝ) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) : Matrix κ κ ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    vecMulVec (Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp)
      (Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp)

omit mΩ [Fintype κ] [DecidableEq κ] [DecidableEq k] [MeasurableSpace O] in
/-- `Ψ̂ = C'V̂C` with `V̂` the fixed-effects residual matrix (5.2.9). -/
theorem gm_PsiHat_eq {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) :
    gmPsiHat C yO xO A X n ω = Cᵀ * feVhat (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω * C := by
  have hr : ∀ i, Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp =
      Cᵀ *ᵥ feResid (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω))
        n i ω := fun i => by
    rw [feResid, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ecFt,
      ← Matrix.mul_assoc, gm_CtQ h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hvv : ∀ v : ι → ℝ, vecMulVec (Cᵀ *ᵥ v) (Cᵀ *ᵥ v) = Cᵀ * vecMulVec v v * C := fun v => by
    ext j h'
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  simp only [gmPsiHat, hr, hvv, feVhat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]

omit [DecidableEq q] in
omit [DecidableEq κ] in
omit [Fintype κ] in
/-- Hayashi, **Analytical Exercise 2(f)** (p. 354): `Ψ̂` of (14) is consistent for
`Ψ = E(η̂ᵢη̂ᵢ') = C'ΣC`. -/
theorem exercise_5_2_f [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} [Finite κ] (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    PlimMat P (gmPsiHat C yO xO A X) (Cᵀ * σ * C) := by
  have := Fintype.ofFinite κ
  have hfm := prop_feModel_of_ecModel h hfe
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable hfm
  have hV := feasy_plim_Vhat hfm.iid (prop_measurable_Ft hfm.meas_x A)
    (prop_measurable_Et hfm.meas_y hfm.meas_x hfm.meas_α A B β γ) hFF hFe hee (eq_5_2_10 hfm)
    (prop_feA_det hfm) β
  have hyt : (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) =
      fun i ω => withinQ ι *ᵥ yO (X i ω) := by
    funext i ω; exact (prop_Qy yO xO αO A B β γ (X i ω)).symm
  rw [hyt, (eq_5_2_11 hfm h.homo).1] at hV
  have hc := cmt_plimMat_comp hV (g := fun V => Cᵀ * V * C)
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt
  have hQC : withinQ ι * C = C := by
    have := congrArg Matrix.transpose (gm_CtQ h1)
    rwa [Matrix.transpose_mul, within_Q_transpose, Matrix.transpose_transpose] at this
  have e : Cᵀ * (withinQ ι * σ * withinQ ι) * C = Cᵀ * σ * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      gm_CtQ h1, Matrix.mul_assoc]
  rw [e] at hc
  refine fun j h' => (hc j h').congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun _ => rfl)
  simp only [gm_PsiHat_eq h1]

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(g)** (p. 354): Sargan's statistic for the efficient GMM
estimator of the transformed system, `J = n·gₙ(β̂)'Ŝ⁻¹gₙ(β̂)` with `Ŝ = Ψ̂ ⊗ S_xx` and
`gₙ(β̂) = s_xy − S_xzβ̂`, is asymptotically `χ²(K(M − 1) − #β)` (Proposition 4.7(c)). -/
theorem exercise_5_2_g [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P]
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : κ, k) - Fintype.card (p ⊕ Empty)))]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (hKL : Fintype.card (p ⊕ Empty) < Fintype.card (Σ _ : κ, k))
    {Sh : ℕ → Ω → Matrix κ κ ℝ} (hSh : PlimMat P Sh (Cᵀ * σ * C))
    (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (lgmmJ (ccSxz (kk := fun _ => k) (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X))
      (fun n ω => kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (fun n ω => kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (meSxy (kk := fun _ => k) (ecY (gmY C yO) X) (fun _ => ecX xO X))) atTop id
      (fun _ => P) (chiSq (Fintype.card (Σ _ : κ, k) - Fintype.card (p ⊕ Empty))) := by
  obtain ⟨hm1, h4, h5, h7⟩ := review_5_1_1 (exercise_5_2_c h hfe hC h1 hcard)
  exact prop_4_7_c hKL hm1 h4 h5 h7 hSh hShm

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review questions of §§5.1–5.2

Hayashi, *Econometrics* (2000), Review Questions 5.1.1–5.1.3 (p. 329) and 5.2.1–5.2.6
(pp. 336–337), and the reparameterisation (5.1.13)–(5.1.14) of Example 5.2 (p. 328).

Proved:
* **5.1.1**: the conditions of Proposition 4.7 hold (`review_5_1_1`, in `ErrorComponents`); the
  identification condition (5.1.4) is equivalent to the stacked selection matrix `H` having full
  column rank once `E(xᵢxᵢ')` is nonsingular (`review_5_1_1_ident`). Correction: it is not
  implied by the nonsingularity of `E(xᵢxᵢ')` alone — a regressor that appears both in `fᵢₘ` and
  in `bᵢ` makes `H` rank deficient (`review_5_1_1_counter`);
* **(5.1.13)–(5.1.14)** and **5.1.2**: two reparameterisations of the equation-specific
  intercepts reproduce the same regression functions (`eq_5_1_14`, `review_5_1_2`);
* **5.1.3**: with all three intercept dummies in `Fᵢ` the dummies sum to `1_M`, `QFᵢ` loses rank
  and (5.1.15) fails (`review_5_1_3`, `review_5_1_3_dummies`);
* **5.2.1**: the fixed-effects results need no orthogonality between `αᵢ` and `ηᵢ`
  (`review_5_2_1`);
* **5.2.2**: OLS on the pooled sample with one transformed equation dropped is not the
  fixed-effects estimator (`review_5_2_2`);
* **5.2.3**: the contemporaneous orthogonality `E(fᵢₘηᵢₘ) = 0` alone does not give consistency
  (the dynamic model of Analytical Exercise 4) (`review_5_2_3`);
* **5.2.4**: `E(η̃ᵢη̃ᵢ') = QΣQ` is singular (`review_5_2_4`);
* **5.2.5**: the conditions for consistent estimation of `E(η̃ᵢη̃ᵢ')` hold (`review_5_2_5`);
* **5.2.6**: without (5.1.8a) the random-effects (GLS) estimator converges to
  `δ + E(Zᵢ'Σ⁻¹Zᵢ)⁻¹E(Zᵢ'Σ⁻¹εᵢ)` (`review_5_2_6_a`); (5.1.8a) is sufficient for
  `E(Zᵢ'Σ⁻¹εᵢ) = 0` (`review_5_2_6_b`) but not necessary (`review_5_2_6_c`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-! ### Review Question 5.1.1 -/

omit [DecidableEq p] [DecidableEq q] [MeasurableSpace O] in
omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, **Review Question 5.1.1** (p. 329), identification: with `E(xᵢxᵢ')` nonsingular,
(5.1.4) holds if and only if the stacked `H = (D₁', …, D_M')'`, `Dₘ = [Aₘ ⋮ B]`, has full column
rank (`Σ_xz = (I_M ⊗ E(xᵢxᵢ'))H`, (5.A.14)). -/
theorem review_5_1_1_ident [Finite ι] {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (hxx : (sigmaXX P (ecX xO X)).det ≠ 0)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) :
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) ↔
      (ecH A B).rank = Fintype.card (p ⊕ q) := by
  have := Fintype.ofFinite ι
  classical
  rw [Assumption44', haus_Sxz_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _
    (idn_kron_one_det hxx)]

/-- Correction to Review Question 5.1.1: the nonsingularity of `E(xᵢxᵢ')` does not by itself
give (5.1.4). With one regressor `xᵢ` that is both the time-varying `fᵢₘ = xᵢ` and the common
`bᵢ = xᵢ`, the two columns of `H` coincide and `H` has rank `1 < 2`. -/
theorem review_5_1_1_counter :
    (ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank ≠
      Fintype.card (Fin 1 ⊕ Fin 1) := by
  rw [Ne, loewner_rank_eq_card_iff_injective]
  intro hinj
  have h0 : ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim (fun _ => 1) (fun _ => -1) =
      ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0 := by
    ext r
    simp [ecH, ecAst, ecBst, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have := congrFun (hinj h0) (Sum.inl 0)
  simp at this

/-! ### (5.1.13)–(5.1.14) and Review Questions 5.1.2–5.1.3 -/

/-- Hayashi, **(5.1.13)–(5.1.14)**, p. 328: in Example 5.2 (`yᵢₘ = φₘ + βSᵢₘ + γIQᵢ + …`), the
reparameterisation `Fᵢ = [[1, 0, S69], [0, 1, S80], [0, 0, S82]]`, `bᵢ = (1, IQᵢ)'`,
`β = (φ₁ − φ₃, φ₂ − φ₃, β)'`, `γ = (φ₃, γ)'` reproduces the regression functions. -/
theorem eq_5_1_14 (S69 S80 S82 IQ φ₁ φ₂ φ₃ β γ : ℝ) :
    !![1, 0, S69; 0, 1, S80; 0, 0, S82] *ᵥ ![φ₁ - φ₃, φ₂ - φ₃, β] +
        (fun _ => ![1, IQ] ⬝ᵥ ![φ₃, γ]) =
      ![φ₁ + β * S69 + γ * IQ, φ₂ + β * S80 + γ * IQ, φ₃ + β * S82 + γ * IQ] := by
  ext m
  fin_cases m <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-- Hayashi, **Review Question 5.1.2** (p. 329): with `Fᵢ = [[0, 0, S69], [1, 0, S80],
[0, 1, S82]]`, take `bᵢ = (1, IQᵢ)'` and `δ = (β', γ')'` with `β = (φ₂ − φ₁, φ₃ − φ₁, β)'`,
`γ = (φ₁, γ)'`. -/
theorem review_5_1_2 (S69 S80 S82 IQ φ₁ φ₂ φ₃ β γ : ℝ) :
    !![0, 0, S69; 1, 0, S80; 0, 1, S82] *ᵥ ![φ₂ - φ₁, φ₃ - φ₁, β] +
        (fun _ => ![1, IQ] ⬝ᵥ ![φ₁, γ]) =
      ![φ₁ + β * S69 + γ * IQ, φ₂ + β * S80 + γ * IQ, φ₃ + β * S82 + γ * IQ] := by
  ext m
  fin_cases m <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-- Hayashi, **Review Question 5.1.3** (p. 329), algebra: without reparameterisation,
`Fᵢ = [I₃ ⋮ Sᵢ]`; the three dummy columns sum to `1₃`, so `QFᵢ(1, 1, 1, 0)' = Q1₃ = 0`. -/
theorem review_5_1_3_dummies (S69 S80 S82 : ℝ) :
    (withinQ (Fin 3) * !![1, 0, 0, S69; 0, 1, 0, S80; 0, 0, 1, S82]) *ᵥ ![1, 1, 1, 0] = 0 := by
  rw [← Matrix.mulVec_mulVec]
  have e : !![(1 : ℝ), 0, 0, S69; 0, 1, 0, S80; 0, 0, 1, S82] *ᵥ ![1, 1, 1, 0] =
      fun _ => 1 := by
    ext m
    fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [e, within_Q_mulVec_one]

omit [DecidableEq k] [DecidableEq p] [MeasurableSpace O] in
/-- Hayashi, **Review Question 5.1.3** (p. 329): if some nonzero combination `Fᵢv` of the columns
of `Fᵢ` is constant across `m` (e.g. the three intercept dummies of Example 5.2), then
`E(QFᵢ ⊗ xᵢ)v = 0` and (5.1.15) is not satisfied. -/
theorem review_5_1_3 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) {v : p → ℝ} (hv : v ≠ 0)
    (c : O → ℝ) (hF : ∀ o, ecF A (xO o) *ᵥ v = fun _ => c o) : ¬ FEIdent P xO X A := by
  rw [FEIdent, loewner_rank_eq_card_iff_injective]
  intro hinj
  refine hv (hinj ?_)
  rw [Matrix.mulVec_zero]
  ext ⟨m, j⟩
  have hi : ∀ a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * xO (X 0 ω) j) P := fun a =>
    (prop_memLp_Ft hx A m a).integrable_mul (lln_memLp_two_coord hx j)
  have e : (ecQFx P xO X A *ᵥ v) ⟨m, j⟩ =
      ∫ ω, (ecFt A (xO (X 0 ω)) *ᵥ v) m * xO (X 0 ω) j ∂P := by
    have hi' : ∀ a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * v a * xO (X 0 ω) j) P :=
      fun a => ((hi a).mul_const (v a)).congr (ae_of_all _ fun ω => by simp only; ring)
    simp only [Matrix.mulVec, dotProduct, ecQFx, Matrix.of_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun a _ => hi' a]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)
  have hz : ∀ ω, (ecFt A (xO (X 0 ω)) *ᵥ v) m = 0 := fun ω => by
    rw [ecFt, ← Matrix.mulVec_mulVec, hF]
    have := within_Q_mulVec_one (ι := ι)
    have h2 : (fun _ : ι => c (X 0 ω)) = c (X 0 ω) • fun _ => (1 : ℝ) := by
      funext; simp
    rw [h2, Matrix.mulVec_smul, this, smul_zero]
    rfl
  rw [e]
  simp [hz]

/-! ### Review Questions 5.2.1–5.2.6 -/

omit [DecidableEq q] in
/-- Hayashi, **Review Question 5.2.1** (p. 336): no orthogonality between `αᵢ` and `ηᵢ` is
needed. The hypotheses of Proposition 5.3 (`FEModel`) restrict `αᵢ` only through
`E(αᵢ²) < ∞`; under them the fixed-effects estimator is consistent (`prop_5_3_a`). -/
theorem review_5_2_1 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) :=
  (prop_5_3_a h).1

/-- Hayashi, **Review Question 5.2.2** (p. 336): dropping one transformed equation changes the
estimator. With `M = 3`, one group, `Fᵢ = (1, 0, 0)'` and `yᵢ = (0, 1, 0)'`, the fixed-effects
estimate is `−1/2` while OLS on the first two transformed equations gives `−4/5`. -/
theorem review_5_2_2 :
    let Ft := withinQ (Fin 3) *ᵥ ![(1 : ℝ), 0, 0]
    let yt := withinQ (Fin 3) *ᵥ ![(0 : ℝ), 1, 0]
    (∑ m, Ft m * yt m) / (∑ m, Ft m ^ 2) = -1 / 2 ∧
      (Ft 0 * yt 0 + Ft 1 * yt 1) / (Ft 0 ^ 2 + Ft 1 ^ 2) = -4 / 5 := by
  simp only [Matrix.mulVec, dotProduct, within_Q_apply, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Hayashi, **Review Question 5.2.3** (p. 337): (5.2.6) for `m = h` only does not give
consistency. In the dynamic model of Analytical Exercise 4 (`fᵢₘ = yᵢ,ₘ₋₁`), the contemporaneous
orthogonality `E(fᵢₘηᵢₘ) = E(yᵢ,ₘ₋₁ηᵢₘ) = 0` holds for every `m ≥ 1` (`exercise_5_4_b`), yet the
fixed-effects estimator is inconsistent (`exercise_5_4_d`). -/
theorem review_5_2_3 {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m : ℕ) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (m + 1) ω ∂P = 0 :=
  exercise_5_4_b hY0 hα hη hαη hy0η hηη (Nat.lt_succ_self m)

/-- Hayashi, **Review Question 5.2.4** (p. 337): `E(η̃ᵢη̃ᵢ') = QΣQ` is singular, since `Q1_M = 0`.
(Nevertheless `E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ]` and `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` are nonsingular: `exercise_5_5_b`,
`exercise_5_7_b`.) -/
theorem review_5_2_4 [Nonempty ι] (σ : Matrix ι ι ℝ) :
    (withinQ ι * σ * withinQ ι).det = 0 := by
  have hQ : (withinQ ι).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary ι),
      within_Q_mulVec_one⟩
  rw [Matrix.det_mul, Matrix.det_mul, hQ, mul_zero]

omit [DecidableEq q] in
/-- Hayashi, **Review Question 5.2.5** (p. 337): in the error-components model the moments
`E(f̃ᵢₘₐf̃ᵢₕᵦ)` are finite (`f̃ᵢₘ` is a linear transformation of `xᵢ`), and (5.2.9) is consistent
for `E(η̃ᵢη̃ᵢ')`. -/
theorem review_5_2_5 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    (∀ m a h' b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h' b) P) ∧
    PlimMat P (feVhat (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      (feV P (ecEt yO xO αO A B β γ) X) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  refine ⟨hFF, ?_⟩
  have hV := feasy_plim_Vhat h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β
  have hyt : (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) =
      fun i ω => withinQ ι *ᵥ yO (X i ω) := by
    funext i ω; exact (prop_Qy yO xO αO A B β γ (X i ω)).symm
  rwa [hyt] at hV

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.2.6** (p. 337), the hint: with `Σ` known (`Σ⁻¹ = L'L`), the
random-effects estimator is the GLS estimator `(ΣZᵢ'Σ⁻¹Zᵢ)⁻¹ΣZᵢ'Σ⁻¹yᵢ`, the least-squares
estimator on `(LZᵢ, Lyᵢ)`; without (5.1.8a),
`plim δ̂_RE − δ = E(Zᵢ'Σ⁻¹Zᵢ)⁻¹E(Zᵢ'Σ⁻¹εᵢ)`. -/
theorem review_5_2_6_a {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO) (L : Matrix ι ι ℝ)
    (hZZ : ∀ m a b, Integrable (fun ω => (L * ZO (X 0 ω)) m a * (L * ZO (X 0 ω)) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => (L * ZO (X 0 ω)) m a * (L *ᵥ eO (X 0 ω)) m) P)
    (hA : (feA P (fun o => L * ZO o) X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => L * ZO (X i ω))
      (fun i ω => L *ᵥ (ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)))) atTop
      (fun _ => δ + mulVecE (feA P (fun o => L * ZO o) X)⁻¹
        (∫ ω, feFv (L * ZO (X 0 ω)) (L *ᵥ eO (X 0 ω)) ∂P)) ∧
    (∀ o, (L * ZO o)ᵀ * (L * ZO o) = (ZO o)ᵀ * (Lᵀ * L) * ZO o) ∧
    (∀ o, feFv (L * ZO o) (L *ᵥ eO o) = WithLp.toLp 2 ((ZO o)ᵀ *ᵥ ((Lᵀ * L) *ᵥ eO o))) := by
  have hm : Measurable fun o => L * ZO o :=
    Measurable.of_eval_matrix _ fun m a => by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul hZ.eval_matrix
  have hem : Measurable fun o => L *ᵥ eO o := feasy_measurable_mulVec measurable_const he
  refine ⟨?_, fun o => ?_, fun o => ?_⟩
  · have hyt : (fun i ω => L *ᵥ (ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω))) =
        fun i ω => (L * ZO (X i ω)) *ᵥ δ.ofLp + L *ᵥ eO (X i ω) := by
      funext i ω; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [hyt]
    exact nickell_plim_bias hX hm hem hZZ hZe hA δ
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [feFv, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): with no common regressors (`zᵢₘ = fᵢₘ = Aₘ'xᵢ`),
(5.1.8a) `E(xᵢαᵢ) = 0` and (5.1.8b) `E(xᵢηᵢₕ) = 0` make `E(Zᵢ'Wεᵢ) = 0` for every `W`, in
particular for `W = Σ⁻¹`: (5.1.8a) is sufficient. -/
theorem review_5_2_6_b {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    {α : Ω → ℝ} (hα : MemLp α 2 P) {η : Ω → ι → ℝ} (hη : ∀ m, MemLp (fun ω => η ω m) 2 P)
    (h8a : ∀ j, ∫ ω, x ω j * α ω ∂P = 0) (h8b : ∀ h j, ∫ ω, x ω j * η ω h ∂P = 0)
    (A : ι → Matrix k p ℝ) (W : Matrix ι ι ℝ) (a : p) :
    ∫ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a ∂P = 0 := by
  have hxj : ∀ j, MemLp (fun ω => x ω j) 2 P := lln_memLp_two_coord hx
  have hi : ∀ m h j, Integrable (fun ω => A m j a * W m h * (x ω j * (α ω + η ω h))) P :=
    fun m h j => ((((hxj j).integrable_mul hα).add ((hxj j).integrable_mul (hη h))).const_mul
      (A m j a * W m h)).congr (ae_of_all _ fun ω => by
        simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have e : ∀ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a =
      ∑ m, ∑ j, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) := fun ω => by
    simp only [ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun h _ => ?_
  have h0 : ∫ ω, x ω j * (α ω + η ω h) ∂P = 0 := by
    simp only [mul_add]
    rw [integral_add (f := fun ω => x ω j * α ω) (g := fun ω => x ω j * η ω h)
      ((hxj j).integrable_mul hα) ((hxj j).integrable_mul (hη h)), h8a, h8b, add_zero]
  rw [integral_const_mul, h0, mul_zero]

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): (5.1.8a) is not necessary. Under (5.1.8b),
`E(Zᵢ'Wεᵢ) = Σₘ (W1_M)ₘE(zᵢₘαᵢ)` depends on the `E(zᵢₘαᵢ)` only through one linear
combination; with `M ≥ 2` there are `cₘ = E(zᵢₘₐαᵢ)` not all zero with `Σₘ(W1_M)ₘcₘ = 0`. So
the Hausman test is a test of `E(Zᵢ'Σ⁻¹εᵢ) = 0`, not of (5.1.8a). -/
theorem review_5_2_6_c (hM : 2 ≤ Fintype.card ι) (W : Matrix ι ι ℝ) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ ∑ m, (W *ᵥ fun _ => (1 : ℝ)) m * c m = 0 := by
  classical
  set w : ι → ℝ := W *ᵥ fun _ => (1 : ℝ)
  obtain ⟨m₀, m₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  by_cases hw : w m₁ = 0
  · refine ⟨Pi.single m₁ 1, fun h => by simpa using congrFun h m₁, ?_⟩
    simp [Pi.single_apply, hw]
  · refine ⟨Pi.single m₀ (w m₁) - Pi.single m₁ (w m₀), fun h => hw ?_, ?_⟩
    · have := congrFun h m₀
      simpa [Pi.single_apply, hne] using this
    · simp only [Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): under (5.1.8b),
`E(Zᵢ'Wεᵢ)ₐ = Σₘ (W1_M)ₘE(zᵢₘₐαᵢ)` (`εᵢ = 1_Mαᵢ + ηᵢ`). -/
theorem review_5_2_6_d {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    {α : Ω → ℝ} (hα : MemLp α 2 P) {η : Ω → ι → ℝ} (hη : ∀ m, MemLp (fun ω => η ω m) 2 P)
    (h8b : ∀ h j, ∫ ω, x ω j * η ω h ∂P = 0) (A : ι → Matrix k p ℝ) (W : Matrix ι ι ℝ)
    (a : p) :
    ∫ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a ∂P =
      ∑ m, (W *ᵥ fun _ => (1 : ℝ)) m * ∫ ω, ecF A (x ω) m a * α ω ∂P := by
  have hxj : ∀ j, MemLp (fun ω => x ω j) 2 P := lln_memLp_two_coord hx
  have hi : ∀ m h j, Integrable (fun ω => A m j a * W m h * (x ω j * (α ω + η ω h))) P :=
    fun m h j => ((((hxj j).integrable_mul hα).add ((hxj j).integrable_mul (hη h))).const_mul
      (A m j a * W m h)).congr (ae_of_all _ fun ω => by
        simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have e : ∀ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a =
      ∑ m, ∑ j, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) := fun ω => by
    simp only [ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
  have hfa : ∀ m, ∫ ω, ecF A (x ω) m a * α ω ∂P = ∑ j, A m j a * ∫ ω, x ω j * α ω ∂P :=
    fun m => by
      simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => ((hxj j).integrable_mul hα).const_mul (A m j a) |>.congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [e, hfa]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hi m h j]
  have hh : ∀ j, ∫ ω, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) ∂P =
      (∑ h, W m h) * (A m j a * ∫ ω, x ω j * α ω ∂P) := fun j => by
    rw [integral_finsetSum _ fun h _ => hi m h j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h0 : ∫ ω, x ω j * (α ω + η ω h) ∂P = ∫ ω, x ω j * α ω ∂P := by
      simp only [mul_add]
      rw [integral_add (f := fun ω => x ω j * α ω) (g := fun ω => x ω j * η ω h)
        ((hxj j).integrable_mul hα) ((hxj j).integrable_mul (hη h)), h8b, add_zero]
    rw [integral_const_mul, h0]
    ring
  simp only [hh, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Panels satisfying the assumptions

Non-vacuity of the hypothesis bundles of this library. The sample space is Chapter 3's
`(ℝ³)^ℕ` with i.i.d. coordinates `(εᵢ, ξᵢ, ζᵢ)` of three independent `N(0, 1)` variables
(`Hayashi.SingleEquationGMM.ginstP`), and observation `Xᵢ = (εᵢ, ξᵢ, ζᵢ)`.

* **A two-period error-components panel** (`pinst_ecModel`): `yᵢ = (εᵢ, ζᵢ)'`, `αᵢ = 0`,
  `β = 0`, `γ = 0`, and `xᵢ` with coordinates `cⱼξᵢ + dⱼ`; for any `Aₘ`, `B` satisfying (5.1.4) and
  `E(xᵢxᵢ')` nonsingular, all the assumptions of the error-components model hold with `Σ = I₂`.
* **The arranged panel** (`pinst_arranged`): `xᵢ = (fᵢ₁, fᵢ₂) = (ξᵢ, 1)` arranged as in
  (5.A.12), satisfying the error-components model and (5.1.15); hence the hypotheses of
  Propositions 5.1, 5.2 (arranged) and 5.3 (`pinst_feModel`), and, read as a panel with
  `dᵢ = 1₂`, of Proposition 5.4 (`pinst_unbModel`, via `unb_of_feModel`).
* **The counterexample to Appendix 5.A (i)** (`haus_counterexample`): with `fᵢ = (ξᵢ, −ξᵢ)'`,
  `xᵢ = (ξᵢ, 1)` and `Σ = I₂`, the panel satisfies the error-components model and (5.1.15), yet
  `Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D = 0`, so the positive-definiteness hypothesis of
  `prop_5_2` fails: Proposition 5.2's "Avar(q̂) nonsingular" is false in general.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

/-! ### Proposition 5.4 from Proposition 5.3: balanced panels -/

/-- A balanced panel (`dᵢ = 1_M`) satisfying the hypotheses of Proposition 5.3 satisfies those of
Proposition 5.4, with `cᵢ = bᵢ'γ + αᵢ`. -/
theorem unb_of_feModel {Ω ι k p q O : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q]
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    UnbModel P X (fun _ => fun _ => 1) (fun o => ecF A (xO o))
      (fun o m => ecEta yO xO αO A B β γ o m)
      (fun o => (Bᵀ *ᵥ (xO o).ofLp) ⬝ᵥ γ.ofLp + αO o) yO β := by
  have hQ : annihD (fun _ : ι => (1 : ℝ)) = withinQ ι := unb_annihD_one
  refine ⟨h.iid, measurable_const, ?_, ?_, fun _ _ => Or.inr rfl, fun _ _ _ h1 => ?_,
    fun _ _ h1 => ?_, fun o => ?_, prop_memLp_F h.x_sq A, prop_memLp_eta h.α_sq h.eps_sq,
    fun m h' a => ?_, ?_, ?_⟩
  · exact Measurable.of_eval_matrix _ fun m a => by
      simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((covstat_measurable_coord j).comp h.meas_x)
  · refine measurable_pi_iff.2 fun m => ?_
    simp only [ecEta]
    exact (ec_measurable_eps h.meas_y h.meas_x A B β γ m).sub h.meas_α
  · exact absurd h1 one_ne_zero
  · exact absurd h1 one_ne_zero
  · ext m
    simp only [ecEta, ecEps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have : ((A m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp = (ecF A (xO o) *ᵥ β.ofLp) m := rfl
    rw [this]
    ring
  · have hc : MeasurableSpace.comap (fun ω => (fun _ : ι => (1 : ℝ))) inferInstance =
        (⊥ : MeasurableSpace Ω) := MeasurableSpace.comap_const _
    simp only [hc]
    rw [condExp_bot']
    have := h.orth m h' a
    simp only [this, smul_zero]
    rfl
  · simp only [hQ]
    have := prop_memLp_Fv h
    simp only [ecFt, ecEt] at this
    convert this using 2 with ω
    simp only [feFv, (fe_Q_gram _ _).2]
  · simp only [hQ]
    exact prop_feA_det h

/-! ### The two-period panel -/

/-- The observation `Xᵢ = (εᵢ, ξᵢ, ζᵢ)` of the `i`-th group. -/
def pinstS : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun t ω => ω t

/-- `yᵢ = (εᵢ, ζᵢ)'`. -/
def pinstY : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.1, o.2.2]

/-- `xᵢ` with coordinates `cⱼξᵢ + dⱼ`. -/
noncomputable def pinstX {k : Type*} (c d : k → ℝ) : ℝ × ℝ × ℝ → EuclideanSpace ℝ k :=
  fun o => WithLp.toLp 2 fun j => c j * o.2.1 + d j

/-- With `α = 0`, `β = 0`, `γ = 0`, the error is `yᵢ`. -/
theorem pinst_eps {k p q : Type*} [Fintype k] [Fintype p] [Fintype q] (c d : k → ℝ)
    (A : Fin 2 → Matrix k p ℝ) (B : Matrix k q ℝ) (o : ℝ × ℝ × ℝ) (m : Fin 2) :
    ecEps pinstY (pinstX c d) A B 0 0 o m = pinstY o m := by
  simp [ecEps]

/-- `yᵢₘxᵢⱼ` as monomials in `(εᵢ, ξᵢ, ζᵢ)`. -/
theorem pinst_yx {k : Type*} (c d : k → ℝ) (t : ℕ) (m : Fin 2) (j : k) :
    (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω t) m * pinstX c d (ω t) j) = fun ω =>
      c j * ginstMono (if m = 0 then 1 else 0) 1 (if m = 0 then 0 else 1) t ω +
        d j * ginstMono (if m = 0 then 1 else 0) 0 (if m = 0 then 0 else 1) t ω := by
  funext ω
  fin_cases m <;> simp [pinstY, pinstX, ginstMono] <;> ring

/-- `E(xᵢⱼxᵢₗ) = cⱼcₗ + dⱼdₗ`. -/
theorem pinst_sxx {k : Type*} (c d : k → ℝ) :
    sigmaXX ginstP (ecX (pinstX c d) pinstS) = Matrix.of fun j l => c j * c l + d j * d l := by
  ext j l
  have e : (fun ω => ecX (pinstX c d) pinstS 0 ω j * ecX (pinstX c d) pinstS 0 ω l) =
      fun ω => c j * c l * ginstMono 0 2 0 0 ω + ((c j * d l + d j * c l) * ginstMono 0 1 0 0 ω +
        d j * d l * ginstMono 0 0 0 0 ω) := by
    funext ω
    simp [ecX, pinstX, pinstS, ginstMono]
    ring
  simp only [sigmaXX, Matrix.of_apply]
  rw [e, integral_add (f := fun ω => c j * c l * ginstMono 0 2 0 0 ω)
    (g := fun ω => (c j * d l + d j * c l) * ginstMono 0 1 0 0 ω +
      d j * d l * ginstMono 0 0 0 0 ω) ((ginst_int_mono _ _ _ _).const_mul _)
    (((ginst_int_mono _ _ _ _).const_mul _).add ((ginst_int_mono _ _ _ _).const_mul _)),
    integral_add (f := fun ω => (c j * d l + d j * c l) * ginstMono 0 1 0 0 ω)
    (g := fun ω => d j * d l * ginstMono 0 0 0 0 ω) ((ginst_int_mono _ _ _ _).const_mul _)
    ((ginst_int_mono _ _ _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, ginst_E, ginst_E, ginst_E]
  simp [ginst_m2]

/-- `σ(xᵢ, xᵢ) ⊆ σ(ξᵢ)`. -/
theorem pinst_sigma_le {k : Type*} (c d : k → ℝ) (t : ℕ) :
    MeasurableSpace.comap (fun ω => (ecX (pinstX c d) pinstS t ω,
      ecX (pinstX c d) pinstS t ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1) inferInstance := by
  set φ : ℝ → EuclideanSpace ℝ k × EuclideanSpace ℝ k :=
    fun r => (WithLp.toLp 2 fun j => c j * r + d j, WithLp.toLp 2 fun j => c j * r + d j)
  have hφ : Measurable φ := by
    have h1 : Measurable fun r : ℝ => (WithLp.toLp 2 fun j => c j * r + d j :
        EuclideanSpace ℝ k) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => by fun_prop)
    exact h1.prodMk h1
  have e : (fun ω => (ecX (pinstX c d) pinstS t ω, ecX (pinstX c d) pinstS t ω)) =
      φ ∘ fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.1 := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- `xᵢ` is square integrable. -/
theorem pinst_x_sq {k : Type*} [Fintype k] (c d : k → ℝ) :
    MemLp (fun ω => pinstX c d (pinstS 0 ω)) 2 ginstP := by
  refine memLp_piLp_iff.2 fun j => ?_
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => pinstX c d (pinstS 0 ω) j) =
      fun ω => c j * ginstMono 0 1 0 0 ω + d j * ginstMono 0 0 0 0 ω := by
    funext ω; simp [pinstX, pinstS, ginstMono]
  rw [e]
  exact ((ginst_memLp_mono 0 1 0 0).const_mul _).add ((ginst_memLp_mono 0 0 0 0).const_mul _)

/-- The two-period panel `yᵢ = (εᵢ, ζᵢ)'`, `xᵢⱼ = cⱼξᵢ + dⱼ`, `αᵢ = 0`, `β = 0`, `γ = 0` satisfies
the error-components model with `Σ = I₂`, whenever (5.1.4) holds and `E(xᵢxᵢ')` is
nonsingular. -/
theorem pinst_ecModel {k p q : Type*} [Fintype k] [DecidableEq k] [Nonempty k] [Fintype p]
    [Fintype q] (c d : k → ℝ) (A : Fin 2 → Matrix k p ℝ)
    (B : Matrix k q ℝ)
    (hid : Assumption44' (kk := fun _ => k) ginstP (fun _ => ecX (pinstX c d) pinstS)
      (ecZ A B (pinstX c d) pinstS))
    (hxx : (sigmaXX ginstP (ecX (pinstX c d) pinstS)).det ≠ 0) :
    ECModel ginstP pinstS pinstY (pinstX c d) (fun _ => 0) A B 0 0 1 := by
  classical
  have := ginst_isProb
  have hmy : Measurable pinstY := by
    refine measurable_pi_iff.2 fun m => ?_
    fin_cases m
    · exact measurable_fst
    · exact measurable_snd.snd
  have hmx : Measurable (pinstX c d) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => by fun_prop)
  have hy : ∀ (m : Fin 2) t, (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω t) m) =
      ginstMono (if m = 0 then 1 else 0) 0 (if m = 0 then 0 else 1) t := by
    intro m t; funext ω; fin_cases m <;> simp [pinstY, ginstMono]
  have herr : ∀ m t ω, olsErr (ecY pinstY pinstS m) (ecZ A B (pinstX c d) pinstS m)
      (ecDelta 0 0) t ω = pinstY (ω t) m := fun m t ω => by
    rw [ec_olsErr, pinst_eps]; rfl
  have h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => p ⊕ q) ginstP (ecY pinstY pinstS)
      (ecZ A B (pinstX c d) pinstS) (fun _ => ecX (pinstX c d) pinstS)
      (fun _ => ecDelta 0 0) 1 := by
    intro m h t
    simp only [herr]
    have hσ := pinst_sigma_le c d t
    have hσ2 := hσ.trans (minst_xi_le t)
    fin_cases m <;> fin_cases h <;> refine ⟨?_, ?_⟩
    · exact (ginst_int_mono 2 0 0 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, sq])
    · have hind := (ginst_indep t).comp (φ := fun e : ℝ => e * e) (ψ := id) (by fun_prop)
        measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1)
        (X := fun ω => (ω t).2) (by fun_prop) (by fun_prop) hind hσ2
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1) = ginstMono 2 0 0 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).1 * (ω t).1 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY])
    · change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).1 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 1 0 1 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, mul_comm])
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1) =
          fun ω => (ω t).1 * (ω t).2.2 := funext fun ω => mul_comm _ _
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).1 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [e]
      refine (minst_condExp_eps_zeta t hσ2).trans (Eventually.of_forall fun _ => ?_)
      simp
    · exact (ginst_int_mono 0 0 2 t).congr
        (Eventually.of_forall fun ω => by simp [ginstMono, pinstY, sq])
    · have hind := (minst_indep_xi_zeta t).symm.comp (φ := fun e : ℝ => e * e) (ψ := id)
        (by fun_prop) measurable_id
      have hc := minst_condExp_const (f := fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2)
        (X := fun ω => (ω t).2.1) (by fun_prop) (by fun_prop) hind hσ
      have e2 : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2) = ginstMono 0 0 2 t := by
        funext ω; simp [ginstMono, sq]
      have hv : ∫ ω, (ω t).2.2 * (ω t).2.2 ∂ginstP = 1 := by
        rw [e2, ginst_E, ginst_m2]; simp
      change ginstP[fun ω : ℕ → ℝ × ℝ × ℝ => (ω t).2.2 * (ω t).2.2 | _] =ᵐ[ginstP]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq, ← hv]
      exact hc
  have hg2 : MemLp (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY pinstY pinstS)
      (ecZ A B (pinstX c d) pinstS) (fun _ => ecX (pinstX c d) pinstS)
      (fun _ => ecDelta 0 0) 0) 2 ginstP := by
    refine memLp_piLp_iff.2 fun r => ?_
    simp only [ec_meG_apply, pinst_eps]
    change MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) r.1 * pinstX c d (ω 0) r.2) 2 ginstP
    rw [pinst_yx]
    exact ((ginst_memLp_mono _ _ _ _).const_mul _).add ((ginst_memLp_mono _ _ _ _).const_mul _)
  refine ⟨ginst_sample.1, hmy, hmx, measurable_const, pinst_x_sq c d, memLp_const 0,
    fun m => ?_, fun j => by simp, fun m j => ?_, hid, h47, hg2,
    (eq_5_1_6' (fun t => ginst_sample.1.measurable t) hmx hg2 h47).2 ⟨by simp, hxx⟩⟩
  · simp only [pinst_eps]
    change MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) m) 2 ginstP
    rw [hy]
    exact ginst_memLp_mono _ _ _ _
  · simp only [ecEta, pinst_eps, sub_zero]
    change ∫ ω : ℕ → ℝ × ℝ × ℝ, pinstX c d (ω 0) j * pinstY (ω 0) m ∂ginstP = 0
    simp only [mul_comm (pinstX c d _ j)]
    rw [show (fun ω : ℕ → ℝ × ℝ × ℝ => pinstY (ω 0) m * pinstX c d (ω 0) j) = _ from
      pinst_yx c d 0 m j]
    rw [integral_add ((ginst_int_mono _ _ _ _).const_mul _)
      ((ginst_int_mono _ _ _ _).const_mul _), integral_const_mul, integral_const_mul, ginst_E,
      ginst_E]
    fin_cases m
    · simp
    · simp

/-! ### The arranged panel: non-vacuity -/

/-- `xᵢ = (fᵢ₁, fᵢ₂)` with `fᵢ₁ = ξᵢ`: the coefficients on `ξᵢ`. -/
def pinstArrC : (Σ _ : Fin 2, Fin 1) ⊕ Empty → ℝ := fun j => if j = Sum.inl ⟨0, 0⟩ then 1 else 0

/-- `xᵢ = (fᵢ₁, fᵢ₂)` with `fᵢ₂ = 1`: the constants. -/
def pinstArrD : (Σ _ : Fin 2, Fin 1) ⊕ Empty → ℝ := fun j => if j = Sum.inl ⟨1, 0⟩ then 1 else 0

/-- `E(xᵢxᵢ') = I₂` for the arranged `xᵢ = (ξᵢ, 1)`. -/
theorem pinst_arr_sxx : sigmaXX ginstP (ecX (pinstX pinstArrC pinstArrD) pinstS) = 1 := by
  rw [pinst_sxx]
  ext j l
  rcases j with ⟨m, a⟩ | e
  · rcases l with ⟨m', a'⟩ | e'
    · fin_cases m <;> fin_cases a <;> fin_cases m' <;> fin_cases a' <;>
        simp [pinstArrC, pinstArrD]
    · exact e'.elim
  · exact e.elim

/-- Hayashi, Appendix 5.A: the arranged two-period panel `xᵢ = (fᵢ₁, fᵢ₂) = (ξᵢ, 1)`,
`yᵢ = (εᵢ, ζᵢ)'`, satisfies the error-components model and the fixed-effects identification
condition (5.1.15): the hypotheses of `prop_5_2_arranged` (with `Σ̂ = I₂`) are not vacuous. -/
theorem pinst_arranged :
    ECModel ginstP pinstS pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
      (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 1 ∧
    FEIdent ginstP (pinstX pinstArrC pinstArrD) pinstS (arrA (Fin 2) (Fin 1) Empty) := by
  have : Nonempty ((Σ _ : Fin 2, Fin 1) ⊕ Empty) := ⟨Sum.inl ⟨0, 0⟩⟩
  have hxx : (sigmaXX ginstP (ecX (pinstX pinstArrC pinstArrD) pinstS)).det ≠ 0 := by
    rw [pinst_arr_sxx, Matrix.det_one]; exact one_ne_zero
  refine ⟨pinst_ecModel _ _ _ _ ((review_5_1_1_ident (pinst_x_sq _ _) hxx _ _).2
    haus_arr_H_rank) hxx, ?_⟩
  rw [exercise_5_6_b (pinst_x_sq _ _) _ hxx]
  exact haus_arr_Aq_rank (by simp)

/-- The arranged panel satisfies the hypotheses of Propositions 5.1 and 5.3. -/
theorem pinst_feModel : FEModel ginstP pinstS pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
    (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 :=
  prop_feModel_of_ecModel pinst_arranged.1 pinst_arranged.2

/-- Read as a panel with `dᵢ = 1₂`, the arranged panel satisfies the hypotheses of
Proposition 5.4. -/
theorem pinst_unbModel : UnbModel ginstP pinstS (fun _ => fun _ => 1)
    (fun o => ecF (arrA (Fin 2) (Fin 1) Empty) (pinstX pinstArrC pinstArrD o))
    (fun o m => ecEta pinstY (pinstX pinstArrC pinstArrD) (fun _ => 0)
      (arrA (Fin 2) (Fin 1) Empty) (arrB (Fin 2) (Fin 1) Empty) 0 0 o m)
    (fun o => ((arrB (Fin 2) (Fin 1) Empty)ᵀ *ᵥ (pinstX pinstArrC pinstArrD o).ofLp) ⬝ᵥ
      (0 : EuclideanSpace ℝ Empty).ofLp + 0) pinstY 0 := by
  have := ginst_isProb
  exact unb_of_feModel pinst_feModel

/-! ### The counterexample to Appendix 5.A (i) -/

/-- `fᵢ₁ = ξᵢ`, `fᵢ₂ = −ξᵢ` read off `xᵢ = (ξᵢ, 1)`. -/
def pinstCxA : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := ![!![1; 0], !![-1; 0]]

/-- `xᵢ = (ξᵢ, 1)`: the coefficients on `ξᵢ`. -/
def pinstCxC : Fin 2 → ℝ := ![1, 0]

/-- `xᵢ = (ξᵢ, 1)`: the constants. -/
def pinstCxD : Fin 2 → ℝ := ![0, 1]

/-- `E(xᵢxᵢ') = I₂` for `xᵢ = (ξᵢ, 1)`. -/
theorem pinst_cx_sxx : sigmaXX ginstP (ecX (pinstX pinstCxC pinstCxD) pinstS) = 1 := by
  rw [pinst_sxx]
  ext j l
  fin_cases j <;> fin_cases l <;> simp [pinstCxC, pinstCxD]

/-- The counterexample panel satisfies the error-components model and (5.1.15). -/
theorem pinst_cx_model :
    ECModel ginstP pinstS pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
      (0 : Matrix (Fin 2) Empty ℝ) 0 0 1 ∧
    FEIdent ginstP (pinstX pinstCxC pinstCxD) pinstS pinstCxA := by
  have hxx : (sigmaXX ginstP (ecX (pinstX pinstCxC pinstCxD) pinstS)).det ≠ 0 := by
    rw [pinst_cx_sxx, Matrix.det_one]; exact one_ne_zero
  refine ⟨pinst_ecModel _ _ _ _ ((review_5_1_1_ident (pinst_x_sq _ _) hxx _ _).2 ?_) hxx, ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro u v huv
    funext r
    rcases r with a | e
    · fin_cases a
      have := congrFun huv ⟨0, 0⟩
      simpa [ecH, ecAst, ecBst, pinstCxA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using this
    · exact e.elim
  · rw [exercise_5_6_b (pinst_x_sq _ _) _ hxx, loewner_rank_eq_card_iff_injective]
    intro u v huv
    funext a
    fin_cases a
    have := congrFun huv ⟨0, 0⟩
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    simpa using this

/-- Hayashi, **Appendix 5.A (i)** and **Proposition 5.2**, correction (pp. 335, 348): `Avar(q̂)`
need not be nonsingular. In the counterexample panel (`fᵢ = (ξᵢ, −ξᵢ)'`, `xᵢ = (ξᵢ, 1)`,
`Σ = I₂`), which satisfies the error-components model and (5.1.15), `F̃ᵢ = Fᵢ` and the
fixed-effects and random-effects estimators are asymptotically equivalent:
`Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D = 1/2 − 1/2 = 0`, which is not positive definite. -/
theorem haus_counterexample :
    let Ft : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => ecFt pinstCxA (pinstX pinstCxC
      pinstCxD o)
    let V := (feA ginstP Ft pinstS)⁻¹ * feS ginstP Ft
          (ecEt pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
            (0 : Matrix (Fin 2) Empty ℝ) 0 0) pinstS * (feA ginstP Ft pinstS)⁻¹ -
        (hausD (Fin 1) Empty)ᵀ * ((ccSigmaXZ (kk := fun _ => Fin 2) ginstP
          (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
          (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS))ᵀ *
          (meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1 ⊕ Empty) ginstP
            (ecY pinstY pinstS)
            (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS)
            (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS) (fun _ => ecDelta 0 0))⁻¹ *
          ccSigmaXZ (kk := fun _ => Fin 2) ginstP (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
            (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS))⁻¹ *
          hausD (Fin 1) Empty
    V = 0 ∧ ¬ V.PosDef := by
  intro Ft V
  have := ginst_isProb
  obtain ⟨hec, hfe⟩ := pinst_cx_model
  have hfm := prop_feModel_of_ecModel hec hfe
  have hmx : Measurable (pinstX pinstCxC pinstCxD) := hec.meas_x
  have hA : feA ginstP Ft pinstS = (2 : ℝ) • 1 := by
    rw [idn_feA_eq hec.x_sq, pinst_cx_sxx, kronS_one, Matrix.mul_one]
    ext a b
    fin_cases a; fin_cases b
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    norm_num
  have hS : feS ginstP Ft (ecEt pinstY (pinstX pinstCxC pinstCxD) (fun _ => 0) pinstCxA
      (0 : Matrix (Fin 2) Empty ℝ) 0 0) pinstS = (2 : ℝ) • 1 := by
    rw [(eq_5_2_11 hfm hec.homo).2, Matrix.mul_one, within_Q_idem, idn_feFVF_eq hec.x_sq,
      pinst_cx_sxx]
    ext a b
    fin_cases a; fin_cases b
    rw [idn_quad_apply]
    simp [ecAq, pinstCxA, within_Q_apply, Matrix.one_apply, Fin.sum_univ_two]
    norm_num
  have hG : ccSigmaXZ (kk := fun _ => Fin 2) ginstP
      (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS)
      (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS) =
        ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ) := by
    rw [haus_Sxz_eq hec.x_sq, pinst_cx_sxx, kronS_one, Matrix.one_mul]
  have hM : meSmat (kk := fun _ => Fin 2) (ll := fun _ => Fin 1 ⊕ Empty) ginstP
      (ecY pinstY pinstS)
      (ecZ pinstCxA (0 : Matrix (Fin 2) Empty ℝ) (pinstX pinstCxC pinstCxD) pinstS)
      (fun _ => ecX (pinstX pinstCxC pinstCxD) pinstS) (fun _ => ecDelta 0 0) = 1 := by
    rw [eq_4_5_9 (xc := ecX (pinstX pinstCxC pinstCxD) pinstS)
      (fun t => hmx.comp (ginst_sample.1.measurable t)) hec.g_sq hec.homo,
      pinst_cx_sxx, kronS_one]
  have hH : (ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ))ᵀ *
      (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)⁻¹ *
      ecH pinstCxA (0 : Matrix (Fin 2) Empty ℝ) = (2 : ℝ) • 1 := by
    rw [inv_one, Matrix.mul_one]
    ext a b
    rcases a with a | e
    · rcases b with b | e'
      · fin_cases a; fin_cases b
        simp [ecH, ecAst, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, pinstCxA]
        norm_num
      · exact e'.elim
    · exact e.elim
  have hD : (hausD (Fin 1) Empty)ᵀ * hausD (Fin 1) Empty = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [hausD, Matrix.mul_apply, Fintype.sum_sum_type]
  have hinv : ∀ {n : Type} [Fintype n] [DecidableEq n], ((2 : ℝ) • (1 : Matrix n n ℝ))⁻¹ =
      (2 : ℝ)⁻¹ • 1 := fun {n} _ _ => by
    have := Matrix.inv_smul' (A := (1 : Matrix n n ℝ)) (Units.mk0 (2 : ℝ) two_ne_zero)
      (by simp)
    simpa [Units.smul_def] using this
  have hV : V = 0 := by
    simp only [V, hA, hS, hG, hM, hH, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hD]
    norm_num
  refine ⟨hV, fun hpd => ?_⟩
  have := hpd.det_pos
  rw [hV] at this
  simp at this

end Hayashi.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercise 1(c): conditional moments given the whole sample

Hayashi, *Econometrics* (2000), Problem Set for Chapter 5, Analytical Exercise 1(c),
pp. 351–352.

Under (i) `{yᵢ, Fᵢ}` i.i.d., (ii) `E(ηᵢ | Fᵢ) = 0` and (iii) `E(ηᵢηᵢ' | Fᵢ) = σ_η²I_M`, the
regressors `W = [D ⋮ F]` of the pooled LSDV regression (3) are exogenous, `E(η | W) = 0`, and
the errors are spherical, `E(ηη' | W) = σ_η²I_{Mn}` (`exercise_5_1_c_cond`). The dummy block `D`
is non-random, so conditioning on `W` is conditioning on `σ(F₁, …, Fₙ)`; the stacked `Mn`-vector
`η` is indexed by `(i, m)` (observation, then period), as in the chapter's `vStack`. Only the
independence of the observations is used. The proof is F3's conditional independence lemma
(`cei_sample_errors_vec`). With these moments, the fixed-design results `exercise_5_1_c_unbiased`,
`exercise_5_1_c_var` and `exercise_5_1_c_s2` apply conditionally on `W`.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- **Hayashi, Analytical Exercise 1(c)** (pp. 351–352): for independent observations
`Dᵢ = (yᵢ, Fᵢ)`, `Fᵢ` a function of `Dᵢ`, and errors `ηᵢₘ` functions of `Dᵢ` with
`E(ηᵢₘ | Fᵢ) = 0` and `E(ηᵢₘηᵢₕ | Fᵢ) = σ_η²` if `m = h` and `0` otherwise, the stacked error
satisfies `E(η | W) = 0` and `E(ηη' | W) = σ_η²I_{Mn}`, where `σ(W) = σ(F₁, …, Fₙ)`. -/
theorem exercise_5_1_c_cond {Ω N ι β γ : Type*} [DecidableEq N] [DecidableEq ι]
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : N → Ω → γ} {F : N → Ω → β} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D P) (hFD : ∀ i, mβ.comap (F i) ≤ mγ.comap (D i))
    {η : N → ι → Ω → ℝ} (hη : ∀ i m, StronglyMeasurable[mγ.comap (D i)] (η i m))
    (hηi : ∀ i m, Integrable (η i m) P) (hη2 : ∀ i m h, Integrable (η i m * η i h) P)
    {σ2 : ℝ} (hmean : ∀ i m, P[η i m | mβ.comap (F i)] =ᵐ[P] 0)
    (hsph : ∀ i m h, P[η i m * η i h | mβ.comap (F i)] =ᵐ[P] fun _ => if m = h then σ2 else 0) :
    (∀ c : N × ι, P[η c.1 c.2 | ⨆ i, mβ.comap (F i)] =ᵐ[P] 0) ∧
    ∀ c d : N × ι, P[η c.1 c.2 * η d.1 d.2 | ⨆ i, mβ.comap (F i)] =ᵐ[P]
      fun _ => if c = d then σ2 else 0 := by
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors_vec hD hind hFD hη hηi hη2 hmean
  refine ⟨fun c => h1 c.1 c.2, ?_⟩
  rintro ⟨i, m⟩ ⟨j, h⟩
  by_cases hij : i = j
  · subst hij
    refine ((h3 i m h).trans (hsph i m h)).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp
  · refine (h2 i j m h hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hij]

end Hayashi.PanelData

set_option linter.style.longLine false
#print axioms Hayashi.PanelData.onesCol
#print axioms Hayashi.PanelData.onesMat
#print axioms Hayashi.PanelData.withinQ
#print axioms Hayashi.PanelData.within_Q_apply
#print axioms Hayashi.PanelData.within_onesMat_mul_self
#print axioms Hayashi.PanelData.within_Q_transpose
#print axioms Hayashi.PanelData.within_Q_idem
#print axioms Hayashi.PanelData.eq_5_1_11
#print axioms Hayashi.PanelData.within_Q_mulVec_one
#print axioms Hayashi.PanelData.within_vecMul_Q_one
#print axioms Hayashi.PanelData.within_Q_mul_onesMat
#print axioms Hayashi.PanelData.within_onesMat_mul_Q
#print axioms Hayashi.PanelData.eq_5_1_10
#print axioms Hayashi.PanelData.within_onesCol_gram
#print axioms Hayashi.PanelData.within_Q_trace
#print axioms Hayashi.PanelData.within_Q_rank
#print axioms Hayashi.PanelData.within_Q_posSemidef
#print axioms Hayashi.PanelData.within_Q_ne_zero
#print axioms Hayashi.PanelData.within_Q_mulVec_eq_zero_iff
#print axioms Hayashi.PanelData.within_Q_mulVec_eq_self_iff
#print axioms Hayashi.PanelData.within_eq_zero_of_idem_trace
#print axioms Hayashi.PanelData.exercise_5_2_11
#print axioms Hayashi.PanelData.exercise_5_2_i
#print axioms Hayashi.PanelData.firstDiff
#print axioms Hayashi.PanelData.within_firstDiff_mulVec
#print axioms Hayashi.PanelData.within_firstDiff_mulVec_zero
#print axioms Hayashi.PanelData.exercise_5_2_a_diff
#print axioms Hayashi.PanelData.truncQ
#print axioms Hayashi.PanelData.within_truncQ_mulVec
#print axioms Hayashi.PanelData.exercise_5_2_a_trunc
#print axioms Hayashi.PanelData.feFv
#print axioms Hayashi.PanelData.feSFF
#print axioms Hayashi.PanelData.feSFy
#print axioms Hayashi.PanelData.feEstT
#print axioms Hayashi.PanelData.feA
#print axioms Hayashi.PanelData.feS
#print axioms Hayashi.PanelData.feasy_feFv_apply
#print axioms Hayashi.PanelData.feasy_feFv_add
#print axioms Hayashi.PanelData.feasy_sampleMean_mulVecE
#print axioms Hayashi.PanelData.feasy_sampleMean_add
#print axioms Hayashi.PanelData.feasy_sampling
#print axioms Hayashi.PanelData.eq_5_2_5_generic
#print axioms Hayashi.PanelData.feasy_decomp
#print axioms Hayashi.PanelData.feasy_mulVecE_smul
#print axioms Hayashi.PanelData.feasy_measurable_mulVec
#print axioms Hayashi.PanelData.feasy_measurable_FF
#print axioms Hayashi.PanelData.feasy_measurable_Fv
#print axioms Hayashi.PanelData.feasy_integrable_FF
#print axioms Hayashi.PanelData.feasy_integrable_Fv
#print axioms Hayashi.PanelData.feasy_plim_SFF
#print axioms Hayashi.PanelData.feasy_plim_gbar
#print axioms Hayashi.PanelData.feasy_mean_zero
#print axioms Hayashi.PanelData.feasy_consistent
#print axioms Hayashi.PanelData.feasy_measurable_SFF
#print axioms Hayashi.PanelData.feasy_measurable_est
#print axioms Hayashi.PanelData.feasy_feA_transpose
#print axioms Hayashi.PanelData.feasy_covMat_eq
#print axioms Hayashi.PanelData.feasy_normal
#print axioms Hayashi.PanelData.feW
#print axioms Hayashi.PanelData.feL
#print axioms Hayashi.PanelData.feasy_feL_mulVec
#print axioms Hayashi.PanelData.feasy_feL_zero
#print axioms Hayashi.PanelData.feasy_resid_plim
#print axioms Hayashi.PanelData.feResid
#print axioms Hayashi.PanelData.feVhat
#print axioms Hayashi.PanelData.feAvarHomo
#print axioms Hayashi.PanelData.feSrob
#print axioms Hayashi.PanelData.feAvarRob
#print axioms Hayashi.PanelData.feV
#print axioms Hayashi.PanelData.feFVF
#print axioms Hayashi.PanelData.feasy_resid_eq
#print axioms Hayashi.PanelData.feasy_coord_plim
#print axioms Hayashi.PanelData.feasy_plim_Vhat
#print axioms Hayashi.PanelData.feasy_plim_Srob
#print axioms Hayashi.PanelData.feasy_robust_avar
#print axioms Hayashi.PanelData.feasy_middle_apply
#print axioms Hayashi.PanelData.feasy_feFVF_apply
#print axioms Hayashi.PanelData.feasy_homo_avar
#print axioms Hayashi.PanelData.pStack
#print axioms Hayashi.PanelData.vStack
#print axioms Hayashi.PanelData.feCoef
#print axioms Hayashi.PanelData.feSSR
#print axioms Hayashi.PanelData.fe_pStack_mul
#print axioms Hayashi.PanelData.fe_pStack_gram
#print axioms Hayashi.PanelData.fe_pStack_mulVec
#print axioms Hayashi.PanelData.fe_Q_gram
#print axioms Hayashi.PanelData.eq_5_2_1
#print axioms Hayashi.PanelData.fe_sum_transformed
#print axioms Hayashi.PanelData.eq_5_2_4
#print axioms Hayashi.PanelData.eq_5_2_5
#print axioms Hayashi.PanelData.eq_5_2_15
#print axioms Hayashi.PanelData.fe_tvalue_overstatement
#print axioms Hayashi.PanelData.lsdvD
#print axioms Hayashi.PanelData.lsdv_gram
#print axioms Hayashi.PanelData.lsdv_gram_det
#print axioms Hayashi.PanelData.exercise_5_1_MD
#print axioms Hayashi.PanelData.lsdv_MD_stack
#print axioms Hayashi.PanelData.exercise_5_1_a
#print axioms Hayashi.PanelData.exercise_5_1_b
#print axioms Hayashi.PanelData.exercise_5_1_c_ssr
#print axioms Hayashi.PanelData.exercise_5_1_c_unbiased
#print axioms Hayashi.PanelData.exercise_5_1_c_var
#print axioms Hayashi.PanelData.exercise_5_1_c_s2
#print axioms Hayashi.PanelData.ecY
#print axioms Hayashi.PanelData.ecX
#print axioms Hayashi.PanelData.ecD
#print axioms Hayashi.PanelData.ecZ
#print axioms Hayashi.PanelData.ecDelta
#print axioms Hayashi.PanelData.ecF
#print axioms Hayashi.PanelData.ecEps
#print axioms Hayashi.PanelData.ecEta
#print axioms Hayashi.PanelData.ec_inner_z
#print axioms Hayashi.PanelData.ec_olsErr
#print axioms Hayashi.PanelData.ec_meG_apply
#print axioms Hayashi.PanelData.ECModel
#print axioms Hayashi.PanelData.ECModel.mk
#print axioms Hayashi.PanelData.ECModel.iid
#print axioms Hayashi.PanelData.ECModel.meas_y
#print axioms Hayashi.PanelData.ECModel.meas_x
#print axioms Hayashi.PanelData.ECModel.meas_α
#print axioms Hayashi.PanelData.ECModel.x_sq
#print axioms Hayashi.PanelData.ECModel.α_sq
#print axioms Hayashi.PanelData.ECModel.eps_sq
#print axioms Hayashi.PanelData.ECModel.orth_α
#print axioms Hayashi.PanelData.ECModel.orth_η
#print axioms Hayashi.PanelData.ECModel.ident
#print axioms Hayashi.PanelData.ECModel.homo
#print axioms Hayashi.PanelData.ECModel.g_sq
#print axioms Hayashi.PanelData.ECModel.S_nonsing
#print axioms Hayashi.PanelData.ec_measurable_eps
#print axioms Hayashi.PanelData.ec_orth_eps
#print axioms Hayashi.PanelData.review_5_1_1
#print axioms Hayashi.PanelData.ec_prop_4_7
#print axioms Hayashi.PanelData.eq_5_1_6'
#print axioms Hayashi.PanelData.ecAq
#print axioms Hayashi.PanelData.ecFt
#print axioms Hayashi.PanelData.ecQFx
#print axioms Hayashi.PanelData.FEIdent
#print axioms Hayashi.PanelData.idn_Ft_apply
#print axioms Hayashi.PanelData.idn_kronQ_Aq
#print axioms Hayashi.PanelData.idn_integral_bilin
#print axioms Hayashi.PanelData.idn_integral_lin
#print axioms Hayashi.PanelData.idn_kron_mul_apply
#print axioms Hayashi.PanelData.idn_quad_apply
#print axioms Hayashi.PanelData.idn_QFx_eq
#print axioms Hayashi.PanelData.idn_feFVF_eq
#print axioms Hayashi.PanelData.idn_feA_eq
#print axioms Hayashi.PanelData.ecAst
#print axioms Hayashi.PanelData.exercise_5_6_a
#print axioms Hayashi.PanelData.idn_Aq_eq
#print axioms Hayashi.PanelData.idn_kron_one_det
#print axioms Hayashi.PanelData.exercise_5_6_b
#print axioms Hayashi.PanelData.idn_moments_f
#print axioms Hayashi.PanelData.exercise_5_5_a_hint
#print axioms Hayashi.PanelData.exercise_5_5_a
#print axioms Hayashi.PanelData.exercise_5_7_a
#print axioms Hayashi.PanelData.idn_integral_quad
#print axioms Hayashi.PanelData.ecEt
#print axioms Hayashi.PanelData.ecFE
#print axioms Hayashi.PanelData.prop_Qy
#print axioms Hayashi.PanelData.prop_ecFE_eq
#print axioms Hayashi.PanelData.FEModel
#print axioms Hayashi.PanelData.FEModel.mk
#print axioms Hayashi.PanelData.FEModel.iid
#print axioms Hayashi.PanelData.FEModel.meas_y
#print axioms Hayashi.PanelData.FEModel.meas_x
#print axioms Hayashi.PanelData.FEModel.meas_α
#print axioms Hayashi.PanelData.FEModel.x_sq
#print axioms Hayashi.PanelData.FEModel.α_sq
#print axioms Hayashi.PanelData.FEModel.eps_sq
#print axioms Hayashi.PanelData.FEModel.orth
#print axioms Hayashi.PanelData.FEModel.ident_RE
#print axioms Hayashi.PanelData.FEModel.g_sq
#print axioms Hayashi.PanelData.FEModel.S_nonsing
#print axioms Hayashi.PanelData.FEModel.ident
#print axioms Hayashi.PanelData.prop_memLp_x
#print axioms Hayashi.PanelData.prop_memLp_eta
#print axioms Hayashi.PanelData.prop_memLp_Ft
#print axioms Hayashi.PanelData.prop_memLp_F
#print axioms Hayashi.PanelData.prop_memLp_Et
#print axioms Hayashi.PanelData.prop_measurable_Ft
#print axioms Hayashi.PanelData.prop_measurable_Et
#print axioms Hayashi.PanelData.prop_Qeta
#print axioms Hayashi.PanelData.prop_Fv_eq
#print axioms Hayashi.PanelData.eq_5_2_10
#print axioms Hayashi.PanelData.prop_memLp_Fv
#print axioms Hayashi.PanelData.prop_feS_eq
#print axioms Hayashi.PanelData.prop_quad_eq
#print axioms Hayashi.PanelData.prop_sigmaXX_posDef
#print axioms Hayashi.PanelData.exercise_5_7_b
#print axioms Hayashi.PanelData.prop_absorb
#print axioms Hayashi.PanelData.eq_5_2_11
#print axioms Hayashi.PanelData.exercise_5_5_b
#print axioms Hayashi.PanelData.prop_integrable
#print axioms Hayashi.PanelData.prop_feA_det
#print axioms Hayashi.PanelData.prop_5_3_a
#print axioms Hayashi.PanelData.prop_5_3_b
#print axioms Hayashi.PanelData.prop_5_1_a
#print axioms Hayashi.PanelData.prop_5_1_b
#print axioms Hayashi.PanelData.eq_5_2_12
#print axioms Hayashi.PanelData.prop_feFVF_smul
#print axioms Hayashi.PanelData.prop_feFVF_Q
#print axioms Hayashi.PanelData.eq_5_2_13
#print axioms Hayashi.PanelData.eq_5_2_14
#print axioms Hayashi.PanelData.feSSRn
#print axioms Hayashi.PanelData.prop_SSR_trace
#print axioms Hayashi.PanelData.exercise_5_3
#print axioms Hayashi.PanelData.exercise_5_3_hint
#print axioms Hayashi.PanelData.prop_div_affine
#print axioms Hayashi.PanelData.eq_5_2_17
#print axioms Hayashi.PanelData.prop_feModel_of_ecModel
#print axioms Hayashi.PanelData.haus_newey_lemma_A5
#print axioms Hayashi.PanelData.haus_alg
#print axioms Hayashi.PanelData.ecBst
#print axioms Hayashi.PanelData.ecH
#print axioms Hayashi.PanelData.hausD
#print axioms Hayashi.PanelData.haus_hausD_delta
#print axioms Hayashi.PanelData.haus_H_apply
#print axioms Hayashi.PanelData.haus_Sxz_eq
#print axioms Hayashi.PanelData.haus_sxz_eq
#print axioms Hayashi.PanelData.haus_kronQ_Bst
#print axioms Hayashi.PanelData.haus_struct
#print axioms Hayashi.PanelData.arrA
#print axioms Hayashi.PanelData.arrB
#print axioms Hayashi.PanelData.haus_kron1_mulVec
#print axioms Hayashi.PanelData.haus_arr_H_inl
#print axioms Hayashi.PanelData.haus_arr_H_inr
#print axioms Hayashi.PanelData.haus_arr_Aq_inl
#print axioms Hayashi.PanelData.haus_arr_Aq_inr
#print axioms Hayashi.PanelData.appendix_5_A_15
#print axioms Hayashi.PanelData.haus_arr_H_rank
#print axioms Hayashi.PanelData.haus_arr_Aq_rank
#print axioms Hayashi.PanelData.appendix_5_A_posDef
#print axioms Hayashi.PanelData.hausQ
#print axioms Hayashi.PanelData.haus_Fv_eq
#print axioms Hayashi.PanelData.haus_sampleMean_mulVecE
#print axioms Hayashi.PanelData.haus_gFE_eq
#print axioms Hayashi.PanelData.haus_plimMat_sub
#print axioms Hayashi.PanelData.hausMq
#print axioms Hayashi.PanelData.haus_mulVecE_rules
#print axioms Hayashi.PanelData.haus_q_normal
#print axioms Hayashi.PanelData.eq_5_2_21
#print axioms Hayashi.PanelData.hausAvarHat
#print axioms Hayashi.PanelData.haus_avar_consistent
#print axioms Hayashi.PanelData.haus_measurable
#print axioms Hayashi.PanelData.prop_5_2
#print axioms Hayashi.PanelData.prop_5_2_arranged
#print axioms Hayashi.PanelData.haus_mean_bilin
#print axioms Hayashi.PanelData.haus_middle_eq
#print axioms Hayashi.PanelData.haus_SFF_eq
#print axioms Hayashi.PanelData.haus_H_nonneg
#print axioms Hayashi.PanelData.haus_diff_not_psd
#print axioms Hayashi.PanelData.eq_5_4_2
#print axioms Hayashi.PanelData.growth_rho_lt_one
#print axioms Hayashi.PanelData.eq_5_4_5
#print axioms Hayashi.PanelData.eq_5_4_6
#print axioms Hayashi.PanelData.eq_5_4_6'
#print axioms Hayashi.PanelData.eq_5_4_8
#print axioms Hayashi.PanelData.growth_footnote_6
#print axioms Hayashi.PanelData.eq_5_4_11
#print axioms Hayashi.PanelData.review_5_4_1
#print axioms Hayashi.PanelData.review_5_4_2_a
#print axioms Hayashi.PanelData.review_5_4_2_b
#print axioms Hayashi.PanelData.nickY
#print axioms Hayashi.PanelData.exercise_5_4_hint
#print axioms Hayashi.PanelData.nickell_geom
#print axioms Hayashi.PanelData.nickell_double_sum
#print axioms Hayashi.PanelData.nickell_pos
#print axioms Hayashi.PanelData.nickell_memLp
#print axioms Hayashi.PanelData.exercise_5_4_bc
#print axioms Hayashi.PanelData.exercise_5_4_b
#print axioms Hayashi.PanelData.exercise_5_4_c
#print axioms Hayashi.PanelData.nickell_p345
#print axioms Hayashi.PanelData.exercise_5_4_c_bias
#print axioms Hayashi.PanelData.exercise_5_4_a
#print axioms Hayashi.PanelData.nickell_plim_bias
#print axioms Hayashi.PanelData.nickell_not_tendsto
#print axioms Hayashi.PanelData.nickell_measurable
#print axioms Hayashi.PanelData.nickF
#print axioms Hayashi.PanelData.exercise_5_4_d
#print axioms Hayashi.PanelData.annihD
#print axioms Hayashi.PanelData.unb_annihD_apply
#print axioms Hayashi.PanelData.unb_annihD_one
#print axioms Hayashi.PanelData.unb_annihD_transpose
#print axioms Hayashi.PanelData.unb_annihD_mulVec_self
#print axioms Hayashi.PanelData.unb_annihD_idem
#print axioms Hayashi.PanelData.eq_5_3_5
#print axioms Hayashi.PanelData.eq_5_3_6
#print axioms Hayashi.PanelData.review_5_3_1
#print axioms Hayashi.PanelData.unb_measurable_annihD_apply
#print axioms Hayashi.PanelData.unb_annihD_abs_le
#print axioms Hayashi.PanelData.eq_5_3_8
#print axioms Hayashi.PanelData.unb_Fv_eq
#print axioms Hayashi.PanelData.eq_5_3_10
#print axioms Hayashi.PanelData.eq_5_3_9
#print axioms Hayashi.PanelData.unb_memLp_mul
#print axioms Hayashi.PanelData.UnbModel
#print axioms Hayashi.PanelData.UnbModel.mk
#print axioms Hayashi.PanelData.UnbModel.iid
#print axioms Hayashi.PanelData.UnbModel.meas_d
#print axioms Hayashi.PanelData.UnbModel.meas_F
#print axioms Hayashi.PanelData.UnbModel.meas_e
#print axioms Hayashi.PanelData.UnbModel.d01
#print axioms Hayashi.PanelData.UnbModel.fill_F
#print axioms Hayashi.PanelData.UnbModel.fill_e
#print axioms Hayashi.PanelData.UnbModel.model
#print axioms Hayashi.PanelData.UnbModel.F_sq
#print axioms Hayashi.PanelData.UnbModel.e_sq
#print axioms Hayashi.PanelData.UnbModel.no_select
#print axioms Hayashi.PanelData.UnbModel.g_sq
#print axioms Hayashi.PanelData.UnbModel.ident
#print axioms Hayashi.PanelData.unb_measurable_Ft
#print axioms Hayashi.PanelData.unb_measurable_Et
#print axioms Hayashi.PanelData.unb_Qy
#print axioms Hayashi.PanelData.unb_integrable
#print axioms Hayashi.PanelData.prop_5_4_a
#print axioms Hayashi.PanelData.prop_5_4_b
#print axioms Hayashi.PanelData.unb_single_obs
#print axioms Hayashi.PanelData.unb_balanced_Q_ne
#print axioms Hayashi.PanelData.unbSel
#print axioms Hayashi.PanelData.unbInd
#print axioms Hayashi.PanelData.unb_sel_mul
#print axioms Hayashi.PanelData.unb_sel_mulVec
#print axioms Hayashi.PanelData.unb_sel_Q
#print axioms Hayashi.PanelData.review_5_3_2
#print axioms Hayashi.PanelData.review_5_3_3_ab
#print axioms Hayashi.PanelData.review_5_3_3_c
#print axioms Hayashi.PanelData.gmA
#print axioms Hayashi.PanelData.gmY
#print axioms Hayashi.PanelData.gm_F
#print axioms Hayashi.PanelData.gm_colsum
#print axioms Hayashi.PanelData.gm_CtQ
#print axioms Hayashi.PanelData.gm_eps
#print axioms Hayashi.PanelData.gm_eta
#print axioms Hayashi.PanelData.exercise_5_2_b
#print axioms Hayashi.PanelData.gm_Ast
#print axioms Hayashi.PanelData.gm_rank_eq
#print axioms Hayashi.PanelData.gm_rank_fromCols_empty
#print axioms Hayashi.PanelData.gm_ident_iff
#print axioms Hayashi.PanelData.gm_vecMul_injective
#print axioms Hayashi.PanelData.exercise_5_2_c
#print axioms Hayashi.PanelData.exercise_5_2_c_S
#print axioms Hayashi.PanelData.gm_z_inl
#print axioms Hayashi.PanelData.gm_sum3
#print axioms Hayashi.PanelData.gm_block_SFF
#print axioms Hayashi.PanelData.gm_block_SFy
#print axioms Hayashi.PanelData.gm_inl_inv
#print axioms Hayashi.PanelData.gm_inv_smul_mulVec
#print axioms Hayashi.PanelData.gm_re_fe
#print axioms Hayashi.PanelData.exercise_5_2_d
#print axioms Hayashi.PanelData.exercise_5_2_h
#print axioms Hayashi.PanelData.exercise_5_2_h_psi
#print axioms Hayashi.PanelData.exercise_5_2_e_formula
#print axioms Hayashi.PanelData.exercise_5_2_e
#print axioms Hayashi.PanelData.gm_quad_apply
#print axioms Hayashi.PanelData.exercise_5_2_e_avar
#print axioms Hayashi.PanelData.exercise_5_5_c
#print axioms Hayashi.PanelData.gmPsiHat
#print axioms Hayashi.PanelData.gm_PsiHat_eq
#print axioms Hayashi.PanelData.exercise_5_2_f
#print axioms Hayashi.PanelData.exercise_5_2_g
#print axioms Hayashi.PanelData.review_5_1_1_ident
#print axioms Hayashi.PanelData.review_5_1_1_counter
#print axioms Hayashi.PanelData.eq_5_1_14
#print axioms Hayashi.PanelData.review_5_1_2
#print axioms Hayashi.PanelData.review_5_1_3_dummies
#print axioms Hayashi.PanelData.review_5_1_3
#print axioms Hayashi.PanelData.review_5_2_1
#print axioms Hayashi.PanelData.review_5_2_2
#print axioms Hayashi.PanelData.review_5_2_3
#print axioms Hayashi.PanelData.review_5_2_4
#print axioms Hayashi.PanelData.review_5_2_5
#print axioms Hayashi.PanelData.review_5_2_6_a
#print axioms Hayashi.PanelData.review_5_2_6_b
#print axioms Hayashi.PanelData.review_5_2_6_c
#print axioms Hayashi.PanelData.review_5_2_6_d
#print axioms Hayashi.PanelData.unb_of_feModel
#print axioms Hayashi.PanelData.pinstS
#print axioms Hayashi.PanelData.pinstY
#print axioms Hayashi.PanelData.pinstX
#print axioms Hayashi.PanelData.pinst_eps
#print axioms Hayashi.PanelData.pinst_yx
#print axioms Hayashi.PanelData.pinst_sxx
#print axioms Hayashi.PanelData.pinst_sigma_le
#print axioms Hayashi.PanelData.pinst_x_sq
#print axioms Hayashi.PanelData.pinst_ecModel
#print axioms Hayashi.PanelData.pinstArrC
#print axioms Hayashi.PanelData.pinstArrD
#print axioms Hayashi.PanelData.pinst_arr_sxx
#print axioms Hayashi.PanelData.pinst_arranged
#print axioms Hayashi.PanelData.pinst_feModel
#print axioms Hayashi.PanelData.pinst_unbModel
#print axioms Hayashi.PanelData.pinstCxA
#print axioms Hayashi.PanelData.pinstCxC
#print axioms Hayashi.PanelData.pinstCxD
#print axioms Hayashi.PanelData.pinst_cx_sxx
#print axioms Hayashi.PanelData.pinst_cx_model
#print axioms Hayashi.PanelData.haus_counterexample
#print axioms Hayashi.PanelData.exercise_5_1_c_cond
