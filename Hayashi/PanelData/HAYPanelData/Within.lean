/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Loewner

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
