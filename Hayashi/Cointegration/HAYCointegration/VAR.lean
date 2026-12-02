/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.Granger

/-!
# VAR in levels, the reduced rank condition and the VECM

Hayashi, *Econometrics* (2000), §10.2, pp. 636–641, and §10.1, p. 632.

* The VAR polynomial `Φ(L) = I − Φ₁L − ⋯ − Φ_pL^p` (10.2.12) (`varLag`), `Φ(1)` (`varOne`), the
  VECM coefficients `ζ_s = −(Φ_{s+1} + ⋯ + Φ_p)` (10.2.24) (`vecmZeta`) and
  `Φ*(L) = I − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}` (`vecmLag`).
* **(10.2.22)–(10.2.25)** for any sequence (`eq_10_2_22`, `eq_10_2_25`) and as the lag-polynomial
  identity `Φ(L) = Φ(1)L + (1 − L)Φ*(L)` (`var_lag_decomp`); a generic telescoping lemma
  (`vecm_telescope`) does both.
* **(10.2.13)–(10.2.14)** and **(10.2.26)–(10.2.28)**: the VAR and the VECM in `y_t = α + δt + ξ_t`
  with `α* = (Φ₁ + 2Φ₂ + ⋯ + pΦ_p)δ + Φ(1)α`, `δ* = Φ(1)δ` (`eq_10_2_13`, `eq_10_2_27`), and
  `δ* = BA'δ = 0` when `A'δ = 0` (`vecm_delta_star`).
* **(10.2.18)** `Φ(1)Ψ(1) = 0` (`eq_10_2_18`) and **(10.2.20)** `rank Φ(1) = h` (`eq_10_2_20`),
  proved from the Beveridge–Nelson identity without the Engle–Yoo factorisation (10.2.19).
* **(10.2.21)**: a rank-`h` matrix factors as `BA'` with `A`, `B` of full column rank
  (`eq_10_2_21`), the factorisation is not unique (`eq_10_2_21_nonunique`), and the columns of
  `A` are cointegrating vectors (`eq_10_2_21_coint`).
* The Granger representation theorem for the VAR (10.2.12) (`granger_var`), with the root
  condition in Hayashi's form `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` and the rank condition
  `|B⊥'(I − ζ₁ − ⋯ − ζ_{p−1})A⊥| ≠ 0`.
* p. 632, **(10.1.26)**: a stationary VAR in first differences is not cointegrated
  (`eq_10_1_26`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Module Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The telescoping identity behind the VECM -/

/-- For additive maps `f_i` (`Φ_i` acting on a lag-`i` object `x_i`):
`Σ_{i=1}^p f_i(x_i) = (Σ_i f_i)(x₁) + Σ_{s=1}^{p−1} (−Σ_{i>s} f_i)(x_s − x_{s+1})`. -/
theorem vecm_telescope {M : Type*} [AddCommGroup M] (f : ℕ → M →+ M) (x : ℕ → M) (p : ℕ) :
    ∑ i ∈ Ico 1 (p + 1), f i (x i) =
      (∑ i ∈ Ico 1 (p + 1), f i) (x 1) +
        ∑ s ∈ Ico 1 p, (-∑ i ∈ Ico (s + 1) (p + 1), f i) (x s - x (s + 1)) := by
  have htel : ∀ i, 1 ≤ i → ∑ s ∈ Ico 1 i, (x s - x (s + 1)) = x 1 - x i := by
    intro i hi
    induction i with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Finset.sum_Ico_succ_top hk, ih hk]; abel
  have hswap : ∑ s ∈ Ico 1 p, ∑ i ∈ Ico (s + 1) (p + 1), f i (x s - x (s + 1)) =
      ∑ i ∈ Ico 1 (p + 1), ∑ s ∈ Ico 1 i, f i (x s - x (s + 1)) :=
    Finset.sum_comm' fun s i => by simp only [Finset.mem_Ico]; omega
  have h2 : ∑ s ∈ Ico 1 p, (-∑ i ∈ Ico (s + 1) (p + 1), f i) (x s - x (s + 1)) =
      -∑ i ∈ Ico 1 (p + 1), f i (x 1 - x i) := by
    simp only [AddMonoidHom.neg_apply, AddMonoidHom.finsetSum_apply, Finset.sum_neg_distrib]
    rw [hswap]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← map_sum, htel i (Finset.mem_Ico.1 hi).1]
  rw [AddMonoidHom.finsetSum_apply, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub]; abel

/-! ### VAR and VECM coefficients -/

/-- Hayashi, (10.2.12), p. 636: `Φ(L) = I_n − Φ₁L − Φ₂L² − ⋯ − Φ_pL^p`. -/
noncomputable def varLag (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) : Matrix ι ι (Polynomial ℝ) :=
  1 - ∑ j ∈ Ico 1 (p + 1), (Polynomial.X ^ j : Polynomial ℝ) • (Φc j).map Polynomial.C

/-- `Φ(1) = I_n − Φ₁ − ⋯ − Φ_p`. -/
def varOne (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - ∑ j ∈ Ico 1 (p + 1), Φc j

/-- Hayashi, (10.2.24), p. 638: `ζ_s = −(Φ_{s+1} + Φ_{s+2} + ⋯ + Φ_p)`. -/
def vecmZeta (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (s : ℕ) : Matrix ι ι ℝ :=
  -∑ i ∈ Ico (s + 1) (p + 1), Φc i

/-- `Φ*(L) = I_n − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}`, so that `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`. -/
noncomputable def vecmLag (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) : Matrix ι ι (Polynomial ℝ) :=
  1 - ∑ s ∈ Ico 1 p, (Polynomial.X ^ s : Polynomial ℝ) • (vecmZeta p Φc s).map Polynomial.C

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.22)–(10.2.24)**, p. 638, as an identity in the lags: for any vectors
`x_j` (`x_j = ξ_{t−j}`), `Σ_j Φ_jx_j = ρx₁ + Σ_{s=1}^{p−1} ζ_s(x_s − x_{s+1})` with
`ρ = Φ₁ + ⋯ + Φ_p`. -/
theorem vecm_identity (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (x : ℕ → ι → ℝ) :
    ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ x j =
      (∑ j ∈ Ico 1 (p + 1), Φc j) *ᵥ x 1 +
        ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (x s - x (s + 1)) := by
  have h := vecm_telescope (fun i => (Φc i).mulVecLin.toAddMonoidHom) x p
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, AddMonoidHom.neg_apply,
    AddMonoidHom.finsetSum_apply] at h
  rw [h, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecmZeta, Matrix.neg_mulVec, Matrix.sum_mulVec]

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.22)**, p. 638: if `ξ_t = Φ₁ξ_{t−1} + ⋯ + Φ_pξ_{t−p} + ε_t` for all `t`, then
`ξ_t = ρξ_{t−1} + ζ₁Δξ_{t−1} + ⋯ + ζ_{p−1}Δξ_{t−p+1} + ε_t`. -/
theorem eq_10_2_22 (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {ξ ε : ℤ → ι → ℝ}
    (hvar : ∀ t, ξ t = ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ ξ (t - j) + ε t) (t : ℤ) :
    ξ t = (∑ j ∈ Ico 1 (p + 1), Φc j) *ᵥ ξ (t - 1) +
      ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (ξ (t - s) - ξ (t - s - 1)) + ε t := by
  rw [hvar t, vecm_identity p Φc (fun j => ξ (t - j))]
  simp only [Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub]

/-- Hayashi, **(10.2.25)**, p. 638:
`Δξ_t = −Φ(1)ξ_{t−1} + ζ₁Δξ_{t−1} + ⋯ + ζ_{p−1}Δξ_{t−p+1} + ε_t`, and with the reduced rank
condition `Φ(1) = BA'`, `Δξ_t = −BA'ξ_{t−1} + ⋯`. -/
theorem eq_10_2_25 (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {ξ ε : ℤ → ι → ℝ}
    (hvar : ∀ t, ξ t = ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ ξ (t - j) + ε t) (t : ℤ) :
    ξ t - ξ (t - 1) = -(varOne p Φc *ᵥ ξ (t - 1)) +
      ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (ξ (t - s) - ξ (t - s - 1)) + ε t := by
  rw [eq_10_2_22 p Φc hvar t, varOne, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-! ### The VAR in `y_t = α + δt + ξ_t` -/

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.13)–(10.2.14)**, p. 636: with `y_t = α + δt + ξ_t` and the VAR for `ξ`,
`y_t = α* + δ*t + Φ₁y_{t−1} + ⋯ + Φ_py_{t−p} + ε_t` with
`α* = (Φ₁ + 2Φ₂ + ⋯ + pΦ_p)δ + Φ(1)α` and `δ* = Φ(1)δ`. -/
theorem eq_10_2_13 [DecidableEq ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {ξ ε y : ℤ → ι → ℝ}
    (α δ : ι → ℝ) (hy : ∀ t, y t = α + (t : ℝ) • δ + ξ t)
    (hvar : ∀ t, ξ t = ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ ξ (t - j) + ε t) (t : ℤ) :
    y t = ((∑ j ∈ Ico 1 (p + 1), (j : ℝ) • Φc j) *ᵥ δ + varOne p Φc *ᵥ α) +
      (t : ℝ) • (varOne p Φc *ᵥ δ) + ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j) + ε t := by
  have hξ : ∀ s, ξ s = y s - α - (s : ℝ) • δ := fun s => by rw [hy s]; abel
  rw [hy t, hvar t]
  simp only [hξ, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib, varOne,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_sub,
    Finset.smul_sum]
  have e : ∀ j ∈ Ico 1 (p + 1), (((t - (j : ℤ) : ℤ) : ℝ) • (Φc j *ᵥ δ)) =
      (t : ℝ) • (Φc j *ᵥ δ) - (j : ℝ) • (Φc j *ᵥ δ) := fun j _ => by
    rw [← sub_smul]; push_cast; ring_nf
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  abel

/-- Hayashi, **(10.2.26)–(10.2.28)**, p. 638: the VECM in levels,
`Δy_t = α* + δ*t − Φ(1)y_{t−1} + ζ₁Δy_{t−1} + ⋯ + ζ_{p−1}Δy_{t−p+1} + ε_t`; with
`Φ(1) = BA'` the error-correction term is `−Bz_{t−1}`, `z_t = A'y_t` (10.2.27)–(10.2.28). -/
theorem eq_10_2_27 (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j) + e t) {h : Type*} [Fintype h]
    {A B : Matrix ι h ℝ} (hred : varOne p Φc = B * Aᵀ) (t : ℤ) :
    y t - y (t - 1) = -(B *ᵥ (Aᵀ *ᵥ y (t - 1))) +
      ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (y (t - s) - y (t - s - 1)) + e t := by
  rw [eq_10_2_25 p Φc hvar t, hred, Matrix.mulVec_mulVec]

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, p. 639: if there are no trends in the cointegrating relations (`A'δ = 0`), then
`δ* = Φ(1)δ = BA'δ = 0`. -/
theorem vecm_delta_star [Fintype ι] {h : Type*} [Fintype h] {A B : Matrix ι h ℝ} {δ : ι → ℝ}
    (hAδ : Aᵀ *ᵥ δ = 0) : (B * Aᵀ) *ᵥ δ = 0 := by
  rw [← Matrix.mulVec_mulVec, hAδ, Matrix.mulVec_zero]

/-! ### The lag-polynomial form `Φ(L) = Φ(1)L + (1 − L)Φ*(L)` -/

omit [Fintype ι] in
/-- The VECM algebra as a lag-polynomial identity: `Φ(L) = Φ(1)L + (1 − L)Φ*(L)` with
`Φ*(L) = I − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}` (Hayashi (10.2.22)–(10.2.25)). -/
theorem var_lag_decomp [Finite ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) :
    varLag p Φc = (Polynomial.X : Polynomial ℝ) • (varOne p Φc).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • vecmLag p Φc := by
  have := Fintype.ofFinite ι
  rw [varLag, vecmLag]
  set C := (Polynomial.C : ℝ →+* Polynomial ℝ)
  set X := (Polynomial.X : Polynomial ℝ)
  have h := vecm_telescope (fun i => AddMonoidHom.mulLeft ((Φc i).map C))
    (fun s => (X ^ s : Polynomial ℝ) • (1 : Matrix ι ι (Polynomial ℝ))) p
  have hL : ∑ i ∈ Ico 1 (p + 1), (AddMonoidHom.mulLeft ((Φc i).map C)) (X ^ i • 1) =
      ∑ i ∈ Ico 1 (p + 1), X ^ i • (Φc i).map C :=
    Finset.sum_congr rfl fun i _ => by
      rw [AddMonoidHom.coe_mulLeft, Matrix.mul_smul, Matrix.mul_one]
  have hM : (∑ i ∈ Ico 1 (p + 1), AddMonoidHom.mulLeft ((Φc i).map C)) (X ^ 1 • 1) =
      X • ∑ i ∈ Ico 1 (p + 1), (Φc i).map C := by
    rw [AddMonoidHom.finsetSum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [AddMonoidHom.coe_mulLeft, Matrix.mul_smul, Matrix.mul_one, pow_one]
  have hR : ∑ s ∈ Ico 1 p, (-∑ i ∈ Ico (s + 1) (p + 1), AddMonoidHom.mulLeft ((Φc i).map C))
      (X ^ s • 1 - X ^ (s + 1) • 1) = (1 - X) • ∑ s ∈ Ico 1 p, X ^ s • (vecmZeta p Φc s).map C := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hz : (vecmZeta p Φc s).map C = -∑ i ∈ Ico (s + 1) (p + 1), (Φc i).map C := by
      rw [vecmZeta, ← RingHom.mapMatrix_apply, map_neg, map_sum]; rfl
    rw [AddMonoidHom.neg_apply, AddMonoidHom.finsetSum_apply, hz, smul_neg, smul_neg,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidHom.coe_mulLeft, ← sub_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    ring
  rw [hL, hM, hR] at h
  have hone : (varOne p Φc).map C = 1 - ∑ i ∈ Ico 1 (p + 1), (Φc i).map C := by
    rw [varOne, ← RingHom.mapMatrix_apply, map_sub, map_one, map_sum]; rfl
  have h1 : X • (1 : Matrix ι ι (Polynomial ℝ)) + (1 - X) • 1 = 1 := by
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [hone, h, smul_sub, smul_sub]
  nth_rewrite 1 [← h1]
  abel

/-! ### Necessary conditions: (10.2.18) and (10.2.20) -/

/-- Hayashi, **(10.2.18)**, p. 637: setting `L = 1` in `Φ(L)Ψ(L) = (1 − L)I_n` gives
`Φ(1)Ψ(1) = 0` (for absolutely summable `Φ`, `Ψ`). -/
theorem eq_10_2_18 {Φ Ψ : Matrix ι ι ℝ⟦X⟧} (hΦ : LagAbsSummable Φ) (hΨ : LagAbsSummable Ψ)
    (h : Φ * Ψ = (1 - X : ℝ⟦X⟧) • 1) : lagOne Φ * lagOne Ψ = 0 :=
  lag_eval_zero hΦ hΨ h

/-- Hayashi, **(10.2.20)**, p. 638: if `Φ(L)Ψ(L) = (1 − L)I_n` with one-summable `Φ`, `Ψ`, then
`rank Φ(1)` equals the cointegration rank `h = n − rank Ψ(1)`. The book derives this from the
Engle–Yoo factorisation (10.2.19); here it follows from the Beveridge–Nelson identity
`Φ(1)α_Ψ(1) + α_Φ(1)Ψ(1) = I` (`lag_bn_identity`): every `a` with `a'Φ(1) = 0'` lies in the row
space of `Ψ(1)`. -/
theorem eq_10_2_20 {Φ Ψ : Matrix ι ι ℝ⟦X⟧} (hΦ : LagOneSummable Φ) (hΨ : LagOneSummable Ψ)
    (h : Φ * Ψ = (1 - X : ℝ⟦X⟧) • 1) : (lagOne Φ).rank = cointRank (lagOne Ψ) := by
  have h0 := lag_eval_zero (lagOneSummable_abs hΦ) (lagOneSummable_abs hΨ) h
  have hbn := lag_bn_identity hΦ hΨ h
  set Φ1 := lagOne Φ
  set Ψ1 := lagOne Ψ
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
  have hΨr := coint_rank_add_leftKer Ψ1
  have hΦr := coint_rank_add_leftKer Φ1
  have hsub : leftKer Φ1 ≤ LinearMap.range Ψ1ᵀ.mulVecLin := by
    intro a ha
    rw [mem_leftKer] at ha
    refine ⟨a ᵥ* lagOne (lagBN Φ), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
    have := congrArg (fun M => a ᵥ* M) hbn
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ha, Matrix.zero_vecMul, zero_add,
      Matrix.vecMul_one] at this
    rw [Matrix.vecMul_vecMul] at this
    exact this
  have h2 := Submodule.finrank_mono hsub
  rw [← Matrix.rank, Matrix.rank_transpose] at h2
  rw [cointRank]
  omega

/-! ### The reduced rank condition (10.2.21) -/

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.21)**, p. 638: a matrix of rank `h` factors as `BA'` with `B`, `A` of
full column rank `h` ("basic linear algebra"). -/
theorem eq_10_2_21 (M : Matrix ι ι ℝ) {h : ℕ} (hM : M.rank = h) :
    ∃ B A : Matrix ι (Fin h) ℝ, B.rank = h ∧ A.rank = h ∧ M = B * Aᵀ := by
  classical
  set V := LinearMap.range M.mulVecLin
  have hV : finrank ℝ V = h := hM
  set b := Module.finBasisOfFinrankEq ℝ V hV
  have hcol : ∀ j, M *ᵥ Pi.single j 1 ∈ V := fun j => ⟨_, rfl⟩
  set B : Matrix ι (Fin h) ℝ := Matrix.of fun i k => (b k : ι → ℝ) i
  set A : Matrix ι (Fin h) ℝ := Matrix.of fun j k => b.repr ⟨_, hcol j⟩ k
  have hMBA : M = B * Aᵀ := by
    ext i j
    have hs := b.sum_repr ⟨_, hcol j⟩
    have := congrArg (fun v : V => (v : ι → ℝ) i) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Matrix.mul_apply, show M i j = (M *ᵥ Pi.single j 1) i by simp, ← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hBli : LinearIndependent ℝ fun k => (b k : ι → ℝ) :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hB : B.rank = h := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have : (Bᵀ).row = fun k => (b k : ι → ℝ) := by ext k i; rfl
    rw [this, finrank_span_eq_card hBli, Fintype.card_fin]
  have hA : A.rank = h := by
    apply le_antisymm (A.rank_le_card_width.trans (Fintype.card_fin h).le)
    calc h = M.rank := hM.symm
      _ = (B * Aᵀ).rank := by rw [← hMBA]
      _ ≤ Aᵀ.rank := Matrix.rank_mul_le_right _ _
      _ = A.rank := Matrix.rank_transpose A
  exact ⟨B, A, hB, hA, hMBA⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, p. 638: the choice of `B` and `A` in (10.2.21) is not unique: for nonsingular `F`,
`B(F')⁻¹` and `AF` give the same `Φ(1)` and have the same ranks. -/
theorem eq_10_2_21_nonunique {h : ℕ} (B A : Matrix ι (Fin h) ℝ) {F : Matrix (Fin h) (Fin h) ℝ}
    (hF : F.det ≠ 0) :
    B * (Fᵀ)⁻¹ * (A * F)ᵀ = B * Aᵀ ∧ (B * (Fᵀ)⁻¹).rank = B.rank ∧ (A * F).rank = A.rank := by
  have hFt : IsUnit (Fᵀ).det := by rw [Matrix.det_transpose]; exact Ne.isUnit hF
  refine ⟨?_, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hFt),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Ne.isUnit hF)⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Fᵀ)⁻¹,
    Matrix.nonsing_inv_mul _ hFt, Matrix.one_mul]

omit [DecidableEq ι] in
/-- Hayashi, p. 638: substituting (10.2.21) into (10.2.18) gives `BA'Ψ(1) = 0`; since `B` has
full column rank, `A'Ψ(1) = 0`, so the columns of `A` are cointegrating vectors. -/
theorem eq_10_2_21_coint {h : ℕ} {B A : Matrix ι (Fin h) ℝ} (hB : B.rank = h)
    {Ψ1 : Matrix ι ι ℝ} (h0 : B * Aᵀ * Ψ1 = 0) : Aᵀ * Ψ1 = 0 := by
  have hB' : B.rank = Fintype.card (Fin h) := by rw [hB, Fintype.card_fin]
  calc Aᵀ * Ψ1 = ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Aᵀ * Ψ1) := by
        rw [gr_gram_inv_mul hB', Matrix.one_mul]
    _ = ((Bᵀ * B)⁻¹ * Bᵀ) * (B * Aᵀ * Ψ1) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero]

/-! ### The Granger representation theorem for the VAR (10.2.12) -/

omit [Fintype ι] in
/-- `Φ(z)` for the VAR polynomial at a real point. -/
theorem varLag_eval [Finite ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (z : ℝ) :
    (varLag p Φc).map (Polynomial.eval z) = 1 - ∑ j ∈ Ico 1 (p + 1), z ^ j • Φc j := by
  have := Fintype.ofFinite ι
  have h : ∀ j, (Polynomial.evalRingHom z).mapMatrix
      ((Polynomial.X ^ j : Polynomial ℝ) • (Φc j).map Polynomial.C) = z ^ j • Φc j :=
    fun j => by ext k l; simp; ring
  rw [varLag, ← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, map_sub, map_one, map_sum]
  simp only [h]

omit [Fintype ι] in
/-- `Φ(z)` for the VAR polynomial at a complex point. -/
theorem varLag_eval_complex [Finite ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (z : ℂ) :
    (varLag p Φc).map (Polynomial.eval₂RingHom Complex.ofRealHom z) =
      1 - ∑ j ∈ Ico 1 (p + 1), z ^ j • (Φc j).map Complex.ofRealHom := by
  have := Fintype.ofFinite ι
  have h : ∀ j, (Polynomial.eval₂RingHom Complex.ofRealHom z).mapMatrix
      ((Polynomial.X ^ j : Polynomial ℝ) • (Φc j).map Polynomial.C) =
        z ^ j • (Φc j).map Complex.ofRealHom :=
    fun j => by ext k l; simp; ring
  rw [varLag, ← RingHom.mapMatrix_apply, map_sub, map_one, map_sum]
  simp only [h]

omit [Fintype ι] in
/-- `Φ*(1) = I − ζ₁ − ⋯ − ζ_{p−1}`. -/
theorem vecmLag_eval_one (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) :
    (vecmLag p Φc).map (Polynomial.eval 1) = 1 - ∑ s ∈ Ico 1 p, vecmZeta p Φc s := by
  ext k l
  by_cases hkl : k = l <;>
    simp [vecmLag, Matrix.sum_apply, Polynomial.eval_finsetSum, hkl]

/-- **The Granger representation theorem for the VAR** (Hayashi, (10.2.12)–(10.2.28),
p. 639): for `Φ(L) = I − Φ₁L − ⋯ − Φ_pL^p` with `Φ(1) = BA'` (`A`, `B` of full column rank
`h`), all roots of `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` equal to `1` or outside the unit circle, and
`|B⊥'(I − ζ₁ − ⋯ − ζ_{p−1})A⊥| ≠ 0`, the VAR `Φ(L)ξ_t = ε_t` has the unique VMA representation
`Δξ_t = Ψ(L)ε_t` with `Φ(L)Ψ(L) = (1 − L)I` (10.2.17), `Ψ` one-summable with `Ψ₀ = I`,
`rank Ψ(1) = n − h`, and cointegrating space spanned by the columns of `A`. -/
theorem granger_var {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (e : ι ≃ κ ⊕ μ) (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0) (hred : varOne p Φc = B * Aᵀ)
    (hroots : ∀ z : ℂ, (1 - ∑ j ∈ Ico 1 (p + 1), z ^ j • (Φc j).map Complex.ofRealHom).det = 0 →
      z = 1 ∨ 1 < ‖z‖)
    (hG : (Bpᵀ * (1 - ∑ s ∈ Ico 1 p, vecmZeta p Φc s) * Ap).det ≠ 0) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      (varLag p Φc).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      (∀ Ψ' : Matrix ι ι ℝ⟦X⟧,
        (varLag p Φc).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ' =
          (1 - X : ℝ⟦X⟧) • 1 → Ψ' = Ψ) ∧
      LagGeom Ψ ∧ LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧
      (lagOne Ψ).rank = Fintype.card μ ∧ cointRank (lagOne Ψ) = Fintype.card κ ∧
      ∀ a : ι → ℝ, a ᵥ* lagOne Ψ = 0 ↔ ∃ c, A *ᵥ c = a := by
  classical
  have hdec := var_lag_decomp p Φc
  rw [hred] at hdec
  refine granger_representation e hA hB hAp hBp hAAp hBBp ?_ hdec ?_ ?_
  · rw [varLag_eval]
    simp only [sub_eq_self]
    exact Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by have := (Finset.mem_Ico.1 hj).1; omega), zero_smul]
  · intro z hz
    rw [varLag_eval_complex] at hz
    exact hroots z hz
  · rw [vecmLag_eval_one]; exact hG

/-! ### (10.1.26): a stationary VAR in first differences is not cointegrated -/

/-- Hayashi, **(10.1.26)**, p. 632: if `Φ(L)Δy_t = ε_t` with `Φ(0) = I` and all roots of
`|Φ(z)| = 0` outside the unit circle, then `Ψ(L) = Φ(L)⁻¹` has geometrically bounded (hence
one-summable) coefficients and `|Ψ(1)| = |Φ(1)|⁻¹ ≠ 0`, so `Δy_t = Ψ(L)ε_t` is not cointegrated
and its long-run variance is positive definite (`coint_not_iff_lrv_posDef`). -/
theorem eq_10_1_26 {Φ : Matrix ι ι (Polynomial ℝ)} (hΦ0 : Φ.map (Polynomial.eval 0) = 1)
    (hroots : ∀ z : ℂ, (Φ.map (Polynomial.eval₂RingHom Complex.ofRealHom z)).det = 0 →
      1 < ‖z‖) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      Φ.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ = 1 ∧
      LagGeom Ψ ∧ (lagOne Ψ).det = ((Φ.map (Polynomial.eval 1)).det)⁻¹ ∧
      (lagOne Ψ).det ≠ 0 ∧ cointRank (lagOne Ψ) = 0 := by
  set toPS : Polynomial ℝ →+* ℝ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hcoe : ∀ p : Polynomial ℝ, toPS p = (p : ℝ⟦X⟧) := fun p => rfl
  have hd0 : Φ.det.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, hΦ0, Matrix.det_one]
    exact one_ne_zero
  have hdr : ∀ z : ℂ, (Φ.det.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖ := by
    intro z hz
    refine hroots z ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.coe_eval₂RingHom,
      ← Polynomial.eval_map]
    exact hz
  have hdc : constantCoeff (Φ.det : ℝ⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hd0
  set Ψ := (Φ.det : ℝ⟦X⟧)⁻¹ • (adjugate Φ).map toPS
  have hΦΨ : Φ.map toPS * Ψ = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, Matrix.mul_adjugate, gr_map_smul_one, smul_smul,
      hcoe, PowerSeries.inv_mul_cancel _ hdc, one_smul]
  have hgeom : LagGeom Ψ := lagGeom_smul (serGeom_inv_poly hd0 hdr) (lagGeom_map_coe _)
  have h1 := lagOne_mul (lagGeom_abs (lagGeom_map_coe Φ)) (lagGeom_abs hgeom)
  rw [hΦΨ, lagOne_one, lagOne_map_coe] at h1
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_one, Matrix.det_mul] at hdet
  have hne : (lagOne Ψ).det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet; exact one_ne_zero hdet
  refine ⟨Ψ, hΦΨ, hgeom, ?_, hne, (coint_not_iff_det _).2 hne⟩
  rw [eq_inv_of_mul_eq_one_right hdet.symm]

end Hayashi.Cointegration
