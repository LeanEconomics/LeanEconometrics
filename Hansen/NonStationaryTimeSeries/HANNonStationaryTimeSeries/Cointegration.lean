/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.VAR
import HAYCointegration.BNVector
import HAYCointegration.Examples

/-!
# Cointegration and the Granger representation theorem

Hansen, *Econometrics* (2022), §§16.16–16.18, pp. 577–583, with the proofs of Theorems 16.17
and 16.18 in §16.22, pp. 594–597. The algebra is Hayashi's Chapter 10 (`HAYCointegration`):
`vecm_identity`, `eq_10_1_16`, `eq_10_2_25`, `gr_rows_inv` and the Granger representation
theorem for a VAR, `granger_var`.

* §16.16: the VAR in levels (16.14) and the mixed form (16.15) are equivalent (`eq_16_15`), with
  `A = 0` when `A₁ + ⋯ + A_p = I_m` (`coi_levels_identity`, `coi_levels_iff_diff`), and a VAR(p−1)
  in differences is such a levels VAR (`eq_16_14`). Theorem 16.16 (asymptotics) is not here.
* Definition 16.5 is stated through the linear-process characterisation that the proof of
  Theorem 16.17 uses (`coi_IsCoint`): for `ΔY_t = θ + Θ(L)e_t`, `β'Θ(1) = 0`, `β'θ = 0` and
  `β⊥'Θ(1)` of full row rank `m − r` (departure: the book defines cointegration by `β'Y_t` and
  `β⊥'ΔY_t` being I(0)).
* Theorem 16.17: part 1 (`theorem_16_17_part1`, via the projection identity `coi_proj`); part 2,
  (16.17) (`theorem_16_17_part2`, for one-summable `Θ(L)` and strictly stationary innovations as
  in Hayashi's (10.1.16)); part 3, the partitioned-inverse core `A(1) = H_ηD(1)⁻¹[β'; 0] =
  η⊥(β'Θ*(1)η⊥)⁻¹β' = −αβ'` (`theorem_16_17_part3`, `coi_partitioned`); part 4, the lag-polynomial
  identity (`theorem_16_17_part4`) and the error-correction form for a finite-order VAR
  (`theorem_16_17_part4_vecm`); part 5 (`theorem_16_17_part5`). The inversion of `D(L)` as an
  infinite-order lag series (VMA to VAR(∞)) and the root conditions of parts 3–4 are not
  formalised; `η̄` is any matrix with `η'η̄` nonsingular (the book's `η(η'η)^{-1/2}`).
* Printed signs: part 3's `A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'` (p. 580) has the wrong sign
  (`theorem_16_17_part3_printed_false`); part 5's `a = αµ` (p. 596) should be `a = −αµ`
  (`theorem_16_17_part5_printed_false`); the relation `D(z) = diag(1 − z, 1)HΘ(z)H_η` (p. 595)
  should be `diag(1 − z, 1)D(z) = H'Θ(z)H_η` (`coi_part3_Dz`, `coi_part3_Dz_printed_false`).
  Instance: `coi_part3_instance`.
* Theorem 16.18 for the finite-order VECM (16.23) (`theorem_16_18`, departure from the book's
  VAR(∞)), from `granger_var` with `Φ(1) = −αβ'`, `B = −α`, `A = β`, `ζ_s = Γ_s`; the levels
  coefficients of a VECM (`coi_vecmPhi`, `coi_vecm_iff_var`); instance `theorem_16_18_instance`
  (`β = (1, −1)'`).
* §16.18, trend models 2, 4, 5 (`coi_trend_model2`, `coi_trend_model4`, `coi_trend_model5`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory Matrix Finset PowerSeries Hayashi.Cointegration
open Econometrics.ErgodicStationary

/-! ### §16.16: the VAR in levels and the mixed form -/

/-- Hansen, §16.16, (16.14)–(16.15) (p. 577), the algebraic identity behind the equivalence:
for any vectors `x_j` (`x_j = Y_{t−j}`), `Σ_{j=1}^p A_jx_j = x₁ + Σ_{s=1}^{p−1} D_s(x_s − x_{s+1})`
when `A₁ + ⋯ + A_p = I_m`, with `D_s = −(A_{s+1} + ⋯ + A_p)` (Hayashi's `vecmZeta`). -/
theorem coi_levels_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (A : ℕ → Matrix ι ι ℝ) (hA : ∑ j ∈ Ico 1 (p + 1), A j = 1) (x : ℕ → ι → ℝ) :
    ∑ j ∈ Ico 1 (p + 1), A j *ᵥ x j =
      x 1 + ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (x s - x (s + 1)) := by
  rw [vecm_identity, hA, one_mulVec]

/-- Hansen, **(16.14) ⇔ (16.15)** (p. 577): the VAR in levels
`Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + e_t` holds at `t` iff the mixed form
`ΔY_t = AY_{t−1} + D₁ΔY_{t−1} + ⋯ + D_{p−1}ΔY_{t−p+1} + e_t` does, with `A = A₁ + ⋯ + A_p − I_m`
and `D_s = −(A_{s+1} + ⋯ + A_p)` (corollary of Hayashi's `vecm_identity`). -/
theorem eq_16_15 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (A : ℕ → Matrix ι ι ℝ)
    (Y e : ℤ → ι → ℝ) (t : ℤ) :
    Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + e t ↔
      Y t - Y (t - 1) = (∑ j ∈ Ico 1 (p + 1), A j - 1) *ᵥ Y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t := by
  have h := vecm_identity p A (fun j => Y (t - j))
  simp only [Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub] at h
  rw [h, sub_mulVec, one_mulVec]
  constructor
  · intro h'; rw [h']; abel
  · intro h'
    calc Y t = (Y t - Y (t - 1)) + Y (t - 1) := by abel
      _ = _ := by rw [h']; abel

/-- Hansen, §16.16 (p. 577): when `A₁ + ⋯ + A_p = I_m` the mixed form (16.15) has `A = 0`, i.e.
the VAR in levels (16.14) is the VAR(p−1) in differences `ΔY_t = D₁ΔY_{t−1} + ⋯ + e_t`. -/
theorem coi_levels_iff_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (A : ℕ → Matrix ι ι ℝ) (hA : ∑ j ∈ Ico 1 (p + 1), A j = 1) (Y e : ℤ → ι → ℝ) (t : ℤ) :
    Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + e t ↔
      Y t - Y (t - 1) = ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t := by
  rw [eq_16_15, hA, sub_self, zero_mulVec, zero_add]

/-! ### VAR coefficients of a VECM -/

/-- The partial sums `G_0 = −(I + Π)`, `G_s = Γ_s` (`1 ≤ s < p`), `G_s = 0` (`s ≥ p`) whose
differences are the levels coefficients of the VECM `ΔY_t = ΠY_{t−1} + Σ_{s<p} Γ_sΔY_{t−s} + ⋯`. -/
def coi_vecmG {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ)
    (s : ℕ) : Matrix ι ι ℝ :=
  if s = 0 then -(1 + Pm) else if s < p then Γ s else 0

/-- The VAR-in-levels coefficients of the VECM: `A_j = G_j − G_{j−1}`, i.e. `A₁ = I + Π + Γ₁`,
`A_j = Γ_j − Γ_{j−1}`, `A_p = −Γ_{p−1}`. -/
def coi_vecmPhi {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ)
    (j : ℕ) : Matrix ι ι ℝ :=
  coi_vecmG p Pm Γ j - coi_vecmG p Pm Γ (j - 1)

/-- Telescoping: `A_{s+1} + ⋯ + A_{s+n} = G_{s+n} − G_s`. -/
theorem coi_vecmPhi_tail {ι : Type*} [DecidableEq ι] (p : ℕ) (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) (s n : ℕ) :
    ∑ i ∈ Ico (s + 1) (s + 1 + n), coi_vecmPhi p Pm Γ i =
      coi_vecmG p Pm Γ (s + n) - coi_vecmG p Pm Γ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s + 1 + (n + 1) = s + 1 + n + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih,
      coi_vecmPhi, show s + 1 + n - 1 = s + n by omega, show s + (n + 1) = s + 1 + n by omega]
    abel

/-- `A₁ + ⋯ + A_p = I + Π`. -/
theorem coi_vecmPhi_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) : ∑ i ∈ Ico 1 (p + 1), coi_vecmPhi p Pm Γ i = 1 + Pm := by
  have h := coi_vecmPhi_tail p Pm Γ 0 p
  rw [show 0 + 1 + p = p + 1 by omega, zero_add] at h
  rw [h]
  simp [coi_vecmG, show p ≠ 0 by omega]

/-- `Φ(1) = I − A₁ − ⋯ − A_p = −Π` (Hayashi's `varOne`). -/
theorem coi_vecmPhi_varOne {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    (Pm : Matrix ι ι ℝ) (Γ : ℕ → Matrix ι ι ℝ) : varOne p (coi_vecmPhi p Pm Γ) = -Pm := by
  rw [varOne, coi_vecmPhi_sum hp]
  abel

/-- The VECM coefficients of the levels VAR are recovered: `vecmZeta s = Γ_s` for
`1 ≤ s < p`. -/
theorem coi_vecmPhi_zeta {ι : Type*} [DecidableEq ι] {p : ℕ} (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) {s : ℕ} (hs : 1 ≤ s) (hsp : s < p) :
    vecmZeta p (coi_vecmPhi p Pm Γ) s = Γ s := by
  have h := coi_vecmPhi_tail p Pm Γ s (p - s)
  rw [show s + 1 + (p - s) = p + 1 by omega, show s + (p - s) = p by omega] at h
  rw [vecmZeta, h]
  simp [coi_vecmG, show s ≠ 0 by omega, show p ≠ 0 by omega, hsp]

/-- Hansen, §16.16 (p. 577): a VAR(p−1) in differences `ΔY_t = D₁ΔY_{t−1} + ⋯ +
D_{p−1}ΔY_{t−p+1} + e_t` is the VAR in levels (16.14) with `A₁ = I + D₁`, `A_j = D_j − D_{j−1}`,
`A_p = −D_{p−1}`, whose coefficients sum to `I_m`. -/
theorem eq_16_14 {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    (D : ℕ → Matrix ι ι ℝ) (Y e : ℤ → ι → ℝ) (t : ℤ) :
    ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p 0 D j = 1 ∧
      (Y t - Y (t - 1) = ∑ s ∈ Ico 1 p, D s *ᵥ (Y (t - s) - Y (t - s - 1)) + e t ↔
        Y t = ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p 0 D j *ᵥ Y (t - j) + e t) := by
  have hs := coi_vecmPhi_sum hp (0 : Matrix ι ι ℝ) D
  rw [add_zero] at hs
  refine ⟨hs, ?_⟩
  rw [coi_levels_iff_diff p _ hs]
  have hz : ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p 0 D) s *ᵥ (Y (t - s) - Y (t - s - 1)) =
      ∑ s ∈ Ico 1 p, D s *ᵥ (Y (t - s) - Y (t - s - 1)) :=
    Finset.sum_congr rfl fun s hs' => by
      rw [coi_vecmPhi_zeta 0 D (Finset.mem_Ico.1 hs').1 (Finset.mem_Ico.1 hs').2]
  rw [hz]

/-- Hansen, (16.23) (p. 586) and the VECM of Theorem 16.18 (p. 582): the VECM
`ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` holds at `t` iff the VAR in
levels `Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + a + e_t` does, with `A = coi_vecmPhi p (αβ') Γ`. -/
theorem coi_vecm_iff_var {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ℕ}
    (hp : 1 ≤ p) (α β : Matrix ι κ ℝ) (Γ : ℕ → Matrix ι ι ℝ) (a : ι → ℝ) (Y e : ℤ → ι → ℝ)
    (t : ℤ) :
    Y t - Y (t - 1) = α *ᵥ (βᵀ *ᵥ Y (t - 1)) +
        ∑ s ∈ Ico 1 p, Γ s *ᵥ (Y (t - s) - Y (t - s - 1)) + a + e t ↔
      Y t = ∑ j ∈ Ico 1 (p + 1), coi_vecmPhi p (α * βᵀ) Γ j *ᵥ Y (t - j) + (a + e t) := by
  have h := eq_16_15 p (coi_vecmPhi p (α * βᵀ) Γ) Y (fun t => a + e t) t
  rw [Iff.comm, h, coi_vecmPhi_sum hp, add_sub_cancel_left, mulVec_mulVec, add_assoc _ a]
  have hz : ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p (α * βᵀ) Γ) s *ᵥ
      (Y (t - s) - Y (t - s - 1)) = ∑ s ∈ Ico 1 p, Γ s *ᵥ (Y (t - s) - Y (t - s - 1)) :=
    Finset.sum_congr rfl fun s hs' => by
      rw [coi_vecmPhi_zeta _ Γ (Finset.mem_Ico.1 hs').1 (Finset.mem_Ico.1 hs').2]
  rw [hz]

/-! ### Definition 16.5 and Theorem 16.17, part 1 -/

/-- Hansen, **Definition 16.5** (p. 579), through the linear-process characterisation used in
the proof of Theorem 16.17, part 1 (p. 594): for `ΔY_t = θ + Θ(L)e_t` with long-run impact
`Θ(1) = Θ1`, the `m × r` matrix `β` (with complement `β⊥`) is a matrix of cointegrating vectors iff
`β'Θ(1) = 0` (`β'Y_t` has no stochastic trend), `β'θ = 0` (no linear trend) and `β⊥'Θ(1)` has
full row rank `m − r` (`β⊥'ΔY_t` has positive definite long-run variance). -/
def coi_IsCoint {ι κ μ : Type*} [Fintype ι] [Fintype μ] (θ : ι → ℝ) (Θ1 : Matrix ι ι ℝ)
    (β : Matrix ι κ ℝ) (βp : Matrix ι μ ℝ) : Prop :=
  βᵀ * Θ1 = 0 ∧ βᵀ *ᵥ θ = 0 ∧ (βpᵀ * Θ1).rank = Fintype.card μ

/-- Hansen, p. 594: `η = Θ(1)'β⊥(β⊥'β⊥)⁻¹`. -/
noncomputable def coi_eta {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (Θ1 : Matrix ι ι ℝ) : Matrix ι μ ℝ :=
  Θ1ᵀ * βp * (βpᵀ * βp)⁻¹

/-- Hansen, p. 594: `γ = (β⊥'β⊥)⁻¹β⊥'θ`. -/
noncomputable def coi_gamma {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (θ : ι → ℝ) : μ → ℝ :=
  (βpᵀ * βp)⁻¹ *ᵥ (βpᵀ *ᵥ θ)

/-- The projection identity `β(β'β)⁻¹β' + β⊥(β⊥'β⊥)⁻¹β⊥' = I_m` for `[β, β⊥]` square with
`β'β⊥ = 0` and both of full column rank (from Hayashi's `gr_rows_inv`). -/
theorem coi_proj {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ}
    (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ) (hββp : βᵀ * βp = 0) :
    β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ = 1 := by
  have h := (gr_rows_inv e hβ hβp hββp).2
  rwa [fromCols_mul_fromRows] at h

/-- `η' = (β⊥'β⊥)⁻¹β⊥'Θ(1)`. -/
theorem coi_eta_transpose {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (βp : Matrix ι μ ℝ) (Θ1 : Matrix ι ι ℝ) :
    (coi_eta βp Θ1)ᵀ = (βpᵀ * βp)⁻¹ * βpᵀ * Θ1 := by
  simp only [coi_eta, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

/-- Hansen, **Theorem 16.17**, part 1 (p. 580; proof pp. 594–595): if `β` is a matrix of
cointegrating vectors (Definition 16.5, `coi_IsCoint`), then `Θ(1) = β⊥η'` and `θ = β⊥γ` with
`η = Θ(1)'β⊥(β⊥'β⊥)⁻¹` and `γ = (β⊥'β⊥)⁻¹β⊥'θ`, and `η` (`m × (m − r)`) and `Θ(1)` have rank
`m − r`. -/
theorem theorem_16_17_part1 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ}
    {βp : Matrix ι μ ℝ} (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ)
    (hββp : βᵀ * βp = 0) {θ : ι → ℝ} {Θ1 : Matrix ι ι ℝ} (hc : coi_IsCoint θ Θ1 β βp) :
    Θ1 = βp * (coi_eta βp Θ1)ᵀ ∧ θ = βp *ᵥ coi_gamma βp θ ∧
      (coi_eta βp Θ1).rank = Fintype.card μ ∧ Θ1.rank = Fintype.card μ := by
  classical
  obtain ⟨h1, h2, h3⟩ := hc
  have hP := coi_proj e hβ hβp hββp
  have hΘ : Θ1 = βp * (coi_eta βp Θ1)ᵀ := by
    rw [coi_eta_transpose]
    calc Θ1 = 1 * Θ1 := (Matrix.one_mul _).symm
      _ = (β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ) * Θ1 := by rw [hP]
      _ = β * (βᵀ * β)⁻¹ * (βᵀ * Θ1) + βp * ((βpᵀ * βp)⁻¹ * βpᵀ * Θ1) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_zero, zero_add]
  have hθ : θ = βp *ᵥ coi_gamma βp θ := by
    calc θ = (1 : Matrix ι ι ℝ) *ᵥ θ := (one_mulVec θ).symm
      _ = (β * (βᵀ * β)⁻¹ * βᵀ + βp * (βpᵀ * βp)⁻¹ * βpᵀ) *ᵥ θ := by rw [hP]
      _ = (β * (βᵀ * β)⁻¹) *ᵥ (βᵀ *ᵥ θ) + βp *ᵥ coi_gamma βp θ := by
        simp only [add_mulVec, mulVec_mulVec, coi_gamma, Matrix.mul_assoc]
      _ = _ := by rw [h2, mulVec_zero, zero_add]
  have hr : Fintype.card μ ≤ (coi_eta βp Θ1).rank :=
    calc Fintype.card μ = (βpᵀ * Θ1).rank := h3.symm
      _ = (βpᵀ * βp * (coi_eta βp Θ1)ᵀ).rank := by rw [Matrix.mul_assoc, ← hΘ]
      _ ≤ (coi_eta βp Θ1)ᵀ.rank := rank_mul_le_right _ _
      _ = _ := rank_transpose _
  have hr' : (coi_eta βp Θ1).rank ≤ Fintype.card μ := rank_le_card_width _
  refine ⟨hΘ, hθ, le_antisymm hr' hr, le_antisymm ?_ ?_⟩
  · calc Θ1.rank = (βp * (coi_eta βp Θ1)ᵀ).rank := by rw [← hΘ]
      _ ≤ (coi_eta βp Θ1)ᵀ.rank := rank_mul_le_right _ _
      _ = (coi_eta βp Θ1).rank := rank_transpose _
      _ ≤ _ := hr'
  · rw [← h3]; exact rank_mul_le_right _ _

/-! ### Theorem 16.17, part 2: the Beveridge–Nelson decomposition (16.17) -/

/-- Hansen, **Theorem 16.17**, part 2, **(16.17)** (p. 580; proof p. 595): for the cointegrated
I(1) system `Y_t = Y₀ + θt + ΔY₁ + ⋯` with `ΔY_t − θ = Θ(L)e_t`, almost surely, for all `t ≥ 0`,
`Y_t = β⊥(γt + η'S_t) + U_t + V₀` with `S_t = e₁ + ⋯ + e_t`, `U_t = Θ*(L)e_t` and
`V₀ = Y₀ − U₀`. From Hayashi's (10.1.16) (`eq_10_1_16`) and part 1. -/
theorem theorem_16_17_part2 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ι ≃ κ ⊕ μ) {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ}
    (hβ : β.rank = Fintype.card κ) (hβp : βp.rank = Fintype.card μ) (hββp : βᵀ * βp = 0)
    {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε)
    (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P) {Θ : Matrix ι ι ℝ⟦X⟧}
    (hΘ : LagOneSummable Θ) (θ : ι → ℝ) {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + (t : ℝ) • θ + ∑ s ∈ range t, vmaPath Θ ε ((s : ℤ) + 1) ω)
    (hc : coi_IsCoint θ (lagOne Θ) β βp) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = βp *ᵥ ((t : ℝ) • coi_gamma βp θ +
        (coi_eta βp (lagOne Θ))ᵀ *ᵥ ∑ s ∈ range t, ε ((s : ℤ) + 1) ω) +
      vmaPath (lagBN Θ) ε t ω + (Y 0 ω - vmaPath (lagBN Θ) ε 0 ω) := by
  classical
  obtain ⟨h1, h2, -, -⟩ := theorem_16_17_part1 e hβ hβp hββp hc
  filter_upwards [eq_10_1_16 hε hst hint hΘ θ hY] with ω hω t
  rw [hω t, mulVec_add, mulVec_smul, ← h2, mulVec_mulVec, ← h1]

/-! ### Theorem 16.17, parts 3 and 5: the partitioned inverse -/

/-- Hansen, p. 595: `D(1) = [β'Θ*(1); η']H_η` with `H_η = [η⊥, η̄]`. -/
def coi_D1 {ι κ μ : Type*} [Fintype ι] (β : Matrix ι κ ℝ) (Θs1 : Matrix ι ι ℝ)
    (η : Matrix ι μ ℝ) (ηp : Matrix ι κ ℝ) (ηb : Matrix ι μ ℝ) : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ :=
  fromRows (βᵀ * Θs1) ηᵀ * fromCols ηp ηb

/-- Hansen, Theorem 16.17, part 4 (p. 580): `α = −η⊥(β'Θ*(1)η⊥)⁻¹`. -/
noncomputable def coi_alpha {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (β : Matrix ι κ ℝ) (Θs1 : Matrix ι ι ℝ) (ηp : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  -(ηp * (βᵀ * Θs1 * ηp)⁻¹)

/-- A block upper-triangular matrix `[[P, Q], [0, R]]` with `P`, `R` nonsingular is nonsingular,
and its inverse maps `[V; 0]` to `[P⁻¹V; 0]`. -/
theorem coi_blockTri_solve {κ μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {Pk : Matrix κ κ ℝ} (Q : Matrix κ μ ℝ) {R : Matrix μ μ ℝ} (hP : Pk.det ≠ 0)
    (hR : R.det ≠ 0) (V : Matrix κ ν ℝ) :
    (fromBlocks Pk Q 0 R).det ≠ 0 ∧
      (fromBlocks Pk Q 0 R)⁻¹ * fromRows V (0 : Matrix μ ν ℝ) =
        fromRows (Pk⁻¹ * V) (0 : Matrix μ ν ℝ) := by
  have hdet : (fromBlocks Pk Q 0 R).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hP hR
  refine ⟨hdet, ?_⟩
  have hM : fromBlocks Pk Q 0 R * fromRows (Pk⁻¹ * V) (0 : Matrix μ ν ℝ) =
      fromRows V (0 : Matrix μ ν ℝ) := by
    rw [fromBlocks_mul_fromRows, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit hP)]
    simp
  rw [← hM]
  exact nonsing_inv_mul_cancel_left _ _ (Ne.isUnit hdet)

/-- `D(1) = [[β'Θ*(1)η⊥, β'Θ*(1)η̄], [0, η'η̄]]` when `η'η⊥ = 0` (Hansen, p. 595). -/
theorem coi_D1_eq {ι κ μ : Type*} [Fintype ι] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ}
    {η : Matrix ι μ ℝ} {ηp : Matrix ι κ ℝ} (ηb : Matrix ι μ ℝ) (hηp : ηᵀ * ηp = 0) :
    coi_D1 β Θs1 η ηp ηb = fromBlocks (βᵀ * Θs1 * ηp) (βᵀ * Θs1 * ηb) 0 (ηᵀ * ηb) := by
  rw [coi_D1, fromRows_mul_fromCols, hηp]

/-- The partitioned-inverse step of Hansen's proof of Theorem 16.17, parts 3 and 5 (p. 596):
`H_ηD(1)⁻¹[V; 0] = η⊥(β'Θ*(1)η⊥)⁻¹V` for any `V`. -/
theorem coi_partitioned {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) (V : Matrix κ ν ℝ) :
    (coi_D1 β Θs1 η ηp ηb).det ≠ 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows V (0 : Matrix μ ν ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * V := by
  rw [coi_D1_eq ηb hηp]
  obtain ⟨hd, hs⟩ := coi_blockTri_solve (βᵀ * Θs1 * ηb) hP hR V
  refine ⟨hd, ?_⟩
  rw [Matrix.mul_assoc, hs, fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

/-- Hansen, **Theorem 16.17**, part 3 (p. 580; proof pp. 595–596), the algebraic core: if
`η'η⊥ = 0`, `β'Θ*(1)η⊥` is nonsingular (condition (b)) and `η'η̄` is nonsingular, then `D(1)` is
nonsingular and `A(1) = H_ηD(1)⁻¹[β'; 0] = η⊥(β'Θ*(1)η⊥)⁻¹β' = −αβ'` with
`α = −η⊥(β'Θ*(1)η⊥)⁻¹`. (The book's statement has the opposite sign,
`theorem_16_17_part3_printed_false`.) -/
theorem theorem_16_17_part3 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) :
    (coi_D1 β Θs1 η ηp ηb).det ≠ 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows βᵀ (0 : Matrix μ ι ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * βᵀ ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows βᵀ (0 : Matrix μ ι ℝ) =
        -(coi_alpha β Θs1 ηp * βᵀ) := by
  obtain ⟨hd, h⟩ := coi_partitioned hηp hP hR βᵀ
  refine ⟨hd, h, ?_⟩
  rw [h, coi_alpha, Matrix.neg_mul, neg_neg]

/-- Hansen, **Theorem 16.17**, part 5 (p. 580; proof p. 596): with `θ = 0`, `γ = 0` and the
intercept is `a = H_ηD(1)⁻¹[µ; 0] = η⊥(β'Θ*(1)η⊥)⁻¹µ = −αµ`, so `a` lies in the column space of
`α` (`a = α(−µ)`). The book's last step "`= αµ`" is a sign slip
(`theorem_16_17_part5_printed_false`). -/
theorem theorem_16_17_part5 {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] {β : Matrix ι κ ℝ} {Θs1 : Matrix ι ι ℝ} {η : Matrix ι μ ℝ}
    {ηp : Matrix ι κ ℝ} {ηb : Matrix ι μ ℝ} (hηp : ηᵀ * ηp = 0)
    (hP : (βᵀ * Θs1 * ηp).det ≠ 0) (hR : (ηᵀ * ηb).det ≠ 0) (βp : Matrix ι μ ℝ)
    (mu : Matrix κ ν ℝ) :
    coi_gamma βp 0 = 0 ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows mu (0 : Matrix μ ν ℝ) =
        ηp * (βᵀ * Θs1 * ηp)⁻¹ * mu ∧
      fromCols ηp ηb * (coi_D1 β Θs1 η ηp ηb)⁻¹ * fromRows mu (0 : Matrix μ ν ℝ) =
        coi_alpha β Θs1 ηp * (-mu) := by
  obtain ⟨-, h⟩ := coi_partitioned hηp hP hR mu
  refine ⟨by simp [coi_gamma], h, ?_⟩
  rw [h, coi_alpha, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-! ### Theorem 16.17: a concrete instance and the printed signs -/

/-- `u = (1, 0)'`. -/
def coi_u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `v = (0, 1)'`. -/
def coi_v : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- `u'u = 1`. -/
theorem coi_uu : coi_uᵀ * coi_u = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, Matrix.mul_apply, Fin.sum_univ_two]

/-- `v'v = 1`. -/
theorem coi_vv : coi_vᵀ * coi_v = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- `v'u = 0`. -/
theorem coi_vu : coi_vᵀ * coi_u = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- `u'v = 0`. -/
theorem coi_uv : coi_uᵀ * coi_v = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two]

/-- The hypotheses of Theorem 16.17, parts 3 and 5, are jointly satisfiable: `m = 2`, `r = 1`,
`β = η⊥ = (1, 0)'`, `β⊥ = η = η̄ = (0, 1)'`, `Θ*(1) = I₂` (so `Θ(1) = β⊥η'` has rank 1,
`β'Θ*(1)η⊥ = 1`, `η'η̄ = 1`); then `α = −(1, 0)'`. -/
theorem coi_part3_instance :
    coi_vᵀ * coi_u = 0 ∧ (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * coi_u).det ≠ 0 ∧
      (coi_vᵀ * coi_v).det ≠ 0 ∧ coi_alpha coi_u 1 coi_u = -coi_u := by
  refine ⟨coi_vu, by simp [coi_uu], by simp [coi_vv], ?_⟩
  simp [coi_alpha, coi_uu]

/-- Hansen, Theorem 16.17, part 3 (p. 580), **printed sign refuted**: the statement gives
`A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'`, but the proof (p. 596) computes `A(1) = H_ηD(1)⁻¹[β'; 0] =
+η⊥(β'Θ*(1)η⊥)⁻¹β'` (`theorem_16_17_part3`); they differ whenever `A(1) ≠ 0`, e.g. in
`coi_part3_instance`. -/
theorem theorem_16_17_part3_printed_false :
    fromCols coi_u coi_v * (coi_D1 coi_u 1 coi_v coi_u coi_v)⁻¹ *
        fromRows coi_uᵀ (0 : Matrix (Fin 1) (Fin 2) ℝ) ≠
      -(coi_u * (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * coi_u)⁻¹ * coi_uᵀ) := by
  obtain ⟨h0, hP, hR, -⟩ := coi_part3_instance
  rw [(theorem_16_17_part3 h0 hP hR).2.1, Matrix.mul_one, coi_uu, inv_one, Matrix.mul_one]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [coi_u, Matrix.mul_apply, vecMul, dotProduct] at h00

/-- Hansen, Theorem 16.17, part 5 (p. 596), **printed sign refuted**: the proof ends
"`a = η⊥(β'Θ*(1)η⊥)⁻¹µ = αµ`", but with `α = −η⊥(β'Θ*(1)η⊥)⁻¹` (part 4) the intercept is
`−αµ` (`theorem_16_17_part5`); in `coi_part3_instance` with `µ = 1` it is `(1, 0)' ≠ αµ`. -/
theorem theorem_16_17_part5_printed_false :
    fromCols coi_u coi_v * (coi_D1 coi_u 1 coi_v coi_u coi_v)⁻¹ *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠
      coi_alpha coi_u 1 coi_u * (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨h0, hP, hR, hα⟩ := coi_part3_instance
  rw [(theorem_16_17_part5 h0 hP hR coi_v (1 : Matrix (Fin 1) (Fin 1) ℝ)).2.2, hα]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [coi_u] at h00

/-- Hansen, proof of Theorem 16.17, part 3 (p. 595), the relation between `D(z)` and `Θ(z)`,
corrected: with `[β, β⊥]` orthonormal and `Θ(z) = β⊥η' + Θ*(z)(1 − z)`,
`diag((1 − z)I_r, I_{m−r}) D(z) = H'Θ(z)H_η` where
`D(z) = [β'Θ*(z); η' + β⊥'Θ*(z)(1 − z)]H_η`. The book prints `D(z) = diag(1 − z, 1)HΘ(z)H_η`
(`coi_part3_Dz_printed_false`); the conclusion drawn (roots of `det D(z)` with `z ≠ 1` are roots
of `det Θ(z)`) holds for the corrected relation. -/
theorem coi_part3_Dz {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {β : Matrix ι κ ℝ} {βp : Matrix ι μ ℝ} (hββp : βᵀ * βp = 0)
    (hβpβp : βpᵀ * βp = 1) (z : ℝ) (Θs : Matrix ι ι ℝ) (η : Matrix ι μ ℝ) (ηp : Matrix ι κ ℝ)
    (ηb : Matrix ι μ ℝ) :
    fromBlocks ((1 - z) • (1 : Matrix κ κ ℝ)) 0 0 1 *
        (fromRows (βᵀ * Θs) (ηᵀ + (1 - z) • (βpᵀ * Θs)) * fromCols ηp ηb) =
      fromRows βᵀ βpᵀ * (βp * ηᵀ + (1 - z) • Θs) * fromCols ηp ηb := by
  have hL : fromBlocks ((1 - z) • (1 : Matrix κ κ ℝ)) 0 0 1 *
      fromRows (βᵀ * Θs) (ηᵀ + (1 - z) • (βpᵀ * Θs)) =
        fromRows ((1 - z) • (βᵀ * Θs)) (ηᵀ + (1 - z) • (βpᵀ * Θs)) := by
    rw [fromBlocks_mul_fromRows]; simp
  have hR : fromRows βᵀ βpᵀ * (βp * ηᵀ + (1 - z) • Θs) =
      fromRows ((1 - z) • (βᵀ * Θs)) (ηᵀ + (1 - z) • (βpᵀ * Θs)) := by
    rw [fromRows_mul]
    congr 1
    · simp [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hββp]
    · simp [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hβpβp]
  rw [← Matrix.mul_assoc, hL, hR]

/-- Hansen, p. 595, the printed relation `D(z) = diag(1 − z, 1)H'Θ(z)H_η` is false: in the
instance `β = η⊥ = (1, 0)'`, `β⊥ = η = η̄ = (0, 1)'`, `Θ*(z) = I₂` at `z = 1/2` the `(1, 1)`
entries are `1` and `1/4`. -/
theorem coi_part3_Dz_printed_false :
    fromRows (coi_uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (coi_vᵀ + (1 - 1 / 2 : ℝ) • (coi_vᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        fromCols coi_u coi_v ≠
      fromBlocks ((1 - 1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 *
        (fromRows coi_uᵀ coi_vᵀ *
          (coi_v * coi_vᵀ + (1 - 1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          fromCols coi_u coi_v) := by
  rw [← coi_part3_Dz coi_uv coi_vv (1 / 2) 1 coi_v coi_u coi_v]
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  norm_num [coi_u, coi_v, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Theorem 16.17, part 4: the error-correction form -/

/-- Hansen, **Theorem 16.17**, part 4 (p. 580; proof p. 596), the lag-polynomial identity: if
`A(z) = A(1) + A*(z)(1 − z)` (Beveridge–Nelson) and `A(1) = −αβ'`, then
`A(z) = I_m(1 − z) − αβ'z − (I_m + αβ' − A*(z))(1 − z)`, in any matrix ring over a commutative
ring containing `z` (e.g. polynomials or power series, `z = L`). -/
theorem theorem_16_17_part4 {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι]
    [Fintype κ] (z : R) (Az A1 As : Matrix ι ι R) (α β : Matrix ι κ R)
    (hBN : Az = A1 + (1 - z) • As) (h1 : A1 = -(α * βᵀ)) :
    Az = (1 - z) • (1 : Matrix ι ι R) - z • (α * βᵀ) - (1 - z) • (1 + α * βᵀ - As) := by
  rw [hBN, h1]
  module

/-- Hansen, **Theorem 16.17**, part 4, (16.19) (p. 580), for a finite-order VAR
`Y_t = A₁Y_{t−1} + ⋯ + A_pY_{t−p} + a + e_t` with `I − A₁ − ⋯ − A_p = −αβ'`: the error-correction
form `ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` with
`Γ_s = −(A_{s+1} + ⋯ + A_p)` (Hayashi's (10.2.25), `eq_10_2_25`). -/
theorem theorem_16_17_part4_vecm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : ℕ → Matrix ι ι ℝ) {α β : Matrix ι κ ℝ} (h1 : varOne p A = -(α * βᵀ))
    {Y e : ℤ → ι → ℝ} (a : ι → ℝ)
    (hvar : ∀ t, Y t = ∑ j ∈ Ico 1 (p + 1), A j *ᵥ Y (t - j) + a + e t) (t : ℤ) :
    Y t - Y (t - 1) = α *ᵥ (βᵀ *ᵥ Y (t - 1)) +
      ∑ s ∈ Ico 1 p, vecmZeta p A s *ᵥ (Y (t - s) - Y (t - s - 1)) + a + e t := by
  have h := eq_10_2_25 p A (ξ := Y) (ε := fun t => a + e t)
    (fun t => by rw [hvar t, add_assoc]) t
  rw [h, h1, neg_mulVec, neg_neg, ← mulVec_mulVec, add_assoc _ a]

/-! ### Theorem 16.18 -/

/-- Hansen, **Theorem 16.18** (Granger representation theorem, part II, p. 582; proof
pp. 596–597), for the finite-order VECM
`ΔY_t = αβ'Y_{t−1} + Γ₁ΔY_{t−1} + ⋯ + Γ_{p−1}ΔY_{t−p+1} + a + e_t` (equivalently the levels VAR
with `A = coi_vecmPhi p (αβ') Γ`, `coi_vecm_iff_var`), as a corollary of Hayashi's `granger_var`
with `Φ(1) = −αβ'` (`B = −α`, `A = β`, `B⊥ = α⊥`, `A⊥ = β⊥`, `ζ_s = Γ_s`): if `α`, `β`
(`m × r`) and `α⊥`, `β⊥` have full column rank with `α'α⊥ = 0`, `β'β⊥ = 0`, (a) every root of
`det A(z) = 0` is `z = 1` or has `|z| ≥ 1 + δ`, and (c) `α⊥'(I_m − Γ(1))β⊥` is nonsingular
(`Γ(1) = Γ₁ + ⋯ + Γ_{p−1}`; (b) is automatic), then `ΔY_t = Ψ(L)(a + e_t)` with
`A(L)Ψ(L) = (1 − L)I`, the cointegrating space is the column space of `β`, the cointegration
rank is `r`, and `β` is a matrix of cointegrating vectors in the sense of Definition 16.5
(`coi_IsCoint`) for every intercept `a`. -/
theorem theorem_16_18 {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype μ] [DecidableEq μ] (e : ι ≃ κ ⊕ μ) {p : ℕ} (hp : 1 ≤ p) (Γ : ℕ → Matrix ι ι ℝ)
    {α β : Matrix ι κ ℝ} {αp βp : Matrix ι μ ℝ} (hα : α.rank = Fintype.card κ)
    (hβ : β.rank = Fintype.card κ) (hαp : αp.rank = Fintype.card μ)
    (hβp : βp.rank = Fintype.card μ) (hααp : αᵀ * αp = 0) (hββp : βᵀ * βp = 0)
    (hroots : ∃ δ > 0, ∀ z : ℂ, (1 - ∑ j ∈ Ico 1 (p + 1),
      z ^ j • (coi_vecmPhi p (α * βᵀ) Γ j).map Complex.ofRealHom).det = 0 →
        z = 1 ∨ 1 + δ ≤ ‖z‖)
    (hc : (αpᵀ * (1 - ∑ s ∈ Ico 1 p, Γ s) * βp).det ≠ 0) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      (varLag p (coi_vecmPhi p (α * βᵀ) Γ)).map
          (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      LagGeom Ψ ∧ LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧
      (lagOne Ψ).rank = Fintype.card μ ∧ cointRank (lagOne Ψ) = Fintype.card κ ∧
      (∀ a : ι → ℝ, a ᵥ* lagOne Ψ = 0 ↔ ∃ c, β *ᵥ c = a) ∧
      ∀ a0 : ι → ℝ, coi_IsCoint (lagOne Ψ *ᵥ a0) (lagOne Ψ) β βp := by
  classical
  have hnα : (-α).rank = Fintype.card κ := by
    rw [← rank_transpose_mul_self, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      rank_transpose_mul_self, hα]
  have hBBp : (-α)ᵀ * αp = 0 := by rw [transpose_neg, Matrix.neg_mul, hααp, neg_zero]
  have hred : varOne p (coi_vecmPhi p (α * βᵀ) Γ) = -α * βᵀ := by
    rw [coi_vecmPhi_varOne hp, Matrix.neg_mul]
  have hroots' : ∀ z : ℂ, (1 - ∑ j ∈ Ico 1 (p + 1),
      z ^ j • (coi_vecmPhi p (α * βᵀ) Γ j).map Complex.ofRealHom).det = 0 →
        z = 1 ∨ 1 < ‖z‖ := by
    obtain ⟨δ, hδ, h⟩ := hroots
    intro z hz
    rcases h z hz with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  have hG : (αpᵀ * (1 - ∑ s ∈ Ico 1 p, vecmZeta p (coi_vecmPhi p (α * βᵀ) Γ) s) * βp).det ≠ 0 := by
    rw [Finset.sum_congr rfl fun s hs => coi_vecmPhi_zeta (α * βᵀ) Γ (Finset.mem_Ico.1 hs).1
      (Finset.mem_Ico.1 hs).2]
    exact hc
  obtain ⟨Ψ, h1, -, h3, h4, h5, h6, h7, h8⟩ := granger_var e p (coi_vecmPhi p (α * βᵀ) Γ)
    (A := β) (B := -α) (Ap := βp) (Bp := αp) hβ hnα hβp hαp hββp hBBp hred hroots' hG
  have hβΨ : βᵀ * lagOne Ψ = 0 := by
    ext k l
    have hk := (h8 (fun i => β i k)).2 ⟨Pi.single k 1, by
      ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩
    have := congrFun hk l
    simpa [vecMul, dotProduct, Matrix.mul_apply] using this
  have hrank : (βpᵀ * lagOne Ψ).rank = Fintype.card μ := by
    have hk := coint_rank_add_leftKer (βpᵀ * lagOne Ψ)
    have hbot : leftKer (βpᵀ * lagOne Ψ) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
      rw [mem_leftKer, ← vecMul_vecMul, vecMul_transpose] at ha
      obtain ⟨c, hc'⟩ := (h8 (βp *ᵥ a)).1 ha
      have hc0 : c = 0 := by
        refine eq_zero_of_mulVec_eq_zero (gr_gram_det hβ) ?_
        rw [← mulVec_mulVec, hc', mulVec_mulVec, hββp, zero_mulVec]
      rw [hc0, mulVec_zero] at hc'
      refine eq_zero_of_mulVec_eq_zero (gr_gram_det hβp) ?_
      rw [← mulVec_mulVec, ← hc', mulVec_zero]
    rw [hbot, finrank_bot, add_zero] at hk
    exact hk
  refine ⟨Ψ, h1, h3, h4, h5, h6, h7, h8, fun a0 => ⟨hβΨ, ?_, hrank⟩⟩
  rw [mulVec_mulVec, hβΨ, zero_mulVec]

/-- `A₁ = I + Π` for `p = 1`. -/
theorem coi_vecmPhi_one {ι : Type*} [DecidableEq ι] (Pm : Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι ι ℝ) : coi_vecmPhi 1 Pm Γ 1 = 1 + Pm := by
  simp [coi_vecmPhi, coi_vecmG]

/-- The hypotheses of Theorem 16.18 are jointly satisfiable (Hansen's interest-rate example,
p. 579, `β = (1, −1)'`): `m = 2`, `p = 1`, `α = (−1, 0)'`, `β = (1, −1)'`, `α⊥ = (0, 1)'`,
`β⊥ = (1, 1)'`, so `A₁ = I + αβ' = [[0, 1], [0, 1]]` (Hayashi's Example 10.4 with `γ = 1`),
`det A(z) = 1 − z` and `α⊥'β⊥ = 1`: the system is cointegrated with rank `1` and cointegrating
space spanned by `(1, −1)'`. -/
theorem theorem_16_18_instance :
    ∃ Ψ : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧,
      LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧ cointRank (lagOne Ψ) = 1 ∧
      ∀ a : Fin 2 → ℝ, a ᵥ* lagOne Ψ = 0 ↔
        ∃ c, (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c = a := by
  have hΦ : coi_vecmPhi 1 ((!![-1; 0] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) 0 1 =
      !![0, 1; 0, 1] := by
    rw [coi_vecmPhi_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct]
  obtain ⟨Ψ, -, -, h4, h5, -, h7, h8, -⟩ := theorem_16_18 (finSumFinEquiv (m := 1) (n := 1)).symm
    le_rfl 0 (α := !![-1; 0]) (β := !![1; -1]) (αp := !![0; 1]) (βp := !![1; 1])
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]))
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    ⟨1, one_pos, fun z hz => by
      left
      have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
      rw [hI, Finset.sum_singleton, hΦ, Matrix.det_fin_two] at hz
      have h1 : (1 : ℂ) = z := by simpa [sub_eq_zero] using hz
      exact h1.symm⟩
    (by
      have hI : Ico 1 1 = (∅ : Finset ℕ) := rfl
      rw [hI, Finset.sum_empty, sub_zero, Matrix.mul_one]
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨Ψ, h4, h5, h7, h8⟩

/-! ### §16.18: the role of intercept and trend -/

/-- Hansen, §16.18, Trend Model 2 (p. 582): the restricted intercept
`α(β'Y_{t−1} + µ) = αβ'Y_{t−1} + αµ` is an unrestricted intercept `a = αµ` in the column space
of `α`. -/
theorem coi_trend_model2 {ι κ : Type*} [Fintype ι] [Fintype κ] (α β : Matrix ι κ ℝ)
    (y : ι → ℝ) (mu : κ → ℝ) : α *ᵥ (βᵀ *ᵥ y + mu) = α *ᵥ (βᵀ *ᵥ y) + α *ᵥ mu :=
  mulVec_add _ _ _

/-- Hansen, §16.18, Trend Model 4 (p. 583): the restricted trend
`α(β'Y_{t−1} + µt) = αβ'Y_{t−1} + (αµ)t`. -/
theorem coi_trend_model4 {ι κ : Type*} [Fintype ι] [Fintype κ] (α β : Matrix ι κ ℝ)
    (y : ι → ℝ) (mu : κ → ℝ) (t : ℝ) :
    α *ᵥ (βᵀ *ᵥ y + t • mu) = α *ᵥ (βᵀ *ᵥ y) + t • (α *ᵥ mu) := by
  rw [mulVec_add, mulVec_smul]

/-- Hansen, §16.18, Trend Model 5 (p. 583): an unrestricted trend in the differences induces a
quadratic trend in the levels, `Σ_{s=1}^t (a + bs) = at + b·t(t + 1)/2`. -/
theorem coi_trend_model5 {ι : Type*} (a b : ι → ℝ) (t : ℕ) :
    ∑ s ∈ Icc 1 t, (a + (s : ℝ) • b) = (t : ℝ) • a + ((t : ℝ) * (t + 1) / 2) • b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

end Hansen.NonStationaryTimeSeries
