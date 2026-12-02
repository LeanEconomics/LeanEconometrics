/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYCointegration.LagSeries
import HAYCointegration.CointRank
import EMFErgodicStationary.Stationary

/-!
# Vector I(1) systems and the multivariate Beveridge–Nelson decomposition

Hayashi, *Econometrics* (2000), §10.1, pp. 625–630, and the triangular representation of §10.2,
pp. 634–635 and p. 650.

The zero-mean VMA `u_t = Ψ(L)ε_t` (10.1.1) is evaluated pathwise (`vmaPath`): its `k`-th
element is `Σ_ℓ Σ_j Ψ_{j,kℓ} ε_{t−j,ℓ}`, Ch 9's almost surely convergent series `asFilt` in each
coordinate. With a strictly stationary innovation process with integrable coordinates and
one-summable `Ψ(L)` (10.1.3):

* **(10.1.15)** `u_t = Ψ(1)ε_t + η_t − η_{t−1}`, `η_t = α(L)ε_t`, almost surely for all `t`
  (`eq_10_1_15`; entrywise Ch 9's `eq_9_2_6_ae`), with `η` strictly stationary in each
  coordinate (Ch 9's `prop_9_1_eta`);
* **(10.1.16)** for the I(1) system `y_t = y₀ + δt + u₁ + ⋯ + u_t` (10.1.9)–(10.1.11):
  `y_t = δt + Ψ(1)(ε₁ + ⋯ + ε_t) + η_t + (y₀ − η₀)` (`eq_10_1_16`);
* **(10.1.19)–(10.1.21)**: `a'y_t = a'δ·t + a'Ψ(1)(ε₁ + ⋯ + ε_t) + a'η_t + a'(y₀ − η₀)`, and
  for a cointegrating `a` (`a'Ψ(1) = 0'`) the stochastic trend disappears (`eq_10_1_19`,
  `eq_10_1_21`), with `a'δ = 0` (10.1.24) also the deterministic trend (`eq_10_1_24`);
* **(10.2.3)–(10.2.4), (10.2.8)**: the cointegrating regressions `y_{1t} = Γ'y_{2t} + μ + z*_t`
  for `A = [I_h; −Γ]` (`eq_10_2_8`);
* p. 650: under (10.4.1) the cointegrating vector `(1, −γ')` is unique: `(1, −γ̃')Ψ(1) = 0'` iff
  `γ̃ = γ`, when the last `n − 1` rows of `Ψ(1)` are linearly independent (`coint_gamma_unique`).
-/

namespace Hayashi.Cointegration

open MeasureTheory ProbabilityTheory PowerSeries Finset Matrix
open Econometrics.ErgodicStationary Hayashi.UnitRoots

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, (10.1.1), p. 625: the VMA `u_t = Ψ(L)ε_t` evaluated pathwise; its `k`-th element is
`Σ_ℓ Σ_j Ψ_{j,kℓ}ε_{t−j,ℓ}` (Ch 9's series `asFilt` in each coordinate). -/
noncomputable def vmaPath (Ψ : Matrix ι ι ℝ⟦X⟧) (ε : ℤ → Ω → ι → ℝ) (t : ℤ) (ω : Ω) : ι → ℝ :=
  fun k => ∑ l, asFilt (fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) t ω

omit [Fintype ι] in
/-- The coordinates of a strictly stationary vector process are strictly stationary. -/
theorem bnv_coord_stationary [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (l : ι) :
    IsStrictlyStationary P (fun t ω => ε t ω l) :=
  stat_comp hε hst (measurable_pi_apply l)

/-- Hayashi, **(10.1.15)**, p. 628, the multivariate analogue of (9.2.6): almost surely, for all
`t`, `u_t = Ψ(1)ε_t + η_t − η_{t−1}` with `η_t = α(L)ε_t`. -/
theorem eq_10_1_15 [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P)
    {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, vmaPath Ψ ε t ω =
      lagOne Ψ *ᵥ ε t ω + vmaPath (lagBN Ψ) ε t ω - vmaPath (lagBN Ψ) ε (t - 1) ω := by
  have hcoord : ∀ l, ∀ t, Measurable (fun ω => ε t ω l) := fun l t =>
    (measurable_pi_apply l).comp (hε t)
  have h : ∀ k l, ∀ᵐ ω ∂P, ∀ t : ℤ,
      asFilt (fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) t ω =
        psiOne (fun j => coeff j (Ψ k l)) * ε t ω l +
          asFilt (bnAlpha fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) t ω -
          asFilt (bnAlpha fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) (t - 1) ω :=
    fun k l => eq_9_2_6_ae (hcoord l) (bnv_coord_stationary hε hst l) (hint l) (hΨ k l)
  have hall : ∀ᵐ ω ∂P, ∀ k l, ∀ t : ℤ,
      asFilt (fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) t ω =
        psiOne (fun j => coeff j (Ψ k l)) * ε t ω l +
          asFilt (bnAlpha fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) t ω -
          asFilt (bnAlpha fun j => coeff j (Ψ k l)) (fun s ω => ε s ω l) (t - 1) ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact h k
  filter_upwards [hall] with ω hω t
  ext k
  have hα : ∀ l, (fun j => coeff j (lagBN Ψ k l)) = bnAlpha fun j => coeff j (Ψ k l) :=
    fun l => funext fun j => by simp [lagBN, coeff_mk]
  simp only [vmaPath, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, hα, hω k,
    lagOne_apply, psiOne]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- Hayashi, **(10.1.16)**, p. 628, the multivariate Beveridge–Nelson decomposition: for the
I(1) system `y_t = y₀ + δt + u₁ + ⋯ + u_t` (10.1.11), almost surely, for all `t ≥ 0`,
`y_t = δt + Ψ(1)(ε₁ + ⋯ + ε_t) + η_t + (y₀ − η₀)`. -/
theorem eq_10_1_16 [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P)
    {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ) (δ : ι → ℝ) {y : ℕ → Ω → ι → ℝ}
    (hy : ∀ t ω, y t ω = y 0 ω + (t : ℝ) • δ + ∑ s ∈ range t, vmaPath Ψ ε ((s : ℤ) + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, y t ω = (t : ℝ) • δ + lagOne Ψ *ᵥ ∑ s ∈ range t, ε ((s : ℤ) + 1) ω +
      vmaPath (lagBN Ψ) ε t ω + (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) := by
  filter_upwards [eq_10_1_15 hε hst hint hΨ] with ω hω t
  rw [hy t ω]
  have key : ∀ n : ℕ, ∑ s ∈ range n, vmaPath Ψ ε ((s : ℤ) + 1) ω =
      lagOne Ψ *ᵥ ∑ s ∈ range n, ε ((s : ℤ) + 1) ω + vmaPath (lagBN Ψ) ε n ω -
        vmaPath (lagBN Ψ) ε 0 ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ, Matrix.mulVec_add, hω ((n : ℤ) + 1)]
      push_cast
      simp only [add_sub_cancel_right]
      abel
  rw [key t]
  abel

/-- Hayashi, **(10.1.19)**, p. 629: premultiplying (10.1.16) by `a'`. -/
theorem eq_10_1_19 [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P)
    {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ) (δ : ι → ℝ) {y : ℕ → Ω → ι → ℝ}
    (hy : ∀ t ω, y t ω = y 0 ω + (t : ℝ) • δ + ∑ s ∈ range t, vmaPath Ψ ε ((s : ℤ) + 1) ω)
    (a : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, a ⬝ᵥ y t ω = (a ⬝ᵥ δ) * t +
      (a ᵥ* lagOne Ψ) ⬝ᵥ ∑ s ∈ range t, ε ((s : ℤ) + 1) ω +
      a ⬝ᵥ vmaPath (lagBN Ψ) ε t ω + a ⬝ᵥ (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) := by
  filter_upwards [eq_10_1_16 hε hst hint hΨ δ hy] with ω hω t
  rw [hω t, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, mul_comm]

/-- Hayashi, **(10.1.20)–(10.1.21)**, p. 629: if `a'Ψ(1) = 0'`, the stochastic trend is
eliminated: `a'y_t = a'δ·t + a'η_t + a'(y₀ − η₀)`. -/
theorem eq_10_1_21 [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P)
    {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ) (δ : ι → ℝ) {y : ℕ → Ω → ι → ℝ}
    (hy : ∀ t ω, y t ω = y 0 ω + (t : ℝ) • δ + ∑ s ∈ range t, vmaPath Ψ ε ((s : ℤ) + 1) ω)
    {a : ι → ℝ} (ha : a ᵥ* lagOne Ψ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, a ⬝ᵥ y t ω = (a ⬝ᵥ δ) * t + a ⬝ᵥ vmaPath (lagBN Ψ) ε t ω +
      a ⬝ᵥ (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) := by
  filter_upwards [eq_10_1_19 hε hst hint hΨ δ hy a] with ω hω t
  rw [hω t, ha, zero_dotProduct, add_zero]

/-- Hayashi, **(10.1.23)–(10.1.24)**, p. 630: if moreover `a'δ = 0`,
`a'y_t = a'η_t + a'(y₀ − η₀)`, stationary for a suitable `y₀` (e.g. `y₀ = η₀`). -/
theorem eq_10_1_24 [IsProbabilityMeasure P] {ε : ℤ → Ω → ι → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P)
    {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ) (δ : ι → ℝ) {y : ℕ → Ω → ι → ℝ}
    (hy : ∀ t ω, y t ω = y 0 ω + (t : ℝ) • δ + ∑ s ∈ range t, vmaPath Ψ ε ((s : ℤ) + 1) ω)
    {a : ι → ℝ} (ha : a ᵥ* lagOne Ψ = 0) (hδ : a ⬝ᵥ δ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, a ⬝ᵥ y t ω = a ⬝ᵥ vmaPath (lagBN Ψ) ε t ω +
      a ⬝ᵥ (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) := by
  filter_upwards [eq_10_1_21 hε hst hint hΨ δ hy ha] with ω hω t
  rw [hω t, hδ, zero_mul, zero_add]

/-- Hayashi, **(10.2.3)–(10.2.4)** and **(10.2.8)**, pp. 634–635: the cointegrating regressions.
With the variables ordered as `y = (y₁, y₂)` (`ι = κ ⊕ μ`) and `A = [I_h; −Γ]` collecting
cointegrating vectors that also eliminate the trend (`A'Ψ(1) = 0`, `A'δ = 0`), almost surely
`y_{1t} = Γ'y_{2t} + μ + z*_t` with `μ = A'(y₀ − η₀)` and `z*_t = A'η_t`. -/
theorem eq_10_2_8 {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [IsProbabilityMeasure P]
    {ε : ℤ → Ω → κ ⊕ ν → ℝ} (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε)
    (hint : ∀ l, Integrable (fun ω => ε 0 ω l) P) {Ψ : Matrix (κ ⊕ ν) (κ ⊕ ν) ℝ⟦X⟧}
    (hΨ : LagOneSummable Ψ) (δ : κ ⊕ ν → ℝ) {y : ℕ → Ω → κ ⊕ ν → ℝ}
    (hy : ∀ t ω, y t ω = y 0 ω + (t : ℝ) • δ + ∑ s ∈ range t, vmaPath Ψ ε ((s : ℤ) + 1) ω)
    (Γ : Matrix ν κ ℝ)
    (hA : ∀ k, Sum.elim (Pi.single k 1) (fun m => -Γ m k) ᵥ* lagOne Ψ = 0)
    (hδ : ∀ k, Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ δ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ∀ k : κ, y t ω (Sum.inl k) =
      (Γᵀ *ᵥ fun m => y t ω (Sum.inr m)) k +
      Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) +
      Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ vmaPath (lagBN Ψ) ε t ω := by
  have h : ∀ k, ∀ᵐ ω ∂P, ∀ t : ℕ,
      Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ y t ω =
        Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ vmaPath (lagBN Ψ) ε t ω +
        Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ (y 0 ω - vmaPath (lagBN Ψ) ε 0 ω) :=
    fun k => eq_10_1_24 hε hst hint hΨ δ hy (hA k) (hδ k)
  have hall := (ae_all_iff.2 h)
  filter_upwards [hall] with ω hω t k
  have e := hω k t
  have hdot : Sum.elim (Pi.single k 1) (fun m => -Γ m k) ⬝ᵥ y t ω =
      y t ω (Sum.inl k) - (Γᵀ *ᵥ fun m => y t ω (Sum.inr m)) k := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec,
      Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same, one_mul, ← sub_eq_add_neg]
  rw [hdot] at e
  linarith

/-- Hayashi, p. 650: under (10.4.1), with the last `n − 1` rows `Ψ₂(1)` of `Ψ(1)` linearly
independent (`y₂` not cointegrated) and `(1, −γ')Ψ(1) = 0'`, the vector `(1, −γ̃')` is
cointegrating iff `γ̃ = γ`; for `γ̃ ≠ γ`, `y_{1t} − γ̃'y_{2t}` keeps a stochastic trend. -/
theorem coint_gamma_unique {ν : Type*} [Fintype ν] {Ψ1 : Matrix (Unit ⊕ ν) (Unit ⊕ ν) ℝ}
    (h2 : LinearIndependent ℝ fun m => Ψ1 (Sum.inr m)) {γ : ν → ℝ}
    (hγ : Sum.elim (fun _ => 1) (fun m => -γ m) ᵥ* Ψ1 = 0) (γt : ν → ℝ) :
    Sum.elim (fun _ => 1) (fun m => -γt m) ᵥ* Ψ1 = 0 ↔ γt = γ := by
  constructor
  · intro ht
    rw [Fintype.linearIndependent_iff] at h2
    have key : ∑ m, (γ m - γt m) • Ψ1 (Sum.inr m) = 0 := by
      ext j
      have e1 := congrFun ht j
      have e2 := congrFun hγ j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_unique, one_mul, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply] at e1 e2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      linarith
    funext m
    linarith [h2 _ key m]
  · rintro rfl; exact hγ

end Hayashi.Cointegration
