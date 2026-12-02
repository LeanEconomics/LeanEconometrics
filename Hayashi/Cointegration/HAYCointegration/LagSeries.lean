/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecificLimits.Normed
import HAYUnitRoots.BeveridgeNelson
import EMFErgodicStationary.Filters

/-!
# Matrix lag series, evaluation at `L = 1`, and the multivariate Beveridge–Nelson identity

Hayashi, *Econometrics* (2000), §10.1, pp. 625–628. An `n × n` matrix lag series
`Ψ(L) = Ψ₀ + Ψ₁L + Ψ₂L² + ⋯` is represented as a matrix over the commutative ring of formal
power series, `Matrix ι κ ℝ⟦X⟧`, with coefficient matrices `Ψ_j = (coeff j (Ψ k l))_{k l}`
(`lagCoeff`). Matrices over a commutative ring have determinants and adjugates, which the
Granger representation theorem (`HAYCointegration.Granger`) needs.

* Footnote 1, p. 625: one-summability of a matrix sequence is entrywise one-summability
  (`LagOneSummable`, from Ch 9's scalar `IsOneSummable`); absolute summability (`LagAbsSummable`)
  and geometric bounds `|Ψ_{j,kl}| ≤ K rʲ`, `r < 1` (`LagGeom`, built from the scalar `SerGeom`).
* `Ψ(1) = Σ_j Ψ_j` (`lagOne`); evaluation at `1` is multiplicative on absolutely summable series
  (`lagOne_mul`, from F5's `filt_tsum_conv`) and kills `(1 − L)W(L)` (`lagOne_one_sub_X_smul`).
* Geometric bounds are closed under sums and products and hold for polynomials
  (`serGeom_coe`) and for the inverse of a polynomial without roots in the closed unit disc
  (`serGeom_inv_poly`, from F5's `filt_inv_coeff_bound`); they imply one-summability.
* **(10.1.14)**: `Ψ(L) = Ψ(1) + (1 − L)α(L)` with `α_j = −(Ψ_{j+1} + Ψ_{j+2} + ⋯)`
  (`lagBN`, `eq_10_1_14`), entrywise Ch 9's `eq_9_2_5`; `α(L)` is absolutely summable under
  one-summability (`lagBN_abs`, Ch 9's `exercise_9_7`).
* The evaluation identities behind (10.2.18) and (10.2.20): if `Φ(L)Ψ(L) = (1 − L)I` with
  one-summable `Φ`, `Ψ`, then `Φ(1)Ψ(1) = 0` and `Φ(1)α_Ψ(1) + α_Φ(1)Ψ(1) = I`
  (`lag_eval_zero`, `lag_bn_identity`).
-/

namespace Hayashi.Cointegration

open PowerSeries Finset
open Econometrics.ErgodicStationary Hayashi.UnitRoots

/-! ### Scalar power series with geometrically bounded coefficients -/

/-- A power series whose coefficients are bounded by a geometric sequence `K rʲ` with
`0 ≤ r < 1`. -/
def SerGeom (s : ℝ⟦X⟧) : Prop :=
  ∃ K r : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ r < 1 ∧ ∀ j, |coeff j s| ≤ K * r ^ j

theorem serGeom_add {s t : ℝ⟦X⟧} (hs : SerGeom s) (ht : SerGeom t) : SerGeom (s + t) := by
  obtain ⟨K, r, hK, hr, hr1, h⟩ := hs
  obtain ⟨K', r', hK', hr', hr1', h'⟩ := ht
  refine ⟨K + K', max r r', add_nonneg hK hK', le_max_of_le_left hr, max_lt hr1 hr1',
    fun j => ?_⟩
  rw [map_add]
  have e1 : r ^ j ≤ (max r r') ^ j := pow_le_pow_left₀ hr (le_max_left _ _) j
  have e2 : r' ^ j ≤ (max r r') ^ j := pow_le_pow_left₀ hr' (le_max_right _ _) j
  calc |coeff j s + coeff j t| ≤ |coeff j s| + |coeff j t| := abs_add_le _ _
    _ ≤ K * r ^ j + K' * r' ^ j := add_le_add (h j) (h' j)
    _ ≤ K * max r r' ^ j + K' * max r r' ^ j :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hK) (mul_le_mul_of_nonneg_left e2 hK')
    _ = (K + K') * max r r' ^ j := by ring

theorem serGeom_neg {s : ℝ⟦X⟧} (hs : SerGeom s) : SerGeom (-s) := by
  obtain ⟨K, r, hK, hr, hr1, h⟩ := hs
  exact ⟨K, r, hK, hr, hr1, fun j => by rw [map_neg, abs_neg]; exact h j⟩

theorem serGeom_sub {s t : ℝ⟦X⟧} (hs : SerGeom s) (ht : SerGeom t) : SerGeom (s - t) := by
  rw [sub_eq_add_neg]
  exact serGeom_add hs (serGeom_neg ht)

theorem serGeom_mul {s t : ℝ⟦X⟧} (hs : SerGeom s) (ht : SerGeom t) : SerGeom (s * t) := by
  obtain ⟨K, r, hK, hr, hr1, h⟩ := hs
  obtain ⟨K', r', hK', hr', hr1', h'⟩ := ht
  set R := max r r' with hRdef
  have hR : 0 ≤ R := le_max_of_le_left hr
  have hR1 : R < 1 := max_lt hr1 hr1'
  obtain ⟨A, hA0, hA⟩ := filt_pow_mul_lt_geom hR (show R < (R + 1) / 2 by linarith) 1
  have hKK : 0 ≤ K * K' := mul_nonneg hK hK'
  refine ⟨K * K' * A, (R + 1) / 2, mul_nonneg hKK hA0.le, by linarith, by linarith,
    fun j => ?_⟩
  rw [coeff_mul]
  have hb : ∀ p ∈ antidiagonal j, |coeff p.1 s * coeff p.2 t| ≤ K * K' * R ^ j := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [abs_mul]
    calc |coeff p.1 s| * |coeff p.2 t| ≤ (K * r ^ p.1) * (K' * r' ^ p.2) :=
          mul_le_mul (h _) (h' _) (abs_nonneg _) (mul_nonneg hK (pow_nonneg hr _))
      _ ≤ (K * R ^ p.1) * (K' * R ^ p.2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_left _ _) _) hK)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' (le_max_right _ _) _) hK')
            (mul_nonneg hK' (pow_nonneg hr' _)) (mul_nonneg hK (pow_nonneg hR _))
      _ = K * K' * R ^ j := by rw [← hp, pow_add]; ring
  calc |∑ p ∈ antidiagonal j, coeff p.1 s * coeff p.2 t|
      ≤ ∑ p ∈ antidiagonal j, |coeff p.1 s * coeff p.2 t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ antidiagonal j, K * K' * R ^ j := sum_le_sum hb
    _ = K * K' * (((j : ℝ) + 1) ^ 1 * R ^ j) := by
        rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
    _ ≤ K * K' * (A * ((R + 1) / 2) ^ j) := mul_le_mul_of_nonneg_left (hA j).le hKK
    _ = K * K' * A * ((R + 1) / 2) ^ j := by ring

theorem serGeom_C (a : ℝ) : SerGeom (C a) := by
  refine ⟨|a|, 0, abs_nonneg _, le_rfl, one_pos, fun j => ?_⟩
  rw [coeff_C]
  rcases j with _ | j
  · simp
  · simp

theorem serGeom_zero : SerGeom 0 := by
  simpa using serGeom_C 0

theorem serGeom_one : SerGeom 1 := by
  simpa using serGeom_C 1

theorem serGeom_X : SerGeom (X : ℝ⟦X⟧) := by
  refine ⟨2, 1 / 2, by norm_num, by norm_num, by norm_num, fun j => ?_⟩
  rw [coeff_X]
  split_ifs with h
  · subst h; norm_num
  · simp only [abs_zero]; positivity

theorem serGeom_sum {α : Type*} (s : Finset α) {f : α → ℝ⟦X⟧} (hf : ∀ a ∈ s, SerGeom (f a)) :
    SerGeom (∑ a ∈ s, f a) :=
  Finset.sum_induction f SerGeom (fun _ _ => serGeom_add) serGeom_zero hf

theorem serGeom_pow {s : ℝ⟦X⟧} (hs : SerGeom s) (n : ℕ) : SerGeom (s ^ n) := by
  induction n with
  | zero => simpa using serGeom_one
  | succ n ih => rw [pow_succ]; exact serGeom_mul ih hs

/-- Polynomials (finite lag polynomials) are geometrically bounded. -/
theorem serGeom_coe (p : Polynomial ℝ) : SerGeom (p : ℝ⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C]; exact serGeom_C a
  | add p q hp hq => rw [Polynomial.coe_add]; exact serGeom_add hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    exact serGeom_mul h serGeom_X

/-- Geometric bounds imply one-summability `Σ_j j|s_j| < ∞`. -/
theorem serGeom_oneSummable {s : ℝ⟦X⟧} (hs : SerGeom s) : IsOneSummable fun j => coeff j s := by
  obtain ⟨K, r, hK, hr, hr1, h⟩ := hs
  have hg : Summable fun j : ℕ => (j : ℝ) ^ 1 * r ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr]; exact hr1)
  refine (hg.mul_left K).of_nonneg_of_le
    (fun j => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) fun j => ?_
  calc (j : ℝ) * |coeff j s| ≤ j * (K * r ^ j) :=
        mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)
    _ = K * ((j : ℝ) ^ 1 * r ^ j) := by ring

/-- Geometric bounds imply absolute summability. -/
theorem serGeom_abs {s : ℝ⟦X⟧} (hs : SerGeom s) : Summable fun j => |coeff j s| :=
  bn_abs_summable (serGeom_oneSummable hs)

/-- The coefficients of the power-series inverse of a real polynomial `d` with `d(0) ≠ 0` and no
complex root in the closed unit disc are geometrically bounded (Hayashi, Proposition 6.3 for a
general polynomial; F5's `filt_inv_coeff_bound`). -/
theorem serGeom_inv_poly {d : Polynomial ℝ} (h0 : d.coeff 0 ≠ 0)
    (hroots : ∀ z : ℂ, (d.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖) :
    SerGeom ((d : ℝ⟦X⟧)⁻¹) := by
  set c := d.coeff 0 with hc
  set a : Polynomial ℝ := Polynomial.C c⁻¹ * d with ha
  have ha0 : a.coeff 0 = 1 := by rw [ha, Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ h0]
  have hane : a.map Complex.ofRealHom ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff 0) h
    simp only [Polynomial.coeff_map, ha0, map_one, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hroota : ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖ := by
    intro z hz
    refine hroots z ?_
    rw [ha, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C] at hz
    exact (mul_eq_zero.1 hz).resolve_left (by simpa using inv_ne_zero h0)
  obtain ⟨lam, hl0, hl1, hlam⟩ : ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
      ∀ z : ℂ, (a.map Complex.ofRealHom).eval z = 0 → ‖z‖⁻¹ ≤ lam := by
    set S := (a.map Complex.ofRealHom).roots.toFinset with hS
    rcases S.eq_empty_or_nonempty with hE | hne
    · refine ⟨0, le_rfl, one_pos, fun z hz => ?_⟩
      have : z ∈ S := by
        rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hane]; exact hz
      rw [hE] at this; exact absurd this (Finset.notMem_empty z)
    · obtain ⟨z0, hz0, hmax⟩ := S.exists_max_image (fun z => ‖z‖⁻¹) hne
      have hz0r : (a.map Complex.ofRealHom).eval z0 = 0 := by
        rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hane] at hz0; exact hz0
      have h1 := hroota z0 hz0r
      refine ⟨‖z0‖⁻¹, inv_nonneg.2 (norm_nonneg _), inv_lt_one_of_one_lt₀ h1, fun z hz => ?_⟩
      exact hmax z (by rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hane]; exact hz)
  obtain ⟨A, hA0, hA⟩ := filt_pow_mul_lt_geom hl0 (show lam < (lam + 1) / 2 by linarith)
    a.natDegree
  have hmk : PowerSeries.mk (fun n => a.coeff n) = (a : ℝ⟦X⟧) := by
    ext n; rw [coeff_mk, Polynomial.coeff_coe]
  have hga : SerGeom ((a : ℝ⟦X⟧)⁻¹) := by
    refine ⟨A, (lam + 1) / 2, hA0.le, by linarith, by linarith, fun j => ?_⟩
    have hb := filt_inv_coeff_bound ha0 hl0 hlam j
    rw [filtInv, hmk] at hb
    exact hb.trans (hA j).le
  have hd : (d : ℝ⟦X⟧) = C c * (a : ℝ⟦X⟧) := by
    rw [ha, Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ h0, map_one, one_mul]
  rw [hd, PowerSeries.mul_inv_rev, C_inv]
  exact serGeom_mul hga (serGeom_C _)

/-- Evaluation at `1` is multiplicative for absolutely summable power series (Cauchy
product; F5's `filt_tsum_conv`). -/
theorem ser_tsum_mul {s t : ℝ⟦X⟧} (hs : Summable fun j => |coeff j s|)
    (ht : Summable fun j => |coeff j t|) :
    ∑' j, coeff j (s * t) = (∑' j, coeff j s) * ∑' j, coeff j t := by
  have e : (fun j => coeff j (s * t)) = filtConv (fun j => coeff j s) (fun j => coeff j t) := by
    funext j; simp [filtConv, coeff_mul]
  rw [e, filt_tsum_conv hs ht]

/-- The product of absolutely summable power series is absolutely summable. -/
theorem ser_abs_mul {s t : ℝ⟦X⟧} (hs : Summable fun j => |coeff j s|)
    (ht : Summable fun j => |coeff j t|) : Summable fun j => |coeff j (s * t)| := by
  have e : (fun j => coeff j (s * t)) = filtConv (fun j => coeff j s) (fun j => coeff j t) := by
    funext j; simp [filtConv, coeff_mul]
  exact (filt_summable_conv hs ht).congr fun j => by rw [← congrFun e j]

/-- `(1 − L)` evaluates to `0` at `L = 1`. -/
theorem ser_tsum_one_sub_X : ∑' j, coeff j (1 - X : ℝ⟦X⟧) = 0 := by
  rw [tsum_eq_sum (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj
    simp [coeff_one, coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega]]
  simp [coeff_one, coeff_X]

/-- A constant evaluates to itself. -/
theorem ser_tsum_C (a : ℝ) : ∑' j, coeff j (C a) = a := by
  rw [tsum_eq_single 0 fun j hj => by simp [coeff_C, hj]]
  simp

/-! ### Matrix lag series -/

variable {ι κ ν : Type*}

/-- The `j`-th coefficient matrix `Ψ_j` of a matrix lag series `Ψ(L)`. -/
noncomputable def lagCoeff (j : ℕ) (Ψ : Matrix ι κ ℝ⟦X⟧) : Matrix ι κ ℝ :=
  Matrix.of fun k l => coeff j (Ψ k l)

/-- Absolute summability of every entry of `Ψ(L)`. -/
def LagAbsSummable (Ψ : Matrix ι κ ℝ⟦X⟧) : Prop :=
  ∀ k l, Summable fun j => |coeff j (Ψ k l)|

/-- Hayashi, footnote 1, p. 625: a sequence of matrices `{Ψ_j}` is one-summable if
`{Ψ_{j,kℓ}}` is one-summable (`Σ_j j|Ψ_{j,kℓ}| < ∞`) for all `k, ℓ`. -/
def LagOneSummable (Ψ : Matrix ι κ ℝ⟦X⟧) : Prop :=
  ∀ k l, IsOneSummable fun j => coeff j (Ψ k l)

/-- Entrywise geometric bounds on the coefficient matrices. -/
def LagGeom (Ψ : Matrix ι κ ℝ⟦X⟧) : Prop :=
  ∀ k l, SerGeom (Ψ k l)

/-- `Ψ(1) = Σ_j Ψ_j`, the lag series evaluated at `L = 1`. -/
noncomputable def lagOne (Ψ : Matrix ι κ ℝ⟦X⟧) : Matrix ι κ ℝ :=
  Matrix.of fun k l => ∑' j, coeff j (Ψ k l)

theorem lagOne_apply (Ψ : Matrix ι κ ℝ⟦X⟧) (k : ι) (l : κ) :
    lagOne Ψ k l = ∑' j, coeff j (Ψ k l) := rfl

theorem lagOneSummable_abs {Ψ : Matrix ι κ ℝ⟦X⟧} (h : LagOneSummable Ψ) : LagAbsSummable Ψ :=
  fun k l => bn_abs_summable (h k l)

theorem lagGeom_oneSummable {Ψ : Matrix ι κ ℝ⟦X⟧} (h : LagGeom Ψ) : LagOneSummable Ψ :=
  fun k l => serGeom_oneSummable (h k l)

theorem lagGeom_abs {Ψ : Matrix ι κ ℝ⟦X⟧} (h : LagGeom Ψ) : LagAbsSummable Ψ :=
  fun k l => serGeom_abs (h k l)

theorem lagGeom_add {Ψ Φ : Matrix ι κ ℝ⟦X⟧} (hΨ : LagGeom Ψ) (hΦ : LagGeom Φ) :
    LagGeom (Ψ + Φ) :=
  fun k l => serGeom_add (hΨ k l) (hΦ k l)

theorem lagGeom_sub {Ψ Φ : Matrix ι κ ℝ⟦X⟧} (hΨ : LagGeom Ψ) (hΦ : LagGeom Φ) :
    LagGeom (Ψ - Φ) :=
  fun k l => serGeom_sub (hΨ k l) (hΦ k l)

theorem lagGeom_smul {s : ℝ⟦X⟧} (hs : SerGeom s) {Ψ : Matrix ι κ ℝ⟦X⟧} (hΨ : LagGeom Ψ) :
    LagGeom (s • Ψ) :=
  fun k l => serGeom_mul hs (hΨ k l)

theorem lagGeom_mul [Fintype κ] {Ψ : Matrix ι κ ℝ⟦X⟧} {Φ : Matrix κ ν ℝ⟦X⟧} (hΨ : LagGeom Ψ)
    (hΦ : LagGeom Φ) : LagGeom (Ψ * Φ) :=
  fun k l => by
    rw [Matrix.mul_apply]
    exact serGeom_sum _ fun m _ => serGeom_mul (hΨ k m) (hΦ m l)

/-- Matrix lag polynomials (polynomial entries) are geometrically bounded. -/
theorem lagGeom_map_coe (N : Matrix ι κ (Polynomial ℝ)) :
    LagGeom (N.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧)) :=
  fun k l => serGeom_coe (N k l)

theorem lagGeom_const (M : Matrix ι κ ℝ) : LagGeom (M.map C) :=
  fun k l => serGeom_C (M k l)

theorem lagGeom_one [DecidableEq ι] : LagGeom (1 : Matrix ι ι ℝ⟦X⟧) := fun k l => by
  rw [Matrix.one_apply]
  split_ifs
  · exact serGeom_one
  · exact serGeom_zero

/-- Hayashi, p. 637: evaluation at `L = 1` is multiplicative on absolutely summable matrix
series, `[Φ(L)Ψ(L)]_{L=1} = Φ(1)Ψ(1)`. -/
theorem lagOne_mul [Fintype κ] {Ψ : Matrix ι κ ℝ⟦X⟧} {Φ : Matrix κ ν ℝ⟦X⟧}
    (hΨ : LagAbsSummable Ψ) (hΦ : LagAbsSummable Φ) :
    lagOne (Ψ * Φ) = lagOne Ψ * lagOne Φ := by
  ext k l
  simp only [lagOne_apply, Matrix.mul_apply, map_sum]
  rw [Summable.tsum_finsetSum fun m _ => (ser_abs_mul (hΨ k m) (hΦ m l)).of_abs]
  exact sum_congr rfl fun m _ => ser_tsum_mul (hΨ k m) (hΦ m l)

theorem lagAbs_mul [Fintype κ] {Ψ : Matrix ι κ ℝ⟦X⟧} {Φ : Matrix κ ν ℝ⟦X⟧}
    (hΨ : LagAbsSummable Ψ) (hΦ : LagAbsSummable Φ) : LagAbsSummable (Ψ * Φ) := fun k l => by
  simp only [Matrix.mul_apply, map_sum]
  refine (summable_sum fun m _ => (ser_abs_mul (hΨ k m) (hΦ m l))).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun j => abs_sum_le_sum_abs _ _

theorem lagAbs_add {Ψ Φ : Matrix ι κ ℝ⟦X⟧} (hΨ : LagAbsSummable Ψ) (hΦ : LagAbsSummable Φ) :
    LagAbsSummable (Ψ + Φ) := fun k l => by
  simp only [Matrix.add_apply, map_add]
  exact ((hΨ k l).add (hΦ k l)).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => abs_add_le _ _

theorem lagAbs_const (M : Matrix ι κ ℝ) : LagAbsSummable (M.map C) :=
  lagGeom_abs (lagGeom_const M)

theorem lagOne_add {Ψ Φ : Matrix ι κ ℝ⟦X⟧} (hΨ : LagAbsSummable Ψ) (hΦ : LagAbsSummable Φ) :
    lagOne (Ψ + Φ) = lagOne Ψ + lagOne Φ := by
  ext k l
  simp only [lagOne_apply, Matrix.add_apply, map_add]
  exact (hΨ k l).of_abs.tsum_add (hΦ k l).of_abs

theorem lagOne_const (M : Matrix ι κ ℝ) : lagOne (M.map C) = M := by
  ext k l
  rw [lagOne_apply, Matrix.map_apply, ser_tsum_C]

theorem lagOne_one [DecidableEq ι] : lagOne (1 : Matrix ι ι ℝ⟦X⟧) = 1 := by
  rw [← Matrix.map_one C (map_zero C) (map_one C), lagOne_const]

/-- `(1 − L)W(L)` evaluates to `0` at `L = 1`. -/
theorem lagOne_one_sub_X_smul {W : Matrix ι κ ℝ⟦X⟧} (hW : LagAbsSummable W) :
    lagOne ((1 - X : ℝ⟦X⟧) • W) = 0 := by
  ext k l
  rw [lagOne_apply, Matrix.smul_apply, smul_eq_mul,
    ser_tsum_mul (serGeom_abs (serGeom_sub serGeom_one serGeom_X)) (hW k l),
    ser_tsum_one_sub_X, zero_mul, Matrix.zero_apply]

/-! ### The multivariate Beveridge–Nelson identity (10.1.14) -/

/-- Hayashi, (10.1.14), p. 628: `α(L)` with `α_j = −(Ψ_{j+1} + Ψ_{j+2} + ⋯)`, entrywise Ch 9's
`bnAlpha`. -/
noncomputable def lagBN (Ψ : Matrix ι κ ℝ⟦X⟧) : Matrix ι κ ℝ⟦X⟧ :=
  Matrix.of fun k l => PowerSeries.mk (bnAlpha fun j => coeff j (Ψ k l))

theorem lagBN_coeff (Ψ : Matrix ι κ ℝ⟦X⟧) (j : ℕ) (k : ι) (l : κ) :
    coeff j (lagBN Ψ k l) = -∑' i, coeff (i + (j + 1)) (Ψ k l) := by
  simp [lagBN, bnAlpha]

/-- Hayashi, **(10.1.14)**, p. 628: the multivariate Beveridge–Nelson identity
`Ψ(L) = Ψ(1) + (1 − L)α(L)`, for any entrywise summable `Ψ` (Ch 9's `eq_9_2_5` entrywise). -/
theorem eq_10_1_14 {Ψ : Matrix ι κ ℝ⟦X⟧} (hΨ : ∀ k l, Summable fun j => coeff j (Ψ k l)) :
    Ψ = (lagOne Ψ).map C + (1 - X : ℝ⟦X⟧) • lagBN Ψ := by
  ext k l : 1
  refine PowerSeries.ext fun j => ?_
  obtain ⟨h0, hs⟩ := eq_9_2_5 (hΨ k l)
  simp only [psiOne] at h0
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, lagOne_apply,
    lagBN, Matrix.of_apply, map_add, sub_mul, one_mul, map_sub]
  rcases j with _ | j
  · simp only [coeff_C, ↓reduceIte, coeff_zero_X_mul, sub_zero, coeff_mk]
    exact h0
  · simp only [coeff_C, Nat.succ_ne_zero, ↓reduceIte, coeff_succ_X_mul, coeff_mk, zero_add]
    exact hs j

/-- Hayashi, p. 628: under one-summability `α(L)` is absolutely summable (Ch 9's Analytical
Exercise 7, `exercise_9_7`, entrywise). -/
theorem lagBN_abs {Ψ : Matrix ι κ ℝ⟦X⟧} (h : LagOneSummable Ψ) : LagAbsSummable (lagBN Ψ) :=
  fun k l => by
    simpa [lagBN, coeff_mk] using (exercise_9_7 (h k l)).1

/-! ### Evaluation identities for `Φ(L)Ψ(L) = (1 − L)I` -/

variable [Fintype ι] [DecidableEq ι]

/-- Hayashi, (10.2.18), p. 637: if `Φ(L)Ψ(L) = (1 − L)I` with absolutely summable `Φ`, `Ψ`,
then `Φ(1)Ψ(1) = 0`. -/
theorem lag_eval_zero {Φ Ψ : Matrix ι ι ℝ⟦X⟧} (hΦ : LagAbsSummable Φ) (hΨ : LagAbsSummable Ψ)
    (h : Φ * Ψ = (1 - X : ℝ⟦X⟧) • 1) : lagOne Φ * lagOne Ψ = 0 := by
  rw [← lagOne_mul hΦ hΨ, h, lagOne_one_sub_X_smul (lagGeom_abs lagGeom_one)]

omit [Fintype ι] [DecidableEq ι] in
/-- Cancellation of the scalar `1 − L` (a nonzero element of the domain `ℝ⟦X⟧`). -/
theorem lag_cancel_one_sub_X {M N : Matrix ι κ ℝ⟦X⟧}
    (h : (1 - X : ℝ⟦X⟧) • M = (1 - X : ℝ⟦X⟧) • N) : M = N := by
  have hne : (1 - X : ℝ⟦X⟧) ≠ 0 := fun h0 => by
    have := congrArg (coeff 0) h0
    simp at this
  refine Matrix.ext fun k l => ?_
  have := congrFun (congrFun h k) l
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hne this

/-- Hayashi, pp. 637–638 (the step behind (10.2.20)): if `Φ(L)Ψ(L) = (1 − L)I` with
one-summable `Φ`, `Ψ`, then the Beveridge–Nelson coefficient series satisfy
`Φ(1)α_Ψ(1) + α_Φ(1)Ψ(1) = I`. -/
theorem lag_bn_identity {Φ Ψ : Matrix ι ι ℝ⟦X⟧} (hΦ : LagOneSummable Φ)
    (hΨ : LagOneSummable Ψ) (h : Φ * Ψ = (1 - X : ℝ⟦X⟧) • 1) :
    lagOne Φ * lagOne (lagBN Ψ) + lagOne (lagBN Φ) * lagOne Ψ = 1 := by
  have hΦa := lagOneSummable_abs hΦ
  have hΨa := lagOneSummable_abs hΨ
  have h0 := lag_eval_zero hΦa hΨa h
  have eΦ := eq_10_1_14 fun k l => (hΦa k l).of_abs
  have eΨ := eq_10_1_14 fun k l => (hΨa k l).of_abs
  set c : ℝ⟦X⟧ := 1 - X with hc
  set Φ1 := (lagOne Φ).map C
  set Ψ1 := (lagOne Ψ).map C
  set aΦ := lagBN Φ
  set aΨ := lagBN Ψ
  have h01 : Φ1 * Ψ1 = 0 := by
    rw [← Matrix.map_mul, h0, Matrix.map_zero C (map_zero C)]
  have hW : c • (Φ1 * aΨ + aΦ * Ψ1 + c • (aΦ * aΨ)) = c • 1 := by
    rw [← h]
    conv_rhs => rw [eΦ, eΨ]
    rw [add_mul, mul_add, mul_add, h01, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [smul_add, smul_add, smul_smul]
    abel
  have hW1 := lag_cancel_one_sub_X hW
  have hA := lagBN_abs hΦ
  have hB := lagBN_abs hΨ
  have := congrArg lagOne hW1
  rw [lagOne_add (lagAbs_add (lagAbs_mul (lagAbs_const _) hB) (lagAbs_mul hA (lagAbs_const _)))
      (fun k l => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact ser_abs_mul (serGeom_abs (serGeom_sub serGeom_one serGeom_X))
          (lagAbs_mul hA hB k l)),
    lagOne_add (lagAbs_mul (lagAbs_const _) hB) (lagAbs_mul hA (lagAbs_const _)),
    lagOne_mul (lagAbs_const _) hB, lagOne_mul hA (lagAbs_const _), lagOne_const, lagOne_const,
    lagOne_one_sub_X_smul (lagAbs_mul hA hB), add_zero, lagOne_one] at this
  exact this

end Hayashi.Cointegration
