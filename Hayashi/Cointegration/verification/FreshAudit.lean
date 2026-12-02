import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecificLimits.Normed
import HAYUnitRoots.BeveridgeNelson
import EMFErgodicStationary.Filters
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import EMFErgodicStationary.Stationary
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Granger representation theorem

Hayashi, *Econometrics* (2000), §10.2, pp. 636–639: "That the same I(0) process has the VMA,
VAR, and VECM representations is known as the **Granger Representation Theorem**" (p. 639). The
book names the theorem and derives only the necessary conditions (10.2.17)–(10.2.21); here it is
proved in its finite-order VAR form (Johansen 1995, Theorem 4.2):

Let `Φ(L)` be an `n × n` matrix lag polynomial with `Φ(0)` nonsingular (for the VAR
(10.2.12), `Φ(0) = I_n`), written as `Φ(L) = Φ(1)L + (1 − L)Φ*(L)` (for the VAR,
`Φ*(L) = I_n − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}` by the VECM algebra (10.2.22)–(10.2.24),
`HAYCointegration.VAR`). Suppose

* the reduced rank condition (10.2.21) `Φ(1) = BA'` with `A`, `B` of full column rank `h`;
* every root of `|Φ(z)| = 0` is `z = 1` or lies outside the unit circle;
* `|B⊥'Φ*(1)A⊥| ≠ 0` for `n × (n − h)` matrices `A⊥`, `B⊥` of full column rank with
  `A'A⊥ = 0`, `B'B⊥ = 0` (the usual rank condition).

Then (`granger_representation`) there is a unique matrix power series `Ψ(L)` with
`Φ(L)Ψ(L) = (1 − L)I_n` (10.2.17); its coefficients are bounded by a geometric sequence, so it is
one-summable (10.1.3); `Ψ₀ = I_n` when `Φ(0) = I_n`; `rank Ψ(1) = n − h` and the cointegrating
space `{a : a'Ψ(1) = 0'}` is exactly the column space of `A`, so the cointegration rank is `h`.
That is, `Δξ_t = Ψ(L)ε_t` is a cointegrated I(1) system whose cointegrating vectors are the
columns of `A`. The proof factors `P Φ(L) Q = N(L) diag(I_h, (1 − L)I_{n−h})` with
`P = [B'; B⊥']`, `Q = [A, A⊥]`, shows that `|N(z)|` has no root in the closed unit disc (the rank
condition handles `z = 1`), and inverts `|N(L)|` with geometric bounds (F5's
`filt_inv_coeff_bound` via `serGeom_inv_poly`).

The book's necessary conditions are also proved without its appeal to the Engle–Yoo
factorisation (10.2.19): if `Φ(L)Ψ(L) = (1 − L)I` with one-summable `Ψ` and
`rank Ψ(1) = n − h`, then `rank Φ(1) = h` (`eq_10_2_20`), using only the Beveridge–Nelson
identity (`lag_bn_identity`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Module

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-! ### Auxiliary linear algebra -/

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- A square matrix of full rank is nonsingular. -/
theorem gr_det_ne_zero_of_rank {M : Matrix κ κ ℝ} (h : M.rank = Fintype.card κ) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, h, Module.finrank_fintype_fun_eq_card] at hk
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨v, by simpa using hMv, hv⟩
  have := mt Submodule.finrank_eq_zero.1 hne
  omega

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- Full column rank makes the Gram matrix `A'A` nonsingular. -/
theorem gr_gram_det {A : Matrix ι κ ℝ} (hA : A.rank = Fintype.card κ) : (Aᵀ * A).det ≠ 0 :=
  gr_det_ne_zero_of_rank (by rw [Matrix.rank_transpose_mul_self, hA])

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- `B'B` is invertible: `(B'B)⁻¹B'B = I`. -/
theorem gr_gram_inv_mul {B : Matrix ι κ ℝ} (hB : B.rank = Fintype.card κ) :
    (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 :=
  Matrix.nonsing_inv_mul _ (Ne.isUnit (gr_gram_det hB))

/-- `[B'; B⊥']` has the right inverse `[B(B'B)⁻¹, B⊥(B⊥'B⊥)⁻¹]`, hence it is a two-sided
inverse. -/
theorem gr_rows_inv (e : ι ≃ κ ⊕ μ) {B : Matrix ι κ ℝ} {Bp : Matrix ι μ ℝ}
    (hB : B.rank = Fintype.card κ) (hBp : Bp.rank = Fintype.card μ) (hBBp : Bᵀ * Bp = 0) :
    fromRows Bᵀ Bpᵀ * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) = 1 ∧
      fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) * fromRows Bᵀ Bpᵀ = 1 := by
  have h1 : fromRows Bᵀ Bpᵀ * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹) = 1 := by
    have hBpB : Bpᵀ * B = 0 := by
      have := congrArg Matrix.transpose hBBp
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [fromRows_mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hBBp, hBpB, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_nonsing_inv _ (Ne.isUnit (gr_gram_det hB)),
      Matrix.mul_nonsing_inv _ (Ne.isUnit (gr_gram_det hBp)), fromBlocks_one]
  exact ⟨h1, (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).2 h1⟩

/-! ### Evaluation of polynomial matrices -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_C_eval (M : Matrix ι κ ℝ) (z : ℝ) :
    (M.map Polynomial.C).map (Polynomial.eval z) = M := by
  ext; simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_C_ev (M : Matrix ι κ ℝ) (z : ℂ) :
    (M.map Polynomial.C).map (Polynomial.eval₂RingHom Complex.ofRealHom z) =
      M.map Complex.ofRealHom := by
  ext; simp

/-- A polynomial evaluates at `1` to the sum of its coefficients. -/
theorem ser_tsum_coe (p : Polynomial ℝ) : ∑' j, coeff j (p : ℝ⟦X⟧) = p.eval 1 := by
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun j hj => by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega)]
  rw [Polynomial.eval_eq_sum_range]
  simp [Polynomial.coeff_coe]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- `Φ(1)` for a matrix lag polynomial. -/
theorem lagOne_map_coe (N : Matrix ι κ (Polynomial ℝ)) :
    lagOne (N.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧)) =
      N.map (Polynomial.eval 1) := by
  ext k l
  rw [lagOne_apply]
  exact ser_tsum_coe (N k l)

/-! ### The factorisation `PΦ(L)Q = N(L)D(L)` -/

/-- The polynomial matrix `N(L)` of the factorisation. -/
noncomputable def grN (Φ Φs : Matrix ι ι (Polynomial ℝ)) (A B : Matrix ι κ ℝ)
    (Ap Bp : Matrix ι μ ℝ) : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks (Bᵀ.map Polynomial.C * Φ * A.map Polynomial.C)
    (Bᵀ.map Polynomial.C * Φs * Ap.map Polynomial.C)
    (Bpᵀ.map Polynomial.C * Φ * A.map Polynomial.C)
    (Bpᵀ.map Polynomial.C * Φs * Ap.map Polynomial.C)

/-- `D(L) = diag(I_h, (1 − L)I_{n−h})`. -/
noncomputable def grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks 1 0 0 ((1 - Polynomial.X : Polynomial ℝ) • 1)

/-- `D̃(L) = diag((1 − L)I_h, I_{n−h})`, so that `D(L)D̃(L) = (1 − L)I`. -/
noncomputable def grDt : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ) :=
  fromBlocks ((1 - Polynomial.X : Polynomial ℝ) • 1) 0 0 1

omit [Fintype ι] [DecidableEq ι] in
theorem gr_D_mul_Dt : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)) * grDt =
    (1 - Polynomial.X : Polynomial ℝ) • 1 := by
  rw [grD, grDt, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  simp

omit [DecidableEq ι] in
/-- `PΦ(L)Q = N(L)D(L)`, from `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`, `Φ(1) = BA'`, `A'A⊥ = 0`. -/
theorem gr_factor {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    {Ap Bp : Matrix ι μ ℝ} (hAAp : Aᵀ * Ap = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    (fromRows Bᵀ Bpᵀ).map Polynomial.C * Φ * (fromCols A Ap).map Polynomial.C =
      grN Φ Φs A B Ap Bp * grD := by
  have hΦAp : Φ * Ap.map Polynomial.C =
      (1 - Polynomial.X : Polynomial ℝ) • (Φs * Ap.map Polynomial.C) := by
    have h0 : (B * Aᵀ).map Polynomial.C * Ap.map Polynomial.C = 0 := by
      rw [← Matrix.map_mul, Matrix.mul_assoc, hAAp, Matrix.mul_zero,
        Matrix.map_zero _ (map_zero Polynomial.C)]
    rw [hdec]
    simp only [Matrix.add_mul, Matrix.smul_mul, h0, smul_zero, zero_add]
  rw [fromRows_map, fromCols_map, fromRows_mul, fromRows_mul_fromCols, grN, grD,
    fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul]
  rw [Matrix.mul_assoc (Bᵀ.map Polynomial.C) Φ (Ap.map Polynomial.C), hΦAp,
    Matrix.mul_assoc (Bpᵀ.map Polynomial.C) Φ (Ap.map Polynomial.C), hΦAp]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- `[A, A⊥]` has the left inverse `[(A'A)⁻¹A'; (A⊥'A⊥)⁻¹A⊥']`, hence a two-sided inverse. -/
theorem gr_cols_inv [DecidableEq κ] [DecidableEq μ] [DecidableEq ι] (e : ι ≃ κ ⊕ μ)
    {A : Matrix ι κ ℝ} {Ap : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hAp : Ap.rank = Fintype.card μ) (hAAp : Aᵀ * Ap = 0) :
    fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols A Ap = 1 ∧
      fromCols A Ap * fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) = 1 := by
  have h1 : fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols A Ap = 1 := by
    have hApA : Apᵀ * A = 0 := by
      have := congrArg Matrix.transpose hAAp
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [fromRows_mul_fromCols, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, hAAp, hApA, Matrix.mul_zero, Matrix.mul_zero,
      gr_gram_inv_mul hA, gr_gram_inv_mul hAp, fromBlocks_one]
  exact ⟨h1, (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).2 h1⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem gr_map_smul_one {α : Type*} [DecidableEq α] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) : ((r • (1 : Matrix α α R)).map f) = f r • (1 : Matrix α α S) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `Φ(1) = BA'` from `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`. -/
theorem gr_eval_one {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    Φ.map (Polynomial.eval 1) = B * Aᵀ := by
  rw [hdec]
  ext k l
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, sub_self, zero_mul, add_zero, one_mul]

/-- The polynomial identity `Φ(L)W(L) = (1 − L)|N(L)| I` with
`W(L) = Q D̃(L) adj N(L) P`. -/
theorem gr_poly_identity (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hB : B.rank = Fintype.card κ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    Φ * ((fromCols A Ap).map Polynomial.C * grDt (κ := κ) (μ := μ) *
      adjugate (grN Φ Φs A B Ap Bp) * (fromRows Bᵀ Bpᵀ).map Polynomial.C) =
      ((1 - Polynomial.X) * (grN Φ Φs A B Ap Bp).det) • (1 : Matrix ι ι (Polynomial ℝ)) := by
  set N := grN Φ Φs A B Ap Bp
  set Pc := (fromRows Bᵀ Bpᵀ).map Polynomial.C
  set Qc := (fromCols A Ap).map Polynomial.C
  set Rc := (fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)).map Polynomial.C
  have hRP : Rc * Pc = 1 := by
    rw [← Matrix.map_mul, (gr_rows_inv e hB hBp hBBp).2, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΦQ : Φ * Qc = Rc * (N * grD) := by
    rw [← gr_factor hAAp hdec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRP, Matrix.one_mul]
  calc Φ * (Qc * grDt (κ := κ) (μ := μ) * adjugate N * Pc) =
        (Φ * Qc) * grDt (κ := κ) (μ := μ) * adjugate N * Pc := by
        simp only [Matrix.mul_assoc]
    _ = Rc * (N * (grD * grDt)) * adjugate N * Pc := by
        rw [hΦQ]; simp only [Matrix.mul_assoc]
    _ = ((1 - Polynomial.X) * N.det) • (1 : Matrix ι ι (Polynomial ℝ)) := by
        rw [gr_D_mul_Dt]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [Matrix.mul_assoc Rc N (adjugate N), Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, hRP, smul_smul]

/-- `N(0) = PQ` is nonsingular, so `|N(L)|` has a nonzero constant term. -/
theorem gr_N_coeff_zero (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0) (hΦ0 : Φ.map (Polynomial.eval 0) = 1)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs) :
    (grN Φ Φs A B Ap Bp).det.coeff 0 ≠ 0 := by
  set N := grN Φ Φs A B Ap Bp
  have hfac := congrArg (fun M => M.map (Polynomial.evalRingHom 0)) (gr_factor (Bp := Bp) hAAp hdec)
  simp only [Matrix.map_mul] at hfac
  simp only [Polynomial.coe_evalRingHom, gr_map_C_eval, hΦ0, Matrix.mul_one] at hfac
  have hD0 : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)).map (Polynomial.eval 0) = 1 := by
    rw [grD, fromBlocks_map, ← fromBlocks_one]
    congr 1
    · ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  rw [hD0, Matrix.mul_one] at hfac
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, ← hfac]
  obtain ⟨_, hRP⟩ := gr_rows_inv e hB hBp hBBp
  obtain ⟨_, hQQ⟩ := gr_cols_inv e hA hAp hAAp
  refine Matrix.det_ne_zero_of_right_inverse (B := fromRows ((Aᵀ * A)⁻¹ * Aᵀ)
    ((Apᵀ * Ap)⁻¹ * Apᵀ) * fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)) ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromCols A Ap), hQQ, Matrix.one_mul]
  exact (gr_rows_inv e hB hBp hBBp).1

omit [DecidableEq ι] in
/-- `N(1) = [[B'BA'A, B'Φ*(1)A⊥], [0, B⊥'Φ*(1)A⊥]]` is nonsingular under the rank condition. -/
theorem gr_N_one_det {Φ Φs : Matrix ι ι (Polynomial ℝ)} {A B : Matrix ι κ ℝ}
    {Ap Bp : Matrix ι μ ℝ} (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ((grN Φ Φs A B Ap Bp).map (Polynomial.evalRingHom 1)).det ≠ 0 := by
  have hBpB : Bpᵀ * B = 0 := by
    have := congrArg Matrix.transpose hBBp
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have h1 := gr_eval_one hdec
  rw [grN, fromBlocks_map]
  simp only [Matrix.map_mul]
  simp only [Polynomial.coe_evalRingHom, gr_map_C_eval, h1]
  have h21 : Bpᵀ * (B * Aᵀ) * A = 0 := by
    rw [← Matrix.mul_assoc, hBpB, Matrix.zero_mul, Matrix.zero_mul]
  have h11 : Bᵀ * (B * Aᵀ) * A = (Bᵀ * B) * (Aᵀ * A) := by simp only [Matrix.mul_assoc]
  rw [h21, h11, det_fromBlocks_zero₂₁, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (gr_gram_det hB) (gr_gram_det hA)) hG

/-- Under the root and rank conditions, `|N(z)| ≠ 0` on the closed unit disc. -/
theorem gr_N_roots (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hroots : ∀ z : ℂ, (Φ.map (Polynomial.eval₂RingHom Complex.ofRealHom z)).det = 0 →
      z = 1 ∨ 1 < ‖z‖)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ∀ z : ℂ, ((grN Φ Φs A B Ap Bp).det.map Complex.ofRealHom).eval z = 0 → 1 < ‖z‖ := by
  intro z hz
  by_contra hlt
  have hle : ‖z‖ ≤ 1 := not_lt.1 hlt
  set N := grN Φ Φs A B Ap Bp with hN
  set ev := Polynomial.eval₂RingHom Complex.ofRealHom z with hev
  have hdet : (N.map ev).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hev, Polynomial.coe_eval₂RingHom,
      ← Polynomial.eval_map]
    exact hz
  by_cases hz1 : z = 1
  · apply gr_N_one_det hA hB hBBp hdec hG
    have e1 : N.map ev = (N.map (Polynomial.evalRingHom 1)).map Complex.ofRealHom := by
      ext i j
      simp only [Matrix.map_apply, hev, hz1, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_evalRingHom]
      rw [show (1 : ℂ) = Complex.ofRealHom 1 by simp, Polynomial.eval₂_at_apply]
    rw [e1, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    exact (_root_.map_eq_zero _).1 hdet
  · obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
    set P := (fromRows Bᵀ Bpᵀ).map Complex.ofRealHom
    set Q := (fromCols A Ap).map Complex.ofRealHom
    set R := (fromCols (B * (Bᵀ * B)⁻¹) (Bp * (Bpᵀ * Bp)⁻¹)).map Complex.ofRealHom
    set Q' := (fromRows ((Aᵀ * A)⁻¹ * Aᵀ) ((Apᵀ * Ap)⁻¹ * Apᵀ)).map Complex.ofRealHom
    have hRP : R * P = 1 := by
      rw [← Matrix.map_mul, (gr_rows_inv e hB hBp hBBp).2,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hQ'Q : Q' * Q = 1 := by
      rw [← Matrix.map_mul, (gr_cols_inv e hA hAp hAAp).1,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hfac := congrArg (fun M => M.map ev) (gr_factor (Bp := Bp) hAAp hdec)
    simp only [Matrix.map_mul] at hfac
    simp only [hev, gr_map_C_ev] at hfac
    have hD : (grD : Matrix (κ ⊕ μ) (κ ⊕ μ) (Polynomial ℝ)).map ev =
        fromBlocks 1 0 0 ((1 - z) • 1) := by
      rw [grD, fromBlocks_map, gr_map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
      simp [hev]
    rw [hD] at hfac
    set w : κ ⊕ μ → ℂ := Sum.elim (v ∘ Sum.inl) ((1 - z)⁻¹ • (v ∘ Sum.inr)) with hw
    have hDw : fromBlocks 1 0 0 ((1 - z) • (1 : Matrix μ μ ℂ)) *ᵥ w = v := by
      ext (i | i)
      · simp [hw, fromBlocks_mulVec]
      · simp [hw, fromBlocks_mulVec, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h1z]
    have hw0 : w ≠ 0 := fun h0 => hv (by rw [← hDw, h0, Matrix.mulVec_zero])
    set u := Q *ᵥ w
    have hu0 : u ≠ 0 := fun h0 => hw0 (by
      rw [← Matrix.one_mulVec w, ← hQ'Q, ← Matrix.mulVec_mulVec]
      change Q' *ᵥ u = 0
      rw [h0, Matrix.mulVec_zero])
    have hPΦu : P *ᵥ ((Φ.map ev) *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfac, ← Matrix.mulVec_mulVec, hDw, hNv]
    have hΦu : (Φ.map ev) *ᵥ u = 0 := by
      rw [← Matrix.one_mulVec ((Φ.map ev) *ᵥ u), ← hRP, ← Matrix.mulVec_mulVec, hPΦu,
        Matrix.mulVec_zero]
    have hΦdet : (Φ.map ev).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu0, hΦu⟩
    rcases hroots z hΦdet with h | h
    · exact hz1 h
    · exact absurd h hlt

omit [DecidableEq κ] in
/-- **The Granger representation theorem** (Hayashi, p. 639; Johansen 1995, Theorem 4.2), in
the finite-order VAR form. Let `Φ(L)` be a matrix lag polynomial with `Φ(0) = I_n`, written as
`Φ(L) = Φ(1)L + (1 − L)Φ*(L)` with the reduced rank condition (10.2.21) `Φ(1) = BA'`
(`A`, `B` of full column rank `h = card κ`), all roots of `|Φ(z)| = 0` equal to `1` or outside
the unit circle, and `|B⊥'Φ*(1)A⊥| ≠ 0` for full-column-rank `A⊥`, `B⊥` (`n − h = card μ`
columns) with `A'A⊥ = 0`, `B'B⊥ = 0`. Then the VMA representation exists and is unique:
there is exactly one `Ψ(L)` with `Φ(L)Ψ(L) = (1 − L)I_n` (10.2.17); it has geometrically bounded,
hence one-summable, coefficients (10.1.3), `Ψ₀ = I_n`, `rank Ψ(1) = n − h` (10.1.22), the
cointegration rank is `h`, and the cointegrating vectors (`a'Ψ(1) = 0'`, (10.1.20)) are exactly
the vectors `Ac`, i.e. the columns of `A` span the cointegrating space. -/
theorem granger_representation (e : ι ≃ κ ⊕ μ) {Φ Φs : Matrix ι ι (Polynomial ℝ)}
    {A B : Matrix ι κ ℝ} {Ap Bp : Matrix ι μ ℝ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ)
    (hAp : Ap.rank = Fintype.card μ) (hBp : Bp.rank = Fintype.card μ)
    (hAAp : Aᵀ * Ap = 0) (hBBp : Bᵀ * Bp = 0) (hΦ0 : Φ.map (Polynomial.eval 0) = 1)
    (hdec : Φ = (Polynomial.X : Polynomial ℝ) • (B * Aᵀ).map Polynomial.C +
      (1 - Polynomial.X : Polynomial ℝ) • Φs)
    (hroots : ∀ z : ℂ, (Φ.map (Polynomial.eval₂RingHom Complex.ofRealHom z)).det = 0 →
      z = 1 ∨ 1 < ‖z‖)
    (hG : (Bpᵀ * Φs.map (Polynomial.eval 1) * Ap).det ≠ 0) :
    ∃ Ψ : Matrix ι ι ℝ⟦X⟧,
      Φ.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      (∀ Ψ' : Matrix ι ι ℝ⟦X⟧,
        Φ.map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ' =
          (1 - X : ℝ⟦X⟧) • 1 → Ψ' = Ψ) ∧
      LagGeom Ψ ∧ LagOneSummable Ψ ∧ lagCoeff 0 Ψ = 1 ∧
      (lagOne Ψ).rank = Fintype.card μ ∧ cointRank (lagOne Ψ) = Fintype.card κ ∧
      ∀ a : ι → ℝ, a ᵥ* lagOne Ψ = 0 ↔ ∃ c, A *ᵥ c = a := by
  classical
  set toPS : Polynomial ℝ →+* ℝ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom with htoPS
  have hcoe : ∀ p : Polynomial ℝ, toPS p = (p : ℝ⟦X⟧) := fun p => rfl
  set N := grN Φ Φs A B Ap Bp with hN
  set d := N.det with hd
  have hd0 : d.coeff 0 ≠ 0 := gr_N_coeff_zero e hA hB hAp hBp hAAp hBBp hΦ0 hdec
  have hgd : SerGeom ((d : ℝ⟦X⟧)⁻¹) :=
    serGeom_inv_poly hd0 (gr_N_roots e hA hB hAp hBp hAAp hBBp hdec hroots hG)
  set W := (fromCols A Ap).map Polynomial.C * grDt (κ := κ) (μ := μ) * adjugate N *
    (fromRows Bᵀ Bpᵀ).map Polynomial.C with hW
  have hΦW : Φ * W = ((1 - Polynomial.X) * d) • (1 : Matrix ι ι (Polynomial ℝ)) :=
    gr_poly_identity e hB hBp hAAp hBBp hdec
  set Ψ := (d : ℝ⟦X⟧)⁻¹ • W.map toPS with hΨ
  have hdc : constantCoeff (d : ℝ⟦X⟧) ≠ 0 := by rw [Polynomial.constantCoeff_coe]; exact hd0
  have hΦΨ : Φ.map toPS * Ψ = (1 - X : ℝ⟦X⟧) • 1 := by
    rw [hΨ, Matrix.mul_smul, ← Matrix.map_mul, hΦW, gr_map_smul_one, smul_smul, map_mul, map_sub,
      map_one, hcoe, hcoe, Polynomial.coe_X, mul_comm ((1 : ℝ⟦X⟧) - X), ← mul_assoc,
      PowerSeries.inv_mul_cancel _ hdc, one_mul]
  -- uniqueness
  have hdetΦ : constantCoeff ((Φ.det : Polynomial ℝ) : ℝ⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      Polynomial.coe_evalRingHom, hΦ0, Matrix.det_one]
    exact one_ne_zero
  have hL : (((Φ.det : Polynomial ℝ) : ℝ⟦X⟧)⁻¹ • (adjugate Φ).map toPS) * Φ.map toPS = 1 := by
    rw [Matrix.smul_mul, ← Matrix.map_mul, Matrix.adjugate_mul, gr_map_smul_one, smul_smul, hcoe,
      PowerSeries.inv_mul_cancel _ hdetΦ, one_smul]
  have huniq : ∀ Ψ' : Matrix ι ι ℝ⟦X⟧, Φ.map toPS * Ψ' = (1 - X : ℝ⟦X⟧) • 1 → Ψ' = Ψ := by
    intro Ψ' h'
    rw [← Matrix.one_mul Ψ', ← hL, Matrix.mul_assoc, h', ← hΦΨ, ← Matrix.mul_assoc, hL,
      Matrix.one_mul]
  -- geometric bounds
  have hgeom : LagGeom Ψ := lagGeom_smul hgd (lagGeom_map_coe W)
  have hos : LagOneSummable Ψ := lagGeom_oneSummable hgeom
  have hΦos : LagOneSummable (Φ.map toPS) := lagGeom_oneSummable (lagGeom_map_coe Φ)
  -- Ψ₀ = I
  have hΨ0 : lagCoeff 0 Ψ = 1 := by
    have h := congrArg (fun M => M.map (constantCoeff (R := ℝ))) hΦΨ
    simp only [Matrix.map_mul] at h
    have hΦc : (Φ.map toPS).map (constantCoeff (R := ℝ)) = 1 := by
      ext k l
      have := congrFun (congrFun hΦ0 k) l
      simp only [Matrix.map_apply] at this ⊢
      rw [← this, hcoe, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [hΦc, Matrix.one_mul, gr_map_smul_one] at h
    simp only [map_sub, map_one, constantCoeff_X, sub_zero, one_smul] at h
    ext k l
    have := congrFun (congrFun h k) l
    simp only [Matrix.map_apply] at this
    rw [lagCoeff, Matrix.of_apply, coeff_zero_eq_constantCoeff_apply, this]
  -- the rank of Ψ(1) and the cointegrating space
  have hΦ1 : lagOne (Φ.map toPS) = B * Aᵀ := by
    rw [lagOne_map_coe]; exact gr_eval_one hdec
  have hz := lag_eval_zero (lagOneSummable_abs hΦos) (lagOneSummable_abs hos) hΦΨ
  have hbn := lag_bn_identity hΦos hos hΦΨ
  rw [hΦ1] at hz hbn
  set Ψ1 := lagOne Ψ with hΨ1
  set Y := lagOne (lagBN (Φ.map toPS))
  set Z := lagOne (lagBN Ψ)
  have hBpB : Bpᵀ * B = 0 := by
    have := congrArg Matrix.transpose hBBp
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hAΨ : Aᵀ * Ψ1 = 0 := by
    calc Aᵀ * Ψ1 = ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Aᵀ * Ψ1) := by
          rw [gr_gram_inv_mul hB, Matrix.one_mul]
      _ = ((Bᵀ * B)⁻¹ * Bᵀ) * (B * Aᵀ * Ψ1) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.mul_zero]
  have hBpΨ : Bpᵀ * (Y * Ψ1) = Bpᵀ := by
    have h0 : Bpᵀ * (B * Aᵀ * Z) = 0 := by
      rw [Matrix.mul_assoc B, ← Matrix.mul_assoc, hBpB, Matrix.zero_mul]
    calc Bpᵀ * (Y * Ψ1) = Bpᵀ * (B * Aᵀ * Z + Y * Ψ1) := by rw [Matrix.mul_add, h0, zero_add]
      _ = Bpᵀ := by rw [hbn, Matrix.mul_one]
  have hcard : Fintype.card ι = Fintype.card κ + Fintype.card μ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hge : Fintype.card μ ≤ Ψ1.rank := by
    calc Fintype.card μ = (Bpᵀ * (Y * Ψ1)).rank := by rw [hBpΨ, Matrix.rank_transpose, hBp]
      _ ≤ (Y * Ψ1).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Ψ1.rank := Matrix.rank_mul_le_right _ _
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAΨ
  rw [Matrix.rank_transpose, hA] at hle
  have hrank : Ψ1.rank = Fintype.card μ := by omega
  have hcr : cointRank Ψ1 = Fintype.card κ := by
    have := coint_rank_add_leftKer Ψ1
    rw [cointRank]; omega
  have hsub : LinearMap.range A.mulVecLin ≤ leftKer Ψ1 := by
    rintro _ ⟨c, rfl⟩
    rw [mem_leftKer, Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      hAΨ, Matrix.vecMul_zero]
  have heq := Submodule.eq_of_le_of_finrank_eq hsub (by rw [← Matrix.rank, hA, ← hcr, cointRank])
  refine ⟨Ψ, hΦΨ, huniq, hgeom, hos, hΨ0, hrank, hcr, fun a => ?_⟩
  rw [← mem_leftKer, ← heq, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]

end Hayashi.Cointegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Examples 10.1–10.4

Hayashi, *Econometrics* (2000), §§10.1–10.2, pp. 626–640: the bivariate system
`u_{1t} = ε_{1t} − ε_{1,t−1} + γε_{2,t−1}`, `u_{2t} = ε_{2t}`, i.e. `Ψ(L) = I + Ψ₁L` with
`Ψ₁ = [[−1, γ], [0, 0]]` (10.1.6)–(10.1.7).

* Example 10.1: `Ψ(1) = [[0, γ], [0, 1]] ≠ 0` (10.1.8) (`example_10_1`).
* Example 10.2: the levels (10.1.13) (`example_10_2_levels`); `α(L) = −Ψ₁` (10.1.17)
  (`example_10_2_alpha`); the stochastic trend (10.1.18) (`example_10_2_trend`); the
  cointegrating vectors are `(c, −cγ)`, `c ≠ 0`, the cointegration rank is `1`, and with
  `δ₁ = γδ₂` the rank of `[δ ⋮ Ψ(1)]` is `1` (`example_10_2_coint`, `example_10_2_rank`).
* Example 10.3: the triangular representation (10.2.10)–(10.2.11) (`example_10_3`).
* Example 10.4: `Φ(L) = I − Φ₁L`, `Φ₁ = [[0, γ], [0, 1]]`, satisfies `Φ(L)Ψ(L) = (1 − L)I`
  (10.2.29), `Φ(1) = [[1, −γ], [0, 0]] = BA'` with `B = (1, 0)'`, `A = (1, −γ)'`
  (10.2.30)–(10.2.31), and the VECM intercept and trend (10.2.32) (`example_10_4`,
  `example_10_4_vecm`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Finset

/-- Hayashi, (10.1.7), p. 626: `Ψ₁ = [[−1, γ], [0, 0]]`. -/
def exPsi1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1, γ; 0, 0]

/-- Hayashi, (10.1.6), p. 626: `Ψ(L) = I + Ψ₁L` as a matrix lag polynomial. -/
noncomputable def exPsiPoly (γ : ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  1 + (Polynomial.X : Polynomial ℝ) • (exPsi1 γ).map Polynomial.C

/-- The lag series `Ψ(L) = I + Ψ₁L` of Examples 10.1–10.4. -/
noncomputable def exPsi (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧ :=
  (exPsiPoly γ).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧)

/-- Hayashi, **Example 10.1**, (10.1.8), p. 626: the VMA(1) is one-summable (indeed
geometrically bounded) and `Ψ(1) = I₂ + Ψ₁ = [[0, γ], [0, 1]] ≠ 0`. -/
theorem example_10_1 (γ : ℝ) :
    LagGeom (exPsi γ) ∧ lagOne (exPsi γ) = !![0, γ; 0, 1] ∧ lagOne (exPsi γ) ≠ 0 := by
  have h1 : lagOne (exPsi γ) = !![0, γ; 0, 1] := by
    rw [exPsi, lagOne_map_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exPsiPoly, exPsi1]
  refine ⟨lagGeom_map_coe _, h1, fun h0 => ?_⟩
  have := congrFun (congrFun (h1.symm.trans h0) 1) 1
  simp at this

/-- The coefficients of `Ψ(L) = I + Ψ₁L`. -/
theorem exPsi_coeff (γ : ℝ) (n : ℕ) (k l : Fin 2) :
    coeff n (exPsi γ k l) = (if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) k l else 0) +
      (if n = 1 then exPsi1 γ k l else 0) := by
  have hentry : exPsiPoly γ k l = Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℝ) k l) +
      Polynomial.C (exPsi1 γ k l) * Polynomial.X := by
    simp only [exPsiPoly, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply, mul_comm Polynomial.X]
    split_ifs <;> simp
  rw [exPsi, Matrix.map_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    hentry, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]

/-- Hayashi, **Example 10.2 (continued)**, (10.1.17), p. 628: the matrix version of `α(L)` is
`−Ψ₁`: `α₀ = −Ψ₁` and `α_j = 0` for `j ≥ 1`, so `η_t = −Ψ₁ε_t = (ε_{1t} − γε_{2t}, 0)'`. -/
theorem example_10_2_alpha (γ : ℝ) (j : ℕ) :
    lagCoeff j (lagBN (exPsi γ)) = if j = 0 then -exPsi1 γ else 0 := by
  ext k l
  rw [lagCoeff, Matrix.of_apply, lagBN_coeff]
  rcases j with _ | j
  · rw [tsum_eq_single 0 fun i hi => by simp [exPsi_coeff, hi]]
    simp [exPsi_coeff]
  · have h0 : ∀ i, coeff (i + (j + 1 + 1)) (exPsi γ k l) = 0 := fun i => by
      simp only [exPsi_coeff, show i + (j + 1 + 1) ≠ 0 by omega,
        show i + (j + 1 + 1) ≠ 1 by omega, ↓reduceIte, add_zero]
    simp only [h0, tsum_zero, neg_zero, Nat.succ_ne_zero, ↓reduceIte, Matrix.zero_apply]

/-- Hayashi, **Example 10.2**, (10.1.13), p. 627: from `Δy_{1t} = δ₁ + ε_{1t} − ε_{1,t−1} +
γε_{2,t−1}`, `y_{1t} = y_{1,0} + δ₁t + (ε_{1t} − ε_{1,0}) + γ(ε_{2,0} + ⋯ + ε_{2,t−1})`; from
`Δy_{2t} = δ₂ + ε_{2t}`, `y_{2t} = y_{2,0} + δ₂t + (ε_{2,1} + ⋯ + ε_{2t})`. -/
theorem example_10_2_levels {γ δ1 δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 (t + 1) - y1 t = δ1 + e1 (t + 1) - e1 t + γ * e2 t)
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (t : ℕ) :
    y1 t = y1 0 + δ1 * t + (e1 t - e1 0) + γ * ∑ s ∈ range t, e2 s ∧
      y2 t = y2 0 + δ2 * t + ∑ s ∈ range t, e2 (s + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · have := h1 n
      rw [sum_range_succ]; push_cast; linarith [ih.1]
    · have := h2 n
      rw [sum_range_succ]; push_cast; linarith [ih.2]

/-- Hayashi, (10.1.18), p. 628: the stochastic trend `Ψ(1)(ε₁ + ⋯ + ε_t)` is
`(γ Σε_{2s}, Σε_{2s})'`, driven by the single common trend `Σε_{2s}`. -/
theorem example_10_2_trend (γ w1 w2 : ℝ) :
    !![0, γ; 0, 1] *ᵥ ![w1, w2] = ![γ * w2, w2] := by
  ext i; fin_cases i <;> simp [mul_comm]

/-- Hayashi, **Example 10.2 (continued)**, p. 631: every cointegrating vector of the system is
`(c, −cγ)'` with `c ≠ 0`, the cointegration rank is `1` and `rank Ψ(1) = 1`. -/
theorem example_10_2_coint (γ : ℝ) :
    (∀ a : Fin 2 → ℝ, IsCointVec !![0, γ; 0, 1] a ↔ ∃ c ≠ 0, a = ![c, -c * γ]) ∧
      cointRank !![0, γ; 0, 1] = 1 ∧ (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have hker : leftKer (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = ℝ ∙ ![1, -γ] := by
    ext a
    rw [mem_leftKer, Submodule.mem_span_singleton]
    constructor
    · intro ha
      have h1 := congrFun ha 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨a 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hcr : cointRank (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [cointRank, hker, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  refine ⟨fun a => ?_, hcr, by rw [eq_10_1_22, hcr]; rfl⟩
  rw [IsCointVec, ← mem_leftKer, hker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hne, c, rfl⟩
    refine ⟨c, fun hc => hne (by simp [hc]), ?_⟩
    ext i; fin_cases i <;> simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun h0 => hc (by simpa using congrFun h0 0), c, ?_⟩
    ext i; fin_cases i <;> simp

/-- Hayashi, p. 631: if the cointegrating vector also eliminates the deterministic trend,
`δ₁ = γδ₂`, then `rank[δ ⋮ Ψ(1)] = 1` ((10.1.25) with `n − h = 1`). -/
theorem example_10_2_rank {γ δ1 δ2 : ℝ} (hδ : δ1 = γ * δ2) :
    (Matrix.fromCols (Matrix.replicateCol Unit ![δ1, δ2])
      (!![0, γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 := by
  rw [eq_10_1_25, (example_10_2_coint γ).2.1]
  · rfl
  · intro a ha
    obtain ⟨c, -, rfl⟩ | h0 : (∃ c ≠ 0, a = ![c, -c * γ]) ∨ a = 0 := by
      by_cases h : a = 0
      · exact Or.inr h
      · exact Or.inl (((example_10_2_coint γ).1 a).1 ⟨h, ha⟩)
    · simp [dotProduct, Fin.sum_univ_two, hδ]; ring
    · simp [h0]

/-- Hayashi, **Example 10.3**, (10.2.10)–(10.2.11), pp. 635–636: with `δ₁ = γδ₂`, the levels
(10.1.13) give the triangular representation `y_{1t} = μ + γy_{2t} + (ε_{1t} − γε_{2t})` with
`μ = (y_{1,0} − γy_{2,0}) − (ε_{1,0} − γε_{2,0})`, and `Δy_{2t} = δ₂ + ε_{2t}`. -/
theorem example_10_3 {γ δ1 δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 (t + 1) - y1 t = δ1 + e1 (t + 1) - e1 t + γ * e2 t)
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (hδ : δ1 = γ * δ2) (t : ℕ) :
    y1 t = ((y1 0 - γ * y2 0) - (e1 0 - γ * e2 0)) + γ * y2 t + (e1 t - γ * e2 t) := by
  obtain ⟨l1, l2⟩ := example_10_2_levels h1 h2 t
  have hs : ∑ s ∈ range t, e2 s + e2 t = e2 0 + ∑ s ∈ range t, e2 (s + 1) := by
    rw [← sum_range_succ, sum_range_succ']; ring
  rw [l1, l2, hδ]
  linear_combination γ * hs

/-- Hayashi, (10.2.29), p. 639: `Φ₁ = [[0, γ], [0, 1]]`. -/
def exPhi1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, γ; 0, 1]

/-- Hayashi, **Example 10.4**, (10.2.29)–(10.2.31), pp. 639–640: `Φ(L) = I − Φ₁L` satisfies
`Φ(L)Ψ(L) = (1 − L)I₂` (10.2.17), `Φ(1) = I − Φ₁ = [[1, −γ], [0, 0]]` (10.2.30), and
`Φ(1) = BA'` with `B = (1, 0)'`, `A = (1, −γ)'` (10.2.31). -/
theorem example_10_4 (γ : ℝ) :
    varLag 1 (fun _ => exPhi1 γ) * exPsiPoly γ = (1 - Polynomial.X : Polynomial ℝ) • 1 ∧
      varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] ∧
      varOne 1 (fun _ => exPhi1 γ) =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
  have hv : varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [varOne, exPhi1]
  refine ⟨?_, hv, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | (simp [varLag, exPsiPoly, exPhi1, exPsi1, Matrix.mul_apply, Fin.sum_univ_two]; done)
        | (simp [varLag, exPsiPoly, exPhi1, exPsi1, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · rw [hv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Hayashi, **(10.2.32)**, p. 640: for `p = 1`, `α* = Φ₁δ + Φ(1)α = (γδ₂ + α₁ − γα₂, δ₂)'` and
`δ* = Φ(1)δ = (δ₁ − γδ₂, 0)'`, which vanishes iff `δ₁ = γδ₂`. -/
theorem example_10_4_vecm (γ α1 α2 δ1 δ2 : ℝ) :
    (∑ j ∈ Ico (1 : ℕ) 2, ((j : ℕ) : ℝ) • exPhi1 γ) *ᵥ ![δ1, δ2] +
        varOne 1 (fun _ => exPhi1 γ) *ᵥ ![α1, α2] = ![γ * δ2 + α1 - γ * α2, δ2] ∧
      varOne 1 (fun _ => exPhi1 γ) *ᵥ ![δ1, δ2] = ![δ1 - γ * δ2, 0] := by
  have hv : varOne 1 (fun _ => exPhi1 γ) = !![1, -γ; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [varOne, exPhi1]
  have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
  rw [hv, hI, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> first | (simp [exPhi1]; done) | (simp [exPhi1]; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

/-- A `2 × 1` matrix with nonsingular Gram matrix has rank `1`. -/
theorem ex_rank_col (v : Matrix (Fin 2) (Fin 1) ℝ) (h : (vᵀ * v).det ≠ 0) : v.rank = 1 := by
  rw [← Matrix.rank_transpose_mul_self]
  exact (Matrix.rank_of_det_ne_zero h).trans (Fintype.card_fin 1)

/-- Example 10.4 satisfies every hypothesis of the Granger representation theorem
(`granger_var`), with `A⊥ = (γ, 1)'`, `B⊥ = (0, 1)'`, `|Φ(z)| = 1 − z` and `B⊥'A⊥ = 1`: the
theorem's VMA is a cointegrated I(1) system of rank `1` with cointegrating vector `(1, −γ)'`
(this also shows the theorem's hypotheses are jointly satisfiable). -/
theorem example_10_4_granger (γ : ℝ) :
    ∃ Ψ : Matrix (Fin 2) (Fin 2) ℝ⟦X⟧,
      (varLag 1 (fun _ => exPhi1 γ)).map
          (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
        (1 - X : ℝ⟦X⟧) • 1 ∧
      LagGeom Ψ ∧ lagCoeff 0 Ψ = 1 ∧ (lagOne Ψ).rank = 1 ∧ cointRank (lagOne Ψ) = 1 ∧
      ∀ a : Fin 2 → ℝ, a ᵥ* lagOne Ψ = 0 ↔
        ∃ c, (!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c = a := by
  have hg : (1 : ℝ) + γ * γ ≠ 0 := ne_of_gt (by nlinarith [mul_self_nonneg γ])
  have hg' : γ * γ + 1 ≠ 0 := by rw [add_comm]; exact hg
  obtain ⟨Ψ, h1, -, h3, -, h5, h6, h7, h8⟩ := granger_var (finSumFinEquiv (m := 1) (n := 1)).symm
    1 (fun _ => exPhi1 γ) (A := !![1; -γ]) (B := !![1; 0]) (Ap := !![γ; 1]) (Bp := !![0; 1])
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two, hg]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two, hg']))
    (ex_rank_col _ (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
    (example_10_4 γ).2.2
    (fun z hz => by
      left
      have hI : Ico 1 2 = ({1} : Finset ℕ) := rfl
      rw [hI, Finset.sum_singleton, Matrix.det_fin_two] at hz
      have h1 : (1 : ℂ) = z := by simpa [exPhi1, sub_eq_zero] using hz
      exact h1.symm)
    (by
      have hI : Ico 1 1 = (∅ : Finset ℕ) := rfl
      rw [hI, Finset.sum_empty, sub_zero, Matrix.mul_one]
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨Ψ, h1, h3, h5, h6, h7, h8⟩

end Hayashi.Cointegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions for §§10.1–10.2

Hayashi, *Econometrics* (2000), pp. 632–633 and 642–643. (Review Questions 10.1.4 and 10.1.5 are
`review_10_1_4` and `review_10_1_5` in `HAYCointegration.CointRank`.)

* 10.1.1: with `γ = 0` the long-run variance of `Δy₁ + Δy₂` is `Ω₂₂ > 0` (`review_10_1_1`).
* 10.1.2: the common-trend representation `Ψ(1)w_t = Fτ_t` with `Var(Δτ_t)` positive definite
  (`review_10_1_2`).
* 10.2.1: (a) the rows of `Ψ₂(1)` are linearly independent (`review_10_2_1_a`); (b) `Ψ*(L)` is
  absolutely summable (`review_10_2_1_b`); (c) in Example 10.3, `Ψ*₀ = [[1, −γ], [0, 1]]`, which
  is not diagonal iff `γ ≠ 0` (`review_10_2_1_c`; the printed question omits `γ ≠ 0`).
* 10.2.2: from the triangular representation back to the VMA (`review_10_2_2`).
* 10.2.3: `B = (γ, 0)'`, `A = (1/γ, −1)'` also factor `Φ(1)` when `γ ≠ 0`, with the same
  error-correction term (`review_10_2_3`); false for `γ = 0` (`review_10_2_3_counterexample`).
* 10.2.4: `|Φ(z)| = (1 − z)²(1 − ρz)` (`review_10_2_4_det`); its roots are `1` (double) and
  `1/ρ`, outside the unit circle, when `0 < |ρ| < 1`, but only `z = 1` when `ρ = 0`
  (`review_10_2_4_roots`, `review_10_2_4_rho_zero`); the system is not I(1): no absolutely
  summable `Ψ(L)` solves `Φ(L)Ψ(L) = (1 − L)I` (`review_10_2_4_not_I1`).
-/

namespace Hayashi.Cointegration

open PowerSeries Matrix Finset Module

/-- Hayashi, **Review Question 10.1.1** (p. 632): in Example 10.2 with `γ = 0`
(`Ψ(1) = [[0, 0], [0, 1]]`), the long-run variance of `Δy_{1t} + Δy_{2t}`,
`(1, 1)Ψ(1)ΩΨ(1)'(1, 1)' = Ω₂₂`, is positive, so `y_{1t} + y_{2t}` is I(1). -/
theorem review_10_1_1 {Ω : Matrix (Fin 2) (Fin 2) ℝ} (hΩ : Ω.PosDef) :
    ![1, 1] ⬝ᵥ ((!![0, 0; 0, 1] * Ω * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *ᵥ
      ![1, 1]) = Ω 1 1 ∧ 0 < Ω 1 1 := by
  refine ⟨?_, hΩ.diag_pos⟩
  simp [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Hayashi, **Review Question 10.1.2** (pp. 632–633), the Stock–Watson common-trend
representation: if `G` is nonsingular (inverse `G⁻¹ = Gi`) with `Ψ(1)G = [F ⋮ 0]`, then
`Ψ(1)w_t = Fτ_t` with `τ_t` the first `n − h` elements of `G⁻¹w_t`, and
`Var(Δτ_t) = [G⁻¹ΩG⁻¹']₁₁` is positive definite. -/
theorem review_10_1_2 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq μ] {C : Matrix ι ι ℝ} {G : Matrix ι (κ ⊕ μ) ℝ}
    {Gi : Matrix (κ ⊕ μ) ι ℝ} (hGGi : G * Gi = 1) (hGiG : Gi * G = 1) {F : Matrix ι κ ℝ}
    (hCG : C * G = Matrix.fromCols F 0) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (w : ι → ℝ) :
    C *ᵥ w = F *ᵥ (fun k => (Gi *ᵥ w) (Sum.inl k)) ∧
      ((Gi * Ω * Giᵀ).submatrix Sum.inl Sum.inl).PosDef := by
  refine ⟨?_, ?_⟩
  · calc C *ᵥ w = (C * G) *ᵥ (Gi *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hGGi, Matrix.mul_one]
      _ = F *ᵥ (fun k => (Gi *ᵥ w) (Sum.inl k)) := by
          rw [hCG, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]; rfl
  · have hinj : Function.Injective Gi.vecMul := fun x y hxy => by
      have hxy' : x ᵥ* Gi = y ᵥ* Gi := hxy
      have := congrArg (fun v => v ᵥ* G) hxy'
      simpa only [Matrix.vecMul_vecMul, hGiG, Matrix.vecMul_one] using this
    have hP := hΩ.mul_mul_conjTranspose_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hP
    exact hP.submatrix Sum.inl_injective

/-- Hayashi, **Review Question 10.2.1(a)** (p. 642): in the triangular representation
(variables `y = (y₁, y₂)`, `A = [I_h; −Γ]` collecting `h` cointegrating vectors, cointegration rank
`h`), the rows of `Ψ₂(1)` (the last `n − h` rows of `Ψ(1)`) are linearly independent: otherwise
`(0', b')` would be a further cointegrating vector and the rank would be at least `h + 1`. -/
theorem review_10_2_1_a {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    {Ψ1 : Matrix (κ ⊕ ν) (κ ⊕ ν) ℝ} (Γ : Matrix ν κ ℝ)
    (hA : ∀ k, Sum.elim (Pi.single k 1) (fun m => -Γ m k) ᵥ* Ψ1 = 0)
    (hrank : cointRank Ψ1 = Fintype.card κ) :
    LinearIndependent ℝ fun m => Ψ1 (Sum.inr m) := by
  set a : κ → κ ⊕ ν → ℝ := fun k => Sum.elim (Pi.single k 1) (fun m => -Γ m k) with ha
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := congrFun hg (Sum.inl k)
    simpa [ha, Finset.sum_apply, Pi.single_apply] using this
  have hsub : Submodule.span ℝ (Set.range a) ≤ leftKer Ψ1 := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (mem_leftKer _ _).2 (hA k)
  have heq := Submodule.eq_of_le_of_finrank_eq hsub (by
    rw [finrank_span_eq_card hli, ← hrank, cointRank])
  rw [← coint_sub_not_iff Ψ1 Sum.inr]
  intro b hb
  have hv : (Sum.elim 0 b : κ ⊕ ν → ℝ) ∈ leftKer Ψ1 := by
    rw [mem_leftKer]
    ext j
    have := congrFun hb j
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using this
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  have hc0 : ∀ k, c k = 0 := fun k => by
    have := congrFun hc (Sum.inl k)
    simpa [ha, Finset.sum_apply, Pi.single_apply] using this
  have := hc.symm
  simp only [hc0, zero_smul, Finset.sum_const_zero] at this
  funext m
  simpa using congrFun this (Sum.inr m)

/-- Hayashi, **Review Question 10.2.1(b)** (p. 642): `Ψ*₁(L) = (I_h, −Γ')α(L)` (10.2.40) is
absolutely summable (as is `Ψ₂(L)`), since `α(L)` is under one-summability. -/
theorem review_10_2_1_b {ι κ : Type*} [Fintype ι] {Ψ : Matrix ι ι ℝ⟦X⟧} (hΨ : LagOneSummable Ψ)
    (M : Matrix κ ι ℝ) : LagAbsSummable (M.map C * lagBN Ψ) ∧ LagAbsSummable Ψ :=
  ⟨lagAbs_mul (lagAbs_const M) (lagBN_abs hΨ), lagOneSummable_abs hΨ⟩

/-- Hayashi, **Review Question 10.2.1(c)** (p. 642): for Example 10.3, `z*_t = (1, −γ)η_t` with
`η_t = α₀ε_t`, `α₀ = −Ψ₁` (10.1.17), and `u_{2t} = ε_{2t}`, so `Ψ*₀ = [[1, −γ], [0, 1]]`. It is
not diagonal iff `γ ≠ 0` (the printed question omits this condition: for `γ = 0`, `Ψ*₀ = I`). -/
theorem review_10_2_1_c (γ : ℝ) :
    ![1, -γ] ᵥ* lagCoeff 0 (lagBN (exPsi γ)) = ![1, -γ] ∧
      lagCoeff 0 (exPsi γ) 1 = ![0, 1] ∧
      (¬ (!![1, -γ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsDiag ↔ γ ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [example_10_2_alpha]
    ext i; fin_cases i <;> simp [exPsi1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [lagCoeff, exPsi_coeff]
  · constructor
    · intro h hγ
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro hγ hdiag
      exact hγ (by simpa using hdiag (i := 0) (j := 1) (by decide))

/-- Hayashi, **Review Question 10.2.2** (p. 642): from the triangular representation (10.2.11),
`y_{1t} = μ + γy_{2t} + (ε_{1t} − γε_{2t})`, `Δy_{2t} = δ₂ + ε_{2t}`, first differencing gives
the VMA (10.1.12) with `δ₁ = γδ₂`: `Δy_{1t} = γδ₂ + ε_{1t} − ε_{1,t−1} + γε_{2,t−1}`. -/
theorem review_10_2_2 {γ μ δ2 : ℝ} {y1 y2 e1 e2 : ℕ → ℝ}
    (h1 : ∀ t, y1 t = μ + γ * y2 t + (e1 t - γ * e2 t))
    (h2 : ∀ t, y2 (t + 1) - y2 t = δ2 + e2 (t + 1)) (t : ℕ) :
    y1 (t + 1) - y1 t = γ * δ2 + e1 (t + 1) - e1 t + γ * e2 t := by
  rw [h1, h1]
  linear_combination γ * h2 t

/-- Hayashi, **Review Question 10.2.3** (p. 642): for `γ ≠ 0`, `B = (γ, 0)'`, `A = (1/γ, −1)'`
is an alternative decomposition of `Φ(1) = [[1, −γ], [0, 0]]`, and its error-correction term
`B(A'y_{t−1})` equals that of (10.2.32). -/
theorem review_10_2_3 {γ : ℝ} (hγ : γ ≠ 0) (y : Fin 2 → ℝ) :
    (!![γ; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1 / γ; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ =
        !![1, -γ; 0, 0] ∧
      (!![γ; 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
          ((!![1 / γ; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ y) =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
          ((!![1; -γ] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hγ]
  · ext i; fin_cases i <;> first | (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; done) |
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp)

/-- Hayashi, Review Question 10.2.3: the alternative decomposition needs `γ ≠ 0`; for `γ = 0`,
`B = (0, 0)'` and `BA' = 0 ≠ Φ(1)`. -/
theorem review_10_2_3_counterexample :
    (!![0; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1 / 0; -1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ ≠
      !![1, -0; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at this

/-- The VAR polynomial of Review Question 10.2.4: `Φ(L) = diag(1 − 2L + L², 1 − ρL, 1)`. -/
noncomputable def rq4Phi (ρ : ℝ) : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) :=
  Matrix.diagonal ![(1 - Polynomial.X) ^ 2, 1 - Polynomial.C ρ * Polynomial.X, 1]

/-- Hayashi, **Review Question 10.2.4** (p. 643): `|Φ(z)| = (1 − z)²(1 − ρz)`. -/
theorem review_10_2_4_det (ρ : ℝ) :
    (rq4Phi ρ).det = (1 - Polynomial.X) ^ 2 * (1 - Polynomial.C ρ * Polynomial.X) := by
  rw [rq4Phi, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Review Question 10.2.4: for `0 < |ρ| < 1`, `|Φ(z)| = 0` has the double unit root and the root
`1/ρ` outside the unit circle, and no other roots. -/
theorem review_10_2_4_roots {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (z : ℂ) :
    (((rq4Phi ρ).det.map Complex.ofRealHom).eval z = 0 ↔ z = 1 ∨ z = (ρ : ℂ)⁻¹) ∧
      1 < ‖((ρ : ℂ)⁻¹)‖ := by
  refine ⟨?_, ?_⟩
  · rw [review_10_2_4_det]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, pow_eq_zero_iff (two_ne_zero), sub_eq_zero]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · right; exact eq_inv_of_mul_eq_one_right h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · right; rw [h]; simp [hρc]
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact one_lt_inv_iff₀.2 ⟨abs_pos.2 hρ0, hρ1⟩

/-- Review Question 10.2.4: "three roots" needs `ρ ≠ 0` (which `|ρ| < 1` allows): for `ρ = 0`,
`|Φ(z)| = (1 − z)²` and `z = 1` is the only root. -/
theorem review_10_2_4_rho_zero (z : ℂ) :
    ((rq4Phi 0).det.map Complex.ofRealHom).eval z = 0 ↔ z = 1 := by
  rw [review_10_2_4_det]
  simp only [map_zero, zero_mul, sub_zero, mul_one, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_comm]

/-- Hayashi, **Review Question 10.2.4** (p. 643) and p. 637: the system is not I(1): no
absolutely summable `Ψ(L)` satisfies `Φ(L)Ψ(L) = (1 − L)I₃` (its `(1, 1)` element would be
`(1 − L)⁻¹ = 1 + L + L² + ⋯`), although `Φ(z)` has unit roots and (for `ρ ≠ 0`) one root
outside the unit circle. -/
theorem review_10_2_4_not_I1 (ρ : ℝ) (Ψ : Matrix (Fin 3) (Fin 3) ℝ⟦X⟧) (hΨ : LagAbsSummable Ψ)
    (h : (rq4Phi ρ).map (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* ℝ⟦X⟧) * Ψ =
      (1 - X : ℝ⟦X⟧) • 1) : False := by
  have h00 := congrFun (congrFun h 0) 0
  simp only [rq4Phi, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.cons_val_zero, map_pow, map_sub,
    map_one] at h00
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at h00
  have hne : (1 - X : ℝ⟦X⟧) ≠ 0 := fun h0 => by
    have := congrArg (coeff 0) h0
    simp at this
  have h1 : (1 - X : ℝ⟦X⟧) * Ψ 0 0 = 1 := by
    have : (1 - X : ℝ⟦X⟧) * ((1 - X) * Ψ 0 0) = (1 - X) * 1 := by
      rw [← mul_assoc, ← sq, h00, mul_one]
    exact mul_left_cancel₀ hne this
  have hc : ∀ j, coeff j (Ψ 0 0) = 1 := by
    intro j
    induction j with
    | zero =>
      have := congrArg (coeff 0) h1
      simpa [sub_mul] using this
    | succ n ih =>
      have := congrArg (coeff (n + 1)) h1
      simp [sub_mul, coeff_succ_X_mul, ih] at this
      linarith
  have := (hΨ 0 0).tendsto_atTop_zero
  simp only [hc, abs_one] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Hayashi.Cointegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Johansen's likelihood in VAR and VECM form

Hayashi, *Econometrics* (2000), §10.2, pp. 640–641, (10.2.33)–(10.2.38). The (average,
conditional) Gaussian log likelihood of the VAR (10.2.13) is
`Q_T = −(n/2)log(2π) + (1/2)log|Ω⁻¹| − (1/2T) Σ_t (y_t − Π'x_t)'Ω⁻¹(y_t − Π'x_t)` (10.2.33)
(`johansenQ`, a function of the residuals). With `ζ₀ = −Φ(1)` (10.2.35):

* the VAR residual `y_t − α* − Φ₁y_{t−1} − ⋯ − Φ_py_{t−p}` equals the VECM residual
  `Δy_t − α* − ζ₀y_{t−1} − ζ₁Δy_{t−1} − ⋯ − ζ_{p−1}Δy_{t−p+1}` (10.2.36)
  (`eq_10_2_36`), so (10.2.33) and (10.2.37) are the same function (`eq_10_2_37`);
* (10.2.35) and (10.2.24) are a one-to-one mapping: `Φ_s = ζ_s − ζ_{s−1}` (`s ≥ 2`) and
  `Φ₁ = I + ζ₀ + ζ₁` recover the VAR coefficients (`eq_10_2_35_recover`);
* the reduced rank condition is `ζ₀ = −BA'` (`eq_10_2_35_reduced`).

The maximisation (reduced-rank regression, canonical correlations) and the asymptotics of the
likelihood-ratio rank test are not derived in the book and are not formalised.
-/

namespace Hayashi.Cointegration

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hayashi, **(10.2.33)**, p. 640: the average log likelihood as a function of `Ω` and the
residuals `r_t`, `t = 1, …, T`. -/
noncomputable def johansenQ (T : ℕ) (Ω : Matrix ι ι ℝ) (r : ℤ → ι → ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log (Ω⁻¹).det -
    1 / (2 * T) * ∑ t ∈ range T, r ((t : ℤ) + 1) ⬝ᵥ (Ω⁻¹ *ᵥ r ((t : ℤ) + 1))

omit [DecidableEq ι] in
/-- Hayashi, **(10.2.36)**, p. 641: the VAR residual equals the VECM residual with
`ζ₀ = −Φ(1)`. -/
theorem eq_10_2_36 (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) [DecidableEq ι] (αs : ι → ℝ)
    (y : ℤ → ι → ℝ) (t : ℤ) :
    y t - (αs + ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j)) =
      (y t - y (t - 1)) - (αs + (-varOne p Φc) *ᵥ y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (y (t - s) - y (t - s - 1))) := by
  rw [vecm_identity p Φc (fun j => y (t - j))]
  simp only [Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub]
  rw [varOne, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Hayashi, **(10.2.37)**, p. 641: the log likelihood written with the VECM parameters equals
(10.2.33). -/
theorem eq_10_2_37 (T p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) (αs : ι → ℝ) (Ω : Matrix ι ι ℝ)
    (y : ℤ → ι → ℝ) :
    johansenQ T Ω (fun t => y t - (αs + ∑ j ∈ Ico 1 (p + 1), Φc j *ᵥ y (t - j))) =
      johansenQ T Ω (fun t => (y t - y (t - 1)) - (αs + (-varOne p Φc) *ᵥ y (t - 1) +
        ∑ s ∈ Ico 1 p, vecmZeta p Φc s *ᵥ (y (t - s) - y (t - s - 1)))) := by
  congr 1
  funext t
  exact eq_10_2_36 p Φc αs y t

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, **(10.2.35)** with (10.2.24), p. 641: the VECM coefficients determine the VAR
coefficients: `Φ_s = ζ_s − ζ_{s−1}` for `2 ≤ s ≤ p` and `Φ₁ = I + ζ₀ + ζ₁`, where
`ζ₀ = −Φ(1)` (and `ζ_p = 0`). -/
theorem eq_10_2_35_recover [DecidableEq ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) :
    (∀ s, 2 ≤ s → s ≤ p → Φc s = vecmZeta p Φc s - vecmZeta p Φc (s - 1)) ∧
      (1 ≤ p → Φc 1 = 1 + (-varOne p Φc) + vecmZeta p Φc 1) ∧ vecmZeta p Φc p = 0 := by
  have hstep : ∀ s, 1 ≤ s → s ≤ p → vecmZeta p Φc (s - 1) = -Φc s + vecmZeta p Φc s := by
    intro s hs1 hsp
    rw [vecmZeta, vecmZeta, show s - 1 + 1 = s by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show s < p + 1 by omega), neg_add]
  refine ⟨fun s hs2 hsp => ?_, fun hp => ?_, by simp [vecmZeta]⟩
  · rw [hstep s (by omega) hsp]; abel
  · have h0 := hstep 1 le_rfl hp
    simp only [Nat.sub_self] at h0
    have hv : -varOne p Φc = -1 + -vecmZeta p Φc 0 := by
      rw [varOne, vecmZeta, zero_add]; abel
    rw [hv, h0]; abel

omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, p. 641: the reduced rank condition in VECM form is `ζ₀ = −BA'`. -/
theorem eq_10_2_35_reduced [DecidableEq ι] (p : ℕ) (Φc : ℕ → Matrix ι ι ℝ) {h : Type*}
    [Fintype h] (A B : Matrix ι h ℝ) :
    -varOne p Φc = -(B * Aᵀ) ↔ varOne p Φc = B * Aᵀ := neg_inj

end Hayashi.Cointegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bivariate DOLS projection algebra

Hayashi, *Econometrics* (2000), §10.4, pp. 652–656. In the bivariate triangular system (10.4.2)
`y_{1t} = γy_{2t} + z*_t`, `Δy_{2t} = u_{2t}`, all second moments are computed with zero means,
so covariances are `E(XY)`. The hypotheses are the second-moment content of "`(z*_t, u_{2t})` is
i.i.d. with mean zero" (no correlation across different dates) and `Cov(y_{2,0}, ·) = 0`.

* **(10.4.3)** `Cov(y_{2t}, z*_t) = Cov(u_{2t}, z*_t)` (`eq_10_4_3`).
* **(10.4.4)**: with `β₀ = Cov(u_{2t}, z*_t)/Var(u_{2t})` and `v_t = z*_t − β₀u_{2t}`,
  `Cov(u_{2t}, v_t) = 0` (`eq_10_4_4`); **(10.4.5)** the augmented cointegrating regression
  (`eq_10_4_5`); **(10.4.6)** `Cov(Δy_{2s}, v_t) = 0` for all `s, t` (`eq_10_4_6`);
  **(10.4.7)** strict exogeneity of the level `y_{2s}` (`eq_10_4_7`, from any errors uncorrelated
  with all `Δy_{2s}` and with `y_{2,0}`).
* **(10.4.9)–(10.4.11)**: with finitely many leads and lags,
  `z*_t = Σ_{|j|≤p} β_jΔy_{2,t−j} + v_t` turns the cointegrating regression into the DOLS
  regression (`eq_10_4_11`), and the level regressor stays strictly exogenous whenever `v_t` is
  uncorrelated with every `Δy_{2s}` (`eq_10_4_7`).
* **(10.4.14)–(10.4.15)**: the `t`-value with the standard error rescaled by `λ̂_v/s` is the usual
  `t`-value times `s/λ̂_v` (`eq_10_4_15`).
-/

namespace Hayashi.Cointegration

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `E(XY)` is integrable for square-integrable `X`, `Y`. -/
theorem dols_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-- Hayashi, **(10.4.7)**, p. 653: if `y_{2t} = y_{2,0} + Δy_{2,1} + ⋯ + Δy_{2t}` and `w` is
uncorrelated with `y_{2,0}` and with every `Δy_{2s}`, then `w` is uncorrelated with every level
`y_{2t}`. -/
theorem eq_10_4_7 {u : ℕ → Ω → ℝ} {y0 w : Ω → ℝ} (hu : ∀ s, MemLp (u s) 2 P) (hy0 : MemLp y0 2 P)
    (hw : MemLp w 2 P) (h0 : ∫ ω, y0 ω * w ω ∂P = 0) (hs : ∀ s, ∫ ω, u (s + 1) ω * w ω ∂P = 0)
    (t : ℕ) : ∫ ω, (y0 ω + ∑ s ∈ range t, u (s + 1) ω) * w ω ∂P = 0 := by
  simp only [add_mul, Finset.sum_mul]
  rw [integral_add (dols_integrable_mul hy0 hw)
    (integrable_finsetSum _ fun s _ => dols_integrable_mul (hu _) hw),
    integral_finsetSum _ fun s _ => dols_integrable_mul (hu _) hw, h0]
  simp [hs]

/-- Hayashi, **(10.4.3)**, p. 652: `Cov(y_{2t}, z*_t) = Cov(u_{2t}, z*_t)` when
`Cov(y_{2,0}, z*_t) = 0` and `u_{2s}` is uncorrelated with `z*_t` for `s ≠ t`. -/
theorem eq_10_4_3 {u z : ℕ → Ω → ℝ} {y0 : Ω → ℝ} (hu : ∀ s, MemLp (u s) 2 P)
    (hz : ∀ s, MemLp (z s) 2 P) (hy0 : MemLp y0 2 P) (h0 : ∀ t, ∫ ω, y0 ω * z t ω ∂P = 0)
    (hcross : ∀ s t, s ≠ t → ∫ ω, u s ω * z t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (y0 ω + ∑ s ∈ range t, u (s + 1) ω) * z t ω ∂P =
      if t = 0 then 0 else ∫ ω, u t ω * z t ω ∂P := by
  simp only [add_mul, Finset.sum_mul]
  rw [integral_add (dols_integrable_mul hy0 (hz t))
    (integrable_finsetSum _ fun s _ => dols_integrable_mul (hu _) (hz t)),
    integral_finsetSum _ fun s _ => dols_integrable_mul (hu _) (hz t), h0, zero_add]
  rcases t with _ | t
  · simp
  · rw [Finset.sum_eq_single t (fun s hs hst => hcross _ _ (by
      have := Finset.mem_range.1 hs; omega)) (by simp)]
    simp

/-- Hayashi, **(10.4.4)**, p. 652: the projection error `v_t = z*_t − β₀u_{2t}`,
`β₀ = Cov(u_{2t}, z*_t)/Var(u_{2t})`, is uncorrelated with `u_{2t}`. -/
theorem eq_10_4_4 {u z : Ω → ℝ} (hu : MemLp u 2 P) (hz : MemLp z 2 P)
    (hvar : ∫ ω, u ω * u ω ∂P ≠ 0) :
    ∫ ω, u ω * (z ω - (∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * u ω) ∂P = 0 := by
  simp only [mul_sub]
  rw [integral_sub (dols_integrable_mul hu hz) ((dols_integrable_mul hu hu).const_mul
    ((∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P)) |>.congr (by
      filter_upwards with ω; ring))]
  have : ∫ ω, u ω * ((∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * u ω) ∂P =
      (∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * ∫ ω, u ω * u ω ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [this, div_mul_cancel₀ _ hvar, sub_self]

/-- Hayashi, **(10.4.5)**, p. 652: substituting `z*_t = β₀Δy_{2t} + v_t` into the cointegrating
regression gives the augmented cointegrating regression `y_{1t} = γy_{2t} + β₀Δy_{2t} + v_t`. -/
theorem eq_10_4_5 {γ β0 y1 y2 dy2 z v : ℝ} (h1 : y1 = γ * y2 + z) (hz : z = β0 * dy2 + v) :
    y1 = γ * y2 + β0 * dy2 + v := by
  rw [h1, hz]; ring

/-- Hayashi, **(10.4.6)**, p. 652: for `s ≠ t`,
`Cov(Δy_{2s}, v_t) = Cov(u_{2s}, z*_t) − β₀Cov(u_{2s}, u_{2t}) = 0` (no correlation across
dates); together with (10.4.4), `Δy_{2s}` is uncorrelated with `v_t` for all `s, t`. -/
theorem eq_10_4_6 {us zt ut : Ω → ℝ} (hus : MemLp us 2 P) (hzt : MemLp zt 2 P)
    (hut : MemLp ut 2 P) (β0 : ℝ) (h1 : ∫ ω, us ω * zt ω ∂P = 0)
    (h2 : ∫ ω, us ω * ut ω ∂P = 0) : ∫ ω, us ω * (zt ω - β0 * ut ω) ∂P = 0 := by
  simp only [mul_sub]
  rw [integral_sub (dols_integrable_mul hus hzt) ((dols_integrable_mul hus hut).const_mul β0
    |>.congr (by filter_upwards with ω; ring))]
  have : ∫ ω, us ω * (β0 * ut ω) ∂P = β0 * ∫ ω, us ω * ut ω ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [this, h1, h2, mul_zero, sub_zero]

/-- Hayashi, **(10.4.9)–(10.4.11)**, p. 655: with the two-sided projection truncated at `p`
leads and lags, `z*_t = Σ_{j=−p}^{p} β_jΔy_{2,t−j} + v_t`, the cointegrating regression becomes
the DOLS regression `y_{1t} = γy_{2t} + Σ_{j=−p}^{p} β_jΔy_{2,t−j} + v_t`. -/
theorem eq_10_4_11 {γ : ℝ} {y1 y2 z v : ℤ → ℝ} (dy2 : ℤ → ℝ) (p : ℕ) (β : ℤ → ℝ)
    (h1 : ∀ t, y1 t = γ * y2 t + z t)
    (hz : ∀ t, z t = ∑ j ∈ Icc (-(p : ℤ)) p, β j * dy2 (t - j) + v t) (t : ℤ) :
    y1 t = γ * y2 t + ∑ j ∈ Icc (-(p : ℤ)) p, β j * dy2 (t - j) + v t := by
  rw [h1, hz]; ring

/-- Hayashi, **(10.4.14)–(10.4.15)**, p. 656: the `t`-value computed with the rescaled standard
error `(λ̂_v/s) × (usual standard error)` equals `(s/λ̂_v)·t`. -/
theorem eq_10_4_15 {num se s lam : ℝ} (hse : se ≠ 0) (hs : s ≠ 0) (hlam : lam ≠ 0) :
    num / (lam / s * se) = s / lam * (num / se) := by
  field_simp

end Hayashi.Cointegration

set_option linter.style.longLine false
#print axioms Hayashi.Cointegration.SerGeom
#print axioms Hayashi.Cointegration.serGeom_add
#print axioms Hayashi.Cointegration.serGeom_neg
#print axioms Hayashi.Cointegration.serGeom_sub
#print axioms Hayashi.Cointegration.serGeom_mul
#print axioms Hayashi.Cointegration.serGeom_C
#print axioms Hayashi.Cointegration.serGeom_zero
#print axioms Hayashi.Cointegration.serGeom_one
#print axioms Hayashi.Cointegration.serGeom_X
#print axioms Hayashi.Cointegration.serGeom_sum
#print axioms Hayashi.Cointegration.serGeom_pow
#print axioms Hayashi.Cointegration.serGeom_coe
#print axioms Hayashi.Cointegration.serGeom_oneSummable
#print axioms Hayashi.Cointegration.serGeom_abs
#print axioms Hayashi.Cointegration.serGeom_inv_poly
#print axioms Hayashi.Cointegration.ser_tsum_mul
#print axioms Hayashi.Cointegration.ser_abs_mul
#print axioms Hayashi.Cointegration.ser_tsum_one_sub_X
#print axioms Hayashi.Cointegration.ser_tsum_C
#print axioms Hayashi.Cointegration.lagCoeff
#print axioms Hayashi.Cointegration.LagAbsSummable
#print axioms Hayashi.Cointegration.LagOneSummable
#print axioms Hayashi.Cointegration.LagGeom
#print axioms Hayashi.Cointegration.lagOne
#print axioms Hayashi.Cointegration.lagOne_apply
#print axioms Hayashi.Cointegration.lagOneSummable_abs
#print axioms Hayashi.Cointegration.lagGeom_oneSummable
#print axioms Hayashi.Cointegration.lagGeom_abs
#print axioms Hayashi.Cointegration.lagGeom_add
#print axioms Hayashi.Cointegration.lagGeom_sub
#print axioms Hayashi.Cointegration.lagGeom_smul
#print axioms Hayashi.Cointegration.lagGeom_mul
#print axioms Hayashi.Cointegration.lagGeom_map_coe
#print axioms Hayashi.Cointegration.lagGeom_const
#print axioms Hayashi.Cointegration.lagGeom_one
#print axioms Hayashi.Cointegration.lagOne_mul
#print axioms Hayashi.Cointegration.lagAbs_mul
#print axioms Hayashi.Cointegration.lagAbs_add
#print axioms Hayashi.Cointegration.lagAbs_const
#print axioms Hayashi.Cointegration.lagOne_add
#print axioms Hayashi.Cointegration.lagOne_const
#print axioms Hayashi.Cointegration.lagOne_one
#print axioms Hayashi.Cointegration.lagOne_one_sub_X_smul
#print axioms Hayashi.Cointegration.lagBN
#print axioms Hayashi.Cointegration.lagBN_coeff
#print axioms Hayashi.Cointegration.eq_10_1_14
#print axioms Hayashi.Cointegration.lagBN_abs
#print axioms Hayashi.Cointegration.lag_eval_zero
#print axioms Hayashi.Cointegration.lag_cancel_one_sub_X
#print axioms Hayashi.Cointegration.lag_bn_identity
#print axioms Hayashi.Cointegration.leftKer
#print axioms Hayashi.Cointegration.mem_leftKer
#print axioms Hayashi.Cointegration.coint_rank_add_leftKer
#print axioms Hayashi.Cointegration.IsCointVec
#print axioms Hayashi.Cointegration.cointRank
#print axioms Hayashi.Cointegration.eq_10_1_22
#print axioms Hayashi.Cointegration.coint_rank_lt
#print axioms Hayashi.Cointegration.coint_not_iff_det
#print axioms Hayashi.Cointegration.coint_lrv_posDef_iff
#print axioms Hayashi.Cointegration.coint_not_iff_lrv_posDef
#print axioms Hayashi.Cointegration.coint_lrv_diag_pos
#print axioms Hayashi.Cointegration.coint_sub_not_iff
#print axioms Hayashi.Cointegration.coint_sub_lrv_posDef_iff
#print axioms Hayashi.Cointegration.coint_rest_iff
#print axioms Hayashi.Cointegration.eq_10_1_25
#print axioms Hayashi.Cointegration.eq_10_1_25_mem
#print axioms Hayashi.Cointegration.review_10_1_4
#print axioms Hayashi.Cointegration.review_10_1_5
#print axioms Hayashi.Cointegration.eq_10_2_6
#print axioms Hayashi.Cointegration.vmaPath
#print axioms Hayashi.Cointegration.bnv_coord_stationary
#print axioms Hayashi.Cointegration.eq_10_1_15
#print axioms Hayashi.Cointegration.eq_10_1_16
#print axioms Hayashi.Cointegration.eq_10_1_19
#print axioms Hayashi.Cointegration.eq_10_1_21
#print axioms Hayashi.Cointegration.eq_10_1_24
#print axioms Hayashi.Cointegration.eq_10_2_8
#print axioms Hayashi.Cointegration.coint_gamma_unique
#print axioms Hayashi.Cointegration.gr_det_ne_zero_of_rank
#print axioms Hayashi.Cointegration.gr_gram_det
#print axioms Hayashi.Cointegration.gr_gram_inv_mul
#print axioms Hayashi.Cointegration.gr_rows_inv
#print axioms Hayashi.Cointegration.gr_map_C_eval
#print axioms Hayashi.Cointegration.gr_map_C_ev
#print axioms Hayashi.Cointegration.ser_tsum_coe
#print axioms Hayashi.Cointegration.lagOne_map_coe
#print axioms Hayashi.Cointegration.grN
#print axioms Hayashi.Cointegration.grD
#print axioms Hayashi.Cointegration.grDt
#print axioms Hayashi.Cointegration.gr_D_mul_Dt
#print axioms Hayashi.Cointegration.gr_factor
#print axioms Hayashi.Cointegration.gr_cols_inv
#print axioms Hayashi.Cointegration.gr_map_smul_one
#print axioms Hayashi.Cointegration.gr_eval_one
#print axioms Hayashi.Cointegration.gr_poly_identity
#print axioms Hayashi.Cointegration.gr_N_coeff_zero
#print axioms Hayashi.Cointegration.gr_N_one_det
#print axioms Hayashi.Cointegration.gr_N_roots
#print axioms Hayashi.Cointegration.granger_representation
#print axioms Hayashi.Cointegration.vecm_telescope
#print axioms Hayashi.Cointegration.varLag
#print axioms Hayashi.Cointegration.varOne
#print axioms Hayashi.Cointegration.vecmZeta
#print axioms Hayashi.Cointegration.vecmLag
#print axioms Hayashi.Cointegration.vecm_identity
#print axioms Hayashi.Cointegration.eq_10_2_22
#print axioms Hayashi.Cointegration.eq_10_2_25
#print axioms Hayashi.Cointegration.eq_10_2_13
#print axioms Hayashi.Cointegration.eq_10_2_27
#print axioms Hayashi.Cointegration.vecm_delta_star
#print axioms Hayashi.Cointegration.var_lag_decomp
#print axioms Hayashi.Cointegration.eq_10_2_18
#print axioms Hayashi.Cointegration.eq_10_2_20
#print axioms Hayashi.Cointegration.eq_10_2_21
#print axioms Hayashi.Cointegration.eq_10_2_21_nonunique
#print axioms Hayashi.Cointegration.eq_10_2_21_coint
#print axioms Hayashi.Cointegration.varLag_eval
#print axioms Hayashi.Cointegration.varLag_eval_complex
#print axioms Hayashi.Cointegration.vecmLag_eval_one
#print axioms Hayashi.Cointegration.granger_var
#print axioms Hayashi.Cointegration.eq_10_1_26
#print axioms Hayashi.Cointegration.exPsi1
#print axioms Hayashi.Cointegration.exPsiPoly
#print axioms Hayashi.Cointegration.exPsi
#print axioms Hayashi.Cointegration.example_10_1
#print axioms Hayashi.Cointegration.exPsi_coeff
#print axioms Hayashi.Cointegration.example_10_2_alpha
#print axioms Hayashi.Cointegration.example_10_2_levels
#print axioms Hayashi.Cointegration.example_10_2_trend
#print axioms Hayashi.Cointegration.example_10_2_coint
#print axioms Hayashi.Cointegration.example_10_2_rank
#print axioms Hayashi.Cointegration.example_10_3
#print axioms Hayashi.Cointegration.exPhi1
#print axioms Hayashi.Cointegration.example_10_4
#print axioms Hayashi.Cointegration.example_10_4_vecm
#print axioms Hayashi.Cointegration.ex_rank_col
#print axioms Hayashi.Cointegration.example_10_4_granger
#print axioms Hayashi.Cointegration.review_10_1_1
#print axioms Hayashi.Cointegration.review_10_1_2
#print axioms Hayashi.Cointegration.review_10_2_1_a
#print axioms Hayashi.Cointegration.review_10_2_1_b
#print axioms Hayashi.Cointegration.review_10_2_1_c
#print axioms Hayashi.Cointegration.review_10_2_2
#print axioms Hayashi.Cointegration.review_10_2_3
#print axioms Hayashi.Cointegration.review_10_2_3_counterexample
#print axioms Hayashi.Cointegration.rq4Phi
#print axioms Hayashi.Cointegration.review_10_2_4_det
#print axioms Hayashi.Cointegration.review_10_2_4_roots
#print axioms Hayashi.Cointegration.review_10_2_4_rho_zero
#print axioms Hayashi.Cointegration.review_10_2_4_not_I1
#print axioms Hayashi.Cointegration.johansenQ
#print axioms Hayashi.Cointegration.eq_10_2_36
#print axioms Hayashi.Cointegration.eq_10_2_37
#print axioms Hayashi.Cointegration.eq_10_2_35_recover
#print axioms Hayashi.Cointegration.eq_10_2_35_reduced
#print axioms Hayashi.Cointegration.dols_integrable_mul
#print axioms Hayashi.Cointegration.eq_10_4_7
#print axioms Hayashi.Cointegration.eq_10_4_3
#print axioms Hayashi.Cointegration.eq_10_4_4
#print axioms Hayashi.Cointegration.eq_10_4_5
#print axioms Hayashi.Cointegration.eq_10_4_6
#print axioms Hayashi.Cointegration.eq_10_4_11
#print axioms Hayashi.Cointegration.eq_10_4_15
