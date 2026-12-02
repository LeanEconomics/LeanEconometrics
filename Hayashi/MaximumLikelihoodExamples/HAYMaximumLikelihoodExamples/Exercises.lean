/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.SerialML
import EMFAsymptotics.LLN
import HAYExtremumEstimators.Basic

/-!
# Analytical Exercises of Chapter 8 (Hayashi, pp. 551–555)

* `exercise_8_1`: `|(1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'| ≥ |(1/n)Σv̂_tv̂_t'|` via the
  add-and-subtract decomposition and `|A + B| ≥ |A|` for positive semidefinite `A`, `B`.
* `exercise_8_2_pop`, `exercise_8_2_posDef`, `exercise_8_2`: `E[(y − Π'x)(y − Π'x)'] =
  Ω₀ + (Π₀ − Π)'E(xx')(Π₀ − Π)`, positive definite, and (strong law) `Ω̂(Π)` is positive
  definite almost surely for all sufficiently large `n`.
* `exercise_8_3_a`: `E(x z_m') = E(xx')[Π₀S_m' : C_m']`, so the rank condition is that
  `[Π₀S_m' : C_m']` have full column rank; `exercise_8_3_c`: the limit
  `Γ₀⁻¹Σ₀(Γ₀⁻¹)' + [Π₀' + Γ⁻¹B]E(xx')[Π₀' + Γ⁻¹B]'` of `Ω̂(δ)` ((7), part (b) is
  `exercise_8_2_pop`) has its smallest determinant only where `ΓΠ₀' + B = 0`;
  `exercise_8_3_d`: (8) for Example 8.1; `exercise_8_3_e`: row `m` of `ΓΠ₀' + B = 0` is (10);
  `exercise_8_3_f`: `δ_m = δ₀ₘ` is the only solution iff the rank condition holds;
  `exercise_8_3_g`: then `(Γ₀, B₀)` is the only solution.
* `exercise_8_4`: an instrument `x_K` excluded from every equation changes neither the rank
  condition nor the 3SLS (= FIML) asymptotic variance (4.5.15).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.MatrixAlgebra Econometrics.Asymptotics

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-- **Hayashi, Analytical Exercise 1**, p. 551: if `X'X` is nonsingular, then for every `Π`,
`|(1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'| ≥ |(1/n)Σv̂_tv̂_t'|` with `v̂_t = y_t − Π̂'x_t`: the
add-and-subtract decomposition (`mvr_omegaHat_decomp`) and `|A + B| ≥ |A|` for positive
semidefinite `A`, `B` (`mvr_det_add_le`). -/
theorem exercise_8_1 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    mvrOmegaHat Y X Pm = mvrOmegaHat Y X (mvrPiHat Y X) +
        (n : ℝ)⁻¹ • ((mvrPiHat Y X - Pm)ᵀ * (Xᵀ * X) * (mvrPiHat Y X - Pm)) ∧
      (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤ (mvrOmegaHat Y X Pm).det :=
  ⟨mvr_omegaHat_decomp Y X hX Pm, (eq_8_4_14 Y X hX Pm).1⟩

/-- The second-moment matrix `E[uu']` of a random vector, entry by entry. -/
noncomputable def exMom {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Ω → ι → ℝ)
    (w : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ∫ ω, u ω i * w ω j ∂P

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[(a + b)w'] = E[aw'] + E[bw']`. -/
theorem exMom_add_left {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ι → ℝ}
    {w : Ω → κ → ℝ} (ha : ∀ i j, Integrable (fun ω => a ω i * w ω j) P)
    (hb : ∀ i j, Integrable (fun ω => b ω i * w ω j) P) :
    exMom P (fun ω => a ω + b ω) w = exMom P a w + exMom P b w := by
  ext i j
  simp only [exMom, of_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  exact integral_add (ha i j) (hb i j)

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[w(a + b)'] = E[wa'] + E[wb']`. -/
theorem exMom_add_right {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → κ → ℝ}
    {w : Ω → ι → ℝ} (ha : ∀ i j, Integrable (fun ω => w ω i * a ω j) P)
    (hb : ∀ i j, Integrable (fun ω => w ω i * b ω j) P) :
    exMom P w (fun ω => a ω + b ω) = exMom P w a + exMom P w b := by
  ext i j
  simp only [exMom, of_apply, Matrix.add_apply, Pi.add_apply, mul_add]
  exact integral_add (ha i j) (hb i j)

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `E[(Au)w'] = A E[uw']`. -/
theorem exMom_mulVec_left {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → K → ℝ}
    {w : Ω → κ → ℝ} (h : ∀ k j, Integrable (fun ω => u ω k * w ω j) P) (A : Matrix ι K ℝ) :
    exMom P (fun ω => A *ᵥ u ω) w = A * exMom P u w := by
  ext i j
  simp only [exMom, of_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => ((h k j).const_mul (A i k)).congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `E[w(Au)'] = E[wu']A'`. -/
theorem exMom_mulVec_right {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → K → ℝ} {w : Ω → ι → ℝ} (h : ∀ i k, Integrable (fun ω => w ω i * u ω k) P)
    (A : Matrix κ K ℝ) :
    exMom P w (fun ω => A *ᵥ u ω) = exMom P w u * Aᵀ := by
  ext i j
  simp only [exMom, of_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum,
    transpose_apply]
  rw [integral_finsetSum _ fun k _ => ((h i k).const_mul (A j k)).congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_mul_const]
  congr 1
  funext ω
  ring

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552 (the population identity): if `y = Π₀'x + v` with
`E(xv') = 0` and square-integrable `x`, `v`, then for every `Π`,
`E[(y − Π'x)(y − Π'x)'] = E(vv') + (Π₀ − Π)'E(xx')(Π₀ − Π)`. (With `v = Γ₀⁻¹ε` and
`Π₀ − Π = −(Π₀' + Γ⁻¹B)'` this is also Analytical Exercise 3(b), (7).) -/
theorem exercise_8_2_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → K → ℝ}
    {v : Ω → M → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P) (hv : ∀ m, MemLp (fun ω => v ω m) 2 P)
    (horth : ∀ k m, ∫ ω, x ω k * v ω m ∂P = 0) (P0 Pm : Matrix K M ℝ) :
    exMom P (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω)
        (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω) =
      exMom P v v + (P0 - Pm)ᵀ * exMom P x x * (P0 - Pm) := by
  set D := P0 - Pm
  have hr : (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω) = fun ω => v ω + Dᵀ *ᵥ x ω := by
    funext ω
    simp only [D, transpose_sub, sub_mulVec]
    abel
  have hDx : ∀ m, MemLp (fun ω => (Dᵀ *ᵥ x ω) m) 2 P := fun m => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
  have hxv : exMom P x v = 0 := by ext k m; exact horth k m
  have hvx : exMom P v x = 0 := by
    ext m k
    simp only [exMom, of_apply, Matrix.zero_apply, mul_comm (v _ m)]
    exact horth k m
  have hvw : ∀ j, MemLp (fun ω => (v ω + Dᵀ *ᵥ x ω) j) 2 P := fun j => (hv j).add (hDx j)
  rw [hr, exMom_add_left (a := v) (b := fun ω => Dᵀ *ᵥ x ω)
      (fun i j => (hv i).integrable_mul (hvw j)) (fun i j => (hDx i).integrable_mul (hvw j)),
    exMom_add_right (a := v) (b := fun ω => Dᵀ *ᵥ x ω) (fun i j => (hv i).integrable_mul (hv j))
      (fun i j => (hv i).integrable_mul (hDx j)),
    exMom_add_right (a := v) (b := fun ω => Dᵀ *ᵥ x ω) (fun i j => (hDx i).integrable_mul (hv j))
      (fun i j => (hDx i).integrable_mul (hDx j)),
    exMom_mulVec_right (fun i k => (hv i).integrable_mul (hx k)),
    exMom_mulVec_left (fun k j => (hx k).integrable_mul (hv j)),
    exMom_mulVec_left (fun k j => (hx k).integrable_mul (hDx j)),
    exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), hvx, hxv, transpose_transpose]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.mul_assoc]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552 (positive definiteness of the limit): if
`Ω₀ = E(vv')` is positive definite then so is `Ω₀ + (Π₀ − Π)'E(xx')(Π₀ − Π)` (`E(xx')` is
positive semidefinite, Ch 7's `ebas_quad`). -/
theorem exercise_8_2_posDef [Finite M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {x : Ω → Fin p → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P) {Om0 : Matrix M M ℝ}
    (hOm0 : Om0.PosDef) (D : Matrix (Fin p) M ℝ) :
    (Om0 + Dᵀ * exMom P x x * D).PosDef := by
  have := Fintype.ofFinite M
  classical
  refine loewner_posDef_add hOm0 ?_
  have hS : (exMom P x x).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun h => ?_
    · refine IsHermitian.ext fun i j => ?_
      simp only [exMom, of_apply, star_trivial, mul_comm]
    · rw [star_trivial]
      have := Hayashi.ExtremumEstimators.ebas_quad hx h
      rw [show exMom P x x = Hayashi.ExtremumEstimators.ebasMxx P x from rfl, this]
      exact integral_nonneg fun ω => sq_nonneg _
  have h := hS.conjTranspose_mul_mul_same D
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- The data matrix `Y` of the first `n` observations `(y_t, x_t)`. -/
def exYdat {Ω : Type*} (W : ℕ → Ω → (M → ℝ) × (K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) M ℝ := Matrix.of fun t m => (W t ω).1 m

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- The regressor data matrix `X` of the first `n` observations. -/
def exXdat {Ω : Type*} (W : ℕ → Ω → (M → ℝ) × (K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) K ℝ := Matrix.of fun t k => (W t ω).2 k

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552: for an i.i.d. sample `(y_t, x_t)` with
`y_t = Π₀'x_t + v_t`, `E(x_tv_t') = 0`, square-integrable `x_t`, `v_t` and `Ω₀ = E(v_tv_t')`
positive definite, `Ω̂(Π)` is positive definite with probability one for all sufficiently large
`n` (strong law of large numbers, F4's `lln_slln`, plus continuity of the determinant). -/
theorem exercise_8_2 [Finite M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {p : ℕ} {W : ℕ → Ω → (M → ℝ) × (Fin p → ℝ)} (hW : RandomSample P W)
    (P0 : Matrix (Fin p) M ℝ) (hx : ∀ k, MemLp (fun ω => (W 0 ω).2 k) 2 P)
    (hv : ∀ m, MemLp (fun ω => ((W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2) m) 2 P)
    (horth : ∀ k m, ∫ ω, (W 0 ω).2 k * ((W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2) m ∂P = 0)
    (hOm0 : (exMom P (fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2)
      (fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2)).PosDef) (Pm : Matrix (Fin p) M ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm).PosDef := by
  have := Fintype.ofFinite M
  classical
  set v : Ω → M → ℝ := fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2
  set L := exMom P v v + (P0 - Pm)ᵀ * exMom P (fun ω => (W 0 ω).2) (fun ω => (W 0 ω).2) *
    (P0 - Pm)
  have hLpd : L.PosDef := exercise_8_2_posDef hx hOm0 (P0 - Pm)
  have hpop := exercise_8_2_pop (x := fun ω => (W 0 ω).2) (v := v) hx hv horth P0 Pm
  set g : (M → ℝ) × (Fin p → ℝ) → M → ℝ := fun w => w.1 - Pmᵀ *ᵥ w.2
  have hrw : (fun ω => (P0ᵀ *ᵥ (W 0 ω).2 + v ω) - Pmᵀ *ᵥ (W 0 ω).2) = fun ω => g (W 0 ω) := by
    funext ω
    simp only [v, g]
    abel
  rw [hrw] at hpop
  have hgm : Measurable g := by
    refine measurable_fst.sub ?_
    exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
      measurable_snd
  have hL2 : ∀ m, MemLp (fun ω => g (W 0 ω) m) 2 P := fun m => by
    have h2 : MemLp (fun ω => ((P0 - Pm)ᵀ *ᵥ (W 0 ω).2) m) 2 P := by
      simp only [mulVec, dotProduct]
      exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
    have e : (fun ω => g (W 0 ω) m) = fun ω => v ω m + ((P0 - Pm)ᵀ *ᵥ (W 0 ω).2) m := by
      funext ω
      simp only [g, v, Pi.sub_apply, transpose_sub, sub_mulVec]
      ring
    rw [e]
    exact (hv m).add h2
  have hslln : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean
      (fun t ω => g (W t ω) i * g (W t ω) j) n ω) atTop (𝓝 (L i j)) := fun i j => by
    have hrs : RandomSample P (fun t ω => g (W t ω) i * g (W t ω) j) :=
      hW.comp (((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply j).comp hgm))
    have h := lln_slln hrs ((hL2 i).integrable_mul (hL2 j))
    have hLij : L i j = ∫ ω, g (W 0 ω) i * g (W 0 ω) j ∂P := by
      rw [show L = exMom P (fun ω => g (W 0 ω)) (fun ω => g (W 0 ω)) from hpop.symm]
      rfl
    rw [hLij]
    exact h
  have hall : ∀ᵐ ω ∂P, ∀ ij : M × M, Tendsto (fun n => sampleMean
      (fun t ω => g (W t ω) ij.1 * g (W t ω) ij.2) n ω) atTop (𝓝 (L ij.1 ij.2)) :=
    ae_all_iff.2 fun ij => hslln ij.1 ij.2
  filter_upwards [hall] with ω hω
  have hent : ∀ n (i j : M), mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm i j =
      sampleMean (fun t ω => g (W t ω) i * g (W t ω) j) n ω := fun n i j => by
    rw [eq_8_4_10, sampleMean, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hT : Tendsto (fun n => mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [hent]
    exact hω (i, j)
  have hdet := ((continuous_id.matrix_det).tendsto L).comp hT
  have hev : ∀ᶠ n in atTop, 0 < (mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm).det :=
    hdet.eventually (lt_mem_nhds hLpd.det_pos)
  filter_upwards [hev] with n hn
  exact (mvr_omegaHat_psd _ _ Pm).posDef_iff_det_ne_zero.2 hn.ne'

/-! ### Analytical Exercise 3: identification in FIML -/

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[x(a', b')'] = [E(xa') : E(xb')]`. -/
theorem exMom_sumElim {Ω ι α β : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : Ω → ι → ℝ)
    (a : Ω → α → ℝ) (b : Ω → β → ℝ) :
    exMom P x (fun ω => Sum.elim (a ω) (b ω)) = Matrix.fromCols (exMom P x a) (exMom P x b) := by
  ext k c
  cases c <;> rfl

omit [DecidableEq M] in
/-- **Hayashi, Analytical Exercise 3(a)**, p. 553, (6): with `y = Π₀'x + v`, `E(xv') = 0` and
`z_m = (S_my, C_mx)`, `E(x z_m') = E(xx')[Π₀S_m' : C_m']`; hence (`E(xx')` nonsingular) the rank
condition for equation `m` holds iff `[Π₀S_m' : C_m']` has full column rank. -/
theorem exercise_8_3_a {Ω Mm Km : Type*} [MeasurableSpace Ω] [Fintype Mm] [Fintype Km]
    {P : Measure Ω} {x : Ω → K → ℝ} {v : Ω → M → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P)
    (hv : ∀ m, MemLp (fun ω => v ω m) 2 P) (horth : ∀ k m, ∫ ω, x ω k * v ω m ∂P = 0)
    (P0 : Matrix K M ℝ) (S : Matrix Mm M ℝ) (C : Matrix Km K ℝ) :
    exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω)) (C *ᵥ x ω)) =
        exMom P x x * Matrix.fromCols (P0 * Sᵀ) Cᵀ ∧
      ((exMom P x x).det ≠ 0 →
        (Function.Injective (exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω))
          (C *ᵥ x ω))).mulVec ↔ Function.Injective (Matrix.fromCols (P0 * Sᵀ) Cᵀ).mulVec)) := by
  have hPx : ∀ m, MemLp (fun ω => (P0ᵀ *ᵥ x ω) m) 2 P := fun m => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
  have hy : ∀ m, MemLp (fun ω => (P0ᵀ *ᵥ x ω + v ω) m) 2 P := fun m => (hPx m).add (hv m)
  have hxv : exMom P x v = 0 := by ext k m; exact horth k m
  have hxy : exMom P x (fun ω => P0ᵀ *ᵥ x ω + v ω) = exMom P x x * P0 := by
    rw [exMom_add_right (a := fun ω => P0ᵀ *ᵥ x ω) (b := v)
      (fun k m => (hx k).integrable_mul (hPx m)) (fun k m => (hx k).integrable_mul (hv m)),
      exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), hxv, add_zero,
      transpose_transpose]
  have e : exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω)) (C *ᵥ x ω)) =
      exMom P x x * Matrix.fromCols (P0 * Sᵀ) Cᵀ := by
    rw [exMom_sumElim, exMom_mulVec_right (u := fun ω => P0ᵀ *ᵥ x ω + v ω)
      (fun k m => (hx k).integrable_mul (hy m)), hxy,
      exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), Matrix.mul_fromCols,
      Matrix.mul_assoc]
  refine ⟨e, fun hdet => ?_⟩
  have hu : IsUnit (exMom P x x).det := isUnit_iff_ne_zero.2 hdet
  rw [e]
  constructor
  · intro h a b hab
    exact h (by simp only [← mulVec_mulVec, hab])
  · intro h a b hab
    have hinv : ∀ z, (exMom P x x)⁻¹ *ᵥ (exMom P x x *ᵥ z) = z := fun z => by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    apply h
    have h2 := congrArg (fun z => (exMom P x x)⁻¹ *ᵥ z) hab
    simpa only [hinv] using h2

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(c)**, p. 554: if `A = Γ₀⁻¹Σ₀(Γ₀⁻¹)'` and `E(xx')` are
positive definite and `Γ` nonsingular, the limit (7),
`A + [Π₀' + Γ⁻¹B]E(xx')[Π₀' + Γ⁻¹B]'`, has determinant at least `|A|`, with equality only if
`ΓΠ₀' + B = 0` (strict `|A + B| > |A|`, `mvr_det_add_strict`). -/
theorem exercise_8_3_c [DecidableEq M] {A : Matrix M M ℝ} {Sk : Matrix K K ℝ}
    (hA : A.PosDef) (hS : Sk.PosDef) {G : Matrix M M ℝ} (hG : G.det ≠ 0) (P0 : Matrix K M ℝ)
    (B : Matrix M K ℝ) :
    A.det ≤ (A + (P0ᵀ + G⁻¹ * B) * Sk * (P0ᵀ + G⁻¹ * B)ᵀ).det ∧
      ((A + (P0ᵀ + G⁻¹ * B) * Sk * (P0ᵀ + G⁻¹ * B)ᵀ).det = A.det → G * P0ᵀ + B = 0) := by
  set D := P0ᵀ + G⁻¹ * B
  have hpsd : (D * Sk * Dᵀ).PosSemidef := by
    have h := hS.posSemidef.conjTranspose_mul_mul_same Dᵀ
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  refine ⟨mvr_det_add_le hA.posSemidef hpsd, fun he => ?_⟩
  have h0 := mvr_det_add_strict hA hpsd he
  have hD : D = 0 := by
    have hcol : ∀ m, Dᵀ *ᵥ Pi.single m 1 = 0 := fun m => by
      by_contra hne
      have hpos := hS.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      have : Pi.single m 1 ⬝ᵥ ((D * Sk * Dᵀ) *ᵥ Pi.single m 1) = 0 := by rw [h0]; simp
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at this
      linarith
    ext m k
    have := congrFun (hcol m) k
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  calc G * P0ᵀ + B = G * D := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
    _ = 0 := by rw [hD, Matrix.mul_zero]

/-- **Hayashi, Analytical Exercise 3(d)**, p. 554, (8), for Example 8.1 with `y = (p, q)'`,
`x = (1, a, w)'`, `δ₁ = (γ₁₁, β₁₁, β₁₂)'`, `S₁ = [1 0]`, `C₁ = [1 0 0; 0 1 0]` and
`e₁' = (0, 1, 0, 0, 0)`: `e₁' − δ₁'diag(S₁, C₁) = (−γ₁₁, 1, −β₁₁, −β₁₂, 0)`, the first row of
`[Γ₀ : B₀]` in (8.5.14). -/
theorem exercise_8_3_d (g11 b11 b12 : ℝ) :
    ![0, 1, 0, 0, 0] - ![g11, b11, b12] ᵥ* !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0] =
      ![-g11, 1, -b11, -b12, 0] := by
  ext i
  fin_cases i <;> simp

omit [Fintype K] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(e)**, p. 554, (9)–(11): with row `m` of `[Γ : B]` equal to
`e_m' − (γ_m'S_m, β_m'C_m)`, row `m` of `ΓΠ₀' + B = [Γ : B][Π₀ : I]'` vanishes iff
`δ_m'[S_mΠ₀' ; C_m] = π₀ₘ'`, `π₀ₘ = Π₀e_m`; transposed:
`[Π₀S_m' : C_m'](γ_m, β_m) = π₀ₘ`. -/
theorem exercise_8_3_e {Mm Km : Type*} [Fintype Mm] [Fintype Km] (P0 : Matrix K M ℝ)
    (S : Matrix Mm M ℝ) (C : Matrix Km K ℝ) (em : M → ℝ) (γ : Mm → ℝ) (β : Km → ℝ) :
    P0 *ᵥ (em - Sᵀ *ᵥ γ) + -(Cᵀ *ᵥ β) = 0 ↔
      Matrix.fromCols (P0 * Sᵀ) Cᵀ *ᵥ Sum.elim γ β = P0 *ᵥ em := by
  rw [fromCols_mulVec_sumElim, mulVec_sub, ← mulVec_mulVec]
  constructor <;> intro h
  · apply eq_of_sub_eq_zero
    rw [show P0 *ᵥ (Sᵀ *ᵥ γ) + Cᵀ *ᵥ β - P0 *ᵥ em =
      -(P0 *ᵥ em - P0 *ᵥ (Sᵀ *ᵥ γ) + -(Cᵀ *ᵥ β)) by abel, h, neg_zero]
  · rw [← h]
    abel

/-- **Hayashi, Analytical Exercise 3(f)**, p. 554: if `Ax = y` has the solution `x₀`
(`δ_m = δ₀ₘ` solves (10)), it is the only solution iff `A` has full column rank (`Ax = 0 ⇒ x = 0`)
— with `A = [Π₀S_m' : C_m']`, iff the rank condition holds (`exercise_8_3_a`). -/
theorem exercise_8_3_f {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) {x₀ : κ → ℝ} {y : ι → ℝ}
    (h : A *ᵥ x₀ = y) : (∀ x, A *ᵥ x = y → x = x₀) ↔ Function.Injective A.mulVec := by
  constructor
  · intro hu a b hab
    have h1 : A *ᵥ (a - b + x₀) = y := by rw [mulVec_add, mulVec_sub, hab, sub_self, zero_add, h]
    have := hu _ h1
    have : a - b = 0 := by linear_combination this
    exact sub_eq_zero.1 this
  · intro hinj x hx
    exact hinj (hx.trans h.symm)

omit [Fintype K] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(g)**, p. 554: each element of `δ` appears in `(Γ, B)` once, so
if every row's coefficients are pinned down then so is `(Γ, B)`: if `ΓΠ₀' + B = 0` forces
`δ_m = δ₀ₘ` for every equation, then the only solution of `ΓΠ₀' + B = 0` within the
parameterisation is `(Γ₀, B₀)`. -/
theorem exercise_8_3_g {Mm Km : M → Type*} [∀ m, Fintype (Mm m)] [∀ m, Fintype (Km m)]
    (P0 : Matrix K M ℝ) (S : ∀ m, Matrix (Mm m) M ℝ) (C : ∀ m, Matrix (Km m) K ℝ)
    (em : M → M → ℝ) (γ₀ γ : ∀ m, Mm m → ℝ) (β₀ β : ∀ m, Km m → ℝ)
    (huniq : ∀ m (g : Mm m → ℝ) (b : Km m → ℝ),
      P0 *ᵥ (em m - (S m)ᵀ *ᵥ g) + -((C m)ᵀ *ᵥ b) = 0 → g = γ₀ m ∧ b = β₀ m)
    (h : ∀ m, P0 *ᵥ (em m - (S m)ᵀ *ᵥ γ m) + -((C m)ᵀ *ᵥ β m) = 0) :
    (fun m => em m - (S m)ᵀ *ᵥ γ m) = (fun m => em m - (S m)ᵀ *ᵥ γ₀ m) ∧
      (fun m => -((C m)ᵀ *ᵥ β m)) = fun m => -((C m)ᵀ *ᵥ β₀ m) := by
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩
  · rw [(huniq m _ _ (h m)).1]
  · rw [(huniq m _ _ (h m)).2]

/-! ### Analytical Exercise 4: instruments outside the system -/

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 4**, p. 555: if an instrument (`none`, the last element `x_K`)
appears in no equation, the corresponding row of `G_m = [Π₀S_m' : C_m']` is zero
(`Π₀ = [Π̃₀; 0']`, the last row of `C_m'` is zero). Then dropping it changes neither the rank
condition (`G_m` and `G̃_m` have the same kernel) nor the blocks
`E(z_mx')E(xx')⁻¹E(xz_h') = G_m'E(xx')G_h = G̃_m'E(x̃x̃')G̃_h` of the 3SLS (= FIML) asymptotic
variance (4.5.15). -/
theorem exercise_8_4 {L L' : Type*} [Fintype L] (G : Matrix (Option K) L ℝ)
    (G' : Matrix (Option K) L' ℝ) (hG : ∀ l, G none l = 0) (hG' : ∀ l, G' none l = 0)
    (Sxx : Matrix (Option K) (Option K) ℝ) :
    (Function.Injective G.mulVec ↔ Function.Injective (G.submatrix some id).mulVec) ∧
      Gᵀ * Sxx * G' = (G.submatrix some id)ᵀ * Sxx.submatrix some some * G'.submatrix some id := by
  have hrow : ∀ v : L → ℝ,
      G *ᵥ v = fun o => Option.elim o 0 fun k => (G.submatrix some id *ᵥ v) k :=
    fun v => by
      funext o
      cases o with
      | none => simp [mulVec, dotProduct, hG]
      | some k => rfl
  refine ⟨⟨fun h a b hab => h ?_, fun h a b hab => h ?_⟩, ?_⟩
  · rw [hrow, hrow, hab]
  · funext k
    have := congrFun hab (some k)
    rwa [hrow, hrow] at this
  · ext l l'
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_option, hG, hG', zero_mul, mul_zero,
      zero_add, submatrix_apply, id]

end Hayashi.MaximumLikelihoodExamples
