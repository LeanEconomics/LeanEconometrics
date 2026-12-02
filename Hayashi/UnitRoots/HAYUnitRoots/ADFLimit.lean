/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFRegression
import EMFAsymptotics.Slutsky
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The augmented autoregression: the limit theorem

Hayashi, *Econometrics*, §9.4, pp. 587–591: the asymptotics of the OLS estimate of the augmented
autoregression under the unit-root null, (9.4.13)–(9.4.15), (9.4.20), (9.4.22)–(9.4.24) and the
consistency of `ζ̂` and of `s²`, as a theorem about an arbitrary sequence of designs.

For each sample size `T` the observations are indexed by `Fin T`; the lagged changes form the
matrix `Z_T` (columns indexed by `κ`), the lagged level the vector `L_T`, the errors `ε_T`, and the
regressand is `Y_T = L_T + Z_T ζ + ε_T` (`ρ = 1`). The hypotheses are the convergence statements
that the book establishes for the elements of `A_T` and `c_T` (9.4.13):

* `(T⁻² Σ y_{t−1}², T⁻¹ Σ y_{t−1}ε_t) ⇒ (A, B)` jointly, `A > 0` a.s. (the `(1,1)` element of
  `A_T` and the first element of `c_T`; Proposition 9.2(a) and (9.4.16));
* `T⁻¹ Σ Δy_{t−j} y_{t−1} = O_p(1)` (so that the off-diagonal blocks of `A_T`, `T^{−1/2}`
  times it, vanish: (9.4.14));
* `G_T = T⁻¹ Σ z_t z_t' →p Γ` nonsingular (the lower-right block, ergodic stationarity);
* `T⁻¹ Σ z_t ε_t →p 0` and `T⁻¹ Σ ε_t² →p σ² > 0`.

The joint convergence of `(A_T, c_T)` that the book's footnote 5 (p. 589) obtains from Chan and Wei
(1988) is not needed: `T(ρ̂ − 1)` is the ratio `(b − m'G⁻¹v)/(a − T⁻¹m'G⁻¹m)`
(`adf_ols_null`), whose correction terms are `o_p(1)` by the product rules for stochastic orders.
The conclusions (`adf_limit`):

* `T(ρ̂ − 1) ⇒ B/A` ((9.4.20) in the book's case);
* `ζ̂ →p ζ` (consistency, used in (9.4.22));
* `s² →p σ²`;
* `t ⇒ B/(σ √A)` ((9.4.24) in the book's case);
* `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ B/(A (1 − ζ_1 − ⋯ − ζ_p))` when `Σ ζ_j ≠ 1` ((9.4.22),
  (9.4.25)).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics Hayashi.FiniteSampleOLS
open scoped Matrix ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-! ### Measurability -/

/-- Matrix inversion is measurable (`A⁻¹ = (det A)⁻¹ adj A`). -/
theorem adfl_measurable_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun M : Matrix ι ι ℝ => M⁻¹ := by
  have h : (fun M : Matrix ι ι ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

/-- The design `[Z ⋮ L]` depends continuously on `(Z, L)`. -/
theorem adfl_continuous_design {n κ : Type*} :
    Continuous fun p : Matrix n κ ℝ × (n → ℝ) => adfDesign p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases j with j | j
  · exact continuous_fst.matrix_elem i j
  · exact (continuous_apply i).comp continuous_snd

/-- A statistic `F((g D)⁻¹, D)` of the data `D = (Z, L, ε)`, with `g`, `F` continuous, is
measurable when the data are. -/
theorem adfl_measurable_stat {n κ ι E : Type*} [Finite n] [Finite κ] [Fintype ι]
    [DecidableEq ι] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {g : Matrix n κ ℝ × (n → ℝ) × (n → ℝ) → Matrix ι ι ℝ} (hg : Continuous g)
    {F : Matrix ι ι ℝ → Matrix n κ ℝ × (n → ℝ) × (n → ℝ) → E}
    (hF : Continuous fun p : Matrix ι ι ℝ × (Matrix n κ ℝ × (n → ℝ) × (n → ℝ)) => F p.1 p.2)
    {Z : Ω → Matrix n κ ℝ} {L ε : Ω → n → ℝ} (hZ : Measurable Z) (hL : Measurable L)
    (hε : Measurable ε) :
    Measurable fun ω => F (g (Z ω, L ω, ε ω))⁻¹ (Z ω, L ω, ε ω) := by
  have : SecondCountableTopology (Matrix n κ ℝ) :=
    inferInstanceAs (SecondCountableTopology (n → κ → ℝ))
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hX : Measurable fun ω => (Z ω, L ω, ε ω) := hZ.prodMk (hL.prodMk hε)
  exact hF.measurable2 (adfl_measurable_inv.comp (hg.measurable.comp hX)) hX

/-! ### Stochastic-order bookkeeping -/

/-- A sequence converging in probability to a constant is `O_p(1)`. -/
theorem adfl_isOpOne_of_plim {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P X atTop (fun _ => c)) : IsOpOne P X := by
  have h0 : TendstoInMeasure P (fun n ω => X n ω - c) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 h
  have hc : IsOpOne P (fun (_ : ℕ) (_ : Ω) => c) := fun ε _ =>
    ⟨|c|, Eventually.of_forall fun n => by simp⟩
  have := stochorder_isOpOne_add_isop h0 hc
  simpa using this

/-- A finite sum of `O_p(1)` sequences is `O_p(1)`. -/
theorem adfl_sum_isOpOne {α : Type*} (s : Finset α) {u : α → ℕ → Ω → ℝ}
    (hu : ∀ a ∈ s, IsOpOne P (u a)) : IsOpOne P (fun n ω => ∑ a ∈ s, u a n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact adfl_isOpOne_of_plim (c := 0)
      (modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ => (0 : ℝ))
        tendsto_const_nhds)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact stochorder_isOpOne_add (hu a (Finset.mem_insert_self a s))
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

/-- `T⁻¹ → 0` as a degenerate sequence of random variables. -/
theorem adfl_inv_nat : TendstoInMeasure P (fun (T : ℕ) (_ : Ω) => (T : ℝ)⁻¹) atTop
    (fun _ => 0) :=
  modes_tendstoInMeasure_of_tendsto_const (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- `M_T →p M₀` and `x_T →p 0` (entrywise) give `M_T x_T →p 0`. -/
theorem adfl_mulVec_plim_zero {ι κ : Type*} [Fintype κ] {M : ℕ → Ω → Matrix ι κ ℝ}
    {M₀ : Matrix ι κ ℝ} (hM : PlimMat P M M₀) {x : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, TendstoInMeasure P (fun n ω => x n ω k) atTop (fun _ => 0)) (i : ι) :
    TendstoInMeasure P (fun n ω => (M n ω *ᵥ x n ω) i) atTop (fun _ => 0) := by
  have h := slutsky_isop_finset_sum (P := P) Finset.univ
    (u := fun k n ω => M n ω i k * x n ω k) fun k _ => by
      have := cmt_plim_mul (hM i k) (hx k)
      rw [mul_zero] at this
      exact this
  exact h

/-- `M_T →p M₀` and `x_T = O_p(1)` (entrywise) give `M_T x_T = O_p(1)`. -/
theorem adfl_mulVec_isOpOne {ι κ : Type*} [Fintype κ] {M : ℕ → Ω → Matrix ι κ ℝ}
    {M₀ : Matrix ι κ ℝ} (hM : PlimMat P M M₀) {x : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, IsOpOne P (fun n ω => x n ω k)) (i : ι) :
    IsOpOne P (fun n ω => (M n ω *ᵥ x n ω) i) :=
  adfl_sum_isOpOne (P := P) Finset.univ (u := fun k n ω => M n ω i k * x n ω k) fun k _ =>
    stochorder_isOpOne_mul (adfl_isOpOne_of_plim (hM i k)) (hx k)

/-- `x_T = O_p(1)` and `y_T →p 0` (entrywise) give `x_T'y_T →p 0`. -/
theorem adfl_dot_plim_zero {κ : Type*} [Fintype κ] {x y : ℕ → Ω → κ → ℝ}
    (hx : ∀ k, IsOpOne P (fun n ω => x n ω k))
    (hy : ∀ k, TendstoInMeasure P (fun n ω => y n ω k) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => x n ω ⬝ᵥ y n ω) atTop (fun _ => 0) := by
  have h := slutsky_isop_finset_sum (P := P) Finset.univ
    (u := fun k n ω => y n ω k * x n ω k) fun k _ => stochorder_isop_mul_isOpOne (hy k) (hx k)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dotProduct, mul_comm]

/-! ### The limit theorem -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The augmented autoregression under the unit-root null** (Hayashi, (9.4.13)–(9.4.24),
pp. 587–591, for an arbitrary number of lagged changes and an arbitrary design). Under the
hypotheses listed in the module docstring:
(1) `T(ρ̂ − 1) ⇒ B/A`; (2) `ζ̂ →p ζ`; (3) `s² →p σ²`; (4) `t ⇒ B/(σ √A)`; (5) when
`ζ_1 + ⋯ + ζ_p ≠ 1`, `T(ρ̂ − 1)/(1 − ζ̂_1 − ⋯ − ζ̂_p) ⇒ B/(A (1 − ζ_1 − ⋯ − ζ_p))`. -/
theorem adf_limit [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : (T : ℕ) → Ω → Matrix (Fin T) κ ℝ} {L ε : (T : ℕ) → Ω → Fin T → ℝ}
    (hZm : ∀ T, Measurable (Z T)) (hLm : ∀ T, Measurable (L T)) (hεm : ∀ T, Measurable (ε T))
    (ζ : κ → ℝ) {A B : Ω' → ℝ}
    (hAB : TendstoInDistribution (fun T ω => (adfA (L T ω), adfB (L T ω) (ε T ω))) atTop
      (fun x => (A x, B x)) (fun _ => P) P')
    (hA : ∀ᵐ x ∂P', 0 < A x)
    (hm : ∀ i, IsOpOne P (fun T ω => adfM (Z T ω) (L T ω) i))
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.det ≠ 0) (hG : PlimMat P (fun T ω => adfG (Z T ω)) Γ)
    (hv : ∀ i, TendstoInMeasure P (fun T ω => adfM (Z T ω) (ε T ω) i) atTop (fun _ => 0))
    {σ2 : ℝ} (hσ : 0 < σ2)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (ε T ω ⬝ᵥ ε T ω)) atTop (fun _ => σ2)) :
    TendstoInDistribution
        (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) - 1))
        atTop (fun x => B x / A x) (fun _ => P) P' ∧
      (∀ j, TendstoInMeasure P
        (fun T ω => adfZetaHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) j) atTop
        (fun _ => ζ j)) ∧
      TendstoInMeasure P (fun T ω => adfS2 (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω))
        atTop (fun _ => σ2) ∧
      TendstoInDistribution
        (fun T ω => adfTStat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω))
        atTop (fun x => B x / (√σ2 * √(A x))) (fun _ => P) P' ∧
      (∑ j, ζ j ≠ 1 → TendstoInDistribution
        (fun (T : ℕ) ω => (T : ℝ) *
          (adfRhoHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) - 1) /
          (1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (L T ω + Z T ω *ᵥ ζ + ε T ω) j))
        atTop (fun x => B x / A x / (1 - ∑ j, ζ j)) (fun _ => P) P') := by
  -- notation
  set Y : (T : ℕ) → Ω → Fin T → ℝ := fun T ω => L T ω + Z T ω *ᵥ ζ + ε T ω with hY
  set Gi : ℕ → Ω → Matrix κ κ ℝ := fun T ω => (adfG (Z T ω))⁻¹ with hGi_def
  set m : ℕ → Ω → κ → ℝ := fun T ω => adfM (Z T ω) (L T ω) with hm_def
  set v : ℕ → Ω → κ → ℝ := fun T ω => adfM (Z T ω) (ε T ω) with hv_def
  set Den : ℕ → Ω → ℝ := fun T ω => adfDen (Z T ω) (L T ω) with hDen_def
  set Num : ℕ → Ω → ℝ := fun T ω => adfNum (Z T ω) (L T ω) (ε T ω) with hNum_def
  have hcard : ∀ T : ℕ, (Fintype.card (Fin T) : ℝ) = T := fun T => by simp
  -- measurability
  have hcG : ∀ T, Continuous fun D : Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ) =>
      adfG D.1 := fun T => by unfold adfG; fun_prop
  have hcX : ∀ T, Continuous fun D : Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ) =>
      (adfDesign D.1 D.2.1)ᵀ * adfDesign D.1 D.2.1 := fun T => by
    have h := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    exact (h.matrix_transpose).matrix_mul h
  have hDenm : ∀ T, Measurable (Den T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M D => adfA D.2.1 -
      (Fintype.card (Fin T) : ℝ)⁻¹ * (adfM D.1 D.2.1 ⬝ᵥ (M *ᵥ adfM D.1 D.2.1)))
      (by unfold adfA adfM; fun_prop) (hZm T) (hLm T) (hεm T)
  have hNumm : ∀ T, Measurable (Num T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M D => adfB D.2.1 D.2.2 -
      adfM D.1 D.2.1 ⬝ᵥ (M *ᵥ adfM D.1 D.2.2))
      (by unfold adfB adfM; fun_prop) (hZm T) (hLm T) (hεm T)
  have hGim : ∀ T, Measurable (Gi T) := fun T =>
    adfl_measurable_stat (hcG T) (F := fun M _ => M) (by fun_prop) (hZm T) (hLm T) (hεm T)
  have hdetm : ∀ T, Measurable fun ω => (adfG (Z T ω)).det := fun T =>
    (continuous_id.matrix_det.measurable).comp ((hcG T).measurable.comp
      ((hZm T).prodMk ((hLm T).prodMk (hεm T))))
  have hcoefm : ∀ T, Measurable fun ω =>
      olsCoef (adfDesign (Z T ω) (L T ω)) (Y T ω) := fun T => by
    have hd := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    refine adfl_measurable_stat (hcX T)
      (F := fun M D => M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2)))
      ?_ (hZm T) (hLm T) (hεm T)
    have hd' := hd.comp (continuous_snd (X := Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))
    exact continuous_fst.matrix_mulVec ((hd'.matrix_transpose).matrix_mulVec (by fun_prop))
  have hrhom : ∀ T, Measurable fun ω => adfRhoHat (Z T ω) (L T ω) (Y T ω) := fun T =>
    measurable_pi_apply (Sum.inr 0) |>.comp (hcoefm T)
  have hzetam : ∀ T j, Measurable fun ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) j := fun T j =>
    measurable_pi_apply (Sum.inl j) |>.comp (hcoefm T)
  have hs2m : ∀ T, Measurable fun ω => adfS2 (Z T ω) (L T ω) (Y T ω) := fun T => by
    have hd := adfl_continuous_design.comp (continuous_fst.prodMk continuous_snd.fst)
      (X := Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ))
    refine adfl_measurable_stat (hcX T)
      (F := fun M D => (((D.2.1 + D.1 *ᵥ ζ + D.2.2) - adfDesign D.1 D.2.1 *ᵥ
        (M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2)))) ⬝ᵥ
        ((D.2.1 + D.1 *ᵥ ζ + D.2.2) - adfDesign D.1 D.2.1 *ᵥ
        (M *ᵥ ((adfDesign D.1 D.2.1)ᵀ *ᵥ (D.2.1 + D.1 *ᵥ ζ + D.2.2))))) /
        ((Fintype.card (Fin T) : ℝ) - Fintype.card (κ ⊕ Fin 1)))
      ?_ (hZm T) (hLm T) (hεm T)
    have hd' := hd.comp (continuous_snd (X := Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ))
    have hy : Continuous fun p : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ ×
        (Matrix (Fin T) κ ℝ × (Fin T → ℝ) × (Fin T → ℝ)) =>
        p.2.2.1 + p.2.1 *ᵥ ζ + p.2.2.2 := by fun_prop
    have hr := hy.sub (hd'.matrix_mulVec (continuous_fst.matrix_mulVec
      ((hd'.matrix_transpose).matrix_mulVec hy)))
    exact (hr.dotProduct hr).div_const _
  have hentm : ∀ T, Measurable fun ω =>
      (((adfDesign (Z T ω) (L T ω))ᵀ * adfDesign (Z T ω) (L T ω))⁻¹) (Sum.inr 0) (Sum.inr 0) :=
    fun T => adfl_measurable_stat (hcX T) (F := fun M _ => M (Sum.inr 0) (Sum.inr 0))
      (by fun_prop) (hZm T) (hLm T) (hεm T)
  -- Step 1: `G⁻¹ →p Γ⁻¹`
  have hGinv : PlimMat P Gi Γ⁻¹ := cmt_plimMat_comp hG (cmt_continuousAt_matrix_inv hΓ)
  -- Step 2: `G⁻¹ v →p 0`, `m'G⁻¹v →p 0`, `T⁻¹ m'G⁻¹m →p 0`
  have hGv : ∀ i, TendstoInMeasure P (fun T ω => (Gi T ω *ᵥ v T ω) i) atTop (fun _ => 0) :=
    adfl_mulVec_plim_zero hGinv hv
  have hGm : ∀ i, IsOpOne P (fun T ω => (Gi T ω *ᵥ m T ω) i) := adfl_mulVec_isOpOne hGinv hm
  have hmGv : TendstoInMeasure P (fun T ω => m T ω ⬝ᵥ (Gi T ω *ᵥ v T ω)) atTop (fun _ => 0) :=
    adfl_dot_plim_zero hm hGv
  have hmGm : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ)⁻¹ * (m T ω ⬝ᵥ (Gi T ω *ᵥ m T ω))) atTop
      (fun _ => 0) := by
    have h := adfl_dot_plim_zero (P := P) hm (y := fun (T : ℕ) ω => (T : ℝ)⁻¹ • (Gi T ω *ᵥ m T ω))
      fun k => stochorder_isop_mul_isOpOne adfl_inv_nat (hGm k)
    refine h.congr_left fun T => Eventually.of_forall fun ω => ?_
    simp only [dotProduct_smul, smul_eq_mul]
    rfl
  -- Step 3: `(Den, Num) ⇒ (A, B)`
  have hDenNum : TendstoInDistribution (fun T ω => (Den T ω, Num T ω)) atTop
      (fun x => (A x, B x)) (fun _ => P) P' := by
    have hsub : TendstoInMeasure P (fun T ω => (Den T ω - adfA (L T ω),
        Num T ω - adfB (L T ω) (ε T ω))) atTop (fun _ => ((0 : ℝ), (0 : ℝ))) := by
      refine cmt_plim_prod ?_ ?_
      · have h := theorem_6_6 hmGm (g := fun x : ℝ => -x) continuous_neg.continuousAt
        refine (h.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right ?_
        · simp only [hDen_def, adfDen, hcard]; ring
        · exact Eventually.of_forall fun _ => by simp
      · have h := theorem_6_6 hmGv (g := fun x : ℝ => -x) continuous_neg.continuousAt
        refine (h.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right ?_
        · simp only [hNum_def, adfNum]; ring
        · exact Eventually.of_forall fun _ => by simp
    have hAm : ∀ T, Measurable fun ω => adfA (L T ω) := fun T =>
      (by unfold adfA; fun_prop : Continuous fun l : Fin T → ℝ => adfA l).measurable.comp (hLm T)
    have hBm : ∀ T, Measurable fun ω => adfB (L T ω) (ε T ω) := fun T =>
      (by unfold adfB; fun_prop : Continuous fun p : (Fin T → ℝ) × (Fin T → ℝ) =>
        adfB p.1 p.2).measurable.comp ((hLm T).prodMk (hεm T))
    have h := lemma_2_4_a hAB hsub fun T =>
      (((hDenm T).sub (hAm T)).prodMk ((hNumm T).sub (hBm T))).aemeasurable
    refine h.congr (fun T => ae_of_all _ fun ω => ?_) (ae_of_all _ fun x => ?_)
    · simp
    · simp
  -- Step 4: the bad events `det G · Den = 0` have vanishing probability
  have hdetG : TendstoInMeasure P (fun T ω => (adfG (Z T ω)).det) atTop (fun _ => Γ.det) := by
    have hc : Continuous fun M : Matrix κ κ ℝ => (Matrix.of fun (_ _ : Fin 1) => M.det) :=
      continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det
    exact cmt_plimMat_comp hG hc.continuousAt 0 0
  set Dz : ℕ → Ω → ℝ := fun T ω => (adfG (Z T ω)).det * Den T ω with hDz
  have hDz_dist : TendstoInDistribution Dz atTop (fun x => Γ.det * A x) (fun _ => P) P' := by
    have h := (hDenNum.prodMk_of_tendstoInMeasure_const _ _ _ hdetG
      fun T => (hdetm T).aemeasurable).continuous_comp
      (g := fun p : (ℝ × ℝ) × ℝ => p.2 * p.1.1) (by fun_prop)
    exact h
  have hAnull : P' {x | ¬ 0 < A x} = 0 := ae_iff.1 hA
  have hP0 : Tendsto (fun T => P {ω | Dz T ω = 0}) atTop (𝓝 0) :=
    df_measure_eq_zero_tendsto hDz_dist (measure_mono_null
      (fun x (hx : Γ.det * A x = 0) (hA0 : 0 < A x) => mul_ne_zero hΓ hA0.ne' hx) hAnull)
  have hgood : ∀ T, 1 ≤ T → ∀ ω, Dz T ω ≠ 0 →
      (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) = Num T ω / Den T ω ∧
      adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ = Gi T ω *ᵥ
        (v T ω - (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) • m T ω) ∧
      (((adfDesign (Z T ω) (L T ω))ᵀ * adfDesign (Z T ω) (L T ω))⁻¹) (Sum.inr 0) (Sum.inr 0) =
        1 / ((T : ℝ) ^ 2 * Den T ω) ∧
      olsResid (adfDesign (Z T ω) (L T ω)) (Y T ω) ⬝ᵥ
          olsResid (adfDesign (Z T ω) (L T ω)) (Y T ω) =
        ε T ω ⬝ᵥ ε T ω - (T : ℝ) * (v T ω ⬝ᵥ (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ)) -
          (T : ℝ) * adfB (L T ω) (ε T ω) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) := by
    intro T hT ω hne
    obtain ⟨-, h2, h3, h4, h5⟩ := adf_ols_null (Z T ω) (L T ω) (ε T ω) ζ
      (by rw [Fintype.card_fin]; omega) (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [hcard] at h2 h4 h5
    exact ⟨h2, h3, h4, h5⟩
  -- Step 5: `T(ρ̂ − 1) ⇒ B/A`
  have hρ : TendstoInDistribution
      (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) atTop
      (fun x => B x / A x) (fun _ => P) P' := by
    refine df_limit hDenNum (H := fun p : ℝ × ℝ => p.2 / p.1) (measurable_snd.div measurable_fst)
      ?_ hP0 (fun T => (measurable_const.mul ((hrhom T).sub_const 1)).aemeasurable) ?_
    · have hsub : (fun x => (A x, B x)) ⁻¹'
          {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.2 / p.1) p} ⊆ {x | ¬ 0 < A x} :=
        fun x hx hA0 => hx (continuousAt_snd.div continuousAt_fst hA0.ne')
      exact measure_mono_null hsub hAnull
    · filter_upwards [eventually_ge_atTop 1] with T hT ω hne
      exact (hgood T hT ω hne).1
  -- Step 6: `ζ̂ →p ζ`
  have hρO : IsOpOne P (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) :=
    stochorder_isOpOne_of_tendstoInDistribution hρ
  have hr0 : TendstoInMeasure P (fun (T : ℕ) ω =>
      (T : ℝ)⁻¹ * ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1))) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne adfl_inv_nat hρO
  have hinvmul : ∀ T : ℕ, 1 ≤ T → ∀ x : ℝ, (T : ℝ)⁻¹ * ((T : ℝ) * x) = x := fun T hT x => by
    have : (T : ℝ) ≠ 0 := by positivity
    field_simp
  have hδ : ∀ j, TendstoInMeasure P
      (fun T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) atTop (fun _ => 0) := by
    intro j
    set Rz : ℕ → Ω → ℝ := fun T ω => (Gi T ω *ᵥ v T ω) j - (T : ℝ)⁻¹ *
      ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)) * (Gi T ω *ᵥ m T ω) j with hRz
    have hR0 : TendstoInMeasure P Rz atTop (fun _ => 0) := by
      have h := theorem_6_6_pair (hGv j) (stochorder_isop_mul_isOpOne hr0 (hGm j))
        (g := fun p : ℝ × ℝ => p.1 - p.2) (continuous_fst.sub continuous_snd).continuousAt
      exact h.congr_right (Eventually.of_forall fun _ => by
        change (0 : ℝ) - 0 = 0; ring)
    have hsub := df_tendstoInMeasure_sub_of_eq_off (P := P)
      (R := fun T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) (Y := Rz) hP0 (by
        filter_upwards [eventually_ge_atTop 1] with T hT ω hne
        rw [(hgood T hT ω hne).2.1, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        simp only [hRz]
        rw [hinvmul T hT])
    have h := stochorder_isop_add hsub hR0
    refine h.congr_left fun T => Eventually.of_forall fun ω => ?_
    simp
  have hζ : ∀ j, TendstoInMeasure P
      (fun T ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) j) atTop (fun _ => ζ j) := fun j =>
    modes_tendstoInMeasure_iff_sub.2 (hδ j)
  -- Step 7: `s² →p σ²`
  set K : ℝ := (Fintype.card (κ ⊕ Fin 1) : ℝ) with hK
  have hcT : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) - K)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℕ => (T : ℝ) - K) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun T : ℕ => 1 + K / ((T : ℝ) - K)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with T hT
    field_simp
    ring
  have hbO : IsOpOne P (fun T ω => adfB (L T ω) (ε T ω)) :=
    stochorder_isOpOne_of_tendstoInDistribution (hAB.continuous_comp continuous_snd)
  have hvO : ∀ k, IsOpOne P (fun T ω => v T ω k) := fun k => stochorder_isOpOne_of_isop (hv k)
  set Rs : ℕ → Ω → ℝ := fun T ω => (T : ℝ) / ((T : ℝ) - K) * ((T : ℝ)⁻¹ * (ε T ω ⬝ᵥ ε T ω) -
    v T ω ⬝ᵥ (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) - adfB (L T ω) (ε T ω) *
    ((T : ℝ)⁻¹ * ((T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1)))) with hRs_def
  have hRs : TendstoInMeasure P Rs atTop (fun _ => σ2) := by
    have h1 := adfl_dot_plim_zero (P := P) hvO
      (y := fun T ω => adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) hδ
    have h2 := stochorder_isop_mul_isOpOne hr0 hbO
    have h3 := theorem_6_6_pair (theorem_6_6_pair hq h1 (g := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt) h2
      (g := fun p : ℝ × ℝ => p.1 - p.2) (continuous_fst.sub continuous_snd).continuousAt
    have h4 := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P) hcT) h3
    refine (h4.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right
      (Eventually.of_forall fun _ => by change (1 : ℝ) * (σ2 - 0 - 0) = σ2; ring)
    simp only [hRs_def]
    ring
  have hs2 : TendstoInMeasure P (fun T ω => adfS2 (Z T ω) (L T ω) (Y T ω)) atTop
      (fun _ => σ2) := by
    have hsub := df_tendstoInMeasure_sub_of_eq_off (P := P)
      (R := fun T ω => adfS2 (Z T ω) (L T ω) (Y T ω)) (Y := Rs) hP0 (by
        filter_upwards [eventually_gt_atTop (Fintype.card (κ ⊕ Fin 1))] with T hT ω hne
        have hT1 : 1 ≤ T := by omega
        have hTK : (T : ℝ) - K ≠ 0 := by
          rw [hK, sub_ne_zero]; exact_mod_cast hT.ne'
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        simp only [hRs_def]
        rw [adfS2, olsS2, (hgood T hT1 ω hne).2.2.2, Fintype.card_fin, ← hK,
          hinvmul T hT1]
        field_simp)
    have h := stochorder_isop_add hsub (modes_tendstoInMeasure_iff_sub.1 hRs)
    refine modes_tendstoInMeasure_iff_sub.2 (h.congr_left fun T => Eventually.of_forall
      fun ω => ?_)
    simp
  -- Step 8: `t ⇒ B/(σ √A)`
  have hY3 : TendstoInDistribution
      (fun T ω => ((Den T ω, Num T ω), adfS2 (Z T ω) (L T ω) (Y T ω))) atTop
      (fun x => ((A x, B x), σ2)) (fun _ => P) P' :=
    hDenNum.prodMk_of_tendstoInMeasure_const _ _ _ hs2 fun T => (hs2m T).aemeasurable
  have ht : TendstoInDistribution (fun T ω => adfTStat (Z T ω) (L T ω) (Y T ω)) atTop
      (fun x => (B x / A x) / (√σ2 * √(1 / A x))) (fun _ => P) P' := by
    refine df_limit hY3 (H := fun p : (ℝ × ℝ) × ℝ => (p.1.2 / p.1.1) / (√p.2 * √(1 / p.1.1)))
      (((measurable_fst.snd).div measurable_fst.fst).div
        ((Real.continuous_sqrt.measurable.comp measurable_snd).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst.fst))))
      ?_ hP0 (fun T => (((hrhom T).sub_const 1).div
        ((Real.continuous_sqrt.measurable.comp (hs2m T)).mul
          (Real.continuous_sqrt.measurable.comp (hentm T)))).aemeasurable) ?_
    · have hsub : (fun x => ((A x, B x), σ2)) ⁻¹' {p : (ℝ × ℝ) × ℝ | ¬ContinuousAt
          (fun p : (ℝ × ℝ) × ℝ => (p.1.2 / p.1.1) / (√p.2 * √(1 / p.1.1))) p} ⊆
          {x | ¬ 0 < A x} := by
        intro x hx hA0
        have hA0' : A x ≠ 0 := hA0.ne'
        refine hx ((continuousAt_fst.snd.div continuousAt_fst.fst hA0').div
          ((Real.continuous_sqrt.continuousAt.comp continuousAt_snd).mul
            (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_const.div continuousAt_fst.fst hA0'))) ?_)
        exact mul_ne_zero (Real.sqrt_pos.2 hσ).ne' (Real.sqrt_pos.2 (one_div_pos.2 hA0)).ne'
      exact measure_mono_null hsub hAnull
    · filter_upwards [eventually_ge_atTop 1] with T hT ω hne
      obtain ⟨h2, -, h4, -⟩ := hgood T hT ω hne
      have hT0 : (T : ℝ) ≠ 0 := by positivity
      have hr : adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1 = (Num T ω / Den T ω) / T := by
        rw [← h2]; field_simp
      have hsq : √(1 / ((T : ℝ) ^ 2 * Den T ω)) = √(1 / Den T ω) / T := by
        rw [show 1 / ((T : ℝ) ^ 2 * Den T ω) = (1 / Den T ω) / (T : ℝ) ^ 2 by
          field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg T)]
      simp only [adfTStat]
      rw [h4, hr, hsq, mul_div_assoc', div_div_div_cancel_right₀ hT0]
  have ht' : TendstoInDistribution (fun T ω => adfTStat (Z T ω) (L T ω) (Y T ω)) atTop
      (fun x => B x / (√σ2 * √(A x))) (fun _ => P) P' := by
    refine ht.congr (fun T => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [hA] with x hx
    have hs : 0 < √(A x) := Real.sqrt_pos.2 hx
    have hσs : 0 < √σ2 := Real.sqrt_pos.2 hσ
    have hAx : A x = √(A x) * √(A x) := (Real.mul_self_sqrt hx.le).symm
    rw [one_div, Real.sqrt_inv]
    calc B x / A x / (√σ2 * (√(A x))⁻¹) =
          B x / (√(A x) * √(A x)) / (√σ2 * (√(A x))⁻¹) := by rw [← hAx]
      _ = B x / (√σ2 * √(A x)) := by field_simp
  -- Step 9: the ADF `ρ` statistic
  have hadf : ∑ j, ζ j ≠ 1 → TendstoInDistribution
      (fun (T : ℕ) ω => (T : ℝ) * (adfRhoHat (Z T ω) (L T ω) (Y T ω) - 1) /
        (1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (Y T ω) j))
      atTop (fun x => B x / A x / (1 - ∑ j, ζ j)) (fun _ => P) P' := by
    intro hζ1
    have hc0 : 1 - ∑ j, ζ j ≠ 0 := sub_ne_zero.2 (Ne.symm hζ1)
    have hs := slutsky_isop_finset_sum (P := P) Finset.univ
      (u := fun j T ω => (adfZetaHat (Z T ω) (L T ω) (Y T ω) - ζ) j) fun j _ => hδ j
    have hden := theorem_6_6 hs (g := fun s : ℝ => 1 - ∑ j, ζ j - s)
      (continuous_const.sub continuous_id).continuousAt
    have hden' : TendstoInMeasure P (fun (T : ℕ) ω =>
        1 - ∑ j, adfZetaHat (Z T ω) (L T ω) (Y T ω) j) atTop (fun _ => 1 - ∑ j, ζ j) := by
      refine (hden.congr_left fun T => Eventually.of_forall fun ω => ?_).congr_right
        (Eventually.of_forall fun _ => by change 1 - ∑ j, ζ j - 0 = 1 - ∑ j, ζ j; ring)
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      ring
    have hpair := hρ.prodMk_of_tendstoInMeasure_const _ _ _ hden'
      fun T => (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        hzetam T j)).aemeasurable
    have hD : P' ((fun x => (B x / A x, 1 - ∑ j, ζ j)) ⁻¹'
        {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) p}) = 0 := by
      have he : (fun x => (B x / A x, 1 - ∑ j, ζ j)) ⁻¹'
          {p : ℝ × ℝ | ¬ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) p} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact continuousAt_fst.div continuousAt_snd hc0
      rw [he, measure_empty]
    exact theorem_6_7 hpair (measurable_fst.div measurable_snd) hD
  exact ⟨hρ, hζ, hs2, ht', hadf⟩

end Hayashi.UnitRoots
