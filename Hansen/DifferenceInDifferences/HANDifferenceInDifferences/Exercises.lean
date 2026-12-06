/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANDifferenceInDifferences.TwoWay
import HANDifferenceInDifferences.MultipleUnits
import HANPanelData.TimeInvariant

/-!
# Exercises (Hansen §18.10)

Hansen, *Econometrics* (2022), §18.10, pp. 666–669, Exercises 18.1–18.8. Exercises 18.6–18.8 are
empirical and not formalised.

* **Exercise 18.1**: (a) `exercise_18_1_a`; (b) `exercise_18_1_b` (false in unbalanced samples);
  (c) `exercise_18_1_c`.
* **Exercise 18.2**: omitting `Time` from (18.1), `θ̂ = Ȳ_NJ,1 − Ȳ_NJ,0` (`exercise_18_2_a`); it
  depends only on the treated subsample (`exercise_18_2_b`); it is not a difference in
  differences: `θ̂ = θ̂_DiD + (Ȳ_PA,1 − Ȳ_PA,0)` (`exercise_18_2_c`); in the model (18.1) it
  estimates `θ + β₂`, so it is appropriate when there is no time effect, `β₂ = 0`
  (`exercise_18_2_d`).
* **Exercise 18.3**: with an instrument `Z`, apply the two-way within transformation (17.65)
  (`Hansen.PanelData.tivTW`), which removes `uᵢ` and `δₜ`, and use IV on the transformed data:
  `θ̂ − θ = ΣZ̈ε/ΣZ̈D̈` (`exercise_18_3`). The general FE-2SLS form is §17.28,
  `Hansen.PanelData.fiv_within`.
* **Exercise 18.4**: `exercise_18_4_treated`, `exercise_18_4_control` (the dummy-variable trap;
  `MultipleUnits`).
* **Exercise 18.5**: `θ̂ = −0.19` (`exercise_18_5_a`), and the county-level regression gives
  `β̂ = −0.19`, `γ̂ = −1.19` (`exercise_18_5_bc`). The printed periods "2001–2010" and
  "2010–2020" overlap at 2010 while the dummy is for 2011–2020 (`docs/corrections.md`, item 5).
-/

namespace Hansen.DifferenceInDifferences

open Matrix Hayashi.FiniteSampleOLS

/-- **Exercise 18.1(a)** (Hansen, p. 666): in a balanced panel, individual fixed effects are
orthogonal to a treatment varying at the state–time level demeaned at the state level. A
restatement of `two_orth_individual`; read literally for any variable the claim is false
(`two_orth_individual_printed_false`). -/
theorem exercise_18_1_a {N S ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [Nonempty N]
    [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (i : N) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.1 = i), twoDt st w o = 0 := by
  classical
  exact (two_orth_individual st w).2.2.2 i

/-- **Exercise 18.1(b)** (Hansen, p. 666): no; see `two_unbalanced`. In the unbalanced sample of
`two_unbalanced` the state-demeaned treatment is not orthogonal to an individual dummy and the
two regressions give `θ̂ = −1/2` and `θ̂ = 0`. -/
theorem exercise_18_1_b :
    ∑ o ∈ Finset.univ.filter (fun o => twoUbInd o = 2), twoUbR o ≠ 0 ∧
      (∀ θ a b, twoIsLS (fun o => twoUbSt (twoUbInd o)) twoUbTm twoUbD twoUbY θ a b →
        θ = -1 / 2) ∧
      (∀ θ u v, twoIsLS twoUbInd twoUbTm twoUbD twoUbY θ u v → θ = 0) :=
  ⟨two_unbalanced.2.2.2.1, two_unbalanced.2.2.2.2.2.1, two_unbalanced.2.2.2.2.2.2.2.1⟩

/-- **Exercise 18.1(c)** (Hansen, pp. 666–667): in a balanced panel with two states and two
periods, the OLS `θ̂` of `Yᵢₜ = β₀ + β₁Stateᵢ + β₂Timeₜ + θDᵢₜ + εᵢₜ` equals the coefficient of
every least-squares fit of `Yᵢₜ = θDᵢₜ + uᵢ + δₜ + εᵢₜ`. A restatement of
`two_eq_18_1_eq_18_3`. -/
theorem exercise_18_1_c {N : Type*} [Fintype N] (st : N → Bool) (h1 : ∃ i, st i = true)
    (h0 : ∃ i, st i = false) (Y : N × Bool → ℝ) {θ : ℝ} {u : N → ℝ} {v : Bool → ℝ}
    (hB : twoIsLS Prod.fst Prod.snd (twoTreat st fun s t => bscDummy s * bscDummy t) Y θ u v) :
    olsCoef (Matrix.of fun o : N × Bool => bscRow (st o.1, o.2)) Y 3 = θ :=
  two_eq_18_1_eq_18_3 st h1 h0 Y hB

/-- The three cells of the regression without `Time`: Pennsylvania (both periods), New Jersey
before, New Jersey after. -/
def exCell (c : Bool × Bool) : Option Bool := if c.1 then some c.2 else none

/-- The regressors `(1, State, D = State·Time)` of Exercise 18.2 by cell. -/
def exRow : Option Bool → Fin 3 → ℝ
  | none => ![1, 0, 0]
  | some t => ![1, 1, bscDummy t]

/-- The design of Exercise 18.2 has full column rank when the three cells are nonempty. -/
theorem ex_design_det {n : Type*} [Fintype n] {g : n → Bool × Bool}
    (hg : ∀ c, ∃ i, g i = c) :
    ((Matrix.of fun i => exRow (exCell (g i)))ᵀ * Matrix.of fun i => exRow (exCell (g i))).det
      ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  have hc : ∀ c, exRow (exCell c) ⬝ᵥ d = 0 := fun c => by
    obtain ⟨i, hi⟩ := hg c
    have := congrFun hd i
    simpa [mulVec, hi] using this
  have e0 := hc (false, false)
  have e1 := hc (true, false)
  have e2 := hc (true, true)
  simp [exCell, exRow, dotProduct, Fin.sum_univ_three, bscDummy] at e0 e1 e2
  funext j
  fin_cases j <;> simp <;> linarith

/-- The cell mean of a New Jersey cell is the same in the three-cell and four-cell labelling. -/
theorem ex_cellMean_nj {n : Type*} [Fintype n] (g : n → Bool × Bool) (y : n → ℝ) (t : Bool) :
    bscCellMean (fun i => exCell (g i)) y (some t) = bscCellMean g y (true, t) := by
  have : (Finset.univ.filter fun i => exCell (g i) = some t) =
      Finset.univ.filter fun i => g i = (true, t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases g i with ⟨_ | _, _ | _⟩ <;> cases t <;> simp [exCell]
  simp only [bscCellMean, this]

/-- **Exercise 18.2(a)** (Hansen, p. 667): in (18.1) with `Time` omitted,
`Yᵢₜ = β₀ + β₁Stateᵢ + θDᵢₜ + εᵢₜ`, OLS gives `β̂₀ = Ȳ_PA` (both periods pooled),
`β̂₁ = Ȳ_NJ,0 − Ȳ_PA`, and `θ̂ = Ȳ_NJ,1 − Ȳ_NJ,0`. -/
theorem exercise_18_2_a {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (y : n → ℝ) :
    olsCoef (Matrix.of fun i => exRow (exCell (g i))) y =
      ![bscCellMean (fun i => exCell (g i)) y none,
        bscCellMean g y (true, false) - bscCellMean (fun i => exCell (g i)) y none,
        bscCellMean g y (true, true) - bscCellMean g y (true, false)] := by
  have h := bsc_ols_of_cellMeans (fun i => exCell (g i)) exRow (ex_design_det hg) y
    (b := ![bscCellMean (fun i => exCell (g i)) y none,
      bscCellMean (fun i => exCell (g i)) y (some false) -
        bscCellMean (fun i => exCell (g i)) y none,
      bscCellMean (fun i => exCell (g i)) y (some true) -
        bscCellMean (fun i => exCell (g i)) y (some false)]) fun i => by
      rcases exCell (g i) with _ | _ | _ <;>
        simp [exRow, dotProduct, Fin.sum_univ_three, bscDummy]
  rw [h, ex_cellMean_nj, ex_cellMean_nj]

/-- **Exercise 18.2(b)** (Hansen, p. 667): `θ̂` depends only on the treated (New Jersey)
subsample: two data sets that agree on the New Jersey observations give the same `θ̂`. -/
theorem exercise_18_2_b {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (y y' : n → ℝ) (hy : ∀ i, (g i).1 = true → y i = y' i) :
    olsCoef (Matrix.of fun i => exRow (exCell (g i))) y 2 =
      olsCoef (Matrix.of fun i => exRow (exCell (g i))) y' 2 := by
  have hm : ∀ t, bscCellMean g y (true, t) = bscCellMean g y' (true, t) := fun t => by
    simp only [bscCellMean]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hy i (by rw [(Finset.mem_filter.mp hi).2])
  rw [exercise_18_2_a g hg, exercise_18_2_a g hg]
  simp [hm]

/-- **Exercise 18.2(c)** (Hansen, p. 667): `θ̂` is not a difference-in-differences estimator: it
equals the difference in differences `θ̂_DiD` of (18.1) plus the control group's time change,
`θ̂ = θ̂_DiD + (Ȳ_PA,1 − Ȳ_PA,0)`. -/
theorem exercise_18_2_c {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (y : n → ℝ) :
    olsCoef (Matrix.of fun i => exRow (exCell (g i))) y 2 =
      olsCoef (Matrix.of fun i => bscRow (g i)) y 3 +
        (bscCellMean g y (false, true) - bscCellMean g y (false, false)) := by
  rw [exercise_18_2_a g hg, eq_18_1 g hg]
  simp

/-- The mean of `f(cell) + e` over a nonempty cell is `f(cell)` plus the mean of `e`. -/
theorem ex_cellMean_add {n C : Type*} [Fintype n] [DecidableEq C] (g : n → C) (f : C → ℝ)
    (e : n → ℝ) (c : C) (hc : ∃ i, g i = c) :
    bscCellMean g (fun i => f (g i) + e i) c = f c + bscCellMean g e c := by
  obtain ⟨i₀, hi₀⟩ := hc
  have hne : ((Finset.univ.filter fun i => g i = c).card : ℝ) ≠ 0 := by
    have : 0 < (Finset.univ.filter fun i => g i = c).card :=
      Finset.card_pos.mpr ⟨i₀, by simp [hi₀]⟩
    positivity
  have hs : ∑ i ∈ Finset.univ.filter (fun i => g i = c), (f (g i) + e i) =
      ∑ i ∈ Finset.univ.filter (fun i => g i = c), (f c + e i) :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  simp only [bscCellMean, hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Exercise 18.2(d)** (Hansen, p. 667): if the data follow (18.1),
`Yᵢ = β₀ + β₁Stateᵢ + β₂Timeᵢ + θDᵢ + eᵢ`, then
`θ̂ = θ + β₂ + (ē_NJ,1 − ē_NJ,0)`: the regression without `Time` estimates `θ + β₂`, so it is an
appropriate estimator of the treatment effect under the assumption of no time effect,
`β₂ = 0` (and mean-zero errors). -/
theorem exercise_18_2_d {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (β₀ β₁ β₂ θ : ℝ) (e : n → ℝ) :
    olsCoef (Matrix.of fun i => exRow (exCell (g i)))
        (fun i => bscRow (g i) ⬝ᵥ ![β₀, β₁, β₂, θ] + e i) 2 =
      θ + β₂ + (bscCellMean g e (true, true) - bscCellMean g e (true, false)) := by
  rw [exercise_18_2_a g hg, ex_cellMean_add g (fun c => bscRow c ⬝ᵥ ![β₀, β₁, β₂, θ]) e _
    (hg _), ex_cellMean_add g (fun c => bscRow c ⬝ᵥ ![β₀, β₁, β₂, θ]) e _ (hg _)]
  simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four]
  ring

/-- Row sums of the two-way within transformation vanish in a balanced panel. -/
theorem ex_tw_row {N ι : Type*} [Fintype N] [Fintype ι] [Nonempty N] [Nonempty ι]
    (A : N → ι → ℝ) (i : N) : ∑ t, Hansen.PanelData.tivTW A i t = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Hansen.PanelData.tivTW, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun t j => A j t)]
  field_simp
  ring

/-- Column sums of the two-way within transformation vanish in a balanced panel. -/
theorem ex_tw_col {N ι : Type*} [Fintype N] [Fintype ι] [Nonempty N] [Nonempty ι]
    (A : N → ι → ℝ) (t : ι) : ∑ i, Hansen.PanelData.tivTW A i t = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Hansen.PanelData.tivTW, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

/-- The two-way within transformation is an orthogonal projection in a balanced panel:
`ΣᵢΣₜ ÄᵢₜBᵢₜ = ΣᵢΣₜ ÄᵢₜB̈ᵢₜ`. -/
theorem ex_tw_orth {N ι : Type*} [Fintype N] [Fintype ι] [Nonempty N] [Nonempty ι]
    (A B : N → ι → ℝ) :
    ∑ i, ∑ t, Hansen.PanelData.tivTW A i t * B i t =
      ∑ i, ∑ t, Hansen.PanelData.tivTW A i t * Hansen.PanelData.tivTW B i t := by
  set a : N → ℝ := fun i => (∑ s, B i s) / Fintype.card ι
  set b : ι → ℝ := fun t => (∑ j, B j t) / Fintype.card N
  set c : ℝ := (∑ j, ∑ s, B j s) / (Fintype.card N * Fintype.card ι)
  have hB : ∀ i t, B i t = Hansen.PanelData.tivTW B i t + (a i + b t - c) := fun i t => by
    simp only [Hansen.PanelData.tivTW, a, b, c]
    ring
  have hz : ∑ i, ∑ t, Hansen.PanelData.tivTW A i t * (a i + b t - c) = 0 := by
    have e1 : ∀ i, ∑ t, Hansen.PanelData.tivTW A i t * (a i + b t - c) =
        a i * ∑ t, Hansen.PanelData.tivTW A i t +
          ∑ t, Hansen.PanelData.tivTW A i t * (b t - c) := fun i => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [e1, ex_tw_row, mul_zero, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ex_tw_col, zero_mul, Finset.sum_const_zero]
  calc ∑ i, ∑ t, Hansen.PanelData.tivTW A i t * B i t =
      ∑ i, ∑ t, (Hansen.PanelData.tivTW A i t * Hansen.PanelData.tivTW B i t +
        Hansen.PanelData.tivTW A i t * (a i + b t - c)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by rw [hB i t]; ring
    _ = _ := by simp only [Finset.sum_add_distrib, hz, add_zero]

/-- **Exercise 18.3** (Hansen, p. 667): in `Yᵢₜ = θDᵢₜ + uᵢ + δₜ + εᵢₜ` (balanced) with an
instrument `Zᵢₜ` correlated with `Dᵢₜ` and independent of `εᵢₜ`, apply the two-way within
transformation (17.65) (`Hansen.PanelData.eq_17_65`), which removes `uᵢ` and `δₜ`:
`Ÿ = θD̈ + ε̈`; then estimate by IV on the transformed data, `θ̂ = ΣZ̈Ÿ/ΣZ̈D̈`, whose error is
`θ̂ − θ = ΣZ̈ε/ΣZ̈D̈` (the transformation is an orthogonal projection, so only the moments of `Z̈`
and `ε` enter). The FE-2SLS estimator of §17.28 is `Hansen.PanelData.fiv_within`. -/
theorem exercise_18_3 {N ι : Type*} [Fintype N] [Fintype ι] [Nonempty N] [Nonempty ι]
    (θ : ℝ) (D Z ε Y : N → ι → ℝ) (u : N → ℝ) (δ : ι → ℝ)
    (hY : ∀ i t, Y i t = θ * D i t + u i + δ t + ε i t)
    (hZD : ∑ i, ∑ t, Hansen.PanelData.tivTW Z i t * Hansen.PanelData.tivTW D i t ≠ 0) :
    Hansen.PanelData.tivTW Y =
        (fun i t => θ * Hansen.PanelData.tivTW D i t + Hansen.PanelData.tivTW ε i t) ∧
      (∑ i, ∑ t, Hansen.PanelData.tivTW Z i t * Hansen.PanelData.tivTW Y i t) /
          (∑ i, ∑ t, Hansen.PanelData.tivTW Z i t * Hansen.PanelData.tivTW D i t) =
        θ + (∑ i, ∑ t, Hansen.PanelData.tivTW Z i t * ε i t) /
          (∑ i, ∑ t, Hansen.PanelData.tivTW Z i t * Hansen.PanelData.tivTW D i t) := by
  have hYe : Y = fun i t => θ * D i t + (δ t + u i + ε i t) := by
    funext i t
    rw [hY]
    ring
  have hsc : Hansen.PanelData.tivTW (fun i t => θ * D i t) =
      fun i t => θ * Hansen.PanelData.tivTW D i t := by
    funext i t
    simp only [Hansen.PanelData.tivTW, ← Finset.mul_sum]
    ring
  have h1 : Hansen.PanelData.tivTW Y =
      fun i t => θ * Hansen.PanelData.tivTW D i t + Hansen.PanelData.tivTW ε i t := by
    rw [hYe, Hansen.PanelData.tiv_TW_add, Hansen.PanelData.eq_17_65, hsc]
  refine ⟨h1, ?_⟩
  rw [h1, ex_tw_orth Z ε]
  field_simp
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

/-- **Exercise 18.4** (Hansen, p. 667), treated regions: the regression test for homogeneous
treatment effects can include only `N₂ − 1` treated-region interactions, since with all `N₂`
the regressors are linearly dependent (`D = Σ_{r treated} Hᵣ`), while with one dropped they are
linearly independent (`mlt_treated_dependent`, `mlt_treated_independent`). -/
theorem exercise_18_4_treated {U R : Type*} [Fintype U] [DecidableEq U] [Fintype R]
    [DecidableEq R] (reg : U → R) (tr : R → Bool) (r₀ : R) (hr₀ : tr r₀ = true)
    (hctrl : ∃ i, tr (reg i) = false) (hreg : ∀ r, tr r = true → ∃ i, reg i = r) :
    (∀ o, mltComb reg tr 0 0 1 (fun r => if tr r then -1 else 0) o = 0) ∧
      ∀ (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ), cH r₀ = 0 → (∀ r, tr r = false → cH r = 0) →
        (∀ o, mltComb reg tr cU cT cD cH o = 0) → cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 :=
  ⟨mlt_treated_dependent reg tr, fun _ _ _ _ h0 hc h =>
    mlt_treated_independent reg tr r₀ hr₀ hctrl hreg h0 hc h⟩

/-- **Exercise 18.4** (Hansen, p. 667), control regions: the regression test for equal control
effects can include only `N₁ − 1` control-region interactions, since with all `N₁` the regressors
are linearly dependent (`Time − D = Σ_{r control} Hᵣ`), while with one dropped they are linearly
independent (`mlt_control_dependent`, `mlt_control_independent`). -/
theorem exercise_18_4_control {U R : Type*} [Fintype U] [DecidableEq U] [Fintype R]
    [DecidableEq R] (reg : U → R) (tr : R → Bool) (r₁ : R) (hr₁ : tr r₁ = false)
    (htr : ∃ i, tr (reg i) = true) (hreg : ∀ r, tr r = false → ∃ i, reg i = r) :
    (∀ o, mltComb reg tr 0 1 (-1) (fun r => if tr r then 0 else -1) o = 0) ∧
      ∀ (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ), cH r₁ = 0 → (∀ r, tr r = true → cH r = 0) →
        (∀ o, mltComb reg tr cU cT cD cH o = 0) → cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 :=
  ⟨mlt_control_dependent reg tr, fun _ _ _ _ h1 ht h =>
    mlt_control_independent reg tr r₁ hr₁ htr hreg h1 ht h⟩

/-- **Exercise 18.5(a)** (Hansen, p. 667): the difference-in-differences estimate of the effect of
Act 10 is `(16.72 − 15.23) − (18.10 − 16.42) = −0.19`. -/
theorem exercise_18_5_a : ((16.72 : ℝ) - 15.23) - (18.10 - 16.42) = -0.19 := by norm_num

/-- **Exercise 18.5(b)–(c)** (Hansen, pp. 667–668): with counties as observations, cells labelled
`(Wisconsin, Post2010)` and the county averages of the table (16.42, 15.23, 18.10, 16.72), the
regression `wage = α + γWisconsin + δPost2010 + βAct10 + e` (regressors in the order of (18.1))
gives `α̂ = 16.42`, `γ̂ = −1.19`, `δ̂ = 1.68` and `β̂ = −0.19`, whatever the numbers of counties
(Exercise 18.5 needs no balance: the state averages are averages over the counties of each
state–period cell). -/
theorem exercise_18_5_bc {n : Type*} [Fintype n] (g : n → Bool × Bool)
    (hg : ∀ c, ∃ i, g i = c) (y : n → ℝ) (h00 : bscCellMean g y (false, false) = 16.42)
    (h10 : bscCellMean g y (true, false) = 15.23) (h01 : bscCellMean g y (false, true) = 18.10)
    (h11 : bscCellMean g y (true, true) = 16.72) :
    olsCoef (Matrix.of fun i => bscRow (g i)) y = ![16.42, -1.19, 1.68, -0.19] := by
  rw [eq_18_1 g hg y, h00, h10, h01, h11]
  funext j
  fin_cases j <;> norm_num

end Hansen.DifferenceInDifferences
