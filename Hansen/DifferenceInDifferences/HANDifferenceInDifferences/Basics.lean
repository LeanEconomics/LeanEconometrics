/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Algebra

/-!
# The 2 × 2 difference-in-differences regression (Hansen §18.2)

Hansen, *Econometrics* (2022), §18.2, pp. 654–656: the Card–Krueger table as the saturated dummy
regression (18.1) `Yᵢₜ = β₀ + β₁Stateᵢ + β₂Timeₜ + θDᵢₜ + εᵢₜ`, `Dᵢₜ = Stateᵢ·Timeₜ`.

* `bsc_ols_of_cellMeans`: in any regression whose regressors depend only on a cell label, a
  coefficient vector whose fitted value in every cell is the cell mean is the OLS estimator
  (when `X'X` is nonsingular). This is the general fact behind every saturated regression of the
  chapter (Hayashi's normal equations, `Hayashi.FiniteSampleOLS.alg_normal_eq_unique'`).
* `eq_18_1`: with all four cells nonempty, OLS on (18.1) gives `β̂₀ = Ȳ_PA,0`,
  `β̂₁ = Ȳ_NJ,0 − Ȳ_PA,0`, `β̂₂ = Ȳ_PA,1 − Ȳ_PA,0` and
  `θ̂ = (Ȳ_NJ,1 − Ȳ_NJ,0) − (Ȳ_PA,1 − Ȳ_PA,0)`, the double difference.
* `bsc_table_656`: the population table of p. 656 (cell means in terms of `β₀, β₁, β₂, θ`).
* `bsc_table_18_1`: the arithmetic of Table 18.1 and the coefficients it implies for (18.2); the
  "Difference" column of Table 18.1 is Pennsylvania minus New Jersey, the opposite sign to the
  coefficient `β₁` of p. 656 and (18.2) (`docs/corrections.md`, item 6).

The rows of the regression are indexed by any finite set of observations `n` with a cell map
`g : n → C`; the panel structure (restaurants observed twice) plays no role in (18.1).
-/

namespace Hansen.DifferenceInDifferences

open Matrix Hayashi.FiniteSampleOLS

variable {n C : Type*} [Fintype n] [DecidableEq C]

/-- The mean of `y` over the observations in cell `c`, `Ȳ_c`. -/
noncomputable def bscCellMean (g : n → C) (y : n → ℝ) (c : C) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => g i = c), y i) /
    (Finset.univ.filter (fun i => g i = c)).card

/-- Within each cell the deviations from the cell mean sum to zero. -/
theorem bsc_sum_dev_cell (g : n → C) (y : n → ℝ) (c : C) :
    ∑ i ∈ Finset.univ.filter (fun i => g i = c), (y i - bscCellMean g y c) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, bscCellMean]
  by_cases h : (Finset.univ.filter (fun i => g i = c)).card = 0
  · rw [Finset.card_eq_zero] at h
    simp [h]
  · field_simp
    ring

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Saturated regressions (Hansen, §18.2, p. 655): if the regressors of observation `i` are
`r(g(i))` for a cell label `g(i)`, `X'X` is nonsingular, and the coefficient vector `b` fits every
cell mean, `r(c)'b = Ȳ_c`, then `b` is the OLS estimator. -/
theorem bsc_ols_of_cellMeans [Finite C] (g : n → C) (r : C → k → ℝ)
    (hX : ((Matrix.of fun i => r (g i))ᵀ * Matrix.of fun i => r (g i)).det ≠ 0) (y : n → ℝ)
    {b : k → ℝ} (hb : ∀ i, r (g i) ⬝ᵥ b = bscCellMean g y (g i)) :
    olsCoef (Matrix.of fun i => r (g i)) y = b := by
  have := Fintype.ofFinite C
  refine (alg_normal_eq_unique' _ hX y ?_).symm
  ext a
  have hrow : ∀ i, (y - (Matrix.of fun i => r (g i)) *ᵥ b) i = y i - bscCellMean g y (g i) := by
    intro i
    simp only [Pi.sub_apply, mulVec, Matrix.of_apply, hb]
  simp only [mulVec, dotProduct, transpose_apply, Matrix.of_apply, hrow, Pi.zero_apply]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hc : ∀ i ∈ Finset.univ.filter (fun i => g i = c),
      r (g i) a * (y i - bscCellMean g y (g i)) = r c a * (y i - bscCellMean g y c) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, bsc_sum_dev_cell, mul_zero]

/-- A `0/1` dummy as a real number. -/
def bscDummy (b : Bool) : ℝ := if b then 1 else 0

/-- `0/1` dummies: `dummy(false) = 0`. -/
theorem bsc_dummy_false : bscDummy false = 0 := rfl

/-- `0/1` dummies: `dummy(true) = 1`. -/
theorem bsc_dummy_true : bscDummy true = 1 := rfl

/-- The regressors of (18.1) in cell `(State, Time)`: `(1, State, Time, State·Time)`. -/
def bscRow (c : Bool × Bool) : Fin 4 → ℝ :=
  ![1, bscDummy c.1, bscDummy c.2, bscDummy c.1 * bscDummy c.2]

/-- The design of (18.1) has full column rank when all four cells are nonempty. -/
theorem bsc_design_det {g : n → Bool × Bool} (hg : ∀ c, ∃ i, g i = c) :
    ((Matrix.of fun i => bscRow (g i))ᵀ * Matrix.of fun i => bscRow (g i)).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  have hcell : ∀ c, bscRow c ⬝ᵥ d = 0 := by
    intro c
    obtain ⟨i, hi⟩ := hg c
    have := congrFun hd i
    simpa [mulVec, hi] using this
  have h00 := hcell (false, false)
  have h10 := hcell (true, false)
  have h01 := hcell (false, true)
  have h11 := hcell (true, true)
  simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] at h00 h10 h01 h11
  ext j
  fin_cases j <;> simp <;> linarith

/-- **(18.1)** (Hansen, p. 655–656): the saturated regression of `Y` on
`(1, State, Time, D = State·Time)`, with all four state–period cells nonempty, reproduces the cell
means: `β̂₀ = Ȳ_PA,0`, `β̂₁ = Ȳ_NJ,0 − Ȳ_PA,0`, `β̂₂ = Ȳ_PA,1 − Ȳ_PA,0`, and the coefficient on
the treatment dummy is the difference in differences
`θ̂ = (Ȳ_NJ,1 − Ȳ_NJ,0) − (Ȳ_PA,1 − Ȳ_PA,0)`. Cells are labelled `(State, Time)`. -/
theorem eq_18_1 (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c) (y : n → ℝ) :
    olsCoef (Matrix.of fun i => bscRow (g i)) y =
      ![bscCellMean g y (false, false),
        bscCellMean g y (true, false) - bscCellMean g y (false, false),
        bscCellMean g y (false, true) - bscCellMean g y (false, false),
        (bscCellMean g y (true, true) - bscCellMean g y (true, false)) -
          (bscCellMean g y (false, true) - bscCellMean g y (false, false))] := by
  refine bsc_ols_of_cellMeans g bscRow (bsc_design_det hg) y fun i => ?_
  rcases g i with ⟨_ | _, _ | _⟩ <;>
    simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four]

/-- Hansen, table on p. 656: in the regression (18.1) the cell expectations are
`β₀ + β₁State + β₂Time + θState·Time`, so `β₁` is the before-period state difference, `β₂` the
control state's time effect, `β₂ + θ` the treated state's time effect, `β₁ + θ` the after-period
state difference, and `θ` the difference in differences. -/
theorem bsc_table_656 (β₀ β₁ β₂ θ : ℝ) :
    let m := fun c : Bool × Bool => bscRow c ⬝ᵥ ![β₀, β₁, β₂, θ]
    m (false, false) = β₀ ∧ m (true, false) = β₀ + β₁ ∧ m (false, true) = β₀ + β₂ ∧
      m (true, true) = β₀ + β₁ + β₂ + θ ∧ m (true, false) - m (false, false) = β₁ ∧
      m (true, true) - m (false, true) = β₁ + θ ∧ m (true, true) - m (true, false) = β₂ + θ ∧
      m (false, true) - m (false, false) = β₂ ∧
      (m (true, true) - m (true, false)) - (m (false, true) - m (false, false)) = θ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] <;> ring

/-- Hansen, Table 18.1, p. 654, and (18.2), p. 656: from the printed cell means (New Jersey
20.43, 20.90; Pennsylvania 23.38, 21.10) the changes are `0.47` and `−2.28` and the double
difference is `2.75`; the regression (18.2) then has `β̂₀ = 23.38`, `β̂₁ = −2.95`,
`β̂₂ = −2.28`, `θ̂ = 2.75` (printed rounded as 23.4, −2.9, −2.3, 2.75). The table's
"Difference" column `2.95`, `0.20` is Pennsylvania minus New Jersey, whose own difference is
`−2.75` (`docs/corrections.md`, item 6). -/
theorem bsc_table_18_1 :
    (20.90 : ℝ) - 20.43 = 0.47 ∧ (21.10 : ℝ) - 23.38 = -2.28 ∧
      ((20.90 : ℝ) - 20.43) - (21.10 - 23.38) = 2.75 ∧ (20.43 : ℝ) - 23.38 = -2.95 ∧
      (23.38 : ℝ) - 20.43 = 2.95 ∧ (21.10 : ℝ) - 20.90 = 0.20 ∧ (0.20 : ℝ) - 2.95 = -2.75 := by
  norm_num

end Hansen.DifferenceInDifferences
