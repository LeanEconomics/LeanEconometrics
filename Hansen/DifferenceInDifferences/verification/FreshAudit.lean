import HAYFiniteSampleOLS.Algebra
import HANConditionalExpectation.Applications
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import EMFMatrixAlgebra.Idempotent
import HANLeastSquaresAlgebra.Partitioned
import HANLeastSquaresRegression.Clustering
import HANPanelData.TimeInvariant
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Two-way fixed effects and the saturated regression (Hansen §18.2, Exercise 18.1)

Hansen, *Econometrics* (2022), §18.2, p. 656, and Exercise 18.1, pp. 666–667. Dummy-variable
regressions `Y = θD + a(g) + b(h) + e` with two families of dummies (labels `g : n → G` and
`h : n → H`) are collinear (the dummy-variable trap), so their least-squares fits are not unique
in `(a, b)`; they are characterised by the normal equations (`two_isLS_iff`). The
coefficient `θ` is nevertheless unique whenever the residual of `D` on the dummies has positive
sum of squares (`two_theta_eq`).

* (18.1) with state and time dummies and (18.3) with individual and time dummies, in a balanced
  panel with a treatment that varies at the state–time level: the state–time demeaned treatment
  `D̃` (`twoDt`) is orthogonal to the individual dummies (**Exercise 18.1(a)**,
  `two_orth_individual`), and both regressions give `θ̂ = Σ D̃Y / Σ D̃²` (**(18.3)**, `eq_18_3`,
  **Exercise 18.1(c)**).
* In an unbalanced panel both claims fail (**Exercise 18.1(b)**, `two_unbalanced`): five
  observations of three individuals, where the two regressions give `θ̂ = −1/2` and `θ̂ = 0`.
* Read literally ("any variable demeaned at the state level"), Exercise 18.1(a) fails for a
  variable that varies across individuals within a state, even in a balanced panel
  (`two_orth_individual_printed_false`; `docs/corrections.md`, item 3).
-/

namespace Hansen.DifferenceInDifferences

variable {n G H : Type*} [Fintype n] [DecidableEq G] [DecidableEq H]

/-- The residual `Yₒ − θDₒ − a(g(o)) − b(h(o))` of a two-way dummy regression. -/
def twoResid (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) (o : n) : ℝ :=
  Y o - θ * D o - a (g o) - b (h o)

/-- The sum of squared residuals of a two-way dummy regression. -/
def twoSSR (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : ℝ :=
  ∑ o, twoResid g h D Y θ a b o ^ 2

/-- `(θ, a, b)` is a least-squares fit of `Y` on `D` and the two families of dummies. -/
def twoIsLS (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : Prop :=
  ∀ θ' a' b', twoSSR g h D Y θ a b ≤ twoSSR g h D Y θ' a' b'

/-- The normal equations: the residual is orthogonal to `D` and to every dummy. -/
def twoNormal (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) : Prop :=
  (∑ o, D o * twoResid g h D Y θ a b o = 0) ∧
    (∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), twoResid g h D Y θ a b o = 0) ∧
    ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), twoResid g h D Y θ a b o = 0

omit [DecidableEq G] [DecidableEq H] in
/-- A sum weighted by a function of a label splits over the label's fibres. -/
theorem two_sum_fiber {X : Type*} [Fintype X] [DecidableEq X] (g : n → X) (a : X → ℝ)
    (f : n → ℝ) : ∑ o, a (g o) * f o =
      ∑ x, a x * ∑ o ∈ Finset.univ.filter (fun o => g o = x), f o := by
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o ho => by rw [(Finset.mem_filter.mp ho).2]

omit [DecidableEq G] [DecidableEq H] in
/-- First-order condition: if `Σ(e − cz)² ≥ Σe²` for every `c` then `Σez = 0`. -/
theorem two_foc (e z : n → ℝ) (hmin : ∀ c : ℝ, ∑ o, e o ^ 2 ≤ ∑ o, (e o - c * z o) ^ 2) :
    ∑ o, e o * z o = 0 := by
  set B := ∑ o, e o * z o
  set Cz := ∑ o, z o ^ 2
  have hC : 0 ≤ Cz := Finset.sum_nonneg fun o _ => sq_nonneg _
  have hexp : ∀ c : ℝ, ∑ o, (e o - c * z o) ^ 2 = ∑ o, e o ^ 2 - 2 * c * B + c ^ 2 * Cz := by
    intro c
    simp only [B, Cz, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  have h := hmin (B / (Cz + 1))
  rw [hexp] at h
  have hpos : 0 < Cz + 1 := by linarith
  have key : 0 ≤ B ^ 2 * (-Cz - 2) / (Cz + 1) ^ 2 := by
    have : B ^ 2 * (-Cz - 2) / (Cz + 1) ^ 2 = -2 * (B / (Cz + 1)) * B + (B / (Cz + 1)) ^ 2 * Cz :=
      by field_simp; ring
    rw [this]
    linarith
  have hden : 0 < (Cz + 1) ^ 2 := by positivity
  have h2 : 0 ≤ B ^ 2 * (-Cz - 2) := by
    have := mul_nonneg key hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  have hB : B ^ 2 ≤ 0 := by nlinarith [sq_nonneg B]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hB (sq_nonneg B))

/-- Hansen, §18.2, p. 656, and Exercise 18.1: a least-squares fit of a two-way dummy regression
is characterised by the normal equations (no rank condition is needed). -/
theorem two_isLS_iff [Finite G] [Finite H]
    (g : n → G) (h : n → H) (D Y : n → ℝ) (θ : ℝ) (a : G → ℝ) (b : H → ℝ) :
    twoIsLS g h D Y θ a b ↔ twoNormal g h D Y θ a b := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  set e := twoResid g h D Y θ a b with he
  constructor
  · intro hLS
    refine ⟨?_, fun x => ?_, fun y => ?_⟩
    · have := two_foc e D fun c => by
        have := hLS (θ + c) a b
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        ring
      rw [← this]
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    · have := two_foc e (fun o => if g o = x then 1 else 0) fun c => by
        have := hLS θ (fun x' => a x' + if x' = x then c else 0) b
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        split_ifs <;> ring
      calc ∑ o ∈ Finset.univ.filter (fun o => g o = x), twoResid g h D Y θ a b o
          = ∑ o, e o * (if g o = x then 1 else 0) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp [he]
        _ = 0 := this
    · have := two_foc e (fun o => if h o = y then 1 else 0) fun c => by
        have := hLS θ a (fun y' => b y' + if y' = y then c else 0)
        simp only [twoSSR] at this
        convert this using 2 with o
        simp only [he, twoResid]
        split_ifs <;> ring
      calc ∑ o ∈ Finset.univ.filter (fun o => h o = y), twoResid g h D Y θ a b o
          = ∑ o, e o * (if h o = y then 1 else 0) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp [he]
        _ = 0 := this
  · rintro ⟨hD, hg, hh⟩ θ' a' b'
    have hcross : ∑ o, e o * ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) = 0 :=
      by
      have h1 : ∑ o, e o * ((θ - θ') * D o) = 0 := by
        rw [show (∑ o, e o * ((θ - θ') * D o)) = (θ - θ') * ∑ o, D o * e o by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring, hD, mul_zero]
      have h2 : ∑ o, e o * (a (g o) - a' (g o)) = 0 := by
        rw [show (∑ o, e o * (a (g o) - a' (g o))) = ∑ o, (a - a') (g o) * e o from
          Finset.sum_congr rfl fun o _ => by simp only [Pi.sub_apply]; ring, two_sum_fiber]
        exact Finset.sum_eq_zero fun x _ => by rw [hg x, mul_zero]
      have h3 : ∑ o, e o * (b (h o) - b' (h o)) = 0 := by
        rw [show (∑ o, e o * (b (h o) - b' (h o))) = ∑ o, (b - b') (h o) * e o from
          Finset.sum_congr rfl fun o _ => by simp only [Pi.sub_apply]; ring, two_sum_fiber]
        exact Finset.sum_eq_zero fun y _ => by rw [hh y, mul_zero]
      simp only [mul_add, Finset.sum_add_distrib, h1, h2, h3, add_zero]
    have hexp : twoSSR g h D Y θ' a' b' = twoSSR g h D Y θ a b +
        2 * ∑ o, e o * ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) +
        ∑ o, ((θ - θ') * D o + (a (g o) - a' (g o)) + (b (h o) - b' (h o))) ^ 2 := by
      simp only [twoSSR, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by simp only [he, twoResid]; ring
    rw [hexp, hcross, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => sq_nonneg _)

/-- The key step of Exercise 18.1(c) (Hansen, p. 667): let `D̃` be orthogonal to both families of
dummies with `D − D̃` in their span. Then every least-squares solution `θ` of the two-way dummy
regression satisfies `θ·ΣD̃² = ΣD̃Y` (Frisch–Waugh–Lovell for the treatment coefficient). -/
theorem two_theta_eq [Finite G] [Finite H]
    (g : n → G) (h : n → H) (D Y Dt : n → ℝ) (α : G → ℝ) (γ : H → ℝ)
    (hDt : ∀ o, D o - Dt o = α (g o) + γ (h o))
    (hg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), Dt o = 0)
    (hh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), Dt o = 0) {θ : ℝ} {a : G → ℝ}
    {b : H → ℝ} (hN : twoNormal g h D Y θ a b) :
    θ * ∑ o, Dt o ^ 2 = ∑ o, Dt o * Y o := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  obtain ⟨hD, he, hf⟩ := hN
  set e := twoResid g h D Y θ a b with hee
  have hY : ∀ o, Y o = θ * Dt o + (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) + e o := by
    intro o
    have := hDt o
    simp only [hee, twoResid]
    linear_combination θ * this
  have hfib : ∀ (c : G → ℝ) (d : H → ℝ), ∑ o, Dt o * (c (g o) + d (h o)) = 0 := by
    intro c d
    have h1 : ∑ o, Dt o * (c (g o) + d (h o)) = ∑ o, c (g o) * Dt o + ∑ o, d (h o) * Dt o := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h1, two_sum_fiber g c Dt, two_sum_fiber h d Dt]
    simp [hg, hh]
  have hfibe : ∑ o, (α (g o) + γ (h o)) * e o = 0 := by
    have h1 : ∑ o, (α (g o) + γ (h o)) * e o = ∑ o, α (g o) * e o + ∑ o, γ (h o) * e o := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h1, two_sum_fiber g α e, two_sum_fiber h γ e]
    simp [he, hf]
  have hDte : ∑ o, Dt o * e o = 0 := by
    have h1 : ∑ o, Dt o * e o = ∑ o, D o * e o - ∑ o, (α (g o) + γ (h o)) * e o := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun o _ => by rw [← hDt o]; ring
    rw [h1, hD, hfibe, sub_zero]
  have hsplit : ∑ o, Dt o * Y o = θ * ∑ o, Dt o ^ 2 +
      ∑ o, Dt o * (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) + ∑ o, Dt o * e o := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by rw [hY o]; ring
  have hmid : ∑ o, Dt o * (θ * (α (g o) + γ (h o)) + a (g o) + b (h o)) = 0 :=
    (Finset.sum_congr rfl fun o _ => by ring).trans
      (hfib (fun x => θ * α x + a x) fun y => θ * γ y + b y)
  rw [hsplit, hmid, hDte, add_zero, add_zero]

/-- Uniqueness of the residual on two families of dummies: if `W − r` and `W − r'` are both in
the span of the dummies and `r`, `r'` are both orthogonal to every dummy, then `r = r'`. -/
theorem two_resid_unique [Finite G] [Finite H]
    (g : n → G) (h : n → H) (W r r' : n → ℝ) (α α' : G → ℝ)
    (γ γ' : H → ℝ) (hr : ∀ o, W o - r o = α (g o) + γ (h o))
    (hr' : ∀ o, W o - r' o = α' (g o) + γ' (h o))
    (hg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), r o = 0)
    (hh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), r o = 0)
    (hg' : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), r' o = 0)
    (hh' : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), r' o = 0) : r = r' := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  set d : n → ℝ := fun o => r o - r' o with hd
  have hdg : ∀ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), d o = 0 := fun x => by
    simp only [hd, Finset.sum_sub_distrib, hg, hg', sub_zero]
  have hdh : ∀ y, ∑ o ∈ Finset.univ.filter (fun o => h o = y), d o = 0 := fun y => by
    simp only [hd, Finset.sum_sub_distrib, hh, hh', sub_zero]
  have hsq : ∑ o, d o ^ 2 = 0 := by
    have h1 : ∑ o, d o ^ 2 =
        ∑ o, (α' - α) (g o) * d o + ∑ o, (γ' - γ) (h o) * d o := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      have e1 := hr o
      have e2 := hr' o
      simp only [hd, Pi.sub_apply]
      linear_combination (r o - r' o) * (e2 - e1)
    rw [h1, two_sum_fiber g _ d, two_sum_fiber h _ d]
    simp [hdg, hdh]
  funext o
  have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (d o)).mp hsq o
    (Finset.mem_univ o)
  have : d o = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
  simpa [hd, sub_eq_zero] using this

/-! ### Balanced panels: Exercise 18.1(a), (18.3), Exercise 18.1(c) -/

variable {N S ι : Type*} [Fintype N] [Fintype S] [Fintype ι] [DecidableEq N] [DecidableEq S]
  [DecidableEq ι]

omit [Fintype N] [Fintype S] [Fintype ι] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- A treatment varying at the state–time level, `Dᵢₜ = w(state(i), t)`, observed for every
individual `i` in every period `t` (a balanced panel). -/
def twoTreat (st : N → S) (w : S → ι → ℝ) : N × ι → ℝ := fun o => w (st o.1) o.2

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The treatment demeaned at the state–time level in a balanced panel:
`D̃ᵢₜ = w(s, t) − w̄_s· − w̄_·t + w̄`, with `s = state(i)`, `w̄_s· = T⁻¹Σₜ w(s, t)`,
`w̄_·t = N⁻¹Σᵢ w(state(i), t)`, `w̄ = (NT)⁻¹ΣᵢΣₜ w(state(i), t)`. -/
noncomputable def twoDt (st : N → S) (w : S → ι → ℝ) : N × ι → ℝ := fun o =>
  w (st o.1) o.2 - (∑ t, w (st o.1) t) / Fintype.card ι - (∑ i, w (st i) o.2) / Fintype.card N +
    (∑ i, ∑ t, w (st i) t) / (Fintype.card N * Fintype.card ι)

omit [Fintype N] [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The state component `w̄_s·` of the fitted treatment. -/
noncomputable def twoAlpha (w : S → ι → ℝ) (s : S) : ℝ := (∑ t, w s t) / Fintype.card ι

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- The time component `w̄_·t − w̄` of the fitted treatment. -/
noncomputable def twoGamma (st : N → S) (w : S → ι → ℝ) (t : ι) : ℝ :=
  (∑ i, w (st i) t) / Fintype.card N - (∑ i, ∑ t, w (st i) t) / (Fintype.card N * Fintype.card ι)

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- `D − D̃` is in the span of the state and time dummies. -/
theorem two_Dt_span (st : N → S) (w : S → ι → ℝ) (o : N × ι) :
    twoTreat st w o - twoDt st w o = twoAlpha w (st o.1) + twoGamma st w o.2 := by
  simp only [twoTreat, twoDt, twoAlpha, twoGamma]
  ring

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- **Exercise 18.1(a)**, the computation (Hansen, p. 666): in a balanced panel the
state–time demeaned treatment sums to zero over the periods of each individual, `ΣₜD̃ᵢₜ = 0`. -/
theorem two_Dt_indiv [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (i : N) :
    ∑ t, twoDt st w (i, t) = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [twoDt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun t i => w (st i) t)]
  field_simp
  ring

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- In a balanced panel `ΣᵢD̃ᵢₜ = 0` for every period `t`. -/
theorem two_Dt_time [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (t : ι) :
    ∑ i, twoDt st w (i, t) = 0 := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [twoDt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

omit [Fintype S] [DecidableEq S] [DecidableEq ι] in
/-- A sum over the observations of individual `i` in a balanced panel. -/
theorem two_fiber_fst (f : N × ι → ℝ) (i : N) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.1 = i), f o = ∑ t, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

omit [Fintype S] [DecidableEq N] [DecidableEq S] in
/-- A sum over the observations of period `t` in a balanced panel. -/
theorem two_fiber_snd (f : N × ι → ℝ) (t : ι) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.2 = t), f o = ∑ i, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

omit [Fintype S] [DecidableEq N] [DecidableEq ι] in
/-- A sum over the observations of state `s` in a balanced panel. -/
theorem two_fiber_state (st : N → S) (f : N × ι → ℝ) (s : S) :
    ∑ o ∈ Finset.univ.filter (fun o : N × ι => st o.1 = s), f o =
      ∑ i ∈ Finset.univ.filter (fun i => st i = s), ∑ t, f (i, t) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : st i = s <;> simp [h]

omit [Fintype S] in
/-- **Exercise 18.1(a)** (Hansen, p. 666): in a balanced panel, a treatment varying at the
state–time level, demeaned at the state level (its residual `D̃` on the state and time dummies,
unique by `two_resid_unique`), is orthogonal to every individual dummy. -/
theorem two_orth_individual [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) :
    (∀ o, twoTreat st w o - twoDt st w o = twoAlpha w (st o.1) + twoGamma st w o.2) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o : N × ι => st o.1 = s), twoDt st w o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.2 = t), twoDt st w o = 0) ∧
      ∀ i, ∑ o ∈ Finset.univ.filter (fun o : N × ι => o.1 = i), twoDt st w o = 0 := by
  refine ⟨two_Dt_span st w, fun s => ?_, fun t => ?_, fun i => ?_⟩
  · rw [two_fiber_state]
    exact Finset.sum_eq_zero fun i _ => two_Dt_indiv st w i
  · rw [two_fiber_snd]
    exact two_Dt_time st w t
  · rw [two_fiber_fst]
    exact two_Dt_indiv st w i

omit [Fintype S] [DecidableEq N] [DecidableEq S] [DecidableEq ι] in
/-- **(18.3)** (Hansen, p. 656): in a balanced panel with a treatment varying at the state–time
level, the regression with state and time dummies ((18.1)) and the two-way fixed-effects
regression with individual and time dummies ((18.3), equivalently (18.4)) give the same
coefficient on the treatment, `θ̂ = ΣD̃Y/ΣD̃²`, for every least-squares fit of either, provided
`ΣD̃² ≠ 0`. -/
theorem eq_18_3 [Finite S] [Nonempty N] [Nonempty ι] (st : N → S) (w : S → ι → ℝ) (Y : N × ι → ℝ)
    (hvar : ∑ o, twoDt st w o ^ 2 ≠ 0) {θA θB : ℝ} {a : S → ℝ} {b v : ι → ℝ} {u : N → ℝ}
    (hA : twoIsLS (fun o => st o.1) Prod.snd (twoTreat st w) Y θA a b)
    (hB : twoIsLS Prod.fst Prod.snd (twoTreat st w) Y θB u v) :
    θA = (∑ o, twoDt st w o * Y o) / ∑ o, twoDt st w o ^ 2 ∧
      θB = (∑ o, twoDt st w o * Y o) / ∑ o, twoDt st w o ^ 2 := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨hspan, hs, ht, hi⟩ := two_orth_individual st w
  have nA : twoNormal (fun o : N × ι => st o.1) Prod.snd (twoTreat st w) Y θA a b :=
    (two_isLS_iff (fun o : N × ι => st o.1) Prod.snd (twoTreat st w) Y θA a b).mp hA
  have eA := two_theta_eq (fun o => st o.1) Prod.snd (twoTreat st w) Y (twoDt st w)
    (twoAlpha w) (twoGamma st w) hspan hs ht nA
  have eB := two_theta_eq Prod.fst Prod.snd (twoTreat st w) Y (twoDt st w)
    (fun i => twoAlpha w (st i)) (twoGamma st w) hspan hi ht
    ((two_isLS_iff _ _ _ _ _ _ _).mp hB)
  exact ⟨by rw [← eA]; field_simp, by rw [← eB]; field_simp⟩

/-- Non-vacuity of `eq_18_3`: two states with one individual each, two periods, the treatment
`State·Time` and `Y = D`. Then `ΣD̃² = 1/4 ≠ 0` and `θ = 1` (with zero dummy coefficients) is a
least-squares fit of both regressions. -/
theorem two_eq_18_3_instance :
    ∑ o, twoDt (id : Bool → Bool) (fun s t => bscDummy s * bscDummy t) o ^ 2 = 1 / 4 ∧
      twoIsLS (fun o : Bool × Bool => id o.1) Prod.snd
        (twoTreat id fun s t => bscDummy s * bscDummy t)
        (twoTreat id fun s t => bscDummy s * bscDummy t) 1 0 0 ∧
      twoIsLS Prod.fst Prod.snd (twoTreat id fun s t => bscDummy s * bscDummy t)
        (twoTreat id fun s t => bscDummy s * bscDummy t) 1 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [twoDt, Fintype.sum_prod_type, bscDummy]
    norm_num
  · rw [two_isLS_iff]
    simp [twoNormal, twoResid]
  · rw [two_isLS_iff]
    simp [twoNormal, twoResid]

/-- The regression (18.1) is the two-way dummy regression with state and time dummies: its OLS
coefficients give a least-squares fit `θ = θ̂`, `a(s) = β̂₀ + β̂₁s`, `b(t) = β̂₂t` (any
`a(s) + b(t)` on `{0, 1}²` is `β₀ + β₁s + β₂t`). -/
theorem two_ols_isLS {n : Type*} [Fintype n] (g : n → Bool × Bool) (hg : ∀ c, ∃ i, g i = c)
    (y : n → ℝ) :
    twoIsLS (fun o => (g o).1) (fun o => (g o).2)
      (fun o => bscDummy (g o).1 * bscDummy (g o).2) y
      (Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 3)
      (fun s => Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 0 +
        Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 1 * bscDummy s)
      (fun t => Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun i => bscRow (g i)) y 2 *
        bscDummy t) := by
  intro θ' a' b'
  set X : Matrix n (Fin 4) ℝ := Matrix.of fun i => bscRow (g i)
  set β := Hayashi.FiniteSampleOLS.olsCoef X y
  have hssr : ∀ (γ : Fin 4 → ℝ) (θ : ℝ) (a b : Bool → ℝ),
      (∀ c : Bool × Bool, bscRow c ⬝ᵥ γ = θ * (bscDummy c.1 * bscDummy c.2) + a c.1 + b c.2) →
      Hayashi.FiniteSampleOLS.ssr X y γ =
        twoSSR (fun o => (g o).1) (fun o => (g o).2)
          (fun o => bscDummy (g o).1 * bscDummy (g o).2) y θ a b := by
    intro γ θ a b hγ
    simp only [Hayashi.FiniteSampleOLS.ssr, twoSSR, twoResid, dotProduct, Pi.sub_apply, sq]
    refine Finset.sum_congr rfl fun o _ => ?_
    have := hγ (g o)
    simp only [X, Matrix.mulVec, Matrix.of_apply] at this ⊢
    rw [this]
    ring
  have h1 := hssr β (β 3) (fun s => β 0 + β 1 * bscDummy s) (fun t => β 2 * bscDummy t)
    fun c => by
      rcases c with ⟨_ | _, _ | _⟩ <;> simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four]
      ring
  have h2 := hssr ![a' false + b' false, a' true - a' false, b' true - b' false, θ'] θ' a' b'
    fun c => by
      rcases c with ⟨_ | _, _ | _⟩ <;> simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] <;>
        ring
  rw [← h1, ← h2]
  exact (Hayashi.FiniteSampleOLS.eq_1_2_1 X (bsc_design_det hg) y _).2

/-- **Exercise 18.1(c)** and (18.3)–(18.4) (Hansen, pp. 656, 666–667): in a balanced panel of
individuals in two states observed in two periods (both states nonempty), the OLS coefficient
`θ̂` on `D = State·Time` in the regression (18.1) on `(1, State, Time, D)` equals the coefficient
of every least-squares fit of the two-way fixed-effects regression (18.3) with individual and
time effects, and both are `ΣD̃Y/ΣD̃²`. -/
theorem two_eq_18_1_eq_18_3 {N : Type*} [Fintype N] (st : N → Bool)
    (h1 : ∃ i, st i = true) (h0 : ∃ i, st i = false) (Y : N × Bool → ℝ) {θ : ℝ} {u : N → ℝ}
    {v : Bool → ℝ}
    (hB : twoIsLS Prod.fst Prod.snd (twoTreat st fun s t => bscDummy s * bscDummy t) Y θ u v) :
    Hayashi.FiniteSampleOLS.olsCoef (Matrix.of fun o : N × Bool => bscRow (st o.1, o.2)) Y 3 =
      θ := by
  classical
  have hN : Nonempty N := ⟨h1.choose⟩
  set w : Bool → Bool → ℝ := fun s t => bscDummy s * bscDummy t
  have hg : ∀ c : Bool × Bool, ∃ o : N × Bool, (st o.1, o.2) = c := by
    rintro ⟨s, t⟩
    cases s
    · exact ⟨(h0.choose, t), by rw [h0.choose_spec]⟩
    · exact ⟨(h1.choose, t), by rw [h1.choose_spec]⟩
  have hA := two_ols_isLS (fun o : N × Bool => (st o.1, o.2)) hg Y
  have hvar : ∑ o, twoDt st w o ^ 2 ≠ 0 := by
    intro hz
    have hDt0 : ∀ o, twoDt st w o = 0 := fun o => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (twoDt st w o)).mp hz o
        (Finset.mem_univ o)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    set d : Fin 4 → ℝ := ![twoAlpha w false + twoGamma st w false,
      twoAlpha w true - twoAlpha w false, twoGamma st w true - twoGamma st w false, -1]
    have hXd : Matrix.mulVec (Matrix.of fun o : N × Bool => bscRow (st o.1, o.2)) d = 0 := by
      funext o
      have hs := two_Dt_span st w o
      rw [hDt0 o, sub_zero] at hs
      simp only [twoTreat] at hs
      have hw : ∀ s t, w s t = bscDummy s * bscDummy t := fun s t => rfl
      simp only [Matrix.mulVec, Matrix.of_apply, Pi.zero_apply, d]
      rcases o with ⟨i, t⟩
      rcases hst : st i <;> rcases t <;> rw [hst] at hs <;> rw [hw] at hs <;>
        simp [bscRow, bscDummy, dotProduct, Fin.sum_univ_four] at hs ⊢ <;> linarith
    have := Hayashi.FiniteSampleOLS.alg_mulVec_eq_zero _ (bsc_design_det hg) hXd
    have h3 := congrFun this 3
    simp [d] at h3
  have e := eq_18_3 st w Y hvar hA hB
  exact e.1.trans e.2.symm

/-! ### Unbalanced panels: Exercise 18.1(b) -/

/-- The individual of each of five observations: `a, a, b, b, c`. -/
def twoUbInd : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- The state of each individual: `a` in the control state `0`, `b` and `c` in the treated
state `1`. -/
def twoUbSt : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The period of each observation: individual `c` is observed only in period `0`. -/
def twoUbTm : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]

/-- The treatment `State·Time`. -/
def twoUbD : Fin 5 → ℝ := ![0, 0, 0, 1, 0]

/-- The outcome. -/
def twoUbY : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

/-- The residual of the treatment on the state and time dummies. -/
noncomputable def twoUbR : Fin 5 → ℝ := ![2 / 7, -2 / 7, -1 / 7, 2 / 7, -1 / 7]

/-- **Exercise 18.1(b)** (Hansen, p. 666): in unbalanced samples the claim fails. With five
observations of three individuals (`a` and `b` observed twice, `c` only before the policy):
* the treatment demeaned at the state level, `D̃ = (2, −2, −1, 2, −1)/7` (its residual on the
  state and time dummies), is not orthogonal to the dummy of individual `c` (nor of `b`);
* every least-squares fit of (18.1) (state and time dummies) has `θ̂ = −1/2`, every
  least-squares fit of (18.3) (individual and time dummies) has `θ̂ = 0`, and both regressions
  have least-squares fits. -/
theorem two_unbalanced :
    (∀ o, twoUbD o - twoUbR o = ![-2 / 7, 1 / 7] (twoUbSt (twoUbInd o)) + ![0, 4 / 7] (twoUbTm o)) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o => twoUbSt (twoUbInd o) = s), twoUbR o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o => twoUbTm o = t), twoUbR o = 0) ∧
      ∑ o ∈ Finset.univ.filter (fun o => twoUbInd o = 2), twoUbR o ≠ 0 ∧
      ∑ o ∈ Finset.univ.filter (fun o => twoUbInd o = 1), twoUbR o ≠ 0 ∧
      (∀ θ a b, twoIsLS (fun o => twoUbSt (twoUbInd o)) twoUbTm twoUbD twoUbY θ a b →
        θ = -1 / 2) ∧
      twoIsLS (fun o => twoUbSt (twoUbInd o)) twoUbTm twoUbD twoUbY (-1 / 2) ![0, 1 / 2] 0 ∧
      (∀ θ u v, twoIsLS twoUbInd twoUbTm twoUbD twoUbY θ u v → θ = 0) ∧
      twoIsLS twoUbInd twoUbTm twoUbD twoUbY 0 ![0, 0, 1] 0 := by
  refine ⟨fun o => ?_, fun s => ?_, fun t => ?_, ?_, ?_, fun θ a b hLS => ?_, ?_,
    fun θ u v hLS => ?_, ?_⟩
  · fin_cases o <;> simp [twoUbD, twoUbR, twoUbSt, twoUbInd, twoUbTm] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases s <;> simp [twoUbR, twoUbSt, twoUbInd] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases t <;> simp [twoUbR, twoUbTm] <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [twoUbR, twoUbInd]
  · rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [twoUbR, twoUbInd]
    norm_num
  · obtain ⟨hD, hs, ht⟩ := (two_isLS_iff _ _ _ _ _ _ _).mp hLS
    have h0 := hs 0
    have h1 := hs 1
    have t0 := ht 0
    have t1 := ht 1
    rw [Finset.sum_filter, Fin.sum_univ_five] at h0 h1 t0 t1
    rw [Fin.sum_univ_five] at hD
    simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd, twoUbTm] at hD h0 h1 t0 t1
    linarith
  · rw [two_isLS_iff]
    refine ⟨?_, fun s => ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_five]
      simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd]
      norm_num
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases s <;> simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd]
      norm_num
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases t <;> simp [twoResid, twoUbD, twoUbY, twoUbSt, twoUbInd, twoUbTm] <;> norm_num
  · obtain ⟨hD, hi, ht⟩ := (two_isLS_iff _ _ _ _ _ _ _).mp hLS
    have i0 := hi 0
    have i1 := hi 1
    have i2 := hi 2
    have t0 := ht 0
    have t1 := ht 1
    rw [Finset.sum_filter, Fin.sum_univ_five] at i0 i1 i2 t0 t1
    rw [Fin.sum_univ_five] at hD
    simp [twoResid, twoUbD, twoUbY, twoUbInd, twoUbTm] at hD i0 i1 i2 t0 t1
    linarith
  · rw [two_isLS_iff]
    refine ⟨?_, fun i => ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_five]
      simp [twoResid, twoUbD, twoUbY, twoUbInd]
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases i <;> simp [twoResid, twoUbD, twoUbY, twoUbInd]
    · rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases t <;> simp [twoResid, twoUbD, twoUbY, twoUbInd, twoUbTm]

/-- Exercise 18.1(a) read literally — "individual-level fixed effects are orthogonal to **any**
variable demeaned at the state level" — is false even in a balanced panel when the variable
varies across individuals within a state: one state, two individuals, one period, `W = (1, 0)`.
Its residual on the state and time dummies is `(1/2, −1/2)`, which is not orthogonal to the first
individual's dummy (`docs/corrections.md`, item 3). The claim holds for variables varying at the
state–time level (`two_orth_individual`). -/
theorem two_orth_individual_printed_false :
    let W : Fin 2 × Unit → ℝ := fun o => if o.1 = 0 then 1 else 0
    let r : Fin 2 × Unit → ℝ := fun o => W o - 1 / 2
    (∀ o, W o - r o = (fun _ : Unit => (1 / 2 : ℝ)) ((fun _ : Fin 2 => ()) o.1) +
        (fun _ : Unit => (0 : ℝ)) o.2) ∧
      (∀ s, ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => (fun _ : Fin 2 => ()) o.1 = s),
        r o = 0) ∧
      (∀ t, ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => o.2 = t), r o = 0) ∧
      ∑ o ∈ Finset.univ.filter (fun o : Fin 2 × Unit => o.1 = 0), r o ≠ 0 := by
  intro W r
  refine ⟨fun o => by simp [W, r], fun s => ?_, fun t => ?_, ?_⟩
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W, Fin.sum_univ_two]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W, Fin.sum_univ_two]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [r, W]
    norm_num

end Hansen.DifferenceInDifferences

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multiple units: the exclusion tests of §18.4 (Hansen, Exercise 18.4)

Hansen, *Econometrics* (2022), §18.4, pp. 658–659, and Exercise 18.4, p. 667. Units `i` (e.g.
restaurants) belong to regions `reg(i)`; a region is treated or a control region; there are two
periods. The regression `Yᵢₜ = θDᵢₜ + uᵢ + vₜ + εᵢₜ` (unit dummies, the time dummy `Timeₜ` and
`D = Treated·Time`) is augmented with region-by-time interactions `Hᵣ = 1{reg(i) = r}·Timeₜ`.

* Homogeneous treatment effects: with all `N₂` treated-region interactions the regressors are
  linearly dependent, `D = Σ_{r treated} Hᵣ` (`mlt_treated_dependent`); dropping one treated
  region `r₀` leaves them linearly independent (`mlt_treated_independent`), so the test has
  `N₂ − 1` restrictions (`mlt_card_erase`).
* Equal control effects: with all `N₁` control-region interactions,
  `Time − D = Σ_{r control} Hᵣ` (`mlt_control_dependent`); dropping one control region gives
  linear independence (`mlt_control_independent`): `N₁ − 1` restrictions.

Linear (in)dependence is stated with coefficient functions supported on the admissible
interactions; the regressors are functions on the balanced panel `U × {before, after}`.
-/

namespace Hansen.DifferenceInDifferences

variable {U R : Type*} [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]

/-- The linear combination `Σᵢ cᵤ(i)dᵢ + c_T·Time + c_D·D + Σᵣ c_H(r)Hᵣ` of the unit dummies, the
time dummy, the treatment `D = Treated·Time` and the region-by-time interactions. -/
noncomputable def mltComb (reg : U → R) (tr : R → Bool) (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ)
    (o : U × Bool) : ℝ :=
  ∑ i, cU i * (if o.1 = i then 1 else 0) + cT * bscDummy o.2 +
    cD * (bscDummy (tr (reg o.1)) * bscDummy o.2) +
    ∑ r, cH r * ((if reg o.1 = r then 1 else 0) * bscDummy o.2)

/-- The combination at unit `i` in period `t`:
`cᵤ(i) + (c_T + c_D·Treated(i) + c_H(reg(i)))·Time(t)`. -/
theorem mlt_comb_eval (reg : U → R) (tr : R → Bool) (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ)
    (i : U) (t : Bool) :
    mltComb reg tr cU cT cD cH (i, t) =
      cU i + (cT + cD * bscDummy (tr (reg i)) + cH (reg i)) * bscDummy t := by
  simp only [mltComb]
  have h1 : ∑ j, cU j * (if i = j then (1 : ℝ) else 0) = cU i := by simp
  have h2 : ∑ r, cH r * ((if reg i = r then (1 : ℝ) else 0) * bscDummy t) =
      cH (reg i) * bscDummy t := by simp
  rw [h1, h2]
  ring

/-- Hansen, §18.4, p. 659, and Exercise 18.4: including the interactions of **all** `N₂` treated
regions with time makes the regressors linearly dependent (the dummy-variable trap):
`D = Σ_{r treated} Hᵣ`, i.e. the nonzero combination `D − Σ_{r treated} Hᵣ` vanishes. -/
theorem mlt_treated_dependent (reg : U → R) (tr : R → Bool) :
    ∀ o, mltComb reg tr 0 0 1 (fun r => if tr r then -1 else 0) o = 0 := by
  rintro ⟨i, t⟩
  rw [mlt_comb_eval]
  simp only [Pi.zero_apply, bscDummy]
  split_ifs <;> simp_all

/-- Hansen, §18.4, p. 659, and Exercise 18.4: with the interaction of one treated region `r₀`
dropped, the regressors (unit dummies, time, `D`, and the interactions of the other treated
regions) are linearly independent, provided there is a control unit and every treated region has
a unit. -/
theorem mlt_treated_independent (reg : U → R) (tr : R → Bool) (r₀ : R) (hr₀ : tr r₀ = true)
    (hctrl : ∃ i, tr (reg i) = false) (hreg : ∀ r, tr r = true → ∃ i, reg i = r)
    {cU : U → ℝ} {cT cD : ℝ} {cH : R → ℝ} (hH₀ : cH r₀ = 0)
    (hHc : ∀ r, tr r = false → cH r = 0) (h : ∀ o, mltComb reg tr cU cT cD cH o = 0) :
    cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 := by
  have hU : ∀ i, cU i = 0 := fun i => by
    have := h (i, false)
    rwa [mlt_comb_eval, bsc_dummy_false, mul_zero, add_zero] at this
  have h1 : ∀ i, cT + cD * bscDummy (tr (reg i)) + cH (reg i) = 0 := fun i => by
    have := h (i, true)
    rwa [mlt_comb_eval, hU, bsc_dummy_true, mul_one, zero_add] at this
  obtain ⟨c, hc⟩ := hctrl
  have hT : cT = 0 := by
    have := h1 c
    rwa [hc, hHc _ hc, bsc_dummy_false, mul_zero, add_zero, add_zero] at this
  obtain ⟨i₀, hi₀⟩ := hreg r₀ hr₀
  have hD : cD = 0 := by
    have := h1 i₀
    rwa [hi₀, hr₀, hT, hH₀, bsc_dummy_true, mul_one, zero_add, add_zero] at this
  refine ⟨funext hU, hT, hD, funext fun r => ?_⟩
  rcases hr : tr r
  · exact hHc r hr
  · obtain ⟨i, hi⟩ := hreg r hr
    have := h1 i
    rwa [hi, hT, hD, zero_mul, zero_add, zero_add] at this

/-- Hansen, §18.4, p. 659, and Exercise 18.4: including the interactions of **all** `N₁` control
regions with time makes the regressors linearly dependent:
`Time − D = Σ_{r control} Hᵣ`. -/
theorem mlt_control_dependent (reg : U → R) (tr : R → Bool) :
    ∀ o, mltComb reg tr 0 1 (-1) (fun r => if tr r then 0 else -1) o = 0 := by
  rintro ⟨i, t⟩
  rw [mlt_comb_eval]
  simp only [Pi.zero_apply, bscDummy]
  split_ifs <;> simp_all

/-- Hansen, §18.4, p. 659, and Exercise 18.4: with the interaction of one control region `r₁`
dropped, the regressors (unit dummies, time, `D`, and the interactions of the other control
regions) are linearly independent, provided there is a treated unit and every control region
has a unit. -/
theorem mlt_control_independent (reg : U → R) (tr : R → Bool) (r₁ : R) (hr₁ : tr r₁ = false)
    (htr : ∃ i, tr (reg i) = true) (hreg : ∀ r, tr r = false → ∃ i, reg i = r)
    {cU : U → ℝ} {cT cD : ℝ} {cH : R → ℝ} (hH₁ : cH r₁ = 0)
    (hHt : ∀ r, tr r = true → cH r = 0) (h : ∀ o, mltComb reg tr cU cT cD cH o = 0) :
    cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 := by
  have hU : ∀ i, cU i = 0 := fun i => by
    have := h (i, false)
    rwa [mlt_comb_eval, bsc_dummy_false, mul_zero, add_zero] at this
  have h1 : ∀ i, cT + cD * bscDummy (tr (reg i)) + cH (reg i) = 0 := fun i => by
    have := h (i, true)
    rwa [mlt_comb_eval, hU, bsc_dummy_true, mul_one, zero_add] at this
  obtain ⟨i₁, hi₁⟩ := hreg r₁ hr₁
  have hT : cT = 0 := by
    have := h1 i₁
    rwa [hi₁, hr₁, hH₁, bsc_dummy_false, mul_zero, add_zero,
      add_zero] at this
  obtain ⟨j, hj⟩ := htr
  have hD : cD = 0 := by
    have := h1 j
    rwa [hj, hHt _ hj, hT, bsc_dummy_true, mul_one, zero_add, add_zero] at this
  refine ⟨funext hU, hT, hD, funext fun r => ?_⟩
  rcases hr : tr r
  · obtain ⟨i, hi⟩ := hreg r hr
    have := h1 i
    rwa [hi, hr, hT, hD, zero_mul, zero_add, zero_add] at this
  · exact hHt r hr

/-- Hansen, §18.4, p. 659: dropping one of the `N₂` treated regions leaves `N₂ − 1` interactions
(the number of restrictions of the exclusion test); likewise `N₁ − 1` for the control regions. -/
theorem mlt_card_erase (p : R → Prop) [DecidablePred p] (r₀ : R) (h : p r₀) :
    (Finset.univ.filter fun r => p r ∧ r ≠ r₀).card = (Finset.univ.filter p).card - 1 := by
  have : (Finset.univ.filter fun r => p r ∧ r ≠ r₀) = (Finset.univ.filter p).erase r₀ := by
    ext r
    simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simpa using h)]

end Hansen.DifferenceInDifferences

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification of the difference-in-differences coefficient (Hansen §18.3)

Hansen, *Econometrics* (2022), §18.3, pp. 657–658: **Theorem 18.1**. The two-way
difference-in-differences model with controls (18.5),
`Yᵢₜ = θDᵢₜ + Xᵢₜ'β + uᵢ + vₜ + εᵢₜ`, is written for one unit drawn from the population: the
treatment path `D : ι → Ω → Bool`, the controls `X : ι → Ω → (k → ℝ)`, an arbitrary
(possibly correlated, possibly non-integrable) individual effect `u`, constant time effects `vₜ`
and the idiosyncratic error `εₜ`.

The two-way within transformation (17.65) is used in its population form (the limit of the sample
transformation `Hansen.PanelData.tivTW` as the number of units grows): `Ÿₜ = Yₜ − Ȳ − E[Yₜ − Ȳ]`
with `Ȳ = T⁻¹Σₛ Yₛ` (`didW`). It removes `u` pointwise and the constants `vₜ` in mean
(`idn_model_within`). The projection coefficient of `Ÿ` on `Z̈ = (D̈, Ẍ')'` pooled over the
periods solves `(Σₜ E[Z̈ₜZ̈ₜ'])γ = Σₜ E[Z̈ₜŸₜ]` (`idnProjCoef`).

Departures (see `docs/corrections.md`):
* **Theorem 18.1 as printed is false** (`theorem_18_1_printed_false`): Conditions 1–4 hold (with
  `E[εₛ] = 0` as well) in a three-point example where the projection coefficient on `D̈` is
  `θ + 1`. The error `ε` is a nonlinear function of `X` uncorrelated with `X`; the treatment is
  a function of `X`, so it is conditionally independent of `ε` given `X`, yet correlated with
  `ε`.
* The corrected **`theorem_18_1`** strengthens Condition 3 to strict mean independence
  `E[εₛ | X₁, …, X_T] = 0`. With Condition 4 it yields `E[Dₜεₛ] = 0` through Theorem 2.12
  (`Hansen.ConditionalExpectation.theorem_2_12`, as in the book's proof), and the projection
  coefficient is `(θ, β)`; the average causal effect of `Dₜ` on `Yₜ` given `X` is `θ` (the
  structural function is linear by Condition 1). Instance: `idn_theorem_18_1_instance`.
* The treatment is binary (as in Theorem 2.12). Condition 2 is Hansen's per-period
  `E[Z̈ₜZ̈ₜ'] > 0`; only the pooled sum is used (`idn_Q_posDef`).
-/

namespace Hansen.DifferenceInDifferences

open MeasureTheory ProbabilityTheory Matrix Hansen.ConditionalExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The within weights `aₜᵣ = 1{r = t} − 1/T`: `Yₜ − Ȳ = Σᵣ aₜᵣYᵣ`. -/
noncomputable def idnWt (t r : ι) : ℝ := (if r = t then 1 else 0) - 1 / Fintype.card ι

omit [DecidableEq ι] in
/-- Hansen, (17.65), p. 630, population form: the two-way within transformation
`Ÿₜ = (Yₜ − Ȳ) − E[Yₜ − Ȳ]`, `Ȳ = T⁻¹Σₛ Yₛ`; the expectation replaces the cross-section mean. -/
noncomputable def didW (P : Measure Ω) (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  (Y t ω - (∑ r, Y r ω) / Fintype.card ι) -
    ∫ ω', (Y t ω' - (∑ r, Y r ω') / Fintype.card ι) ∂P

omit [MeasurableSpace Ω] in
/-- `Yₜ − Ȳ = Σᵣ aₜᵣYᵣ`. -/
theorem idn_dev_eq (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    Y t ω - (∑ r, Y r ω) / Fintype.card ι = ∑ r, idnWt t r * Y r ω := by
  simp only [idnWt, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_div, one_div, inv_mul_eq_div]

/-- The within weights sum to zero, `Σᵣ aₜᵣ = 0`. -/
theorem idn_sum_wt [Nonempty ι] (t : ι) : ∑ r, idnWt t r = 0 := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [idnWt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `Ÿₜ = Σᵣ aₜᵣYᵣ − E[Σᵣ aₜᵣYᵣ]`. -/
theorem idn_didW_eq (P : Measure Ω) (Y : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    didW P Y t ω = ∑ r, idnWt t r * Y r ω - ∫ ω', ∑ r, idnWt t r * Y r ω' ∂P := by
  simp only [didW, idn_dev_eq]

/-- If every `Yᵣ` is integrable, `E[Σᵣ aₜᵣYᵣ] = Σᵣ aₜᵣE[Yᵣ]`. -/
theorem idn_int_comb {P : Measure Ω} {Y : ι → Ω → ℝ} (hY : ∀ r, Integrable (Y r) P) (t : ι) :
    ∫ ω, ∑ r, idnWt t r * Y r ω ∂P = ∑ r, idnWt t r * ∫ ω, Y r ω ∂P := by
  rw [integral_finsetSum _ fun r _ => (hY r).const_mul _]
  exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _

omit [DecidableEq ι] in
/-- The within transform of a family of `L²` variables is in `L²`. -/
theorem idn_memLp {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    (hY : ∀ r, MemLp (Y r) 2 P) (t : ι) : MemLp (didW P Y t) 2 P := by
  classical
  have h1 : MemLp (fun ω => ∑ r, idnWt t r * Y r ω) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun r ω => idnWt t r * Y r ω) fun r _ => (hY r).const_mul (idnWt t r)
    convert this using 1
    funext ω
    simp
  have h2 := h1.sub (memLp_const (∫ ω', ∑ r, idnWt t r * Y r ω' ∂P))
  convert h2 using 1
  funext ω
  simp only [Pi.sub_apply, idn_didW_eq]

omit [DecidableEq ι] in
/-- The covariance step of the proof of Theorem 18.1: if `E[Zᵣεₛ] = 0` for all periods `r, s` and
`E[εₛ] = 0`, then `E[Z̈ₜε̈ₜ] = 0`. -/
theorem idn_cov_zero {P : Measure Ω} [IsProbabilityMeasure P] {Z e : ι → Ω → ℝ}
    (he : ∀ s, Integrable (e s) P) (hZe : ∀ r s, Integrable (fun ω => Z r ω * e s ω) P)
    (h0 : ∀ r s, ∫ ω, Z r ω * e s ω ∂P = 0) (he0 : ∀ s, ∫ ω, e s ω ∂P = 0) (t : ι) :
    ∫ ω, didW P Z t ω * didW P e t ω ∂P = 0 := by
  classical
  have hLe : ∫ ω, ∑ s, idnWt t s * e s ω ∂P = 0 := by
    rw [idn_int_comb he]
    simp [he0]
  have hdw : ∀ ω, didW P e t ω = ∑ s, idnWt t s * e s ω := by
    intro ω
    rw [idn_didW_eq, hLe, sub_zero]
  set c := ∫ ω, ∑ r, idnWt t r * Z r ω ∂P
  have hprod : ∀ ω, didW P Z t ω * didW P e t ω =
      ∑ r, ∑ s, (idnWt t r * idnWt t s) * (Z r ω * e s ω) - c * ∑ s, idnWt t s * e s ω := by
    intro ω
    rw [hdw, idn_didW_eq, sub_mul, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hprod]
  rw [integral_sub, integral_const_mul, hLe, mul_zero, sub_zero, integral_finsetSum]
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun s _ => by rw [integral_const_mul, h0, mul_zero]
    · exact fun s _ => (hZe r s).const_mul _
  · exact fun r _ => integrable_finsetSum _ fun s _ => (hZe r s).const_mul _
  · exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
      (hZe r s).const_mul _
  · exact (integrable_finsetSum _ fun s _ => (he s).const_mul _).const_mul _

omit [DecidableEq ι] in
/-- Hansen, p. 657: applying the two-way within transformation (17.65) to (18.5) gives
`Ÿₜ = θD̈ₜ + Ẍₜ'β + ε̈ₜ`. The individual effect `u` is removed pointwise (no moment condition
on `u` is needed) and the time effects `vₜ` in mean. -/
theorem idn_model_within {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {k : Type*}
    [Fintype k] (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) {d : ι → Ω → ℝ}
    {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} (hd : ∀ r, Integrable (d r) P)
    (hX : ∀ r a, Integrable (fun ω => X r ω a) P) (hε : ∀ r, Integrable (ε r) P)
    (t : ι) (ω : Ω) :
    didW P (fun s ω => θ * d s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) t ω =
      θ * didW P d t ω + ∑ a, β a * didW P (fun s ω => X s ω a) t ω + didW P ε t ω := by
  classical
  set C := ∑ r, idnWt t r * v r
  have hL : ∀ ω, ∑ r, idnWt t r * (θ * d r ω + X r ω ⬝ᵥ β + u ω + v r + ε r ω) =
      θ * ∑ r, idnWt t r * d r ω + ∑ a, β a * ∑ r, idnWt t r * X r ω a + C +
        ∑ r, idnWt t r * ε r ω := by
    intro ω
    have hu : ∑ r, idnWt t r * u ω = 0 := by rw [← Finset.sum_mul, idn_sum_wt, zero_mul]
    have hx : ∑ r, idnWt t r * X r ω ⬝ᵥ β = ∑ a, β a * ∑ r, idnWt t r * X r ω a := by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
    simp only [mul_add, Finset.sum_add_distrib, hu, hx, Finset.mul_sum, add_zero]
    congr 1
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  have hId := integrable_finsetSum Finset.univ fun r _ => (hd r).const_mul (idnWt t r)
  have hIX := fun a => integrable_finsetSum Finset.univ fun r _ =>
    (hX r a).const_mul (idnWt t r)
  have hIe := integrable_finsetSum Finset.univ fun r _ => (hε r).const_mul (idnWt t r)
  have hint : ∫ ω, ∑ r, idnWt t r * (θ * d r ω + X r ω ⬝ᵥ β + u ω + v r + ε r ω) ∂P =
      θ * ∫ ω, ∑ r, idnWt t r * d r ω ∂P +
        ∑ a, β a * ∫ ω, ∑ r, idnWt t r * X r ω a ∂P + C +
          ∫ ω, ∑ r, idnWt t r * ε r ω ∂P := by
    have hIXb : Integrable (fun ω => ∑ a, β a * ∑ r, idnWt t r * X r ω a) P :=
      integrable_finsetSum _ fun a _ => (hIX a).const_mul (β a)
    have I1 : ∫ ω, ∑ a, β a * ∑ r, idnWt t r * X r ω a ∂P =
        ∑ a, β a * ∫ ω, ∑ r, idnWt t r * X r ω a ∂P := by
      rw [integral_finsetSum _ fun a _ => (hIX a).const_mul (β a)]
      exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    simp_rw [hL]
    rw [integral_add ?_ hIe, integral_add ?_ (integrable_const C), integral_add ?_ hIXb,
      integral_const_mul, I1, integral_const]
    · simp only [probReal_univ, one_smul]
    · exact hId.const_mul θ
    · exact (hId.const_mul θ).add hIXb
    · exact ((hId.const_mul θ).add hIXb).add (integrable_const C)
  rw [idn_didW_eq, hint, hL, idn_didW_eq, idn_didW_eq]
  simp only [idn_didW_eq, mul_sub, Finset.sum_sub_distrib]
  ring

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hansen, p. 657: the regressors `Zₜ = (Dₜ, Xₜ')'` of (18.5), indexed by `Option k`
(`none` is the treatment dummy, `some a` the control `a`). -/
def idnZ (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) (o : Option k) (t : ι) (ω : Ω) : ℝ :=
  o.elim (if D t ω then 1 else 0) fun a => X t ω a

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, Theorem 18.1, Condition 2, p. 657: the period-`t` design `E[Z̈ₜZ̈ₜ']`. -/
noncomputable def idnQt (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) (t : ι) :
    Matrix (Option k) (Option k) ℝ :=
  Matrix.of fun o o' => ∫ ω, didW P (idnZ D X o) t ω * didW P (idnZ D X o') t ω ∂P

omit [DecidableEq ι] [DecidableEq k] in
/-- The pooled design `Σₜ E[Z̈ₜZ̈ₜ']`. -/
noncomputable def idnQ (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ) :
    Matrix (Option k) (Option k) ℝ :=
  ∑ t, idnQt P D X t

omit [DecidableEq ι] [DecidableEq k] in
/-- The pooled cross moment `Σₜ E[Z̈ₜŸₜ]`. -/
noncomputable def idnC (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ)
    (Y : ι → Ω → ℝ) : Option k → ℝ :=
  fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P Y t ω ∂P

omit [DecidableEq ι] in
/-- Hansen, p. 658: the projection coefficient of `Ÿ` on `Z̈`,
`γ = (Σₜ E[Z̈ₜZ̈ₜ'])⁻¹ Σₜ E[Z̈ₜŸₜ]`; its `none` entry is the coefficient on `D̈`. -/
noncomputable def idnProjCoef (P : Measure Ω) (D : ι → Ω → Bool) (X : ι → Ω → k → ℝ)
    (Y : ι → Ω → ℝ) : Option k → ℝ :=
  (idnQ P D X)⁻¹ *ᵥ idnC P D X Y

omit [Fintype k] [DecidableEq k] in
/-- The structural coefficients `(θ, β)` stacked as in `Z`. -/
def idnGamma (θ : ℝ) (β : k → ℝ) : Option k → ℝ := fun o => o.elim θ β

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, p. 658: under Condition 2 the projection coefficient is uniquely defined: any `γ`
with `(Σₜ E[Z̈ₜZ̈ₜ'])γ = Σₜ E[Z̈ₜŸₜ]` is `idnProjCoef`. -/
theorem idn_projCoef_unique [DecidableEq k] {P : Measure Ω} {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} {Y : ι → Ω → ℝ} (hQ : (idnQ P D X).det ≠ 0) {γ : Option k → ℝ}
    (hγ : idnQ P D X *ᵥ γ = idnC P D X Y) : idnProjCoef P D X Y = γ := by
  rw [idnProjCoef, ← hγ, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ),
    one_mulVec]

omit [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- Hansen's Condition 2, `E[Z̈ₜZ̈ₜ'] > 0` for every `t`, makes the pooled design positive
definite. -/
theorem idn_Q_posDef [Finite k] [Nonempty ι] {P : Measure Ω} {D : ι → Ω → Bool} {X : ι → Ω → k → ℝ}
    (hQ : ∀ t, (idnQt P D X t).PosDef) : (idnQ P D X).PosDef := by
  classical
  have := Fintype.ofFinite k
  obtain ⟨t₀⟩ := (inferInstance : Nonempty ι)
  rw [idnQ, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  refine (hQ t₀).add_posSemidef ?_
  exact Finset.sum_induction _ (fun A : Matrix (Option k) (Option k) ℝ => A.PosSemidef)
    (fun A B hA hB => hA.add hB)
    PosSemidef.zero fun t _ => (hQ t).posSemidef

omit [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k] in
/-- The regressors are in `L²`: the treatment dummy is bounded, the controls are assumed `L²`. -/
theorem idn_Z_memLp {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} (hD : ∀ t, Measurable (D t)) (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P)
    (o : Option k) (t : ι) : MemLp (idnZ D X o t) 2 P := by
  cases o with
  | none =>
    refine MemLp.of_bound ((measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (hD t)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    simp only [idnZ, Option.elim]
    split_ifs <;> simp
  | some a => exact hX t a

omit [DecidableEq ι] [DecidableEq k] in
/-- Hansen, p. 658, the algebra of the proof of Theorem 18.1: under (18.5),
`Σₜ E[Z̈ₜŸₜ] = (Σₜ E[Z̈ₜZ̈ₜ'])(θ, β')' + Σₜ E[Z̈ₜε̈ₜ]`. -/
theorem idn_C_decomp {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {D : ι → Ω → Bool}
    {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} (hD : ∀ t, Measurable (D t))
    (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P) (hε : ∀ t, MemLp (ε t) 2 P)
    (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) :
    idnC P D X (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) =
      idnQ P D X *ᵥ idnGamma θ β +
        fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P := by
  classical
  have hZ := idn_Z_memLp hD hX
  have hZW := fun o t => idn_memLp (fun r => hZ o r) t
  have hεW := fun t => idn_memLp hε t
  funext o
  have key : ∀ t, ∫ ω, didW P (idnZ D X o) t ω *
      didW P (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω) t ω ∂P =
      ∑ o', (∫ ω, didW P (idnZ D X o) t ω * didW P (idnZ D X o') t ω ∂P) * idnGamma θ β o' +
        ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P := by
    intro t
    have hw : ∀ ω, didW P (fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s +
        ε s ω) t ω = ∑ o', didW P (idnZ D X o') t ω * idnGamma θ β o' + didW P ε t ω := by
      intro ω
      rw [idn_model_within θ β u v (fun r => (hZ none r).integrable one_le_two)
        (fun r a => (hX r a).integrable one_le_two) (fun r => (hε r).integrable one_le_two),
        Fintype.sum_option]
      simp only [idnGamma, Option.elim]
      congr 1
      rw [mul_comm θ]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl
    simp_rw [hw, mul_add, Finset.mul_sum]
    have hI : ∀ o', Integrable (fun ω => didW P (idnZ D X o) t ω *
        (didW P (idnZ D X o') t ω * idnGamma θ β o')) P := fun o' => by
      simpa [mul_assoc] using ((hZW o t).integrable_mul (hZW o' t)).mul_const (idnGamma θ β o')
    rw [integral_add ?_ ?_, integral_finsetSum _ fun o' _ => hI o']
    · congr 1
      exact Finset.sum_congr rfl fun o' _ => by
        rw [← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    · exact integrable_finsetSum _ fun o' _ => hI o'
    · exact (hZW o t).integrable_mul (hεW t)
  simp only [idnC, Pi.add_apply, key, Finset.sum_add_distrib]
  congr 1
  simp only [idnQ, mulVec, dotProduct, Matrix.sum_apply, idnQt, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- **Theorem 18.1** (Hansen, p. 657), corrected (`docs/corrections.md`, item 1). In the
difference-in-differences model (18.5) for one unit, `Yₜ = θDₜ + Xₜ'β + u + vₜ + εₜ`
(Condition 1), with Hansen's Condition 2 (`E[Z̈ₜZ̈ₜ'] > 0` for every `t`), Condition 4
(`Dₜ ⫫ εₛ | X₁, …, X_T` for all `t, s`), and Condition 3 strengthened to strict mean independence
`E[εₛ | X₁, …, X_T] = 0`:
* the projection coefficient of `Ÿ` on `Z̈ = (D̈, Ẍ')'` is `(θ, β')'`; in particular the
  coefficient on `D̈` is `θ`;
* `θ` is the average causal effect of `Dₜ` on `Yₜ` conditional on `X` (Definition 2.8) for every
  value `x` of `X`, the structural function being `h(d, x, e) = θd + xₜ'β + e` with unobservable
  `e = u + vₜ + εₜ`.

The step `E[Dₜεₛ] = 0` is Theorem 2.12 (`Hansen.ConditionalExpectation.theorem_2_12`) applied to
`h(d, x, e) = 1{d}·e`, as in the book's proof; `E[Xₜεₛ] = 0` and `E[εₛ] = 0` follow from mean
independence (Theorems 2.3 and 2.1). With Hansen's Condition 3 alone the projection coefficient
need not be `θ`: `theorem_18_1_printed_false`. -/
theorem theorem_18_1 [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Nonempty ι] {D : ι → Ω → Bool} {X : ι → Ω → k → ℝ} {ε : ι → Ω → ℝ} {Y : ι → Ω → ℝ}
    (θ : ℝ) (β : k → ℝ) (u : Ω → ℝ) (v : ι → ℝ) (hD : ∀ t, Measurable (D t))
    (hXm : Measurable fun ω t => X t ω) (hX : ∀ t a, MemLp (fun ω => X t ω a) 2 P)
    (hεm : ∀ t, Measurable (ε t)) (hε : ∀ t, MemLp (ε t) 2 P)
    (h1 : ∀ t ω, Y t ω = θ * (if D t ω then 1 else 0) + X t ω ⬝ᵥ β + u ω + v t + ε t ω)
    (h2 : ∀ t, (idnQt P D X t).PosDef)
    (h3 : ∀ s, cef P (fun ω t => X t ω) (ε s) =ᵐ[P] 0)
    (h4 : ∀ t s, CondIndepFun (MeasurableSpace.comap (fun ω t => X t ω) inferInstance)
      hXm.comap_le (D t) (ε s) P) :
    idnProjCoef P D X Y = idnGamma θ β ∧ idnProjCoef P D X Y none = θ ∧
      ∀ t (x : ι → k → ℝ), aceX P (fun d (x' : ι → k → ℝ) e => θ * (if d then 1 else 0) +
        x' t ⬝ᵥ β + e) (fun ω t => X t ω) (fun ω => u ω + v t + ε t ω) x = θ := by
  classical
  set Xp : Ω → ι → k → ℝ := fun ω t => X t ω with hXp
  have hZ := idn_Z_memLp hD hX
  -- `E[εₛ] = 0` (Theorem 2.1)
  have he0 : ∀ s, ∫ ω, ε s ω ∂P = 0 := by
    intro s
    rw [← theorem_2_1 hXm (ε s), integral_congr_ae (h3 s)]
    simp
  -- `E[Xᵣεₛ] = 0` (Theorem 2.3)
  have hXe : ∀ r s a, ∫ ω, X r ω a * ε s ω ∂P = 0 := by
    intro r s a
    have hgm : Measurable fun x : ι → k → ℝ => x r a := by fun_prop
    have hg : StronglyMeasurable fun x : ι → k → ℝ => x r a := hgm.stronglyMeasurable
    rw [theorem_2_3 hXm hg ((hX r a).integrable_mul (hε s)) ((hε s).integrable one_le_two)]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [h3 s] with ω hω
    simp [hω]
  -- `E[Dᵣεₛ] = 0` (Theorem 2.12)
  have hDe : ∀ r s, ∫ ω, (if D r ω then (1 : ℝ) else 0) * ε s ω ∂P = 0 := by
    intro r s
    have hh : Measurable fun p : Bool × (ι → k → ℝ) × ℝ => (if p.1 then (1 : ℝ) else 0) * p.2.2 :=
      ((measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
        measurable_fst).mul measurable_snd.snd
    have hint : ∀ d : Bool, Integrable (fun ω => (if d then (1 : ℝ) else 0) * ε s ω) P := by
      intro d
      cases d <;> simp [(hε s).integrable one_le_two]
    obtain ⟨H1, -, H3⟩ := theorem_2_12 (P := P) (hD r) hXm (hεm s)
      (h := fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e) hh hint (h4 r s)
    have hfun : (fun ω => (if true then (1 : ℝ) else 0) * ε s ω -
        (if false then (1 : ℝ) else 0) * ε s ω) = ε s := by
      funext ω
      simp
    rw [hfun] at H3
    have hcia : ∀ d x, ciaRegression P (fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e)
        Xp (ε s) d x = (if d then 1 else 0) *
          aceX P (fun d (_ : ι → k → ℝ) e => (if d then (1 : ℝ) else 0) * e) Xp (ε s) x := by
      intro d x
      simp only [ciaRegression, aceX, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, sub_zero]
      exact integral_const_mul _ _
    rw [← theorem_2_1 (hXm.prodMk (hD r)), integral_congr_ae H1]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [H3, h3 s] with ω hω hω'
    simp only [hcia]
    rw [← hω, hω', Pi.zero_apply, mul_zero]
  have hZe0 : ∀ o r s, ∫ ω, idnZ D X o r ω * ε s ω ∂P = 0 := by
    intro o r s
    cases o with
    | none => exact hDe r s
    | some a => exact hXe r s a
  have hcov : ∀ o t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P = 0 := fun o t =>
    idn_cov_zero (fun s => (hε s).integrable one_le_two)
      (fun r s => (hZ o r).integrable_mul (hε s)) (hZe0 o) he0 t
  have hY : Y = fun s ω => θ * idnZ D X none s ω + X s ω ⬝ᵥ β + u ω + v s + ε s ω := by
    funext s ω
    rw [h1]
    rfl
  have hC : idnQ P D X *ᵥ idnGamma θ β = idnC P D X Y := by
    rw [hY, idn_C_decomp hD hX hε θ β u v]
    have h0 : (fun o => ∑ t, ∫ ω, didW P (idnZ D X o) t ω * didW P ε t ω ∂P) = 0 :=
      funext fun o => by simp [hcov]
    rw [h0, add_zero]
  have hproj := idn_projCoef_unique (idn_Q_posDef h2).det_pos.ne' hC
  refine ⟨hproj, by rw [hproj]; rfl, fun t x => ?_⟩
  simp [aceX]

/-! ### The printed Theorem 18.1 is false; an instance of the corrected one -/

/-- The uniform distribution on three points, the sample space of the counterexample. -/
noncomputable abbrev idnCxP : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

/-- `W ∈ {−1, 0, 1}`, uniformly distributed. -/
def idnCxW (ω : Fin 3) : ℝ := ((ω : ℕ) : ℝ) - 1

/-- The treatment: `D₀ = 1{W ≠ 0}`, `D₁ = 0`. -/
def idnCxD (t : Fin 2) (ω : Fin 3) : Bool := decide (t = 0 ∧ ω ≠ 1)

/-- The control: `X₀ = W`, `X₁ = 0`. -/
def idnCxX (t : Fin 2) (ω : Fin 3) (_ : Unit) : ℝ := if t = 0 then idnCxW ω else 0

/-- The error: `ε₀ = W² − 2/3`, `ε₁ = 0`; uncorrelated with `X` but `E[ε₀ | X] = ε₀ ≠ 0`. -/
noncomputable def idnCxE (t : Fin 2) (ω : Fin 3) : ℝ := if t = 0 then idnCxW ω ^ 2 - 2 / 3 else 0

/-- The outcome of Condition 1, with `u = 0`, `v = 0`. -/
noncomputable def idnCxY (θ : ℝ) (β : Unit → ℝ) (t : Fin 2) (ω : Fin 3) : ℝ :=
  θ * idnZ idnCxD idnCxX none t ω + idnCxX t ω ⬝ᵥ β + (fun _ => (0 : ℝ)) ω +
    (fun _ => (0 : ℝ)) t + idnCxE t ω

/-- Expectations under the uniform distribution on three points. -/
theorem idn_cx_int (f : Fin 3 → ℝ) : ∫ ω, f ω ∂idnCxP = (f 0 + f 1 + f 2) / 3 := by
  rw [idnCxP, PMF.integral_eq_sum]
  simp [Fin.sum_univ_three, PMF.uniformOfFintype_apply]
  ring

/-- `D̈ₜ = ±(W²/2 − 1/3)`. -/
theorem idn_cx_DW (t : Fin 2) (ω : Fin 3) :
    didW idnCxP (idnZ idnCxD idnCxX none) t ω =
      (if t = 0 then 1 else -1) * (idnCxW ω ^ 2 / 2 - 1 / 3) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnZ, idnCxD, idnCxW] <;> norm_num

/-- `Ẍₜ = ±W/2`. -/
theorem idn_cx_XW (t : Fin 2) (ω : Fin 3) (a : Unit) :
    didW idnCxP (idnZ idnCxD idnCxX (some a)) t ω = (if t = 0 then 1 else -1) * (idnCxW ω / 2) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnZ, idnCxX, idnCxW] <;> norm_num

/-- `ε̈ₜ = ±(W²/2 − 1/3) = D̈ₜ`. -/
theorem idn_cx_EW (t : Fin 2) (ω : Fin 3) :
    didW idnCxP idnCxE t ω = (if t = 0 then 1 else -1) * (idnCxW ω ^ 2 / 2 - 1 / 3) := by
  simp only [didW, idn_cx_int, Fin.sum_univ_two]
  fin_cases t <;> fin_cases ω <;> simp [idnCxE, idnCxW] <;> norm_num

/-- `E[Z̈ₜZ̈ₜ'] = diag(1/18, 1/6)` in each period. -/
theorem idn_cx_Qt (t : Fin 2) : idnQt idnCxP idnCxD idnCxX t =
    Matrix.diagonal fun o => o.elim (1 / 18) fun _ => 1 / 6 := by
  ext o o'
  rcases o with _ | ⟨⟩ <;> rcases o' with _ | ⟨⟩ <;>
    simp only [idnQt, Matrix.of_apply, idn_cx_DW, idn_cx_XW, idn_cx_int, Matrix.diagonal_apply,
      Option.elim, reduceCtorEq, ↓reduceIte] <;>
    fin_cases t <;> simp [idnCxW] <;> norm_num

/-- **Theorem 18.1 as printed is false** (Hansen, p. 657; `docs/corrections.md`, item 1). In the
example `W` uniform on `{−1, 0, 1}`, `T = 2`, `X = (W, 0)`, `D = (1{W ≠ 0}, 0)`,
`ε = (W² − 2/3, 0)`, `u = 0`, `v = 0`, for every `θ` and `β`:
* Condition 2 holds (`E[Z̈ₜZ̈ₜ'] = diag(1/18, 1/6) > 0`);
* Condition 3 holds (`E[Xₜεₛ] = 0` for all `t, s`), and also `E[εₛ] = 0`;
* Condition 4 holds (`ε` is a function of `X`, so `Dₜ ⫫ εₛ | X`);
* yet the projection coefficient on `D̈` is `θ + 1`, not `θ`: `E[Dₜεₛ] ≠ 0` because
  `E[εₛ | X] ≠ 0`. -/
theorem theorem_18_1_printed_false (θ : ℝ) (β : Unit → ℝ) :
    (∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef) ∧
      (∀ t s a, ∫ ω, idnCxX t ω a * idnCxE s ω ∂idnCxP = 0) ∧
      (∀ s, ∫ ω, idnCxE s ω ∂idnCxP = 0) ∧
      (∀ t s, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
        (measurable_of_countable _).comap_le (idnCxD t) (idnCxE s) idnCxP) ∧
      idnProjCoef idnCxP idnCxD idnCxX (idnCxY θ β) none = θ + 1 := by
  have hQt : ∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef := fun t => by
    rw [idn_cx_Qt, Matrix.posDef_diagonal_iff]
    intro o
    rcases o with _ | ⟨⟩ <;> norm_num
  refine ⟨hQt, fun t s a => ?_, fun s => ?_, fun t s => ?_, ?_⟩
  · rw [idn_cx_int]
    fin_cases t <;> fin_cases s <;> simp [idnCxX, idnCxE, idnCxW]
    norm_num
  · rw [idn_cx_int]
    fin_cases s <;> simp [idnCxE, idnCxW]
    norm_num
  · refine condIndepFun_of_measurable_right (measurable_of_countable _) ?_
    have hg : Measurable fun x : Fin 2 → Unit → ℝ => if s = 0 then x 0 () ^ 2 - 2 / 3 else 0 := by
      fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        fun_prop
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact measurable_const
    have he : idnCxE s = (fun x : Fin 2 → Unit → ℝ => if s = 0 then x 0 () ^ 2 - 2 / 3 else 0) ∘
        fun ω t => idnCxX t ω := by
      funext ω
      simp [idnCxE, idnCxX]
    rw [he]
    exact hg.comp (comap_measurable _)
  · have hD : ∀ t, Measurable (idnCxD t) := fun t => measurable_of_countable _
    have hX : ∀ t a, MemLp (fun ω => idnCxX t ω a) 2 idnCxP := fun t a => MemLp.of_discrete
    have hε : ∀ t, MemLp (idnCxE t) 2 idnCxP := fun t => MemLp.of_discrete
    have hdec : idnC idnCxP idnCxD idnCxX (idnCxY θ β) = idnQ idnCxP idnCxD idnCxX *ᵥ idnGamma θ β +
        fun o => ∑ t, ∫ ω, didW idnCxP (idnZ idnCxD idnCxX o) t ω * didW idnCxP idnCxE t ω
          ∂idnCxP :=
      idn_C_decomp hD hX hε θ β (fun _ => 0) (fun _ => 0)
    have hQ : idnQ idnCxP idnCxD idnCxX =
        Matrix.diagonal fun o => o.elim (1 / 9) fun _ => 1 / 3 := by
      ext o o'
      simp only [idnQ, Matrix.sum_apply, idn_cx_Qt, Fin.sum_univ_two, Matrix.diagonal_apply]
      split_ifs <;> rcases o with _ | ⟨⟩ <;> norm_num
    have hB : (fun o => ∑ t, ∫ ω, didW idnCxP (idnZ idnCxD idnCxX o) t ω *
        didW idnCxP idnCxE t ω ∂idnCxP) = fun o : Option Unit => o.elim (1 / 9) fun _ => 0 := by
      funext o
      rcases o with _ | ⟨⟩ <;>
        simp [idn_cx_DW, idn_cx_XW, idn_cx_EW, idn_cx_int, Fin.sum_univ_two, idnCxW] <;> norm_num
    have hγ : idnQ idnCxP idnCxD idnCxX *ᵥ idnGamma (θ + 1) β =
        idnC idnCxP idnCxD idnCxX (idnCxY θ β) := by
      rw [hdec, hB, hQ]
      funext o
      rcases o with _ | ⟨⟩ <;> simp [idnGamma, Matrix.mulVec_diagonal]
      ring
    rw [idn_projCoef_unique ((idn_Q_posDef hQt).det_pos.ne') hγ]
    rfl

/-- Non-vacuity of `theorem_18_1`: in the design of `theorem_18_1_printed_false` with `ε = 0`
(so that `E[ε | X] = 0`), all hypotheses of the corrected theorem hold, and its conclusion gives
the coefficient `θ` on `D̈`. -/
theorem idn_theorem_18_1_instance (θ : ℝ) (β : Unit → ℝ) :
    (∀ t, (idnQt idnCxP idnCxD idnCxX t).PosDef) ∧
      cef idnCxP (fun ω t => idnCxX t ω) (fun _ => (0 : ℝ)) =ᵐ[idnCxP] 0 ∧
      (∀ t, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
        (measurable_of_countable _).comap_le (idnCxD t) (fun _ => (0 : ℝ)) idnCxP) ∧
      idnProjCoef idnCxP idnCxD idnCxX (fun t ω => θ * (if idnCxD t ω then 1 else 0) +
        idnCxX t ω ⬝ᵥ β + 0 + 0 + 0) none = θ := by
  have hQt := (theorem_18_1_printed_false θ β).1
  have h3 : cef idnCxP (fun ω t => idnCxX t ω) (fun _ => (0 : ℝ)) =ᵐ[idnCxP] 0 := by
    change idnCxP[(0 : Fin 3 → ℝ) | _] =ᵐ[idnCxP] 0
    rw [condExp_zero]
  have h4 : ∀ t, CondIndepFun (MeasurableSpace.comap (fun ω t => idnCxX t ω) inferInstance)
      (measurable_of_countable _).comap_le (idnCxD t) (fun _ => (0 : ℝ)) idnCxP :=
    fun t => condIndepFun_const_right _ _
  refine ⟨hQt, h3, h4, ?_⟩
  exact (theorem_18_1 (ε := fun _ _ => 0) θ β (fun _ => 0) (fun _ => 0)
    (fun t => measurable_of_countable _) (measurable_of_countable _)
    (fun t a => MemLp.of_discrete) (fun t => measurable_const) (fun t => MemLp.of_discrete)
    (fun t ω => rfl) hQt (fun _ => h3) (fun t _ => h4 t)).2.1

end Hansen.DifferenceInDifferences

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trend specification: unit-specific trends (Hansen §18.6)

Hansen, *Econometrics* (2022), §18.6, pp. 661–662. Without controls, the balanced two-way model
with unit-specific linear trends (18.6) is `Yᵢₜ = θDᵢₜ + uᵢ + vₜ + t·wᵢ + εᵢₜ`, `t = 0, …, T − 1`.
The nuisance part `uᵢ + vₜ + t·wᵢ` is `trdFit u v w`.

* The `2N + T` nuisance coefficients have exactly two exact collinearities: `trdFit u v w = 0`
  iff `uᵢ = −α`, `vₜ = α + βt`, `wᵢ = −β` (`trd_kernel`, `T ≥ 2`), so they span a space of
  dimension `2N + T − 2`.
* `θ` is identified iff `D` is not in that span (`trd_theta_identified`). For `T = 2` it never
  is: every function on the panel is in the span (`trd_T2_not_identified`). A control unit and a
  treated unit whose treatment path is not affine in `t` suffice (`trd_identified`), already for
  `T = 3` (`trd_T3_instance`; Hansen's `T = 4`: `trd_T4_instance`), while a treatment that is
  affine in `t` for every unit is never identified, whatever `T` (`trd_affine_not_identified`).
  Hansen's "has `2N + T` coefficients and is identified as long as `T ≥ 4`" is therefore
  imprecise: the identified coefficients number `2N + T − 1` (with `θ`), `T ≥ 4` is neither
  necessary nor sufficient, and the condition is the rank condition `D ∉ span`
  (`docs/corrections.md`, item 4). With `N = 2`, `2N + T ≤ NT` iff `T ≥ 4` (Hansen's count) and
  `2N + T − 1 ≤ NT` iff `T ≥ 3` (`trd_count_two`).
* p. 662: the two-way model has `N + T` coefficients and `NT` observations, overidentified unless
  `N = T = 2` (`trd_overidentified`).
* The residual-regression ("generalised within") estimator is Frisch–Waugh–Lovell
  (`trd_within_fwl`, a corollary of `Hansen.LeastSquaresAlgebra.theorem_3_5`).
-/

namespace Hansen.DifferenceInDifferences

open Matrix

variable {N : Type*}

/-- Hansen, (18.6), p. 662: the nuisance part `uᵢ + vₜ + t·wᵢ` (individual effects, time
effects and unit-specific linear trends), `t = 0, …, T − 1`. -/
def trdFit {T : ℕ} (u : N → ℝ) (v : Fin T → ℝ) (w : N → ℝ) : N × Fin T → ℝ :=
  fun o => u o.1 + v o.2 + ((o.2 : ℕ) : ℝ) * w o.1

/-- Hansen, (18.6), p. 662: the exact collinearities of the `2N + T` nuisance coefficients. For
`T ≥ 2`, `uᵢ + vₜ + t·wᵢ = 0` for all `i, t` iff `uᵢ = −α`, `vₜ = α + βt`, `wᵢ = −β` for some
`α, β`: a two-dimensional kernel, so the nuisance regressors have rank `2N + T − 2`. -/
theorem trd_kernel {T : ℕ} (hT : 2 ≤ T) [Nonempty N] (u : N → ℝ) (v : Fin T → ℝ) (w : N → ℝ) :
    (∀ o, trdFit u v w o = 0) ↔
      ∃ α β : ℝ, (∀ i, u i = -α) ∧ (∀ t : Fin T, v t = α + β * ((t : ℕ) : ℝ)) ∧
        ∀ i, w i = -β := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
    have t0 : ∀ i, u i + v ⟨0, by omega⟩ = 0 := fun i => by
      simpa [trdFit] using h (i, ⟨0, by omega⟩)
    have t1 : ∀ i, u i + v ⟨1, by omega⟩ + w i = 0 := fun i => by
      simpa [trdFit] using h (i, ⟨1, by omega⟩)
    refine ⟨-u i₀, -w i₀, fun i => ?_, fun t => ?_, fun i => ?_⟩
    · linarith [t0 i, t0 i₀]
    · have := h (i₀, t)
      simp only [trdFit] at this
      linarith
    · linarith [t0 i, t0 i₀, t1 i, t1 i₀]
  · rintro ⟨α, β, hu, hv, hw⟩ o
    simp only [trdFit, hu, hv, hw]
    ring

/-- Hansen, §18.6, p. 662: `θ` is identified when `D` is not in the span of the nuisance
regressors: two parameter values producing the same regression function have the same `θ`. -/
theorem trd_theta_identified {T : ℕ} {D : N × Fin T → ℝ}
    (hD : ¬∃ u v w, ∀ o, D o = trdFit u v w o) {θ θ' : ℝ} {u u' w w' : N → ℝ}
    {v v' : Fin T → ℝ} (h : ∀ o, θ * D o + trdFit u v w o = θ' * D o + trdFit u' v' w' o) :
    θ = θ' := by
  by_contra hne
  have hne' : θ - θ' ≠ 0 := sub_ne_zero.mpr hne
  refine hD ⟨fun i => (u' i - u i) / (θ - θ'), fun t => (v' t - v t) / (θ - θ'),
    fun i => (w' i - w i) / (θ - θ'), fun o => ?_⟩
  have := h o
  simp only [trdFit] at this ⊢
  field_simp
  linarith

/-- Hansen, §18.6, p. 662: with `T = 2` periods every function on the panel is in the span of the
nuisance regressors, so `θ` is not identified: for any `D`, `θ`, `θ'` and nuisance coefficients
there are nuisance coefficients giving the same regression function with `θ'`. -/
theorem trd_T2_not_identified (D : N × Fin 2 → ℝ) (θ θ' : ℝ) (u w : N → ℝ) (v : Fin 2 → ℝ) :
    ∃ u' v' w', ∀ o, θ * D o + trdFit u v w o = θ' * D o + trdFit u' v' w' o := by
  refine ⟨fun i => (θ - θ') * D (i, 0) + u i + v 0, fun _ => 0,
    fun i => (θ - θ') * (D (i, 1) - D (i, 0)) + w i + v 1 - v 0, ?_⟩
  rintro ⟨i, t⟩
  fin_cases t <;> simp [trdFit] <;> ring

/-- Hansen, §18.6, p. 662: a sufficient rank condition. If some (control) unit `c` is never
treated and some unit `j` has a treatment path that is not affine in `t`, then `D` is not in the
span of the nuisance regressors, so `θ` is identified (`trd_theta_identified`). -/
theorem trd_identified {T : ℕ} (D : N × Fin T → ℝ) (c j : N) (hc : ∀ t, D (c, t) = 0)
    (hj : ¬∃ p q : ℝ, ∀ t : Fin T, D (j, t) = p + q * ((t : ℕ) : ℝ)) :
    ¬∃ u v w, ∀ o, D o = trdFit u v w o := by
  rintro ⟨u, v, w, h⟩
  refine hj ⟨u j - u c, w j - w c, fun t => ?_⟩
  have h1 := h (c, t)
  have h2 := h (j, t)
  simp only [trdFit, hc] at h1 h2
  linarith

/-- Hansen, §18.6, p. 662: identification already with `T = 3`: one control unit and one unit
treated from period `1` on (path `0, 1, 1`). -/
theorem trd_T3_instance :
    ¬∃ u v w, ∀ o, (fun o : Fin 2 × Fin 3 => if o.1 = 1 ∧ 1 ≤ (o.2 : ℕ) then (1 : ℝ) else 0) o =
      trdFit u v w o := by
  refine trd_identified _ 0 1 (fun t => by simp) ?_
  rintro ⟨p, q, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  linarith

/-- Hansen, §18.6, p. 662, with Hansen's `T = 4`: one control unit and one unit treated from
period `2` on (path `0, 0, 1, 1`). -/
theorem trd_T4_instance :
    ¬∃ u v w, ∀ o, (fun o : Fin 2 × Fin 4 => if o.1 = 1 ∧ 2 ≤ (o.2 : ℕ) then (1 : ℝ) else 0) o =
      trdFit u v w o := by
  refine trd_identified _ 0 1 (fun t => by simp) ?_
  rintro ⟨p, q, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  linarith

/-- Hansen, §18.6, p. 662: `T ≥ 4` is not sufficient. A treatment that is affine in `t` for every
unit (here `Dᵢₜ = t·1{i treated}`) lies in the span of the unit trends, so `θ` is not identified,
whatever the number of periods. -/
theorem trd_affine_not_identified {T : ℕ} [DecidableEq N] (j : N) :
    ∃ u v w, ∀ o : N × Fin T, (if o.1 = j then ((o.2 : ℕ) : ℝ) else 0) = trdFit u v w o :=
  ⟨0, 0, fun i => if i = j then 1 else 0, fun o => by
    simp only [trdFit, Pi.zero_apply, zero_add, mul_ite, mul_one, mul_zero]⟩

/-- Hansen, p. 662: a balanced two-way model has `N + T` coefficients and `NT` observations; for
`N, T ≥ 2` it is overidentified (`N + T < NT`) unless `N = T = 2`. -/
theorem trd_overidentified (N T : ℕ) (hN : 2 ≤ N) (hT : 2 ≤ T) :
    N + T ≤ N * T ∧ (N + T = N * T ↔ N = 2 ∧ T = 2) := by
  refine ⟨by nlinarith, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩⟩
  have h1 : (N - 2) * (T - 2) + (N - 2) + (T - 2) = 0 := by
    obtain ⟨a, rfl⟩ : ∃ a, N = a + 2 := ⟨N - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, T = b + 2 := ⟨T - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  omega

/-- Hansen, p. 662, the counts for two units: `2N + T ≤ NT` (Hansen's count of coefficients)
holds iff `T ≥ 4`; with the two exact collinearities the model has `2N + T − 1` free
coefficients (including `θ`), and `2N + T − 1 ≤ NT` iff `T ≥ 3`. -/
theorem trd_count_two (T : ℕ) : (2 * 2 + T ≤ 2 * T ↔ 4 ≤ T) ∧ (2 * 2 + T ≤ 2 * T + 1 ↔ 3 ≤ T) :=
  ⟨by omega, by omega⟩

/-- The design of the unit dummies and the unit-specific trends in a balanced panel. -/
def trdX₁ (N : Type*) [DecidableEq N] (T : ℕ) : Matrix (N × Fin T) (N ⊕ N) ℝ :=
  Matrix.of fun o c => Sum.elim (fun i => if o.1 = i then 1 else 0)
    (fun i => if o.1 = i then ((o.2 : ℕ) : ℝ) else 0) c

/-- Hansen, §18.6, p. 662: estimation by the generalised within transformation. Regressing `Y`
on the unit dummies and unit trends (`X₁`) and on other regressors `X₂` (the treatment, controls
and time dummies, with the redundant ones dropped) gives the same `X₂` coefficients as regressing
the residuals `Ẏ` of `Y` on `X₁` on the residuals `Ẋ₂` of `X₂` on `X₁`. A corollary of the
Frisch–Waugh–Lovell theorem (`Hansen.LeastSquaresAlgebra.theorem_3_5`); instance:
`trd_within_fwl_instance`. -/
theorem trd_within_fwl [Fintype N] [DecidableEq N] {T : ℕ} {k₂ : Type*} [Fintype k₂]
    [DecidableEq k₂] (X₂ : Matrix (N × Fin T) k₂ ℝ)
    (hX : ((fromCols (trdX₁ N T) X₂)ᵀ * fromCols (trdX₁ N T) X₂).det ≠ 0) (y : N × Fin T → ℝ) :
    (fun j => Hayashi.FiniteSampleOLS.olsCoef (fromCols (trdX₁ N T) X₂) y (Sum.inr j)) =
      Hayashi.FiniteSampleOLS.olsCoef (Econometrics.MatrixAlgebra.annMat (trdX₁ N T) * X₂)
        (Hayashi.FiniteSampleOLS.olsResid (trdX₁ N T) y) :=
  (Hansen.LeastSquaresAlgebra.theorem_3_5 (trdX₁ N T) X₂ hX y).2.2.1

/-- Non-vacuity of `trd_within_fwl`: one unit, three periods, `X₂ = t²`; the design
`(1, t, t²)` on `t = 0, 1, 2` has full column rank. -/
theorem trd_within_fwl_instance :
    ((fromCols (trdX₁ Unit 3) (Matrix.of fun o _ => (((o.2 : ℕ) : ℝ)) ^ 2 :
      Matrix (Unit × Fin 3) Unit ℝ))ᵀ *
      fromCols (trdX₁ Unit 3) (Matrix.of fun o _ => (((o.2 : ℕ) : ℝ)) ^ 2)).det ≠ 0 := by
  rw [Hayashi.FiniteSampleOLS.alg_gram_det_ne_zero_iff]
  intro d hd
  have e0 := congrFun hd ((), 0)
  have e1 := congrFun hd ((), 1)
  have e2 := congrFun hd ((), 2)
  simp [mulVec, dotProduct, trdX₁, Fintype.sum_sum_type] at e0 e1 e2
  norm_num at e2
  funext c
  rcases c with (⟨⟩ | ⟨⟩) | ⟨⟩
  · simpa using e0
  · simp only [Pi.zero_apply]
    linarith
  · simp only [Pi.zero_apply]
    linarith

end Hansen.DifferenceInDifferences

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Inference: the Moulton factor and clustering with few treated units (Hansen §18.9)

Hansen, *Econometrics* (2022), §18.9, pp. 665–666.

* The Moulton factor `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` (`inf_moulton`) is Hansen's (4.53)
  (`Hansen.LeastSquaresRegression.eq_4_53`); it needs the regressors to be constant within
  clusters. §18.9 restates it without that hypothesis, and then it is false
  (`inf_moulton_printed_false`: one cluster of two observations with `X = (1, −1)'`, where the
  variance is `σ²(1 − ρ)/2`, not `σ²(1 + ρ)/2`; `docs/corrections.md`, item 2).
* Arellano's cluster-robust `Ω̂ = Σ_g X_g'ê_gê_g'X_g` ((4.54)) has rank at most the number of
  clusters `G`, so it is singular when there are more coefficients than clusters
  (`inf_rank_le`, `inf_det_eq_zero_of_card_lt`).
* If a regressor is nonzero only within one cluster (a dummy for the single treated unit, or a
  unit-specific trend when clustering by unit), the normal equations make its row of `Ω̂` zero:
  `Ω̂` and the cluster-robust `V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` are singular (`inf_cluster_singular`).
* With a single treated cluster, in the regression on the treated-cluster dummy and a constant,
  the cluster-robust standard error of the sub-group mean `β̂₁ + β̂₂` is algebraically zero
  (`inf_single_cluster`), the clustered analogue of Hansen's sparse-dummy result of §4.16
  (`Hansen.LeastSquaresRegression.sparse_dummy`).
-/

namespace Hansen.DifferenceInDifferences

open Matrix Hayashi.FiniteSampleOLS Hansen.LeastSquaresRegression

variable {n k G : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Hansen, §18.9, p. 665: the Moulton (1990) variance `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` with
equal cluster sizes `N`, error variance `σ²`, within-cluster correlation `ρ`, and regressors
constant within clusters, `Xᵢ = x_{cl(i)}`; the exact variance `V_β̂ = (X'X)⁻¹X'DX(X'X)⁻¹` is
(4.52) (`Hansen.LeastSquaresRegression.eq_4_52`). A corollary of (4.53),
`Hansen.LeastSquaresRegression.eq_4_53`. -/
theorem inf_moulton [DecidableEq n] (cl : n → G) (x : G → k → ℝ) {N : ℕ}
    (hN : ∀ g, Fintype.card {i // cl i = g} = N) (σ2 ρ : ℝ)
    (hX : ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
      (Matrix.of fun i => x (cl i))).det ≠ 0) :
    ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
          (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
          (Matrix.of fun i => x (cl i))) *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ :=
  (eq_4_53 cl x hN σ2 ρ hX).2

/-- **The Moulton formula as restated in §18.9 is false** (Hansen, p. 665; `docs/corrections.md`,
item 2). §18.9 drops the hypothesis of (4.53) that the regressors are constant within clusters.
One cluster of `N = 2` observations, `σ² = 1`, `ρ = 1/2`, and the regressor `X = (1, −1)'`: the
exact variance `(X'X)⁻¹X'DX(X'X)⁻¹ = 1/4` differs from the printed
`(X'X)⁻¹σ²(1 + ρ(N − 1)) = 3/4`. -/
theorem inf_moulton_printed_false :
    let X : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ => if i = 0 then 1 else -1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 1 / 2
    (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ ≠ ((1 : ℝ) * (1 + 1 / 2 * ((2 : ℝ) - 1))) •
      (Xᵀ * X)⁻¹ := by
  intro X D h
  have hA : Xᵀ * X = Matrix.of fun _ _ => 2 := by
    ext a b
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : (Xᵀ * X).det ≠ 0 := by
    rw [hA]
    simp
  have hU := isUnit_iff_ne_zero.mpr hdet
  have h2 : Xᵀ * D * X = ((1 : ℝ) * (1 + 1 / 2 * ((2 : ℝ) - 1))) • (Xᵀ * X) := by
    have hdU : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hdet
    have e : Xᵀ * D * X = (Xᵀ * X) * ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) * (Xᵀ * X) := by
      rw [Matrix.mul_assoc ((Xᵀ * X)⁻¹), Matrix.mul_nonsing_inv_cancel_left _ _ hdU,
        Matrix.nonsing_inv_mul_cancel_right _ _ hdU]
    rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_nonsing_inv _ hU, Matrix.one_mul] at e
    exact e
  have := congrFun (congrFun h2 ()) ()
  simp [X, D, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- Arellano's cluster-robust `Ω̂ = Σ_g X_g'r_gr_g'X_g` ((4.54), with residual vector `r`). -/
noncomputable def infOmega (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) : Matrix k k ℝ :=
  ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl r g) (clVec cl r g) * clRows cl X g

omit [Fintype k] [DecidableEq k] in
/-- `Ω̂ = Σ_g s_gs_g'` with cluster scores `s_g = Σ_{i ∈ g} rᵢXᵢ` ((4.54), third form). -/
theorem inf_omega_eq (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    infOmega cl X r = ∑ g, vecMulVec (∑ i : {i // cl i = g}, r i • X i)
      (∑ i : {i // cl i = g}, r i • X i) := by
  rw [infOmega, (eq_4_54 cl X r).1, (eq_4_54 cl X r).2]

omit [DecidableEq k] in
/-- Hansen, §18.9, p. 666: `Ω̂` has rank at most the number of clusters `G`. -/
theorem inf_rank_le (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    (infOmega cl X r).rank ≤ Fintype.card G := by
  set V : Matrix k G ℝ := Matrix.of fun a g => (∑ i : {i // cl i = g}, r i • X i) a
  have hV : infOmega cl X r = V * Vᵀ := by
    rw [inf_omega_eq]
    ext a b
    simp [V, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]
  rw [hV]
  exact (rank_mul_le_left V Vᵀ).trans (rank_le_card_width V)

/-- Hansen, §18.9, p. 666: with more coefficients than clusters, `Ω̂` is singular ("if you are
estimating more than 51 coefficients the sample covariance matrix estimator will not be full
rank"). -/
theorem inf_det_eq_zero_of_card_lt (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ)
    (h : Fintype.card G < Fintype.card k) : (infOmega cl X r).det = 0 := by
  by_contra hne
  have := rank_of_isUnit _ (isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
  have := inf_rank_le cl X r
  omega

omit [Fintype G] in
/-- The cluster score of a regressor nonzero only in cluster `g₀` vanishes for the OLS residuals:
`Σ_{i ∈ g} êᵢXᵢⱼ = 0` for every cluster `g` (by the normal equation `X'ê = 0` for `g = g₀`). -/
theorem inf_score_zero (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (g₀ : G) (j : k) (hj : ∀ i, cl i ≠ g₀ → X i j = 0) (g : G) :
    (∑ i : {i // cl i = g}, olsResid X y i • X i) j = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hg : g = g₀
  · subst hg
    have hne := (eq_1_2_3 X hX y).2
    have hj' := congrFun hne j
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj'
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => cl i = g)
      (fun i => X i j * olsResid X y i)] at hj'
    have hz : ∑ i : {i // ¬ cl i = g}, X i.1 j * olsResid X y i.1 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hj i.1 i.2, zero_mul]
    rw [hz, add_zero] at hj'
    rw [← hj']
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact Finset.sum_eq_zero fun i _ => by rw [hj i.1 (fun h => hg (i.2.symm.trans h)), mul_zero]

/-- Hansen, §18.9, p. 666 (and the unit-specific trends of §18.6, p. 662): if a regressor `Xⱼ` is
nonzero only in one cluster `g₀`, then for the OLS residuals the row `j` of the cluster-robust
`Ω̂` is zero, so `Ω̂` and `V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` are singular, and every quadratic form
`u'Ω̂u` with `Xu ∝ Xⱼ` vanishes. -/
theorem inf_cluster_singular (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (g₀ : G) (j : k) (hj : ∀ i, cl i ≠ g₀ → X i j = 0) (a : ℝ) :
    (∀ b, infOmega cl X (olsResid X y) j b = 0) ∧ (infOmega cl X (olsResid X y)).det = 0 ∧
      (a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)).det = 0 ∧
      ∀ (u : k → ℝ) (κ : ℝ), X *ᵥ u = κ • (fun i => X i j) →
        u ⬝ᵥ (infOmega cl X (olsResid X y) *ᵥ u) = 0 := by
  have hs := inf_score_zero cl X hX y g₀ j hj
  have hrow : ∀ b, infOmega cl X (olsResid X y) j b = 0 := fun b => by
    rw [inf_omega_eq]
    simp [Matrix.sum_apply, vecMulVec_apply, hs]
  have hdet : (infOmega cl X (olsResid X y)).det = 0 := det_eq_zero_of_row_eq_zero j hrow
  refine ⟨hrow, hdet, by rw [det_smul, det_mul, det_mul, hdet]; ring, fun u κ hu => ?_⟩
  rw [inf_omega_eq]
  have hXi : ∀ i, X i ⬝ᵥ u = κ * X i j := fun i => by
    have := congrFun hu i
    simpa [mulVec] using this
  have hsu : ∀ g, (∑ i : {i // cl i = g}, olsResid X y i • X i) ⬝ᵥ u = 0 := fun g => by
    have h0 := hs g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [sum_dotProduct]
    simp_rw [smul_dotProduct, smul_eq_mul, hXi]
    calc ∑ i : {i // cl i = g}, olsResid X y i * (κ * X i j)
        = κ * ∑ i : {i // cl i = g}, olsResid X y i * X i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have key : ∀ g, u ⬝ᵥ (vecMulVec (∑ i : {i // cl i = g}, olsResid X y i • X i)
      (∑ i : {i // cl i = g}, olsResid X y i • X i) *ᵥ u) = 0 := fun g => by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, hsu g, smul_zero]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_eq_zero fun g _ => key g

/-- Hansen, §18.9, p. 666, a single treated cluster: in the regression on a dummy for the treated
cluster `g₀` and a constant, `Yᵢ = β₁1{cl(i) = g₀} + β₂ + eᵢ`, the cluster-robust variance
`V̂ = a(X'X)⁻¹Ω̂(X'X)⁻¹` (any adjustment `a`) is singular and its estimate for the sub-group
mean `β̂₁ + β̂₂` of the treated cluster is algebraically zero. -/
theorem inf_single_cluster (cl : n → G) (g₀ : G) (hin : ∃ i, cl i = g₀)
    (hout : ∃ i, cl i ≠ g₀) (y : n → ℝ) (a : ℝ) :
    let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![if cl i = g₀ then 1 else 0, 1]
    ![1, 1] ⬝ᵥ ((a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)) *ᵥ ![1, 1]) = 0 ∧
      (a • ((Xᵀ * X)⁻¹ * infOmega cl X (olsResid X y) * (Xᵀ * X)⁻¹)).det = 0 := by
  intro X
  classical
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [alg_gram_det_ne_zero_iff]
    intro d hd
    obtain ⟨i₀, hi₀⟩ := hin
    obtain ⟨i₁, hi₁⟩ := hout
    have e0 := congrFun hd i₀
    have e1 := congrFun hd i₁
    simp [X, mulVec, dotProduct, Fin.sum_univ_two, hi₀, hi₁] at e0 e1
    funext c
    fin_cases c
    · simp only [Fin.zero_eta, Pi.zero_apply]
      linarith
    · simpa using e1
  have hj : ∀ i, cl i ≠ g₀ → X i 0 = 0 := fun i hi => by simp [X, hi]
  obtain ⟨-, -, hV, hq⟩ := inf_cluster_singular cl X hX y g₀ 0 hj a
  refine ⟨?_, hV⟩
  set n₀ : ℝ := ((Finset.univ.filter fun i => cl i = g₀).card : ℝ)
  have hn₀ : n₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hin
    have : 0 < (Finset.univ.filter fun i => cl i = g₀).card :=
      Finset.card_pos.mpr ⟨i₀, by simp [hi₀]⟩
    simp only [n₀]
    positivity
  set u₀ : Fin 2 → ℝ := ![1 / n₀, 0]
  have hXu : X *ᵥ u₀ = (1 / n₀) • fun i => X i 0 := by
    funext i
    simp [X, u₀, mulVec, dotProduct, Fin.sum_univ_two]
  have hGu : (Xᵀ * X) *ᵥ u₀ = ![1, 1] := by
    rw [← mulVec_mulVec, hXu]
    funext c
    have hn₀' : ((Finset.univ.filter fun i => cl i = g₀).card : ℝ) ≠ 0 := hn₀
    fin_cases c <;>
      simp [X, mulVec, dotProduct, mul_ite, ← Finset.sum_filter, n₀, Finset.filter_filter, hn₀']
  have hinv : (Xᵀ * X)⁻¹ *ᵥ ![1, 1] = u₀ := by
    rw [← hGu, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  have hsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, hinv, dotProduct_mulVec,
    ← mulVec_transpose, hsym, hinv, hq u₀ (1 / n₀) hXu, smul_zero]

end Hansen.DifferenceInDifferences

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Hansen.DifferenceInDifferences.bscCellMean
#print axioms Hansen.DifferenceInDifferences.bsc_sum_dev_cell
#print axioms Hansen.DifferenceInDifferences.bsc_ols_of_cellMeans
#print axioms Hansen.DifferenceInDifferences.bscDummy
#print axioms Hansen.DifferenceInDifferences.bsc_dummy_false
#print axioms Hansen.DifferenceInDifferences.bsc_dummy_true
#print axioms Hansen.DifferenceInDifferences.bscRow
#print axioms Hansen.DifferenceInDifferences.bsc_design_det
#print axioms Hansen.DifferenceInDifferences.eq_18_1
#print axioms Hansen.DifferenceInDifferences.bsc_table_656
#print axioms Hansen.DifferenceInDifferences.bsc_table_18_1
#print axioms Hansen.DifferenceInDifferences.twoResid
#print axioms Hansen.DifferenceInDifferences.twoSSR
#print axioms Hansen.DifferenceInDifferences.twoIsLS
#print axioms Hansen.DifferenceInDifferences.twoNormal
#print axioms Hansen.DifferenceInDifferences.two_sum_fiber
#print axioms Hansen.DifferenceInDifferences.two_foc
#print axioms Hansen.DifferenceInDifferences.two_isLS_iff
#print axioms Hansen.DifferenceInDifferences.two_theta_eq
#print axioms Hansen.DifferenceInDifferences.two_resid_unique
#print axioms Hansen.DifferenceInDifferences.twoTreat
#print axioms Hansen.DifferenceInDifferences.twoDt
#print axioms Hansen.DifferenceInDifferences.twoAlpha
#print axioms Hansen.DifferenceInDifferences.twoGamma
#print axioms Hansen.DifferenceInDifferences.two_Dt_span
#print axioms Hansen.DifferenceInDifferences.two_Dt_indiv
#print axioms Hansen.DifferenceInDifferences.two_Dt_time
#print axioms Hansen.DifferenceInDifferences.two_fiber_fst
#print axioms Hansen.DifferenceInDifferences.two_fiber_snd
#print axioms Hansen.DifferenceInDifferences.two_fiber_state
#print axioms Hansen.DifferenceInDifferences.two_orth_individual
#print axioms Hansen.DifferenceInDifferences.eq_18_3
#print axioms Hansen.DifferenceInDifferences.two_eq_18_3_instance
#print axioms Hansen.DifferenceInDifferences.two_ols_isLS
#print axioms Hansen.DifferenceInDifferences.two_eq_18_1_eq_18_3
#print axioms Hansen.DifferenceInDifferences.twoUbInd
#print axioms Hansen.DifferenceInDifferences.twoUbSt
#print axioms Hansen.DifferenceInDifferences.twoUbTm
#print axioms Hansen.DifferenceInDifferences.twoUbD
#print axioms Hansen.DifferenceInDifferences.twoUbY
#print axioms Hansen.DifferenceInDifferences.twoUbR
#print axioms Hansen.DifferenceInDifferences.two_unbalanced
#print axioms Hansen.DifferenceInDifferences.two_orth_individual_printed_false
#print axioms Hansen.DifferenceInDifferences.mltComb
#print axioms Hansen.DifferenceInDifferences.mlt_comb_eval
#print axioms Hansen.DifferenceInDifferences.mlt_treated_dependent
#print axioms Hansen.DifferenceInDifferences.mlt_treated_independent
#print axioms Hansen.DifferenceInDifferences.mlt_control_dependent
#print axioms Hansen.DifferenceInDifferences.mlt_control_independent
#print axioms Hansen.DifferenceInDifferences.mlt_card_erase
#print axioms Hansen.DifferenceInDifferences.idnWt
#print axioms Hansen.DifferenceInDifferences.didW
#print axioms Hansen.DifferenceInDifferences.idn_dev_eq
#print axioms Hansen.DifferenceInDifferences.idn_sum_wt
#print axioms Hansen.DifferenceInDifferences.idn_didW_eq
#print axioms Hansen.DifferenceInDifferences.idn_int_comb
#print axioms Hansen.DifferenceInDifferences.idn_memLp
#print axioms Hansen.DifferenceInDifferences.idn_cov_zero
#print axioms Hansen.DifferenceInDifferences.idn_model_within
#print axioms Hansen.DifferenceInDifferences.idnZ
#print axioms Hansen.DifferenceInDifferences.idnQt
#print axioms Hansen.DifferenceInDifferences.idnQ
#print axioms Hansen.DifferenceInDifferences.idnC
#print axioms Hansen.DifferenceInDifferences.idnProjCoef
#print axioms Hansen.DifferenceInDifferences.idnGamma
#print axioms Hansen.DifferenceInDifferences.idn_projCoef_unique
#print axioms Hansen.DifferenceInDifferences.idn_Q_posDef
#print axioms Hansen.DifferenceInDifferences.idn_Z_memLp
#print axioms Hansen.DifferenceInDifferences.idn_C_decomp
#print axioms Hansen.DifferenceInDifferences.theorem_18_1
#print axioms Hansen.DifferenceInDifferences.idnCxP
#print axioms Hansen.DifferenceInDifferences.idnCxW
#print axioms Hansen.DifferenceInDifferences.idnCxD
#print axioms Hansen.DifferenceInDifferences.idnCxX
#print axioms Hansen.DifferenceInDifferences.idnCxE
#print axioms Hansen.DifferenceInDifferences.idnCxY
#print axioms Hansen.DifferenceInDifferences.idn_cx_int
#print axioms Hansen.DifferenceInDifferences.idn_cx_DW
#print axioms Hansen.DifferenceInDifferences.idn_cx_XW
#print axioms Hansen.DifferenceInDifferences.idn_cx_EW
#print axioms Hansen.DifferenceInDifferences.idn_cx_Qt
#print axioms Hansen.DifferenceInDifferences.theorem_18_1_printed_false
#print axioms Hansen.DifferenceInDifferences.idn_theorem_18_1_instance
#print axioms Hansen.DifferenceInDifferences.trdFit
#print axioms Hansen.DifferenceInDifferences.trd_kernel
#print axioms Hansen.DifferenceInDifferences.trd_theta_identified
#print axioms Hansen.DifferenceInDifferences.trd_T2_not_identified
#print axioms Hansen.DifferenceInDifferences.trd_identified
#print axioms Hansen.DifferenceInDifferences.trd_T3_instance
#print axioms Hansen.DifferenceInDifferences.trd_T4_instance
#print axioms Hansen.DifferenceInDifferences.trd_affine_not_identified
#print axioms Hansen.DifferenceInDifferences.trd_overidentified
#print axioms Hansen.DifferenceInDifferences.trd_count_two
#print axioms Hansen.DifferenceInDifferences.trdX₁
#print axioms Hansen.DifferenceInDifferences.trd_within_fwl
#print axioms Hansen.DifferenceInDifferences.trd_within_fwl_instance
#print axioms Hansen.DifferenceInDifferences.inf_moulton
#print axioms Hansen.DifferenceInDifferences.inf_moulton_printed_false
#print axioms Hansen.DifferenceInDifferences.infOmega
#print axioms Hansen.DifferenceInDifferences.inf_omega_eq
#print axioms Hansen.DifferenceInDifferences.inf_rank_le
#print axioms Hansen.DifferenceInDifferences.inf_det_eq_zero_of_card_lt
#print axioms Hansen.DifferenceInDifferences.inf_score_zero
#print axioms Hansen.DifferenceInDifferences.inf_cluster_singular
#print axioms Hansen.DifferenceInDifferences.inf_single_cluster
#print axioms Hansen.DifferenceInDifferences.exercise_18_1_a
#print axioms Hansen.DifferenceInDifferences.exercise_18_1_b
#print axioms Hansen.DifferenceInDifferences.exercise_18_1_c
#print axioms Hansen.DifferenceInDifferences.exCell
#print axioms Hansen.DifferenceInDifferences.exRow
#print axioms Hansen.DifferenceInDifferences.ex_design_det
#print axioms Hansen.DifferenceInDifferences.ex_cellMean_nj
#print axioms Hansen.DifferenceInDifferences.exercise_18_2_a
#print axioms Hansen.DifferenceInDifferences.exercise_18_2_b
#print axioms Hansen.DifferenceInDifferences.exercise_18_2_c
#print axioms Hansen.DifferenceInDifferences.ex_cellMean_add
#print axioms Hansen.DifferenceInDifferences.exercise_18_2_d
#print axioms Hansen.DifferenceInDifferences.ex_tw_row
#print axioms Hansen.DifferenceInDifferences.ex_tw_col
#print axioms Hansen.DifferenceInDifferences.ex_tw_orth
#print axioms Hansen.DifferenceInDifferences.exercise_18_3
#print axioms Hansen.DifferenceInDifferences.exercise_18_4_treated
#print axioms Hansen.DifferenceInDifferences.exercise_18_4_control
#print axioms Hansen.DifferenceInDifferences.exercise_18_5_a
#print axioms Hansen.DifferenceInDifferences.exercise_18_5_bc
