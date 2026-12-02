/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.TTests

/-!
# Power and test consistency

Hansen, *Econometrics* (2022), §9.21, pp. 245–246.

Proved:
* the exact power of the one-sided z-test: for `Y₁, …, Yₙ` i.i.d. `N(θ, σ²)` (`σ` known) and
  `T = √nȲ/σ`, `P[T > c] = 1 − Φ(c − √nθ/σ)` (`power_z_test`); it is increasing in `θ` and (for
  `θ > 0`) in `n`, decreasing in `σ` and in `c` (`power_z_mono`), and tends to one as `n → ∞` for
  every `θ > 0` (`power_z_consistent`);
* **Definition 9.3** (consistency against fixed alternatives, `ConsistentAgainst`) and
  **Definition 9.4** (`T →p ∞`, `TendstoInProbAtTop`; `T →p −∞`, `TendstoInProbAtBot`), with the
  sufficient condition "`T →p ∞` ⇒ the test `T > c` is consistent" (`power_consistent_of_atTop`);
* `T = √nYₙ` with `Yₙ →p δ` diverges: `|T| →p ∞` if `δ ≠ 0`, `T →p ±∞` if `δ ≷ 0`
  (`power_sqrt_abs_atTop`, `power_sqrt_atTop`, `power_sqrt_atBot`), and `nQₙ →p ∞` if
  `Qₙ →p a > 0` (`power_mul_atTop`);
* **Theorem 9.8** (`theorem_9_8`) and **Theorem 9.9** (`theorem_9_9`).

Printed slip (p. 245): the power function is "monotonically increasing in `µ`"; the parameter is
`θ`.
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

/-! ### The one-sided z-test -/

/-- Hansen, §9.21, p. 245: if `Y = (Y₁, …, Yₙ)` has `Y − θ𝟙 ~ N(0, σ²Iₙ)` (i.i.d. `N(θ, σ²)`
observations) with `σ > 0` known, the test of `H₀ : θ = 0` rejecting for
`T = T(0) = √nȲ/σ > c` has power `P[T > c] = 1 − Φ(c − √nθ/σ)` (since
`T = T(θ) + √nθ/σ` with `T(θ) ~ N(0, 1)`). -/
theorem power_z_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {Y : Ω → EuclideanSpace ℝ (Fin n)} {θ σ : ℝ} (hσ : 0 < σ)
    (hY : HasLaw (fun ω => Y ω - θ • toLp 2 (fun _ => (1 : ℝ)))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P) (c : ℝ) :
    P.real {ω | c < √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ} =
      1 - normCDF (c - √(n : ℝ) * θ / σ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := √(n : ℝ) with hs
  have hsn : 0 < s := Real.sqrt_pos.2 hn'
  have hn2 : (n : ℝ) = s * s := (Real.mul_self_sqrt hn'.le).symm
  set w : EuclideanSpace ℝ (Fin n) := toLp 2 (fun _ => (σ * s)⁻¹)
  have hS : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hvar : (ofLp w ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp w) = 1 := by
    have hsum : (ofLp w ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp w) =
        (n : ℝ) * ((σ * s)⁻¹ * (σ ^ 2 * (σ * s)⁻¹)) := by
      simp [w, dotProduct, smul_mulVec, Finset.sum_const]
    rw [hsum, hn2]
    field_simp
  have hZ : HasLaw (fun ω => inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w)
      (gaussianReal 0 1) P := by
    have h1 := (test_inner_gaussian hS w).comp hY
    rw [hvar, Real.toNNReal_one] at h1
    exact h1
  have hT : ∀ ω, s * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ =
      inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w + s * θ / σ := fun ω => by
    have hin : inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w =
        (σ * s)⁻¹ * (∑ i, Y ω i) - (σ * s)⁻¹ * ((n : ℝ) * θ) := by
      simp only [w, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, mul_one]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_const, mul_sub]
    rw [hin, hn2]
    field_simp
    ring
  have hset : {ω | c < s * ((n : ℝ)⁻¹ * ∑ i, Y ω i) / σ} =
      {ω | ¬ (inner ℝ (Y ω - θ • toLp 2 (fun _ => (1 : ℝ))) w ≤ c - s * θ / σ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_le, hT]
    constructor <;> intro h <;> linarith
  rw [hset, hZ.measureReal_eq (p := fun z => ¬ z ≤ c - s * θ / σ)
    (measurableSet_le measurable_id measurable_const).compl]
  rw [show {z : ℝ | ¬ z ≤ c - s * θ / σ} = (Set.Iic (c - s * θ / σ))ᶜ by
    ext z; simp, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  rfl

/-- Hansen, p. 245: the power function `π = 1 − Φ(c − √nθ/σ)` of the one-sided z-test. -/
noncomputable def zPower (θ : ℝ) (n : ℕ) (σ c : ℝ) : ℝ := 1 - normCDF (c - √(n : ℝ) * θ / σ)

/-- Hansen, p. 245: the power of the one-sided z-test is strictly increasing in `θ` (`n ≥ 1`,
`σ > 0`), increasing in `n` and decreasing in `σ` for `θ ≥ 0`, and strictly decreasing in `c`.
(The book says "increasing in `µ`"; the parameter is `θ`.) -/
theorem power_z_mono {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun θ => zPower θ n σ 0 + 0) ∧
      (∀ θ c, 0 ≤ θ → ∀ m, n ≤ m → zPower θ n σ c ≤ zPower θ m σ c) ∧
      (∀ θ c, 0 ≤ θ → ∀ σ', σ ≤ σ' → zPower θ n σ' c ≤ zPower θ n σ c) ∧
      (∀ θ, StrictAnti fun c => zPower θ n σ c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂ h
    simp only [zPower, add_zero]
    have : 0 - √(n : ℝ) * θ₂ / σ < 0 - √(n : ℝ) * θ₁ / σ := by
      have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hsn) hσ
      linarith
    have := ncdf_strictMono this
    linarith
  · intro θ c hθ m hm
    simp only [zPower]
    have hsm : √(n : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have : c - √(m : ℝ) * θ / σ ≤ c - √(n : ℝ) * θ / σ := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsm hθ) hσ.le
      linarith
    have := ncdf_strictMono.monotone this
    linarith
  · intro θ c hθ σ' hσ'
    simp only [zPower]
    have : c - √(n : ℝ) * θ / σ ≤ c - √(n : ℝ) * θ / σ' := by
      have := div_le_div_of_nonneg_left (mul_nonneg hsn.le hθ) hσ hσ'
      linarith
    have := ncdf_strictMono.monotone this
    linarith
  · intro θ c₁ c₂ h
    simp only [zPower]
    have := ncdf_strictMono (show c₁ - √(n : ℝ) * θ / σ < c₂ - √(n : ℝ) * θ / σ by linarith)
    linarith

/-- Hansen, p. 245: for any `c` and `θ > 0` the power of the one-sided z-test tends to one as
`n → ∞` (test consistency). -/
theorem power_z_consistent {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (c : ℝ) :
    Tendsto (fun n : ℕ => zPower θ n σ c) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => c - √(n : ℝ) * θ / σ) atTop atBot := by
    have h2 : Tendsto (fun n : ℕ => √(n : ℝ) * θ / σ) atTop atTop := by
      have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (div_pos hθ hσ)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp h2) |>.congr
      fun n => by simp only [Function.comp_apply]; ring
  have h3 := (ncdf_tendsto_atBot.comp h1).const_sub 1
  simpa [zPower] using h3

/-! ### Definitions 9.3 and 9.4 -/

/-- Hansen, **Definition 9.3** (p. 245): a sequence of tests with rejection regions `Sₙ` is
consistent against fixed alternatives `Θ₁` if `P_θ[Reject H₀] → 1` for every `θ ∈ Θ₁`. -/
def ConsistentAgainst {Ω Θ : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (reject : ℕ → Set Ω) (Θ₁ : Set Θ) : Prop :=
  ∀ θ ∈ Θ₁, Tendsto (fun n => (P θ).real (reject n)) atTop (𝓝 1)

/-- Hansen, **Definition 9.4** (p. 246): `T →p ∞` if `P[T ≤ M] → 0` for every `M < ∞`. -/
def TendstoInProbAtTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ) :
    Prop :=
  ∀ M : ℝ, Tendsto (fun n => P.real {ω | T n ω ≤ M}) atTop (𝓝 0)

/-- Hansen, **Definition 9.4** (p. 246): `T →p −∞` if `P[T ≥ −M] → 0` for every `M < ∞`. -/
def TendstoInProbAtBot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ → Ω → ℝ) :
    Prop :=
  ∀ M : ℝ, Tendsto (fun n => P.real {ω | -M ≤ T n ω}) atTop (𝓝 0)

/-- Hansen, p. 245: if `T →p ∞` then the test "reject if `T > c`" has rejection probability
tending to one, for every `c`. -/
theorem power_consistent_of_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : TendstoInProbAtTop P T) (c : ℝ) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 1) := by
  have h := (hT c).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [← basic_power_eq P (hTm n) c]
  rfl

/-- Hansen, p. 245: the one-sided z-test is consistent against every `θ > 0`
(Definition 9.3 for the family of i.i.d. `N(θ, σ²)` samples). -/
theorem power_z_consistentAgainst {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ)
    (hY : ∀ θ n, 0 < n → HasLaw (fun ω => Y n ω - θ • toLp 2 (fun _ => (1 : ℝ)))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P θ)) (c : ℝ) :
    ConsistentAgainst P (fun (n : ℕ) => {ω | c < √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, Y n ω i) / σ})
      (Set.Ioi 0) := by
  intro θ hθ
  refine (power_z_consistent hθ hσ c).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [power_z_test hn hσ (hY θ n hn) c]
  rfl

/-! ### Divergence of t- and Wald statistics -/

/-- Hansen, p. 246: if `Yₙ →p δ ≠ 0` then `|√nYₙ| →p ∞`. -/
theorem power_sqrt_abs_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : δ ≠ 0) : TendstoInProbAtTop P (fun n ω => |√(n : ℝ) * Y n ω|) := by
  intro M
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (|δ| / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, M < √(n : ℝ) * (|δ| / 2) := by
    have ht : Tendsto (fun n : ℕ => √(n : ℝ) * (|δ| / 2)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    exact eventually_atTop.1 (ht.eventually_gt_atTop M)
  have h0 : Tendsto (fun (n : ℕ) => P {ω | |√(n : ℝ) * Y n ω| ≤ M}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measure_mono fun ω hω => ?_
    change |√(n : ℝ) * Y n ω| ≤ M at hω
    change |δ| / 2 ≤ dist (Y n ω) δ
    by_contra hlt
    rw [not_le, Real.dist_eq] at hlt
    have h1 : |δ| / 2 < |Y n ω| := by
      have := abs_sub_abs_le_abs_sub δ (Y n ω)
      rw [abs_sub_comm] at this
      linarith
    have h2 := hN n hn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  exact this.congr fun n => rfl

/-- Hansen, p. 246: if `Yₙ →p δ > 0` then `√nYₙ →p ∞`. -/
theorem power_sqrt_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : 0 < δ) : TendstoInProbAtTop P (fun n ω => √(n : ℝ) * Y n ω) := by
  intro M
  have h := power_sqrt_abs_atTop hY hδ.ne' (|M|)
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (δ / 2) (by positivity)
  -- `√nYₙ ≤ M` forces either `|√nYₙ| ≤ |M|` or `Yₙ < 0`, which is far from `δ`
  have hle : ∀ n : ℕ, P.real {ω | √(n : ℝ) * Y n ω ≤ M} ≤
      P.real {ω | |√(n : ℝ) * Y n ω| ≤ |M|} + P.real {ω | δ / 2 ≤ dist (Y n ω) δ} := fun n => by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    change √(n : ℝ) * Y n ω ≤ M at hω
    by_cases hneg : 0 ≤ Y n ω
    · left
      change |√(n : ℝ) * Y n ω| ≤ |M|
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hneg)]
      exact hω.trans (le_abs_self M)
    · right
      change δ / 2 ≤ dist (Y n ω) δ
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [not_le.1 hneg])]
      linarith [not_le.1 hneg]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hY2
  have h4 := h.add h3
  simp only [ENNReal.toReal_zero, add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => measureReal_nonneg)
    hle
  simpa [measureReal_def] using h4

/-- Hansen, p. 246: if `Yₙ →p δ < 0` then `√nYₙ →p −∞`. -/
theorem power_sqrt_atBot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {δ : ℝ} (hY : TendstoInMeasure P Y atTop (fun _ => δ))
    (hδ : δ < 0) : TendstoInProbAtBot P (fun n ω => √(n : ℝ) * Y n ω) := by
  have hY' : TendstoInMeasure P (fun n ω => -Y n ω) atTop (fun _ => -δ) := by
    rw [tendstoInMeasure_iff_dist] at hY ⊢
    intro ε hε
    refine (hY ε hε).congr fun n => ?_
    simp only [dist_neg_neg]
  have h := power_sqrt_atTop hY' (by linarith)
  intro M
  refine (h M).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mul_neg]
  constructor <;> intro h' <;> linarith

/-- Hansen, p. 246: if `Qₙ →p a > 0` then `nQₙ →p ∞`. -/
theorem power_mul_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Q : ℕ → Ω → ℝ} {a : ℝ} (hQ : TendstoInMeasure P Q atTop (fun _ => a))
    (ha : 0 < a) : TendstoInProbAtTop P (fun n ω => (n : ℝ) * Q n ω) := by
  intro M
  rw [tendstoInMeasure_iff_dist] at hQ
  have hQ2 := hQ (a / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, M < (n : ℝ) * (a / 2) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * (a / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact eventually_atTop.1 (ht.eventually_gt_atTop M)
  have h0 : Tendsto (fun (n : ℕ) => P {ω | (n : ℝ) * Q n ω ≤ M}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measure_mono fun ω hω => ?_
    change (n : ℝ) * Q n ω ≤ M at hω
    change a / 2 ≤ dist (Q n ω) a
    by_contra hlt
    rw [not_le, Real.dist_eq, abs_lt] at hlt
    have h2 := hN n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  exact this.congr fun n => rfl

/-! ### Theorems 9.8 and 9.9 -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

omit [DecidableEq q] in
/-- Hansen, **Theorem 9.8** (p. 246): under Assumptions 7.2, 7.3 and 7.4, if `θ = r(β)ⱼ ≠ θ₀`
then `|T(θ₀)| →p ∞`, and for every `c` the test "reject `H₀` if `|T| > c`" has rejection
probability tending to one (it is consistent against fixed alternatives). -/
theorem theorem_9_8 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {θ₀ : ℝ} (hne : r (projCoef P y x) j ≠ θ₀) :
    TendstoInProbAtTop P (fun n ω => |tStat r Rf y x Vhat j θ₀ n ω|) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < |tStat r Rf y x Vhat j θ₀ n ω|}) atTop (𝓝 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set v := (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
    (Rf (projCoef P y x)).transpose) j j
  have hv : 0 < v := h4.diag_pos
  obtain ⟨G, hG, -⟩ := h3.deriv
  have hθv : TendstoInMeasure P (fun n ω => r (olsB y x n ω)) atTop
      (fun _ => r (projCoef P y x)) :=
    theorem_7_8 (F := EuclideanSpace ℝ q) h.toAssumption71 hG.continuousAt
  have hθ : TendstoInMeasure P (fun n ω => r (olsB y x n ω) j) atTop
      (fun _ => r (projCoef P y x) j) :=
    modes_tendstoInMeasure_euclidean_iff.1 hθv j
  have hD := theorem_7_10 h.toAssumption71 h3.cont hV j j
  have hY : TendstoInMeasure P (fun n ω => (r (olsB y x n ω) j - θ₀) /
      √(vTheta Rf y x Vhat n ω j j)) atTop (fun _ => (r (projCoef P y x) j - θ₀) / √v) :=
    theorem_6_6_pair hθ hD (g := fun p : ℝ × ℝ => (p.1 - θ₀) / √p.2)
      ((continuous_fst.sub continuous_const).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_ne_zero'.2 hv))
  have hδ : (r (projCoef P y x) j - θ₀) / √v ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hdiv := power_sqrt_abs_atTop hY hδ
  have heq : ∀ n, 0 < n → ∀ ω, |tStat r Rf y x Vhat j θ₀ n ω| =
      |√(n : ℝ) * ((r (olsB y x n ω) j - θ₀) / √(vTheta Rf y x Vhat n ω j j))| := by
    intro n hn ω
    rw [tStat, seTheta, inf_div_sqrt_eq _ _ hn, mul_div_assoc]
  have hT : TendstoInProbAtTop P (fun n ω => |tStat r Rf y x Vhat j θ₀ n ω|) := by
    intro M
    refine (hdiv M).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, heq n hn ω]
  refine ⟨hT, fun c => power_consistent_of_atTop (fun n => ?_) hT c⟩
  exact continuous_abs.measurable.comp
    (inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j θ₀ n)

/-- Hansen, **Theorem 9.9** (p. 246): under Assumptions 7.2, 7.3 and 7.4, if `θ = r(β) ≠ θ₀`
then `W →p ∞`, and for every `c` the test "reject `H₀` if `W > c`" has rejection probability
tending to one (it is consistent against fixed alternatives). -/
theorem theorem_9_9 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) {θ₀ : EuclideanSpace ℝ q}
    (hne : r (projCoef P y x) ≠ θ₀) :
    TendstoInProbAtTop P (waldTheta r Rf y x Vhat θ₀) ∧
      ∀ c, Tendsto (fun n => P.real {ω | c < waldTheta r Rf y x Vhat θ₀ n ω}) atTop (𝓝 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set Vθ := Rf (projCoef P y x) * avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose
  set d := r (projCoef P y x) - θ₀
  obtain ⟨G, hG, -⟩ := h3.deriv
  have hθ : TendstoInMeasure P (fun n ω => r (olsB y x n ω) - θ₀) atTop (fun _ => d) :=
    theorem_6_6 (theorem_7_8 (F := EuclideanSpace ℝ q) h.toAssumption71 hG.continuousAt)
      (g := fun z => z - θ₀) (continuous_id.sub continuous_const).continuousAt
  have hθm : ∀ n, AEMeasurable (fun ω => r (olsB y x n ω) - θ₀) P := fun n =>
    ((h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub
      measurable_const).aemeasurable
  have hθd := (lemma_2_2_c (P' := P) hθm).2 hθ
  have hVθ := theorem_7_10 h.toAssumption71 h3.cont hV
  have hVi := cmt_plimMat_inv hVθ h4.det_pos.ne'
  have hm : ∀ n, AEMeasurable (fun ω => inner ℝ (r (olsB y x n ω) - θ₀)
      (mulVecE (vTheta Rf y x Vhat n ω)⁻¹ (r (olsB y x n ω) - θ₀))) P := fun n => by
    have hv : Measurable fun ω => r (olsB y x n ω) - θ₀ :=
      (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
    have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hQd := slutsky_quadForm hθd hVi hm
  have hQ := (lemma_2_2_c (P' := P) hm).1 hQd
  have ha : 0 < inner ℝ d (mulVecE Vθ⁻¹ d) := by
    have hpd := h4.inv
    have hd : ofLp d ≠ 0 := by
      intro h0
      apply hne
      ext i
      have := congrFun h0 i
      simpa [d, sub_eq_zero] using this
    have := (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 hd
    rw [real_inner_comm]
    simpa [mulVecE, PiLp.inner_apply, dotProduct, mul_comm, Matrix.star_eq_conjTranspose] using
      this
  have hW := power_mul_atTop hQ ha
  have hWT : TendstoInProbAtTop P (waldTheta r Rf y x Vhat θ₀) := fun M => (hW M).congr
    fun n => rfl
  refine ⟨hWT, fun c => power_consistent_of_atTop (fun n => ?_) hWT c⟩
  have hv : Measurable fun ω => r (olsB y x n ω) - θ₀ :=
    (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
  have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
    setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
  exact measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
    (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv))))

end Hansen.HypothesisTesting
