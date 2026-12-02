/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.Basic
import HAYExtremumEstimators.NumericalOptimization
import HAYSingleEquationGMM.Identification
import EMFExtremumEstimators.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Nonlinear least squares and GMM examples (Hayashi §7.1, pp. 453–456, and §7.2)

* `eq_7_1_19` ((7.1.18)–(7.1.19), p. 453): NLS maximises `Qₙ = −(1/n)Σ(y_t − φ(x_t; θ))²`,
  i.e. minimises the sum of squared residuals.
* `ngmmCES`, `example_7_4` (Example 7.4, (7.1.20)): the CES production function
  `A[δK^(−ρ) + (1 − δ)L^(−ρ)]^(−1/ρ)` is increasing in `K` and in `L` for `A > 0`,
  `0 < δ < 1`, `ρ ≠ 0` (Hayashi's "usual properties"; concavity is not formalised).
* `eq_7_1_23` ((7.1.21)–(7.1.23), p. 454): the linear GMM moment
  `x_t(y_t − z_t'θ) = x_t y_t − x_t z_t'θ`.
* Example 7.5 (pp. 454–455): `ngmm_uprime` (`u(c) = c^(1−α)/(1−α)`, `u'(c) = c^(−α)`),
  `eq_7_1_26` ((7.1.25) ⇔ (7.1.26)), `eq_7_1_27` (`E[x·a | I] = 0` for `I`-measurable `x`) and
  `eq_7_1_28` (the unconditional orthogonality `E g(w; θ₀) = 0`), with conditional expectations.
* `ngmm_orth_of_condMean`, `ngmm_rq714` (Review Question 7.1.4): `E(ε | x) = 0` implies
  `E[ε h(x)] = 0`; with `x` uniform on `{−1, 0, 1}` and `ε = x² − 2/3`, `E(εx) = 0` but
  `E(εx²) = 2/9`, so `E(ε | x) ≠ 0`, and for the quadratic model the true `θ₀ = 0` does not
  minimise `E[y − φ(x; θ)]²` (`θ* = (−2/3, 0, 1)` does): NLS is not consistent
  (`ngmm_not_consistent`, by uniqueness of limits in probability).
* `ngmm_not_invariant` (Review Question 7.1.5): GMM is not invariant: for the linear model with
  `λ = 1/θ`, `Qₙ(θ) ≠ Q̃ₙ(1/θ)` in general.
* `ngmm_rank` (Review Question 7.2.6): the identification condition of Proposition 7.7 for linear
  GMM, `E g(w; θ) = Σ_xz(θ₀ − θ) ≠ 0` for `θ ≠ θ₀`, is the rank condition (Hayashi Ch 3's
  `ident_unique_iff`).
* `ngmm_concave` (Review Question 7.2.7): the linear GMM objective `−½(s − Sθ)'Ŵ(s − Sθ)` is
  concave for positive semidefinite `Ŵ`, with Hessian `−S'ŴS` (`ngmm_hessian`).
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.ExtremumEstimators Hayashi.SingleEquationGMM
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### NLS and the CES example -/

omit mΩ in
/-- **Hayashi, (7.1.19)**, p. 453: for `n ≥ 1`, the NLS estimator maximises
`Qₙ(θ) = −(1/n) Σ (y_t − φ(x_t; θ))²` if and only if it minimises the sum of squared
residuals. -/
theorem eq_7_1_19 {X T : Type*} (φ : X → T → ℝ) (W : ℕ → Ω → ℝ × X) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (Θ : Set T) (θ : T) :
    IsMaxOn (mObjective (fun w θ => -(w.1 - φ w.2 θ) ^ 2) W n ω) Θ θ ↔
      IsMinOn (fun θ => ∑ t ∈ Finset.range n, ((W t ω).1 - φ (W t ω).2 θ) ^ 2) Θ θ := by
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  simp only [isMaxOn_iff, isMinOn_iff, mObjective, Finset.sum_neg_distrib, mul_neg,
    neg_le_neg_iff]
  exact forall₂_congr fun x _ => mul_le_mul_iff_of_pos_left hn'

/-- Hayashi, (7.1.20), p. 453: the CES production function
`φ(K, L; A, δ, ρ) = A[δK^(−ρ) + (1 − δ)L^(−ρ)]^(−1/ρ)`. -/
noncomputable def ngmmCES (A δ ρ K L : ℝ) : ℝ :=
  A * (δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ)) ^ (-1 / ρ)

/-- **Hayashi, Example 7.4** (p. 453): for `A > 0`, `0 < δ < 1` and `ρ ≠ 0` (Hayashi:
`−1 < ρ`), the CES function is strictly increasing in capital `K > 0` (and, by symmetry, in
labour). -/
theorem example_7_4 {A δ ρ : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ ≠ 0)
    {L K K' : ℝ} (hL : 0 < L) (hK : 0 < K) (hKK : K < K') :
    ngmmCES A δ ρ K L < ngmmCES A δ ρ K' L := by
  have hK' : 0 < K' := hK.trans hKK
  unfold ngmmCES
  refine mul_lt_mul_of_pos_left ?_ hA
  have hb : 0 < δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
    have := Real.rpow_pos_of_pos hK (-ρ)
    have := Real.rpow_pos_of_pos hL (-ρ)
    nlinarith
  have hb' : 0 < δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
    have := Real.rpow_pos_of_pos hK' (-ρ)
    have := Real.rpow_pos_of_pos hL (-ρ)
    nlinarith
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · -- `ρ < 0`: `K^(−ρ)` increases and the outer exponent `−1/ρ > 0`
    have h1 : K ^ (-ρ) < K' ^ (-ρ) := Real.rpow_lt_rpow hK.le hKK (by linarith)
    have h2 : δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) < δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
      nlinarith
    exact Real.rpow_lt_rpow hb.le h2
      (by rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg one_pos hneg)
  · -- `ρ > 0`: `K^(−ρ)` decreases and the outer exponent `−1/ρ < 0`
    have h1 : K' ^ (-ρ) < K ^ (-ρ) := Real.rpow_lt_rpow_of_neg hK hKK (by linarith)
    have h2 : δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) < δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
      nlinarith
    exact Real.rpow_lt_rpow_of_neg hb' h2 (by rw [neg_div, neg_lt_zero]; positivity)

/-! ### Linear and nonlinear GMM -/

/-- **Hayashi, (7.1.23)**, p. 454: the linear GMM moment function
`g(w_t; θ) = x_t·(y_t − z_t'θ) = x_t·y_t − x_t z_t'θ`. -/
theorem eq_7_1_23 {K L : ℕ} (x : Fin K → ℝ) (y : ℝ) (z θ : Fin L → ℝ) :
    (y - z ⬝ᵥ θ) • x = y • x - vecMulVec x z *ᵥ θ := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, sub_smul]

/-- Hayashi, Example 7.5, p. 455: for `u(c) = c^(1−α)/(1 − α)` (`α ≠ 1`), `u'(c) = c^(−α)` at
every `c > 0`. -/
theorem ngmm_uprime {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c : ℝ => c ^ (1 - α) / (1 - α)) (c ^ (-α)) c := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hc.ne')).div_const (1 - α)
  convert h using 1
  have : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  field_simp
  ring_nf

/-- **Hayashi, (7.1.25)–(7.1.26)**, p. 455: with `u'(c) = c^(−α₀)`, the Euler equation
`E[R_{t+1}β₀u'(c_{t+1})/u'(c_t) | I_t] = 1` holds if and only if `E[a | I_t] = 0` with
`a = R_{t+1}β₀(c_{t+1}/c_t)^(−α₀) − 1`. -/
theorem eq_7_1_26 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {R c c' : Ω → ℝ} (hc : ∀ ω, 0 < c ω) (hc' : ∀ ω, 0 < c' ω) {α β : ℝ}
    (hi : Integrable (fun ω => R ω * β * (c' ω / c ω) ^ (-α)) P) :
    (P[fun ω => R ω * β * c' ω ^ (-α) / c ω ^ (-α) | m] =ᵐ[P] fun _ => 1) ↔
      (P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) - 1 | m] =ᵐ[P] fun _ => 0) := by
  have he : (fun ω => R ω * β * c' ω ^ (-α) / c ω ^ (-α)) =
      fun ω => R ω * β * (c' ω / c ω) ^ (-α) := by
    funext ω
    rw [Real.div_rpow (hc' ω).le (hc ω).le, mul_div_assoc]
  rw [he]
  have hsub : P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) - 1 | m] =ᵐ[P]
      fun ω => P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) | m] ω - 1 := by
    have h := condExp_sub (m := m) hi (integrable_const (1 : ℝ))
    rw [condExp_const hm] at h
    exact h
  constructor
  · intro h
    filter_upwards [h, hsub] with ω hω h2
    rw [h2, hω, sub_self]
  · intro h
    filter_upwards [h, hsub] with ω hω h2
    rw [h2] at hω
    linarith

/-- **Hayashi, (7.1.27)**, p. 455: if `x_t` is known at date `t` (`I_t`-measurable) and
`E[a | I_t] = 0`, then `E[x_t·a | I_t] = x_t E[a | I_t] = 0`. -/
theorem eq_7_1_27 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    {x a : Ω → ℝ} (hx : StronglyMeasurable[m] x) (ha : Integrable a P)
    (hxa : Integrable (fun ω => x ω * a ω) P) (h0 : P[a | m] =ᵐ[P] fun _ => 0) :
    P[fun ω => x ω * a ω | m] =ᵐ[P] fun _ => 0 := by
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hx hxa ha
  filter_upwards [h, h0] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  rw [show (fun ω => x ω * a ω) = x * a from rfl, h1, h2, mul_zero]

/-- **Hayashi, (7.1.28)**, p. 455: taking unconditional expectations (the law of total
expectations), `E[g(w_t; θ₀)] = E[x_t·a] = 0`. -/
theorem eq_7_1_28 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {x a : Ω → ℝ} (hx : StronglyMeasurable[m] x) (ha : Integrable a P)
    (hxa : Integrable (fun ω => x ω * a ω) P) (h0 : P[a | m] =ᵐ[P] fun _ => 0) :
    ∫ ω, x ω * a ω ∂P = 0 := by
  rw [ebas_integral_mul_condExp (mΩ := mΩ) hm hx ha hxa h0]
  simp

/-! ### Review Questions 7.1.4 and 7.1.5 -/

/-- Hayashi, Review Question 7.1.4 (pp. 455–456), first part: if `E(ε | x) = 0` then
`E(ε h(x)) = 0` for every measurable `h` (with `εh(x)` integrable). -/
theorem ngmm_orth_of_condMean {X : Type*} [mX : MeasurableSpace X] {P : Measure Ω}
    [IsFiniteMeasure P] {x : Ω → X} (hx : Measurable x) {ε : Ω → ℝ} (hε : Integrable ε P)
    (h0 : P[ε | MeasurableSpace.comap x mX] =ᵐ[P] fun _ => 0) {h : X → ℝ} (hh : Measurable h)
    (hi : Integrable (fun ω => h (x ω) * ε ω) P) :
    ∫ ω, h (x ω) * ε ω ∂P = 0 :=
  eq_7_1_28 hx.comap_le (hh.comp (comap_measurable x)).stronglyMeasurable hε hi h0

/-- The uniform law on `{0, 1, 2}` used in `ngmm_rq714`. -/
noncomputable def ngmmUnif : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

/-- The uniform law on `Fin 3` is a probability measure. -/
theorem ngmm_unif_isProbabilityMeasure : IsProbabilityMeasure ngmmUnif := by
  constructor
  simp only [ngmmUnif, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Integrals against the uniform law on `Fin 3` are averages. -/
theorem ngmm_unif_integral (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂ngmmUnif = (f 0 + f 1 + f 2) / 3 := by
  have := ngmm_unif_isProbabilityMeasure
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fin.sum_univ_three, ngmmUnif, measureReal_def, Measure.smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.toReal_inv]
  norm_num
  ring

/-- Hayashi, Review Question 7.1.4, the quadratic NLS model `φ(x; θ) = θ₀ + θ₁x + θ₂x²`. -/
def ngmmQuad (x : ℝ) (θ : Fin 3 → ℝ) : ℝ := θ 0 + θ 1 * x + θ 2 * x ^ 2

/-- **Hayashi, Review Question 7.1.4** (pp. 455–456): `E(εx) = 0` does not imply `E(ε | x) = 0`.
With `x` uniform on `{−1, 0, 1}` and `ε = x² − 2/3`: `E(εx) = 0`, `E(εx²) = 2/9 ≠ 0`, hence
`E(ε | x) ≠ 0`; in the quadratic model `y = φ(x; θ₀) + ε` with `θ₀ = 0`, `θ₀` does not
minimise `E[y − φ(x; θ)]²`: `θ* = (−2/3, 0, 1)` gives `0 < 2/9`. -/
theorem ngmm_rq714 :
    let x : Fin 3 → ℝ := fun ω => (ω : ℝ) - 1
    let ε : Fin 3 → ℝ := fun ω => x ω ^ 2 - 2 / 3
    (∫ ω, ε ω * x ω ∂ngmmUnif = 0) ∧ (∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9) ∧
      ¬ (ngmmUnif[ε | MeasurableSpace.comap x inferInstance] =ᵐ[ngmmUnif] fun _ => 0) ∧
      ∫ ω, (ε ω - ngmmQuad (x ω) ![-2 / 3, 0, 1]) ^ 2 ∂ngmmUnif <
        ∫ ω, (ε ω - ngmmQuad (x ω) 0) ^ 2 ∂ngmmUnif := by
  intro x ε
  have := ngmm_unif_isProbabilityMeasure
  have h1 : ∫ ω, ε ω * x ω ∂ngmmUnif = 0 := by
    rw [ngmm_unif_integral]
    simp only [ε, x, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have h2 : ∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9 := by
    rw [ngmm_unif_integral]
    simp only [ε, x, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨h1, h2, fun hcm => ?_, ?_⟩
  · have hx : Measurable x := measurable_of_countable _
    have h0 := ngmm_orth_of_condMean hx (Integrable.of_finite) hcm (h := fun r => r ^ 2)
      (by fun_prop) (Integrable.of_finite)
    have e : ∫ ω, x ω ^ 2 * ε ω ∂ngmmUnif = ∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif := by
      congr 1
      funext ω
      ring
    rw [e, h2] at h0
    norm_num at h0
  · rw [ngmm_unif_integral, ngmm_unif_integral]
    simp only [ε, x, ngmmQuad, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Hayashi, Review Question 7.1.4 ("would the NLS estimator be consistent? No"): an estimator
that converges in probability to `θ* ≠ θ₀` (as NLS does, to the unique minimiser of
`E[y − φ(x; θ)]²`, F6's Proposition 7.4) does not converge in probability to `θ₀`. -/
theorem ngmm_not_consistent {T : Type*} [MetricSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {θh : ℕ → Ω → T} {θs θ₀ : T} (hne : θs ≠ θ₀)
    (hs : TendstoInMeasure P θh atTop fun _ => θs) :
    ¬ TendstoInMeasure P θh atTop fun _ => θ₀ := by
  intro h0
  have hae := tendstoInMeasure_ae_unique hs h0
  obtain ⟨ω, hω⟩ := hae.exists
  exact hne hω

omit mΩ in
/-- **Hayashi, Review Question 7.1.5** (p. 456): GMM is not invariant. For the linear model
`y = θ₀z + ε` with instrument `x`, `Qₙ(θ) = −½Ŵ(s_xy − θs_xz)²`; after `λ = 1/θ` the
orthogonality conditions are `E[x(z − λy)] = 0` and `Q̃ₙ(λ) = −½Ŵ(s_xz − λs_xy)²`. With
`s_xy = 2`, `s_xz = 1`, `Ŵ = 1`: `Qₙ(4) = −2 ≠ −1/8 = Q̃ₙ(1/4)` and
`Q̃ₙ(4) = −49/2 ≠ −49/32 = Qₙ(1/4)`, so neither `Qₙ(θ) = Q̃ₙ(1/θ)` nor `Q̃ₙ(λ) = Qₙ(1/λ)`
holds for all parameter values ((7.1.17) fails). -/
theorem ngmm_not_invariant :
    let Qn : ℝ → ℝ := fun θ => -(1 / 2) * 1 * (2 - θ * 1) ^ 2
    let Qt : ℝ → ℝ := fun lam => -(1 / 2) * 1 * (1 - lam * 2) ^ 2
    (¬ ∀ θ > 0, Qn θ = Qt (1 / θ)) ∧ ¬ ∀ lam > 0, Qt lam = Qn (1 / lam) := by
  intro Qn Qt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 4 (by norm_num)
    simp only [Qn, Qt] at this
    norm_num at this
  · have := h 4 (by norm_num)
    simp only [Qn, Qt] at this
    norm_num at this

/-! ### Review Questions 7.2.6 and 7.2.7 -/

omit mΩ in
/-- **Hayashi, Review Question 7.2.6** (p. 469): for linear GMM, `E g(w; θ) = σ_xy − Σ_xzθ
= Σ_xz(θ₀ − θ)` (with `σ_xy = Σ_xzθ₀`), so the identification condition (a) of Proposition 7.7,
`E g(w; θ) ≠ 0` for `θ ≠ θ₀`, holds if and only if `Σ_xz` has full column rank (the rank
condition of Chapter 3; Hayashi Ch 3's `ident_unique_iff`). -/
theorem ngmm_rank {K L : ℕ} (Sxz : Matrix (Fin K) (Fin L) ℝ) (θ₀ : Fin L → ℝ) :
    (∀ θ, θ ≠ θ₀ → Sxz *ᵥ θ₀ - Sxz *ᵥ θ ≠ 0) ↔ Sxz.rank = L := by
  have h := ident_unique_iff Sxz (δ := θ₀) (b := Sxz *ᵥ θ₀) rfl
  rw [Fintype.card_fin] at h
  rw [← h]
  constructor
  · intro hid d hd
    by_contra hne
    exact hid d hne (by rw [hd, sub_self])
  · intro hu θ hne h0
    exact hne (hu θ (sub_eq_zero.1 h0).symm)

omit mΩ in
/-- **Hayashi, Review Question 7.2.7** (p. 469): the linear GMM objective
`Qₙ(θ) = −½(s_xy − S_xzθ)'Ŵ(s_xy − S_xzθ)` is concave in `θ` when `Ŵ` is positive
semidefinite: for `a + b = 1`, `aQₙ(θ) + bQₙ(θ') − Qₙ(aθ + bθ') = −½ab(u − u')'Ŵ(u − u') ≤ 0`. -/
theorem ngmm_concave {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) :
    ConcaveOn ℝ Set.univ fun θ => -(1 / 2) * ((s - S *ᵥ θ) ⬝ᵥ (W *ᵥ (s - S *ᵥ θ))) := by
  refine ⟨convex_univ, fun θ _ θ' _ a b ha hb hab => ?_⟩
  set u := s - S *ᵥ θ
  set u' := s - S *ᵥ θ'
  have hcomb : s - S *ᵥ (a • θ + b • θ') = a • u + b • u' := by
    ext i
    simp only [u, u', mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (-s i) * hab
  have key : a * (u ⬝ᵥ (W *ᵥ u)) + b * (u' ⬝ᵥ (W *ᵥ u')) -
      (a • u + b • u') ⬝ᵥ (W *ᵥ (a • u + b • u')) =
      a * b * ((u - u') ⬝ᵥ (W *ᵥ (u - u'))) := by
    have hb' : b = 1 - a := by linarith
    simp only [mulVec_add, mulVec_smul, mulVec_sub, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul, hb']
    ring
  simp only [smul_eq_mul]
  rw [hcomb]
  have := hpsd (u - u')
  nlinarith [mul_nonneg ha hb]

omit mΩ in
/-- Hayashi, Review Question 7.2.7, the hint: the Hessian of the linear GMM objective is
`−S_xz'ŴS_xz` (symmetric `Ŵ`): along `h`, the derivative of the directional gradient in
direction `k` is `h'(−S'ŴS)k` (`nopt_gmm_hess` with `gₙ(θ) = s − Sθ`). -/
theorem ngmm_hessian {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h k : Fin L → ℝ) :
    HasDerivAt (fun t : ℝ => (-((-S)ᵀ *ᵥ (W *ᵥ (s + (-S) *ᵥ (θ + t • h))))) ⬝ᵥ k)
      (h ⬝ᵥ ((-(Sᵀ * W * S)) *ᵥ k)) 0 := by
  have e : (-S)ᵀ * W * (-S) = Sᵀ * W * S := by
    simp [transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  have := nopt_gmm_hess s (-S) hW θ h k
  rwa [e] at this

end Hayashi.ExtremumEstimators
