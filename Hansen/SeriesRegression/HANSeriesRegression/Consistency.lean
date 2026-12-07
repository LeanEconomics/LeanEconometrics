/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.MatrixConvergence
import HANSeriesRegression.Jackson
import HANSeriesRegression.SplineApprox

/-!
# Consistency and convergence rate (§§20.11–20.12)

Hansen, *Econometrics* (2022), §20.8 ((20.12)–(20.14), Theorem 20.2, pp. 716–717),
§§20.11–20.12, pp. 720–721, and the proofs of Theorems 20.6–20.7 in §20.31, pp. 738–739.

Setting: a random sample of pairs `(Xᵢ, eᵢ)` (`RandomSample P (fun i ω => (X i ω, e i ω))`),
`Yᵢ = m(Xᵢ) + eᵢ`, the law `μ = P.map (X 0)`, bases `b K` as in `MatrixConvergence`. The least
squares coefficient (20.5) is `asy_betaHat = Q̂_K⁻¹n⁻¹∑X_{Ki}Yᵢ`; `β_K` is Chapter 2's
`projCoef μ (b K) m`, equal to the projection coefficient (20.3) of `Y` when `E[X_Ke] = 0`
(`asy_projCoef_Y`); `r_K = m − X_K′β_K` (`asy_rK`, (20.12)), `δ_K² = E[r_K²]` (`asy_deltaSq`,
`asy_delta`, (20.13)), and `ISE(K) = ∫(X_K′β̂_K − m)² dF` (`asy_ise`, (20.22)).

Proved:
* (20.14) `δ_K ≤ δ*_K` (`eq_20_14`) and **Theorem 20.2** for polynomials, splines and linear
  splines (`theorem_20_2`, `theorem_20_2_spline`, `theorem_20_2_linear_spline`, from
  Theorem 20.1);
* (20.43) `E[X_Kr_K] = 0`, (20.44) `ISE = (β̂ − β_K)′Q_K(β̂ − β_K) + δ_K²` (for every coefficient),
  (20.45) in deterministic form (`(β̂ − β)′Q_K(β̂ − β) ≤ (1 − d)⁻²v′Q_K⁻¹v` on
  `‖Q̃_K − I_K‖ ≤ d < 1`), (20.46) `E[v′Q_K⁻¹v] ≤ n⁻¹E[ζ_K(X)²e_K²]`, and the moment bounds of the
  proofs (`asy_zetaSq_moments`);
* **Theorem 20.6** (`theorem_20_6`): `ISE(K) = o_p(1)`; corollary `asy_theorem_20_6_of_rate`
  under `ζ_K²K/n → 0`;
* **Theorem 20.7** (`theorem_20_7`, (20.24)): `ISE(K) = O_p(δ_K² + K/n)`, and (20.25)
  (`theorem_20_7_rate`): `O_p(K⁻⁴ + K/n)` for the power basis and `m ∈ C²`;
* the optimal `K` (p. 721): `K* = (4n)^{1/5}` is the unique minimiser of `K⁻⁴ + K/n`
  (`asy_optimal_K`), the minimum is `≤ 5n^{−4/5}` (`asy_optimal_rate`), doubling `n` multiplies
  `K*` by `2^{1/5} ∈ (1.14, 1.15)` (`asy_optimal_K_double`, "15%"), multiplying `n` by 32 doubles
  `K*` (`asy_optimal_K_mul32`), and the integer minimisers of Figure 20.5 are `2, 3, 4` for
  `n = 10, 30, 150` (`asy_figure_20_5`);
* non-vacuity of the full error model (`asy_theorem_20_7_uniform`): `Xᵢ, eᵢ` independent
  `U[−1, 1]`, any `m ∈ C²`, the power basis and `K = ⌊n^{1/4}⌋` satisfy every hypothesis, so
  `ISE →p 0` and `ISE = O_p(K⁻⁴ + K/n)`.

Departures: `E[e | X] = 0` is used only in the form `E[X_Ke] = 0` (all the proofs need), and
`σ²(x) ≤ σ̄²` in the form `E[g(X)e²] ≤ σ̄²E[g(X)]` for measurable `g ≥ 0` (equivalent to the
conditional bound). Theorems 20.6–20.7 take the conclusion `‖Q̃_K − I_K‖ →p 0` of Theorem 20.4
and `ζ_K²/n → 0` as hypotheses (the book's Assumption 20.1); `λ_max(Q̃_K⁻¹)²` in (20.45) is replaced
by its bound `(1 − ‖Q̃_K − I_K‖)⁻²`, and the proofs use `e_K² ≤ 2r_K² + 2e²` (the constants
change, not the rates). `δ_K² = o(K⁻⁴)` is used through Theorem 20.2 with `α = 2` (the book's
"`m''` uniformly continuous", as `C²` on a compact interval); (20.25) is formalised for
polynomials (splines need a spline `Q_K > 0` instance). `β̂_K` uses Mathlib's convention
`Q̂_K⁻¹ = 0` when `Q̂_K` is singular (an event of vanishing probability).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Hansen.SeriesRegression

open Hansen.ConditionalExpectation Econometrics.MatrixAlgebra Econometrics.Asymptotics
  Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Type*} [MeasurableSpace S] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, (20.5), p. 708: the least squares coefficient
`β̂_K = Q̂_K⁻¹ n⁻¹∑ᵢ X_K(Xᵢ)Yᵢ` (with Mathlib's convention `Q̂_K⁻¹ = 0` if `Q̂_K` is singular). -/
noncomputable def asy_betaHat (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : k → ℝ :=
  (asy_qHat b X n ω)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • b (X i ω))

omit [DecidableEq k] in
/-- Hansen, (20.45), p. 739: the score `n⁻¹∑ᵢ X_K(Xᵢ)(Yᵢ − X_K(Xᵢ)′β)` (at `β = β_K`, this is
`n⁻¹X_K′e_K`). -/
noncomputable def asy_score (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (β : k → ℝ)
    (n : ℕ) (ω : Ω) : k → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Y i ω - b (X i ω) ⬝ᵥ β) • b (X i ω)

/-- Hansen, (20.12), p. 716: the approximation error `r_K(x) = m(x) − X_K(x)′β_K`, with
`β_K = E[X_KX_K′]⁻¹E[X_Km(X)]` the projection coefficient of `m(X)` on `X_K` (Chapter 2's
`projCoef` for the law `μ` of `X`; equal to the coefficient (20.3) of `Y`, `asy_projCoef_Y`). -/
noncomputable def asy_rK (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) (x : S) : ℝ :=
  m x - b x ⬝ᵥ projCoef μ b m

/-- Hansen, (20.13), p. 716: `δ_K² = E[r_K(X)²]`. -/
noncomputable def asy_deltaSq (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) : ℝ :=
  ∫ x, asy_rK μ b m x ^ 2 ∂μ

/-- Hansen, (20.13), p. 716: `δ_K = (E[r_K(X)²])^{1/2}`. -/
noncomputable def asy_delta (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) : ℝ :=
  √(asy_deltaSq μ b m)

omit [DecidableEq k] in
/-- Hansen, (20.22), p. 720: the integrated squared error `∫(X_K(x)′β − m(x))² dF(x)` of the
series fit with coefficient `β` (`ISE(K)` at `β = β̂_K`). -/
noncomputable def asy_ise (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) (β : k → ℝ) : ℝ :=
  ∫ x, (b x ⬝ᵥ β - m x) ^ 2 ∂μ

/-- Hansen, (20.13), p. 716: `δ_K² ≥ 0`. -/
theorem asy_deltaSq_nonneg (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) :
    0 ≤ asy_deltaSq μ b m :=
  integral_nonneg fun _ => sq_nonneg _

/-- Hansen, (20.13), p. 716: `δ_K² = (δ_K)²`. -/
theorem asy_delta_sq (μ : Measure S) (b : S → k → ℝ) (m : S → ℝ) :
    asy_delta μ b m ^ 2 = asy_deltaSq μ b m :=
  Real.sq_sqrt (asy_deltaSq_nonneg μ b m)

/-- Hansen, (20.43), p. 738: `E[X_K r_K] = 0` (`e_K − e = r_K` is a projection error;
Chapter 2's Theorem 2.9.4). -/
theorem eq_20_43 {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m) (j : k) :
    ∫ x, b x j * asy_rK μ b m x ∂μ = 0 :=
  (theorem_2_9_4 h).2 j

/-- Hansen, (20.44), p. 739: for every coefficient `β`,
`∫(X_K(x)′β − m(x))² dF = (β − β_K)′Q_K(β − β_K) + δ_K²`. -/
theorem eq_20_44 {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (β : k → ℝ) : asy_ise μ b m β =
      (β - projCoef μ b m) ⬝ᵥ (qXX μ b *ᵥ (β - projCoef μ b m)) + asy_deltaSq μ b m := by
  set γ := β - projCoef μ b m with hγ
  have hr : MemLp (asy_rK μ b m) 2 μ := (theorem_2_9_4 h).1
  have hbγ := lp_memLp_dot h.memLp_X γ
  have e : (fun x => (b x ⬝ᵥ β - m x) ^ 2) = fun x =>
      (b x ⬝ᵥ γ) ^ 2 - 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x) + asy_rK μ b m x ^ 2 := by
    funext x
    simp only [hγ, asy_rK, dotProduct_sub]
    ring
  have i1 : Integrable (fun x => (b x ⬝ᵥ γ) ^ 2) μ := hbγ.integrable_sq
  have i2 : Integrable (fun x => 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x)) μ :=
    (hbγ.integrable_mul hr).const_mul 2
  have i3 : Integrable (fun x => asy_rK μ b m x ^ 2) μ := hr.integrable_sq
  have i12 : Integrable (fun x => (b x ⬝ᵥ γ) ^ 2 - 2 * ((b x ⬝ᵥ γ) * asy_rK μ b m x)) μ :=
    i1.sub i2
  rw [asy_ise, e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
    lp_integral_dot_mul h.memLp_X hr, qXX_quad h.memLp_X]
  simp only [eq_20_43 h, mul_zero, Finset.sum_const_zero]
  rw [asy_deltaSq]
  ring

/-- Hansen, (20.44), p. 739: `ISE(K) ≥ δ_K²` for every coefficient (`Q_K ≥ 0`). -/
theorem asy_deltaSq_le_ise {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (β : k → ℝ) : asy_deltaSq μ b m ≤ asy_ise μ b m β := by
  rw [eq_20_44 h]
  have := (qXX_posSemidef h.memLp_X).dotProduct_mulVec_nonneg (β - projCoef μ b m)
  simp only [star_trivial] at this
  linarith

/-- Hansen, (20.14), p. 717: if `X ∈ A` almost surely, then `δ_K ≤ δ*_K`: the projection
minimises the mean squared error (Chapter 2's Theorem 2.9.2), so
`E[r_K²] ≤ E[(m − X_K′β)²] ≤ sup_A |m − X_K′β|²` for every `β`. -/
theorem eq_20_14 {μ : Measure S} [IsProbabilityMeasure μ] {K : ℕ} {b : S → Fin K → ℝ}
    {m : S → ℝ} (h : Assumption21 μ b m) {A : Set S} (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hne : ∃ d, 0 ≤ d ∧ ∃ β : Fin K → ℝ, ∀ x ∈ A, |m x - b x ⬝ᵥ β| ≤ d) :
    asy_delta μ b m ≤ deltaStar b m A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨β, hβ⟩ := basics_exists_le_deltaStar_add hne hε
  have hc : 0 ≤ deltaStar b m A + ε := by have := deltaStar_nonneg b m A; linarith
  have hmin : IsLinearProjCoef μ b m (projCoef μ b m) := (theorem_2_9_2 h _).mpr rfl
  have h1 : asy_deltaSq μ b m ≤ mspe μ b m β := hmin β
  have h2 : mspe μ b m β ≤ (deltaStar b m A + ε) ^ 2 := by
    have hint : Integrable (fun x => (m x - b x ⬝ᵥ β) ^ 2) μ :=
      (h.memLp_Y.sub (lp_memLp_dot h.memLp_X β)).integrable_sq
    calc mspe μ b m β ≤ ∫ _x, (deltaStar b m A + ε) ^ 2 ∂μ := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hA] with x hx
          exact (sq_le_sq₀ (abs_nonneg _) hc).mpr (hβ x hx) |>.trans' (by rw [sq_abs])
      _ = (deltaStar b m A + ε) ^ 2 := by simp
  rw [asy_delta, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt (h1.trans h2)

/-- **Theorem 20.2** (Hansen, p. 717), polynomials: if `X ∈ [a, c]` almost surely and
`m ∈ C^α[a, c]`, then `δ_K ≤ δ*_K = o(K^{−α})` for the power basis. -/
theorem theorem_20_2 {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ} (hac : a < c)
    (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {α : ℕ} {m : ℝ → ℝ} (hm : ContDiffOn ℝ α m (Set.Icc a c))
    (h : ∀ K, Assumption21 μ (powerBasis K) m) :
    (∀ K, asy_delta μ (powerBasis K) m ≤ deltaStar (powerBasis K) m (Set.Icc a c)) ∧
      Tendsto (fun K : ℕ => (K : ℝ) ^ α * asy_delta μ (powerBasis K) m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  have hle : ∀ K, asy_delta μ (powerBasis K) m ≤ deltaStar (powerBasis K) m (Set.Icc a c) :=
    fun K => eq_20_14 (h K) hA ⟨|C|, abs_nonneg _, 0, fun x hx => by
      rw [dotProduct_zero, sub_zero]
      exact (hC x hx).trans (le_abs_self C)⟩
  refine ⟨hle, squeeze_zero (fun K => by unfold asy_delta; positivity)
    (fun K => mul_le_mul_of_nonneg_left (hle K) (by positivity)) (theorem_20_1_poly hac hm)⟩

/-- **Theorem 20.2** (Hansen, p. 717), splines: if `X ∈ [a, c]` almost surely and
`m ∈ C^α[a, c]` with `α ≤ s`, then for the order-`s` spline basis with `N` evenly spaced knots
(`K = N + s + 1`), `δ_K ≤ δ*_K = o(K^{−α})`. -/
theorem theorem_20_2_spline {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ} (hac : a < c)
    (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {s α : ℕ} (hα : α ≤ s) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ α m (Set.Icc a c))
    (h : ∀ N, Assumption21 μ (splineBasis s N (uniformKnots a c N)) m) :
    Tendsto (fun N : ℕ => ((N + s + 1 : ℕ) : ℝ) ^ α *
      asy_delta μ (splineBasis s N (uniformKnots a c N)) m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  have hle : ∀ N, asy_delta μ (splineBasis s N (uniformKnots a c N)) m ≤
      deltaStar (splineBasis s N (uniformKnots a c N)) m (Set.Icc a c) :=
    fun N => eq_20_14 (h N) hA ⟨|C|, abs_nonneg _, 0, fun x hx => by
      rw [dotProduct_zero, sub_zero]
      exact (hC x hx).trans (le_abs_self C)⟩
  exact squeeze_zero (fun N => by unfold asy_delta; positivity)
    (fun N => mul_le_mul_of_nonneg_left (hle N) (by positivity))
    (theorem_20_1_spline hac hα hm)

omit [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq k] in
/-- Hansen, §20.10, p. 719 (proof step): `Q̂_Kβ = n⁻¹∑ᵢ(X_{Ki}′β)X_{Ki}`. -/
theorem asy_qHat_mulVec (b : S → k → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (β : k → ℝ) :
    asy_qHat b X n ω *ᵥ β = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (b (X i ω) ⬝ᵥ β) • b (X i ω) := by
  simp only [asy_qHat, asy_sampleGram, smul_mulVec, sum_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul]

omit [MeasurableSpace Ω] [MeasurableSpace S] in
/-- Hansen, (20.45), p. 739 (proof step): if `Q̂_K` is nonsingular then
`Q̂_K(β̂_K − β) = n⁻¹∑ᵢX_{Ki}(Yᵢ − X_{Ki}′β)`. -/
theorem asy_qHat_betaHat_sub (b : S → k → ℝ) (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (β : k → ℝ) (hu : IsUnit (asy_qHat b X n ω).det) :
    asy_qHat b X n ω *ᵥ (asy_betaHat b X Y n ω - β) = asy_score b X Y β n ω := by
  rw [mulVec_sub, asy_betaHat, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
    asy_qHat_mulVec, asy_score, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

omit [MeasurableSpace Ω] in
/-- Hansen, (20.45), p. 739 (deterministic form, Quadratic Inequality (B.18)): if
`‖Q̃_K − I_K‖ ≤ d < 1` then, for every `β`,
`(β̂_K − β)′Q_K(β̂_K − β) ≤ (1 − d)⁻² · v′Q_K⁻¹v` with `v = n⁻¹∑ᵢX_{Ki}(Yᵢ − X_{Ki}′β)`
(at `β = β_K`, `v = n⁻¹X_K′e_K`, and `(1 − d)⁻¹` bounds `λ_max(Q̃_K⁻¹)`). -/
theorem eq_20_45 {μ : Measure S} {b : S → k → ℝ} (hQ : (qXX μ b).PosDef) (X : ℕ → Ω → S)
    (Y : ℕ → Ω → ℝ) (β : k → ℝ) (n : ℕ) (ω : Ω) {d : ℝ}
    (hd : snorm (asy_qTilde μ b X n ω - 1) ≤ d) (hd1 : d < 1) :
    (asy_betaHat b X Y n ω - β) ⬝ᵥ (qXX μ b *ᵥ (asy_betaHat b X Y n ω - β)) ≤
      ((1 - d) ^ 2)⁻¹ * (asy_score b X Y β n ω ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ asy_score b X Y β n ω)) := by
  obtain ⟨hRt, hRR, hRQR, hRu⟩ := asy_qInvSqrt_props hQ
  set R := asy_qInvSqrt μ b with hR
  set Q := qXX μ b with hQdef
  set Qh := asy_qHat b X n ω with hQh
  obtain ⟨hlow, hTu, -, -⟩ := asy_inv_bound hd hd1
  have hQt : asy_qTilde μ b X n ω = R * Qh * R := rfl
  have hQhu : IsUnit Qh.det := by
    rw [hQt, det_mul, det_mul] at hTu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hTu)
  set γ := asy_betaHat b X Y n ω - β with hγ
  set v := asy_score b X Y β n ω with hv
  have hQγ : Qh *ᵥ γ = v := asy_qHat_betaHat_sub b X Y n ω β hQhu
  set g := R⁻¹ *ᵥ γ with hg
  have hRg : R *ᵥ g = γ := by rw [hg, mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
  have hTg : asy_qTilde μ b X n ω *ᵥ g = R *ᵥ v := by
    rw [hQt, ← mulVec_mulVec, hRg, ← mulVec_mulVec, hQγ]
  have hquad : γ ⬝ᵥ (Q *ᵥ γ) = g ⬝ᵥ g := by
    rw [← hRg, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec,
      mulVec_mulVec, hRQR, one_mulVec]
  have hRv : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
  have h1 := hlow g
  rw [hTg] at h1
  have h2 : (1 - d) ^ 2 * (g ⬝ᵥ g) ≤ (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← (norms_vnorm_sq g).1, ← (norms_vnorm_sq (R *ᵥ v)).1, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norms_vnorm_sq g).2) h1 2
  have hpos : 0 < (1 - d) ^ 2 := by
    have : 0 < 1 - d := by linarith
    positivity
  rw [hquad, le_inv_mul_iff₀ hpos, ← hRv]
  exact h2

omit [DecidableEq k] in
/-- Measurability of `x ↦ X_K(x)′β`. -/
theorem asy_measurable_dot {b : S → k → ℝ} (hb : Measurable b) (β : k → ℝ) :
    Measurable fun x => b x ⬝ᵥ β := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hb).mul_const _

/-- Measurability of the approximation error `r_K`. -/
theorem asy_measurable_rK {μ : Measure S} {b : S → k → ℝ} (hb : Measurable b) {m : S → ℝ}
    (hm : Measurable m) : Measurable (asy_rK μ b m) :=
  hm.sub (asy_measurable_dot hb _)

/-- A square-integrable function of `X` (under its law) is square integrable under `P`. -/
theorem asy_memLp_comp {X0 : Ω → S} (hX : Measurable X0) {g : S → ℝ}
    (hg : Measurable g) (h : MemLp g 2 (P.map X0)) : MemLp (fun ω => g (X0 ω)) 2 P :=
  (memLp_map_measure_iff hg.aestronglyMeasurable hX.aemeasurable).mp h

/-- Hansen, (20.46), p. 739: for a random sample `(Xᵢ, eᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ` with
`E[X_K e] = 0`, `Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., the term of (20.45) satisfies
`E[n⁻²e_K′X_KQ_K⁻¹X_K′e_K] ≤ n⁻¹E[ζ_K(X)²e_K²]`, `e_K = r_K(X) + e` (the summands
`X_{Ki}e_{Ki}` are independent with mean zero). -/
theorem eq_20_46 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : S → k → ℝ}
    (hbm : Measurable b) (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map (X 0)))
    (hQ : (qXX (P.map (X 0)) b).PosDef) (horth : ∀ j, ∫ ω, b (X 0 ω) j * e 0 ω ∂P = 0)
    {ζ : ℝ} (hζ : ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) b (X 0 ω) ≤ ζ ^ 2) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => asy_score b X (fun i ω => m (X i ω) + e i ω)
        (projCoef (P.map (X 0)) b m) n ω ⬝ᵥ ((qXX (P.map (X 0)) b)⁻¹ *ᵥ asy_score b X
          (fun i ω => m (X i ω) + e i ω) (projCoef (P.map (X 0)) b m) n ω)) P ∧
      ∫ ω, asy_score b X (fun i ω => m (X i ω) + e i ω) (projCoef (P.map (X 0)) b m) n ω ⬝ᵥ
          ((qXX (P.map (X 0)) b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω)
            (projCoef (P.map (X 0)) b m) n ω) ∂P ≤
        (n : ℝ)⁻¹ * ∫ ω, zetaSq (P.map (X 0)) b (X 0 ω) *
          (asy_rK (P.map (X 0)) b m (X 0 ω) + e 0 ω) ^ 2 ∂P := by
  set μ := P.map (X 0) with hμ
  set β := projCoef μ b m with hβ
  have hA : Assumption21 μ b m := ⟨hm2, hb2, hQ⟩
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have he0 : Measurable (e 0) := (hXe.comp measurable_snd).measurable 0
  obtain ⟨hRt, hRR, -, -⟩ := asy_qInvSqrt_props hQ
  set R := asy_qInvSqrt μ b with hR
  have hrm := asy_measurable_rK (μ := μ) hbm hm
  set G : S × ℝ → ℝ := fun p => asy_rK μ b m p.1 + p.2 with hG
  have hGm : Measurable G := (hrm.comp measurable_fst).add measurable_snd
  have hRb := asy_measurable_mulVec hbm R
  set W : k → S × ℝ → ℝ := fun j p => (R *ᵥ b p.1) j * G p with hW
  have hWm : ∀ j, Measurable (W j) := fun j =>
    (((measurable_pi_apply j).comp hRb).comp measurable_fst).mul hGm
  have hWs : ∀ j, RandomSample P (fun i ω => W j (X i ω, e i ω)) := fun j => hXe.comp (hWm j)
  -- square integrability
  have hr2 : MemLp (fun ω => asy_rK μ b m (X 0 ω)) 2 P :=
    asy_memLp_comp hX0 hrm (theorem_2_9_4 hA).1
  have hG2 : MemLp (fun ω => G (X 0 ω, e 0 ω)) 2 P := hr2.add he2
  have hcoord : ∀ j, ∀ᵐ ω ∂P, ‖(R *ᵥ b (X 0 ω)) j‖ ≤ |ζ| := fun j => hζ.mono fun ω hω => by
    rw [Real.norm_eq_abs, ← sq_le_sq]
    refine le_trans ?_ hω
    rw [← asy_qInvSqrt_dot hQ, dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => (R *ᵥ b (X 0 ω)) i * (R *ᵥ b (X 0 ω)) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hW2 : ∀ j, MemLp (fun ω => W j (X 0 ω, e 0 ω)) 2 P := fun j =>
    hG2.of_le_mul ((hWm j).comp (hX0.prodMk he0)).aestronglyMeasurable
      ((hcoord j).mono fun ω hω => by
        change ‖(R *ᵥ b (X 0 ω)) j * G (X 0 ω, e 0 ω)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  -- mean zero
  have hb2P : ∀ a, MemLp (fun ω => b (X 0 ω) a) 2 P := fun a =>
    asy_memLp_comp hX0 ((measurable_pi_apply a).comp hbm) (hb2 a)
  have hmean : ∀ j, ∫ ω, W j (X 0 ω, e 0 ω) ∂P = 0 := by
    intro j
    have e1 : (fun ω => W j (X 0 ω, e 0 ω)) = fun ω => ∑ a, R j a *
        (b (X 0 ω) a * asy_rK μ b m (X 0 ω) + b (X 0 ω) a * e 0 ω) := by
      funext ω
      simp only [hW, hG, mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hi1 : ∀ a, Integrable (fun ω => b (X 0 ω) a * asy_rK μ b m (X 0 ω)) P := fun a =>
      (hb2P a).integrable_mul hr2
    have hi2 : ∀ a, Integrable (fun ω => b (X 0 ω) a * e 0 ω) P := fun a =>
      (hb2P a).integrable_mul he2
    have hi : ∀ a, Integrable (fun ω => R j a *
        (b (X 0 ω) a * asy_rK μ b m (X 0 ω) + b (X 0 ω) a * e 0 ω)) P := fun a =>
      ((hi1 a).add (hi2 a)).const_mul _
    rw [e1, integral_finsetSum _ fun a _ => hi a]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, integral_add (hi1 a) (hi2 a), horth a]
    have hmap : ∫ ω, b (X 0 ω) a * asy_rK μ b m (X 0 ω) ∂P =
        ∫ x, b x a * asy_rK μ b m x ∂μ := by
      have hf : Measurable fun x => b x a * asy_rK μ b m x :=
        ((measurable_pi_apply a).comp hbm).mul hrm
      exact (integral_map hX0.aemeasurable hf.aestronglyMeasurable).symm
    rw [hmap, eq_20_43 hA a]
    ring
  -- the quadratic form as a sum of squared sample means
  have hform : ∀ ω, asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω ⬝ᵥ
      ((qXX μ b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω) =
      ∑ j, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) -
        ∫ ω', W j (X 0 ω', e 0 ω') ∂P) ^ 2 := by
    intro ω
    set v := asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω with hv
    have hRv : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
    have hRvj : ∀ j, (R *ᵥ v) j = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) := by
      intro j
      rw [hv, asy_score, mulVec_smul, mulVec_sum]
      simp only [mulVec_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hW, hG, asy_rK]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hRv, dotProduct]
    simp only [hmean, sub_zero, hRvj, sq]
  have hcore := fun j => asy_sampleMean_sq (hWs j) (hW2 j) hn
  have hint : Integrable (fun ω => asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω ⬝ᵥ
      ((qXX μ b)⁻¹ *ᵥ asy_score b X (fun i ω => m (X i ω) + e i ω) β n ω)) P := by
    simp only [hform]
    exact integrable_finsetSum _ fun j _ => (hcore j).1
  refine ⟨hint, ?_⟩
  simp only [hform]
  rw [integral_finsetSum _ fun j _ => (hcore j).1]
  have hsq : ∀ j, Integrable (fun ω => W j (X 0 ω, e 0 ω) ^ 2) P :=
    fun j => (hW2 j).integrable_sq
  calc ∑ j, ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j (X i ω, e i ω) -
        ∫ ω', W j (X 0 ω', e 0 ω') ∂P) ^ 2 ∂P
      ≤ ∑ j, (n : ℝ)⁻¹ * ∫ ω, W j (X 0 ω, e 0 ω) ^ 2 ∂P :=
        Finset.sum_le_sum fun j _ => (hcore j).2
    _ = (n : ℝ)⁻¹ * ∫ ω, zetaSq μ b (X 0 ω) * (asy_rK μ b m (X 0 ω) + e 0 ω) ^ 2 ∂P := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hsq j]
        congr 2
        funext ω
        rw [← asy_qInvSqrt_dot hQ, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [hW, hG]; ring

/-- Measurability of `x ↦ ζ_K(x)²`. -/
theorem asy_measurable_zetaSq (μ : Measure S) {b : S → k → ℝ} (hb : Measurable b) :
    Measurable (zetaSq μ b) := by
  unfold zetaSq
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hb).mul
    ((measurable_pi_apply j).comp (asy_measurable_mulVec hb _))

/-- Hansen, (20.46), p. 739, and proof of Theorem 20.7, p. 739 (moment bounds): with
`ζ_K(X)² ≤ ζ_K²` a.s., `E[ζ_K(X)²e²] ≤ ζ_K²E[e²]` and
`E[ζ_K(X)²e_K²] ≤ 2ζ_K²δ_K² + 2E[ζ_K(X)²e²]` (`e_K = r_K + e`, `(a + b)² ≤ 2a² + 2b²`). -/
theorem asy_zetaSq_moments [IsProbabilityMeasure P] {X0 : Ω → S} (hX0 : Measurable X0)
    {e0 : Ω → ℝ} (he2 : MemLp e0 2 P) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map X0)) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0)) (hQ : (qXX (P.map X0) b).PosDef) {ζ : ℝ}
    (hζ : ∀ᵐ ω ∂P, zetaSq (P.map X0) b (X0 ω) ≤ ζ ^ 2) :
    Integrable (fun ω => zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2) P ∧
      ∫ ω, zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2 ∂P ≤ ζ ^ 2 * ∫ ω, e0 ω ^ 2 ∂P ∧
      Integrable (fun ω => zetaSq (P.map X0) b (X0 ω) *
        (asy_rK (P.map X0) b m (X0 ω) + e0 ω) ^ 2) P ∧
      ∫ ω, zetaSq (P.map X0) b (X0 ω) * (asy_rK (P.map X0) b m (X0 ω) + e0 ω) ^ 2 ∂P ≤
        2 * ζ ^ 2 * asy_deltaSq (P.map X0) b m +
          2 * ∫ ω, zetaSq (P.map X0) b (X0 ω) * e0 ω ^ 2 ∂P := by
  set μ := P.map X0 with hμ
  have hA : Assumption21 μ b m := ⟨hm2, hb2, hQ⟩
  have hz := (asy_measurable_zetaSq μ hbm).comp hX0
  have hz0 : ∀ ω, 0 ≤ zetaSq μ b (X0 ω) := fun ω => regb_zetaSq_nonneg hb2 _
  have hrm := asy_measurable_rK (μ := μ) hbm hm
  have hr2 : MemLp (fun ω => asy_rK μ b m (X0 ω)) 2 P :=
    asy_memLp_comp hX0 hrm (theorem_2_9_4 hA).1
  have key : ∀ f : Ω → ℝ, Integrable f P → (∀ ω, 0 ≤ f ω) →
      Integrable (fun ω => zetaSq μ b (X0 ω) * f ω) P ∧
        ∫ ω, zetaSq μ b (X0 ω) * f ω ∂P ≤ ζ ^ 2 * ∫ ω, f ω ∂P := by
    intro f hf hf0
    have hle : ∀ᵐ ω ∂P, zetaSq μ b (X0 ω) * f ω ≤ ζ ^ 2 * f ω :=
      hζ.mono fun ω hω => mul_le_mul_of_nonneg_right hω (hf0 ω)
    have hint : Integrable (fun ω => zetaSq μ b (X0 ω) * f ω) P := by
      refine Integrable.mono' (hf.const_mul (ζ ^ 2))
        (hz.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards [hle] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hz0 ω) (hf0 ω))]
      exact hω
    refine ⟨hint, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hint (hf.const_mul _) hle
  obtain ⟨hi1, hb1⟩ := key _ he2.integrable_sq fun ω => sq_nonneg _
  obtain ⟨hi2, hb2'⟩ := key _ hr2.integrable_sq fun ω => sq_nonneg _
  obtain ⟨hi3, -⟩ := key _ (hr2.add he2).integrable_sq fun ω => sq_nonneg _
  refine ⟨hi1, hb1, hi3, ?_⟩
  have hδ : ∫ ω, asy_rK μ b m (X0 ω) ^ 2 ∂P = asy_deltaSq μ b m := by
    rw [asy_deltaSq, hμ, integral_map hX0.aemeasurable (hrm.pow_const 2).aestronglyMeasurable]
  calc ∫ ω, zetaSq μ b (X0 ω) * (asy_rK μ b m (X0 ω) + e0 ω) ^ 2 ∂P
      ≤ ∫ ω, 2 * (zetaSq μ b (X0 ω) * asy_rK μ b m (X0 ω) ^ 2) +
          2 * (zetaSq μ b (X0 ω) * e0 ω ^ 2) ∂P := by
        refine integral_mono hi3 ((hi2.const_mul 2).add (hi1.const_mul 2)) fun ω => ?_
        have h0 := hz0 ω
        have : (asy_rK μ b m (X0 ω) + e0 ω) ^ 2 ≤
            2 * asy_rK μ b m (X0 ω) ^ 2 + 2 * e0 ω ^ 2 := by
          nlinarith [sq_nonneg (asy_rK μ b m (X0 ω) - e0 ω)]
        nlinarith [mul_le_mul_of_nonneg_left this h0]
    _ = 2 * ∫ ω, zetaSq μ b (X0 ω) * asy_rK μ b m (X0 ω) ^ 2 ∂P +
          2 * ∫ ω, zetaSq μ b (X0 ω) * e0 ω ^ 2 ∂P := by
        rw [integral_add (hi2.const_mul 2) (hi1.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * ζ ^ 2 * asy_deltaSq μ b m + 2 * ∫ ω, zetaSq μ b (X0 ω) * e0 ω ^ 2 ∂P := by
        rw [← hδ]
        nlinarith [hb2']

/-- Hansen, Theorem 20.6, p. 739 (proof step; Markov and the event `‖Q̃_K − I_K‖ < η`): if
`dₙ →p 0`, `Tₙ →p 0` and `|qₙ| ≤ c|Tₙ|` whenever `|dₙ| < η`, then `qₙ →p 0`. -/
theorem asy_tendstoInMeasure_of_dom {d T q : ℕ → Ω → ℝ} (hd : TendstoInMeasure P d atTop 0)
    (hT : TendstoInMeasure P T atTop 0) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hdom : ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |q n ω| ≤ c * |T n ω|) :
    TendstoInMeasure P q atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hd hT ⊢
  intro ε hε
  have hlim := (hd η hη).add (hT (ε / c) (div_pos hε hc))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (hdom.mono fun n hn => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  have h1 : ε ≤ |q n ω| := by simpa using hω
  by_cases h : η ≤ |d n ω|
  · exact Or.inl (by simpa using h)
  · refine Or.inr ?_
    have h2 := (h1.trans (hn ω (not_le.mp h)))
    have : ε / c ≤ |T n ω| := by rw [div_le_iff₀ hc]; linarith
    simpa using this

/-- Hansen, Theorem 20.7, p. 739 (proof step): if `dₙ →p 0`, `Uₙ = O_p(1)` and
`|Vₙ| ≤ c|Uₙ| + c′` whenever `|dₙ| < η`, then `Vₙ = O_p(1)`. -/
theorem asy_isOpOne_of_dom {d U V : ℕ → Ω → ℝ} (hd : TendstoInMeasure P d atTop 0)
    (hU : IsOpOne P U) {η c c' : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hdom : ∀ᶠ n in atTop, ∀ ω, |d n ω| < η → |V n ω| ≤ c * |U n ω| + c') :
    IsOpOne P V := by
  rw [tendstoInMeasure_iff_norm] at hd
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨M, hM⟩ := hU (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨c * M + c', ?_⟩
  filter_upwards [hM, (ENNReal.tendsto_nhds_zero.1 (hd η hη)) (ε / 2) (ENNReal.half_pos hε.ne'),
    hdom] with n h1 h2 h3
  calc P {ω | c * M + c' < ‖V n ω‖}
      ≤ P ({ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | M < ‖U n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        have hV : c * M + c' < |V n ω| := by simpa using hω
        by_cases h : η ≤ |d n ω|
        · exact Or.inl (by simpa using h)
        · refine Or.inr ?_
          have h4 := hV.trans_le (h3 ω (not_le.mp h))
          have : M < |U n ω| := by
            by_contra hcon
            have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hc.le
            linarith
          simpa using this
    _ ≤ P {ω | η ≤ ‖d n ω - (0 : Ω → ℝ) ω‖} + P {ω | M < ‖U n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := ENNReal.add_halves ε

omit [MeasurableSpace Ω] in
/-- Hansen, (20.44)–(20.45), p. 739 (proof step): on `‖Q̃_K − I_K‖ < 1/2`,
`0 ≤ ISE(K) − δ_K² ≤ 4 · v′Q_K⁻¹v` (`v` the score at `β_K`), and `v′Q_K⁻¹v ≥ 0`. -/
theorem asy_ise_sub_le {μ : Measure S} {b : S → k → ℝ} {m : S → ℝ} (h : Assumption21 μ b m)
    (X : ℕ → Ω → S) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ asy_score b X Y (projCoef μ b m) n ω ⬝ᵥ
        ((qXX μ b)⁻¹ *ᵥ asy_score b X Y (projCoef μ b m) n ω) ∧
      0 ≤ asy_ise μ b m (asy_betaHat b X Y n ω) - asy_deltaSq μ b m ∧
      (snorm (asy_qTilde μ b X n ω - 1) < 1 / 2 →
        asy_ise μ b m (asy_betaHat b X Y n ω) - asy_deltaSq μ b m ≤
          4 * (asy_score b X Y (projCoef μ b m) n ω ⬝ᵥ
            ((qXX μ b)⁻¹ *ᵥ asy_score b X Y (projCoef μ b m) n ω))) := by
  set v := asy_score b X Y (projCoef μ b m) n ω
  have hT0 : 0 ≤ v ⬝ᵥ ((qXX μ b)⁻¹ *ᵥ v) := by
    have := h.posDef.inv.posSemidef.dotProduct_mulVec_nonneg v
    simpa using this
  have e := eq_20_44 h (asy_betaHat b X Y n ω)
  refine ⟨hT0, by linarith [asy_deltaSq_le_ise h (asy_betaHat b X Y n ω)], fun hd => ?_⟩
  set d := snorm (asy_qTilde μ b X n ω - 1)
  have hd0 : 0 ≤ d := asy_snorm_nonneg _
  have h45 := eq_20_45 h.posDef X Y (projCoef μ b m) n ω (le_refl d) (by linarith)
  have hc : ((1 - d) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by nlinarith) (by norm_num)]
    nlinarith
  rw [e, add_sub_cancel_right]
  exact h45.trans (mul_le_mul_of_nonneg_right hc hT0)

/-- **Theorem 20.6** (Hansen, p. 720; proof pp. 738–739): for a random sample `(Xᵢ, eᵢ)` with
`Yᵢ = m(Xᵢ) + eᵢ`, `E[m(X)²], E[e²] < ∞`, `E[X_K e] = 0`, measurable square-integrable bases with
`Q_K > 0` and `ζ_K(X)² ≤ ζ_K²` a.s., if `‖Q̃_K − I_K‖ →p 0` (Theorem 20.4), `ζ_K²/n → 0` and
`δ_K → 0`, then `ISE(K) = o_p(1)` (20.23). -/
theorem theorem_20_6 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0))
    (hδ : Tendsto (fun n => asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω)) atTop 0 := by
  set μ := P.map (X 0) with hμ
  set Y : ℕ → Ω → ℝ := fun i ω => m (X i ω) + e i ω with hY
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have hA : ∀ K, Assumption21 μ (b K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  set T : ℕ → Ω → ℝ := fun n ω => asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω ⬝ᵥ
    ((qXX μ (b (Kn n)))⁻¹ *ᵥ asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω) with hT
  set C := 2 * ∫ x, m x ^ 2 ∂μ + 2 * ∫ ω, e 0 ω ^ 2 ∂P with hC
  have hδm : ∀ K, asy_deltaSq μ (b K) m ≤ ∫ x, m x ^ 2 ∂μ := fun K => by
    have := (theorem_2_9_2 (hA K) _).mpr rfl 0
    simpa [mspe, asy_deltaSq, asy_rK] using this
  have hET : ∀ n, 0 < n → Integrable (T n) P ∧ ∫ ω, T n ω ∂P ≤ ζ (Kn n) ^ 2 / n * C := by
    intro n hn
    obtain ⟨hi, hb⟩ := eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn
    obtain ⟨-, h1, -, h2⟩ := asy_zetaSq_moments hX0 he2 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _)
      (hζ (Kn n))
    refine ⟨hi, hb.trans ?_⟩
    have hζ2 := sq_nonneg (ζ (Kn n))
    have hδK := hδm (Kn n)
    have hI : ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) * (asy_rK μ (b (Kn n)) m (X 0 ω) + e 0 ω) ^ 2 ∂P
        ≤ ζ (Kn n) ^ 2 * C := by nlinarith
    rw [div_mul_eq_mul_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hI (Nat.cast_nonneg n)
  have hTp : TendstoInMeasure P T atTop 0 := by
    refine asy_tendstoInMeasure_of_moment (p := 1) (V := T) (c := fun n => ζ (Kn n) ^ 2 / n * C)
      (fun n ω => ?_) ?_ ?_ (by simpa using hζn.mul_const C)
    · rw [pow_one, abs_of_nonneg (asy_ise_sub_le (hA (Kn n)) X Y n ω).1]
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hET n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hET n hn).2
  have hq := asy_tendstoInMeasure_of_dom (q := fun n ω => asy_ise μ (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X Y n ω) - asy_deltaSq μ (b (Kn n)) m) hQt hTp
    (η := 1 / 2) (c := 4) (by norm_num) (by norm_num) (Eventually.of_forall fun n ω hd => by
      obtain ⟨hT0, hq0, hle⟩ := asy_ise_sub_le (hA (Kn n)) X Y n ω
      rw [abs_of_nonneg hq0, abs_of_nonneg hT0]
      exact hle (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd))
  have hδ2 : Tendsto (fun n => asy_deltaSq μ (b (Kn n)) m) atTop (𝓝 0) := by
    have := hδ.pow 2
    simp only [asy_delta_sq] at this
    simpa using this
  have hsum := stochorder_isop_add hq (modes_tendstoInMeasure_of_tendsto_const (P := P) hδ2)
  simpa only [sub_add_cancel] using hsum

/-- Hansen, Theorems 20.4 and 20.6, pp. 719–720: under the book's proof condition
`ζ_K²K/n → 0` (with `K ≥ 1` eventually), the hypothesis `‖Q̃_K − I_K‖ →p 0` of `theorem_20_6`
holds, so `ISE(K) = o_p(1)`. -/
theorem asy_theorem_20_6_of_rate [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (hrate : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 * Kn n / n) atTop (𝓝 0))
    (hδ : Tendsto (fun n => asy_delta (P.map (X 0)) (b (Kn n)) m) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω)) atTop 0 := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  refine theorem_20_6 hXe hm hm2 he2 hbm hb2 hQ horth hζ (theorem_20_4 hX hbm hb2 hQ hζ hrate)
    ?_ hδ
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrate
  filter_upwards [hK] with n hn
  have h1 : (1 : ℝ) ≤ Kn n := by exact_mod_cast hn
  rw [mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1) (Nat.cast_nonneg _)
    |>.trans_eq (by ring)

/-- **Theorem 20.7** (Hansen, p. 721; proof p. 739), (20.24): under the hypotheses of
`theorem_20_6` (without `δ_K → 0`), with `K ≥ 1` eventually and the conditional variance bound
`σ²(x) ≤ σ̄²` in the form `E[g(X)e²] ≤ σ̄²E[g(X)]` for every measurable `g ≥ 0` with `E g(X) < ∞`,
`ISE(K) = O_p(δ_K² + K/n)`. -/
theorem theorem_20_7 [IsProbabilityMeasure P] {X : ℕ → Ω → S} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map (X 0))) (he2 : MemLp (e 0) 2 P) {b : (K : ℕ) → S → Fin K → ℝ}
    (hbm : ∀ K, Measurable (b K)) (hb2 : ∀ K j, MemLp (fun x => b K x j) 2 (P.map (X 0)))
    (hQ : ∀ K, (qXX (P.map (X 0)) (b K)).PosDef)
    (horth : ∀ K j, ∫ ω, b K (X 0 ω) j * e 0 ω ∂P = 0) {σ2 : ℝ}
    (hσ : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * ∫ ω, g (X 0 ω) ∂P) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (b K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hK : ∀ᶠ n in atTop, 0 < Kn n)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (b (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) :
    IsOp P (fun n ω => asy_ise (P.map (X 0)) (b (Kn n)) m
      (asy_betaHat (b (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω))
      (fun n => asy_deltaSq (P.map (X 0)) (b (Kn n)) m + Kn n / n) := by
  set μ := P.map (X 0) with hμ
  set Y : ℕ → Ω → ℝ := fun i ω => m (X i ω) + e i ω with hY
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have hA : ∀ K, Assumption21 μ (b K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  set a : ℕ → ℝ := fun n => asy_deltaSq μ (b (Kn n)) m + Kn n / n with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => add_nonneg (asy_deltaSq_nonneg _ _ _) (by positivity)
  set T : ℕ → Ω → ℝ := fun n ω => asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω ⬝ᵥ
    ((qXX μ (b (Kn n)))⁻¹ *ᵥ asy_score (b (Kn n)) X Y (projCoef μ (b (Kn n)) m) n ω) with hT
  have hT0 : ∀ n ω, 0 ≤ T n ω := fun n ω => (asy_ise_sub_le (hA (Kn n)) X Y n ω).1
  -- `σ̄² ≥ 0`
  have hσ0 : 0 ≤ σ2 := by
    have h1 := hσ (fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const _)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact (integral_nonneg fun ω => sq_nonneg (e 0 ω)).trans h1
  -- `E[ζ_K(X)²e²] ≤ σ̄²K`
  have hzK : ∀ K, ∫ ω, zetaSq μ (b K) (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * K := by
    intro K
    have hzm := asy_measurable_zetaSq μ (hbm K)
    have hz0 : ∀ x, 0 ≤ zetaSq μ (b K) x := fun x => regb_zetaSq_nonneg (hb2 K) x
    have hzi : Integrable (fun ω => zetaSq μ (b K) (X 0 ω)) P := by
      refine Integrable.mono' (integrable_const (ζ K ^ 2)) (hzm.comp hX0).aestronglyMeasurable ?_
      filter_upwards [hζ K] with ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (hz0 _)]
    have hEz : ∫ ω, zetaSq μ (b K) (X 0 ω) ∂P = K := by
      rw [← integral_map hX0.aemeasurable hzm.aestronglyMeasurable, ← hμ,
        regb_integral_zetaSq (hb2 K) ((isUnit_iff_isUnit_det _).mp (hQ K).isUnit),
        Fintype.card_fin]
    have := hσ _ hzm hz0 hzi
    rwa [hEz] at this
  have hTint : ∀ n, Integrable (T n) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : T 0 = fun _ => 0 := by funext ω; simp [hT, asy_score]
      rw [this]
      exact integrable_const _
    · exact (eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn).1
  set C := 2 + 2 * σ2 with hC
  have hET : ∀ᶠ n in atTop, ∫ ω, T n ω ∂P ≤ C * a n := by
    filter_upwards [eventually_gt_atTop 0, (hζn.eventually (gt_mem_nhds one_pos))] with n hn hr
    obtain ⟨-, hb⟩ := eq_20_46 hXe hm hm2 he2 (hbm _) (hb2 _) (hQ _) (horth _) (hζ (Kn n)) hn
    obtain ⟨-, -, -, h2⟩ := asy_zetaSq_moments hX0 he2 hm hm2 (hbm (Kn n)) (hb2 _) (hQ _)
      (hζ (Kn n))
    have h3 := hzK (Kn n)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hδ0 := asy_deltaSq_nonneg μ (b (Kn n)) m
    have hkn : 0 ≤ (Kn n : ℝ) / n := by positivity
    have hr0 : 0 ≤ ζ (Kn n) ^ 2 / n := by positivity
    have e1 : (n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m + 2 * (σ2 * Kn n)) =
        2 * (ζ (Kn n) ^ 2 / n) * asy_deltaSq μ (b (Kn n)) m + 2 * σ2 * ((Kn n : ℝ) / n) := by
      ring
    have h4 : (n : ℝ)⁻¹ * ∫ ω, zetaSq μ (b (Kn n)) (X 0 ω) *
        (asy_rK μ (b (Kn n)) m (X 0 ω) + e 0 ω) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * (2 * ζ (Kn n) ^ 2 * asy_deltaSq μ (b (Kn n)) m + 2 * (σ2 * Kn n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [e1] at h4
    refine hb.trans (h4.trans ?_)
    rw [ha, hC]
    nlinarith
  set U : ℕ → Ω → ℝ := fun n ω => (a n)⁻¹ * T n ω with hU
  have hU0 : ∀ n ω, 0 ≤ U n ω := fun n ω => mul_nonneg (inv_nonneg.mpr (ha0 n)) (hT0 n ω)
  have hUop : IsOpOne P U := by
    have h611 := theorem_6_11 (P := P) (Z := U) (a := fun _ => (1 : ℝ)) (δ := 1) one_pos
      (fun _ => one_pos) (fun n => by
        simp only [Real.rpow_one, Real.norm_eq_abs]
        exact ((hTint n).const_mul _).abs)
      ⟨C, ?_⟩
    · simpa [IsOp] using h611
    filter_upwards [hET, hK, eventually_gt_atTop 0] with n hn hKn hn0
    have hapos : 0 < a n := by
      have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn0)
      linarith [asy_deltaSq_nonneg μ (b (Kn n)) m]
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hU0 n _), mul_one]
    rw [hU, integral_const_mul, inv_mul_le_iff₀ hapos, mul_comm]
    exact hn
  unfold IsOp
  refine asy_isOpOne_of_dom hQt hUop (η := 1 / 2) (c := 4) (c' := 1) (by norm_num) (by norm_num)
    ?_
  filter_upwards [hK, eventually_gt_atTop 0] with n hKn hn0 ω hd
  have hapos : 0 < a n := by
    have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn0)
    linarith [asy_deltaSq_nonneg μ (b (Kn n)) m]
  obtain ⟨-, hq0, hle⟩ := asy_ise_sub_le (hA (Kn n)) X Y n ω
  have hle' := hle (by rwa [abs_of_nonneg (asy_snorm_nonneg _)] at hd)
  have hδa : asy_deltaSq μ (b (Kn n)) m ≤ a n := by
    have : (0 : ℝ) ≤ Kn n / n := by positivity
    rw [ha]; linarith
  have hδ0 := asy_deltaSq_nonneg μ (b (Kn n)) m
  rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hapos.le) (by linarith)),
    abs_of_nonneg (hU0 n ω), hU]
  have h1 : (a n)⁻¹ * asy_deltaSq μ (b (Kn n)) m ≤ 1 := by
    rw [inv_mul_le_iff₀ hapos, mul_one]; exact hδa
  have h2 : (a n)⁻¹ * (asy_ise μ (b (Kn n)) m (asy_betaHat (b (Kn n)) X Y n ω) -
      asy_deltaSq μ (b (Kn n)) m) ≤ (a n)⁻¹ * (4 * T n ω) :=
    mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hapos.le)
  nlinarith

/-- **Theorem 20.2** (Hansen, p. 717), linear splines: if `X ∈ [a, c]` almost surely and
`m ∈ C²[a, c]`, then for the linear spline basis with `N` evenly spaced knots (`K = N + 2`),
`δ_K ≤ δ*_K ≤ O(K⁻²)`. -/
theorem theorem_20_2_linear_spline {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ}
    (hac : a < c) (hA : ∀ᵐ x ∂μ, x ∈ Set.Icc a c) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.Icc a c))
    (h : ∀ N, Assumption21 μ (splineBasis 1 N (uniformKnots a c N)) m) :
    ∃ C : ℝ, ∀ N : ℕ, ((N + 2 : ℕ) : ℝ) ^ 2 *
      asy_delta μ (splineBasis 1 N (uniformKnots a c N)) m ≤ C := by
  obtain ⟨C, hC⟩ := theorem_20_1_linear_spline hac hm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hm.continuousOn
  refine ⟨C, fun N => le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hC N)⟩
  exact eq_20_14 (h N) hA ⟨|B|, abs_nonneg _, 0, fun x hx => by
    rw [dotProduct_zero, sub_zero]
    exact (hB x hx).trans (le_abs_self B)⟩

/-- Hansen, §20.12, p. 721 (proof step): `O_p(aₙ)` is preserved by enlarging the rate,
`aₙ ≤ a′ₙ` with `aₙ > 0` eventually. -/
theorem asy_isOp_mono {Z : ℕ → Ω → ℝ} {a a' : ℕ → ℝ} (hZ : IsOp P Z a)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hle : ∀ᶠ n in atTop, a n ≤ a' n) : IsOp P Z a' := by
  intro ε hε
  obtain ⟨M, -, hev⟩ := IsOpOne.exists_pos (Z := fun n ω => (a n)⁻¹ • Z n ω) hZ hε
  refine ⟨M, ?_⟩
  filter_upwards [hev, ha, hle] with n h1 h2 h3
  refine (measure_mono fun ω hω => ?_).trans h1
  have hω' : M < ‖(a' n)⁻¹ • Z n ω‖ := hω
  change M < ‖(a n)⁻¹ • Z n ω‖
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (h2.trans_le h3)] at hω'
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
  exact hω'.trans_le (mul_le_mul_of_nonneg_right (inv_anti₀ h2 h3) (norm_nonneg _))

/-- **Theorem 20.7** (Hansen, p. 721), (20.25), polynomials: if moreover `X ∈ [a, c]` a.s.,
`m ∈ C²[a, c]` (measurable), the basis is the power basis and `K → ∞`, then
`ISE(K) = O_p(K⁻⁴ + K/n)` (Theorem 20.2 with `α = 2`: `δ_K² = o(K⁻⁴)`). -/
theorem theorem_20_7_rate [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
    (hXe : RandomSample P (fun i ω => (X i ω, e i ω))) {a c : ℝ} (hac : a < c)
    (hsupp : ∀ᵐ x ∂(P.map (X 0)), x ∈ Set.Icc a c) {m : ℝ → ℝ} (hm : Measurable m)
    (hmC : ContDiffOn ℝ 2 m (Set.Icc a c)) (he2 : MemLp (e 0) 2 P)
    (hQ : ∀ K, (qXX (P.map (X 0)) (powerBasis K)).PosDef)
    (horth : ∀ K j, ∫ ω, powerBasis K (X 0 ω) j * e 0 ω ∂P = 0) {σ2 : ℝ}
    (hσ : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable (fun ω => g (X 0 ω)) P →
      ∫ ω, g (X 0 ω) * e 0 ω ^ 2 ∂P ≤ σ2 * ∫ ω, g (X 0 ω) ∂P) {ζ : ℕ → ℝ}
    (hζ : ∀ K, ∀ᵐ ω ∂P, zetaSq (P.map (X 0)) (powerBasis K) (X 0 ω) ≤ ζ K ^ 2) {Kn : ℕ → ℕ}
    (hKinf : Tendsto Kn atTop atTop)
    (hQt : TendstoInMeasure P
      (fun n ω => snorm (asy_qTilde (P.map (X 0)) (powerBasis (Kn n)) X n ω - 1)) atTop 0)
    (hζn : Tendsto (fun n : ℕ => ζ (Kn n) ^ 2 / n) atTop (𝓝 0)) :
    IsOp P (fun n ω => asy_ise (P.map (X 0)) (powerBasis (Kn n)) m
      (asy_betaHat (powerBasis (Kn n)) X (fun i ω => m (X i ω) + e i ω) n ω))
      (fun n => ((Kn n : ℝ) ^ 4)⁻¹ + Kn n / n) := by
  have hX : RandomSample P X := hXe.comp measurable_fst
  have hX0 : Measurable (X 0) := hX.measurable 0
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mpr inferInstance
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    hmC.continuousOn
  have hm2 : MemLp m 2 (P.map (X 0)) :=
    MemLp.of_bound hm.aestronglyMeasurable B (hsupp.mono fun x hx => hB x hx)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (P.map (X 0)) := fun K j =>
    regb_memLp_of_continuous hsupp (by unfold powerBasis; fun_prop)
  have hA : ∀ K, Assumption21 (P.map (X 0)) (powerBasis K) m := fun K => ⟨hm2, hb2 K, hQ K⟩
  have hK : ∀ᶠ n in atTop, 0 < Kn n := hKinf.eventually (eventually_gt_atTop 0)
  have h7 := theorem_20_7 hXe hm hm2 he2 asy_measurable_powerBasis hb2 hQ horth hσ hζ hK hQt hζn
  have h2 := ((theorem_20_2 hac hsupp (α := 2) hmC hA).2.comp hKinf).eventually
    (gt_mem_nhds one_pos)
  refine asy_isOp_mono h7 ?_ ?_
  · filter_upwards [hK, eventually_gt_atTop 0] with n hKn hn
    have : (0 : ℝ) < Kn n / n := div_pos (Nat.cast_pos.mpr hKn) (Nat.cast_pos.mpr hn)
    linarith [asy_deltaSq_nonneg (P.map (X 0)) (powerBasis (Kn n)) m]
  · filter_upwards [h2, hK] with n hn hKn
    simp only [Function.comp_apply] at hn
    have hKp : (0 : ℝ) < (Kn n : ℝ) ^ 4 := by
      have : (0 : ℝ) < Kn n := Nat.cast_pos.mpr hKn
      positivity
    have hd0 : 0 ≤ asy_delta (P.map (X 0)) (powerBasis (Kn n)) m := Real.sqrt_nonneg _
    have hsq : ((Kn n : ℝ) ^ 2 * asy_delta (P.map (X 0)) (powerBasis (Kn n)) m) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (Kn n : ℝ) ^ 2 * asy_delta (P.map (X 0)) (powerBasis (Kn n)) m := by
        positivity
      nlinarith
    rw [← asy_delta_sq]
    have h4 : asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 * (Kn n : ℝ) ^ 4 ≤ 1 := by
      nlinarith [hsq]
    have : asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 ≤ ((Kn n : ℝ) ^ 4)⁻¹ := by
      calc asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2
          = asy_delta (P.map (X 0)) (powerBasis (Kn n)) m ^ 2 * (Kn n : ℝ) ^ 4 *
              ((Kn n : ℝ) ^ 4)⁻¹ := by field_simp
        _ ≤ 1 * ((Kn n : ℝ) ^ 4)⁻¹ := by gcongr
        _ = ((Kn n : ℝ) ^ 4)⁻¹ := one_mul _
    linarith

/-! ### The optimal number of series terms (§20.12) -/

/-- Hansen, (20.25), p. 721: the ISE rate bound `K⁻⁴ + K/n` (squared bias plus variance). -/
noncomputable def asy_iseRate (n K : ℝ) : ℝ := (K ^ 4)⁻¹ + K / n

/-- Hansen, §20.12, p. 721 (proof step): if `K*⁵ = 4n` then
`K⁻⁴ + K/n − (K*⁻⁴ + K*/n) = (K − K*)²(4K³ + 3K²K* + 2KK*² + K*³)/(K⁴K*⁵)`. -/
theorem asy_iseRate_sub {n Ks K : ℝ} (hKs : 0 < Ks) (hK : 0 < K) (h5 : Ks ^ 5 = 4 * n) :
    asy_iseRate n K - asy_iseRate n Ks =
      (K - Ks) ^ 2 * (4 * K ^ 3 + 3 * K ^ 2 * Ks + 2 * K * Ks ^ 2 + Ks ^ 3) /
        (K ^ 4 * Ks ^ 5) := by
  have hn : n = Ks ^ 5 / 4 := by linarith
  subst hn
  unfold asy_iseRate
  field_simp
  ring

/-- Hansen, §20.12, p. 721: "the sequence which minimizes this bound is `K ∼ n^{1/5}`": for
`n > 0`, `K* = (4n)^{1/5}` is the unique minimiser of `K⁻⁴ + K/n` over `K > 0` (first-order
condition `4K⁻⁵ = 1/n`). -/
theorem asy_optimal_K {n : ℝ} (hn : 0 < n) :
    0 < (4 * n) ^ (1 / 5 : ℝ) ∧ ((4 * n) ^ (1 / 5 : ℝ)) ^ 5 = 4 * n ∧
      ∀ K, 0 < K → asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) ≤ asy_iseRate n K ∧
        (asy_iseRate n K = asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) → K = (4 * n) ^ (1 / 5 : ℝ)) := by
  set Ks := (4 * n) ^ (1 / 5 : ℝ) with hKsd
  have hKs : 0 < Ks := Real.rpow_pos_of_pos (by positivity) _
  have h5 : Ks ^ 5 = 4 * n := by
    rw [hKsd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨hKs, h5, fun K hK => ?_⟩
  have e := asy_iseRate_sub hKs hK h5
  have hc : 0 < 4 * K ^ 3 + 3 * K ^ 2 * Ks + 2 * K * Ks ^ 2 + Ks ^ 3 := by positivity
  have hd : 0 < K ^ 4 * Ks ^ 5 := by positivity
  refine ⟨?_, fun heq => ?_⟩
  · have : 0 ≤ asy_iseRate n K - asy_iseRate n Ks := by rw [e]; positivity
    linarith
  · rw [heq, sub_self, eq_comm, div_eq_zero_iff] at e
    rcases e with e | e
    · rcases mul_eq_zero.mp e with e | e
      · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e)
      · exact absurd e hc.ne'
    · exact absurd e hd.ne'

/-- Hansen, §20.12, p. 721: "with this choice we obtain the optimal integrated squared error
`O_p(n^{−4/5})`": at `K* = (4n)^{1/5}`, `K*⁻⁴ + K*/n = 5(4n)^{−4/5} ≤ 5n^{−4/5}`. -/
theorem asy_optimal_rate {n : ℝ} (hn : 0 < n) :
    asy_iseRate n ((4 * n) ^ (1 / 5 : ℝ)) ≤ 5 * n ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨hKs, h5, -⟩ := asy_optimal_K hn
  set Ks := (4 * n) ^ (1 / 5 : ℝ) with hKsd
  have hval : asy_iseRate n Ks = 5 / Ks ^ 4 := by
    have hn' : n = Ks ^ 5 / 4 := by linarith
    unfold asy_iseRate
    rw [hn']
    field_simp
    ring
  have h4 : Ks ^ 4 = (4 * n) ^ (4 / 5 : ℝ) := by
    rw [hKsd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hle : n ^ (4 / 5 : ℝ) ≤ Ks ^ 4 := by
    rw [h4]
    exact Real.rpow_le_rpow hn.le (by linarith) (by norm_num)
  rw [hval, Real.rpow_neg hn.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hn _) hle

/-- Hansen, §20.12, p. 721: "doubling your sample size implies a 15% increase in the optimal
number of coefficients": `K*(2n) = 2^{1/5}K*(n)` with `1.14 < 2^{1/5} < 1.15`. -/
theorem asy_optimal_K_double {n : ℝ} (hn : 0 < n) :
    (4 * (2 * n)) ^ (1 / 5 : ℝ) = 2 ^ (1 / 5 : ℝ) * (4 * n) ^ (1 / 5 : ℝ) ∧
      (1.14 : ℝ) < 2 ^ (1 / 5 : ℝ) ∧ (2 : ℝ) ^ (1 / 5 : ℝ) < 1.15 := by
  have h5 : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * (2 * n) = 2 * (4 * n) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  · by_contra h
    have := pow_le_pow_left₀ h0 (not_lt.mp h) 5
    rw [h5] at this
    norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 5
    rw [h5] at this
    norm_num at this

/-- Hansen, §20.12, p. 721: "to obtain a doubling in the optimal number of coefficients you
need to multiply the sample size by 32": `K*(32n) = 2K*(n)`. -/
theorem asy_optimal_K_mul32 {n : ℝ} (hn : 0 < n) :
    (4 * (32 * n)) ^ (1 / 5 : ℝ) = 2 * (4 * n) ^ (1 / 5 : ℝ) := by
  rw [show 4 * (32 * n) = 2 ^ 5 * (4 * n) by ring, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Hansen, Figure 20.5, p. 721: over integers `K ≥ 1`, the minimisers of `K⁻⁴ + K/n` are
`K = 2, 3, 4` for `n = 10, 30, 150` (strictly, all other `K` give a larger bound). -/
theorem asy_figure_20_5 :
    (∀ K : ℕ, 1 ≤ K → K ≠ 2 → asy_iseRate 10 2 < asy_iseRate 10 K) ∧
      (∀ K : ℕ, 1 ≤ K → K ≠ 3 → asy_iseRate 30 3 < asy_iseRate 30 K) ∧
      (∀ K : ℕ, 1 ≤ K → K ≠ 4 → asy_iseRate 150 4 < asy_iseRate 150 K) := by
  have big : ∀ (n : ℝ) (K : ℕ) (K₀ : ℕ), 0 < n → K₀ ≤ K →
      (K₀ : ℝ) / n ≤ asy_iseRate n K := by
    intro n K K₀ hn hK
    unfold asy_iseRate
    have : (K₀ : ℝ) / n ≤ K / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hK) hn.le
    have : (0 : ℝ) ≤ ((K : ℝ) ^ 4)⁻¹ := by positivity
    linarith
  refine ⟨fun K h1 h2 => ?_, fun K h1 h2 => ?_, fun K h1 h2 => ?_⟩
  · rcases (show K = 1 ∨ 3 ≤ K by omega) with rfl | h
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 10 K 3 (by norm_num) h)
      unfold asy_iseRate; norm_num
  · rcases (show K = 1 ∨ K = 2 ∨ 4 ≤ K by omega) with rfl | rfl | h
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 30 K 4 (by norm_num) h)
      unfold asy_iseRate; norm_num
  · rcases (show K = 1 ∨ K = 2 ∨ K = 3 ∨ 5 ≤ K by omega) with rfl | rfl | rfl | h
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · unfold asy_iseRate; norm_num
    · refine lt_of_lt_of_le ?_ (big 150 K 5 (by norm_num) h)
      unfold asy_iseRate; norm_num

/-! ### A concrete instance of the full error model -/

/-- Hansen, §§20.11–20.12 (example): the law of an i.i.d. sequence of pairs `(Xᵢ, eᵢ)` with `Xᵢ`
and `eᵢ` independent `U[−1, 1]`, the product `∏ (U[−1, 1] ⊗ U[−1, 1])` on `(ℝ × ℝ)^ℕ`. -/
noncomputable def asy_uniformPairs : Measure (ℕ → ℝ × ℝ) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  exact Measure.infinitePi fun _ => regb_uniform.prod regb_uniform

/-- Hansen, §§20.11–20.12 (example): the coordinates of `asy_uniformPairs` are a random sample of
pairs; `X` and `e` are each `U[−1, 1]`; the pair has the product law. -/
theorem asy_uniformPairs_props :
    IsProbabilityMeasure asy_uniformPairs ∧
      RandomSample asy_uniformPairs (fun i ω => ((ω i).1, (ω i).2)) ∧
      asy_uniformPairs.map (fun ω => ω 0) = regb_uniform.prod regb_uniform ∧
      asy_uniformPairs.map (fun ω => (ω 0).1) = regb_uniform ∧
      asy_uniformPairs.map (fun ω => (ω 0).2) = regb_uniform := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨h1, h2⟩ := randomSample_coord (regb_uniform.prod regb_uniform)
  have h0 : asy_uniformPairs.map (fun ω => ω 0) = regb_uniform.prod regb_uniform :=
    (h2 0).map_eq
  have hm0 : Measurable fun ω : ℕ → ℝ × ℝ => ω 0 := measurable_pi_apply 0
  refine ⟨by unfold asy_uniformPairs; infer_instance, h1, h0, ?_, ?_⟩
  · rw [show (fun ω : ℕ → ℝ × ℝ => (ω 0).1) = Prod.fst ∘ fun ω => ω 0 from rfl,
      ← Measure.map_map measurable_fst hm0, h0, Measure.map_fst_prod]
    simp
  · rw [show (fun ω : ℕ → ℝ × ℝ => (ω 0).2) = Prod.snd ∘ fun ω => ω 0 from rfl,
      ← Measure.map_map measurable_snd hm0, h0, Measure.map_snd_prod]
    simp

/-- Hansen, Theorems 20.6–20.7, pp. 720–721 (non-vacuity): for `Xᵢ, eᵢ` independent
`U[−1, 1]` (so `E[e | X] = 0`, `σ²(x) = 1/3 ≤ 1`), `Yᵢ = m(Xᵢ) + eᵢ` with `m ∈ C²`, the power
basis, `ζ_K = K` and `K = ⌊n^{1/4}⌋`, the error hypotheses `E[X_K e] = 0` and
`E[g(X)e²] ≤ E[g(X)]` hold, and the conclusions of Theorems 20.6 and 20.7 (20.25) follow:
`ISE(K) →p 0` and `ISE(K) = O_p(K⁻⁴ + K/n)`. -/
theorem asy_theorem_20_7_uniform {m : ℝ → ℝ} (hm : ContDiff ℝ 2 m) :
    (∀ K (j : Fin K), ∫ ω, powerBasis K (ω 0).1 j * (ω 0).2 ∂asy_uniformPairs = 0) ∧
      (∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
        Integrable (fun ω : ℕ → ℝ × ℝ => g (ω 0).1) asy_uniformPairs →
        ∫ ω, g (ω 0).1 * (ω 0).2 ^ 2 ∂asy_uniformPairs ≤
          1 * ∫ ω, g (ω 0).1 ∂asy_uniformPairs) ∧
      TendstoInMeasure asy_uniformPairs (fun n ω => asy_ise
        (asy_uniformPairs.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m
        (asy_betaHat (powerBasis (asy_Kn n)) (fun i ω => (ω i).1)
          (fun i ω => m (ω i).1 + (ω i).2) n ω)) atTop 0 ∧
      IsOp asy_uniformPairs (fun n ω => asy_ise
        (asy_uniformPairs.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m
        (asy_betaHat (powerBasis (asy_Kn n)) (fun i ω => (ω i).1)
          (fun i ω => m (ω i).1 + (ω i).2) n ω))
        (fun n => (((asy_Kn n : ℕ) : ℝ) ^ 4)⁻¹ + (asy_Kn n : ℕ) / n) := by
  have : IsProbabilityMeasure regb_uniform := regb_uniform_isProbabilityMeasure
  obtain ⟨hP, hXe, h0, hX, he⟩ := asy_uniformPairs_props
  set P := asy_uniformPairs
  have hXs : RandomSample P (fun i ω => (ω i).1) := hXe.comp measurable_fst
  have hX0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).1 := hXs.measurable 0
  have he0 : Measurable fun ω : ℕ → ℝ × ℝ => (ω 0).2 := (hXe.comp measurable_snd).measurable 0
  have hmm : Measurable m := hm.continuous.measurable
  have hsupp : ∀ᵐ x ∂(P.map fun ω => (ω 0).1), x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hX]; exact regb_uniform_ae_mem
  have hesupp : ∀ᵐ ω ∂P, (ω 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := regb_uniform_ae_mem
    rw [← he] at h
    exact ae_of_ae_map he0.aemeasurable h
  have he2 : MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).2) 2 P :=
    MemLp.of_bound he0.aestronglyMeasurable 1 (hesupp.mono fun ω hω => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr hω)
  have hb2 : ∀ K j, MemLp (fun x => powerBasis K x j) 2 (P.map fun ω => (ω 0).1) :=
    fun K j => by rw [hX]; exact regb_memLp_powerBasis_uniform K j
  have hm2 : MemLp m 2 (P.map fun ω => (ω 0).1) := by
    rw [hX]; exact regb_memLp_of_continuous regb_uniform_ae_mem hm.continuous
  have hQ : ∀ K, (qXX (P.map fun ω => (ω 0).1) (powerBasis K)).PosDef :=
    fun K => by rw [hX]; exact asy_qXX_powerBasis_uniform_posDef K
  have hζ : ∀ K, ∀ᵐ ω ∂P,
      zetaSq (P.map fun ω => (ω 0).1) (powerBasis K) (ω 0).1 ≤ (K : ℝ) ^ 2 := by
    intro K
    rw [hX]
    have h := regb_uniform_ae_mem
    rw [← hX] at h
    exact (ae_of_ae_map hX0.aemeasurable h).mono fun ω hω =>
      regb_zetaSq_powerBasis_uniform_le K hω
  -- `E[X_K e] = 0` by independence and `E[e] = 0`
  have horth : ∀ K (j : Fin K), ∫ ω, powerBasis K (ω 0).1 j * (ω 0).2 ∂P = 0 := by
    intro K j
    have hF : Measurable fun p : ℝ × ℝ => powerBasis K p.1 j * p.2 :=
      (((measurable_pi_apply j).comp (asy_measurable_powerBasis K)).comp measurable_fst).mul
        measurable_snd
    have hI := integral_map (μ := P) (φ := fun ω : ℕ → ℝ × ℝ => ω 0)
      (f := fun p : ℝ × ℝ => powerBasis K p.1 j * p.2) (measurable_pi_apply 0).aemeasurable
      hF.aestronglyMeasurable
    refine hI.symm.trans ?_
    rw [h0, integral_prod_mul (fun x => powerBasis K x j) (fun y => y), regb_integral_uniform
        (fun y => y), integral_id]
    norm_num
  have hσ : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      Integrable (fun ω : ℕ → ℝ × ℝ => g (ω 0).1) P →
      ∫ ω, g (ω 0).1 * (ω 0).2 ^ 2 ∂P ≤ 1 * ∫ ω, g (ω 0).1 ∂P := by
    intro g _ hg0 hgi
    rw [one_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by
      have := hg0 (ω 0).1; positivity) hgi (hesupp.mono fun ω hω => ?_)
    have : (ω 0).2 ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr hω
    exact mul_le_of_le_one_right (hg0 _) this
  have hKinf : Tendsto asy_Kn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have hrate := asy_Kn_rate
  have hQt := theorem_20_4 hXs asy_measurable_powerBasis hb2 hQ (ζ := fun K => (K : ℝ)) hζ hrate
  have hζn : Tendsto (fun n : ℕ => ((asy_Kn n : ℕ) : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hrate
    rcases Nat.eq_zero_or_pos (asy_Kn n) with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (asy_Kn n : ℕ) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1)
        (Nat.cast_nonneg _)
  have hA : ∀ K, Assumption21 (P.map fun ω => (ω 0).1) (powerBasis K) m :=
    fun K => ⟨hm2, hb2 K, hQ K⟩
  have h2 := theorem_20_2 (by norm_num : (-1 : ℝ) < 1) hsupp (α := 2)
    hm.contDiffOn hA
  have hδ : Tendsto (fun n => asy_delta (P.map fun ω => (ω 0).1) (powerBasis (asy_Kn n)) m)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_
      (h2.2.comp hKinf)
    filter_upwards [hKinf.eventually (eventually_gt_atTop 0)] with n hn
    have h1 : (1 : ℝ) ≤ ((asy_Kn n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h1
  refine ⟨horth, hσ, ?_, ?_⟩
  · exact theorem_20_6 hXe hmm hm2 he2 asy_measurable_powerBasis hb2 hQ horth hζ hQt hζn hδ
  · exact theorem_20_7_rate hXe (by norm_num : (-1 : ℝ) < 1) hsupp hmm hm.contDiffOn he2 hQ
      horth hσ hζ hKinf hQt hζn

/-- Hansen, (20.3), p. 708: the projection coefficient of `Y = m(X) + e` on `X_K`,
`β_K = E[X_KX_K′]⁻¹E[X_KY]` (Chapter 2's `projCoef` under `P`), equals the projection
coefficient of `m(X)` on `X_K` under the law of `X` when `E[X_K e] = 0`. -/
theorem asy_projCoef_Y [IsProbabilityMeasure P] {X0 : Ω → S} (hX0 : Measurable X0)
    {e0 : Ω → ℝ} (he2 : MemLp e0 2 P) {m : S → ℝ} (hm : Measurable m)
    (hm2 : MemLp m 2 (P.map X0)) {b : S → k → ℝ} (hbm : Measurable b)
    (hb2 : ∀ j, MemLp (fun x => b x j) 2 (P.map X0))
    (horth : ∀ j, ∫ ω, b (X0 ω) j * e0 ω ∂P = 0) :
    projCoef P (fun ω => b (X0 ω)) (fun ω => m (X0 ω) + e0 ω) = projCoef (P.map X0) b m := by
  have hbj : ∀ j, Measurable fun x => b x j := fun j => (measurable_pi_apply j).comp hbm
  have hXX : qXX P (fun ω => b (X0 ω)) = qXX (P.map X0) b := by
    ext i j
    simp only [qXX]
    exact (integral_map hX0.aemeasurable ((hbj i).mul (hbj j)).aestronglyMeasurable).symm
  have hXY : qXY P (fun ω => b (X0 ω)) (fun ω => m (X0 ω) + e0 ω) = qXY (P.map X0) b m := by
    funext i
    simp only [qXY, mul_add]
    have hbP := asy_memLp_comp hX0 (hbj i) (hb2 i)
    have hmP := asy_memLp_comp hX0 hm hm2
    have i1 : Integrable (fun ω => b (X0 ω) i * m (X0 ω)) P := hbP.integrable_mul hmP
    have i2 : Integrable (fun ω => b (X0 ω) i * e0 ω) P := hbP.integrable_mul he2
    rw [integral_add i1 i2, horth i, add_zero]
    exact (integral_map hX0.aemeasurable ((hbj i).mul hm).aestronglyMeasurable).symm
  rw [projCoef, projCoef, hXX, hXY]

end Hansen.SeriesRegression
