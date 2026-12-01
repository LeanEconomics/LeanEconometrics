/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.AlmostSure

/-!
# AR(p) and ARMA(p, q) processes (Hayashi §6.2, pp. 375–382; Hansen §§14.22, 14.25, 14.27,
pp. 466–476)

For white noise `ε` and a lag polynomial `φ(L) = 1 − φ₁L − ⋯ − φ_pL^p` satisfying the stability
condition (6.1.18), the ARMA equation (Hayashi (6.2.9); Hansen (14.43))
`y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + ε_t + θ₁ε_{t−1} + ⋯ + θ_qε_{t−q}`
has a unique covariance-stationary solution, the MA(∞) `y_t = μ + ψ(L)ε_t` with
`ψ(L) = φ(L)⁻¹θ(L)` and `μ = c/φ(1)`.

* Hayashi, **Proposition 6.5** (p. 381): (a) existence and uniqueness of the
  covariance-stationary solution, with geometrically bounded (absolutely summable) `ψ`
  (`prop_6_5_a`); (b) `μ = φ(1)⁻¹c` (`prop_6_5_b`); (c) the autocovariances are bounded by a
  geometrically declining sequence and absolutely summable (`prop_6_5_c`). **Proposition 6.4**
  (p. 379) is the case `q = 0` (`prop_6_4_a`, `prop_6_4_b`, `prop_6_4_c`).
  Existence applies `φ(L)` to `ψ(L)ε̃` and uses (6.1.13) with `φ(L)φ(L)⁻¹θ(L) = θ(L)`; uniqueness
  applies `φ(L)⁻¹` to the equation, exactly Hayashi's argument (p. 376 for AR(1), p. 380). Review
  Question 6.2.3: the stability condition gives `φ(1) ≠ 0` (`arma_phi_one_ne_zero`), and every
  covariance-stationary solution has mean `c/φ(1)` (`arma_mean_of_solution`).
* Hansen, **Theorems 14.21, 14.23 and 14.25** (pp. 468, 474, 476): if `e_t` is strictly stationary
  and ergodic white noise, the series `μ + Σ_j b_j e_{t−j}` converges absolutely almost surely,
  is strictly stationary and ergodic, solves the AR(1)/AR(p)/ARMA equation almost surely, and is
  almost surely the mean-square solution (`theorem_14_21`, `theorem_14_23`, `theorem_14_25`).
  With i.i.d. innovations this is Hayashi's p. 102 claim that an AR(1) driven by independent
  white noise is ergodic stationary (`arma_ar1_iid`).
* AR(1) moments, Hayashi (6.2.2), (6.2.5), and Hansen p. 468: `ψ_j = φ^j`,
  `γ_j = φ^jσ²/(1 − φ²)`, `ρ_j = φ^j` (`eq_6_2_5`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Finite filters -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A filter of finite length is a finite sum. -/
theorem arma_linFilt_eq_sum {h : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → h k = 0) (X : ℤ → E)
    (t : ℤ) : linFilt h X t = ∑ k ∈ Finset.range N, h k • X (t - k) := by
  rw [linFilt]
  exact tsum_eq_sum fun k hk => by
    rw [hN k (by simpa using hk), zero_smul]

/-- A filter of finite length is absolutely summable. -/
theorem arma_summable_of_finite {h : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → h k = 0) :
    Summable fun k => |h k| :=
  summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
    rw [hN k (by simpa using hk), abs_zero]

/-- The unit filter is the identity: `1·X_t = X_t`. -/
theorem arma_linFilt_one (X : ℤ → E) (t : ℤ) : linFilt filtOne X t = X t := by
  rw [arma_linFilt_eq_sum (N := 1) (fun k hk => by simp [filtOne, show k ≠ 0 by omega])]
  simp [filtOne]

/-- `1 · b(L) = b(L)` for convolution. -/
theorem arma_conv_one_left (b : ℕ → ℝ) : filtConv filtOne b = b := by
  funext j
  rw [← filt_coeff_mul, filt_mk_one, one_mul, PowerSeries.coeff_mk]

/-- The AR polynomial has finite length `p + 1`. -/
theorem arma_arLag_zero {p : ℕ} {φ : ℕ → ℝ} {k : ℕ} (hk : p + 1 ≤ k) : arLag p φ k = 0 := by
  simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]

/-- The MA polynomial has finite length `q + 1`. -/
theorem arma_maLag_zero {q : ℕ} {θ : ℕ → ℝ} {k : ℕ} (hk : q + 1 ≤ k) : maLag q θ k = 0 := by
  simp [maLag, show k ≠ 0 by omega, show ¬ k ≤ q by omega]

/-- The MA polynomial of order `0` is the unit filter. -/
theorem arma_maLag_zero_eq (θ : ℕ → ℝ) : maLag 0 θ = filtOne := by
  funext j
  by_cases h : j = 0
  · simp [maLag, filtOne, h]
  · simp [maLag, filtOne, h, show ¬ j ≤ 0 by omega]

/-- `Σ_{i=1}^p f(i) = Σ_{i<p} f(i + 1)`. -/
theorem arma_sum_Icc (f : ℕ → ℂ) (p : ℕ) :
    ∑ i ∈ Finset.Icc 1 p, f i = ∑ i ∈ Finset.range p, f (i + 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Hayashi, **Review Question 6.2.3** (p. 386), first part: under the stability condition
`φ(1) = 1 − φ₁ − ⋯ − φ_p ≠ 0` (`z = 1` is not a root, as `|1| = 1`). -/
theorem arma_phi_one_ne_zero {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) :
    1 - ∑ i ∈ Finset.range p, φ (i + 1) ≠ 0 := by
  intro h
  have h1 := hst 1 (by
    rw [arma_sum_Icc (fun i => (φ i : ℂ) * 1 ^ i)]
    simp only [one_pow, mul_one]
    exact_mod_cast h)
  simp at h1

/-- The ARMA coefficients `ψ(L) = φ(L)⁻¹θ(L)` (Hayashi (6.2.10); Hansen (14.41) for `q = 0`). -/
noncomputable def armaCoeff (p q : ℕ) (φ θ : ℕ → ℝ) : ℕ → ℝ :=
  filtConv (filtInv (arLag p φ)) (maLag q θ)

/-- `φ(L)ψ(L) = θ(L)`. -/
theorem arma_conv_arLag_coeff (p q : ℕ) (φ θ : ℕ → ℝ) :
    filtConv (arLag p φ) (armaCoeff p q φ θ) = maLag q θ := by
  rw [armaCoeff, ← filt_conv_assoc, eq_6_1_14 (by simp [arLag]), arma_conv_one_left]

/-- `φ(L)⁻¹θ(L)` composed: `φ(L)⁻¹(φ(L)) = 1`. -/
theorem arma_conv_inv_arLag (p : ℕ) (φ : ℕ → ℝ) :
    filtConv (filtInv (arLag p φ)) (arLag p φ) = filtOne :=
  eq_6_1_15a (by simp [arLag])

/-- The ARMA coefficients are absolutely summable under the stability condition. -/
theorem arma_summable_coeff {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) :
    Summable fun k => |armaCoeff p q φ θ k| := by
  obtain ⟨A, b, -, -, -, -, h⟩ := filt_arma_geom (q := q) (θ := θ) hst
  exact h

/-! ### The `L²` solution (Propositions 6.4 and 6.5) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The representative of a finite filter applied to a family in `L²`. -/
theorem arma_coe_sum (V : ℤ → Lp ℝ 2 P) (h : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    (⇑(∑ k ∈ Finset.range N, h k • V (t - k)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range N, h k * V (t - k) ω := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, (h k • V (t - k) : Lp ℝ 2 P) ω = h k * V (t - k) ω := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (h k) (V (t - k))] with ω h1
    rw [h1, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun k => h k • V (t - k)), hall]
    with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

/-- The AR operator in deviation form: `Σ_{k ≤ p} a_k z_{t−k} = z_t − Σ_{i=1}^p φ_i z_{t−i}`. -/
theorem arma_arLag_sum (p : ℕ) (φ : ℕ → ℝ) (z : ℤ → ℝ) (t : ℤ) :
    ∑ k ∈ Finset.range (p + 1), arLag p φ k * z (t - k) =
      z t - ∑ i ∈ Finset.range p, φ (i + 1) * z (t - (i + 1 : ℕ)) := by
  rw [Finset.sum_range_succ']
  have h1 : ∀ k ∈ Finset.range p, arLag p φ (k + 1) * z (t - ↑(k + 1)) =
      -(φ (k + 1) * z (t - ↑(k + 1))) := by
    intro k hk
    have := Finset.mem_range.1 hk
    simp [arLag, show k + 1 ≤ p by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
  simp [arLag]
  ring

/-- The ARMA equation (Hayashi (6.2.9), Hansen (14.43)) holding almost surely at every date:
`y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + θ₀ε_t + ⋯ + θ_qε_{t−q}` with `θ₀ = 1`. -/
def IsARMASolution (P : Measure Ω) (p q : ℕ) (φ θ : ℕ → ℝ) (c : ℝ) (ε y : ℤ → Ω → ℝ) :
    Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P, y t ω = c + ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω +
    ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω

/-- Hayashi, **Review Question 6.2.3** (p. 386), second part: a covariance-stationary solution of
the ARMA equation has mean `c/φ(1)` (take expectations and use stationarity). -/
theorem arma_mean_of_solution {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ}
    {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) {c : ℝ} (hy : IsCovStationary P y)
    (hsol : IsARMASolution P p q φ θ c ε y) (t : ℤ) :
    ∫ ω, y t ω ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) := by
  set m := ∫ ω, y 0 ω ∂P with hm
  have hφ := arma_phi_one_ne_zero hst
  have hyi : ∀ s, Integrable (y s) P := fun s => (hy.1 s).integrable one_le_two
  have hεi : ∀ s, Integrable (ε s) P := fun s => (hwn.1.1 s).integrable one_le_two
  have i1 : Integrable (fun ω => ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω) P :=
    integrable_finsetSum _ fun i _ => (hyi _).const_mul _
  have i2 : Integrable (fun ω => ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω) P :=
    integrable_finsetSum _ fun j _ => (hεi _).const_mul _
  have heq := integral_congr_ae (hsol t)
  rw [integral_add (f := fun ω => c + ∑ i ∈ Finset.range p, φ (i + 1) * y (t - (i + 1 : ℕ)) ω)
    ((integrable_const c).add i1) i2, integral_add (integrable_const c) i1,
    integral_const, integral_finsetSum _ fun i _ => (hyi _).const_mul _,
    integral_finsetSum _ fun j _ => (hεi _).const_mul _] at heq
  simp only [integral_const_mul, hwn.2.1, mul_zero, Finset.sum_const_zero, add_zero,
    probReal_univ, smul_eq_mul, one_mul] at heq
  have hmy : ∀ s, ∫ ω, y s ω ∂P = m := fun s => hy.2.1 s
  simp only [hmy] at heq
  rw [hmy t, eq_div_iff hφ, ← Finset.sum_mul] at *
  linarith

/-- The ARMA(p, 0) coefficients are those of `φ(L)⁻¹`. -/
theorem arma_coeff_ar (p : ℕ) (φ θ : ℕ → ℝ) : armaCoeff p 0 φ θ = filtInv (arLag p φ) := by
  rw [armaCoeff, arma_maLag_zero_eq, filt_conv_comm, arma_conv_one_left]

/-- Hayashi, **Proposition 6.5(a)** (p. 381): under the stability condition the ARMA(p, q)
equation has a covariance-stationary solution, the MA(∞) `y_t = μ + ψ(L)ε_t` with
`ψ(L) = φ(L)⁻¹θ(L)` bounded by a geometrically declining sequence and `μ = c/φ(1)`, and it is
the unique covariance-stationary solution (up to almost sure equality at each date). -/
theorem prop_6_5_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    (∃ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ b < 1 ∧ ∀ j, |armaCoeff p q φ θ j| ≤ A * b ^ j) ∧
      IsCovStationary P (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (armaCoeff p q φ θ) ε hwn.1.1) ∧
      IsARMASolution P p q φ θ c ε (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (armaCoeff p q φ θ) ε hwn.1.1) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y → IsARMASolution P p q φ θ c ε y →
        ∀ t, y t =ᵐ[P] maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
          (armaCoeff p q φ θ) ε hwn.1.1 t := by
  set φ1 := 1 - ∑ i ∈ Finset.range p, φ (i + 1) with hφ1
  have hφ := arma_phi_one_ne_zero hst
  set μ := c / φ1 with hμ
  have hμc : μ * φ1 = c := by rw [hμ]; exact div_mul_cancel₀ c hφ
  set ψ := armaCoeff p q φ θ with hψdef
  obtain ⟨A, b, hA, hb0, hb1, hbd, hψ0⟩ := filt_arma_geom (q := q) (θ := θ) hst
  have hψ : Summable fun k => |ψ k| := hψ0
  set V := centLift P ε hwn.1.1 with hV
  have hVb : ∀ s, ‖V s‖ ≤ √(autocov P ε 0) := fun s => (linproc_norm_centLift hwn.1 s).le
  have hsumA : Summable fun k => |arLag p φ k| :=
    arma_summable_of_finite (N := p + 1) fun k hk => arma_arLag_zero hk
  have hsumθ : Summable fun k => |maLag q θ k| :=
    arma_summable_of_finite (N := q + 1) fun k hk => arma_maLag_zero hk
  have hinv : Summable fun k => |filtInv (arLag p φ) k| := (prop_6_3 hst).choose_spec.choose_spec
    |>.2.2.2.2
  have hε0 : ∫ ω, ε 0 ω ∂P = 0 := hwn.2.1 0
  -- the right-hand side `θ(L)ε_t`
  have hθV : ∀ t, (⇑(linFilt (maLag q θ) V t) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ j ∈ Finset.range (q + 1), maLag q θ j * ε (t - j) ω := by
    intro t
    rw [arma_linFilt_eq_sum (N := q + 1) (fun k hk => arma_maLag_zero hk)]
    filter_upwards [linproc_coe_partial hwn.1.1 (maLag q θ) t (q + 1)] with ω hω
    rw [hω, hε0]
    simp
  -- the AR operator on a family in `L²`
  have hAR : ∀ (W : ℤ → Lp ℝ 2 P) (t : ℤ), (⇑(linFilt (arLag p φ) W t) : Ω → ℝ) =ᵐ[P]
      fun ω => W t ω - ∑ i ∈ Finset.range p, φ (i + 1) * W (t - (i + 1 : ℕ)) ω := by
    intro W t
    rw [arma_linFilt_eq_sum (N := p + 1) (fun k hk => arma_arLag_zero hk)]
    filter_upwards [arma_coe_sum W (arLag p φ) t (p + 1)] with ω hω
    rw [hω]
    exact arma_arLag_sum p φ (fun r => W r ω) t
  -- existence
  have hZ : ∀ t, linFilt (arLag p φ) (linFilt ψ V) t = linFilt (maLag q θ) V t := by
    intro t
    rw [eq_6_1_13 hsumA hψ hVb t, hψdef, arma_conv_arLag_coeff]
  have hexist : IsARMASolution P p q φ θ c ε (maInf P μ ψ ε hwn.1.1) := by
    intro t
    have h1 := hAR (linFilt ψ V) t
    rw [hZ t] at h1
    filter_upwards [h1, hθV t] with ω h1 h2
    rw [h2] at h1
    simp only [maInf]
    have e : ∑ i ∈ Finset.range p, φ (i + 1) * (μ + linFilt ψ V (t - (i + 1 : ℕ)) ω) =
        μ * (1 - φ1) + ∑ i ∈ Finset.range p, φ (i + 1) * linFilt ψ V (t - (i + 1 : ℕ)) ω := by
      rw [hφ1, sub_sub_cancel, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← hV]
    linear_combination -h1 + hμc
  refine ⟨⟨A, b, hA, hb0, hb1, hbd⟩, (prop_6_1_a hwn hψ μ).1, hexist, fun y hy hsol t => ?_⟩
  -- uniqueness
  have hm : ∫ ω, y 0 ω ∂P = μ := arma_mean_of_solution hwn hst hy hsol 0
  set X := centLift P y hy.1 with hX
  have hXb : ∀ s, ‖X s‖ ≤ √(autocov P y 0) := fun s => (linproc_norm_centLift hy s).le
  have hXae : ∀ r, (X r : Ω → ℝ) =ᵐ[P] fun ω => y r ω - ∫ ω, y 0 ω ∂P := fun r =>
    linproc_centLift_ae hy.1 r
  have hkey : ∀ s, linFilt (arLag p φ) X s = linFilt (maLag q θ) V s := by
    intro s
    refine Lp.ext ?_
    filter_upwards [hAR X s, hθV s, hsol s, ae_all_iff.2 hXae] with ω h1 h2 h3 h4
    rw [h1, h2, h4 s]
    simp only [h4, hm]
    rw [h3]
    have e : ∑ i ∈ Finset.range p, φ (i + 1) * (y (s - (i + 1 : ℕ)) ω - μ) =
        ∑ i ∈ Finset.range p, φ (i + 1) * y (s - (i + 1 : ℕ)) ω - μ * (1 - φ1) := by
      rw [hφ1, sub_sub_cancel, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linear_combination -hμc
  have hXt : X t = linFilt ψ V t := by
    calc X t = linFilt filtOne X t := (arma_linFilt_one X t).symm
      _ = linFilt (filtConv (filtInv (arLag p φ)) (arLag p φ)) X t := by
          rw [arma_conv_inv_arLag]
      _ = linFilt (filtInv (arLag p φ)) (linFilt (arLag p φ) X) t :=
          (eq_6_1_13 hinv hsumA hXb t).symm
      _ = linFilt (filtInv (arLag p φ)) (linFilt (maLag q θ) V) t := by
          rw [show linFilt (arLag p φ) X = linFilt (maLag q θ) V from funext hkey]
      _ = linFilt ψ V t := by rw [eq_6_1_13 hinv hsumθ hVb t]; rfl
  filter_upwards [hXae t] with ω h1
  have h3 : X t ω = linFilt ψ V t ω := by rw [hXt]
  simp only [maInf]
  rw [← h3, h1, hm]
  ring

/-- Hayashi, **Proposition 6.5(b)** (p. 381), (6.2.11): the mean of the ARMA process is
`μ = φ(1)⁻¹c`. -/
theorem prop_6_5_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℤ) :
    ∫ ω, maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))) (armaCoeff p q φ θ) ε hwn.1.1 t ω
      ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) :=
  (linproc_ma_core hwn _ (linproc_summable_centLift hwn.1 (arma_summable_coeff hst))).2.2.1 t

/-- Hayashi, **Proposition 6.5(c)** (p. 381): the autocovariances of the ARMA process are
bounded by a geometrically declining sequence, `|γ_j| ≤ C bʲ`, and are absolutely summable. -/
theorem prop_6_5_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (μ : ℝ) :
    (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ b < 1 ∧ ∀ j : ℕ,
      |autocov P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) j| ≤ C * b ^ j) ∧
      Summable fun j : ℕ => |autocov P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) j| := by
  obtain ⟨A, b, hA, hb0, hb1, hbd0, hψ0⟩ := filt_arma_geom (q := q) (θ := θ) hst
  have hψ : Summable fun k => |armaCoeff p q φ θ k| := hψ0
  have hbd : ∀ j, |armaCoeff p q φ θ j| ≤ A * b ^ j := hbd0
  refine ⟨⟨autocov P ε 0 * (A * A * (1 - b ^ 2)⁻¹), b, ?_, hb0, hb1, fun j => ?_⟩,
    prop_6_1_c hwn hψ μ⟩
  · have hσ := linproc_wn_var_nonneg hwn
    have : 0 < 1 - b ^ 2 := by nlinarith
    positivity
  have hσ := linproc_wn_var_nonneg hwn
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun k : ℕ => A * A * b ^ j * (b ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hb2).mul_left _
  have hle : ∀ k, |armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k| ≤
      A * A * b ^ j * (b ^ 2) ^ k := by
    intro k
    rw [abs_mul]
    calc |armaCoeff p q φ θ (j + k)| * |armaCoeff p q φ θ k| ≤ (A * b ^ (j + k)) * (A * b ^ k) :=
          mul_le_mul (hbd _) (hbd _) (abs_nonneg _) (by positivity)
      _ = A * A * b ^ j * (b ^ 2) ^ k := by ring
  rw [(prop_6_1_b hwn hψ μ).2 j, abs_mul, abs_of_nonneg hσ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  calc |∑' k : ℕ, armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k|
      ≤ ∑' k : ℕ, |armaCoeff p q φ θ (j + k) * armaCoeff p q φ θ k| :=
        linproc_abs_tsum_le (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hgeom)
    _ ≤ ∑' k : ℕ, A * A * b ^ j * (b ^ 2) ^ k :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hgeom)
          hgeom
    _ = A * A * (1 - b ^ 2)⁻¹ * b ^ j := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hb2]
        ring

/-- Hayashi, **Proposition 6.4(a)** (p. 379), and Hansen (14.41): under the stability condition
the AR(p) equation `y_t = c + φ₁y_{t−1} + ⋯ + φ_py_{t−p} + ε_t` has the unique
covariance-stationary solution `y_t = μ + ψ(L)ε_t`, `ψ(L) = φ(L)⁻¹` geometrically bounded. -/
theorem prop_6_4_a {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) :
    (∃ A b : ℝ, 0 < A ∧ 0 < b ∧ b < 1 ∧ ∀ j, |filtInv (arLag p φ) j| < A * b ^ j) ∧
      IsCovStationary P (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (filtInv (arLag p φ)) ε hwn.1.1) ∧
      IsARMASolution P p 0 φ 0 c ε (maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
        (filtInv (arLag p φ)) ε hwn.1.1) ∧
      ∀ y : ℤ → Ω → ℝ, IsCovStationary P y → IsARMASolution P p 0 φ 0 c ε y →
        ∀ t, y t =ᵐ[P] maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
          (filtInv (arLag p φ)) ε hwn.1.1 t := by
  obtain ⟨-, h2, h3, h4⟩ := prop_6_5_a (q := 0) (θ := 0) hwn hst c
  rw [arma_coeff_ar] at h2 h3 h4
  obtain ⟨A, b, hA, hb0, hb1, hbd, -⟩ := prop_6_3 hst
  exact ⟨⟨A, b, hA, hb0, hb1, hbd⟩, h2, h3, h4⟩

/-- Hayashi, **Proposition 6.4(b)** (p. 379), (6.2.8): `μ = φ(1)⁻¹c`. -/
theorem prop_6_4_b {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (c : ℝ) (t : ℤ) :
    ∫ ω, maInf P (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1))) (filtInv (arLag p φ)) ε hwn.1.1 t
      ω ∂P = c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) := by
  have h := prop_6_5_b (q := 0) (θ := 0) hwn hst c t
  rwa [arma_coeff_ar] at h

/-- Hayashi, **Proposition 6.4(c)** (p. 379): the AR(p) autocovariances are bounded by a
geometrically declining sequence and absolutely summable. -/
theorem prop_6_4_c {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p : ℕ} {φ : ℕ → ℝ}
    (hst : IsStableAR p φ) (μ : ℝ) :
    (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ b < 1 ∧ ∀ j : ℕ,
      |autocov P (maInf P μ (filtInv (arLag p φ)) ε hwn.1.1) j| ≤ C * b ^ j) ∧
      Summable fun j : ℕ => |autocov P (maInf P μ (filtInv (arLag p φ)) ε hwn.1.1) j| := by
  have h := prop_6_5_c (q := 0) (θ := 0) hwn hst μ
  rwa [arma_coeff_ar] at h

/-! ### Almost-sure representations (Hansen Theorems 14.21, 14.23, 14.25) -/

omit [IsProbabilityMeasure P] in
/-- An ARMA solution is preserved by almost sure equality at every date. -/
theorem arma_solution_congr {ε y y' : ℤ → Ω → ℝ} {p q : ℕ} {φ θ : ℕ → ℝ} {c : ℝ}
    (h : ∀ t, y t =ᵐ[P] y' t) (hsol : IsARMASolution P p q φ θ c ε y') :
    IsARMASolution P p q φ θ c ε y := by
  intro t
  filter_upwards [hsol t, h t, ae_all_iff.2 fun i : ℕ => h (t - (i + 1 : ℕ))] with ω h1 h2 h3
  rw [h2, h1]
  simp only [h3]

/-- The a.s. linear process driven by stationary ergodic white noise: absolutely convergent
almost surely, strictly stationary and ergodic (Hansen Theorems 14.3, 14.6), and almost surely
equal to the mean-square MA(∞) of Proposition 6.1. -/
theorem arma_as_linear {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (μ : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |ψ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => μ + asFilt ψ ε t ω) ∧
      IsErgodicProc P (fun t ω => μ + asFilt ψ ε t ω) ∧
      ∀ t, (fun ω => μ + asFilt ψ ε t ω) =ᵐ[P] maInf P μ ψ ε hwn.1.1 t := by
  have hφ : Measurable fun z : ℕ → ℝ => μ + ∑' j, ψ j * z j :=
    measurable_const.add (as_measurable_coeff ψ)
  obtain ⟨h1, h2⟩ := theorem_14_5 hε hst herg hφ
  have hsum := (theorem_14_3 hε hst ((hwn.1.1 0).integrable one_le_two) hψ).1
  refine ⟨hsum, h1, h2, fun t => ?_⟩
  obtain ⟨hcs, hms⟩ := prop_6_1_a hwn hψ μ
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => μ + ∑ k ∈ Finset.range n, ψ k * ε (t - k) ω) atTop
      (𝓝 (μ + asFilt ψ ε t ω)) := by
    filter_upwards [hsum t] with ω hω
    exact tendsto_const_nhds.add (hω.of_abs.hasSum.tendsto_sum_nat)
  refine as_ae_eq_of_ms (fun n => (measurable_const.add (Finset.measurable_fun_sum _
    fun k _ => measurable_const.mul (hε _))).aestronglyMeasurable)
    (hcs.1 t).aestronglyMeasurable hae (hms t) fun n => ?_
  exact ((memLp_const μ).add (memLp_finsetSum _ fun k _ =>
    (hwn.1.1 _).const_mul _)).sub (hcs.1 t) |>.integrable_sq

/-- Hansen, **Theorem 14.25** (p. 476): if `e_t` is strictly stationary and ergodic white noise
and all roots of `α(z)` lie outside the unit circle, the ARMA(p, q) process
`Y_t = μ + b(L)e_t` (`b(L) = α(L)⁻¹θ(L)`, `μ = α₀/α(1)`) converges absolutely almost surely,
is strictly stationary and ergodic, solves the ARMA equation almost surely, and is almost surely
the covariance-stationary solution of Proposition 6.5; `b_j = O(j^p λ^j)` with
`Σ|b_j| < ∞` (`filt_arma_bound`, `arma_summable_coeff`). -/
theorem theorem_14_25 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |armaCoeff p q φ θ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) ∧
      IsARMASolution P p q φ θ c ε (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (armaCoeff p q φ θ) ε t ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := arma_as_linear hε hstat herg hwn (arma_summable_coeff
    (q := q) (θ := θ) hst) (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))
  exact ⟨h1, h2, h3, arma_solution_congr h4 (prop_6_5_a hwn hst c).2.2.1⟩

/-- Hansen, **Theorem 14.23** (p. 474): if `e_t` is strictly stationary and ergodic white noise
and all roots of `α(z)` lie outside the unit circle, the AR(p) process `Y_t = μ + α(L)⁻¹e_t`
is absolutely convergent, strictly stationary and ergodic, and solves the AR(p) equation. -/
theorem theorem_14_23 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {p : ℕ} {φ : ℕ → ℝ} (hst : IsStableAR p φ) (c : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |filtInv (arLag p φ) j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) ∧
      IsARMASolution P p 0 φ 0 c ε (fun t ω => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
        asFilt (filtInv (arLag p φ)) ε t ω) := by
  have h := theorem_14_25 (q := 0) (θ := 0) hε hstat herg hwn hst c
  rwa [arma_coeff_ar] at h

/-- `|φ| < 1` is the stability condition for `1 − φz`. -/
theorem arma_stable_ar1 {φ : ℝ} (h : |φ| < 1) : IsStableAR 1 fun _ => φ := by
  intro z hz
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at hz
  have hφ0 : (φ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_zero] at hz
    exact one_ne_zero hz
  have hz' : z = (φ : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination -hz)
  rw [hz', norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact one_lt_inv₀ (abs_pos.2 (by exact_mod_cast hφ0)) |>.2 h

/-- Hansen, **Theorem 14.21** (p. 468), and Hayashi (6.2.2): if `e_t` is strictly stationary and
ergodic white noise and `|α₁| < 1`, the AR(1) process has the convergent representation
`Y_t = μ + Σ_j α₁^j e_{t−j}` with `μ = α₀/(1 − α₁)`; it is strictly stationary and ergodic and
solves `Y_t = α₀ + α₁Y_{t−1} + e_t` almost surely. -/
theorem theorem_14_21 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {α₀ α₁ : ℝ} (h1 : |α₁| < 1) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ => |α₁ ^ j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω) ∧
      IsErgodicProc P (fun t ω => α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω) ∧
      ∀ t, ∀ᵐ ω ∂P, α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε t ω =
        α₀ + α₁ * (α₀ / (1 - α₁) + asFilt (fun j => α₁ ^ j) ε (t - 1) ω) + ε t ω := by
  obtain ⟨h1', h2, h3, h4⟩ := theorem_14_23 hε hstat herg hwn (arma_stable_ar1 h1) α₀
  rw [eq_6_1_20] at h1' h2 h3 h4
  simp only [Finset.range_one, Finset.sum_singleton] at h2 h3 h4
  refine ⟨h1', h2, h3, fun t => ?_⟩
  filter_upwards [h4 t] with ω hω
  simpa [maLag] using hω

/-- Hayashi, p. 102 (deferred from pass 1): an AR(1) with `|φ| < 1` driven by independent white
noise is ergodic stationary (the innovations are i.i.d., `as_iid_int`, and Theorem 14.21
applies). -/
theorem arma_ar1_iid {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε) {c φ : ℝ}
    (h1 : |φ| < 1) :
    IsStrictlyStationary P (fun t ω => c / (1 - φ) + asFilt (fun j => φ ^ j) ε t ω) ∧
      IsErgodicProc P (fun t ω => c / (1 - φ) + asFilt (fun j => φ ^ j) ε t ω) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  obtain ⟨-, h2, h3, -⟩ := theorem_14_21 (α₀ := c) hε hst herg hwn h1
  exact ⟨h2, h3⟩

/-- Hayashi, **(6.2.5)** (p. 378), and Hansen's AR(1) moments (p. 468): for `|φ| < 1` the AR(1)
process `y_t = μ + Σ φ^j ε_{t−j}` has `γ_j = φ^j σ²/(1 − φ²)` and, if `σ² > 0`, `ρ_j = φ^j`. -/
theorem eq_6_2_5 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (h1 : |φ| < 1) (μ : ℝ)
    (j : ℕ) :
    autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
        φ ^ j * autocov P ε 0 / (1 - φ ^ 2) ∧
      (0 < autocov P ε 0 → autocorr P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j = φ ^ j) := by
  have hψ : Summable fun k => |φ ^ k| := by
    simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) h1
  have hφ2 : φ ^ 2 < 1 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hγ : ∀ j : ℕ, autocov P (maInf P μ (fun k => φ ^ k) ε hwn.1.1) j =
      φ ^ j * autocov P ε 0 / (1 - φ ^ 2) := by
    intro j
    rw [(prop_6_1_b hwn hψ μ).2 j]
    have e : ∑' k : ℕ, φ ^ (j + k) * φ ^ k = φ ^ j * ∑' k : ℕ, (φ ^ 2) ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    rw [e, tsum_geometric_of_lt_one (sq_nonneg φ) hφ2]
    field_simp
  refine ⟨hγ j, fun hσ => ?_⟩
  rw [autocorr, hγ j]
  have h0 := hγ 0
  simp only [Nat.cast_zero, pow_zero, one_mul] at h0
  rw [h0]
  have : 0 < 1 - φ ^ 2 := by linarith
  field_simp

end Econometrics.ErgodicStationary
