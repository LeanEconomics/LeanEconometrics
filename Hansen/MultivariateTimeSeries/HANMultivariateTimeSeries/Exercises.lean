/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.Structural
import HANMultivariateTimeSeries.Predictive

/-!
# Exercises (Hansen §15.32, pp. 545–548)

Bruce E. Hansen, *Econometrics* (2022), Exercises 15.1–15.12, 15.17, 15.18 and 15.20 (the
analytic parts).

* 15.1–15.2 stability: an eigenvalue of a real `2 × 2` matrix solves its characteristic quadratic
  (`ex15_eig_two`), and a real monic quadratic `μ² + pμ + r` has all roots in the open unit disc
  when `r < 1` and `|p| < 1 + r` (`ex15_quad_stable`). Hence (a) and (c) are stable
  (`exercise_15_1_a`, eigenvalues `0.9, 0.5`: `exercise_15_1_a_eigen`; `exercise_15_1_c`,
  eigenvalues `0.8 ± 0.4i`) and the VAR(1) solutions are strictly stationary and ergodic
  (`exercise_15_1_a_stationary`, `exercise_15_1_c_stationary`, Theorem 15.6); (b) has the
  eigenvalue `1.2` (`exercise_15_1_b`). For 15.2 the companion eigenvalues solve
  `(μ² − 0.5μ − 0.3)(μ² − 0.1μ − 0.5) = 0` (`exercise_15_2`), so the VAR(2) is stationary
  (`exercise_15_2_stationary`).
* 15.3 `Y_t = (A + B)Y_{t−1} − BAY_{t−2} + e_t` (`exercise_15_3`); 15.4 diagonal lag matrices
  (`exercise_15_4`) and diagonal error covariance (`exercise_15_4_cov`); 15.5 `Θ_h = A^h`
  (`exercise_15_5`); 15.6 `Θ_1, …, Θ_4` of a VAR(2) (`exercise_15_6`); 15.7 the companion form
  (`exercise_15_7_companion`) and `IRF(h) = S′F^hS = Θ_h` (`exercise_15_7_irf`).
* 15.8–15.9 Granger non-causality in a VAR(2) (`ex15_noGrangerCause`): `Y_j ↛ Y_i` iff
  `(A_1)_{ij} = (A_2)_{ij} = 0` (`exercise_15_8`), both directions iff `A_1, A_2` diagonal
  (`exercise_15_9`); 15.10 the parameter counts (`exercise_15_10`).
* 15.11 `chol(Σ̂)` by recursive least squares: the regression coefficients and residual
  variances of `ê_2` on `ê_1` and of `ê_3` on `(ê_1, ê_2)` give the rows of the Cholesky factor
  (`exercise_15_11_two`, `exercise_15_11_three_coef`, `exercise_15_11_three`).
* 15.12 the `2 × 2` Cholesky factor (`exercise_15_12_a`, `exercise_15_12_b`), the upper
  triangular factor (`exercise_15_12_c`, `exercise_15_12_e_reorder`), and the two OIRFs
  `[[1, 0], [1.8, 0.6]]` and `[[0.6, 0.8], [0.6, 1.8]]` (`exercise_15_12_d`, `exercise_15_12_e`),
  which differ (`exercise_15_12_f`).
* 15.17 (investment, prices, GDP, funds rate): the matrix `A` and the order condition
  `6 + 4 = 10` (`exercise_15_17_a`); identification when `a₃₁ ≠ 0` (`exercise_15_17_b`, after
  `ex15_17_eqs`) and failure when `a₃₁ = 0` (`exercise_15_17_b_a31_zero`); output and prices are
  simultaneous (`exercise_15_17_c`, from `ex15_simultaneous`).
* 15.18 Kilian's system: `A` and the count `3 + 3 = 6` (`exercise_15_18_a`); identified if
  `a₃₁ ≠ 0` (`exercise_15_18_b`, after `ex15_18_eqs`), not if `a₃₁ = 0`
  (`exercise_15_18_b_a31_zero`).
* 15.20 the long-run restrictions say `C` is lower triangular (`exercise_15_20_a`), and `C` is
  then unique, so the model is identified (`exercise_15_20_b`).

**Corrections and precisions.**
* Exercise 15.12(a), p. 546: the covariance matrix is printed `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₁²]]`;
  the `(2, 2)` entry must be `σ₂²` (part (b)'s "special case `σ₁² = 1` and `σ₂² = 1`"). The
  printed matrix differs from the covariance matrix of `(Y₁, Y₂)` whenever `σ₁ ≠ σ₂`
  (`exercise_15_12_a_printed`); the Cholesky factor of the corrected matrix is
  `[[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]` (`exercise_15_12_a`).
* Exercise 15.1(b): "`Y_t` is not strictly stationary" holds in the sense that there is no
  solution with time-invariant second moments in which `Y_{t−1}` is uncorrelated with `e_t`
  (`exercise_15_1_b_no_stationary_solution`, whenever `var((1, 1)′e_t) > 0`); an explosive VAR
  does have a stationary non-causal solution `−Σ_{ℓ≥1}A^{−ℓ}e_{t+ℓ}`.
* Exercise 15.4: the joint error covariance is diagonal because independent innovations are
  uncorrelated; for the second-moment matrix `E[ee′]` this uses the zero means
  (`exercise_15_4_cov`).

Not formalised: Exercises 15.13–15.16 and 15.19, 15.17(d)–(e), 15.18(c)–(d) and 15.20(c)–(e)
(estimation with FRED-QD/FRED-MD/Kilian data and interpretation); the judgment in 15.10 is
recorded only through the counts.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary
open scoped Matrix

/-! ### Exercises 15.1–15.2: stability -/

/-- Hansen, Exercise 15.1, p. 545: (helper) an eigenvalue `μ ∈ ℂ` of a real `2 × 2` matrix
`[[a, b], [c, d]]` is a root of its characteristic polynomial: `(μ − a)(μ − d) − bc = 0`. -/
theorem ex15_eig_two {a b c d : ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom)) μ) :
    (μ - a) * (μ - d) - b * c = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hev := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hev
  have h0 := congrFun hev 0
  have h1 := congrFun hev 1
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Complex.ofRealHom_eq_coe,
    Fin.sum_univ_two, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv.2
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h | h
  · refine (mul_left_inj' h).1 ?_
    linear_combination (d - μ) * h0 - b * h1
  · refine (mul_left_inj' h).1 ?_
    linear_combination (a - μ) * h1 - c * h0

/-- Hansen, Exercise 15.1, p. 545: (helper, also for 15.2) the Schur–Cohn (Jury) test for a
real monic quadratic: if `μ ∈ ℂ` solves `μ² + pμ + r = 0` with `r < 1`, `1 + p + r > 0` and
`1 − p + r > 0`, then `|μ| < 1`. (A real root `x` has `|x| < 1` because the quadratic is positive
at `±1` and monotone beyond; a non-real root has `Re μ = −p/2` and `|μ|² = r`.) -/
theorem ex15_quad_stable {p r : ℝ} {μ : ℂ} (hμ : μ ^ 2 + p * μ + r = 0) (hr : r < 1)
    (h1 : 0 < 1 + p + r) (h2 : 0 < 1 - p + r) : ‖μ‖ < 1 := by
  have hre := congrArg Complex.re hμ
  have him := congrArg Complex.im hμ
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero,
    Complex.zero_im] at hre him
  have hn : ‖μ‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    by_cases hy : μ.im = 0
    · rw [hy] at hre ⊢
      have hlo : -1 < μ.re := by
        by_contra hc
        push Not at hc
        nlinarith
      have hhi : μ.re < 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      nlinarith
    · have hx : 2 * μ.re + p = 0 := by
        have : μ.im * (2 * μ.re + p) = 0 := by linear_combination him
        exact (mul_eq_zero.1 this).resolve_left hy
      have : μ.re * μ.re + μ.im * μ.im = r := by linear_combination -hre + μ.re * hx
      linarith
  nlinarith [norm_nonneg μ]

/-- Hansen, Exercise 15.1, p. 545: (helper) a real `2 × 2` matrix `[[a, b], [c, d]]` is stable
when its determinant `δ = ad − bc` and trace `τ = a + d` satisfy `δ < 1` and `|τ| < 1 + δ`. -/
theorem ex15_stable_two {a b c d : ℝ} (hr : a * d - b * c < 1)
    (h1 : 0 < 1 - (a + d) + (a * d - b * c)) (h2 : 0 < 1 + (a + d) + (a * d - b * c)) :
    LS.TimeSeries.lss_IsStable (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro μ hμ
  have h := ex15_eig_two hμ
  refine ex15_quad_stable (p := -(a + d)) (r := a * d - b * c) ?_ hr (by linarith)
    (by linarith)
  push_cast
  linear_combination h

/-- Hansen, Exercise 15.1(a), p. 545: the eigenvalues of `A = [[0.7, 0.2], [0.2, 0.7]]` are
`0.9` and `0.5`. -/
theorem exercise_15_1_a_eigen {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((!![7 / 10, 2 / 10; 2 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ).map
        Complex.ofRealHom)) μ) :
    μ = 9 / 10 ∨ μ = 1 / 2 := by
  have h := ex15_eig_two hμ
  have h' : (μ - 9 / 10) * (μ - 1 / 2) = 0 := by
    push_cast at h
    linear_combination h
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact Or.inl (sub_eq_zero.1 h0)
  · exact Or.inr (sub_eq_zero.1 h0)

/-- Hansen, Exercise 15.1(a), p. 545: `A = [[0.7, 0.2], [0.2, 0.7]]` is stable (its eigenvalues
`0.9` and `0.5` lie inside the unit circle). -/
theorem exercise_15_1_a :
    LS.TimeSeries.lss_IsStable (!![7 / 10, 2 / 10; 2 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ) :=
  ex15_stable_two (by norm_num) (by norm_num) (by norm_num)

/-- Hansen, Exercise 15.1(b), p. 545: `A = [[0.8, 0.4], [0.4, 0.8]]` is **not** stable: `1.2` is
an eigenvalue, with eigenvector `(1, 1)`. -/
theorem exercise_15_1_b :
    ¬ LS.TimeSeries.lss_IsStable (!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hev : Module.End.HasEigenvalue (Matrix.toLin'
      ((!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom))
      (6 / 5) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1) ⟨?_, ?_⟩
    · rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · exact fun h0 => one_ne_zero (congrFun h0 0)
  have := h _ hev
  norm_num at this

/-- Hansen, Exercise 15.1(c), p. 545: `A = [[0.8, 0.4], [−0.4, 0.8]]` is stable: its eigenvalues
`0.8 ± 0.4i` have modulus `√0.8 < 1`. -/
theorem exercise_15_1_c :
    LS.TimeSeries.lss_IsStable (!![4 / 5, 2 / 5; -2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) :=
  ex15_stable_two (by norm_num) (by norm_num) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Exercise 15.1(a), p. 545: the answer: with `A = [[0.7, 0.2], [0.2, 0.7]]` and any
strictly stationary ergodic integrable innovation sequence `e_t` (an i.i.d. integrable sequence
qualifies), the VAR(1) solution `Y_t = μ + Σ_ℓ A^ℓe_{t−ℓ}` is strictly stationary and ergodic and
solves `Y_t = a_0 + AY_{t−1} + e_t` almost surely (Theorem 15.6). -/
theorem exercise_15_1_a_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a,
        varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e t ω a = a0 a +
          (!![7 / 10, 2 / 10; 2 / 10, 7 / 10] *ᵥ
            (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e (t - 1) ω).ofLp) a +
          e t ω a := by
  obtain ⟨-, -, h2, h3, h4⟩ := theorem_15_6 he hst herg hint exercise_15_1_a a0
  exact ⟨h2, h3, h4⟩

/-- Hansen, Exercise 15.1(c), p. 545: the answer: with `A = [[0.8, 0.4], [−0.4, 0.8]]` the
VAR(1) solution is strictly stationary and ergodic and solves the VAR almost surely, for any
strictly stationary ergodic integrable innovations (Theorem 15.6). -/
theorem exercise_15_1_c_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a,
        varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e t ω a = a0 a +
          (!![4 / 5, 2 / 5; -2 / 5, 4 / 5] *ᵥ
            (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e (t - 1) ω).ofLp) a +
          e t ω a := by
  obtain ⟨-, -, h2, h3, h4⟩ := theorem_15_6 he hst herg hint exercise_15_1_c a0
  exact ⟨h2, h3, h4⟩

/-- Hansen, Exercise 15.1(b), p. 545: the answer made precise: with `A = [[0.8, 0.4], [0.4, 0.8]]`
there is **no** solution `Y_t` of `Y_t = AY_{t−1} + e_t` (a.s.) with finite and time-invariant
second moments `E[Y_{it}Y_{jt}]` and with `Y_{t−1}` uncorrelated with `e_t`
(`E[Y_{i,t−1}e_{jt}] = 0`, as when `e` is i.i.d. with mean zero and `Y_{t−1}` is a function of
past shocks), as soon as `E[((1, 1)′e_t)²] > 0` at one date. Indeed `z_t = Y_{1t} + Y_{2t}`
satisfies `z_t = 1.2z_{t−1} + u_t`, `u_t = e_{1t} + e_{2t}`, so
`E z_t² = 1.44 E z_{t−1}² + E u_t²`, impossible with `E z_t² = E z_{t−1}² ≥ 0`.
(An explosive VAR does have a stationary but non-causal solution `Y_t = −Σ_{ℓ≥1}A^{−ℓ}e_{t+ℓ}`,
in which `Y_{t−1}` is correlated with `e_t`; so "not stationary" in Hansen's intended answer
means: no stationary solution driven by past shocks.) -/
theorem exercise_15_1_b_no_stationary_solution {P : Measure Ω} {e : ℤ → Fin 2 → Ω → ℝ} {t0 : ℤ}
    (he : ∀ i, MemLp (e t0 i) 2 P) (hpos : 0 < ∫ ω, (e t0 0 ω + e t0 1 ω) ^ 2 ∂P) :
    ¬ ∃ Y : ℤ → Fin 2 → Ω → ℝ, (∀ t i, MemLp (Y t i) 2 P) ∧
      (∀ t i j, ∫ ω, Y t i ω * Y t j ω ∂P = ∫ ω, Y 0 i ω * Y 0 j ω ∂P) ∧
      (∀ t i j, ∫ ω, Y (t - 1) i ω * e t j ω ∂P = 0) ∧
      ∀ t, ∀ᵐ ω ∂P, (fun i => Y t i ω) =
        (!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => Y (t - 1) i ω) +
          fun i => e t i ω := by
  rintro ⟨Y, hY, hst, horth, hvar⟩
  have hII : ∀ t i j, Integrable (fun ω => Y t i ω * Y t j ω) P := fun t i j =>
    (hY t i).integrable_mul (hY t j)
  have hIE : ∀ i j, Integrable (fun ω => Y (t0 - 1) i ω * e t0 j ω) P := fun i j =>
    (hY (t0 - 1) i).integrable_mul (he j)
  have hEE : ∀ i j, Integrable (fun ω => e t0 i ω * e t0 j ω) P := fun i j =>
    (he i).integrable_mul (he j)
  -- the second moment of `z_t = Y_{1t} + Y_{2t}`
  have hz2 : ∀ t, ∫ ω, (Y t 0 ω + Y t 1 ω) ^ 2 ∂P = ∫ ω, Y t 0 ω * Y t 0 ω ∂P +
      2 * ∫ ω, Y t 0 ω * Y t 1 ω ∂P + ∫ ω, Y t 1 ω * Y t 1 ω ∂P := by
    intro t
    have hf : (fun ω => (Y t 0 ω + Y t 1 ω) ^ 2) = fun ω =>
        (Y t 0 ω * Y t 0 ω + 2 * (Y t 0 ω * Y t 1 ω)) + Y t 1 ω * Y t 1 ω := by
      funext ω
      ring
    have I1 : Integrable (fun ω => Y t 0 ω * Y t 0 ω + 2 * (Y t 0 ω * Y t 1 ω)) P :=
      (hII t 0 0).add ((hII t 0 1).const_mul 2)
    rw [hf, integral_add I1 (hII t 1 1), integral_add (hII t 0 0) ((hII t 0 1).const_mul 2),
      integral_const_mul]
  have hconst : ∫ ω, (Y t0 0 ω + Y t0 1 ω) ^ 2 ∂P =
      ∫ ω, (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 ∂P := by
    rw [hz2, hz2, hst t0, hst t0, hst t0, hst (t0 - 1), hst (t0 - 1), hst (t0 - 1)]
  -- the recursion `z_t = 1.2 z_{t−1} + u_t`
  have hrec : ∀ᵐ ω ∂P, (Y t0 0 ω + Y t0 1 ω) ^ 2 =
      36 / 25 * (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 +
        12 / 5 * (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
          Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) +
        (e t0 0 ω + e t0 1 ω) ^ 2 := by
    filter_upwards [hvar t0] with ω hω
    have h0 := congrFun hω 0
    have h1 := congrFun hω 1
    simp only [Fin.isValue, Matrix.cons_mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_mulVec,
      Pi.add_apply] at h0 h1
    rw [h0, h1]
    ring
  have hIz : Integrable (fun ω => (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2) P :=
    ((hY (t0 - 1) 0).add (hY (t0 - 1) 1)).integrable_sq
  have hIu : Integrable (fun ω => (e t0 0 ω + e t0 1 ω) ^ 2) P :=
    ((he 0).add (he 1)).integrable_sq
  have hcross : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
      Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) P :=
    (((hIE 0 0).add (hIE 0 1)).add (hIE 1 0)).add (hIE 1 1)
  have I4 : Integrable (fun ω => 36 / 25 * (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 +
      12 / 5 * (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
        Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω)) P :=
    (hIz.const_mul _).add (hcross.const_mul _)
  have hcross0 : ∫ ω, (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
      Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) ∂P = 0 := by
    have I2 : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω) P :=
      (hIE 0 0).add (hIE 0 1)
    have I3 : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
        Y (t0 - 1) 1 ω * e t0 0 ω) P := I2.add (hIE 1 0)
    rw [integral_add I3 (hIE 1 1), integral_add I2 (hIE 1 0), integral_add (hIE 0 0) (hIE 0 1),
      horth, horth, horth, horth]
    norm_num
  have hint := integral_congr_ae hrec
  rw [integral_add I4 hIu,
    integral_add (hIz.const_mul _) (hcross.const_mul _), integral_const_mul, integral_const_mul,
    hcross0, ← hconst] at hint
  have hnn : 0 ≤ ∫ ω, (Y t0 0 ω + Y t0 1 ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Hansen, Exercise 15.2, p. 545: the VAR(2) lag matrices `A_1 = [[0.3, 0.2], [0.2, 0.3]]`,
`A_2 = [[0.4, −0.1], [−0.1, 0.4]]` (as `Φ 1`, `Φ 2`). -/
noncomputable def ex15_2_lags : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k =>
  if k = 1 then !![3 / 10, 2 / 10; 2 / 10, 3 / 10]
  else if k = 2 then !![4 / 10, -1 / 10; -1 / 10, 4 / 10] else 0

/-- Hansen, Exercise 15.2, p. 545: the companion matrix of the VAR(2) is stable. An eigenvalue
`μ` satisfies `det(μ²I − μA_1 − A_2) = (μ² − 0.5μ − 0.3)(μ² − 0.1μ − 0.5) = 0`
(`var_companion_eigen`); the roots `(0.5 ± √1.45)/2` and `(0.1 ± √2.01)/2` all have modulus
below one (the largest is `≈ 0.852`), by the quadratic test `ex15_quad_stable`. -/
theorem exercise_15_2 : LS.TimeSeries.lss_IsStable (varCompanion 1 ex15_2_lags) := by
  intro μ hμ
  have h := var_companion_eigen hμ
  simp only [Nat.reduceAdd, ex15_2_lags, Nat.add_eq_right, Nat.reduceEqDiff,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_one, ↓reduceIte,
    tsub_self, pow_zero, one_ne_zero, one_smul, Matrix.det_fin_two, Fin.isValue, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, map_div₀, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat,
    Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
    Complex.ofReal_neg, Complex.ofReal_one, zero_sub, neg_add_rev] at h
  have hf : (μ ^ 2 + ((-1 / 2 : ℝ) : ℂ) * μ + ((-3 / 10 : ℝ) : ℂ)) *
      (μ ^ 2 + ((-1 / 10 : ℝ) : ℂ) * μ + ((-1 / 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination h
  rcases mul_eq_zero.1 hf with h1 | h1
  · exact ex15_quad_stable h1 (by norm_num) (by norm_num) (by norm_num)
  · exact ex15_quad_stable h1 (by norm_num) (by norm_num) (by norm_num)

/-- Hansen, Exercise 15.2, p. 545: the answer: yes. For any strictly stationary ergodic
integrable innovations (i.i.d. integrable qualifies) the VAR(2) solution
`Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` converges absolutely a.s., is strictly stationary and ergodic, and
solves `Y_t = a_0 + A_1Y_{t−1} + A_2Y_{t−2} + e_t` almost surely (`var_solution`). -/
theorem exercise_15_2_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 1 ex15_2_lags a0 e) ∧
      IsErgodicProc P (varSol 1 ex15_2_lags a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol 1 ex15_2_lags a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range 2, (ex15_2_lags (i + 1) *ᵥ
          (varSol 1 ex15_2_lags a0 e (t - 1 - i) ω).ofLp) a + e t ω a := by
  obtain ⟨-, h2, h3, h4⟩ := var_solution he hst herg hint exercise_15_2 a0
  exact ⟨h2, h3, h4⟩

/-! ### Exercises 15.3–15.7: VAR algebra, moving-average matrices and the companion form -/

/-- Hansen, Exercise 15.3, p. 545: if `Y_t = AY_{t−1} + u_t` and `u_t = Bu_{t−1} + e_t` then
`Y_t` is a VAR(2), `Y_t = (A + B)Y_{t−1} − BAY_{t−2} + e_t`: coefficient matrices `A_1 = A + B`,
`A_2 = −BA`, equation error `e_t`. -/
theorem exercise_15_3 {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {Y u e : ℤ → ι → ℝ}
    (hY : ∀ t, Y t = A *ᵥ Y (t - 1) + u t) (hu : ∀ t, u t = B *ᵥ u (t - 1) + e t) (t : ℤ) :
    Y t = (A + B) *ᵥ Y (t - 1) + (-(B * A)) *ᵥ Y (t - 2) + e t := by
  have hu1 : u (t - 1) = Y (t - 1) - A *ᵥ Y (t - 2) := by
    rw [hY (t - 1), show t - 1 - 1 = t - 2 by ring]
    abel
  rw [hY t, hu t, hu1, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec]
  abel

/-- Hansen, Exercise 15.4, p. 545: `m` autoregressions
`Y_{it} = Σ_{ℓ=1}^{p} α_{iℓ}Y_{i,t−ℓ} + e_{it}` stack into the VAR(p)
`Y_t = Σ_{ℓ=1}^{p} A_ℓY_{t−ℓ} + e_t` with **diagonal** coefficient matrices
`A_ℓ = diag(α_{1ℓ}, …, α_{mℓ})`. -/
theorem exercise_15_4 {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {α : ι → ℕ → ℝ}
    {Y e : ℤ → ι → ℝ}
    (hAR : ∀ i t, Y t i = ∑ ℓ ∈ Finset.range p, α i (ℓ + 1) * Y (t - 1 - ℓ) i + e t i) (t : ℤ) :
    Y t = ∑ ℓ ∈ Finset.range p, Matrix.diagonal (fun i => α i (ℓ + 1)) *ᵥ Y (t - 1 - ℓ) +
      e t := by
  funext i
  rw [hAR i t, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.mulVec_diagonal]

/-- Hansen, Exercise 15.4, p. 545: the error covariance: if the innovations of the separate
autoregressions are independent with mean zero, `E[e_ie_j] = E[e_i]E[e_j] = 0` for `i ≠ j`, so the
second-moment matrix `Σ = E[ee′]` of the joint VAR is diagonal. -/
theorem exercise_15_4_cov {ι : Type*} [DecidableEq ι] {P : Measure Ω}
    {e : ι → Ω → ℝ} (hind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (hm : ∀ i, AEStronglyMeasurable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    (Matrix.of fun i j => ∫ ω, e i ω * e j ω ∂P) =
      Matrix.diagonal fun i => ∫ ω, e i ω * e i ω ∂P := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij,
      (hind i j hij).integral_fun_mul_eq_mul_integral (hm i) (hm j), h0, zero_mul]

/-- Hansen, Exercise 15.5, p. 545: in the VAR(1) `Y_t = A_1Y_{t−1} + e_t` the moving-average
matrices are `Θ_h = A_1^h`, both from the recursion of Theorem 15.5 (`maCoef`) and as the
top-left block of the companion power (`varPsi`, `var1_psi`). -/
theorem exercise_15_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h : ℕ) :
    maCoef (varLag 0 fun _ => A) h = A ^ h ∧ varPsi 0 (fun _ => A) h = A ^ h :=
  ⟨by rw [ma_coef_eq_varPsi, var1_psi], var1_psi A h⟩

/-- Hansen, Exercise 15.6, p. 546: in the VAR(2) `Y_t = A_1Y_{t−1} + A_2Y_{t−2} + e_t` (with
`A_ℓ = 0` for `ℓ ≥ 3`) the moving-average matrices of Theorem 15.5 are `Θ_1 = A_1`,
`Θ_2 = A_1² + A_2`, `Θ_3 = A_1³ + A_1A_2 + A_2A_1` and
`Θ_4 = A_1⁴ + A_1²A_2 + A_1A_2A_1 + A_2A_1² + A_2²` (matrices do not commute). -/
theorem exercise_15_6 {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : ℕ → Matrix ι ι ℝ) :
    maCoef (varLag 1 Φ) 1 = Φ 1 ∧ maCoef (varLag 1 Φ) 2 = Φ 1 ^ 2 + Φ 2 ∧
      maCoef (varLag 1 Φ) 3 = Φ 1 ^ 3 + Φ 1 * Φ 2 + Φ 2 * Φ 1 ∧
      maCoef (varLag 1 Φ) 4 = Φ 1 ^ 4 + Φ 1 ^ 2 * Φ 2 + Φ 1 * Φ 2 * Φ 1 + Φ 2 * Φ 1 ^ 2 +
        Φ 2 ^ 2 := by
  have h0 : maCoef (varLag 1 Φ) 0 = 1 := by rw [maCoef]
  have h1 : maCoef (varLag 1 Φ) 1 = Φ 1 := by
    rw [maCoef, Finset.sum_range_one, h0]
    simp [varLag]
  have h2 : maCoef (varLag 1 Φ) 2 = Φ 1 ^ 2 + Φ 2 := by
    rw [maCoef, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    simp [varLag, sq]
  have h3 : maCoef (varLag 1 Φ) 3 = Φ 1 ^ 3 + Φ 1 * Φ 2 + Φ 2 * Φ 1 := by
    rw [maCoef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    simp only [varLag, zero_add, Nat.reduceAdd, Nat.one_le_ofNat, ↓reduceIte, Std.le_refl,
      Nat.reduceLeDiff, mul_one, add_zero, add_left_inj]
    noncomm_ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [maCoef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2, h3]
  simp only [varLag, zero_add, Nat.reduceAdd, Nat.one_le_ofNat, ↓reduceIte, Std.le_refl,
    Nat.reduceLeDiff, zero_mul, add_zero, mul_one]
  noncomm_ring

/-- Hansen, Exercise 15.7, p. 546: the selector `S = (I, 0, …, 0)′` of the first block of the
stacked vector `ξ_t = (Y_t, …, Y_{t−p+1})`. -/
def ex15_sel (ι : Type*) [DecidableEq ι] (q : ℕ) : Matrix (Fin (q + 1) × ι) ι ℝ :=
  Matrix.of fun r b => if r = (0, b) then 1 else 0

/-- Hansen, Exercise 15.7, p. 546: the VAR(1) (companion) representation of a VAR(p):
`ξ_t = (a_0, 0, …) + Fξ_{t−1} + (e_t, 0, …)` (`pred_companion_step`). -/
theorem exercise_15_7_companion {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) :
    predStack q y t = predTop q a0 + varCompanion q Φ *ᵥ predStack q y (t - 1) +
      predTop q (e t) :=
  pred_companion_step hvar t

/-- Hansen, Exercise 15.7, p. 546: (the analogue of (14.42)) `IRF(h) = S′F^hS`, the top-left
block of the `h`-th power of the companion matrix, equals the moving-average matrix `Θ_h` of
Theorem 15.5. -/
theorem exercise_15_7_irf {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    (ex15_sel ι q)ᵀ * varCompanion q Φ ^ h * ex15_sel ι q = maCoef (varLag q Φ) h := by
  rw [ma_coef_eq_varPsi]
  ext a b
  simp [Matrix.mul_apply, ex15_sel, varPsi]

/-! ### Exercises 15.8–15.10: Granger causality and parameter counts -/

/-- Hansen, Exercise 15.8, p. 546: (also 15.9) in a VAR(2) (intercept omitted; it does not
affect the comparison), variable `j` **does not Granger-cause** variable `i` when the
one-step forecast `(a_0 + A_1Y_{t−1} + A_2Y_{t−2})_i` (the best linear predictor of `Y_{it}`
given the whole past when `e_t` is a projection error) does not depend on the history of
`Y_j`: two histories that agree except in component `j` give the same forecast. -/
def ex15_noGrangerCause {ι : Type*} [Fintype ι] (A1 A2 : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ∀ x1 x2 y1 y2 : ι → ℝ, (∀ k, k ≠ j → x1 k = y1 k) → (∀ k, k ≠ j → x2 k = y2 k) →
    (A1 *ᵥ x1 + A2 *ᵥ x2) i = (A1 *ᵥ y1 + A2 *ᵥ y2) i

/-- Hansen, Exercise 15.8, p. 546: `Y_j` does not Granger-cause `Y_i` in a VAR(2) if and only if
the `(i, j)` entries of both coefficient matrices vanish, `(A_1)_{ij} = (A_2)_{ij} = 0` (for
Hansen's bivariate case `i = 1`, `j = 2`: `a_{1,12} = a_{2,12} = 0`). -/
theorem exercise_15_8 {ι : Type*} [Fintype ι] (A1 A2 : Matrix ι ι ℝ)
    (i j : ι) : ex15_noGrangerCause A1 A2 i j ↔ A1 i j = 0 ∧ A2 i j = 0 := by
  classical
  constructor
  · intro h
    have h1 := h (Pi.single j 1) 0 0 0 (fun k hk => by simp [hk]) (fun k _ => rfl)
    have h2 := h 0 (Pi.single j 1) 0 0 (fun k _ => rfl) (fun k hk => by simp [hk])
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.mulVec_zero,
      Pi.add_apply, Matrix.col_apply, Pi.zero_apply, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ x1 x2 y1 y2 hx1 hx2
    have key : ∀ (M : Matrix ι ι ℝ) (x y : ι → ℝ), M i j = 0 → (∀ k, k ≠ j → x k = y k) →
        (M *ᵥ x) i = (M *ᵥ y) i := by
      intro M x y hM hxy
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · rw [hk, hM, zero_mul, zero_mul]
      · rw [hxy k hk]
    simp only [Pi.add_apply]
    rw [key A1 x1 y1 h1 hx1, key A2 x2 y2 h2 hx2]

/-- Hansen, Exercise 15.9, p. 546: in a bivariate VAR(2), if `Y_2` does not Granger-cause `Y_1`
and `Y_1` does not Granger-cause `Y_2`, both coefficient matrices are diagonal (the VAR is two
separate AR(2) equations, with possibly correlated errors). -/
theorem exercise_15_9 (A1 A2 : Matrix (Fin 2) (Fin 2) ℝ) :
    ex15_noGrangerCause A1 A2 0 1 ∧ ex15_noGrangerCause A1 A2 1 0 ↔
      A1 = Matrix.diagonal (fun i => A1 i i) ∧ A2 = Matrix.diagonal (fun i => A2 i i) := by
  rw [exercise_15_8, exercise_15_8]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h1]
      simp
    · rw [h2]
      simp
    · rw [h1]
      simp
    · rw [h2]
      simp

/-- Hansen, Exercise 15.10, p. 546: with `m = 8` variables and `p = 12` lags each equation has
`1 + mp = 97` coefficients; 20 years of monthly data give `240` observations (`228` after
conditioning on the 12 initial lags); the system has `m(1 + mp) = 776` coefficients, more than
three times the number of observations per equation. So an unrestricted VAR(12) in all eight
variables is not sensible. -/
theorem exercise_15_10 :
    1 + 8 * 12 = 97 ∧ 20 * 12 = 240 ∧ 240 - 12 = 228 ∧ 8 * (1 + 8 * 12) = 776 ∧ 3 * 240 < 776 := by
  norm_num

/-! ### Exercise 15.11: the Cholesky factor by recursive least squares -/

/-- Hansen, Exercise 15.11, p. 546: two variables. Let `Σ̂` be the residual second-moment matrix
and `B̂ = chol(Σ̂)`, so `b₁₁² = Σ̂₁₁`, `b₁₁b₂₁ = Σ̂₂₁`, `b₂₁² + b₂₂² = Σ̂₂₂`. The least squares
regression of `ê₂` on `ê₁` has coefficient `β = Σ̂₂₁/Σ̂₁₁ = b₂₁/b₁₁` and residual variance
`Σ̂₂₂ − βΣ̂₂₁ = b₂₂²`; hence `B̂` is computed recursively: `b₁₁ = sd(ê₁)`, `b₂₁ = βb₁₁`,
`b₂₂ = sd(residual)`. -/
theorem exercise_15_11_two {S11 S21 S22 L11 L21 L22 : ℝ} (p1 : 0 < L11) (p2 : 0 < L22)
    (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21) (e22 : L21 ^ 2 + L22 ^ 2 = S22) :
    S21 / S11 = L21 / L11 ∧ S22 - S21 / S11 * S21 = L22 ^ 2 ∧ L11 = √S11 ∧
      L21 = S21 / S11 * L11 ∧ L22 = √(S22 - S21 / S11 * S21) := by
  subst e1 e21 e22
  have hb : L11 * L21 / L11 ^ 2 = L21 / L11 := by field_simp
  refine ⟨hb, ?_, (Real.sqrt_sq p1.le).symm, ?_, ?_⟩
  · rw [hb]
    field_simp
    ring
  · rw [hb]
    field_simp
  · rw [hb, show L21 ^ 2 + L22 ^ 2 - L21 / L11 * (L11 * L21) = L22 ^ 2 by field_simp; ring,
      Real.sqrt_sq p2.le]

/-- Hansen, Exercise 15.11, p. 546: three variables, the regression step: with `B̂ = chol(Σ̂)`
(the entry equations of `Σ̂ = B̂B̂′`, as in F1's `decomp_cholesky_three`), the least squares
normal equations of `ê₃` on `(ê₁, ê₂)`, `Σ̂₁₁c₁ + Σ̂₁₂c₂ = Σ̂₁₃`, `Σ̂₂₁c₁ + Σ̂₂₂c₂ = Σ̂₂₃`, have the
unique solution `c₂ = b₃₂/b₂₂`, `c₁ = (b₃₁ − b₂₁c₂)/b₁₁`. -/
theorem exercise_15_11_three_coef {S11 S21 S31 S22 S32 L11 L21 L31 L22 L32 c1 c2 : ℝ}
    (p1 : 0 < L11) (p2 : 0 < L22) (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21)
    (e31 : L11 * L31 = S31) (e22 : L21 ^ 2 + L22 ^ 2 = S22)
    (e32 : L31 * L21 + L32 * L22 = S32) :
    (S11 * c1 + S21 * c2 = S31 ∧ S21 * c1 + S22 * c2 = S32) ↔
      (c2 = L32 / L22 ∧ c1 = (L31 - L21 * c2) / L11) := by
  subst e1 e21 e31 e22 e32
  constructor
  · rintro ⟨n1, n2⟩
    have hA : L11 * c1 + L21 * c2 = L31 := by
      have : L11 * (L11 * c1 + L21 * c2 - L31) = 0 := by linear_combination n1
      have := (mul_eq_zero.1 this).resolve_left p1.ne'
      linarith
    have hB : L22 * c2 = L32 := by
      have : L22 * (L22 * c2 - L32) = 0 := by linear_combination n2 - L21 * hA
      have := (mul_eq_zero.1 this).resolve_left p2.ne'
      linarith
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨h2, h1⟩
    have hB : L22 * c2 = L32 := by rw [h2]; field_simp
    have hA : L11 * c1 + L21 * c2 = L31 := by rw [h1]; field_simp; ring
    constructor
    · linear_combination L11 * hA
    · linear_combination L21 * hA + L22 * hB

/-- Hansen, Exercise 15.11, p. 546: three variables, the recursion: if `(c₁, c₂)` are the least
squares coefficients of `ê₃` on `(ê₁, ê₂)`, the residual variance is
`Σ̂₃₃ − c₁Σ̂₃₁ − c₂Σ̂₃₂ = b₃₃²`, and the third row of `B̂` is recovered as `b₃₁ = b₁₁c₁ + b₂₁c₂`,
`b₃₂ = b₂₂c₂`, `b₃₃ = sd(residual)`. With `exercise_15_11_two` for the first two rows, `B̂`
is computed by recursive least squares on the residuals. -/
theorem exercise_15_11_three
    {S11 S21 S31 S22 S32 S33 L11 L21 L31 L22 L32 L33 c1 c2 : ℝ}
    (p1 : 0 < L11) (p2 : 0 < L22) (p3 : 0 < L33) (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21)
    (e31 : L11 * L31 = S31) (e22 : L21 ^ 2 + L22 ^ 2 = S22)
    (e32 : L31 * L21 + L32 * L22 = S32) (e33 : L31 ^ 2 + L32 ^ 2 + L33 ^ 2 = S33)
    (n1 : S11 * c1 + S21 * c2 = S31) (n2 : S21 * c1 + S22 * c2 = S32) :
    S33 - c1 * S31 - c2 * S32 = L33 ^ 2 ∧ L31 = L11 * c1 + L21 * c2 ∧ L32 = L22 * c2 ∧
      L33 = √(S33 - c1 * S31 - c2 * S32) := by
  obtain ⟨h2, h1⟩ := (exercise_15_11_three_coef p1 p2 e1 e21 e31 e22 e32).1 ⟨n1, n2⟩
  have hB : L22 * c2 = L32 := by rw [h2]; field_simp
  have hA : L11 * c1 + L21 * c2 = L31 := by rw [h1]; field_simp; ring
  have hres : S33 - c1 * S31 - c2 * S32 = L33 ^ 2 := by
    rw [← e33, ← e31, ← e32]
    linear_combination (-L31) * hA - L32 * hB
  exact ⟨hres, hA.symm, hB.symm, by rw [hres, Real.sqrt_sq p3.le]⟩

/-! ### Exercise 15.12: Cholesky factorisations and orthogonalised impulse responses -/

/-- Hansen, Exercise 15.12(a), p. 546: the Cholesky factor
`[[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]` of the covariance matrix `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]`. -/
noncomputable def ex15_cholTwo (s1 s2 ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s1, 0; ρ * s2, s2 * √(1 - ρ ^ 2)]

/-- Hansen, Exercise 15.12(a), p. 546: (corrected) for `σ₁, σ₂ > 0` and `|ρ| < 1`,
`chol([[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]) = [[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]`: this matrix is lower
triangular with positive diagonal, factors the covariance matrix, and is the only such factor
(`svar_chol_unique`). Hansen prints the `(2, 2)` entry of the covariance matrix as `σ₁²`
(`exercise_15_12_a_printed`). -/
theorem exercise_15_12_a {s1 s2 ρ : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hρ : |ρ| < 1) :
    (ex15_cholTwo s1 s2 ρ).IsLowerTriangular ∧ (∀ i, 0 < ex15_cholTwo s1 s2 ρ i i) ∧
      ex15_cholTwo s1 s2 ρ * (ex15_cholTwo s1 s2 ρ)ᵀ =
        !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsLowerTriangular → (∀ i, 0 < M i i) →
        M * Mᵀ = !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] → M = ex15_cholTwo s1 s2 ρ := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
    linarith
  have hL : (ex15_cholTwo s1 s2 ρ).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [ex15_cholTwo]
  have hLp : ∀ i, 0 < ex15_cholTwo s1 s2 ρ i i := by
    intro i
    fin_cases i
    · simpa [ex15_cholTwo] using h1
    · simpa [ex15_cholTwo] using mul_pos h2 (Real.sqrt_pos.2 hρ2)
  have hLL : ex15_cholTwo s1 s2 ρ * (ex15_cholTwo s1 s2 ρ)ᵀ =
      !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ex15_cholTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination s2 ^ 2 * Real.mul_self_sqrt hρ2.le
  refine ⟨hL, hLp, hLL, fun M hM hMp hMM => ?_⟩
  exact svar_chol_unique hM hL hMp hLp (hMM.trans hLL.symm)

/-- Hansen, Exercise 15.12(a), p. 546: the printed matrix. Hansen prints the covariance matrix as
`[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₁²]]`, with `σ₁²` in the `(2, 2)` position. Whenever `σ₁ ≠ σ₂` this is
not the covariance matrix `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]` of `(Y₁, Y₂)` (its `(2, 2)` entry should be
`var(Y₂) = σ₂²`), as part (b)'s "special case `σ₁² = 1` and `σ₂² = 1`" confirms. -/
theorem exercise_15_12_a_printed {s1 s2 ρ : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h12 : s1 ≠ s2) :
    (!![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h11
  apply h12
  nlinarith

/-- Hansen, Exercise 15.12(b), p. 546: for the correlation matrix (`σ₁ = σ₂ = 1`),
`chol([[1, ρ], [ρ, 1]]) = [[1, 0], [ρ, √(1 − ρ²)]]`. -/
theorem exercise_15_12_b {ρ : ℝ} (hρ : |ρ| < 1) :
    ex15_cholTwo 1 1 ρ = !![1, 0; ρ, √(1 - ρ ^ 2)] ∧
      ex15_cholTwo 1 1 ρ * (ex15_cholTwo 1 1 ρ)ᵀ = !![1, ρ; ρ, 1] := by
  have h := (exercise_15_12_a one_pos one_pos hρ).2.2.1
  simp only [one_pow, mul_one] at h
  refine ⟨?_, h⟩
  simp [ex15_cholTwo]

/-- Hansen, Exercise 15.12(c), p. 546: the upper triangular `R = [[√(1 − ρ²), ρ], [0, 1]]`
satisfies `RR′ = [[1, ρ], [ρ, 1]]`. -/
theorem exercise_15_12_c {ρ : ℝ} (hρ : |ρ| < 1) :
    (!![√(1 - ρ ^ 2), ρ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular ∧
      !![√(1 - ρ ^ 2), ρ; 0, 1] * (!![√(1 - ρ ^ 2), ρ; 0, 1])ᵀ =
        (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
    linarith
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination Real.mul_self_sqrt hρ2.le

/-- Hansen, Exercise 15.12(e), p. 546: reversing the ordering is the upper triangular
decomposition of part (c): with the permutation `P = [[0, 1], [1, 0]]`, `PΣP′ = Σ` for the
correlation matrix, and `P·chol(PΣP′)·P = R`. -/
theorem exercise_15_12_e_reorder (ρ : ℝ) :
    !![0, 1; 1, 0] * !![1, ρ; ρ, 1] * (!![0, 1; 1, 0])ᵀ =
      (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      !![0, 1; 1, 0] * !![1, 0; ρ, √(1 - ρ ^ 2)] * !![0, 1; 1, 0] =
        (!![√(1 - ρ ^ 2), ρ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(d), p. 546: (helper, also for (e)) `√(1 − 0.8²) = 0.6`. -/
theorem ex15_sqrt_036 : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
  rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Hansen, Exercise 15.12(d), p. 546: with `Θ_h = [[1, 0], [1, 1]]`, unit variances and
`ρ = 0.8`, the Cholesky factor is `B = [[1, 0], [0.8, 0.6]]` and
`OIRF(h) = Θ_hB = [[1, 0], [1.8, 0.6]]`. -/
theorem exercise_15_12_d (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) (ex15_cholTwo 1 1 (4 / 5)) h =
      (!![1, 0; 9 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [oirf, ex15_cholTwo, ex15_sqrt_036]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(e), p. 546: with the reversed ordering (the upper triangular
`R = [[0.6, 0.8], [0, 1]]` of part (c)), `OIRF(h) = Θ_hR = [[0.6, 0.8], [0.6, 1.8]]`. -/
theorem exercise_15_12_e (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) !![√(1 - (4 / 5) ^ 2), 4 / 5; 0, 1] h =
      (!![3 / 5, 4 / 5; 3 / 5, 9 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [oirf, ex15_sqrt_036]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(f), p. 546: the two orthogonalised impulse responses differ (already
the impact of the first shock on the first variable is `1` versus `0.6`): the OIRF depends on
the ordering. -/
theorem exercise_15_12_f (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) (ex15_cholTwo 1 1 (4 / 5)) h ≠
      oirf (fun _ => !![1, 0; 1, 1]) !![√(1 - (4 / 5) ^ 2), 4 / 5; 0, 1] h := by
  rw [exercise_15_12_d, exercise_15_12_e]
  intro h0
  have := congrFun (congrFun h0 0) 0
  norm_num at this

/-! ### Exercises 15.17, 15.18, 15.20: identification -/

/-- Hansen, Exercise 15.17(a), p. 547: with the ordering (investment, prices, GDP, fed funds) the
restrictions (the first three variables do not react to the funds rate: `a₁₄ = a₂₄ = a₃₄ = 0`;
investment does not respond to prices, `a₁₂ = 0`; prices do not respond to investment,
`a₂₁ = 0`; investment is unit elastic in GDP, `a₁₃ = −1`) give
`A = [[1, 0, −1, 0], [0, 1, a₂₃, 0], [a₃₁, a₃₂, 1, 0], [a₄₁, a₄₂, a₄₃, 1]]`: six free
coefficients and four shock variances, `6 + 4 = 10 = m(m + 1)/2` moments of `Σ` for `m = 4`,
so the order condition holds with equality. -/
theorem exercise_15_17_a (a x y f g k : ℝ) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1]
    A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 2 = -1 ∧
      6 + 4 = 4 * (4 + 1) / 2 := by
  intro A
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by norm_num⟩

/-- Hansen, Exercise 15.17(b), p. 547: (helper) the equations `AΣA′ = diag(σ₁², …, σ₄²)` for the
system of part (a) and a symmetric `Σ`, entry by entry, in terms of the rows `R_i = (AΣ)_i`
(`R₀ = (p₀ − p₂, p₁ − u₂, p₂ − w₂, p₃ − w₃)`, `R₁ = Σ₁ + aΣ₂`, `R₂ = xΣ₀ + yΣ₁ + Σ₂`, `R₃`). -/
theorem ex15_17_eqs {a x y f g k s1 s2 s3 s4 p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (h : !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4]) :
    (p0 - p2) - (p2 - w2) = s1 ∧ (p1 - u2) + a * (p2 - w2) = 0 ∧
      x * (p0 - p2) + y * (p1 - u2) + (p2 - w2) = 0 ∧
      f * (p0 - p2) + g * (p1 - u2) + k * (p2 - w2) + (p3 - w3) = 0 ∧
      (p1 + a * p2) - (u2 + a * w2) = 0 ∧ (u1 + a * u2) + a * (u2 + a * w2) = s2 ∧
      x * (p1 + a * p2) + y * (u1 + a * u2) + (u2 + a * w2) = 0 ∧
      f * (p1 + a * p2) + g * (u1 + a * u2) + k * (u2 + a * w2) + (u3 + a * w3) = 0 ∧
      (x * p0 + y * p1 + p2) - (x * p2 + y * u2 + w2) = 0 ∧
      (x * p1 + y * u1 + u2) + a * (x * p2 + y * u2 + w2) = 0 ∧
      x * (x * p0 + y * p1 + p2) + y * (x * p1 + y * u1 + u2) + (x * p2 + y * u2 + w2) = s3 ∧
      f * (x * p0 + y * p1 + p2) + g * (x * p1 + y * u1 + u2) + k * (x * p2 + y * u2 + w2) +
        (x * p3 + y * u3 + w3) = 0 ∧
      f * (f * p0 + g * p1 + k * p2 + p3) + g * (f * p1 + g * u1 + k * u2 + u3) +
        k * (f * p2 + g * u2 + k * w2 + w3) + (f * p3 + g * u3 + k * w3 + z3) = s4 := by
  have e : ∀ i j, (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ) i j =
      Matrix.diagonal ![s1, s2, s3, s4] i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e13 := e 1 3
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  have e23 := e 2 3
  have e33 := e 3 3
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, neg_smul, Matrix.neg_cons,
    Matrix.neg_empty, Matrix.empty_vecMul, add_zero, zero_add, Matrix.add_cons,
    Matrix.empty_add_empty, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.empty_mul,
    Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_four,
    mul_one, Matrix.cons_val_one, mul_zero, Matrix.cons_val, mul_neg, neg_add_rev, neg_neg,
    Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
    Fin.reduceEq, one_ne_zero] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e33
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e03, by linear_combination e10, by linear_combination e11,
    by linear_combination e12, by linear_combination e13, by linear_combination e20,
    by linear_combination e21, by linear_combination e22, by linear_combination e23,
    by linear_combination e33⟩

/-- Hansen, Exercise 15.18(b), p. 548: (helper) the equations `AΣA′ = diag(σ₁², σ₂², σ₃²)` for
Kilian's system `A = [[1, 0, 0], [0, 1, a₂₃], [a₃₁, a₃₂, 1]]` and a symmetric `Σ`. -/
theorem ex15_18_eqs {b x y s1 s2 s3 p q r u v w : ℝ}
    (h : !![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ = Matrix.diagonal ![s1, s2, s3]) :
    p = s1 ∧ q + b * r = 0 ∧ x * p + y * q + r = 0 ∧ (u + b * v) + b * (v + b * w) = s2 ∧
      x * (q + b * r) + y * (u + b * v) + (v + b * w) = 0 ∧
      x * (x * p + y * q + r) + y * (x * q + y * u + v) + (x * r + y * v + w) = s3 := by
  have e : ∀ i j, (!![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ) i j = Matrix.diagonal ![s1, s2, s3] i j :=
    fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e11 := e 1 1
  have e12 := e 1 2
  have e22 := e 2 2
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.add_cons, Matrix.empty_add_empty,
    zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.transpose_apply, Fin.sum_univ_three, mul_one, Matrix.cons_val_one, mul_zero,
    Matrix.cons_val, Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.diagonal_apply_ne, Fin.reduceEq] at e00 e01 e02 e11 e12 e22
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e11, by linear_combination e12, by linear_combination e22⟩

/-- Hansen, Exercise 15.17(b), p. 547: **the system is identified when `a₃₁ ≠ 0`**. Two parameter
vectors `(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃; σ₁², …, σ₄²)` generating the same symmetric `Σ` through
`AΣA′ = D` are equal, provided `σ₁², σ₂², σ₃² > 0` and `a₃₁ ≠ 0`. The IV argument:
`ε_I = e_I − e_GDP` is observed (`σ₁²` identified); it is a relevant instrument for `e_GDP` in the
price equation because `Cov(e_GDP, ε_I)·det A = −a₃₁σ₁²` (this is where `a₃₁ ≠ 0` enters), which
identifies `a₂₃` and `σ₂²`; the GDP equation has instruments `(ε_I, ε_P)` with relevance
determinant `R` satisfying `R·det A = σ₁²σ₂²`; and the funds-rate equation is the projection of
`e_FF` on the other three innovations. -/
theorem exercise_15_17_b
    {a x y f g k s1 s2 s3 s4 a' x' y' f' g' k' s1' s2' s3' s4'
      p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hx : x ≠ 0)
    (h : !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4])
    (h' : !![1, 0, -1, 0; 0, 1, a', 0; x', y', 1, 0; f', g', k', 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a', 0; x', y', 1, 0; f', g', k', 1])ᵀ =
      Matrix.diagonal ![s1', s2', s3', s4']) :
    a = a' ∧ x = x' ∧ y = y' ∧ f = f' ∧ g = g' ∧ k = k' ∧
      s1 = s1' ∧ s2 = s2' ∧ s3 = s3' ∧ s4 = s4' := by
  obtain ⟨E00, E01, E02, E03, E10, E11, E12, E13, E20, E21, E22, E23, E33⟩ := ex15_17_eqs h
  obtain ⟨F00, F01, F02, F03, F10, F11, F12, F13, F20, F21, F22, F23, F33⟩ := ex15_17_eqs h'
  have hs1' : s1 = s1' := by linarith
  subst hs1'
  -- relevance of `ε_I` for `e_GDP`
  have hm2 : (p2 - w2) * (1 - a * y + x) = -x * s1 := by
    linear_combination E02 - x * E00 - y * E01
  have hm2ne : p2 - w2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm2
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hm2.symm
  have hΔ : 1 - a * y + x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm2
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hm2.symm
  have ha : a = a' := by
    have : (a - a') * (p2 - w2) = 0 := by linear_combination E01 - F01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hm2ne)
  subst ha
  have hs2' : s2 = s2' := by linarith
  subst hs2'
  -- relevance determinant of the GDP equation
  have hN2 : (u2 + a * w2) * (1 - a * y + x) = -y * s2 := by
    linear_combination E12 - x * E10 - y * E11
  have hD : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (1 - a * y + x) =
      s1 * s2 := by
    linear_combination (1 - a * y + x) * ((s1 + (p2 - w2)) * E11 +
      (u1 + a * u2) * E00 + a * (p2 - w2) * E10 - (p1 + a * p2) * E01) -
      a * s1 * hN2 + s2 * hm2
  have hDne : (p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD
    exact (mul_pos hs1 hs2).ne' hD.symm
  have hxx : x = x' := by
    have : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (x - x') = 0 := by
      linear_combination (u1 + a * u2) * (E02 - F02) - (p1 - u2) * (E12 - F12)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hDne)
  subst hxx
  have hyy : y = y' := by
    have : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (y - y') = 0 := by
      linear_combination (p0 - p2) * (E12 - F12) - (p1 + a * p2) * (E02 - F02)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hDne)
  subst hyy
  have hs3' : s3 = s3' := by linarith
  subst hs3'
  -- the funds-rate equation: write `d = A₃′c`
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 * (1 - a * y + x) = (f - f') - a * (g - g') + (k - k') :=
    ⟨((f - f') - a * (g - g') + (k - k')) / (1 - a * y + x), by field_simp⟩
  obtain ⟨c0, hd0⟩ : ∃ c0, f - f' = c0 + x * c2 := ⟨f - f' - x * c2, by ring⟩
  obtain ⟨c1, hd1⟩ : ∃ c1, g - g' = c1 + y * c2 := ⟨g - g' - y * c2, by ring⟩
  have hd2 : k - k' = -c0 + a * c1 + c2 := by linear_combination -hc2 - hd0 + a * hd1
  have h0 : s1 * c0 = 0 := by
    linear_combination (E03 - F03) - (p0 - p2) * hd0 - (p1 - u2) * hd1 - (p2 - w2) * hd2 -
      c0 * E00 - c1 * E01 - c2 * E02
  have h1 : s2 * c1 = 0 := by
    linear_combination (E13 - F13) - (p1 + a * p2) * hd0 - (u1 + a * u2) * hd1 -
      (u2 + a * w2) * hd2 - c0 * E10 - c1 * E11 - c2 * E12
  have h2 : s3 * c2 = 0 := by
    linear_combination (E23 - F23) - (x * p0 + y * p1 + p2) * hd0 -
      (x * p1 + y * u1 + u2) * hd1 - (x * p2 + y * u2 + w2) * hd2 - c0 * E20 - c1 * E21 -
      c2 * E22
  have hc0z : c0 = 0 := (mul_eq_zero.1 h0).resolve_left hs1.ne'
  have hc1z : c1 = 0 := (mul_eq_zero.1 h1).resolve_left hs2.ne'
  have hc2z : c2 = 0 := (mul_eq_zero.1 h2).resolve_left hs3.ne'
  have hf : f = f' := by linear_combination hd0 + hc0z + x * hc2z
  have hg : g = g' := by linear_combination hd1 + hc1z + y * hc2z
  have hk : k = k' := by linear_combination hd2 - hc0z + a * hc1z + hc2z
  subst hf hg hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination F33 - E33⟩

/-- Hansen, Exercise 15.17(b), p. 547: the condition `a₃₁ ≠ 0` cannot be dropped: with
`a₃₁ = 0` the parameter vectors `(a₂₃, a₃₂; σ²) = (0, 0; 1, 1, 1, 1)` and `(1, −1; 1, 2, 2, 1)`
(all other free coefficients zero) generate the same
`Σ = [[2, 0, 1, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 0, 1]]`. -/
theorem exercise_15_17_b_a31_zero :
    !![1, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *
        !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1] *
        (!![1, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) ∧
    !![1, 0, -1, 0; 0, 1, 1, 0; 0, -1, 1, 0; 0, 0, 0, 1] *
        !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1] *
        (!![1, 0, -1, 0; 0, 1, 1, 0; 0, -1, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2, 1] : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Hansen, Exercise 15.17(c), p. 547: (general form) if `a_{ij} ≠ 0` and `a_{ji} ≠ 0` for some
`i ≠ j`, the variables `i` and `j` are **simultaneous**: no reordering of the variables makes
`A` lower triangular (recursive). -/
theorem ex15_simultaneous {n : Type*} [LinearOrder n] {A : Matrix n n ℝ} {i j : n}
    (hij : i ≠ j) (h1 : A i j ≠ 0) (h2 : A j i ≠ 0) :
    ¬ ∃ σ : Equiv.Perm n, (A.submatrix σ σ).IsLowerTriangular := by
  rintro ⟨σ, hσ⟩
  have hne : σ.symm i ≠ σ.symm j := fun h0 => hij (σ.symm.injective h0)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hσ (OrderDual.toDual_lt_toDual.2 hlt)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact h1 this
  · have := hσ (OrderDual.toDual_lt_toDual.2 hlt)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact h2 this

/-- Hansen, Exercise 15.17(c), p. 547: output and prices are **simultaneous**, not recursive as in
§15.23: prices respond to GDP (`a₂₃`) and GDP responds to prices (`a₃₂`), so whenever both are
non-zero no ordering of the four variables makes `A` lower triangular. -/
theorem exercise_15_17_c {a x y f g k : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) :
    ¬ ∃ σ : Equiv.Perm (Fin 4),
      ((!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] : Matrix (Fin 4) (Fin 4) ℝ).submatrix
        σ σ).IsLowerTriangular :=
  ex15_simultaneous (i := 1) (j := 2) (by decide) (by simpa using ha) (by simpa using hy)

/-- Hansen, Exercise 15.18(a), p. 547: with the ordering (oil production, output, price) the
restrictions (oil production does not respond to output or price, `a₁₂ = a₁₃ = 0`; output does
not respond to oil production, `a₂₁ = 0`) give `A = [[1, 0, 0], [0, 1, a₂₃], [a₃₁, a₃₂, 1]]`:
three free coefficients and three variances, `3 + 3 = 6 = m(m + 1)/2` for `m = 3`. -/
theorem exercise_15_18_a (b x y : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, b; x, y, 1]
    A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ 3 + 3 = 3 * (3 + 1) / 2 := by
  intro A
  exact ⟨rfl, rfl, rfl, by norm_num⟩

/-- Hansen, Exercise 15.18(b), p. 548: **Kilian's system is identified iff `a₃₁ ≠ 0`**; this is
the "if" part. Two parameter vectors `(a₂₃, a₃₁, a₃₂; σ₁², σ₂², σ₃²)` generating the same
symmetric `Σ` are equal when `σ₁², σ₂² > 0` and `a₃₁ ≠ 0`. The IV argument: `ε₁ = e₁`; it is a
relevant instrument for `e₃` in the output equation since `Σ₁₃(1 − a₂₃a₃₂) = −a₃₁σ₁²`, which
identifies `a₂₃`; then `(a₃₁, a₃₂)` from the price equation with instruments `(ε₁, ε₂)`, whose
relevance rests on `(Σ₂₂ + a₂₃Σ₂₃)(1 − a₂₃a₃₂) = σ₂²`. -/
theorem exercise_15_18_b {b x y s1 s2 s3 b' x' y' s1' s2' s3' p q r u v w : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hx : x ≠ 0)
    (h : !![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ = Matrix.diagonal ![s1, s2, s3])
    (h' : !![1, 0, 0; 0, 1, b'; x', y', 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b'; x', y', 1])ᵀ = Matrix.diagonal ![s1', s2', s3']) :
    b = b' ∧ x = x' ∧ y = y' ∧ s1 = s1' ∧ s2 = s2' ∧ s3 = s3' := by
  obtain ⟨E00, E01, E02, E11, E12, E22⟩ := ex15_18_eqs h
  obtain ⟨F00, F01, F02, F11, F12, F22⟩ := ex15_18_eqs h'
  have hs1' : s1 = s1' := by rw [← E00, ← F00]
  subst hs1'
  have hr : r * (1 - b * y) = -x * s1 := by linear_combination E02 - y * E01 - x * E00
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hr.symm
  have hb : b = b' := by
    have : (b - b') * r = 0 := by linear_combination E01 - F01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hr0)
  subst hb
  have hs2' : s2 = s2' := by rw [← E11, ← F11]
  subst hs2'
  have hk : (u + b * v) * (1 - b * y) = s2 := by
    linear_combination E11 - b * E12 + b * x * E01
  have hk0 : u + b * v ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact hs2.ne hk
  have hy : y = y' := by
    have : (y - y') * (u + b * v) = 0 := by linear_combination E12 - F12 - (x - x') * E01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hk0)
  subst hy
  have hxx : x = x' := by
    have : (x - x') * s1 = 0 := by linear_combination E02 - F02 - (x - x') * E00
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs1.ne')
  subst hxx
  exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [← E22, ← F22]⟩

/-- Hansen, Exercise 15.18(b), p. 548: the "only if" part: with `a₃₁ = 0` the system is not
identified: `(a₂₃, a₃₁, a₃₂; σ²) = (0, 0, 0; 1, 1, 1)` and `(1, 0, −1; 1, 2, 2)` both generate
`Σ = I`. -/
theorem exercise_15_18_b_a31_zero :
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (!![1, 0, 0; 0, 1, 0; 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∧
    !![1, 0, 0; 0, 1, 1; 0, -1, 1] * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (!![1, 0, 0; 0, 1, 1; 0, -1, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2] : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Hansen, Exercise 15.20(a), p. 548: with the ordering (hours growth, GDP growth, differenced
inflation), "hours are long-run unaffected by the output and inflation shocks" (`c₁₂ = c₁₃ = 0`)
and "GDP is long-run unaffected by the demand shock" (`c₂₃ = 0`) say exactly that the long-run
impact matrix `C` is lower triangular. -/
theorem exercise_15_20_a (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 2 = 0) ↔ C.IsLowerTriangular := by
  constructor
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  · intro hC
    exact ⟨hC (by decide), hC (by decide), hC (by decide)⟩

/-- Hansen, Exercise 15.20(b), p. 548: **the model is identified**: for `Σ > 0` and `A(1)`
invertible there is exactly one lower triangular `C` with positive diagonal and
`CC′ = A(1)⁻¹ΣA(1)⁻¹′` (the Cholesky factor, `svar_lr_exists`, `svar_lr_unique`), and then the
impact matrix is `B = A(1)C`, a square root of `Σ`. -/
theorem exercise_15_20_b {Sg A1 : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sg.PosDef)
    (hA : IsUnit A1.det) :
    (∃! C : Matrix (Fin 3) (Fin 3) ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧
      C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ) ∧
      ∀ C : Matrix (Fin 3) (Fin 3) ℝ, C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ →
        (A1 * C) * (A1 * C)ᵀ = Sg := by
  obtain ⟨C, hCl, hCp, hCS, -⟩ := svar_lr_exists hS hA
  refine ⟨⟨C, ⟨hCl, hCp, hCS⟩, fun C' hC' => svar_lr_unique hC'.1 hCl hC'.2.1 hCp hC'.2.2 hCS⟩,
    fun C' hC' => ?_⟩
  calc A1 * C' * (A1 * C')ᵀ = A1 * (C' * C'ᵀ) * A1ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (A1 * A1⁻¹) * Sg * (A1 * A1⁻¹)ᵀ := by
        rw [hC', Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = Sg := by rw [Matrix.mul_nonsing_inv _ hA]; simp

end Hansen.MultivariateTimeSeries
