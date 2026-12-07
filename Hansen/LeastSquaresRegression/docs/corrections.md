# Corrections and departures: Hansen Chapter 4

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 4,
Least Squares Regression, pp. 98–137. Every formula used was read from the page images or the
(clean TeX) text layer. Lean names are relative to `Hansen.LeastSquaresRegression`; every book item
is located in the [source map](source-map.md).

## Printed errors

1. **Proof of Theorems 4.4–4.5, §4.24, pp. 132–133 — the proof fails.** The truncation
   `ψ_c(y) = y·1{|X'Σ⁻¹y| ≤ c} − E[Y·1{|X'Σ⁻¹Y| ≤ c}]` truncates `y` only along `X'Σ⁻¹y`, so the
   claimed bound `|ψ_c(y)| ≤ 2c` is false when `n > k`: with `n = 2`, `k = 1`, `X = (1, 0)'`,
   `Σ = I₂`, for every law of `Y` and every `c > 0` the point `y = (0, 2c + |a₂| + 1)` passes the
   truncation but `|ψ_c(y)₂| > 2c` (`gm_printed_psi_unbounded`). The consequence that the proof
   needs, `|ψ_c(y)'Σ_c⁻¹Xβ| < 1` for `‖β‖ ≤ 1/(2c)`, would in addition need `‖Σ_c⁻¹X‖ ≤ 1`, and it is
   false: for the discrete law with probabilities `1/4, 1/4, 1/20, 1/20, 1/5, 1/5` on
   `(0, ±1/2)`, `±(2, 2)`, `±(1, −1)` (`E[Y] = 0`, `Σ = E[YY'] = diag(4/5, 37/40)`), `X = (1, 0)'`
   and `c = 5/4`, the truncation keeps `|Y₁| ≤ 1`, `E[Y·1{…}] = 0`,
   `Σ_c = [2/5 −2/5; −2/5 21/40] > 0`, `Σ_c⁻¹X = (21/2, 8)'`, and for `β = −2/5` (`|β| = 1/(2c)`)
   the "density" `f_β(y) = f(y)(1 + ψ_c(y)'Σ_c⁻¹Xβ)` has `1 + ψ_c'Σ_c⁻¹Xβ = −3/5 < 0` at
   `y = (0, 1/2)`, which has probability `1/4` (`gm_printed_bound_false`). So (4.61) fails and
   `f_β` is not a density. A second gap: the step `var[β̃] ≥ I_c⁻¹ ≥ (X'Σ_c⁻¹X)⁻¹` needs `I_c > 0`,
   which is not shown. (Notation slip: `B ⊂ ℝᵐ` should be `B ⊂ ℝᵏ`.)

   **Repair** (proved: `gm_tilt_identity`, `gm_cr_bound`, `gm_submodel_bound`, `theorem_4_5`).
   Truncate on the Euclidean norm, `trunc_c(y) = (y − Xβ₀)·1{‖y − Xβ₀‖ ≤ c}` (`gmTrunc`), so
   `|ψ_c| ≤ 2c` coordinatewise; let `Σ_c = Cov(Y − Xβ₀, trunc_c)`, `W = Σ_c⁻¹X`, and tilt only along
   `t·e_l` with `0 < t ≤ 1/(2(B + 1))`, `B = 2cΣᵢ|Wᵢₗ|`, so that `1 + tψ_c'We_l ∈ [1/2, 3/2]`. The
   tilted law has finite second moments and mean `X(β₀ + te_l)`; unbiasedness there gives
   `Cov(β̃, trunc_c)Σ_c⁻¹X = I`. Instead of the Cramér–Rao inequality with `I_c⁻¹`, use
   `var[β̃] − K⁻¹ = var[β̃ − K⁻¹S] + K⁻¹(K − var[S])K⁻¹ ≥ 0` with `S = X'Σ_c⁻¹trunc_c`,
   `K = X'Σ_c⁻¹X ≥ var[S]` (since `Σ_c − var[trunc_c] = E[trunc_c]E[trunc_c]' ≥ 0`); this needs
   neither `I_c > 0` nor a bound on `‖Σ_c⁻¹X‖`. Finally `Σ_c → σ²Σ` as `c → ∞` (dominated
   convergence), and the bound `(X'Σ_c⁻¹X)⁻¹ → σ²(X'Σ⁻¹X)⁻¹` passes to the limit.

2. **(4.40), p. 114 — false as printed.** "`V̂^HC0 < V̂^HC2 < V̂^HC3`, `A < B` meaning `B − A`
   positive definite." Only the positive semidefinite order holds (`eq_4_40`, Exercise 4.10
   `exercise_4_10`): the differences are `(X'X)⁻¹(Σ cᵢXᵢXᵢ'êᵢ²)(X'X)⁻¹` with `cᵢ ≥ 0`, which is
   singular whenever, e.g., the fit is perfect. Counterexample (`eq_4_40_printed_false`): the
   intercept-only regression on two observations (`hᵢᵢ = 1/2`) with `Y = 0` has all residuals
   zero, so `V̂^HC0 = V̂^HC2 = V̂^HC3 = 0`. The stated reason "`(1 − hᵢᵢ)⁻² > (1 − hᵢᵢ)⁻¹ > 1`" also
   fails when `hᵢᵢ = 0` (`Xᵢ = 0`).

3. **§4.18, p. 121 — `R̄²` has the degrees of freedom swapped.** The display
   `R̄² = 1 − s²/σ̃²_Y = 1 − (n − 1)⁻¹Σêᵢ²/((n − k)⁻¹Σ(Yᵢ − Ȳ)²)`: the first form is right
   (`rbarSq`, `R̄² = 1 − ((n − 1)/(n − k))(1 − R²) ≤ R²`, `fit_rbarSq`); the second equals
   `1 − ((n − k)/(n − 1))(1 − R²)`, which exceeds `R²` whenever `k ≥ 2` and `Σêᵢ² > 0`
   (`fit_rbarSq_printed_false`). Concrete case (`fit_rbarSq_printed_instance`): an intercept and
   `x = (−1, 0, 1)'`, `Y = (1, −2, 1)'`: `R² = 0`, the printed form gives `1/2`, `R̄² = −1`.

4. **Exercise 4.20, p. 137 — imprecise.** "Find the (conditional) covariance matrix for `β̂ − β̃`"
   is followed by the display `E[(β̂ − β̃)(β̂ − β)' | X]`, the covariance of `β̂ − β̃` with `β̂`. Both
   equal `V_OLS − V_GLS` (`exercise_4_20`), so the answer is unaffected.

5. **Exercise 4.21, p. 137 — inconsistent denominators.** `R̂² = 1 − ê'ê/(Y'Y)` (uncentred)
   but `R̃² = 1 − ẽ'ẽ/(Y*'Y*)` with `Y* = Y − Ȳ`. With either convention the GLS-residual `R²` is the
   smaller: OLS minimises the sum of squared residuals and `Y*'Y* ≤ Y'Y` (`exercise_4_21`,
   `ex_tss_le`).

6. **§4.21, p. 127 — wording.** "the exact variance is appropriately a multiple `ρN` of the
   conventional formula" should read "approximately"; the exact factor is `1 + ρ(N − 1)`
   ((4.53), `eq_4_53`).

7. **§4.21 vs §4.23 — inconsistent data description.** §4.21 says the estimation sample has
   `G = 121` schools, §4.23 (p. 132) says "the application uses 111 schools. Thus `G = 111`".
   Empirical; not formalised.

8. **Typos.** "fdunknown" (Exercise 4.7), "heteroskedaticity" and "simplication" (§4.22),
   "textbook website.." (Exercise 4.26). Not formalised.

## Departures and added conditions

9. **Conditioning on `X`** (as Hayashi's Chapter 1, `Hayashi.FiniteSampleOLS`, corrections item
   10). Statements "conditional on `X`" are proved for a fixed regressor matrix `X` of full column
   rank and a random error vector with `E[e] = 0`, `var[e] = D` (Hansen's `E[e | X] = 0`,
   `var[e | X] = D`); homoskedasticity (Assumption 4.3) is Hayashi's `ErrorMoments` with `V = I`.
   Each such statement then holds for every realisation of `X`. The measure-theoretic step from
   i.i.d. sampling to `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ]` ((4.4)) and to the diagonal form of `D`
   ((4.8)) is proved separately (`eq_4_4`, `eq_4_8`, from F3's conditional independence lemma, as
   Hayashi's Chapter 1 RQ 1.1.2); the fixed-`X` results take `D` as given, diagonal where
   Hansen's argument uses (4.8).

10. **Theorems 4.4–4.5, the class of unbiased estimators.** The theorems say "if `β̃` is an
    unbiased estimator of `β`" without naming the model over which unbiasedness holds. The proof
    applies unbiasedness to auxiliary laws whose mean is `Xβ` but whose variance is not `σ²Σ`, so
    the theorems are proved for estimators unbiased in the linear regression model with finite
    variances: `E_F[β̃] = β` for every law `F` of `Y` with finite second moments and `E_F[Y] = Xβ`
    (`IsUnbiasedLR`), and with `var[β̃] < ∞` at the true law (if the variance is infinite the bound
    holds trivially). Linear unbiased estimators, in particular GLS, are in the class
    (`gm_linear_isUnbiasedLR`, `gm_gls_isUnbiasedLR`), and the hypotheses hold for Gaussian data
    (`gm_theorem_4_5_instance`).

11. **Theorem 4.6, p. 112.** The first part is proved conditionally on the sample regressors,
    with `(Xₙ₊₁, eₙ₊₁)` independent of the sample errors (`theorem_4_6`); the condition
    `E[eₙ₊₁Xₙ₊₁] = 0` is not needed (`E[β̂ − β] = 0` suffices). For the second part, `E[σ̃²]` is
    shown to be the average over `i` of the mean-square error of predicting observation `i` from
    the other `n − 1`, `n⁻¹Σᵢ(σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ)` (`theorem_4_6_loo`, `mom_loo_msfe`); Hansen's
    `= MSFEₙ₋₁` is its expectation over i.i.d. regressors, each term having the same law.

12. **§4.13, p. 113, the ratio `≃ κ`.** The finite-sample identity
    `V_β̂/(σ²(ΣXᵢ²)⁻¹) = ΣXᵢ⁴/(σ²ΣXᵢ²)` is proved (`cov_ratio_k1`), and `κ ≥ 1`
    (`cov_kurtosis_ge_one`); the approximation by `κ` is a law-of-large-numbers statement and is not
    formalised, nor are `κ = 3` for normal regressors and `κ = 30` for CPS wages.

13. **Leverage conditions.** HC2, HC3, the prediction errors and `σ̄²` need `hᵢᵢ < 1` (Hansen's
    Chapter 3 Theorem 3.7, corrected); assumed where used. The cluster leave-one-out formulas
    (4.57)–(4.58) need `X₍₋g₎` of full column rank; then `I − X_g(X'X)⁻¹X_g'` is invertible
    (`eq_4_57_4_58`).

14. **§4.3.** `var[Ȳ] = σ²/n` is proved under pairwise independence (`smp_sample_mean`), which
    Assumption 4.1 implies.

15. **Exercise 4.17** is formalised at a fixed value `X = x` (the conditional statements hold for
    each `x`); Exercise 4.13 conditionally on a fixed `X` with independent errors.

## Not formalised (with reason)

16. **Theorem 4.3 (Kinal 1980)**: cited, not proved, by Hansen; deferred under proposal
    decision 6. The unconditional unbiasedness and variance on p. 104 that rest on it are not
    formalised (the law of total variance itself is Hansen's Theorem 2.8, `theorem_2_8` of
    Chapter 2).
17. **CR3 conservative** (p. 128, "you can show"): not formalised; the observation-level analogue
    (HC3 conservative) is `cov_hc3_conservative`.
18. Empirical material: Table 4.1–4.2, (4.43)–(4.44), (4.46), (4.60), the DDK2011 example, §4.17
    code, §§4.22–4.23 advice, Exercise 4.3 (an explanation), Exercise 4.8 (a discussion; WLS is
    GLS with diagonal `Σ`, Hayashi's `gls_wls`), Exercises 4.24–4.26.
