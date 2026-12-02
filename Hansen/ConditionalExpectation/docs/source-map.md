# Source map: Hansen Chapter 2

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 2,
Conditional Expectation and Projection, pp. 12–60, with Exercises 2.1–2.22. Lean names are
relative to `Hansen.ConditionalExpectation`; modules are in `HANConditionalExpectation/`.
Departures and printed errors are in [corrections](corrections.md).

Reused from dependencies: `LS.LinearProjections.theorem_B_1_1`, `lp_mse`, `lp_cov`, `lp_mean`,
`lp_coef`, `lp_trace_outer`, `lp_IsLinearProjection` (Ljungqvist–Sargent, `LSLinearProjections`)
for Theorem 2.10 and the centred projection; `Econometrics.MatrixAlgebra.eq_A_3` (F1, Hansen's
(A.3)) for (2.43); `Econometrics.MatrixAlgebra.theorem_A_6_1`, `theorem_A_6_3` (F1) for the
first-order condition of the minimisation box. Mathlib supplies the conditional expectation,
conditional variance, the law of total variance, conditional independence and regular conditional
distributions. The declared dependency `EMFAsymptotics` (F4) is not used. Hayashi's
`Hayashi.LargeSampleTheory.prop_2_7` (best predictor), `prop_2_8`, `eq_2_9_6` (best linear
predictor) cover parts of Theorems 2.7 and 2.9 in their own form; that project is not a declared
dependency, so the Hansen forms are proved here.

## §§2.1–2.6 Introduction, wages, conditional expectation, logs, CEF (pp. 12–20) — `CEF`, `LogsPercentages`

| Source | Claim | Lean |
| --- | --- | --- |
| §§2.1–2.3 | CPS wage distribution, Tables 2.1 and figures | not formalised (empirical) |
| (2.2), p. 16 | `log a − log b = log(1 + p/100)` | `eq_2_2` |
| (2.3), p. 16 | `log(1 + x) = x + O(x²)` | `eq_2_3`, `log_one_add_sub_le` |
| p. 16 | "within 0.001 for `|x| ≤ 0.1`" — false | `log_approx_printed_false`; corrected `log_approx_corrected` (correction 1) |
| p. 17 | "less than 0.1 percentage points for `|p| ≤ 10`" — false | `pct_approx_printed_false`; corrected `pct_approx_corrected` (correction 2) |
| p. 17 | `100(E log X₂ − E log X₁) = 100(log θ₂ − log θ₁)` | `geometric_mean_log_diff` |
| p. 17, Table 2.2 | average wages | not formalised (empirical) |
| §2.5, p. 19 | the CEF `m(x) = E[Y | X = x]`, `m(X) = E[Y | X]` | `cef`, `cefFn`, `cef_exists_fn`, `cef_eq_cefFn_comp`, `cefFn_stronglyMeasurable`, `cef_stronglyMeasurable` |
| §2.6, (2.5)–(2.6), pp. 19–20 | conditional density and `m(x) = ∫ y f(y | x)dy` | the density case of `cef` (Theorem 2.13); `ciaRegression` and `exercise_2_8` use the regular conditional distribution; Exercise 2.16 computes (2.6) for a density |

## §2.7 Law of iterated expectations (pp. 20–22) — `CEF`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 2.1 | `E[E[Y | X]] = E[Y]` | `theorem_2_1` |
| p. 21 | the discrete and continuous forms; `3.05 × 0.57 + 2.81 × 0.43 = 2.95` | special cases of `theorem_2_1`; the numeric example is empirical (rounded), not formalised |
| Theorem 2.2 | `E[E[Y | X₁, X₂] | X₁] = E[Y | X₁]` | `theorem_2_2`, `theorem_2_2_sigma` (nested σ-algebras), `cef_comap_fst_le` |
| p. 21 | `E[X | X] = X`, `E[g(X) | X] = g(X)` | `cef_cef`, `cef_comp_stronglyMeasurable` with Mathlib `condExp_of_stronglyMeasurable` |
| Theorem 2.3, (2.7) | `E[g(X)Y | X] = g(X)E[Y | X]` | `theorem_2_3_cond` (correction 3) |
| Theorem 2.3, (2.8) | `E[g(X)Y] = E[g(X)E[Y | X]]` | `theorem_2_3`; printed hypothesis refuted `theorem_2_3_printed_false` (correction 3) |

## §§2.8–2.10 CEF error, intercept-only model, regression variance (pp. 22–25) — `CEF`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 22, (2.9) | `e = Y − m(X)`, `Y = m(X) + e` | `cefErr`, `eq_2_9`, `cefErr_integrable` |
| Theorem 2.4.1–2.4.4 | `E[e | X] = 0`; `E[e] = 0`; `E|Y|ʳ < ∞ ⇒ E|e|ʳ < ∞`; `E[h(X)e] = 0` | `theorem_2_4_1`, `theorem_2_4_2`, `theorem_2_4_3`, `theorem_2_4_4` |
| pp. 23–24 | `e = Xu` with `X, u` independent `N(0, 1)`: mean independent, not independent | `mean_indep_not_indep` (`Examples`) |
| Figure 2.5 | joint density of error and experience | not formalised (empirical) |
| §2.9, p. 24 | intercept-only model `m(X) = E[Y] = μ` | `cef_intercept_only` |
| Theorem 2.5 | `E[Y²] < ∞ ⇒ σ² = var[e] = E[e²] < ∞` | `theorem_2_5` |
| Theorem 2.6 | `var[Y] ≥ var[Y − E[Y | X₁]] ≥ var[Y − E[Y | X₁, X₂]]` | `theorem_2_6`, `theorem_2_6_sigma`, `cef_var_err_sigma` |
| proof p. 57, (2.60)–(2.62) | variance decomposition `var[Y] = var[e] + var[E[Y | X]]` | `theorem_2_8`, `exercise_2_6`; the monotonicity is proved through the best-predictor property instead |

## §2.11 Best predictor (pp. 25) — `CEF`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.10) and the derivation | `E[(Y − g(X))²] = E[e²] + E[(m(X) − g(X))²]` | `cef_mse_decomp_sigma`, `cef_orth_sigma` |
| Theorem 2.7 | `E[(Y − g(X))²] ≥ E[(Y − m(X))²]` | `theorem_2_7`, `theorem_2_7_sigma`; minimiser unique a.s. `cef_best_predictor_unique` |
| p. 25 | intercept-only: the mean minimises the MSE | `exercise_2_15` |

## §§2.12–2.13 Conditional variance, homo/heteroskedasticity (pp. 26–28) — `CEF`, `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 2.1 | `σ²(x) = var[Y | X = x]` | `cvar` (Mathlib `condVar`) |
| Definition 2.2 | `σ²(X) = var[e | X] = E[e² | X]` | `def_2_2`, `cvar_cefErr` |
| p. 26 | "conditional standard deviation … 3.05 and 2.81" | not formalised (empirical; correction 5) |
| Theorem 2.8 | `var[Y] = E[var[Y | X]] + var[E[Y | X]]` | `theorem_2_8` (Mathlib `integral_condVar_add_variance_condExp`) |
| p. 27 | description of the two terms | `cef_within_group` (correction 4) |
| p. 27 | `σ² = E[e²] = E[σ²(X)]` | `cef_sigma2_eq_integral_cvar` |
| (2.11), p. 27 | `u = e/σ(X)`: `E[u | X] = 0`, `var[u | X] = 1`; `Y = m(X) + σ(X)u` | `eq_2_11`, `eq_2_11_repr` (correction 6) |
| Definitions 2.3–2.4 | homoskedastic, heteroskedastic | `IsHomoskedastic`, `IsHeteroskedastic`; instances `homoskedastic_instance`, `heteroskedastic_instance` (`Examples`) |
| p. 28 | spelling box | not formalised (narrative) |

## §§2.14–2.17 Regression derivative, linear CEF, dummy variables (pp. 29–33) — `CEF`

| Source | Claim | Lean |
| --- | --- | --- |
| §2.14 | regression derivative: partial derivative or binary difference | definitions; linear case `linear_cef_deriv`, `linear_cef_binary` |
| (2.12)–(2.13) | linear CEF `m(x) = x′β`, `∇m(x) = β` | `linear_cef_deriv`, `linear_cef_binary`; the linear CEF and homoskedastic linear CEF models are the hypotheses `cef =ᵐ X′β`, `IsHomoskedastic` |
| (2.14), p. 31 | quadratic CEF; `∂m/∂x₁ = β₁ + 2x₁β₃ + x₂β₅`, `∂m/∂x₂ = β₂ + 2x₂β₄ + x₁β₅` | `eq_2_14_deriv_one`, `eq_2_14_deriv_two` |
| (2.15)–(2.16), p. 31–32 | one dummy: `β₁ = μ₁ − μ₀`, `β₂ = μ₀` | `dummy_one` |
| p. 32 | two dummies with interaction: `β₁ … β₄` | `dummy_two` |
| p. 32 | three dummies: eight regressors | `exercise_2_9` (the `2 × 3` case) and `dummy_two`; general `p`: not formalised (finite-dimensional algebra; illustrated for `p ≤ 2`) |
| p. 33 | no-interaction model has `p + 1` coefficients | correction 7 (misprint) |
| p. 33 | categorical `X₃` and dummies `X₄, X₅`: `E[Y | X₃] = β₁X₄ + β₂X₅ + β₃`, `X₄X₅ = 0` | `dummy_categorical` |
| p. 33 | `E[Y | X₃] = E[Y | X₄, X₅]` | `dummy_categorical_sigma` |

## §§2.18–2.21 Best linear predictor (pp. 34–41) — `LinearProjection`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 2.1 | `E[Y²] < ∞`, `E‖X‖² < ∞`, `Q_XX > 0` | `Assumption21`; instances `assumption21_gaussian` (jointly Gaussian), `nonlinear_cef_assumption21` (`Examples`) |
| (2.17), Definition 2.5, (2.18) | `S(β)`, best linear predictor, projection coefficient | `mspe`, `IsLinearProjCoef`, `blp`, `projCoef` |
| (2.19) | `S(β) = E[Y²] − 2β′E[XY] + β′E[XX′]β` | `eq_2_19` |
| (2.20)–(2.22) | first-order condition, normal equations, `β = Q_XX⁻¹Q_XY` | `eq_2_21`, `theorem_2_9_2`, `minimization_box_foc` |
| (2.23)–(2.27) | projection error, `E[Xe] = 0` | `projErr`, `theorem_2_9_4`, `lp_cross_moment` |
| (2.28) | `E[e] = 0` with a constant; `cov(Xⱼ, e) = 0` | `theorem_2_9_5`, `eq_2_28_cov` |
| Theorem 2.9.1 | `E[XX′]`, `E[XY]` finite | `theorem_2_9_1` |
| Theorem 2.9.2 | `β` exists, is unique, `= (E[XX′])⁻¹E[XY]` | `theorem_2_9_2` |
| Theorem 2.9.3 | `P(Y | X) = X′(E[XX′])⁻¹E[XY]` | `theorem_2_9_3` |
| Theorem 2.9.4 | `E[e²] < ∞`, `E[Xe] = 0` | `theorem_2_9_4` (correction 13 on the proof) |
| Theorem 2.9.5 | constant ⇒ `E[e] = 0` | `theorem_2_9_5` |
| Theorem 2.9.6 | `E|Y|ʳ, E‖X‖ʳ < ∞ ⇒ E|e|ʳ < ∞` | `theorem_2_9_6` (all `r`) |
| box p. 37 | `α′Q_XXα = E[(α′X)²] ≥ 0`; `Q_XX > 0` iff no `α ≠ 0` with `α′X = 0` | `qXX_quad`, `qXX_posSemidef`, `qXX_posDef_iff`, `qXX_transpose` |
| box p. 37, (2.29) | identification; multiple solutions when `Q_XX` is singular | `theorem_2_9_2`; `eq_2_29_not_identified` (correction 8) |
| box p. 38, (2.30)–(2.33) | unique minimiser of `a − 2b′x + x′Cx`: calculus and algebraic proofs | `minimization_box_foc`, `minimization_box_complete`, `minimization_box` |
| §2.19, (2.34)–(2.35), Figure 2.6 | empirical projections | not formalised (empirical) |
| (2.36) | `σ² = Q_YY − Q_YXQ_XX⁻¹Q_XY` | `eq_2_36` |
| (2.37)–(2.38) | projection with an intercept, centred form | `mspeAffine`, `mspeAffine_eq_lp_mse`; centred form `LS.LinearProjections.lp_proj_centered` |
| Theorem 2.10, (2.39)–(2.40) | `α = μ_Y − μ_X′β`, `β = var[X]⁻¹cov(X, Y)` | `theorem_2_10` (corollary of `LS.LinearProjections.theorem_B_1_1`) |

## §§2.22–2.25 Sub-vectors, coefficient decomposition, omitted variables, best approximation (pp. 41–44) — `Partitioned`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.41)–(2.42) | partition `X = (X₁, X₂)`, `Q_XX` in blocks | `catX`, `qXZ`, `qXX_catX`, `qXY_catX`, `catX_dot`, `assumption21_left`, `assumption21_right` |
| (2.43) | partitioned inverse | `eq_2_43` (F1 `eq_A_3`), `part_dets` |
| p. 42 | `β₁ = Q₁₁·₂⁻¹Q₁Y·₂`, `β₂ = Q₂₂·₁⁻¹Q₂Y·₁` | `eq_2_43_beta`, `part_inv_mulVec_inl`, `part_inv_mulVec_inr` |
| §2.23, (2.44) | `γ₂ = Q₂₂⁻¹Q₂₁`, `E[u₁²] = Q₁₁·₂`, `E[u₁Y] = Q₁Y·₂`, `β₁ = E[u₁Y]/E[u₁²]` | `coef_decomposition` |
| §2.24, (2.45) | `γ₁ = β₁ + Γ₁₂β₂`, `Γ₁₂ = Q₁₁⁻¹Q₁₂` the projection of `X₂` on `X₁` | `ovb_short_long`, `ovb_gamma_col`, `part_proj_of_orth` |
| p. 43 | `γ₁ = β₁` iff `Γ₁₂ = 0` or `β₂ = 0` | `ovb_iff` |
| p. 43 | education/ability example | narrative; not formalised |
| p. 44 | three nested projections: `γ₁ = β₁ + Γ₁₂β₂ + Γ₁₃β₃`, `δ₁ = β₁ + Γ₁₃·₂β₃` | `ovb_three_short`, `ovb_three_medium` |
| p. 44 | the two biases cannot be ranked | `ovb_cannot_rank`, `ovb_example_posDef` (`Examples`) |
| §2.25, (2.46)–(2.48) | `d(β)`, best linear approximation = best linear predictor | `approxErr`, `approxErr_eq`, `eq_2_47_moment`, `eq_2_46_48` |

## §§2.26–2.29 Regression to the mean, reverse regression, limitations, random coefficients (pp. 45–48) — `Applications`, `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.49), p. 45 | `α = (1 − β)μ`, `P(Y | X) = (1 − β)μ + Xβ` | `regression_to_mean_weights` (correction 9) |
| p. 45 | `β = corr(X, Y)`, `|β| ≤ 1`, `= 1` only if `Y = X` | `regression_to_mean_abs`, `regression_to_mean_eq_one`, `rtm_quad` |
| p. 45 | `var[Y] = β²var[X] + var[e]`; `var[Y] < var[X]` iff `β² < 1 − var[e]/var[X]` | `regression_var_decomp`, `regression_var_lt_iff` |
| p. 45 | regression fallacy: `β < 1` does not imply `var[Y] < var[X]` | `regression_fallacy` |
| p. 46, Galton, Secrist | history | not formalised (narrative) |
| (2.50)–(2.51), p. 46 | reverse regression `β* = β`, `α* = α`; inverting is not a projection | `reverse_regression`, `reverse_regression_not_inverse` |
| §2.28, pp. 46–47 | `Y = X + X²`, `X ∼ N(0, 1)`: projection `X + 1`, error `X² − 1` uncorrelated with `X` but not a CEF error; CEF ≠ projection | `nonlinear_cef_assumption21`, `nonlinear_cef_blp`, `nonlinear_cef_cef`, `nonlinear_cef_err`, `nonlinear_cef_ne_blp` |
| Figure 2.7, footnote 11 | projections on two groups | not formalised (figure) |
| §2.29, Theorem 2.11 | random coefficients: `E[Y | X] = X′β`, `var[Y | X] = X′ΣX` | `theorem_2_11_mean`, `theorem_2_11_var`, `indep_cef_mul` |

## §2.30 Causal effects (pp. 48–54) — `Applications`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.52), Definition 2.6, (2.53) | potential outcomes, causal effect `C(U)` | `causalEffect` |
| Definition 2.7 | `ACE = E[C(U)]` | `ace` |
| p. 50 | independent treatment: treated − untreated means = ACE | `ace_of_indep` (correction 10) |
| p. 49–51, footnotes 12–13, Table 2.3 | Jennifer–George: `P[college | J] = 62.5%`, `| G] = 37.5%`, cell counts, means $8.75 and $17.00, difference $8.25, ACE $7 | `jgProb`, `jgWage`, `jg_footnotes`, `jg_table_2_3`, `jg_regression_vs_ace` |
| Figure 2.8 | | not formalised (figure) |
| (2.54), Definition 2.8 | `C(X, U)`, `ACE(x)`, `ACE` | `aceX` (with `causalEffect` per `x`); `ACE(X) = E[C(X, U) | X]` in `theorem_2_12` |
| Definition 2.9 | conditional independence assumption | Mathlib `CondIndepFun` (hypothesis of `theorem_2_12`) |
| p. 52, (2.55) | `m(d, x) = ∫ h(d, x, u)f(u | x)du`, `∇m(d, x) = ACE(x)` | `ciaRegression`, `theorem_2_12` |
| Theorem 2.12 | CIA ⇒ `∇m(d, x) = ACE(x)` | `theorem_2_12` (correction 20) |
| p. 53 | CIA holds given the test score; ACE(H) = $8.50, ACE(L) = $5.50, ACE = $7 | `jg_cia`, `jg_conditional_ace` |
| Table 2.4, (2.56) | cell counts and means; regression coefficients 1.00, 5.50, 3.00, 8.50 | `jg_table_2_4_counts`, `jg_table_2_4` |

## §§2.31–2.32 Existence, identification (pp. 54–56) — `Identification`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 2.13, (2.57) | existence of `m` with `E[1{X ∈ 𝒳}Y] = E[1{X ∈ 𝒳}m(X)]`; a.e. uniqueness | `theorem_2_13_exists`, `theorem_2_13_unique` |
| p. 55 | measurability remark | built into the statements (measurable sets) |
| Definition 2.10 | identification | `IsIdentifiedOn` |
| p. 55 | the mean is identified on `E|Y| < ∞` | `mean_identified` |
| Theorem 2.14 | the CEF is identified almost everywhere | `theorem_2_14` |
| p. 55 | censoring `Y* = min(Y, τ)`, `F*` | `censor`, `cdfY`, `censored_cdf`; `censored_cdf_printed_false` (correction 11) |
| p. 56 | the mean is not identified from `F*` unless there is no censoring | `censored_mean_not_identified`, `censored_mean_no_censoring` (correction 12) |
| p. 56 | normal `(μ, σ²)` identified from the censored law | not formalised: needs the Gaussian distribution function's injectivity in `(μ, σ²)` on a half-line (derivative of the censored cdf and a polynomial identity of the log-density); deferred within this project's budget |
| p. 56 | quantiles `q_α` identified for `α ≤ P[Y ≤ τ]` | `quantileY`, `censored_quantile_identified` |

## §2.33 Technical proofs (pp. 56–58)

| Source | Claim | Lean |
| --- | --- | --- |
| proofs of Theorems 2.1–2.3 (densities) | | measure-theoretic proofs: `theorem_2_1`, `theorem_2_2`, `theorem_2_3` |
| proof of Theorem 2.4 (Minkowski) | | `theorem_2_4_3` |
| proof of Theorem 2.6 | | `theorem_2_6_sigma` |
| proof of Theorem 2.9 | | `theorem_2_9_1` … `theorem_2_9_6` (correction 13) |

## §2.34 Exercises (pp. 58–60) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 2.1 | `E[E[E[Y | X₁, X₂, X₃] | X₁, X₂] | X₁] = E[Y | X₁]` | `exercise_2_1`, `exercise_2_1_sigma` |
| Exercise 2.2 | `E[Y | X] = a + bX ⇒ E[YX] = aE[X] + bE[X²]` | `exercise_2_2` |
| Exercise 2.3 | Theorem 2.4.4 via LIE | `exercise_2_3` |
| Exercise 2.4 | `E[Y | X]`, `E[Y² | X]`, `var[Y | X]` from the table | `ex24Prob`, `exercise_2_4` |
| Exercise 2.5 | `σ²(X)` is the best predictor of `e²` | `exercise_2_5` ((b) is narrative) |
| Exercise 2.6 | `var[Y] = var[m(X)] + σ²` | `exercise_2_6` |
| Exercise 2.7 | `σ²(X) = E[Y² | X] − (E[Y | X])²` | `exercise_2_7` |
| Exercise 2.8 | Poisson: `E[Y | X] = var[Y | X] = λ(X)` (hint: Poisson mean and variance) | `exercise_2_8`, `ex28_mean`, `ex28_sq`, `ex28_hasSum_mean`, `ex28_hasSum_fact2` |
| Exercise 2.9 | binary × three-category saturated regression | `exercise_2_9` |
| Exercise 2.10 | True: `E[e | X] = 0 ⇒ E[X²e] = 0` | `exercise_2_10` |
| Exercise 2.11 | False | `exercise_2_11` |
| Exercise 2.12 | False | `exercise_2_12` |
| Exercise 2.13 | False | `exercise_2_13` |
| Exercise 2.14 | False | `exercise_2_14` (with `ex214e`, `ex214G`, `ex214P`, `ex214pos`, `ex214neg`, `ex214_pos_add_neg`, `ex214_pos_mul_neg`, `ex214_pos_sq`, `ex214_neg_sq`, `ex214_measurable`, `ex214_cef`, `ex214_int`, `ex214_mom`, `ex214_low`) |
| Exercise 2.15 | intercept-only: `α = E[Y]` | `exercise_2_15` |
| Exercise 2.16 | density `(3/2)(x² + y²)`: moments, `β = −15/73`, `α = 55/73`, `m(x) = (6x² + 3)/(12x² + 4)`, they differ | `ex216f`, `exercise_2_16_marginal`, `exercise_2_16_first`, `exercise_2_16_moments`, `exercise_2_16` |
| Exercise 2.17 | `E[g(X, m, s)] = 0` iff `m = μ`, `s = σ²` | `exercise_2_17` |
| Exercise 2.18 | (a) `Q_XX` singular; (b) best linear predictor by reparametrisation | `exercise_2_18_a`, `exercise_2_18_b` |
| Exercise 2.19 | (2.47)–(2.48) | `exercise_2_19` (`eq_2_46_48`) |
| Exercise 2.20 | (2.57) holds with the density formula (2.6) | not formalised: the density-level Fubini computation; (2.57) for the CEF in general is `theorem_2_13_exists`, of which (2.6) is the density case |
| Exercise 2.21 | (a) `γ₁ = β₁` iff `E[X³]β₂ = 0`; (b) `γ₁ = θ₁` iff `θ₂ = 0` | `exercise_2_21_a`, `exercise_2_21_b` (correction 21) |
| Exercise 2.22 | omitting `X₂`: `E[u | X₁] = 0`, `E[u² | X₁] = σ² + E[w² | X₁]` | `exercise_2_22` (correction 14) |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
