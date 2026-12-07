# Source map: Hansen Chapter 23

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 23,
Nonlinear Least Squares, pp. 772–788, with Exercises 23.1–23.10. Lean names are relative to
`Hansen.NonlinearLeastSquares`; modules are in `HANNonlinearLeastSquares/`. Departures and printed
errors are in [corrections](corrections.md).

Following decision 1 of the programme, the m-estimator theory is not re-proved: Theorems 23.1 and
23.2 are corollaries of Hansen's Theorems 22.3 and 22.4 (`Hansen.MEstimators`, themselves proved
in F6, `Econometrics.ExtremumEstimators`). Also reused: Hansen Chapter 2
(`Hansen.ConditionalExpectation.theorem_2_7_sigma`, the CEF as best predictor), F6
(`eq_7_2_8`, `review_7_2_2`, the coin-toss instance `instP`, `instW`, `inst_mest`), Hayashi
Chapter 7 (`Hayashi.ExtremumEstimators.ngmm_orth_of_condMean`), Chapter 22 (`example_nlls`,
`example_ols_V`, `omegaHat`, `stdErr`), F4 (`RandomSample`, `theorem_6_8_gaussian`) and Miao's
`StructuralEstimation` (`gm_popJac`, `gm_covMat`, `gm_jacobian`, `gm_clm_apply_eq_sum`).

## §23.1 Introduction (pp. 772–773) — `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 772 | nonlinear regression `Y = m(X, θ) + e`, `E[e \| X] = 0` | hypotheses of `theorem_23_2` (`hcm`) |
| p. 772, (23.1) | Box–Cox transformation | `boxCox`, `boxCox_zero`, `boxCox_of_ne`, `boxCox_eq_exp` |
| p. 772 | nests linear (`λ = 1`) and logarithmic (`λ = 0`), continuously | `boxCox_one`, `boxCox_zero`, `boxCox_continuousAt_zero` |
| p. 772, Figure 23.1(a) | graphs | not formalised (figure) |
| p. 772, (23.2) | Box–Cox regression of risk on mortality | `boxCoxReg` (model); application empirical, not formalised |
| p. 773 | CES production function (`ρ ≠ 0`, `ρ = 0`) | `ces`, `ces_inner_pos` |
| p. 773 | `σ = 1/(1 − ρ)`; `σ > 1` iff `ρ > 0`, `σ < 1` iff `ρ < 0` | `ces_sigma_gt_one`, `ces_sigma_lt_one` |
| p. 773 | `ρ = 0` gives Cobb–Douglas (as the limit) | `ces_tendsto_cobbDouglas` |
| p. 773 | `ρ = ν = 1` gives a linear production function | `ces_linear` |
| p. 773 | `ρ → −∞` gives Leontief | `ces_tendsto_leontief` |
| p. 773, footnote 1 | parametrisation in `σ` is more nonlinear | not formalised (advice) |
| p. 773, (23.3) | `log Y = β + (ν/ρ) log(αX₁^ρ + (1 − α)X₂^ρ) + e` | `eq_23_3`; `ρ = 0`: `eq_23_3_cobbDouglas` |
| p. 773 | PSS (2017) application | empirical, not formalised |
| p. 773, (23.4) | regression kink model | `kinkFn`, `kink_linear` |
| p. 773 | slopes `β₁`, `β₂` on the two sides of the kink; continuous | `kink_slope_left`, `kink_slope_right`, `kink_continuous` (corrections 6) |
| p. 773, Figure 23.1(b) | Reinhart–Rogoff kink | not formalised (figure, empirical) |

## §23.2 Identification (pp. 773–774) — `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 773 | correct specification, point identification | `eq_23_5_identified` (F6 `review_7_2_2`) |
| p. 773, (23.5) | `θ₀ = argmin S(θ)`, `S(θ) = E(Y − m(X, θ))²`, from the CEF being the best predictor | `eq_23_5` (Hansen Ch 2 `theorem_2_7_sigma`), `eq_23_5_decomp` (F6 `eq_7_2_8`) |
| p. 774 | misspecification: pseudo-true value; identification assumed | definition in words; not formalised |

## §23.3 Estimation (pp. 774–776) — `Consistency`, `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 774 | `Sₙ(θ)`, `θ̂ = argmin Sₙ`, an m-estimator with `ρ = (Y − m)²` | `nllsRho`, `nlls_Sn` (F6 `mObjective`, `IsMEstimatorMin`) |
| p. 774 | includes OLS when `m` is linear | `nlls_ols` |
| p. 774 | numerical minimisation; residuals | not formalised (computation; `ê` is a definition) |
| pp. 774–775 | concentration (profiling) | `concentration`, `concentration_converse` |
| p. 775, Figure 23.2, Table 23.1 | estimates | not formalised (empirical) |
| p. 776 | t-ratios in nonlinear models | not formalised (advice) |

## §23.4 Asymptotic Distribution (pp. 776–778) — `Consistency`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 777, Assumption 23.1 | i.i.d., continuity, `E Y² < ∞`, envelope, compact `Θ`, identification | hypotheses of `theorem_23_1` (no bundle, corrections 10); instance `theorem_23_1_instance` |
| p. 777, Theorem 23.1 | `θ̂ →p θ₀` | `theorem_23_1` (from `Hansen.MEstimators.theorem_22_3`) |
| p. 777 | `m_θ`, `m_θθ`, `Q = E[m_θi m_θi']`, `Ω = E[m_θi m_θi' eᵢ²]` | `nllsQ`, `nllsOmega`; score and Hessian of `ρ`: `nllsDrho`, `nllsD2rho`, `nlls_score_apply`, `nlls_jac`, `nlls_hasFDerivAt_rho`, `nlls_hasFDerivAt_score` |
| p. 777, Assumption 23.2 | conditions (1)–(6) | hypotheses of `theorem_23_2` (envelopes on `N`, corrections 9); instance `theorem_23_2_instance` |
| p. 778, Theorem 23.2 | `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹)` | `theorem_23_2` (from `Hansen.MEstimators.theorem_22_4`) |
| p. 778 | same structure as OLS with regressor `m_θi` | `theorem_23_2` (sandwich via `Hansen.MEstimators.example_ols_V`); remark otherwise not formalised |
| p. 778 | homoskedasticity: `V = σ²Q⁻¹` | `theorem_23_2_omega_homo` (`Ω = σ²Q`), `theorem_23_2_homoskedastic` |
| pp. 777–778 | discussion of the assumptions | not formalised (remarks) |

## §23.5 Covariance Matrix Estimation (pp. 778–779) — `Covariance`, `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 778 | `m̂_θi = m_θ(Xᵢ, θ̂)` | argument `mh` of `nllsQhat` (definition) |
| p. 778 | Box–Cox `m_θ` for `λ ≠ 0` | `boxCox_mtheta_b0`, `boxCox_mtheta_b1`, `boxCox_mtheta_lam` (from `boxCox_hasDerivAt`); printed third entry false: `boxCox_mtheta_printed_false` (corrections 1) |
| p. 778 | third entry at `λ = 0` | `boxCox_mtheta_lam_zero` (from `boxCox_hasDerivAt_zero`, `boxCox_exp_bound`; corrections 1) |
| p. 778 | estimated third entry `(1 − x^λ̂ + λ̂x^λ̂ log x)/λ̂²` | `boxCox_deriv_alt` (times `β̂₁`, corrections 1) |
| p. 778, (23.6) | `Q̂`, `Ω̂`, `V̂` | `nllsQhat`, `nllsOmegaHat`, `nllsOmegaHat_eq`, `nllsVhat`; PSD: `nllsQhat_posSemidef`, `nllsOmegaHat_posSemidef`, `nllsVhat_posSemidef` |
| p. 779 | standard errors `√(diag n⁻¹V̂)` | `Hansen.MEstimators.stdErr`, `stdErr_sq` (with `nllsVhat_posSemidef`) |
| p. 779 | homoskedastic `V̂⁰ = Q̂⁻¹σ̂²` | `nllsVhat0`, `nllsVhat0_posSemidef` |
| p. 779 | cluster-robust estimator | `Hansen.MEstimators.omegaCluster` with scores `m̂_θiêᵢ` (not restated) |
| p. 779 | consistency of `V̂` | not stated in the text; the general result is `Hansen.MEstimators.eq_22_5` |
| p. 779 | bootstrap standard errors and intervals | not formalised (algorithm; bootstrap theory is Ch 10) |

## §23.6 Panel Data (p. 779) — `Panel`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 779 | `Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ` | hypothesis `hY` of `eq_23_7`, `eq_23_8` |
| p. 779, (23.7) | within transformation eliminates `uᵢ` | `withinTr`, `eq_23_7` (corrections 12) |
| p. 779 | `ṁ(Xᵢₜ, θ)` is not `m(Ẋᵢₜ, θ)` | `eq_23_7_not_within_regressor` |
| p. 779, (23.8) | first differences | `eq_23_8` |
| p. 779 | strict exogeneity needed; GMM for dynamic panels | not formalised (remarks) |

## §23.7 Threshold Models (pp. 780–784) — `Threshold`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 780 | threshold regression `β₁'X₁ + β₂'X₂1{Q ≥ γ}` | `thresholdFn` |
| p. 780 | full threshold: `θ₁ = β₁`, `θ₂ = β₁ + β₂` | `threshold_full` |
| p. 780 | simple full threshold model | `simpleThr` |
| p. 780 | kink restriction | `threshold_continuousAt_iff` (`α₂ + β₂γ = 0`), `kink_eq_threshold`; printed `α + βγ = 0` false: `threshold_printed_false` (corrections 2) |
| p. 780 | linear in `β`, nonlinear in `γ`; choice of `Q`; ad hoc splits | not formalised (remarks; linearity is `thresholdFn`'s form) |
| pp. 780–782, (23.9), Figure 23.3, Table 23.2 | Card–Mas–Rothstein application, grid search | not formalised (empirical) |
| p. 782 | Chan (1993): `γ̂ − γ = O_p(n⁻¹)`, other coefficients normal | deferred (proposal decision 6: empirical processes, threshold regression) |
| pp. 782–783 | Hansen (2000): `n(S*ₙ(γ₀) − S*ₙ(γ̂))/S*ₙ(γ̂) →d ξ` | deferred (proposal decision 6) |
| p. 783 | `P[ξ ≤ x] = (1 − e^{−x/2})²` | `xiCdf`, `xiCdf_zero`, `xiCdf_mono`, `xiCdf_lt_one`, `xiCdf_tendsto_one` |
| p. 783 | `c₁₋α = −2 log(1 − √(1 − α))` solves the quantile equation | `xiQuantile`, `xiQuantile_spec`, `xiQuantile_unique`, `xiQuantile_pos`, `xi_sqrt_bounds` |
| p. 783 | `c.95 = 7.35`, `c.99 = 10.6` | `xi_c95` (`(7.35, 7.36)`), `xi_c99` (`(10.59, 10.6)`), with `xi_exp_upper` (corrections 4) |
| p. 783 | test-inversion interval `C₁₋α` | `ci_threshold_eq` (corrections 5) |
| p. 783 | cluster adjustment `1 + ρc/n` | not formalised (conjecture in the text) |
| pp. 783–784 | sample size; plotted confidence bands | not formalised (remarks, empirical) |

## §23.8 Testing for Nonlinear Components (pp. 784–786) — `Threshold`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 784 | `m(X, θ) = X'β + X(γ)'δ`; `γ` unidentified under `δ = 0` | not formalised (remark); `ssrMin`, `ssrMin₂` define `S̃ₙ`, `S*ₙ(γ)` |
| p. 784 | `F = n(S̃ₙ − S*ₙ(γ̂))/S*ₙ(γ̂)` | `fStat` |
| p. 784 | `F = max_γ Fₙ(γ) = Fₙ(γ̂)` | `fStat_max`, `fStat_iSup` |
| p. 785 | `Fₙ` affine in `1/S*ₙ(γ)` | `fStat_affine` |
| p. 785, Figure 23.4 | `Fₙ(γ)` for the CMR data | not formalised (empirical) |
| p. 785 | Andrews–Ploberger (1994), Hansen (1996): asymptotics and multiplier bootstrap validity | deferred (proposal decision 6) |
| pp. 785–786 | multiplier bootstrap algorithm, p-value, critical values | not formalised (algorithm) |
| p. 786 | `Yᵢ* = β̂'Xᵢ + êᵢξᵢ*` allowed: tests invariant to `β` | `ssrMin_shift`, `ssrMin₂_shift`, `fStat_shift_invariant` (corrections 7) |
| p. 786 | clustered version | not formalised (algorithm) |
| p. 786 | CMR results | not formalised (empirical) |

## §23.9 Computation (p. 786)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 786 | Stata, R, MATLAB | not formalised (software) |

## §23.10 Technical Proofs (pp. 786–787) — `Consistency`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 786 | proof of Theorem 23.1 via Theorem 22.3 | `theorem_23_1` |
| p. 786 | `c_r` inequality `(Y − m)² ≤ 2Y² + 2m̄²` | `theorem_23_1_cr` |
| p. 787 | `ρ = ½(Y − m)²`, `ψ = −m_θ e` | `theorem_23_2_psi` |
| p. 787 | condition 1: `E‖m_θ e‖² ≤ (E‖m_θ‖⁴E e⁴)^{1/2}` | `theorem_23_2_cs` (with `nlls_holder`) |
| p. 787 | `S(θ) = ½E e² + ½E(m(X, θ₀) − m(X, θ))²` | `theorem_23_2_S` |
| p. 787 | `ψ(θ) = ∂S/∂θ = −E[m_θ(m(X, θ₀) − m(X, θ))]` | `theorem_23_2_psi` (integrand); the population derivative of `S` is not formalised separately (`eq_23_10` differentiates `ψ`) |
| p. 787, (23.10) | `Q(θ) = E[m_θm_θ'] − E[m_θθ(m(X, θ₀) − m(X, θ))]`, exists and continuous on `N` | `eq_23_10` (differentiation under the integral), `eq_23_10_pointwise`; printed `m_θθ(X, θ₀)` false: `eq_23_10_printed_false` (corrections 3) |
| p. 787 | `Q = Q(θ₀) = E[m_θi m_θi'] > 0` | `theorem_23_2` (`hpop`: population Hessian `2Q`, via `ngmm_orth_of_condMean`) |
| p. 787 | condition 4 (Lipschitz scores) | `Hansen.MEstimators.theorem_22_4_lipschitz`; Theorem 22.4 is used in its smooth form (corrections 9) |
| p. 787 | condition 5 from interiority | `hball` in `theorem_23_2` |

## §23.11 Exercises (pp. 787–788) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 23.1(a) | CEF nonlinear in `θ` | `exercise_23_1_a` |
| Exercise 23.1(b) | linear estimation via `μ = e^θ`; `θ̂ = log Ȳ` | `exercise_23_1_decomp`, `exercise_23_1_b` |
| Exercise 23.1(c) | equals NLLS when `Ȳ > 0`; NLLS fails to exist when `Ȳ ≤ 0` | `exercise_23_1_c`, `exercise_23_1_c_none` |
| Exercise 23.2 | not a nonlinear regression model | `exercise_23_2_jensen`, `boxCox_tendsto_atBot`, `exercise_23_2_degenerate` (corrections 11) |
| Exercise 23.3(a) | not identified | `exercise_23_3_a` |
| Exercise 23.3(b) | `(β₁/β₂, β₃/β₂)` identified; NLLS on it | `exercise_23_3_b_reparam`, `exercise_23_3_b` |
| Exercise 23.4(a) | identified iff `β₁ ≠ 0` (and `X` non-degenerate) | `exercise_23_4_a`, `exercise_23_4_a_zero` |
| Exercise 23.4(b) | covariance matrix | `exercise_23_4_b` (`m_θ`), then `theorem_23_2`, `nllsVhat` |
| Exercise 23.5 | MLE: `θ̂` = NLLS, `σ̂² = Sₙ(θ̂)` | `exercise_23_5_logpdf`, `exercise_23_5_profile`, `nllsLogLik`, `exercise_23_5` |
| Exercise 23.6(a) | `ℓ ≥ k` necessary | `exercise_23_6_a` (corrections 11) |
| Exercise 23.6(b)–(c) | GMM estimation and covariance | F6 `gmmObjective`, `prop_7_10`, `eq_7_3_36` (not restated; "describe") |
| Exercise 23.7 | asymptotic 95% interval for `m(x)` | `exercise_23_7` (F4 `theorem_6_8_gaussian`), `exercise_23_7_ci` |
| Exercise 23.8 | PSS (2017) re-estimation | empirical, not formalised |
| Exercise 23.9 | Reinhart–Rogoff kink with inflation | empirical, not formalised |
| Exercise 23.10 preamble | slopes `β₂` below and `β₂ + β₄` above `γ` | `stLogistic`, `stLogistic_hasDerivAt`, `exercise_23_10_deriv`, `stLogistic_bounds`, `stLogistic_decay`, `exercise_23_10_below`, `exercise_23_10_above` (corrections 8) |
| Exercise 23.10(a)–(d) | data, estimation, standard errors | empirical, not formalised |

## Non-vacuity instances

`theorem_23_1_instance` and `theorem_23_2_instance` apply Theorems 23.1 and 23.2 to i.i.d. fair
coin tosses (F6 `instP`, `instW`, `instY`) with no regressor and `m(x, θ) = θ` on `Θ = [0, 1]`
(`nlls_inst_estimator`, `nlls_inst_identified`, `nlls_inst_bound`, `nllsInstDm`): `θ₀ = 1/2`,
`E[Y | X] = 1/2` (trivial `σ`-algebra), `Q = 1`. Every hypothesis of the two theorems is
discharged.
