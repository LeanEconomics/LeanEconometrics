# Source map: Hansen Chapter 24

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 24,
Quantile Regression, pp. 789–810, with Exercises 24.1–24.16. Lean names are relative to
`Hansen.QuantileRegression`; modules are in `HANQuantileRegression/`. Departures and printed
errors are in [corrections](corrections.md).

Reused (proposal decision 1): the check function `checkFn` with `example_quantile_max`,
`example_quantile_convex`, `example_lad` and Theorem 22.3 (`theorem_22_3`, `IsIdentifiedBy`) from
Hansen Chapter 22 (`Hansen.MEstimators`); the quantile function `quantile` and its Galois
connection, `cdf_quantile_eq`, `quantile_pit`, `quantile_inverse_pit`,
`quantile_printed_def_false` from F3 (`Econometrics.SamplingDistributions`); the convexity route
`prop_7_2_min` (convexity lemma) and `mObjective`, `IsMEstimatorMin` from F6
(`Econometrics.ExtremumEstimators`); `RandomSample`, `sampleMean`, `theorem_6_2` from F4
(`Econometrics.Asymptotics`); the kernel density estimator `fHat`, `kernRescale` and
`rectKernel` from Hansen Chapter 19 (`Hansen.NonparametricRegression`); Mathlib's regular
conditional distribution `condDistrib`.

## §24.2 Median Regression (pp. 789–791)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 789, Definition 24.1 | conditional median `m(x)` with `P(Y ≤ m(x) \| X = x) = 0.5` | `condQuantile` at `τ = 1/2`; `def_24_2` (`P = 1/2` for continuous `F(· \| x)`) |
| p. 789 | median regression model `Y = m(X) + e`, `med[e \| X] = 0` | definitional; `condQuantile` |
| p. 790, (24.1) | linear median regression model | hypothesis `hlin` of `theorem_24_1_eq_24_6` |
| p. 790 | `sgn(x) = 1{x > 0} − 1{x < 0}` and `d\|x\|/dx = sgn x` | `sgnH`, `sgnH_eq`, `hasDerivAt_abs_sgn` |
| p. 790, Theorem 24.1, (24.2) | `E sgn(Y − m) = 0` for continuous `Y` | `theorem_24_1_eq_24_2` (with `pop_integral_sgn`, `pop_integral_sgn_noatom`) |
| p. 790, Theorem 24.1, (24.3) | `m = argmin E\|Y − θ\|` | `theorem_24_1_eq_24_3`; uniqueness corrected `theorem_24_1_unique`, counterexample `theorem_24_1_unique_printed_false` (corrections 3) |
| p. 790, Theorem 24.1, (24.4) | `E[sgn(e) \| X] = 0` | `theorem_24_1_eq_24_4` |
| p. 790, Theorem 24.1, (24.5) | `m(x) = argmin E[\|Y − θ\| \| X = x]` | `theorem_24_1_eq_24_5` |
| p. 790, Theorem 24.1, (24.6) | `β = argmin E\|Y − X'b\|` | `theorem_24_1_eq_24_6` (with `E‖X‖ < ∞`, corrections 12) |
| p. 791, Figure 24.1 | loss functions, LAD criterion | not formalised (figure) |
| p. 791, (24.7) | best linear median predictor | minimiser hypothesis `hmin` of `eq_24_8` |
| p. 791, (24.8) | `E[X sgn(e)] = 0` | `eq_24_8` (needs `P(e = 0) = 0`, corrections 13) |

## §24.3 Least Absolute Deviations (pp. 791–792)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 792 | `Mₙ(β) = n⁻¹ Σ\|Yᵢ − Xᵢ'β\|`, LAD = quantile regression at `τ = 1/2` | `ladCrit`, `ladCrit_eq` |
| p. 792 | the LAD estimator minimises `Mₙ` | `IsMinOn (ladCrit …)`; m-estimator form `mObjective_qrRho` |
| p. 792 | `n⁻¹ Σ Xᵢ sgn(êᵢ) ≈ 0`, exact if no `êᵢ = 0` | `eq_24_17` (for every `τ`; `ψ_{1/2} = sgn/2` off zero: `psiTau_half`) |
| p. 792 | `Mₙ` is continuous and convex | `qrCrit_continuous`, `qrCrit_convex` |
| p. 792 | facets: `Mₙ` is affine where no residual changes sign | `qrCrit_affine_of_sign` |
| p. 792 | the minimum may be a set | `qrCrit_argmin_convex` (a convex set), `lad_nonunique` |
| p. 792 | linear programming | `qr_lp_le`, `qr_lp_attained` |
| p. 792 | Stata/R commands | not formalised (software) |

## §24.4 Quantile Regression (pp. 792–796)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 792 | `q_τ` with `P(Y ≤ q_τ) = τ`; the operator `Q_τ[Y]` | F3 `quantile` (generalised inverse; F3 `quantile_printed_def_false`, corrections 10) |
| p. 792, Table 24.1 | CPS wage quantiles | not formalised (data) |
| p. 793, Definition 24.2 | conditional quantile `q_τ(x)` | `condQuantile`, `measurable_condQuantile`, `def_24_2` |
| p. 793 | `q_τ(x)` increasing in `τ` | `condQuantile_mono`, `quantile_mono_tau` (F3 `quantile_mono`) |
| p. 793, Figure 24.2 | wage quantile regressions | not formalised (figure) |
| p. 794 | equivariance to monotone transformations | `quantile_map_eq`, `quantile_map_galois`, `quantile_map_eq_of_continuous`, `condQuantile_comp`; counterexample `equivariance_printed_false` (corrections 8) |
| p. 794, (24.9) | linear quantile regression model | hypothesis `hlin` of `theorem_24_2_eq_24_15` |
| p. 794, (24.10) | the check function `ρ_τ(x) = x(τ − 1{x < 0})` | Ch 22 `checkFn`; `eq_24_10`, `checkFn_eq_mul_psi`, `continuous_checkFn`, `abs_checkFn_le`, `checkFn_le_abs`, `checkFn_lipschitz` |
| p. 794 | `τ = 0.5`: `ρ = \|x\|/2` | `checkFn_half` (Ch 22 `example_lad`) |
| p. 794 | tilt for `τ < 0.5` / "`τ > 0`" | `check_tilt_iff`, `check_tilt_printed_false` (corrections 5) |
| p. 794 | `ψ_τ(x) = dρ_τ/dx = τ − 1{x < 0}` | `psiTau`, `hasDerivAt_checkFn`, `psiTau_abs_le`; subgradients `checkFn_subgrad`, `checkFn_subgrad'` |
| p. 795, Figure 24.3 | check functions | not formalised (figure) |
| p. 795, Theorem 24.2, (24.11) | `E ψ_τ(Y − q_τ) = 0` | `theorem_24_2_eq_24_11` (`pop_integral_psi`, `pop_eq_24_11`) |
| p. 795, Theorem 24.2, (24.12) | `q_τ = argmin E ρ_τ(Y − θ)` | `theorem_24_2_eq_24_12`, `quantile_isMinOn` (no continuity needed); all minimisers `pop_isMinOn_iff`; uniqueness `theorem_24_2_unique` (corrections 3) |
| p. 795, Theorem 24.2, (24.13) | `E[ψ_τ(e) \| X] = 0` | `theorem_24_2_eq_24_13` |
| p. 795, Theorem 24.2, (24.14) | `q_τ(x) = argmin E[ρ_τ(Y − θ) \| X = x]` | `theorem_24_2_eq_24_14`, `cond_check_condExp` |
| p. 795, Theorem 24.2, (24.15) | `β = argmin E ρ_τ(Y − X'b)` | `theorem_24_2_eq_24_15`, `check_lin_eq_iterated`, `integrable_check_lin` |
| p. 796, (24.16) | best linear quantile predictor `β_τ` | minimiser hypothesis `hmin` of `eq_24_16_foc`, `beta_tau_unique`, `theorem_24_3` |
| p. 796 | first-order condition `E[Xψ_τ(e)] = 0` | `eq_24_16_foc`, `eq_24_16_foc_needs_noatom` (corrections 13) |

## §24.5 Example Quantile Shapes (pp. 796–797)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 796, Figure 24.4 | linear and parallel quantiles | not formalised (figure) |
| p. 797 | `Y = m(X) + e`, `e ⊥ X`: `q_τ(x) = m(x) + z_τ`, parallel | `quantile_location`, `quantiles_parallel` |
| p. 797 | parallel quantiles indicate homoskedasticity; log wages | not formalised (interpretation, data) |
| p. 797 | `Y = η'X`, `η ~ N(β, Σ)`: `q_τ(x) = x'β + z_τ√(x'Σx)` | `quantile_gaussian`, `quantile_random_coef` (the conditional law `N(x'β, x'Σx)` as stated) |
| p. 797 | "These quantile functions are parabolic" | `random_coef_hyperbola`, `random_coef_not_parabolic` (corrections 6) |

## §24.6 Estimation (p. 797)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 797 | `Mₙ(β; τ) = n⁻¹ Σ ρ_τ(Yᵢ − Xᵢ'β)`; `β̂_τ = argmin Mₙ` | `qrCrit`, `qrRho`, `mObjective_qrRho`, `mObjective_qrRho_convex` |
| p. 797, (24.17) | `n⁻¹ Σ Xᵢψ_τ(êᵢ(τ)) ≈ 0`, exact if no `êᵢ = 0` | `eq_24_17` |

## §24.7 Asymptotic Distribution (pp. 798–799)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 798, Theorem 24.3, (24.18) | consistency of `β̂_τ` | `theorem_24_3` (compact, via Ch 22 `theorem_22_3`), `theorem_24_3_convex` (convexity route, F6 `prop_7_2_min`); identification `beta_tau_unique` (corrections 9, 15) |
| p. 798 | (24.18) is used for uniqueness of `β_τ` | `beta_tau_unique` |
| p. 798, (24.19) | quantile independence `Q_τ = E[XX']f_τ(0)` | `eq_24_19`; positive definite `eq_24_19_posDef` |
| p. 798 | weaker sufficient condition (bounded `𝒳`, `f_τ(0 \| x) ≥ c`) | `qTau_posDef_of_set` (with `qTau_quadForm`) |
| p. 798, Theorem 24.4 | `√n(β̂_τ − β_τ) →d N(0, Q_τ⁻¹Ω_τQ_τ⁻¹)` | `theorem_24_4` (convexity route; corrections 9, 16); Bahadur representation `theorem_24_4_bahadur`; `omegaTau`, `qTau`, `vTau` |
| p. 799 | correct specification: `E[ψ_τ² \| X] = τ(1 − τ)`, `Ω_τ = τ(1 − τ)Q` | `psi_sq_integral`, `psi_sq_cond`, `exercise_24_11` |
| p. 799 | three levels `V_τ`, `V_τᶜ`, `V_τ⁰` | `vTau`, `vTau_correct`, `vTau_indep` |
| p. 799 | rescaling by `σ`: `V_τ⁰ = τ(1 − τ)g_τ(0)⁻²σ²Q⁻¹` | `vTau_indep_sigma` |
| p. 799 | efficiency discussion | not formalised (interpretation); `exercise_24_4_c` |

## §24.8 Covariance Matrix Estimation (pp. 799–800)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 799 | `Q̂ = n⁻¹ Σ XᵢXᵢ'`, `V̂⁰` with a nonparametric `f̂_τ(0)` | `qHat`; `f̂` from Ch 19 `fHat` |
| p. 799 | `Q̂_τ = (2nh)⁻¹ Σ XᵢXᵢ'1{\|êᵢ\| < h}` | `qHatTau`, `qHatTau_posSemidef`; `X = 1`: Ch 19 kernel density estimator `qHat_tau_scalar` |
| p. 800 | `Ω̂_τ = (1/h) Σ …` | corrected `omegaHat` (`1/n`), `omegaHatPrinted`, `omegaHat_printed_eq`, `omegaHat_printed_false` (corrections 1); `omegaHat_posSemidef`, `psd_vecMulVec_self` |
| p. 800 | consistency of the estimators, bootstrap | not formalised (asserted without proof in the book; the bootstrap is Chapter 10's) |
| p. 800 | Stata/R | not formalised (software) |

## §24.9 Clustered Dependence (pp. 800–801)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 800 | `Ω_τ^cluster` (a limit) | not formalised (definition of a limit, no claim) |
| p. 800 | `Ω̂_τ^cluster`, `V̂_τ^cluster` | `omegaHatCluster`, `omegaHatCluster_posSemidef`, `omegaHatCluster_singletons` |
| p. 801, Table 24.2 | tracking quantile regressions | not formalised (data) |

## §24.10 Quantile Crossings (pp. 801–802)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 801 | population quantile functions cannot cross | `condQuantile_mono` |
| p. 801 | linear functions with different slopes cross on a large support | not formalised (elementary remark) |
| pp. 801–802 | remedies, rearrangement (Chernozhukov et al. 2010) | not formalised (cited methods) |

## §24.11 Quantile Causal Effects (pp. 803–804)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 803 | `Y = h(D, X, U)`, `C(X, U)`, `Q_τ(x)`, `q_τ(d, x)`, `D_τ(x)` | `theorem_24_5_qreg`, `theorem_24_5_qte`, `theorem_24_5` |
| p. 803, Assumption 24.1 | real `U`; monotone `C`, `h`; `D ⊥ U \| X` | hypotheses `h2`, `h2l`, `h3`, `h3l`, `h4` of `theorem_24_5_ae` (left continuity added, corrections 8) |
| p. 804, Theorem 24.5 | `D_τ(x) = Q_τ(x)` | `theorem_24_5_ae`, `theorem_24_5`, `causal_core`, `condDistrib_comp_dep` (corrections 7, 14) |

## §24.12 Random Coefficient Representation (p. 804)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 804 | `U = F(Y) ~ U[0, 1]`, `Y = q_U` | `random_coef_repr` (F3 `quantile_pit`, `quantile_inverse_pit`) |
| p. 804 | `U = F(Y \| X)` uniform for every `x`, independent of `X`; `Y = q_U(X)` | `random_coef_repr` (applied to the conditional law at each `x`) |
| p. 804 | linear model: `Y = X'β_U` | `random_coef_repr_linear` |

## §24.13 Nonparametric Quantile Regression (p. 805)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 805 | series quantile regression, `K → ∞` | not formalised (no claim; asymptotics not stated) |
| p. 806, Figure 24.6 | log wage quantile regressions | not formalised (figure) |

## §24.14 Panel Data (pp. 805–807)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 805 | `Q_τ` is not linear: within/first differences fail | not formalised (remark; the non-linearity of the quantile is visible in `equivariance_printed_false` and `exercise_24_3_atoms`) |
| p. 806 | incidental parameters | not formalised (cited) |
| pp. 806–807 | Canay's two-step estimator | not formalised (asymptotics cited to Canay 2011) |

## §24.15 IV Quantile Regression (p. 807)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 807 | `Q_τ[e \| Z] = 0 ⇒ E[ψ_τ(e) \| Z] = 0` | `theorem_24_2_eq_24_13` (with `Z` as the conditioning variable) |
| p. 807, fn 5 | `E[φ(Z)ψ_τ(e)] = 0` for any `φ` | follows from `theorem_24_2_eq_24_13` and the tower property; not restated |
| p. 807 | GMM with discontinuous moments (Chernozhukov–Hansen 2005) | not formalised (cited) |

## §24.16 Technical Proofs (pp. 807–809)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 807 | proof of (24.2) | `pop_integral_sgn`, `theorem_24_1_eq_24_2` |
| p. 808 | derivative of `E\|Y − θ\|`, second-order argument | `pop_hasDerivAt_abs`, `pop_deriv_abs_printed_false` (corrections 2); minimisation by `pop_bound_left`, `pop_bound_right` |
| p. 808 | proof of (24.11); derivative of `E ρ_τ(Y − θ)` | `pop_integral_psi`, `pop_hasDerivAt`, `pop_hasDerivAt_neg_psi`, `pop_deriv_printed_false`, `cdf_continuousAt_of_noatom`, `pop_Iio_le_of_forall`, `pop_le_Iic_of_forall`, `pop_le_of_isMinOn`, `quantile_bracket`, `quantile_Iio_eq` |
| p. 808 | proof of Theorem 24.3: conditions of Theorem 22.3 | `continuous_qrRho`, `qrRho_dominated`, `measurable_qrRho`, `beta_tau_unique` |
| p. 808, (24.20)–(24.22) | Hessian and uniqueness | `beta_tau_unique` (first-order route: `knightR`, `knightR_nonneg`, `knightR_le`, `abs_knightR_le`, `measurable_knightR`, `knightR_integral`, `knightR_integral_ge`, `cond_iterated`, `noatom_resid`) |
| p. 809 | "(24.22) is bounded below `E[XX']D`" | `eq_24_22_bound`, `eq_24_22_printed_false` (corrections 4) |
| p. 809, (24.23) | `‖Xψ_τ‖ ≤ ‖X‖` | `psiTau_abs_le` |
| p. 809 | proof of Theorem 24.4 via Theorem 22.6 | Theorem 22.6 deferred (proposal decision 6); convexity route: `knightSum`, `knightSum_convex`, `knightSum_identity`, `knightSum_isMinOn`, `wnVec`, `knight_mean_tendsto` (the Hessian (24.22) via `knightR_integral_tendsto`, `knightR_integral_seq`, `knightR_integral_le`), `knight_sq_tendsto`, `knightSum_tendsto`, F6 `convexity_lemma_convex`, `argmin_close`, `quad_lower_bound`, `quad_expand`, `dot_mulVec_symm`, `knightR_convex`, `wn_clt` (F4 `theorem_6_3`, `scoreVec`, `measurable_scoreVec`), F4 `lemma_2_4_c_gaussian`, `theorem_24_4_bahadur`, `theorem_24_4`; helpers `measurable_knight_term`, `abs_knight_term_le`, `noatom_of_lipschitz`, `memLp_dot`, `norm_ofLp_le`, `lipschitz_toLp` |
| p. 809 | `E[(Xψ_τ)(Xψ_τ)'] = Ω_τ` | `wn_clt` (covariance of the score) |
| p. 809 | proof of Theorem 24.5 | `theorem_24_5_qreg`, `theorem_24_5_qte` (corrections 7) |

## Exercises (pp. 809–810)

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 24.1 | prove (24.4) | `theorem_24_1_eq_24_4` |
| Exercise 24.2 | prove (24.5) | `theorem_24_1_eq_24_5` |
| Exercise 24.3 | `E ψ(Y − θ) = 0`: is `θ` a quantile? | `exercise_24_3` (yes: `F(θ−) = τ ≤ F(θ)`), `exercise_24_3_atoms` (no solution with atoms) |
| Exercise 24.4 (a) | `E[Y \| X]` and `med[Y \| X]` | `exercise_24_4_a` |
| Exercise 24.4 (b) | OLS and LAD estimate the same `β` | `exercise_24_4_b_ols`, `exercise_24_4_b_lad` |
| Exercise 24.4 (c) | when to prefer LAD/OLS | `exercise_24_4_c` (the quantile-independence variance comparison); the rest is discussion |
| Exercise 24.5 | higher `R²` of OLS | `exercise_24_5` (OLS maximises `R²`; the colleague is wrong) |
| Exercise 24.6 | prove (24.13) | `theorem_24_2_eq_24_13` |
| Exercise 24.7 | prove (24.14) | `theorem_24_2_eq_24_14` |
| Exercise 24.8 | binary `X`: `Q_τ[Y \| X]` linear | `exercise_24_8` |
| Exercise 24.9 | two binary regressors | `exercise_24_9` |
| Exercise 24.10 | show (24.19) | `eq_24_19` |
| Exercise 24.11 | `Ω_τ = τ(1 − τ)Q` | `exercise_24_11` |
| Exercise 24.12 | `h(0, x, u) = 0`: 24.1.3 not needed | `exercise_24_12` |
| Exercises 24.13–24.16 | empirical | not formalised (empirical) |

## Non-vacuity instances

One model (module `Instances`): `Yᵢ ~ U[0, 1]` i.i.d. (clamped to `[0, 1]` on the product of
uniform laws, F4 `randomSample_coord`), `Xᵢ = 1`, `τ = 1/2`, `β = 1/2`, `f_τ(0 | x) = 1`.

| Theorem | Instance | Supporting lemmas |
| --- | --- | --- |
| `beta_tau_unique` | `beta_tau_unique_instance` | `instU`, `instP`, `instP_isProb`, `instClamp`, `instW`, `instβ`, `measurable_instClamp`, `instClamp_mem`, `instW_randomSample`, `instY_law`, `instCondDistrib`, `instCdf_eq`, `instCdf_lipschitz`, `instCdf_deriv`, `instMin`, `instQ`, `instHyps`, `instMoments` |
| `theorem_24_3` | `theorem_24_3_instance` | `instB_compact`, `instEstimator` (F6 `lemma_7_1_min`) |
| `theorem_24_4` | `theorem_24_4_instance` | `instGlobal`, `instClamp_dist` |

## Deferred (proposal decision 6)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 809 | Theorem 22.6 (stochastic equicontinuity) as the route to Theorem 24.4 | deferred (proposal decision 6: empirical-process results); Theorem 24.4 by the convexity route instead |
| Ch 24 / Ch 27 | CLAD and censored quantile regression distribution theory | deferred (proposal decision 6) |
