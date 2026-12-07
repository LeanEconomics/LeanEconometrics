# Source map: Hansen Chapter 27

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 27,
Censoring and Selection, pp. 853–869, with Exercises 27.1–27.11. Lean names are relative to
`Hansen.CensoringSelection`; modules are in `HANCensoringSelection/`. Departures and printed
errors are in [corrections](corrections.md). Formulas were checked on the page images.

Reused from dependencies (proposal decision 1, cited and not re-proved). F3
(`Econometrics.SamplingDistributions`): `normCDF`, `normPDF`, `millsLower`, `millsUpper`,
`tn_censored_mean`, `tn_truncated_mean`, `tn_mean_order`, `tn_mean_Ioi`, `tn_mean_Iic`,
`tn_prob_Ioi`, `tn_prob_Iic`, `tn_partial_mean_Ioi`, `tn_partial_sq_Ioi`, `tn_hasLaw_cond`,
`tn_millsLower_factor`, `mills_hasDerivAt_lower`, `mills_hasDerivAt_logCdf`,
`mills_lower_strictAnti`, `mills_logCdf_strictConcaveOn`, `mills_neg_log_cdf_le`,
`gc_biv_indep`, `gc_biv_resid_law`, `gc_condDistrib_add`. Hayashi Ch 8
(`Hayashi.MaximumLikelihoodExamples`): `tobitDens`, `eq_8_3_3`, `eq_8_3_6`, `eq_8_3_8`,
`tobitLogF`, `tobitLogFt`, `eq_8_3_10`, `tobit_concave`, `tobit_log_pdf`, `logitL`,
`eq_8_1_10`. Hayashi Ch 7: `nrLogF`, `nrLogFt`, `nrTauInv`, `ebasMxx`. Hansen Ch 24
(`Hansen.QuantileRegression`): `condQuantile`, `condQuantile_comp`, `theorem_24_2_eq_24_14`,
`continuous_checkFn`, `abs_checkFn_le`. Hansen Ch 22: `checkFn`, `example_lad`. Hansen Ch 25
(`Hansen.BinaryChoice`): `ivp_gauss_pos`. Hayashi Ch 3: `sandwich`. F6
(`Econometrics.ExtremumEstimators`): `prop_7_6`, `IsCondDensity`, `mObjective`. F4:
`RandomSample`. Mathlib: `IndepFun.hasGaussianLaw`, `condDistrib`, `compProd_map_condDistrib`,
`inv_fromBlocks_zero₁₂_of_isUnit_iff`.

## §§27.1–27.3 Censoring and censored regression functions (pp. 853–856) — `Censoring`

| Source | Claim | Lean |
| --- | --- | --- |
| §27.1, Figure 27.1(a) | tabroad data | not formalised (empirical, figure) |
| (27.1), p. 854 | Tobit model, `Y = max(Y*, 0)` | `censY`, `eq_27_1`, `cens_le`, `cens_eq_zero_iff`, `cens_abs_le`, `cens_hasLaw_latent` |
| p. 854 | truncated variable `Y#` | the conditional measure `P[|Y* > 0]` (`eq_27_3`) |
| Figure 27.2(a) | censored/truncated draws | not formalised (figure) |
| p. 855 | censoring probability `P[Y* < 0 | X] = Φ(−X'β/σ)` | `cens_prob` (also `P[Y = 0 | X]`) |
| p. 856 | 98%, 50%, 2% for `Y* | X ~ N(1 + X, 1)` | not formalised (numerical) |
| (27.2), p. 856 | `m(x) = x'βΦ(x'β/σ) + σφ(x'β/σ)` | `censMean`, `eq_27_2` (F3 `tn_censored_mean`) |
| (27.3), p. 856 | `m#(x) = x'β + σλ(x'β/σ)` | `truncMean`, `eq_27_3` (F3 `tn_truncated_mean`) |
| p. 856 | `m* ≤ m ≤ m#`, strict if censoring probability positive | `cens_mean_order` (strict; F3 `tn_mean_order`) |
| p. 856 / p. 863 | slopes; "censoring attenuates the regression function" | `cens_hasDerivAt_censMean`, `cens_hasDerivAt_truncMean`, `cens_hasFDerivAt_censored`, `cens_hasFDerivAt_truncated`, `cens_factor_bounds` |

## §27.4 The bias of least squares (pp. 856–857) — `Greene`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 856 | `Y* ~ N(α, σ_Y²)`, `σ_Y² = σ² + β'Σβ` | `greene_latent_law`, `greene_var_eq`, `greene_index_gauss`, `greene_mean` |
| p. 857 | Goldberger: `E[(Y* − α)Y* | Y* > 0] = σ_Y²` | `greene_goldberger`, `greene_partial`, `greene_shift` |
| p. 857 | projection `X = E[XY*]σ_Y⁻²(Y* − α) + u`, `u` independent of `Y*` | inside `greene_cross` (F3 `gc_biv_indep`; `greene_pair`, `greene_pair_coord`) |
| p. 857 | `E[XY] = E[XY* | Y* > 0](1 − π) = E[XY*](1 − π)` | `greene_cross` |
| (27.4), p. 856 | `β_BLP = β(1 − π)` | `eq_27_4`; non-vacuity `greene_instance` (`greeneP`, `greene_coord_laws`) |
| p. 856 | rule of thumb, 5%/10% | not formalised (discussion) |

## §27.5 Tobit estimator (pp. 857–858) — `Tobit`, `TobitConsistency`, `TobitNormality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 857 | `F(y | x)` | `tobitCdf`, `tobit_cdf` |
| p. 857, fn 3 | density w.r.t. Lebesgue on `(0, ∞)` plus an atom at 0 | `hansenTobitDens`, `tobit_dens_eq`, `tobit_density` (Hayashi `eq_8_3_6`) |
| p. 857 | log likelihood `ℓₙ(β, σ²)` | `tobitLik`, `tobit_loglik` |
| (27.5), p. 858 | Olsen's `ℓₙ(γ, ν)` | `olsenLik`, `eq_27_5`, `tobit_olsen_eq_hayashi` |
| p. 858 | globally concave in `(γ, ν)` | `tobit_olsen_concave` (Hayashi `tobit_concave`) |
| p. 858 | `∂²/∂γ∂γ' Σ log Φ(−Xᵢ'γ) = Σ XᵢXᵢ'λ'(−Xᵢ'γ)` | `tobit_hasFDerivAt_logcdf`, `tobit_hasFDerivAt_score`, `millsLowerDeriv`, `tobitHess`, `tobit_hess_quad` |
| p. 858 | "negative definite because `λ' < 0`" | corrected: `tobit_millsLowerDeriv_neg`, `tobit_hess_nsd`, `tobit_hess_nd`; `tobit_hess_nd_printed_false` (corrections 6) |
| p. 858 | MLE; Amemiya (1973): consistency and asymptotic normality | consistency: `tobit_consistent` (F6 `prop_7_6`; `tobitParams`, `tcons_*`), the conditional density from the latent model `tobit_isCondDensity`, instance `tobit_consistent_instance`; with `E y² < ∞` derived from the model: `tan_memLp_y`, `tobit_consistent_model`; asymptotic normality `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)`, `𝓘 = E[ss'] = −E[H]` nonsingular: `tobit_asymptotic_normality` (F6 `prop_7_9`; score `tanScore`, Hessian `tanHess`, mean-zero score `tan_score_mean`, information matrix equality `tan_info_zero`, dominance `tan_hess_abs_le`, nonsingularity `tan_info_det_ne_zero`, partial moments `tan_integral_Ioi_cube`, `tan_integral_Ioi_four`), instance `tobit_asymptotic_normality_instance` |
| p. 858 | Stata/R, Tobin box | not formalised (software, history) |

## §§27.6–27.7 Identification; CLAD and CQR (pp. 858–861) — `Identification`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 859 | `P[Y = 0 | X = x] = F(−m(x))` | `obsLaw`, `ident_obs_cdf` |
| p. 859 | `(m, F)` identified under independence and full support | `ident_np` (with `F` strictly increasing); `ident_np_needs_strictMono`, `identPM`, `ident_obsLaw_pm` (corrections 7) |
| p. 859 | bounded `m`: `E e` and the intercept not identified | `ident_intercept_not_identified` |
| p. 859 | `Q_τ[Y | X = x] = max(q_τ(x), 0)` | `censored_quantile` (Ch 24 `condQuantile_comp`) |
| p. 859 | `q_τ(x)` identified where `q_τ(x) > 0`; nothing below 0 | `censored_quantile_identified`, `censored_quantile_not_identified` |
| Figure 27.3(a) | quantiles of `N(√x − 3/2, 2 + x)` | not formalised (figure) |
| p. 860 | `med[Y | X] = max(X'β, 0)` | `clad_median` |
| p. 860 | CLAD criterion, estimator | `cladCrit`, `clad_eq_cqr` |
| p. 860 | `Mₙ` not globally convex | `cqr_not_convex` (with `cqr_one_obs`) |
| p. 861 | CQR criterion; `Q_τ[Y | X] = max(X'β, 0)` | `cqrCrit`; identification `cqr_isMinOn` (`cqr_integrable`) |
| p. 861 | "not globally concave" | `cqr_not_convex` (the relevant property), `cqr_not_concave` (corrections 3) |
| p. 861 | asymptotic normality of CLAD/CQR (Powell) | deferred (proposal decision 6) |
| p. 861 | identification needs `X'β > 0` with positive probability, full rank design | `censored_quantile_not_identified` (no information where `X'β ≤ 0`); the rank condition belongs to the deferred asymptotics |

## §27.8 Illustration (pp. 861–862)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 27.3(b), text | CHJ2004 estimates | not formalised (empirical) |

## §27.9 Sample selection bias (pp. 862–863) — `Selection`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 862 | examples | not formalised (narrative) |
| p. 862 | `E[Y | X, S = 1] = X'β + E[e | X, S = 1]` | `sel_cef` |
| p. 863 | `e = ρu + ε`: `X'β + ρg(X'γ)` | `sel_projection` |
| p. 863 | `u ~ N(0, 1)`: `g = λ` (Exercise 27.7) | `sel_mills` |
| (27.6), p. 863 | `E[Y | X, S = 1] = X'β + ρλ(X'γ)` | `eq_27_6` |
| p. 863 | equals (27.3) for `ρ = σ`, `γ = β/σ` | `sel_eq_27_3` |
| p. 863 | bias iff `ρ ≠ 0` | `sel_no_bias_iff` |
| p. 863 | `X'γ = γ₀`: intercept shift only | `sel_intercept_shift` |
| p. 863 | selection can steepen or flatten | not formalised (discussion) |

## §27.10 Heckman's model (pp. 863–865) — `Heckman`, `HeckitVariance`, `HeckitAsymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 863 | the model | hypotheses of `eq_27_7`, `heck_condDistrib` |
| (27.7), p. 864 | `E[Y | X, Z, S = 1] = X'β + σ₂₁λ(Z'γ)` | `eq_27_7` (via `sel_h1_normal`) |
| p. 864 | two-step steps 1–4 | `heckitW`, `heckitW_dot`; population moment `heckit_moment` |
| p. 864 | consistency, asymptotic normality (Heckman); generated regressor (§12.26) | the two-step estimator as just-identified stacked GMM (probit score; `S·W(γ)(Y − W(γ)'b)`), moment `hkaG`, Jacobian `hkaDg`; it maximises the GMM objective (`hka_twoStep_isMax`); identification `hka_ident`; consistency `heckit_consistent` (F6 `prop_13_1_consistency`); asymptotic normality `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹')` with `Q` nonsingular: `heckit_asymptotic_normality` (F6 `prop_13_1`, `heckit_sandwich_just`; rank `hka_rank`); block-triangular `Q` and the generated-regressor variance of `b̂`: `heckit_avar_generated` (`heckit_avar_block`, `heckit_avar_exog`); instance `heckit_asymptotic_normality_instance` |
| p. 864 | `σ₂₁ = 0` under exogenous selection; `t`-test | `heckit_exog_moment`, `heckit_avar_exog` |
| p. 864 | `f(s, y | x, z)` | `heckDens` |
| p. 864 | "selection probability `P[S = 0 | x, z] = 1 − Φ(z'γ)`" | `heck_selection_prob` (corrections 5) |
| p. 864 | `f(y, S = 1 | x, z) = (1 − F(s* | y, x, z))f(y | x, z)` | corrected `heck_cond_prob`, `heck_joint` (corrections 4) |
| p. 864 | `S* | Y ~ N(Z'γ + σ₂₁σ⁻²(Y − X'β), 1 − σ₂₁/σ²)` | corrected variance `heck_condDistrib`; `heck_var_printed_false` (corrections 6) |
| p. 865 | log likelihood | `heckLogLik`, `heck_loglik` (corrected variance) |
| p. 865 | MLE preferred; Stata | not formalised (recommendation, software) |
| Exercise 27.8 | show (27.7) | `exercise_27_8` |

## §27.11 Nonparametric selection (pp. 865–866) — `Selection`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 865 | `u` normalised to `N(0, 1)` | hypothesis of `sel_propensity` |
| p. 865 | `p(Z) = Φ(Z'γ)` | `sel_propensity` |
| p. 865 | `g` identified from `p` | `sel_propensity_identifies` |
| (27.8), p. 865 | `X'β + h₁(Z'γ)`, `h₁(x) = E[e | u > −x]` | `selH1`, `eq_27_8` |
| p. 865 | normal case `h₁ = σ₂₁λ` | `sel_h1_normal` |
| (27.9), p. 865 | `h₂ = h₁ ∘ Φ⁻¹` | `eq_27_9` |
| (27.10), pp. 865–866 | `h₃ = h₁ ∘ λ⁻¹` | `eq_27_10`; normal case linear `sel_h3_normal` |
| p. 866 | series estimators, Das–Newey–Vella | not formalised (cited) |

## §27.12 Panel data (pp. 866–867) — `Panel`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 866 | random effects Tobit | not formalised (narrative) |
| p. 866 | Honoré: symmetry about a 45° line, free of `u` | `honore_symmetry` (exchangeable errors), `honoreShift`, `honoreRefl`, `honore_measurable_shift`, `honore_measurable_refl` |
| p. 866 | independence suffices | false: `honore_needs_exchangeable` (corrections 7) |
| p. 866 | line through `(ΔX'β, 0)` | `honore_point_printed` (corrections 8) |
| p. 866 | moment conditions, GMM, asymptotics (Honoré 1992) | not formalised (cited) |
| p. 867 | Kyriazidou (1997) | not formalised (cited) |

## Exercises (pp. 867–869) — `Exercises`, `Selection`, `Heckman`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 27.1 | (27.2), (27.3) | `exercise_27_1` |
| Exercise 27.2 | truncation from above; OLS inconsistent | `truncAboveMean`, `exercise_27_2_a`, `exercise_27_2_b`, `exercise_27_2_c` (corrections 9) |
| Exercise 27.3(a) | selection on `X₁ > 0` | `exercise_27_3_a` |
| Exercise 27.3(b) | selection on `Y > 0` | `exercise_27_3_b_moments`, `exercise_27_3_b` (corrections 10) |
| Exercise 27.4 | NLLS for (27.2) | `nllsCens`, `exercise_27_4`, `ex_sq_decomp` |
| Exercise 27.5 | NLLS for (27.3) | `nllsTrunc`, `exercise_27_5` |
| Exercise 27.6 | heteroskedastic Tobit log likelihood | `exercise_27_6` |
| Exercise 27.7 | `E[Y | X, S = 1] = X'β + σ₂₁λ(X'γ)` | `exercise_27_7` |
| Exercise 27.8 | (27.7) | `exercise_27_8` |
| Exercises 27.9–27.11 | CHJ2004, cps09mar, DDK2011 | not formalised (empirical) |

## Deferred (proposal decision 6) and open items

| Item | Status |
| --- | --- |
| CLAD and CQR asymptotic distribution (Powell 1984, 1986) | deferred (proposal decision 6: empirical processes) |
| Tobit MLE asymptotic normality (Amemiya 1973) | closed: `tobit_asymptotic_normality` (instance `tobit_asymptotic_normality_instance`) |
| Tobit consistency: `E y² < ∞` | assumed in `tobit_consistent`; derived from the model in `tan_memLp_y`, `tobit_consistent_model` |
| Heckit consistency and asymptotic normality | closed: `heckit_consistent`, `heckit_asymptotic_normality`, `heckit_avar_generated` (instance `heckit_asymptotic_normality_instance`) |
| Honoré, Kyriazidou, Das–Newey–Vella estimators | cited in the text; not formalised |
