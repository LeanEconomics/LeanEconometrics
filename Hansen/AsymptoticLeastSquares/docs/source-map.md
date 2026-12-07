# Source map: Hansen Chapter 7

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 7,
Asymptotic Theory for Least Squares, pp. 162–195, with Exercises 7.1–7.28. Lean names are
relative to `Hansen.AsymptoticLeastSquares`; modules are in `HANAsymptoticLeastSquares/`.
Departures and printed errors are in [corrections](corrections.md).

Reused (proposal decision 1: Hansen's i.i.d. projection model is reduced to Hayashi's ergodic
stationary one). Hayashi Chapter 2 (`Hayashi.LargeSampleTheory`, `HAYLargeSampleTheory`):
`olsErr`, `olsG`, `sxx`, `sxy`, `olsB`, `gbar`, `sigmaXX`, `smat`, `avar`, `avarHat`, `sHat`,
`olsS2L`, `OLSAssumptions`, `Assumption26`, `Assumption27`, `dataX`, `dataY`, `setup_*`
(sampling-error identity, measurability, `S_xx →p Σ_xx`, `ḡ →p 0`), `eq_2_3_7`, `eq_2_3_9`,
`eq_2_3_10`, `ols_resid_sq_mean`, `prop_2_1_a`, `ols_asymp_normal`, `prop_2_1_c`,
`ols_review_2_3_5`, `prop_2_2`, `prop_2_4`, `estS_ergmean`, `eq_2_9_6`, `proj_memLp_inner`,
`inst_mdsVec_of_iid`, `instP`/`instY`/`instX`/`inst_assumptions`, `homo_*` (data-matrix
bridges), `eq_2_6_2`, `eq_2_6_5`, `homo_integral_sq`, `test_div_sqrt`, `test_inner_gaussian`,
`test_wald_core`, `test_measurable_avarHat`; F4 (`Econometrics.Asymptotics`): `RandomSample`,
`sampleMean`, `theorem_6_1`, `theorem_6_3`, `theorem_6_6`, `theorem_6_6_pair`,
`theorem_6_8_gaussian`, `delta_method_real`, `theorem_6_15_randomSample`, `maxNorm`, `Isop`,
`IsOp`, `stochorder_*`, `cmt_*`, `lemma_2_4_b`, `cdf_tendstoInDistribution_iff`; F5
(`Econometrics.ErgodicStationary`): `erg_randomSample`, `mdsclt_covMat_eq`,
`ergthm_second_moment`; F3 (`Econometrics.SamplingDistributions`): `chiSq`, `normCDF`,
`ncdf_neg`, `quantile_two_sided`, `cv_chiSq_quantile`, `cv_chiSq_continuous`; F1
(`Econometrics.MatrixAlgebra`): `eq_A_3`, `part_inv_two_forms`, `theorem_A_4_1`; Hansen Chapter
4 (`Hansen.LeastSquaresRegression`): `covSandwich`, `covHom`, `covHC0`–`covHC3`; Hayashi
Chapter 1 (via the above): `leverage`, `olsResid`.

## §7.1 Introduction (p. 162) — `Setup`, `Instance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 162 | projection model, `β = E[XX']⁻¹E[XY]` | `qXY`, `projCoef`; `E[Xe] = 0`: `setup_orth` (Hayashi `eq_2_9_6`) |
| Assumption 7.1 | i.i.d., `E Y² < ∞`, `E‖X‖² < ∞`, `Q_XX > 0` | `Assumption71`; reduction `setup_olsAssumptions`; instance `insth_assumption72` (`Assumption72.toAssumption71`) |

## §7.2 Consistency (pp. 162–164) — `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | `β̂ = Q̂_XX⁻¹Q̂_XY` | `cons_olsB_eq` |
| (7.1) | `Q̂_XX →p Q_XX`, `Q̂_XY →p Q_XY` | `eq_7_1` (F4 `theorem_6_1`, `cons_plim_sxy`) |
| (7.2) | `β̂ →p Q_XX⁻¹Q_XY = β` by the CMT | `eq_7_2` |
| (7.3) | `β̂ − β = Q̂_XX⁻¹Q̂_Xe` | `eq_7_3` (Hayashi `eq_2_3_7`) |
| p. 163 | `Q̂_Xe →p E[Xe] = 0` | in `theorem_7_1` (Hayashi `setup_plim_gbar`) |
| Theorem 7.1 | all five limits | `theorem_7_1` |
| (7.4) | `β̂ = β + o_p(1)` | `eq_7_4` |
| Figure 7.1 | sequential CPS estimates | not formalised (empirical) |

## §7.3 Asymptotic normality (pp. 165–168) — `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 165 | `Ω = E[(Xe)(Xe)'] = E[XX'e²]` | `normal_smat_apply` |
| Assumption 7.2 | fourth moments | `Assumption72`; instances `insth_assumption72`, `insto_assumption72` |
| p. 165 | `E e⁴ < ∞` (Theorem 2.9.6), Cauchy–Schwarz bound | `setup_err_memLp_four`, `setup_g_memLp_two` |
| Theorem 7.2, (7.6)–(7.7) | `Ω < ∞`, `n^{−1/2} Σ Xᵢeᵢ →d N(0, Ω)` | `theorem_7_2` (F4 `theorem_6_3`) |
| (7.5) | `√n(β̂ − β) = Q̂_XX⁻¹n^{−1/2} Σ Xᵢeᵢ` | `eq_7_5` |
| Theorem 7.3, (7.8) | `√n(β̂ − β) →d N(0, V_β)` | `theorem_7_3` (Hayashi `ols_asymp_normal`; m.d.s. via `setup_mds`); `normal_avar_posSemidef` |
| p. 166 | `β̂ = β + O_p(n^{−1/2})` | `normal_isOp` |
| (7.9), p. 167 | `nV_β̂ →p V_β` | `eq_7_9` (with `normal_sandwich_eq`) |
| (7.10)–(7.11) | `cov(XX', e²) = 0` ⇒ `Ω = Q_XXσ²`, `V_β = V⁰_β` | `normal_omega_eq`, `eq_7_11` |
| (7.12), Figure 7.2 | Monte Carlo densities; "no simple answer" | not formalised (simulation; a remark) |

## §7.4 Joint distribution (pp. 168–170) — `JointDistribution`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 168 | `V⁰_β = σ²/(1 − ρ²)[[1, −ρ], [−ρ, 1]]`; opposite-signed correlation | `jd_homo_two`, `jd_homo_two_neg` |
| p. 168 | the four-point design: mean zero, unit variance, correlation `1/2` | `jd_prob`, `exercise_7_4`, `jd_example_x2`, `jd_example_moments` |
| p. 169 | `V_β` of the heteroskedastic example | corrected `jd_example_vbeta`, `jd_example_qinv`; `jd_example_printed_false` (corrections 1); correlation `1/4`: `jd_example_corr` |
| Figure 7.3 | contours | not formalised (figure) |
| p. 170 (2.43) | partitioned `Q_XX⁻¹`; `cov(β̂₁, β̂₂) = −σ²Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹` | F1 `eq_A_3`; `jd_homo_cov12`, `jd_offdiag_forms` |
| (7.13)–(7.16) | blocks of `V_β` | `exercise_7_5`, `eq_7_14`, `eq_7_15`, `eq_7_16` (`jd_sandwich_blocks`) |

## §7.5 Error variance (pp. 170–171) — `VarianceEstimation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 170 | `σ̂²`, `s²` | `sigma2Hat`, Hayashi `olsS2L` |
| (7.17) | residual-square expansion | `eq_7_17` |
| (7.18) | `σ̂²` decomposition | `eq_7_18` |
| Theorem 7.4 | `σ̂² →p σ²`, `s² →p σ²` | `theorem_7_4` (Hayashi `ols_review_2_3_5`, `prop_2_2`) |

## §7.6 Homoskedastic covariance (p. 171)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 7.5 | `V̂⁰_β →p V⁰_β` (no homoskedasticity) | `theorem_7_5` |

## §7.7 Heteroskedastic covariance (pp. 171–173)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.19) | `Ω̂`, `V̂^HC0_β` | `omegaHat`, `vHC0` |
| p. 172 | `V̂^HC0_β = nV̂^HC0_β̂` | `vest_vHC0_eq` |
| (7.20) | `n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²) →p 0` | `eq_7_20` |
| (7.21) | triangle inequality | `eq_7_21` (entrywise, corrections 8) |
| (7.22) | Schwarz bound | `eq_7_22` |
| (7.23) | combined bound, `o_p(1)` | `eq_7_23`, `eq_7_20`; Hölder `E‖X‖³|e| < ∞`: `vest_holder_moment` |
| Theorem 7.6 | `Ω̂ →p Ω`, `V̂^HC0_β →p V_β` | `theorem_7_6` (Hayashi `prop_2_4`, `prop_2_1_c`) |

## §7.8 Notation (p. 173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | `V̂^HC0_β = nV̂^HC0_β̂`, `V̂⁰_β = nV̂⁰_β̂` | `vest_vHC0_eq`, `vest_vHom_eq` |

## §7.9 Alternative estimators (pp. 173–174) — `AlternativeHC`, `Leverage`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | `V̂^HC1_β = (n/(n − k))V̂^HC0_β` and the scaled HC2, HC3 | `vHC1`, `vHC2`, `vHC3`, `omegaBar`, `omegaTilde`, `omegaW`; `ahc_vHC1_eq`, `ahc_vHC2_eq`, `ahc_vHC3_eq` |
| p. 174 | HC2/HC3 weights | printed pairing reversed (corrections 2) |
| (7.24) | `h*_n = max hᵢᵢ = o_p(1)` | `eq_7_24` |
| p. 174 | `‖Ω̄ − Ω̂‖ ≤ (n⁻¹ Σ ‖Xᵢ‖²êᵢ²)|(1 − h*_n)⁻¹ − 1|`, same for `Ω̃` | `ahc_entry_bound`, `ahc_weight_bound_one`, `ahc_weight_bound_two`, `ahc_plim_omegaW` |
| Theorem 7.7 | `Ω̃, Ω̄ →p Ω`; HC1–HC3 `→p V_β` | `theorem_7_7` |

## §7.10 Functions of parameters (pp. 175–177) — `Functions`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 7.8 | `θ̂ →p θ` for `r` continuous at `β` | `theorem_7_8` |
| Assumption 7.3 | `r` C¹ at `β`, rank `R = q` | `Assumption73` (corrections 10); instance `func_linear_assumption73` |
| Theorem 7.9, (7.25) | `√n(θ̂ − θ) →d N(0, R'V_βR)` | `theorem_7_9` (F4 `theorem_6_8_gaussian`) |
| p. 175 | linear `r`, selector `R = [I; 0]`, `V_θ = V₁₁` | `func_linear_assumption73`, `jd_selector` |
| (7.26) | gradient of `βⱼ/β_l`; `V_θ` formula | `eq_7_26`, `func_ratio_vtheta` |
| (7.27)–(7.28) | `R̂`, `V̂_θ = R̂'V̂_βR̂` | `vTheta` |
| p. 176 | numerical derivative | not formalised (algorithm) |
| (7.29) | homoskedastic `V̂⁰_θ` | `eq_7_29` |
| Theorem 7.10 | `V̂_θ →p V_θ` | `theorem_7_10`; measurability `func_measurable_omegaHat`, `func_measurable_vHC0` |
| (7.30) | `V̂_θ̂ = n⁻¹V̂_θ` | in `seTheta` |

## §7.11 Asymptotic standard errors (pp. 177–179) — `Inference`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 177 | `s(β̂ⱼ)`, `s(θ̂)` | `seTheta` |
| (7.31)–(7.32), pp. 177–178 | wage-regression estimates, `R` vectors and standard errors | not formalised (empirical; the gradient of `−50β₂/β₃` is an instance of `eq_7_26` scaled) |

## §7.12 t-statistic (pp. 179–180)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.33) | `T(θ)` | `tStat` (`inf_measurable_tStat`) |
| Assumption 7.4 | `V_θ > 0` | hypothesis `(R'V_βR).PosDef`; instance `insth_assumption74` |
| (7.34) | `P[|Z| ≤ u] = 2Φ(u) − 1` | `eq_7_34` |
| Theorem 7.11 | `T →d N(0, 1)`, `|T| →d |Z|` | `theorem_7_11` (Hayashi `test_div_sqrt`, `inf_coord_clt`, `inf_div_sqrt_eq`) |

## §7.13 Confidence intervals (pp. 180–182)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.35) | `Ĉ = [θ̂ − c·s(θ̂), θ̂ + c·s(θ̂)]`; `Ĉ = {θ : |T(θ)| ≤ c}` | `ciTheta`, `inf_mem_ci_iff` |
| p. 180 | `c` solves `2Φ(c) − 1 = 1 − α` | `inf_ci_coverage_alpha` (F3 `quantile_two_sided`) |
| Theorem 7.12 | coverage `→ 1 − α`; `c = 1.96` | `theorem_7_12`, `inf_ci_coverage_alpha` (corrections 4); `inf_continuousAt_abs_cdf`, `inf_prob_nonpos` |
| pp. 181–182 | wage-regression intervals | not formalised (empirical) |

## §7.14 Regression intervals (pp. 182–183)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 182 | `m(x) = x'β`, `R = x`, interval `x'β̂ ± 1.96√(x'V̂_β̂x)` | linear `r(β) = x'β` (`func_linear_assumption73`) with `theorem_7_9`, `theorem_7_12` |
| pp. 182–183, Figure 7.4 | numerical bands | not formalised (empirical) |

## §7.15 Forecast intervals (pp. 183–184)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.36) | `E[ê²_{n+1} | X_{n+1} = x] = σ²(x) + x'V_β̂x` | `eq_7_36` (corrections 12) |
| p. 184 | the normal forecast interval is not justified asymptotically | not formalised (remark) |

## §7.16–7.18 Wald statistics and confidence regions (pp. 184–186)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.37) | `W(θ)`; `W = T²` for `q = 1` | `waldTheta`, `inf_wald_eq_tsq` |
| Theorem 7.13 | `W →d χ²_q` | `theorem_7_13` (Hayashi `test_wald_core`) |
| (7.38), Theorem 7.14 | homoskedastic Wald `→d χ²_q` | `theorem_7_14`, `inf_homo_posDef`; instance `insto_homoskedastic`, `insto_projCoef` |
| §7.18, p. 185 | ellipse coverage `→ 1 − α` | `inf_region_coverage` |
| pp. 185–186, Figure 7.5 | the wage-regression ellipse | not formalised (empirical) |

## §7.19 Edgeworth expansion (pp. 186–187) — `Edgeworth`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 7.15 | Edgeworth expansion of `P[T ≤ x]` | deferred (proposal decision 6); printed Cramér condition false: `edge_cramer_printed_false` (corrections 3) |
| p. 187 | one-sided coverage `1 − α + O(n^{−1/2})` | algebra `edge_one_sided` (the `O(·)` rates follow from the deferred theorem) |
| p. 187 | two-sided coverage `1 − α + O(n^{−1})` | the cancellation `edge_two_sided` |

## §7.20 Uniformly consistent residuals (pp. 187–188) — `Leverage`

| Source | Claim | Lean |
| --- | --- | --- |
| (7.39) | `êᵢ = eᵢ − Xᵢ'(β̂ − β)` | `eq_7_39` |
| (7.40) | `|êᵢ − eᵢ| ≤ ‖Xᵢ‖‖β̂ − β‖` | `eq_7_40` |
| p. 188 | bounded regressors | `lev_bounded_regressor` |
| p. 188 | `max |êᵢ − eᵢ| ≤ max ‖Xᵢ‖‖β̂ − β‖` | `residMax`, `lev_residMax_le` |
| Theorem 7.16, (7.41) | `max |êᵢ − eᵢ| = o_p(n^{−1/2+1/r})` | `theorem_7_16` (F4 `theorem_6_15_randomSample`) |
| p. 188 | alternative proof of (7.23) | the bounds `eq_7_21`–`eq_7_23` (the `qₙ` route is not restated) |

## §7.21 Asymptotic leverage (pp. 188–189)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 188 | `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ` | `lev`, `lev_eq_leverage`, `levMax` |
| (7.42) | `hᵢᵢ ≤ λ_min(n⁻¹X'X)⁻¹ n⁻¹ max ‖Xᵢ‖²` | `eq_7_42` (cruder constant, corrections 8), `lev_abs_quad_le`, `lev_levMax_le` |
| Theorem 7.17 | `max hᵢᵢ = o_p(n^{2/r−1})` | `theorem_7_17` (corrections 9) |

## §7.22 Exercises (pp. 189–195) — `Exercises`, `ExercisesB`, `ExercisesC`, `SplitSample`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 7.1 | short regression: plim `β₁ + Q₁₁⁻¹Q₁₂β₂`, consistent iff `Q₁₂β₂ = 0` | `exercise_7_1` (`ex_integral_coord_inner`) |
| Exercise 7.2 | ridge, fixed `λ`: consistent | `exercise_7_2` (`ridge`, `ex_ridge_eq`, `ex_plim_sxx_add`) |
| Exercise 7.3 | ridge, `λ = cn`: plim `(Q_XX + cI)⁻¹Q_XXβ` | `exercise_7_3` |
| Exercise 7.4 | (a)–(f) | `exercise_7_4` |
| Exercise 7.5 | (7.13)–(7.16) | `exercise_7_5` |
| Exercise 7.6 | method of moments estimators | `exercise_7_6` (for `β`); `Ω̂` = `omegaHat` by definition |
| Exercise 7.7 | (a) `β` is the projection of `Y` on `X`; (b) consistency; (c) sandwich with `E[XX'(e + u)²]` | `exercise_7_7_a`, `exercise_7_7_bc` |
| Exercise 7.8 | `√n(σ̂² − σ²) →d N(0, E e⁴ − σ⁴)` | `exercise_7_8` (`exb_scalar_clt`) |
| Exercise 7.9 | (a) both estimators consistent | `exercise_7_9_a_ols`, `exercise_7_9_a_tilde` (`exb_integral_mul_eq_zero`); (b) efficiency conditions: not formalised (needs an efficiency theory for the estimator classes, not in this chapter) |
| Exercise 7.10 | forecast and its variance | point forecast `x'β̂`; variance `eq_7_36` (procedural answer) |
| Exercise 7.11 | (a) `√n(Ω̃ − Ω)` | `exercise_7_11_a`; (b)–(c) not formalised (the expansion of `√n(Ω̂ − Ω̃)` with a scalar CLT for `β̂` was not carried out) |
| Exercise 7.12 | `Â = −α̂²/(2β̂)`, interval | gradient `exercise_7_12`; with `theorem_7_9`, `theorem_7_12` |
| Exercise 7.13 | `γ̂`, `θ̂ = 1/γ̂`, delta method, standard error | `exercise_7_13`, `exercise_7_13_se` (F4 `delta_method_real`); `γ̂` is OLS of `X` on `Y` (Theorem 7.1) |
| Exercise 7.14 | `θ̂ = β̂₁β̂₂`, asymptotic law, interval | `exercise_7_14`, `exercise_7_14_vtheta` (with `theorem_7_9`, `theorem_7_12`) |
| Exercise 7.15 | `√n(β̂ − β) →d N(0, E[X⁶e²]/(E X⁴)²)` | `exercise_7_15` |
| Exercise 7.16 | random half-sample consistent | `exercise_7_16` (corrections 14) |
| Exercise 7.17 | (a) interval for `β₁ − β₂`; (b) `ρ̂` not reported; (c) claim not supported | `exercise_7_17_a`, `exercise_7_17_c`; (b) not formalised (a question about the report) |
| Exercise 7.18 | interval for `m(x)` with `x̃ = (1, x, x²)` | linear `r(β) = x̃'β` (`func_linear_assumption73`, `theorem_7_12`) |
| Exercise 7.19 | `√n(β̂₁ − β̂₂) →d N(0, 2V_β)` | `exercise_7_19` (module `SplitSample`; halves = even/odd observations, corrections 15); general step `split_sub_gaussian` (F4 `indjoint_sub_gaussian`); independence `split_indepFun_olsB`; the halves satisfy Assumption 7.2 with the same `β`, `V_β`: `split_assumption72_even`, `split_assumption72_odd`, `split_projCoef_odd`, `split_avar_odd` |
| Exercise 7.20 | WLS: (a) formula, (b) `β_W`, (c) plim, (d) asymptotic law | `exercise_7_20_a`, `exercise_7_20` (`wY`, `wX`, `exc_sxx_wX`, `exc_sxy_w`, `exc_sigmaXX_w`, `exc_qXY_w`, `exc_smat_w`) |
| Exercise 7.21 | forecast with `E[e² | X] = Z'γ` | not formalised (a procedure; the variance decomposition is `eq_7_36`) |
| Exercise 7.22 | (a) `γ̂` consistent; (b) law at `γ = 0` | `exercise_7_22_a`; (b) not formalised (generated-regressor expansion not carried out) |
| Exercise 7.23 | conditions for `β̃` consistent | `exercise_7_23` |
| Exercise 7.24 | plim `βE v/E v²`; condition `E v = E v²` | `exercise_7_24` (`exc_ratio_plim`) |
| Exercise 7.25 | plim `E[WXX']⁻¹E[WXY]`; consistent if `E[WXe] = 0` | `exercise_7_25` |
| Exercise 7.26 | infeasible WLS with weights `eᵢ⁻²` | not formalised: the asymptotics need moments of `e⁻¹` given `X` (e.g. `E[X e⁻¹] = 0`), which the exercise leaves unspecified |
| Exercise 7.27 | trimmed OLS consistent, asymptotic law | `exercise_7_27` (with the missing rank condition) and `exercise_7_27_needs_rank` (corrections 5); the asymptotic law is `exercise_7_20` (d) |
| Exercise 7.28 | cps09mar | not formalised (empirical) |

## Supporting declarations

`setup_holder_four`, `setup_integral_comp`, `setup_err_memLp`, `setup_g_integrable`,
`setup_coord_memLp`, `setup_assumption26`, `setup_g_randomSample`, `Assumption71.meas_y`,
`Assumption71.meas_x`; `insthLaw`, `insthP`, `insthX`, `insthY`, `insth_*`; `vest_abs_coord_le`,
`vest_tendstoInMeasure_of_abs_le`; `lev_maxNorm_nonneg`, `lev_maxNorm_le`, `lev_maxNorm_zero`,
`lev_tendstoInMeasure_of_abs_le_on`; `ahc_abs_mul_le_sum`, `ahc_sandwich_eq`;
`inf_measurable_vTheta`; `splitEven`, `splitOdd`, `split_randomSample_even`,
`split_randomSample_odd`, `split_integral_one`, `split_sigmaXX_odd`, `split_qXY_odd`.
