# Source map: Hansen Chapter 15, Multivariate Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages),
Chapter 15, pp. 512–548. Lean names are relative to `Hansen.MultivariateTimeSeries`; modules are in
`HANMultivariateTimeSeries/`. "F5" is `Econometrics.ErgodicStationary`, "HAY4"/"HAY6" are
`Hayashi.MultipleEquationGMM`/`Hayashi.SerialCorrelation`, "HAN11"/"HAN14" are
`Hansen.MultivariateRegression`/`Hansen.TimeSeries`. Departures and printed errors are in
[corrections](corrections.md).

Dependencies used: F1 (`decomp_cholesky`, `decomp_cholesky_three`), F4, F5 (projection on the past,
`asFilt`, `theorem_14_2`, `theorem_14_3`, `theorem_14_5`, `varCompanion`, `varPsi`,
`var_psi_succ`, `var_psi_summable`, `varhac_psi_sum_mul`, `vlin_prop_6_8_b`, `mds_mul_predictable`,
`theorem_14_11`), HAY2 (`sigmaXX`, `olsB`, `eq_2_9_6`), HAY6 (`varRegressors`, `eq_6_4_9`,
`eq_6_4_10`), HAY4 through HAY6 (`prop_4_1`, `mgmm_normal`, `eq_4_5_9`, `lgmm_normal`), HAN7
(`projCoef`), HAN11 (`theorem_11_1`, `theorem_11_3`), HAN14 (`theorem_14_35`, `alphaMix`,
`theorem_14_12_summable`, `theorem_14_15`, `mix_ergodic`, `instGauss`, `theorem_14_28`,
`theorem_14_35_mds`, `ts_olsAssumptions`, `ts_ar_stat_erg`), HAY2 also `eq_2_9_6`, `eq_2_6_5`,
`Assumption27`, and F5 also `theorem_14_23`, `theorem_14_24`, `gordinInfo`, `gar_indep_past`.

## §§15.1–15.3 Models and projection (pp. 512–513) — `Projection`

| Source | Claim | Lean |
| --- | --- | --- |
| §15.1–15.2, (15.1) | VAR(p) as stacked AR-DL equations | definitions (`varCompanion`, `varSol`; VAR equation in `theorem_15_7`) |
| §15.3 | multivariate past `Ỹ_{t−1}`, projection, innovations (15.2) | `mvPastSpan`, `mvProjErr`, `mvproj_err_orth`, `mvproj_err_mem` |
| **Thm 15.1** | `Y_t = P_{t−1}[Y_t] + e_t`, `E e_t = 0`, `E e_{t−ℓ}e_t' = 0`, `Σ < ∞` | `theorem_15_1` (`mvproj_err_uncorr`, `mvproj_err_norm_le`, `mvproj_err_orth_of`, `mvproj_coord_covStat`); strict stationarity of `e_t` not formalised (D1) |
| **Def 15.1** | multivariate white noise | `IsMultWhiteNoise`, `mwn_cov`, `mwn_isVecWhiteNoise` (= F5 `IsVecWhiteNoise`), instance `mwn_instance` |

## §§15.4–15.5 Wold, MA/AR recursion, impulse responses (pp. 514–517) — `MovingAverage`

| Source | Claim | Lean |
| --- | --- | --- |
| **Thm 15.2** (15.3) | multivariate Wold decomposition | not formalised (D7) |
| **Thm 15.3** (15.4) | VAR(∞) representation | not formalised (cited by Hansen to Meyer–Kreiss 2015; D7) |
| **Thm 15.4** | `Σ Θ_ℓe_{t−ℓ}` a.s. convergent, strictly stationary, ergodic | `theorem_15_4` (`vlinProc`, `vlinMap`, `vlin_measurable_map`, `vlin_eq_map`) |
| p. 515 | `Θ(z) = A(z)⁻¹` | `arPoly`, `ma_mul_left`, `ma_mul_right`, `ma_mul_left_inv`, `ma_coefL_eq` |
| **Thm 15.5** | `Θ_j = Σ_{ℓ=1}^j A_ℓΘ_{j−ℓ}` | `maCoef`, `theorem_15_5`, `ma_coef_succ_right`, `ma_coeff_mul_range`, `ma_coeff_mul_range'`; VAR(p) = F5 `varPsi`: `varLag`, `ma_coef_eq_varPsi` (F5 `var_psi_succ`) |
| p. 515 | `Θ_1, Θ_2, Θ_3` illustration | `ma_coef_three`, `ma_coef_three_printed_false` (corrections 1) |
| p. 516 | `P_t[Y_{t+h}] = μ + Σ Θ_{h+ℓ}e_{t−ℓ}`, `IRF(h) = Θ_h` | `maForecast`, `irf_projection`, `irf_forecast_split`, `irf_eq_theta`, `irf_tsum_change` |
| p. 516 | linearity/symmetry of IRF in the innovation | `irf_eq_theta` (response `Θ_hv` linear in `v`) |
| p. 516 | conditional-expectation IRF coincides under MDS | not formalised (remark) |
| p. 516 | `CIRF(h)`, `C = Θ(1) = A(1)⁻¹`, differenced VAR | `cirf`, `cirf_response`, `cirf_levels`, `cirf_tendsto_longRun`, `longRun_from_one`, `longRun_from_one_ne` (corrections 2) |

## §§15.6–15.7 VAR(1) and VAR(p) (p. 517; proof p. 544) — `VAR`

| Source | Claim | Lean |
| --- | --- | --- |
| **Thm 15.6** | VAR(1), `|λ_i(A_1)| < 1` ⇒ strictly stationary and ergodic | `theorem_15_6` (`var1_stable`, `var1_psi`) (D3, corrections 9) |
| **Thm 15.7** | roots of `det A(z)` outside the unit circle ⇒ strictly stationary, ergodic | `theorem_15_7`, `var_solution`, `var_stable_of_roots`, `var_companion_eigen`, `var_companion_row`, `var_companion_row_zero`, `var_ma_solves`, `varMean`, `varSol` (D2) |

## §§15.8–15.9 Regression notation and estimation (pp. 518–519) — `Regression`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.5)–(15.6) | `Y_t = A'X_t + e_t`, `Σ = E e_te_t'` | `regDep`, `regErr`, `regSigma`, `regCoef`, HAY6 `varRegressors` (`reg_varRegressors_eq`, `reg_X_some`, `reg_X_none`, `reg_X_memLp`, `reg_measurable_X`, `reg_measurable_Xmap`, `regXmap`) |
| p. 518, (15.7) | projection coefficient, `E X_te_t' = 0` | `eq_15_7` |
| **Thm 15.8** | `Σ > 0` ⇒ `Q > 0`, `A` identified | `theorem_15_8` (`reg_lp_sum`, `reg_gram`, `reg_relation_apply`) (D4, corrections 10) |
| §15.9 | systems LS = equation-by-equation OLS | `reg_systems_ols` (HAY6 `eq_6_4_9`; HAN11 `eq_11_6`) |
| (15.8), **Thm 15.9** | `Â →p A`, `Σ̂ →p Σ` | `theorem_15_9`, `regSigmaHat` (HAN14 `theorem_14_35`, HAY4 `prop_4_1`); stationarity of the data `reg_window`, `reg_window_stat`, `reg_data_eq`, `reg_measurable_data`, `reg_data_stat`, `reg_data_stat_erg`, `reg_meW_stat_erg` |

## §§15.10–15.12 Asymptotics, covariance estimation, lag length (pp. 519–521) — `Asymptotics`, `MixingCLT`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 519 | `a = vec(A)`, `â = vec(Â)` | `asyAhat`, `asy_meEst_eq` |
| **Thm 15.10** | MDS: `√n(â − a) →d N(0, (I⊗Q)⁻¹Ω(I⊗Q)⁻¹)`, `Ω = E[ee'⊗XX']` | `theorem_15_10` (`asyOmega`, `asy_sigmaXZ`, `asy_smat`, `asy_orth`, `asy_meAssumptions`, `asy_assumption44`, `asy_g_memLp`, `asy_assumption45`, `asy_data_identDistrib`, `asy_integrable`, `asy_sandwich_one`) (D5) |
| p. 520 | homoskedastic: `Ω = Σ⊗Q`, `V = Σ⊗Q⁻¹` | `asy_homoskedastic`, `asy_assumption47` (HAY4 `eq_4_5_9`, HAY6 `eq_6_4_10`) |
| **Thm 15.11** | mixing, misspecified VAR | `theorem_15_11` (D6); vector mixing CLT `mclt_vector` (`mcltLRV`, `mclt_cross_bound`, `mclt_summable`, `mclt_posSemidef`, `mclt_quad`), `mclt_lgmm_normal`, `mclt_holder`, `mcltGmap`, `mcltG`, `mclt_measurable_Gmap`, `mclt_G_apply`, `mclt_G_nat`, `mclt_G_window` |
| (15.9) | homoskedastic `V̂` | `asyXtX`, `asyVhom`, `asy_vhom_consistent`, `asy_XtX_eq`, `asy_inv_smul` |
| (15.10) | robust `V̂` | `asyGhat`, `asyVrobust`, `asy_vrobust_eq`, `asy_vrobust_consistent` (HAN11 `theorem_11_3`), `asy_meSxz_transpose` (corrections 12) |
| (15.11) | Newey–West `V̂` | `asyOmegaNW`, `asyVNW` (definitions); consistency not formalised (needs HAC under mixing; F5 `theorem_14_34` covers a dependence-bound version) |
| p. 521 | bootstrap remarks | not formalised (no claim) |
| §15.12 | `AIC(p)`, `K(p) = m(pm + 1)` | `asyK`, `asy_card_coef`, `asyAIC`, `asy_aic_div` (HAY6 `infoCritVAR`), `asy_aic_stata` |
| non-vacuity | Gaussian i.i.d. VAR(1) instance | `asyInstY`, `asyInstFiltration`, `asy_inst_meas`, `asy_inst_err`, `asy_inst_X`, `asy_instance`, `asy_instance_applies`; mixing: `mclt_inst_summable`, `mclt_vector_instance`, `mclt_vector_instance_applies`, `theorem_15_11_instance`, `theorem_15_11_instance_applies` |
| §15.13 | illustration, Table 15.1 | not formalised (empirical) |

## §§15.14–15.17 Predictive regressions, IRF estimation, local projections (pp. 522–527) — `Predictive`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.12)–(15.13), **Thm 15.12** | `h`-step predictive VAR(p), `u_t` MA(h−1), `B_1 = Θ_h` | `theorem_15_12`, `predB`, `pred_B_zero`, `pred_top_pow`, `predStack`, `predTop`, `pred_companion_step`, `pred_companion_iter`; projection `theorem_15_12_orth` (corrections 11: `pred_two`, `pred_two_last`, `pred_two_printed_false`) |
| **Thm 15.13** | predictive regression under mixing | not formalised: the regression set-up is VAR-specific (dependent variable `Y_t`, regressors from lag 1); the proof would be `theorem_15_11`'s with a window of length `h + p − 1` (corrections 13) |
| §15.15 | plug-in IRF recursion `Θ̂_h = Σ Â_ℓΘ̂_{h−ℓ}` | `theorem_15_5` applied to the estimates (`maCoef`); delta method: HAN11 `theorem_11_2` (not restated) |
| §15.16 | local projection estimand `= Θ_h` | `pred_local_projection` |
| §15.17 | Durbin regression; Chang–Sakata `Y_{t+h} = μ + Θ_he_t + v_{t+h}` | `pred_chang_sakata`; generated-regressor asymptotics not formalised (narrative, HAN12 §12.26–12.27) |

## §§15.18–15.30 Orthogonalised and structural VARs (pp. 527–544) — `Structural`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.15) | `ε = B⁻¹e` has covariance `I` | `eq_15_15`, `svar_cov_transform`, `svar_orth_shocks`, `svar_ae_iff` |
| (15.16) | `B = chol(Σ)`; uniqueness | `eq_15_16` (F1 `decomp_cholesky`), `svar_chol_unique` |
| p. 527 | recursive structure | `svar_recursive_three`, `svar_recursive_three_printed_false` (corrections 4) |
| (15.17) | `A = B⁻¹` lower triangular | `eq_15_17` |
| p. 527 | square root not unique | `svar_sqrt_mul_orth`, `svar_sqrt_not_unique` |
| §15.19 | `OIRF(h) = Θ_hB`, `OIRF_ij = θ_ih'b_j`, COIRF | `oirf`, `svar_oirf_apply`, `svar_wold_shocks`, `svar_oirf_response`, `coirf`, `svar_coirf_eq`, `svar_coirf_from_one`, `svar_coirf_from_one_ne` (corrections 3) |
| §15.20 | OIRF estimation (delta method, bootstrap) | not formalised (narrative) |
| §§15.21, 15.24, 15.28 | illustrations | not formalised (empirical) |
| (15.18)–(15.20), §15.22 | FEVD; rows sum to one | `fevTotal`, `fevContrib`, `fevd`, `eq_15_18`, `eq_15_20`, `svar_var_orth`, `svar_fevd_nonneg`, `svar_fevd_le_one`, `svar_fevd_sum_one`, `svar_fev_pos` |
| §15.23 | recursive identification; ordering of the first group irrelevant for the last shock | `svar_recursive_last` |
| (15.21)–(15.23) | `AΣA' = BB'` | `eq_15_23`, `svar_eq_15_23_alg` |
| §15.25–15.26 | order condition, necessary not sufficient | `svar_order_count`, `svar_order_rotation`, `svar_order_not_sufficient` |
| p. 537 | Blanchard–Perotti identified | `svar_bp_eqs`, `svar_bp_identified` |
| pp. 537–538 | Keating identified if `a_31 ≠ 0` | `svar_keating_eqs`, `svar_keating_identified` (needs also `a_41 ≠ −1`), `svar_keating_printed_false`, `svar_keating_a31_zero` (corrections 5) |
| (15.24)–(15.25), §15.27 | long-run restrictions, `C = chol(A(1)⁻¹ΣA(1)⁻¹')`, `B = A(1)C`, SIRF sum | `eq_15_25`, `svar_lr_exists`, `svar_lr_unique`, `svar_lr_B`, `svar_lr_printed_false`, `svar_sirf_sum`, `svar_sirf_from_one`, `svar_sirf_from_one_ne` (corrections 2, 6, 7) |
| (15.26)–(15.31), §15.29 | proxy SVAR: IV identification of `a_21`, `a_31`; column of `A⁻¹` up to scale | `eq_15_29`, `svar_proxy_iv`, `svar_proxy_col` |
| (15.32)–(15.36), §15.30 | dynamic factor model: stacking and static form | `eq_15_35`, `dfmH`, `svar_dfm_lag`, `eq_15_36` (corrections 8); state-space estimation not formalised |
| §15.31 | technical proofs | Thm 15.6: `theorem_15_6`; Thm 15.8: `theorem_15_8`; Thm 15.12: `theorem_15_12` |

## Chapter 14 completions (Hansen §§14.31–14.33, 14.40, pp. 480–482, 490) — `TimeSeriesCompletions`

HAN14 (`Hansen.TimeSeries`) cannot import this project, so the Chapter 14 results that need the
vector mixing CLT (and Theorems 14.30–14.31, which need more than HAN14 has) are proved here; HAN14's
source map points to these rows. Departures: corrections D8.

| Source | Claim | Lean |
| --- | --- | --- |
| p. 481 | `E Y_t⁴ < ∞` from `E e_t⁴ < ∞` by Minkowski (`Σ|b_j| < ∞`) | `tsc_asFilt_memLp` (any `q ≥ 1`) |
| Thm 14.27, p. 479 (MDS errors) | true AR(p) with `E[e_t | ℱ_{t−1}] = 0`, `σ² > 0`: not purely deterministic, `Q > 0` | `tsc_ar_projErr` (projection error = `e_t`), `tsc_mds_orth`; `Q > 0` via HAN14 `theorem_14_28` |
| (14.38), Thm 14.23 | AR(p) error, coefficients, stationary solution | `tscArErr`, `tscArCoef`, `tsc_inner_arCoef`, `tscArSol`, `tsc_arSol_hyps` (F5 `theorem_14_23`, `theorem_14_24`) |
| pp. 480–481 | `X_te_t` is an MDS; `n^{−1/2}ΣX_te_t →d N(0, Σ)`; `α` = projection coefficient | `tsc_ar_mds` (general adapted stationary ergodic solution; via HAN14 `theorem_14_35_mds`), `tscLagFiltration` |
| **Thm 14.30**, p. 481 | `√n(α̂ − α) →d N(0, Q⁻¹ΣQ⁻¹)` | `theorem_14_30` |
| p. 481, **Thm 14.31** | homoskedastic MDS: `Σ = Qσ²`, `V⁰ = σ²Q⁻¹` | `theorem_14_31`, `tsc_ar_mds_homoskedastic` (HAY2 `eq_2_6_5`) |
| p. 482 | AR(1) without intercept: `V⁰ = 1 − α₁²` | not restated (i.i.d. errors: HAY6 `review_6_4_1_a`) |
| non-vacuity (14.30–14.31) | Gaussian i.i.d. errors, natural filtration, `Y_t = Y_{t−1}/2 + e_t` | `tscInfoFiltration`, `theorem_14_31_instance`, `theorem_14_31_instance_applies` |
| §14.33, **Thm 14.32**, p. 482 | misspecified AR(p) under mixing: `Ω` convergent, `√n(α̂ − α) →d N(0, Q⁻¹ΩQ⁻¹)` | `theorem_14_32` (`tscArX`, `tsc_arX_nat`, `tscArMap`, `tsc_measurable_arMap`, `tsc_ar_window`, `tsc_ar_hyps`, `tscScore`); instance `theorem_14_32_instance`, `theorem_14_32_instance_applies` |
| **Thm 14.35**, p. 490, mixing part | time-series regression under mixing, `Ω = Σ_ℓ E[X_{t−ℓ}X_t'e_te_{t−ℓ}]` | `theorem_14_35_mixing` (via `mclt_vector` and `tsc_ols_normal_of_clt`); instance `theorem_14_35_mixing_instance` |

## §15.32 Exercises (pp. 545–548) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 15.1(a) | stable, stationary | `exercise_15_1_a_eigen`, `exercise_15_1_a`, `exercise_15_1_a_stationary` (helpers `ex15_eig_two`, `ex15_quad_stable`, `ex15_stable_two`) |
| Ex 15.1(b) | not stable; no causal stationary solution | `exercise_15_1_b`, `exercise_15_1_b_no_stationary_solution` (corrections 15) |
| Ex 15.1(c) | stable | `exercise_15_1_c`, `exercise_15_1_c_stationary` |
| Ex 15.2 | VAR(2) stationary | `ex15_2_lags`, `exercise_15_2`, `exercise_15_2_stationary` |
| Ex 15.3 | VAR(1) with AR(1) errors is VAR(2) | `exercise_15_3` |
| Ex 15.4 | independent ARs: diagonal VAR | `exercise_15_4`, `exercise_15_4_cov` |
| Ex 15.5 | `Θ_h = A^h` | `exercise_15_5` |
| Ex 15.6 | `Θ_1, …, Θ_4` of a VAR(2) | `exercise_15_6` |
| Ex 15.7 | companion form, `IRF(h) = S'F^hS` | `ex15_sel`, `exercise_15_7_companion`, `exercise_15_7_irf` |
| Ex 15.8–15.9 | Granger non-causality | `ex15_noGrangerCause`, `exercise_15_8`, `exercise_15_9` |
| Ex 15.10 | parameter counts | `exercise_15_10` ("does it make sense" is a judgment) |
| Ex 15.11 | Cholesky by recursive regressions | `exercise_15_11_two`, `exercise_15_11_three_coef`, `exercise_15_11_three` (moment level) |
| Ex 15.12 | Cholesky, upper triangular factor, OIRFs | `ex15_cholTwo`, `exercise_15_12_a`, `exercise_15_12_a_printed`, `exercise_15_12_b`, `exercise_15_12_c`, `exercise_15_12_e_reorder`, `ex15_sqrt_036`, `exercise_15_12_d`, `exercise_15_12_e`, `exercise_15_12_f` (corrections 14) |
| Ex 15.13 | interpretation | not formalised (narrative) |
| Ex 15.14–15.16, 15.19 | empirical | not formalised (empirical) |
| Ex 15.17(a)–(c) | structure, identification iff `a_31 ≠ 0`, simultaneity | `exercise_15_17_a`, `ex15_17_eqs`, `exercise_15_17_b`, `exercise_15_17_b_a31_zero`, `ex15_simultaneous`, `exercise_15_17_c`; (d)–(e) empirical |
| Ex 15.18(a)–(b) | structure, identification iff `a_31 ≠ 0` | `exercise_15_18_a`, `ex15_18_eqs`, `exercise_15_18_b`, `exercise_15_18_b_a31_zero`; (c)–(d) empirical |
| Ex 15.20(a)–(b) | lower-triangular `C`, identified | `exercise_15_20_a`, `exercise_15_20_b`; (c)–(e) empirical |
