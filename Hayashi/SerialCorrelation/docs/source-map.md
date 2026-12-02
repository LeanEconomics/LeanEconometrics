# Source map: Hayashi Chapter 6, Serial Correlation

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 6, pp. 365–444. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.SerialCorrelation`; modules are in `HAYSerialCorrelation/`. "F5" is
`Econometrics.ErgodicStationary` (`Foundations/ErgodicStationary`), which already proves most of
§§6.1–6.3 and 6.5 and the estimation of `S` in §6.6 (its source map has the details); "Ch 2",
"Ch 3", "Ch 4" are `Hayashi.LargeSampleTheory`, `Hayashi.SingleEquationGMM`,
`Hayashi.MultipleEquationGMM`. Departures and printed errors are in
[corrections](corrections.md).

## §6.1 Linear processes (pp. 365–375)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 365, (6.1.1)–(6.1.2) | white noise, MA(q) autocovariances | F5 `IsWhiteNoise`, `eq_6_1_2` |
| Prop 6.1(a)–(d), (6.1.3)–(6.1.8), fn 1 | MA(∞): `L²` limit, mean, `γ_j`, summability, i.i.d. ⇒ ergodic | F5 `prop_6_1_a`–`prop_6_1_d`, `linproc_ma_sq_summable`, `linproc_sq_summable_not_abs` |
| Prop 6.2, (6.1.9)–(6.1.11) | filtering covariance-stationary processes | F5 `prop_6_2_a`, `prop_6_2_b` |
| (6.1.12)–(6.1.17) | products, inverses, (6.1.15a,b), recursion for `φ(L)⁻¹` | F5 `filtConv`, `eq_6_1_13`–`eq_6_1_17`, `filt_conv_comm` |
| (6.1.18)–(6.1.20), Prop 6.3 | stability, geometric bound, `(1 − φL)⁻¹` | F5 `IsStableAR`, `eq_6_1_18'`, `prop_6_3`, `eq_6_1_20` (corrections 3) |
| RQ 6.1.1 | Cauchy criterion for absolute summability | `review_6_1_1` |
| RQ 6.1.2 | autocovariances of `h₀x_t + h₁x_{t−1}` | F5 `exercise_6_3_a` (`n = 1`) |
| RQ 6.1.3 | (6.1.15b) | F5 `eq_6_1_15b` |
| RQ 6.1.4 | `1 − (3/4)z + (9/16)z²` is stable | `review_6_1_4` |
| RQ 6.1.5 | `φ₁ = 1/λ₁ + 1/λ₂`, `φ₂ = −1/(λ₁λ₂)` | `review_6_1_5` |
| RQ 6.1.6 | `(1 − φL)⁻¹` | F5 `eq_6_1_20` |

## §6.2 ARMA processes (pp. 375–386)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.2.1)–(6.2.2), p. 377 | AR(1), `|φ| < 1`: unique covariance-stationary solution | F5 `prop_6_4_a`, `theorem_14_21` |
| (6.2.3)–(6.2.4) | `|φ| > 1`: time reversal; unique covariance-stationary solution `μ − Σ_{j≥1}φ^{−j}ε_{t+j}` | `eq_6_2_3`, `eq_6_2_4` (`fwd_rev_covstat`, `fwd_eta_whiteNoise`, `fwd_arma_iff`) |
| p. 378, Case 3 | `|φ| = 1`: no covariance-stationary solution | `unit_root_not_covStat`, `ar1_unit_root` (`unit_centred`, `unit_subst`, `unit_norm_sum`; corrections 6) |
| (6.2.5) | AR(1) autocovariances | F5 `eq_6_2_5`; also via Yule–Walker `exercise_6_5_d` |
| Props 6.4, 6.5, (6.2.6)–(6.2.11) | AR(p), ARMA(p, q) | F5 `prop_6_4_a`–`prop_6_5_c` |
| p. 382 | `ψ_j` follow (6.1.17) for `j ≥ max(p, q + 1)` | `review_6_2_5` |
| (6.2.12), fn 3 | common roots | `eq_6_2_12`, `eq_6_2_12_arma` |
| (6.2.13), fn 4 | invertibility, AR(∞) | `arInfCoeff`, `arma_ar_inf_inv`, `arma_ar_inf_summable`, `eq_6_2_13` |
| (6.2.14)–(6.2.15) | ACGF, convergence on `|z| = 1`, `g(1) = Σγ_j` | `acgf`, `acgf_summable`, `eq_6_2_15` |
| (6.2.16)–(6.2.17), p. 384 | spectrum; autocovariances recoverable from it | `spec`; inversion: LS `spec_inversion` (DynamicProgramming LSTimeSeries, reached through F5), not restated |
| (6.2.18) | MA(1) | `eq_6_2_18` |
| **Prop 6.6**, (6.2.19)–(6.2.20) | `g_Y = h(z)g_X(z)h(z⁻¹)`; MA(∞) | `prop_6_6`, `prop_6_6_proc`, `acgf_whiteNoise`, `eq_6_2_19` |
| (6.2.21)–(6.2.22) | AR(p), ARMA ACGF | `spec_arma_filtFun`, `eq_6_2_22` (corrections 17) |
| RQ 6.2.1 | `E*(y_t | 1, y_{t−1}) = c + φy_{t−1}` for `|φ| < 1`; not for `|φ| > 1` | `review_6_2_1`; `review_6_2_1_explosive` (`E(y_{t−1}ε_t) = −σ²/φ`) |
| RQ 6.2.2 | `φ = −1`: no covariance-stationary solution | `review_6_2_2` |
| RQ 6.2.3, 6.2.4 | `φ(1) ≠ 0`, mean; the MA(∞) solves ARMA | F5 `arma_phi_one_ne_zero`, `arma_mean_of_solution`, `prop_6_5_a` |
| RQ 6.2.5 | ARMA(3, 1), ARMA(1, 2): from `j = 3` | `review_6_2_5`, `review_6_2_5_cases` |
| RQ 6.2.6, 6.2.7 | filtered spectrum; spectrum real valued | `review_6_2_6`, `review_6_2_7` |

## §6.3 Vector processes (pp. 387–391)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.3.1)–(6.3.4), p. 387–388 | vector MA(∞), `Γ_j = Σ Ψ_{j+k}ΩΨ_k'`, multivariate Prop 6.2 | F5 `eq_6_3_4`, `vlin_summable_autocov`, `vlin_inner_vecFilt_gen` |
| (6.3.5) | product of matrix filters | `eq_6_3_5` |
| (6.3.6), p. 388 | inverse exists if `|A₀| ≠ 0`; inverses commute | `mfilt_isUnit`, `eq_6_3_6` |
| (6.3.7)–(6.3.8′), p. 389 | determinantal stability ⇔ reversed form | `eq_6_3_8` (`mfilt_reverse`) |
| p. 389 | bivariate VAR(1) determinant | `mfilt_var1_det` |
| p. 389 | `Φ(L)⁻¹` geometrically bounded; VAR(p) (6.3.9) | F5 `var_psi_summable`, `varCompanion`, `var_stationary` |
| (6.3.10) | VARMA as a vector MA(∞) | not formalised (open: needs the matrix-coefficient analogue of F5's `prop_6_5_a`) |
| (6.3.11)–(6.3.17) | ACGF of vector processes | not formalised (open: matrix version of `prop_6_6`); `G(1)` is F5 `eq_6_5_6` |
| RQ 6.3.1 | vector MA(1) `Γ_j` | F5 `eq_6_3_4` |
| RQ 6.3.2 | commutativity of inverses | `eq_6_3_6` |
| RQ 6.3.3 | non-commuting matrix filters | `mfilt_not_comm` |
| RQ 6.3.4 | `A(L)B(L) = D(L) ⇔ B(L) = A(L)⁻¹D(L) ⇔ A(L) = D(L)B(L)⁻¹` | `mfilt_solve` |
| RQ 6.3.5 | `[A(L)B(L)]⁻¹ = B(L)⁻¹A(L)⁻¹` | `mfilt_mul_inv_rev` |

## §6.4 Estimating autoregressions (pp. 392–400)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.4.1), p. 392 | AR(1) as a regression, error `ε_t` | `arY`, `arYN`, `arXN`, `arBeta`, `arest_inner_beta`, `arest_err_ae` |
| p. 392 | `(y_t, x_t)` ergodic stationary (Assumption 2.2) | `arest_stat_erg` (via F5 `theorem_14_23`, `theorem_14_5`) |
| (6.4.2) | `E(ε_t² | x_t) = σ²` (Assumption 2.7) | `eq_6_4_2` |
| (6.4.3), pp. 392–393 | `g_t = x_tε_t` m.d.s. (Assumption 2.5) | `arest_mds` (filtration `arFiltration`), `arest_memLp_g`, `arest_assumption25` |
| p. 393 | `E(x_tε_t) = 0` (Assumption 2.3) | `arest_predetermined` |
| (6.4.4) | `E(x_tx_t') = [[1, μ], [μ, γ₀ + μ²]]`, determinant `γ₀ > 0` | `eq_6_4_4` |
| p. 393 | AR(1) satisfies Assumptions 2.1–2.5, 2.7 | `arest_ar1`; non-vacuity `arest_gaussian_ar1` |
| **Prop 6.7**, (6.4.5) | OLS for AR(p): consistent, `√n(β̂ − β) →d N(0, σ²E(xx')⁻¹)`, `s²S_xx⁻¹ →p σ²E(xx')⁻¹` | `prop_6_7` (`arest_olsAssumptions`, `arest_assumption25`; Ch 2 `prop_2_5_a`, `prop_2_5_b`) |
| p. 394, fn 6 | autocovariance matrix nonsingular if `γ₀ > 0`, `γ_j → 0` (Brockwell–Davis 5.1.1) | `toep_linearIndependent`, `toep_linearIndependent_centLift`, `toep_linearIndependent_past`, `toep_posDef_autocov` (corrections 5) |
| p. 394 | rank condition for AR(p) | `arest_sigmaXX_posDef` (`arRegL2`, `arest_sigmaXX_gram`, `arest_regL2_linearIndependent`) |
| p. 394 | `γ₀ ≥ σ² > 0`, `γ_j → 0` for AR(p) | `arest_autocov` |
| p. 394 | Prop 6.7 applies to lower true order | covered by `prop_6_7` (an AR(r) is an AR(p) with zero coefficients; `IsStableAR` is a condition on the polynomial) |
| p. 395 | sequential `t` rule | `seqT`, `lagsel_le_seqT`, `lagsel_seqT_eq_max` |
| (6.4.6) | `lim P(p̂ < p) = 0`, `lim P(p̂ > p) > 0` | `eq_6_4_6_under`, `eq_6_4_6_over` (`lagsel_tail_tendsto`, `lagsel_tail_pos`; corrections 4) |
| (6.4.7) | AIC/BIC | `infoCrit` |
| p. 397, claim (1) | `p̂_BIC ≤ p̂_AIC` for `n ≥ p_max + 8` | `claim_6_4_1` (`lagsel_argmin_mono`, `lagsel_log_eight`) |
| (6.4.8), claim (2) | BIC consistent, AIC overfits | not formalised (cited to Lütkepohl and Hannan–Deistler) |
| (6.4.9) | VAR as `M` equations with common regressors; efficient GMM = equation-by-equation OLS | `varRegressors`, `eq_6_4_9` (Ch 4 `mvr_ols`) |
| (6.4.10) | `Avar(δ̂) = Ω ⊗ E(x_tx_t')⁻¹` | `eq_6_4_10` (Ch 4 `eq_4_5_22`; corrections 9) |
| (6.4.11) | `Ω̂` | definition only; consistency as Ch 4's `prop_4_6` |
| (6.4.12) | multivariate information criterion; claim (1) | `infoCritVAR`, `claim_6_4_1_var` |
| (6.4.13), fn 7 | ARMA as a regression with MA(q) errors | not formalised (narrative) |
| RQ 6.4.1(a) | `Avar(φ̂) = σ²/γ₀ = 1 − φ²` | `review_6_4_1_a` |
| RQ 6.4.1(b) | inverse of `E(x_tx_t')`; nonsingular iff `V` | `review_6_4_1_b_det`, `review_6_4_1_b_null` (corrections 10) |
| RQ 6.4.2 | VAR(1) estimate `Â` | `review_6_4_2` |

## §6.5 Asymptotics for sample means (pp. 400–406)

| Source | Claim | Lean |
| --- | --- | --- |
| Prop 6.8, (6.5.1)–(6.5.2), fn 6 | `ȳ →m.s. μ`; `Var(√nȳ) → Σγ_j` | F5 `prop_6_8_a`, `eq_6_5_2`, `prop_6_8_b` |
| p. 402 | long-run variance `= g(1) = 2πs(0)` | F5 `smean_lrv_spec` |
| Prop 6.9 | CLT for MA(∞) | F5 `prop_6_9` |
| pp. 402–404, (6.5.3)–(6.5.5) | Gordin's condition, telescoping sum, AR(1) example | F5 `gordin_telescope`, `eq_6_5_4`, `eq_6_5_5`, `gar_gordin` |
| Prop 6.10 | Gordin's CLT | F5 `prop_6_10` |
| (6.5.6)–(6.5.8) | multivariate versions | F5 `eq_6_5_6`, `eq_6_5_8`, `vlin_prop_6_8_a`, `vlin_prop_6_8_b` |
| RQ 6.5.1 | `Var(√nȳ) = 1'V1/n` | `review_6_5_1` |
| RQ 6.5.2 | `Avar(ȳ) = σ²(Σψ_j)²` | F5 `review_6_5_2` |
| RQ 6.5.3 | AR(1): `ȳ →p μ`; `Avar(ȳ) = γ₀(1 + φ)/(1 − φ)` | F5 `prop_6_8_a`; `review_6_5_3` |
| RQ 6.5.4 | long-run covariance of `(H₀ + H₁L)x_t` | `review_6_5_4` (corrections 11) |
| RQ 6.5.5 | long-run variance of `ε_t − ε_{t−1}` is zero | `review_6_5_5` |

## §6.6 Serial correlation in GMM (pp. 406–412)

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 3.5′, (6.6.1)–(6.6.2) | Gordin's condition for `g_t`; `S = Σ Γ_j` | F5 `eq_6_6_1`, `eq_6_6_2`; `gmms_lrv_posSemidef` (positive semidefiniteness) |
| p. 407, first bullet | GMM consistent and asymptotically normal with `S = ΣΓ_j`; `Avar` consistently estimated given `Ŝ →p S` | Ch 3 `prop_3_1_a`; `gmms_normal_of_clt`, `prop_6_6_normal`; Ch 3 `prop_3_1_c` (corrections 8) |
| p. 407, second and third bullets | minimum variance at `W = S⁻¹`; two-step efficient GMM | Ch 3 `prop_3_5`, `gEff_two_step` (no use of Assumption 3.5) |
| p. 407, fourth bullet | `t`, `W`, `J`, `C`, `LR` statistics remain valid | `prop_6_6_t`, `prop_6_6_wald`, `gmms_J_of_clt`, `prop_6_6_J`, `gmms_C_of_clt`, `prop_6_6_C`; `LR`: not restated |
| Assumption 3.5′, non-vacuity | Assumptions 3.1–3.4, 3.5′ with `Γ₁ ≠ 0` | `gmminst_assumptions` (MA(1) errors) |
| (6.6.3)–(6.6.4) | `Γ̂_j`, truncated `Ŝ`, consistency | F5 `eq_6_6_3_consistent`, `eq_6_6_4`, `eq_6_6_4_consistent` |
| (6.6.5)–(6.6.9) | kernel estimators, truncated/Bartlett/QS kernels | F5 `eq_6_6_5`, `hacTrunc`, `eq_6_6_7`, `eq_6_6_8`, `eq_6_6_9` |
| p. 409 | Bartlett `Ŝ` PSD (Newey–West); truncated `Ŝ` may fail PSD | F5 `nw_posSemidef`, `nw_trunc_not_posSemidef` |
| pp. 408–410, fn 12 | consistency under bandwidth rates (Andrews, Den Haan–Levin) | F5 `hac_consistent` (under explicit sufficient conditions); Andrews' rate and bandwidth theory: not formalised (cited) |
| (6.6.10)–(6.6.15) | VARHAC, PSD | F5 `varhacBIC`, `varhacPhi`, `varhacOmega`, `varhac_posSemidef` |
| p. 412 | VARHAC rates | not formalised (cited) |
| RQ 6.6.1 | `x_t = z_t`: efficient GMM is OLS | `review_6_6_1` |
| RQ 6.6.2 | ignoring serial correlation: consistent, not efficient | Ch 3 `prop_3_1_a`, `gmms_normal_of_clt`; `review_6_6_2` (`rqS`, `rqA`, `rq_inv_two`, `rq_quad`) |

## §6.7 Conditional homoskedasticity (pp. 413–418)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.7.1)–(6.7.3) | `Γ_j = ω_jE(x_tx_{t−j}')` | `eq_6_7_3` |
| (6.7.4) | homoskedastic `Γ̂_j` | `homGammaHat`, `omegaHat`, `hgmmCross` |
| (6.7.5)–(6.7.6) | `Ŝ = X'Ω̂X/n` | `hgmmData`, `omegaMat`, `hgmm_data_lag`, `eq_6_7_5` |
| (6.7.7) | truncated weights | `eq_6_7_7` |
| (6.7.8) | Bartlett weights | `eq_6_7_8` |
| (6.7.9) | efficient GMM in data form | `eq_6_7_9` |
| (6.7.10) | `Avar` estimate `n[Z'X(X'Ω̂X)⁻¹X'Z]⁻¹` | `eq_6_7_10` |
| (6.7.11) | `x_t = z_t`: OLS, `n(Z'Z)⁻¹Z'Ω̂Z(Z'Z)⁻¹` | `eq_6_7_11` |
| (6.7.12), p. 416 | `E(z̃_tε̃_t) = (a) + (b)`; GLS not consistent in general | `eq_6_7_12`, `hgmm_gls_inconsistent` (corrections 12) |
| (6.7.13), p. 417 | Prais–Winsten `C`, `C'C = V⁻¹` | `prwC`, `prwV`, `prw_CVCt`, `eq_6_7_13`; printed `C'C = V` refuted: `prw_CtC_ne_V` (corrections 1) |
| (6.7.14) | transformed equation `y_t − φy_{t−1}` | `eq_6_7_14` |
| RQ 6.7.1 | (6.7.5) for `n = 3`, `q = 1` | `review_6_7_1` |
| RQ 6.7.2 | Sargan's statistic with serial correlation | `review_6_7_2` |
| RQ 6.7.3 | (6.7.9) is not OLS when `z_t ⊊ x_t` | `review_6_7_3` |
| RQ 6.7.4 | `Ω̂` for the Bartlett estimator without homoskedasticity | `review_6_7_4` |
| RQ 6.7.5 | `Avar(β̂_OLS)`, `Avar(β̂_GLS)`, configuration | `review_6_7_5_ols`, `review_6_7_5_gls`, `review_6_7_5_config` |

## §6.8 Forward exchange rates (pp. 418–428)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.8.1)–(6.8.3) | covered interest parity, risk neutrality: `E(ε_t | I_t) = 0` | the hypothesis `heff` (log approximations not formalised) |
| (6.8.4) | `E(ε_t) = 0` | `eq_6_8_4` |
| (6.8.5) | `E(ε_t | ε_{t−5}, …) = 0`; `Cov(ε_t, ε_{t−j}) = 0`, `j ≥ 5` | `eq_6_8_5`, `ffx_info_le`, `ffx_cov_zero` |
| p. 421 | Gordin's conditions (b), (c) hold | `ffx_gordin` |
| (6.8.6) | `√nε̄/√(γ₀ + 2Σ_{j≤4}γ_j) →d N(0, 1)` | `eq_6_8_6`, `ffx_lrv` |
| (6.8.7) | with sample autocovariances | `eq_6_8_7`, `ffx_tratio_eq` (corrections 7) |
| (6.8.8)–(6.8.9), p. 425 | regressions; orthogonality and identification | Assumption 3.3 is (6.8.10) at `j = 0`; identification: Ch 3 rank condition |
| (6.8.10) | `E(g_t | g_{t−5}, …) = 0` | `eq_6_8_10` |
| (6.8.11) | `Avar(β̂_OLS) = S_xx⁻¹ŜS_xx⁻¹` | Ch 2 `avarHat`, `prop_2_1_c` |
| Tables 6.1–6.2, Figures 6.1–6.5 | data | not formalised (empirical) |
| RQ 6.8.1 | the `t`-value is (6.8.7) | `review_6_8_1`, `ffx_tratio_eq` |
| RQ 6.8.2 | random walk: identification fails; AR(1): `f_t = (1 + φ)c + φ²s_t` | `review_6_8_2_rw`, `review_6_8_2_ar1` |
| RQ 6.8.3 | (6.8.10) | `eq_6_8_10` |

## Analytical Exercises (pp. 428–438)

| Source | Claim | Lean |
| --- | --- | --- |
| AE 1 | mean-square limits are a.s. unique | F5 `exercise_6_1` |
| AE 2 | proof of Prop 6.1(a)–(c) | F5 `prop_6_1_a`–`prop_6_1_c` |
| AE 3(a), (b) | autocovariances of `h(L)x_t` | F5 `exercise_6_3_a`, `exercise_6_3_b` |
| AE 4(a) | `p = 2`, distinct roots: (8) solves (1); initial conditions | `exercise_6_4_a`, `exercise_6_4_a_init` |
| AE 4(b) | example (4): `(c₁₀ + c₁₁j)2^{−j}` | `exercise_6_4_b`, `exercise_6_4_b_factor` |
| AE 4, (5) | general solution with multiplicities | not formalised for general `p` (open; cases `p = 2` above) |
| AE 4(c), (d) | `jⁿδʲ < Abʲ`; geometric bound | F5 `exercise_6_4_c`, `prop_6_3` |
| AE 5(a)–(d) | Yule–Walker | `exercise_6_5_a`, `exercise_6_5_b`, `exercise_6_5_c`, `exercise_6_5_d` |
| AE 6(a)–(c) | AR(1) without filters | `unit_subst` (a), `exercise_6_6` (b), (c) is the definition of the `L²` sum |
| AE 7(a) | companion form, successive substitution | `exercise_6_7_a` |
| AE 7(b), sign | `p = 2`; `p = 3` and the sign error | `exercise_6_7_b`, `exercise_6_7_p3`, `exercise_6_7_sign` (corrections 2) |
| AE 7(c) | `F³ = TΛ³T⁻¹` | `exercise_6_7_c` |
| AE 7(d), (e) | `ξ_{t,n} → ξ_t`, MA(∞) via `Fⁿ → 0` | F5 `varCompanion`, `var_psi_succ`, `var_psi_summable` (different route); not restated |
| AE 8(a), (b) | AR(1) started at `t = 0` | `exercise_6_8_a`, `exercise_6_8_b` |
| AE 9(a), (b) | Cesàro; Prop 6.8(a) | F5 `exercise_6_9_a`, `prop_6_8_a` |
| AE 10(a), (b) | Kronecker; Prop 6.8(b) | F5 `exercise_6_10_a`, `prop_6_8_b` |
| EE 1 | foreign-exchange data | not formalised (empirical) |
| EE 2(b) | Fama regression: `γ_j = 0` for `j > 2` | `ffx_cov_zero` with `h = 3` |
| EE 2(a), (c), (d) | data | not formalised (empirical) |
