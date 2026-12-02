# Source map: Hansen Chapter 10

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 10,
Resampling Methods, pp. 257–306, with Exercises 10.1–10.31. Lean names are relative to
`Hansen.Resampling`; modules are in `HANResampling/`. Departures and printed errors are in
[corrections](corrections.md). Samples have size `n + 1` (corrections, item 12).

Reused from dependencies. F4 (`Econometrics.Asymptotics`): `RandomSample`, `sampleMean`,
`covMat`, `lln_slln`, `lln_memLp_two_coord`, `lindeberg_clt_vector_quad`,
`lindv_inner_eq_sum`, `lindv_posSemidef_of_tendsto`, `theorem_6_6`, `theorem_6_15_randomSample`,
`maxNorm`, `maxbound_norm_le_maxNorm`, `PlimMat`, `cmt_plimMat_inv`, `theorem_6_1`,
`theorem_6_6_pair`, `IsOpOne`, `stochorder_isOpOne_of_tendstoInDistribution`, `cdf_map_eq`,
`cdf_tendstoInDistribution_iff`, `slutsky_tendstoInDistribution_id_of_hasLaw`,
`clt_covMat_posSemidef`,
`modes_tendstoInMeasure_pi_iff`, `modes_tendstoInMeasure_matrix_iff`, `mulVecE`,
`slutsky_map_multivariateGaussian_mulVecE`, `slutsky_continuous_mulVecE`. F2
(`Econometrics.Inequalities`): `rademacher`, `rademacher_integral`. F3
(`Econometrics.SamplingDistributions`): `normCDF`, `ncdf_neg`, `ncdf_singleton`,
`ncdf_strictMono`. Hansen Chapter 3 (`Hansen.LeastSquaresAlgebra`): `looCoef`, `looResid`,
`theorem_3_7` ((10.4)). Hansen Chapter 4 (`Hansen.LeastSquaresRegression`): `covSandwich`,
`covHC0`, `covHC3`, `eq_4_38_4_39`, `cov_gram_inv_transpose`, `cov_meat_quad`. Hansen Chapter 7
(`Hansen.AsymptoticLeastSquares`): `Assumption72`, `projCoef`, `omegaHat`, `theorem_7_1`,
`eq_7_2`, `theorem_7_6`, `setup_g_memLp_two`, `Assumption73`, `theorem_7_3`, `normal_avar_posSemidef`,
`vHC0`, `inf_div_sqrt_eq`; through it Hayashi Chapter 2
(`Hayashi.LargeSampleTheory`): `olsB`, `sxx`, `sxy`, `olsG`, `olsErr`, `sigmaXX`, `smat`,
`avar`, `sHat`, `ols_sigmaXX_transpose`, `setup_measurable_inv`, `setup_measurable_mulVecE`,
`setup_measurable_olsB`, `setup_measurable_matMul`, `test_inner_gaussian`, `test_single_quad`,
and Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS`): `olsCoef`,
`olsResid`, `leverage`.

## §§10.1–10.5 Jackknife (pp. 257–263) — `Jackknife`

| Source | Claim | Lean |
| --- | --- | --- |
| §§10.1–10.2 | introduction, wage example, `μ = exp(16β₁ + β₂ + σ²/2)` | not formalised (narrative; empirical) |
| (10.1), p. 258 | Tukey's `V̂^jack`, `θ̄` | `jackVar`, `jackMean` |
| (10.2), p. 259 | `Ȳ₍₋ᵢ₎ = (n/(n − 1))Ȳ − Yᵢ/(n − 1)` | `looMean`, `eq_10_2` |
| p. 259 | `n⁻¹ Σ Ȳ₍₋ᵢ₎ = Ȳ`; `Ȳ₍₋ᵢ₎ − Ȳ = (Ȳ − Yᵢ)/(n − 1)` | `jack_mean_looMean`, `jack_looMean_sub` |
| (10.3), p. 259 | `V̂^jack_Ȳ = (n(n − 1))⁻¹ Σ (Ȳ − Yᵢ)(Ȳ − Yᵢ)'` | `eq_10_3` |
| (10.4), p. 259 | `β̂₍₋ᵢ₎ = β̂ − (X'X)⁻¹Xᵢẽᵢ` | Chapter 3 `theorem_3_7` |
| (10.5), p. 259 | `V̂^jack_β = ((n − 1)/n)V̂^HC3 − (n − 1)(X'X)⁻¹μ̃μ̃'(X'X)⁻¹` | `eq_10_5` (with `jack_centered_sum`, `jack_vecMulVec_mulVec`, `jack_vecMulVec_smul`) |
| pp. 260–261 | `V̂^jack_θ ≃ R̂'V̂^HC3R̂`; `≃ G'V̂^jack_W G` (mean-value approximations) | not formalised (heuristic approximations, no precise statement) |
| §10.4, Table 10.1 | jackknife standard errors | not formalised (empirical) |
| §10.5, pp. 262–263 | delete-cluster jackknife | the formula is `jackVar` over clusters; the asymptotic equivalence with (4.59) is asserted without proof in the book; not formalised |

## §§10.6–10.9 The bootstrap algorithm and distribution (pp. 263–269) — `Basic`, `Moments`, `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| §10.6, p. 264 | i.i.d. sampling with replacement from the sample | `BootSpace`, `bootMeasure`, `bootIdx`, `unifFin`, `boot_map_bootIdx`, `boot_iIndepFun` |
| (10.6), p. 264 | `P[observation in bootstrap sample] = 1 − (1 − 1/n)ⁿ → 1 − e⁻¹ ≃ 0.632`; `0.641` at `n = 20` | `eq_10_6`, `mom_eq_10_6_tendsto`, `mom_one_sub_exp_neg_one_bounds`, `mom_eq_10_6_n20` |
| (10.7), p. 265 | `V̂^boot`, `s^boot` | `bootVar` |
| p. 265 | normal-approximation interval | definition only; not formalised |
| (10.8), p. 267 | percentile interval; empirical quantiles | `IsSampleQuantile` |
| p. 267 | transformation-respecting (quantile equivariance) | `ex_quantile_strictMono` |
| p. 267 | delta-method interval for `σ` not transformation-respecting | not formalised (numerical illustration) |
| (10.9), pp. 268–269 | `G*ₙ(u) = Gₙ(u, Fₙ)`; the bootstrap probability is conditional on the data | `boot_prod_apply` (conditioning identity), `bmean`, `smean` |
| p. 269 | Glivenko–Cantelli | not formalised (cited to *Probability and Statistics for Economists*) |

## §§10.10–10.11 Moments of the bootstrap (pp. 269–271) — `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.10), p. 269 | `E*Y* = Ȳ` | `eq_10_10` (`boot_integral_comp`) |
| (10.11), p. 270 | `var*Y* = Σ̂` | `eq_10_11` |
| p. 270 | raw and central moments and cumulants of `Y*` are the sample ones | `mom_raw_moment`, `mom_central_moment`, `mom_cumulant`, `cumulantOf`, `rmom`, `cmom` |
| (10.12), p. 270 | `E*Ȳ* = Ȳ` | `eq_10_12` |
| (10.13), p. 270 | `var*Ȳ* = n⁻¹Σ̂` | `eq_10_13`, `eq_10_13_matrix` (independence: `boot_integral_mul`) |
| (10.14), p. 271 | third to sixth moments of `Z*ₙ` | `eq_10_14` (with `mom_sum_pow_moments`; corrections, item 7) |

## §10.12 Bootstrap asymptotics (pp. 271–274) — `Basic`, `CLT`, `Consistency`, `Portmanteau`, `Delta`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.1, p. 271 | convergence in bootstrap probability | `BootTendstoInProb` |
| Theorem 10.1, p. 271 | `Zₙ →p Z` ⇒ `Zₙ →p* Z` | `theorem_10_1` |
| Theorem 10.2, p. 272 | bootstrap WLLN | `theorem_10_2` (`Ȳ* − Ȳ →p* 0`; corrections, item 15); `theorem_10_2_mean` (`Ȳ* →p* μ`, `dm_ui_of_randomSample`, `dm_prob_of_sub`; corrections, item 16); scalar form `dm_wlln_real` |
| Theorem 10.3, p. 272 | bootstrap CMT (probability) | `theorem_10_3` |
| Definition 10.2, p. 272 | convergence in bootstrap distribution | `BootTendstoInDistrCdf` (as printed), `BootTendstoInDistr` (vector form); the vector form implies the printed one: `pm_cdf_of_bootTendstoInDistr` (corrections, item 14) |
| — | subsequence principle | `boot_tendstoInDistr_of_control`, `boot_tendstoInProb_of_control` |
| Theorem 10.4, p. 272 | bootstrap CLT for the mean | `theorem_10_4` (conditional Lindeberg step `clt_core`, F4 `lindeberg_clt_vector_quad`; `clt_ae_scov`, `clt_ae_smean`) |
| Theorem 10.5, p. 273 | bootstrap CMT (distribution) | `theorem_10_5` (portmanteau step `pm_tendstoInMeasure_of_lipschitz` with the Lipschitz envelopes `pmLower`, `pmUpper`; continuous case `pm_continuous_map`; corrections, item 8) |
| — | bootstrap Slutsky theorem; tightness in bootstrap probability | `pm_slutsky`, `pm_tight` |
| Theorem 10.6, p. 273 | bootstrap delta method | `theorem_10_6`, `theorem_10_6_gaussian` (`dm_core`, `dm_strict_remainder`; corrections, item 17) |
| Theorem 10.7, p. 273 | smooth function model | `theorem_10_7` |
| Theorem 10.8, p. 274 | `V̂*_θ →p* V_θ` | `theorem_10_8` (`dm_prob_pi`, `dm_prob_prod`, `dm_tendstoInMeasure_sum`; corrections, item 17) |

## §§10.13–10.15 Bootstrap variance (pp. 274–277) — `Variance`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.15)–(10.16), Theorem 10.9 | UI ⇒ bootstrap variance consistent | `n → ∞`: `theorem_10_9` (`BootUnifSqIntegrable`, `var_moment`, `var_abs_sub_clamp`; instances `var_unifSq_of_bounded`, `var_instance`); `B → ∞`: `theorem_10_9_B` (corrections, item 19) |
| (10.17), p. 275 | `E*Z*ₙ⁴ = O_p(1)` | the exact fourth moment is `eq_10_14`; the `O_p` bound not formalised |
| Theorem 10.10, p. 275 | bounded `p`-th derivative ⇒ uniformly square integrable | not formalised (needs Rosenthal's inequality for bootstrap means, not available in the dependencies); corrections, item 10 |
| §10.14, Theorem 10.11 | trimmed bootstrap variance, `B → ∞` | `theorem_10_11` |
| §10.14, Theorem 10.12 | trimmed bootstrap variance consistent | not formalised (needs a Bernstein bound for bootstrap means; the printed proof has a gap: corrections, item 21) |
| §10.15, Table 10.3 | untrimmed standard errors unreliable | not formalised (empirical) |

## §§10.16–10.19 Percentile, BC, BCa, percentile-t intervals (pp. 277–285) — `Intervals`, `Quantiles`, `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.8), (10.20), p. 278 | bootstrap quantiles; quantile equivariance; `q*_α →p q_α` | `bootQuantile`, `qt_quantile_spec`, `qt_quantile_affine`, `qt_concentration` (corrections, item 20) |
| Theorem 10.13, (10.18)–(10.19), p. 278 | percentile interval asymptotically valid | `theorem_10_13` (`qt_two_sided`, `qt_cdf_neg`, `qt_continuous_cdf`, `qt_exists_cdf_eq`, `qt_tendsto_lt`, `qt_cdf_of_tendstoInDistribution`); corrections, items 11, 20 |
| p. 279 | exact coverage under a symmetric pivotal transformation model | `int_percentile_exact` (`int_coverage_eq`, `int_Icc_eq`, `int_mem_iff`) |
| (10.21)–(10.25), p. 280 | BC model, `p*`, `z₀`, `x(α)`, `C^bc` | `int_bc_quantile` (the `x(α)` quantile and its uniqueness; corrections, item 9) |
| (10.26)–(10.27), p. 280 | `P*[θ̂* ≤ θ̂] = Φ(z₀)` | `int_bc_z0` |
| p. 281 | BC interval exact | `int_bc_exact` (`int_gauss_Icc`) |
| p. 281 | BC transformation-respecting | `exercise_10_12` with `ex_quantile_strictMono` |
| (10.28)–(10.29), pp. 281–283 | BCa model, `x(α)`, exact coverage, condition `a(z_α + z₀) < 1` | `bcaLevel`, `int_bca_quantile`, `int_bca_mem_iff`, `int_bca_exact`; `int_bca_printed_false`, `int_bca_printed_false_instance` (corrections, item 1) |
| p. 281 | jackknife acceleration `â` | definition only; not formalised (its justification is cited to Shao and Tu) |
| §10.19, (10.30)–(10.31), Theorem 10.14 | percentile-t interval asymptotically valid | `theorem_10_14` (corrections, item 20) |
| p. 284 | "percentile-t not translation preserving" | false: `exercise_10_13` (corrections, item 5) |

## §§10.20–10.24 Refinements and tests (pp. 285–291) — `Quantiles`

| Source | Claim | Lean |
| --- | --- | --- |
| §10.20, Theorem 10.15, Definition 10.3 | percentile-t refinement | deferred (proposal decision 6: Edgeworth expansions) |
| Theorem 10.16, p. 287 | `q*_{1−α} →p q_{1−α}`; bootstrap t-test has asymptotic size `α` | `theorem_10_16_quantile` (needs a unique quantile; corrections, item 20); `theorem_10_16` (`qt_one_sided_gt`, `qt_nullSingleton_abs`) |
| Theorem 10.17, p. 288 | bootstrap test refinement | deferred (proposal decision 6); corrections, items 3–4 |
| §10.22 | Wald-type bootstrap tests | not formalised (procedure; refinement claim deferred; corrections, item 3) |
| §10.23 | criterion-based bootstrap tests, `F*` | not formalised (procedure) |
| §10.24 | parametric bootstrap | not formalised (procedure) |

## §§10.25–10.27 Replications, seeds, bootstrap regression (pp. 291–294) — `Moments`, `Regression`, `PairsBootstrap`

| Source | Claim | Lean |
| --- | --- | --- |
| §10.25, p. 292 | `var(p*) = p(1 − p)/B ≤ 1/(4B)`; `B = 10,000` gives s.e. `≤ 0.005` | `mom_pstar_var`, `mom_pstar_se_10000` |
| §10.26 | seeds | not formalised (software advice) |
| (10.32), p. 293 | `β̂*`; bootstrap projection coefficient `= β̂` | `bootOls`, `bootSxx`, `bootSxy`; `eq_10_32` |
| (10.33), p. 293 | `Y*ᵢ = X*ᵢ'β̂ + e*ᵢ`, `E*[X*e*] = 0` | `reg_normal_equations`, `pb_smean_score`, `olsScore` |
| p. 293 | `P[all draws equal] = n^{−(n−1)}`; dummy example `(17/20)²⁰ ≈ 4%` | `mom_prob_all_same`, `mom_prob_all_in`, `mom_dummy_example` |
| (10.34), p. 293 | trimmed `β̂*` | `trimmedBootCoef`, `reg_trimmedBootCoef_cases` |

## §10.28 Bootstrap regression asymptotics (pp. 294–295) — `PairsBootstrap`, `PairsInference`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 294 | `√n(β̂* − β̂) = Q̂*⁻¹n^{−1/2} Σ X*ᵢe*ᵢ` | `pb_identity` |
| p. 294 | `Q̂* →p* Q` (bootstrap WLLN) | `pb_sxx_plim` (`pb_wlln_core`, `pb_var_le`) |
| p. 294 | `n^{−1/2} Σ X*ᵢe*ᵢ →d* N(0, Ω)` | `clt_core` via `pb_scov_score`, `pb_norm_score_le` |
| Theorem 10.18, p. 294 | `√n(β̂* − β̂) →d* N(0, V_β)` | `theorem_10_18` (`pb_core`, `pb_core_of_limits`, `pb_controls`, `pb_measurable`; corrections, item 2) |
| Theorem 10.18, second statement | `√n(θ̂* − θ̂) →d* N(0, V_θ)` under Assumption 7.3 | `theorem_10_18_theta` (`dm_root_n_remainder`, `pbi_isOpOne`, `pbi_measurable_bootOls`) |
| Theorem 10.18, third statement | `T* →d* N(0, 1)` under Assumption 7.4 | `theorem_10_18_t` (any `V̂*_β →p* V_β`; `pbi_prob_sub`, `pbi_prob_mul`), `theorem_10_18_t_hc0` (with the sample HC0 estimator); corrections, item 18 |
| p. 295 | trimmed variance; Theorem 10.19 | not formalised (rests on Theorem 10.12; corrections, item 21) |

## §§10.29–10.30 Wild and cluster bootstrap (pp. 295–298) — `Regression`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 296 | `E*[e*ᵢ | X] = 0`, `E*[e*ᵢ² | X] = êᵢ²` | `reg_wild_moments` |
| p. 296 | `E*[(β̂* − β̂)(β̂* − β̂)'] = (X'X)⁻¹(Σ XᵢXᵢ'êᵢ²)(X'X)⁻¹` | `reg_wild_variance` (`reg_olsCoef_add`, `reg_mulVec_transpose_sum`, `reg_covHC0_apply`) |
| p. 296 | Rademacher: `Eξ = 0`, `Eξ² = 1`, `Eξ⁴ = 1` | `reg_rademacher_moments` |
| p. 296 | Mammen: `Eξ = 0`, `Eξ² = 1`, `Eξ³ = 1` | `mammen`, `reg_mammen_integral`, `reg_mammen_moments` |
| pp. 296–297 | refinement claims; restricted wild bootstrap | not formalised (unproved claims; procedure) |
| §10.30 | pairs-cluster and wild-cluster bootstrap; Table 10.4 | not formalised (procedure; empirical; corrections, item 11) |

## §10.31 Technical proofs (pp. 298–301) — `Consistency`, `CLT`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 10.20, p. 298 | Marcinkiewicz WLLN | `theorem_10_20` (`cons_integral_abs_le`) |
| proof of Theorem 10.1 | | `theorem_10_1` |
| proof of Theorem 10.2 | Markov, (10.12)–(10.13), Theorem 10.20 | `theorem_10_2` (`cons_boot_mse`, `cons_tendstoInMeasure_of_le`) |
| proof of Theorem 10.4 | multivariate Lindeberg conditional on `Fₙ` | `clt_core`, `theorem_10_4` |
| proofs of Theorems 10.10, 10.12 | Rosenthal, Bernstein | not formalised (theorems not formalised; corrections, items 10, 21) |

## §10.32 Exercises (pp. 301–305) — `Exercises`, `ExercisesB`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 10.1 | jackknife variance of `μ̂ᵣ` | `exercise_10_1` |
| Exercise 10.2 | `V̂^jack_{a+Cβ̂} = CV̂^jack_β C'` | `exercise_10_2` (`ex_vecMulVec_mulVec`) |
| Exercise 10.3 | jackknife of a two-step estimator | not formalised (description of a procedure) |
| Exercise 10.4 | `V̂^boot_{a+Cβ̂} = CV̂^boot_β C'` | `exercise_10_4` |
| Exercise 10.5 | percentile interval for `a + cβ` | `exercise_10_5`; `c < 0`: `exercise_10_5_printed_false` (corrections, item 6) |
| Exercise 10.6 | studentised-with-fixed-`s` interval is the percentile interval | `exercise_10_6` |
| Exercises 10.7–10.9 | prove Theorems 10.6–10.8 | `theorem_10_6`, `theorem_10_7`, `theorem_10_8` |
| Exercise 10.10 | (a)–(b) bias of `1/Ȳ`; (c) percentile interval | (a)–(b): `exercise_10_10` (`exb_tangent`; corrections, item 22); (c) not formalised (discursive) |
| Exercise 10.11 | residual-pair bootstrap = pairs bootstrap | `exercise_10_11` |
| Exercise 10.12 | `p*` and `z₀` invariant under increasing `g` | `exercise_10_12` |
| Exercise 10.13 | percentile-t interval for `a + cβ` | `exercise_10_13` (corrections, items 5–6) |
| Exercise 10.14 | bootstrap t centred at 0 is wrong | not formalised (discursive; the correct centring is `T* = (θ̂* − θ̂)/s(θ̂*)`) |
| Exercise 10.15 | intervals from given numbers | not formalised (numerical reading; corrections, item 11) |
| Exercise 10.16 | parametric bootstrap in the normal regression | (a) by construction; (b) `exercise_10_16_b`, `exb_bootCoef`; (c) `T* ~ t_{n−k}` not formalised (Chapter 5's normal regression theory is not a dependency) |
| Exercises 10.17–10.21, 10.23, 10.24 | describe estimators, intervals and tests | not formalised (procedures; validity reduces to Theorems 10.13, 10.14, 10.16) |
| Exercise 10.22 | the student's centring error | not formalised (discursive) |
| Exercise 10.25 | heteroskedasticity does not invalidate the pairs bootstrap | `theorem_10_18` (Assumption 7.2 allows heteroskedasticity) |
| Exercise 10.26 | RESET bootstrap must impose the null | not formalised (discursive) |
| Exercise 10.27 | BC under `E[Xe] ≠ 0` | the bootstrap universe coefficient is `β̂` (`eq_10_32`), consistent for the projection coefficient (Chapter 7 `eq_7_2`), not for `β`; not formalised further (discursive) |
| Exercises 10.28–10.31 | empirical | not formalised (empirical) |

Deferred under proposal decision 6: Theorems 10.15 and 10.17 and Definition 10.3 (asymptotic
refinements via Edgeworth and Cornish–Fisher expansions).
