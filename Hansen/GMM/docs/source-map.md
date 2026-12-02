# Source map: Hansen Chapter 13

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 13,
Generalized Method of Moments, pp. 414–443, with Exercises 13.1–13.28. Lean names are relative to
`Hansen.GMM`; modules are in `HANGMM/`. Departures and printed errors are in
[corrections](corrections.md).

Notation bridge (as in Hansen Chapter 12): Hayashi's single-equation GMM project
(`Hayashi.SingleEquationGMM`) writes the instruments `x` and the regressors `z`; Hansen writes the
instruments `Z` (`ℓ`) and the regressors `X` (`k`). Hansen's `Q = E[ZX'] = sigmaXZ P Z X`,
`Ω = E[ZZ'e²] = smatG P y X Z β`, `V_β = sandwich Q W Ω`, and the GMM estimator with weight `Ŵ` is
`gmmEst y X Z Ŵ` (sample-moment form of (13.6)). Assumption 12.2 is Hansen Chapter 12's
`Assumption122`; the bridges to Hayashi's ergodic stationary assumptions are Chapter 12's
`asy_gmmAssumptions`, `asy_assumption35`, `asy_assumption36` (proposal decision 1).

Reused from dependencies (proved once, cited here). Hayashi Chapter 3: `gmmCoef`, `gmmEst`,
`gmmJ`, `jStat`, `sandwich`, `sHatG`, `rCoef`, `lrStat`, `lrGMM`, `jHansen`, `cStat`, `bMat`,
`xTrans`, `tsls`, `eq_3_4_2`, `eq_3_4_4`, `eq_3_4_8`, `eq_3_4_9`, `galg_*`, `gasy_*`, `prop_3_1_a`,
`prop_3_1_b`, `prop_3_1_c`, `prop_3_4`, `eq_3_5_11`, `eq_3_5_14`, `gEff_sandwich_inv`,
`gEff_exists_C`, `footnote_11_suff`, `footnote_11_nec`, `prop_3_6`, `prop_3_7`, `prop_3_8_a_linear`,
`prop_3_8_c`, `prop_3_9_a_efficient`, `exercise_3_8_a`, `eq_3_6_1`, `review_3_4_5`,
`review_3_6_4`, `eq_3_7_3`, `tsls_ols`, `homo3_gmmCoef_smul`, `tsls_gmmCoef_scale`,
`gtest_wald_nl`, `gtest_sandwich_posDef`, `ginst*`. Hayashi Chapter 7: `ngmm_orth_of_condMean`.
Hansen Chapter 8 (`Hansen.RestrictedEstimation`, reached through Chapter 9): `mdE`, `mdCoef`, `mdV`,
`emdV`, `Assumption81`, `Assumption82`, `Assumption83`, `md_asymptotic`, `asy_mdE_sqrt`,
`eq_8_25`, `eq_8_35`, `exercise_8_14`, `md_RWR_posDef`, `theorem_8_10`, `instDr`. Hansen Chapter 9:
`ttest_chiSq_tail`, `ttest_chiSq_cv`, `ttest_inv_smul`. Hansen Chapter 10: `bootMeasure`,
`bootIdx`, `smean`, `bmean`, `eq_10_10`, `eq_10_12`. Hansen Chapter 12: `Assumption121`,
`Assumption122`, `asy_meas`, `asy_homoskedastic`, `theorem_12_1`, `theorem_12_2`, `ivData`,
`tslsData`, `est_tsls_gmm`, `est_tsls_just`, `inst_assumption122_over`, `inst_assumption122_just`,
`inst_homoskedastic_over`. F1: `loewner_rank_eq_card_iff_injective`, `IsMoorePenrose`,
`mp_vecMulVec`. F3: `chiSq`, `chisq_isProbabilityMeasure`. F4: `PlimMat`, `mulVecE`,
`cmt_plimMat_inv`, `cmt_plimMat_mul`, `cmt_plim_mul`. F6: `prop_7_7`, `prop_7_7_exists`,
`prop_13_1`, `gmmObjective`, `IsExtremumEstimator` and the coin instance (`instP`, `gmmCoin`, …).

## §§13.2–13.4 Moment equation models, method of moments, overidentification — `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.1), p. 414 | moment equation model; `gᵢ(β) = Zᵢ(Yᵢ − Xᵢ'β)` | `mme_sum_eq_matrix` |
| p. 414 | identification needs `ℓ ≥ k` | `mme_underidentified`; order condition Hayashi `eq_3_3_5` |
| (13.2)–(13.3), p. 415 | MME solves `ḡₙ = 0` | each example below (iff statements) |
| p. 415 | mean; mean and variance | `mme_mean`, `mme_mean_var` |
| p. 415 | OLS; OLS and variance | `mme_ols`, `mme_ols_var` (core `mme_solve`, `mme_linear`) |
| p. 415 | multivariate LS, vector form (11.4) and matrix form (11.6) | `mme_mvls_vec` (`mme_weighted`), `mme_mvls_mat` (`mme_solve_mat`) |
| p. 415 | SUR | `mme_sur` |
| p. 415 | IV | `mme_iv` |
| p. 416 | generated regressors | `mme_generated` |
| (13.4), p. 416 | `ḡₙ(β) = n⁻¹(Z'Y − Z'Xβ)` | `eq_13_4` |
| p. 416 | overidentified: in general no `β` sets `ḡₙ = 0` | `mme_overid_no_root` |
| p. 416 | `J(β) = nḡₙ'Wḡₙ ≥ 0`; `W = I` gives `n‖ḡₙ‖²` | `gmmCrit`, `mme_gmmCrit_nonneg`, `mme_gmmCrit_one` |
| Definition 13.1, p. 416 | `β̂_gmm = argmin J` | `IsGMMEst` |
| p. 417 | just identified: MME has `J = 0`, is GMM, and GMM = MME for any `W > 0` | `mme_gmm_of_mme`, `mme_gmm_iff_mme` |
| p. 417 | Hansen (1982), history | not formalised (narrative) |

## §§13.5–13.6 Linear moment models and the GMM estimator — `Linear`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.5), p. 417 | linear IV moments | `jLin` |
| p. 417 | `J(β)` in data form (factor `n` misprinted) | `glin_jLin_eq` (corrections 2), `glin_jLin_jStat` |
| p. 416 | weighted LS of `μ = Z'Y` on `G = Z'X`; `W = I` is LS | `glin_identity_weight` |
| p. 417 | first-order conditions | `theorem_13_1` (third part) |
| Theorem 13.1, (13.6), p. 417 | `β̂_gmm = (X'ZWZ'X)⁻¹X'ZWZ'Y`, unique minimiser | `gmmData`, `theorem_13_1`, `glin_gmmData_eq`, `glin_Q_eq` |
| p. 418 | scale invariance in `W`; moment-form scaling | `glin_scale`, `glin_moment_form`, `glin_tsls_scale` |
| p. 418 | just identified: `β̂_gmm = β̂_iv` | `glin_just` |
| Theorem 13.2, p. 418 | `W = (Z'Z)⁻¹` gives 2SLS; `k = ℓ` gives IV | `theorem_13_2` |

## §§13.7, 13.12, 13.14 Distribution, covariance estimation, Wald test — `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 418 | `(n⁻¹X'Z)W(n⁻¹Z'X) →p Q'WQ`, CLT for `n^{−1/2}Z'e` | inside `theorem_13_3` (Hayashi `prop_3_1_b`) |
| Theorem 13.3, (13.7), p. 418 | `√n(β̂ − β) →d N(0, V_β)` | `theorem_13_3`, `eq_13_7`, `gdist_fixed_weight`, `gdist_vbeta_posDef` (`gdist_QWQ_posDef`, `gdist_transpose_eq`) |
| p. 418 | random weight `Ŵ →p W > 0` | `theorem_13_3` (hypothesis form) |
| (13.10), p. 422 | `V̂_β` consistent | `eq_13_10` |
| p. 422 | standard errors | definitions (square roots of `n⁻¹V̂_β`); not restated |
| p. 423 | `θ = r(β)`, delta method, `V̂_θ` | inside `theorem_13_8` (Hayashi `gtest_wald_nl`) |
| Theorem 13.8, p. 423 | `W →d χ²_q`, asymptotic size `α` | `theorem_13_8` |
| pp. 421–423 | Stata commands | not formalised (software) |

## §§13.8–13.9 Efficient GMM and 2SLS — `Efficiency`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 419 | `V_β(Ω⁻¹) = (Q'Ω⁻¹Q)⁻¹` | `geff_sandwich_inv` |
| Theorem 13.4, p. 419 | efficient weight limit | `theorem_13_4` |
| Theorem 13.5, p. 419 | `V(W) − V(Ω⁻¹) ≥ 0` | `theorem_13_5`, `geff_theorem_13_5_assumption` |
| Theorem 13.5, p. 419 | "`≥` can be replaced with `>` if `W ≠ Ω⁻¹`" | false: `theorem_13_5_printed_false`, `theorem_13_5_printed_false_just` (`geffQ`, `geff_geffQ_rank`, `geff_sandwich_smul`, `geff_just`); corrected `theorem_13_5_eq_iff`, `theorem_13_5_corrected` (corrections 1) |
| pp. 419–420 | Chamberlain (1987) semiparametric bound | not formalised (cited without proof) |
| Theorem 13.6, p. 420 | 2SLS efficient under homoskedasticity | `theorem_13_6` |

## §§13.10–13.13 Weight matrix estimation, iterated GMM, covariance, clustering — `Weight`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.8), p. 420 | uncentred `Ω̂` | Hayashi `sHatG` |
| (13.9), p. 420 | centred `Ω̂*` and `Ω̂* = Ω̂ − ḡḡ'` | `omegaCen`, `gwt_omegaCen_eq` (`gwt_centred_core`, `gwt_gn_apply`) |
| p. 420 | under correct specification both consistent; `ḡₙ(β̃) →p 0` | `gwt_omega_plim`, `gwt_gn_plim`, `gwt_gn_sub` |
| p. 421 | just identified: `ḡₙ = 0`, the two coincide | `gwt_just_identified` |
| Theorem 13.7, p. 421 | two-step efficient GMM | `theorem_13_7`, `gwt_two_step_tsls` (`gwt_measurable_gn`, `gwt_measurable_omegaCen`) |
| §13.11 | iterated GMM; Hansen–Lee (2021) invariance | not formalised (algorithm; cited result) |
| (13.11), p. 422 | `(Q̂'Ω̂⁻¹Q̂)⁻¹ →p (Q'Ω⁻¹Q)⁻¹` | `eq_13_11` |
| p. 422 | centred vs uncentred standard errors | not formalised (discussion) |
| §13.13, p. 422 | `β̂ − β = (X'ZWZ'X)⁻¹X'ZWΣ_g Z_g'e_g` | `gwt_cluster_error`, `gwt_cluster_sum` (`clusterPart`) |
| (13.12)–(13.14) | cluster-robust `V̂_β`, `Ŝ` | `clusterS`, `gwt_clusterS_posSemidef` |
| (13.15), p. 423 | cluster-robust GMM and its covariance `(X'ZŜ⁻¹Z'X)⁻¹` | `gwt_cluster_efficient` |

## §§13.15–13.18 Restricted GMM, constrained and multivariate regression — `Restricted`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.16), p. 424 | constrained estimator | `mdE β̂ Ĥ R c`; `grest_rCoef_eq`, `exercise_13_6` |
| (13.17), p. 424 | linear map of `√n(β̂ − β)` | `eq_13_17` |
| Theorem 13.9, (13.18), p. 424 | `→d N(0, V_cgmm)` | `theorem_13_9`, `eq_13_18`, `grest_assumption82` |
| (13.19), p. 424 | efficient weight: EMD formula | `eq_13_19` |
| Theorem 13.10, (13.20), p. 425 | efficient constrained limit | `theorem_13_10` (`grest_inv_inv`) |
| (13.21)–(13.22), p. 425 | consistent covariance estimator | `eq_13_21` |
| p. 425 | constrained iterated GMM | not formalised (algorithm; limit as Theorem 13.10) |
| (13.23), Theorem 13.11, pp. 425–426 | nonlinear restrictions | `theorem_13_11`, `theorem_13_11_efficient` (`grest_tendsto_of_eqOn`, `grest_gmmJ_eq`) |
| §13.17, p. 426 | GMM = OLS, efficient cgmm = EMD | `grest_constrained_regression` |
| (13.24)–(13.25), p. 426 | multivariate regression: GMM = LS for every `W` | `grest_mvreg_ols` |
| (13.26), p. 427 | restricted GMM; one-step `W = (X'X)⁻¹` is CLS | `grest_mvreg_one_step`, `exercise_13_6`; reference slip (corrections 3) |
| p. 427 | two-step restricted estimator | `theorem_13_10` with stacked regressors |

## §§13.19–13.24 Distance, CU-GMM, overidentification, subset and endogeneity tests — `Tests`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 427–428 | distance statistic `D` | `distStat` |
| Theorem 13.12, p. 428; §13.28 (13.25)–(13.28) | `D →d χ²_q`, size `α` | `theorem_13_12` (linear `r`, same `Ω̂`; corrections, departure 4) |
| Theorem 13.13, p. 428 | `D ≥ 0`; `D = W` for linear `r` | `theorem_13_13`, `gtst_dist_nonneg` |
| p. 429 | `D` invariant to the formulation of `r`; Hansen (2006) | not formalised (discussion) |
| §13.20, p. 429 | CU-GMM criterion | `cuJ`; comparison remarks not formalised |
| (13.27)? / Theorem 13.14, p. 429 | `J →d χ²_{ℓ−k}`, size `α` | `theorem_13_14` |
| Theorem 13.15, p. 430; §13.28 | `C →d χ²_{ℓ_b}` | `theorem_13_15` |
| p. 430 | `ℓ_a = k`: `J̃ = 0`, `C = Ĵ` | `gtst_C_just` |
| p. 430 | `C < 0` can arise | not formalised (existence remark without an example); `C ≥ 0` with a common `Ω̂` is Hayashi `exercise_3_7_d` |
| Theorem 13.16, p. 431 | endogeneity test | `theorem_13_16` (`selA`, `gtst_selA_rank`); rank condition corrected: `gtst_endog_rank_printed` (corrections, departure 5) |
| Theorem 13.17, p. 431 | subset endogeneity test | `theorem_13_17` |
| footnote 2, p. 431 | homoskedastic weight gives LS | `exercise_13_11` |

## §§13.25–13.27 Nonlinear GMM, bootstrap, conditional moments — `Nonlinear`

| Source | Claim | Lean |
| --- | --- | --- |
| §13.25, p. 432 | criterion, efficient weight | F6 `hansenJ`, `gmmObjective` |
| Proposition 13.1, p. 432 | consistency and asymptotic normality | `prop_13_1` (conditions supplied, corrections departure 1), `prop_13_1_efficient`; instance `prop_13_1_instance` |
| pp. 432–433 | covariance estimators | not restated (F6 `eq_7_3_34`) |
| §13.26, p. 433 | Hall–Horowitz recentring: bootstrap moment condition at `β̂` | `gnl_boot_recentred`, `gnl_boot_recentred_mean` |
| p. 433 | recentred linear bootstrap estimator minimises `J**` | `gnl_boot_linear` |
| pp. 433–434 | bootstrap `J**` p-value validity | not formalised (bootstrap asymptotics of GMM beyond Hansen Ch 10) |
| §13.27, p. 434 | conditional ⇒ unconditional moments | `gnl_cond_to_uncond` |
| p. 434 | choice of instruments, Donald–Newey | not formalised (discussion) |
| p. 434 | optimal instrument (Chamberlain) | not formalised (cited) |
| p. 435 | linear model: `R = −E[X | Z]`, `A = σ⁻²E[X | Z]` | `gnl_optimal_instrument_linear` |
| p. 435 | regression: efficient GMM = GLS | `gnl_optimal_gls` |

## Non-vacuity — `Instance`

| Bundle | Instance |
| --- | --- |
| Theorems 13.3, 13.4, 13.7 (Assumption 12.2, `ℓ > k`) | `hinst_theorem_13_3` |
| Theorem 13.6 (homoskedasticity) | `hinst_theorem_13_6` |
| Theorem 13.14 | `hinst_theorem_13_14` |
| Theorem 13.15 | `hinst_theorem_13_15` |
| Theorems 13.9, 13.10, 13.12 (Assumption 8.1) | `hinst_restricted` |
| Theorem 13.11 (Assumption 8.3, argmin hypothesis) | `hinst_theorem_13_11` |
| just-identified design | `hinst_just` |
| Proposition 13.1 | `prop_13_1_instance` |

## §13.29 Exercises — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 13.1 | MME of `(β, γ)` | `exercise_13_1` |
| Exercise 13.2 | GMM with `(Z'Z)⁻¹` under homoskedasticity | `exercise_13_2` |
| Exercise 13.3 | `Ŵ →p Ω⁻¹` | `exercise_13_3` |
| Exercise 13.4 | (a) `geff_sandwich_inv`; (b) `exercise_13_4_b`; (c) `exercise_13_4_c`; (d) `exercise_13_4_d` | as listed |
| Exercise 13.5 | Theorem 13.8 | `theorem_13_8` |
| Exercise 13.6 | derive (13.16) | `exercise_13_6` |
| Exercise 13.7 | (13.19) | `eq_13_19` |
| Exercises 13.8–13.9 | Theorems 13.9–13.10 | `theorem_13_9`, `theorem_13_10` |
| Exercise 13.10 | efficient GMM for `m(X, β)` | `exercise_13_10`, `prop_13_1`, `prop_13_1_efficient` |
| Exercise 13.11 | `Z = (X, X²)`: 2SLS = OLS; efficient GMM differs | `exercise_13_11`; Hayashi `review_3_5_5` |
| Exercise 13.12 | (a) `J` = MD criterion; (b) `D = W` | `exercise_13_12_a`; `theorem_13_13` |
| Exercise 13.13 | (a) `exercise_13_13_a`; (b)–(g) | Hayashi `exercise_3_5_a`–`exercise_3_5_d`, `jtest_J_approx`, `jtest_law`; `theorem_13_14` |
| Exercise 13.14 | (a)–(d) `J(β₀) →d χ²_ℓ`, test | `exercise_13_14`; (e) not formalised (discussion of the region's shape) |
| Exercise 13.15 | constrained, known `Ω` | `exercise_13_15` (with `exercise_13_6`) |
| Exercise 13.16 | (b) `exercise_13_16_b`; (c) `exercise_13_16_c`; (a) `gmmData`; (d) | (d) not formalised (open item) |
| Exercise 13.17 | identification and validity | `exercise_13_17`, `exercise_13_17_valid` |
| Exercise 13.18 | efficient GMM with `(X, Q)` | `theorem_13_7` with `Z = (X, Q)`; homoskedastic case `exercise_13_11` |
| Exercise 13.19 | `μ̂ = Ȳ − (σ_YX/σ_X²)X̄` | `exercise_13_19` |
| Exercise 13.20 | efficient restricted GMM | `theorem_13_10`, `eq_13_19` (`c = 0`) |
| Exercise 13.21 | block-diagonal weight: matrix-weighted average | not formalised (open item) |
| Exercise 13.22 | just identified: `J ≡ 0`, `D = J̃ = W` | `exercise_13_22`, `theorem_13_13`; discussion not formalised |
| Exercise 13.23 | efficient `θ` for `β = Qθ` | `exercise_13_23` |
| Exercise 13.24 | `Y = θ + e`, `E[Xe] = 0` | `exercise_13_24` |
| Exercise 13.25 | `n` moments | `exercise_13_25` ((b)–(c)); (a), (d)–(e) not formalised (discussion; (a) is the covariance of i.i.d. errors) |
| Exercise 13.26 | Moore–Penrose weight | `exercise_13_26_b`, `exercise_13_26_c`; (a), (e) discussion |
| Exercises 13.27–13.28 | AJR (2001), Card (1995) | not formalised (empirical) |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
