# Source map: Hansen Chapter 18, Difference in Differences

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 18,
pp. 654–669, with Exercises 18.1–18.8. Lean names are relative to
`Hansen.DifferenceInDifferences`; modules are in `HANDifferenceInDifferences/`. Departures and
printed errors are in [corrections](corrections.md).

Reused from dependencies: Hansen Chapter 2 (`Hansen.ConditionalExpectation`): `cef`,
`theorem_2_1`, `theorem_2_3`, **`theorem_2_12`**, `ciaRegression`, `aceX`; Hansen Chapter 3
(`Hansen.LeastSquaresAlgebra`): `theorem_3_5` (Frisch–Waugh–Lovell); Hansen Chapter 4
(`Hansen.LeastSquaresRegression`): **`eq_4_53`** (Moulton), `eq_4_52`, `eq_4_54`, `clRows`,
`clVec`, `sparse_dummy` (cited); Hansen Chapter 17 (`Hansen.PanelData`): `tivTW`, `tiv_TW_add`,
**`eq_17_65`**, `fiv_within` (cited); Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS`): `olsCoef`,
`olsResid`, `ssr`, `eq_1_2_1`, `eq_1_2_3`, `alg_normal_eq_unique'`, `alg_gram_det_ne_zero_iff`,
`alg_mulVec_eq_zero`; F1 (`Econometrics.MatrixAlgebra`): `annMat`. Mathlib supplies conditional
independence (`CondIndepFun`, `condIndepFun_of_measurable_right`), conditional expectation and
matrix rank. The declared dependency `LSLinearProjections` is not used: the pooled projection of
Theorem 18.1 is the solution of its normal equations (`idnProjCoef`, `idn_projCoef_unique`).

## §§18.1–18.2 Introduction, minimum wage in New Jersey (pp. 654–657) — `Basics`, `TwoWay`

| Source | Claim | Lean |
| --- | --- | --- |
| §18.1 | three conditions for a causal interpretation | narrative; made precise in Theorem 18.1 (below) |
| Table 18.1, p. 654 | cell means; differences 0.47, −2.28, 2.75; column 2.95, 0.20 | arithmetic `bsc_table_18_1` (sign of the "Difference" column: corrections, item 6); data not formalised |
| p. 655 | difference estimator; DiD compares with a control | narrative |
| (18.1), p. 655 | saturated regression on `(1, State, Time, D = State·Time)` | `bscRow`, `bsc_design_det`, `eq_18_1` |
| table, p. 656 | cell means `β₀ + β₁ + β₂ + θ` etc.; `β₁`, `β₂`, `θ` as differences | `bsc_table_656` |
| p. 655 (saturated regressions in general) | OLS reproduces the cell means | `bscCellMean`, `bsc_ols_of_cellMeans` |
| (18.2), p. 656 | estimates 23.4, −2.9, −2.3, 2.75 from Table 18.1 | `eq_18_1` with `bsc_table_18_1` (standard errors: empirical, not formalised) |
| p. 656 | (18.1) is a two-way FE regression with state and time effects | `two_ols_isLS` (OLS of (18.1) is a least-squares fit with state and time dummies) |
| p. 656 | restaurant FE instead of state FE leave `θ̂` unchanged; (18.3) | `eq_18_3`, `two_eq_18_1_eq_18_3`; instance `two_eq_18_3_instance` |
| (18.4), p. 656 | one-way FE with time dummies, identical estimates | `eq_18_3` (individual and time dummies are (18.3)–(18.4)) |
| p. 656 | DiD as the double difference of sample means | `eq_18_1` |
| (18.5) and the `hoursopen` regression, p. 657 | controls | model (18.5) in `theorem_18_1`; estimates empirical, not formalised |
| — | least squares with collinear dummies | `twoResid`, `twoSSR`, `twoIsLS`, `twoNormal`, `two_foc`, `two_isLS_iff`, `two_sum_fiber`, `two_theta_eq`, `two_resid_unique` (corrections, item 7) |

## §18.3 Identification (pp. 657–658) — `Identification`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 657 | potential outcomes `Y = h(D, X, e)` (§2.30) | `Hansen.ConditionalExpectation.aceX`, `ciaRegression`; structural `h` in `theorem_18_1` |
| p. 657 | `Z̈ᵢₜ = (D̈ᵢₜ, Ẍᵢₜ')'`, two-way within transformation (17.65) | `didW` (population form), `idnWt`, `idn_dev_eq`, `idn_sum_wt`, `idn_didW_eq`, `idn_int_comb`, `idn_memLp`, `idnZ`, `idn_Z_memLp` |
| Theorem 18.1, Condition 2 | `E[Z̈ᵢₜZ̈ᵢₜ'] > 0` | `idnQt`, `idnQ`, `idn_Q_posDef` |
| **Theorem 18.1** | `θ` equals the ACE conditional on `X` | false as printed: `theorem_18_1_printed_false`; corrected `theorem_18_1`; instance `idn_theorem_18_1_instance` (corrections, item 1) |
| p. 657 | `Ÿᵢₜ = θD̈ᵢₜ + Ẍᵢₜ'β + ε̈ᵢₜ` | `idn_model_within` |
| p. 658 | under Condition 2 the projection coefficients are unique | `idnC`, `idnProjCoef`, `idnGamma`, `idn_projCoef_unique` |
| p. 658 | they equal the regression coefficients | `idn_C_decomp`, `idn_cov_zero`, `theorem_18_1` (needs strict mean independence) |
| p. 658 | Theorem 2.12 gives `θ` = ACE | `theorem_18_1` (via `Hansen.ConditionalExpectation.theorem_2_12`) |
| p. 658 | conditional on `Ẍ`, `D̈` and `ε̈` independent | not needed for the corrected proof; not formalised |
| pp. 658 | exogeneity discussion, Card–Krueger's argument | narrative; not formalised |
| p. 658 | the 2 × 2 saturated model is a CEF, hence correctly specified | `eq_18_1` (the four cells are fitted exactly) |
| counterexample data | three-point design | `idnCxP`, `idnCxW`, `idnCxD`, `idnCxX`, `idnCxE`, `idnCxY`, `idn_cx_int`, `idn_cx_DW`, `idn_cx_XW`, `idn_cx_EW`, `idn_cx_Qt` |

## §18.4 Multiple units (pp. 658–659) — `MultipleUnits`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 659 | the basic model imposes common time and treatment effects | narrative |
| p. 659 | homogeneous treatment effect test with `N₂ − 1` interactions | `mltComb`, `mlt_comb_eval`, `mlt_treated_dependent`, `mlt_treated_independent`, `mlt_card_erase` |
| p. 659 | equal control effects test with `N₁ − 1` interactions | `mlt_control_dependent`, `mlt_control_independent`, `mlt_card_erase` |
| Table 18.2, p. 659, p-values 0.60, 0.23 | regional means and tests | empirical; not formalised |

## §§18.5, 18.7, 18.8 Applications (pp. 660–661, 662–665)

| Source | Claim | Lean |
| --- | --- | --- |
| §18.5, Tables 18.3–18.4 | DiTella–Schargrodsky | empirical; not formalised (the fixed-effects regression reproducing the table DiD in a balanced panel is `eq_18_3`) |
| §18.7, (18.7)–(18.8), Figure 18.1 | blue laws | empirical; not formalised |
| §18.8 | Donohue–Levitt, Foote–Goetz | empirical; not formalised ("Gootz": corrections, item 10) |

## §18.6 Trend specification (pp. 661–662) — `Trends`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 662 | two-way model: `NT` observations, `N + T` coefficients, overidentified unless `N = T = 2` | `trd_overidentified` |
| p. 662 | interactions of a trend with controls `Zᵢ'δt` | a special case of the nuisance span; not formalised separately |
| (18.6), p. 662 | unit-specific trends | `trdFit` |
| p. 662 | "`2N + T` coefficients, identified as long as `T ≥ 4`" | imprecise: `trd_kernel`, `trd_theta_identified`, `trd_T2_not_identified`, `trd_identified`, `trd_T3_instance`, `trd_T4_instance`, `trd_affine_not_identified`, `trd_count_two` (corrections, item 4) |
| p. 662 | dummy-variable estimation; one-way FE with `S_t`, `d_it` | `trdX₁` (the dummy and trend design) |
| p. 662 | residual regression, generalised within transformation | `trd_within_fwl` (Hansen's `theorem_3_5`); instance `trd_within_fwl_instance` |
| p. 662 | exclusion tests of `vₜ` and of trend interactions | standard Wald tests (Chapter 9); not formalised |
| p. 662 | unit trends cannot be tested when clustering by unit: covariance singular | `inf_cluster_singular` (a unit trend is nonzero in one cluster only) |
| p. 662 | unbalanced panels | narrative |

## §18.9 Inference (pp. 665–666) — `Inference`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 665 | Moulton factor `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` (recalling (4.53)) | with cluster-constant regressors `inf_moulton` (Hansen's `eq_4_53`); as printed false: `inf_moulton_printed_false` (corrections, item 2) |
| p. 665 | the inflation factor can be large | narrative |
| p. 666 | clustered variance built from `G` groups; not full rank with more coefficients than groups | `infOmega`, `inf_omega_eq`, `inf_rank_le`, `inf_det_eq_zero_of_card_lt` |
| p. 666 | Bertrand–Duflo–Mullainathan simulations | empirical; not formalised |
| p. 666 | two clusters are too few | narrative |
| p. 666 | single treated unit: cluster covariance singular, sub-group s.e. algebraically zero | `inf_score_zero`, `inf_cluster_singular`, `inf_single_cluster` (cf. §4.16, `Hansen.LeastSquaresRegression.sparse_dummy`) |
| p. 666 | the treatment s.e. is "highly biased towards zero" | not formalised (distributional claim; corrections, item 9) |

## §18.10 Exercises (pp. 666–669) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 18.1(a) | orthogonality in balanced samples | `exercise_18_1_a` (`two_orth_individual`, `twoTreat`, `twoDt`, `twoAlpha`, `twoGamma`, `two_Dt_span`, `two_Dt_indiv`, `two_Dt_time`, `two_fiber_fst`, `two_fiber_snd`, `two_fiber_state`); literal reading false: `two_orth_individual_printed_false` (corrections, item 3) |
| Exercise 18.1(b) | unbalanced samples: no | `exercise_18_1_b`, `two_unbalanced` (`twoUbInd`, `twoUbSt`, `twoUbTm`, `twoUbD`, `twoUbY`, `twoUbR`) |
| Exercise 18.1(c) | identical `θ̂` in the two regressions | `exercise_18_1_c` (`two_eq_18_1_eq_18_3`, `eq_18_3`) |
| Exercise 18.2(a) | `θ̂ = Ȳ_NJ,1 − Ȳ_NJ,0` | `exercise_18_2_a` (`exCell`, `exRow`, `ex_design_det`, `ex_cellMean_nj`) |
| Exercise 18.2(b) | depends only on the treated subsample | `exercise_18_2_b` |
| Exercise 18.2(c) | not a DiD | `exercise_18_2_c` |
| Exercise 18.2(d) | appropriate under no time effect | `exercise_18_2_d`, `ex_cellMean_add` (corrections, item 8) |
| Exercise 18.3 | FE-IV: two-way within transformation, then IV | `exercise_18_3` (`ex_tw_row`, `ex_tw_col`, `ex_tw_orth`; `Hansen.PanelData.eq_17_65`; §17.28 `Hansen.PanelData.fiv_within`) |
| Exercise 18.4 | `N₂ − 1` and `N₁ − 1` interactions | `exercise_18_4_treated`, `exercise_18_4_control` |
| Exercise 18.5(a) | `−0.19` | `exercise_18_5_a` |
| Exercise 18.5(b)–(c) | `β̂ = −0.19`, `γ̂ = −1.19` | `exercise_18_5_bc` (overlapping periods: corrections, item 5) |
| Exercises 18.6–18.8 | CK1994, DS2004, BMN2016 | empirical; not formalised |

## Non-vacuity

| Hypotheses | Instance |
| --- | --- |
| `theorem_18_1` | `idn_theorem_18_1_instance` |
| `eq_18_3` (least-squares fits exist, `ΣD̃² ≠ 0`) | `two_eq_18_3_instance` |
| `two_eq_18_1_eq_18_3`, `eq_18_1` (nonempty cells) | `two_eq_18_3_instance`; `exercise_18_5_bc` |
| `mlt_treated_independent`, `mlt_control_independent` | hypotheses are nonemptiness of regions; satisfied by any panel with a treated and a control region |
| `trd_within_fwl` | `trd_within_fwl_instance` |
| `inf_single_cluster` | hypotheses are a treated cluster and one other observation |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
