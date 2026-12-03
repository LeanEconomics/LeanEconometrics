# Source map: Hansen Chapter 17, Panel Data

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 17,
pp. 601–653, with Exercises 17.1–17.18. Lean names are relative to `Hansen.PanelData`; modules
are in `HANPanelData/`. Departures and printed errors are in [corrections](corrections.md).

Conventions. An unbalanced panel has individuals `N` (a finite type) observed in the periods
`τ i` (`Tᵢ = card (τ i)`); the full sample is indexed by `Σ i, τ i` and full-sample
block-diagonal matrices are `Matrix.blockDiagonal'`. "Conditional on `X`" follows Hayashi
Chapter 1 and Hansen Chapter 4 (corrections, item 1): fixed regressors and a random error with
given mean and covariance (`HAYFiniteSampleOLS`: `meanVec`, `varMat`, `ErrorMoments`). Asymptotics
use F4's `RandomSample` across individuals with `T` fixed. Reused from Hayashi Chapter 5
(`Hayashi.PanelData`): `withinQ` (the within operator `Mᵢ`), `firstDiff`, `exercise_5_2_11`,
`exercise_5_2_a_diff`, `fe_Q_gram`, `eq_5_2_1`, `eq_5_1_11`, `feEstT`, `feA`, `feS`,
`feasy_consistent`, `feasy_normal`, `annihD`, `UnbModel`, `prop_5_4_a`, `nickY`,
`exercise_5_4_b`, `exercise_5_4_c_bias`, `nickell_plim_bias`; Hayashi Chapter 1 `fwl`,
`prop_1_1_a/b`, `prop_1_2`, `prop_1_7_a/b/c`, `eq_1_6_5`, `moments_gaussian`; Hayashi Chapter 3
`gasy_plim_M`, `gasy_plim_remainder`, `gasy_MSM`, `gmmCoef`, `sandwich`, `tsls_predetermined`;
Hansen Chapter 12 `tslsData`, `eq_12_29`, `eq_12_32`, `est_fitted_eq`; F1 `loewner_ols_gls`,
`loewner_inv_antitone`; F4 `theorem_6_2`, `theorem_6_3`.

## §§17.1–17.4 Introduction, indexing, notation, pooled regression (pp. 601–604) — `Basics`, `RandomEffects`

| Source | Claim | Lean |
| --- | --- | --- |
| §17.1 | introduction | narrative; not formalised |
| §17.2, Table 17.1 | balanced/unbalanced panels, `n = ΣTᵢ`; data | `pnl_card`; table not formalised (data) |
| §17.3 | stacked `Yᵢ`, `Xᵢ`, `Y`, `X` | `pnlStack`, `pnlStackV`, `pnl_stack_gram`, `pnl_stack_mulVec`, `pnl_stack_gram_blk`, `pnl_blk_inv` |
| (17.1), p. 603 | pooled regression; three forms of `β̂_pool` | `pnl_pool_eq` |
| (17.2), p. 604 | `E[β̂_pool | X] = β` | `eq_17_12` (unbiasedness part; Hayashi `prop_1_1_a`) |
| p. 604 | cluster-robust `V̂_pool`, Stata adjustment | definitions only; not formalised |
| (17.3), Table 17.2 | investment model, estimates | not formalised (empirical) |

## §§17.5–17.7 Error components, random effects, fixed effect model (pp. 604–609) — `RandomEffects`

| Source | Claim | Lean |
| --- | --- | --- |
| (17.4) | `eᵢₜ = uᵢ + εᵢₜ`, `eᵢ = 1ᵢuᵢ + εᵢ` | `rnd_cov` (stacked `e = Du + ε`) |
| Assumption 17.1, (17.5)–(17.10) | random effects | hypotheses of `rnd_cov`, `rnd_errorMoments` (instances `rnd_cov_instance`, `rnd_instance`) |
| p. 606 | `E[eᵢeᵢ' | X] = 1ᵢ1ᵢ'σ_u² + Iσ_ε² = σ_ε²Ωᵢ` | `rnd_cov`, `rnd_errorMoments`, `rnd_omega_posDef`, `rnd_blk_posDef` |
| p. 606 | random effects ⇔ equicorrelation | `rnd_equicorr` (covariance level; corrections, item 3) |
| p. 606 | `β̂_gls`; `E[β̂_gls | X] = β` | `rnd_gls_eq`, `eq_17_11` |
| (17.11) | `V_gls = σ_ε²(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹` | `eq_17_11` (sum over `N`: corrections, item 4) |
| (17.12) | `V_pool` | corrected `eq_17_12`; printed form false: `eq_17_12_printed_false` (corrections, item 5) |
| (17.13) | `V_gls ≤ V_pool` | `eq_17_13` (Hayashi `prop_1_7_c`) |
| p. 607 | equality when `σ_u² = 0` | `rnd_gls_pool_eq` |
| (17.14) | cluster-robust `V̂_gls` | definition; not formalised (sum index: corrections, item 4) |
| (17.15)–(17.16), Figure 17.1 | fixed effect model; scatter plot | `fxeModel`; figure not formalised |
| Definition 17.1, (17.17)–(17.18) | strict exogeneity; (17.18) ⇒ (17.17) | hypotheses of `theorem_17_2` (`Assumption172`) and of the fixed-`X` results; (17.18) ⇒ (17.17) is the tower property used in `asy_no_select` |

## §§17.8–17.13 Within transformation, FE estimator, differencing, dummies, covariance (pp. 609–617) — `Basics`, `FixedEffects`, `Differencing`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 609 | `Ȳᵢ`, `Ẏᵢₜ = Yᵢₜ − Ȳᵢ`, `Ẏᵢ = MᵢYᵢ`, `Mᵢ` idempotent | `pnl_within_apply` (Hayashi `eq_5_1_11`, `within_Q_idem`) |
| p. 610 | `M_D = diag{Mᵢ}` | `pnl_annMat_D`, `pnl_D_gram`, `pnl_D_gram_inv`, `pnl_projMat_D_apply` |
| (17.19) | `M_DY = Ẏ`, `M_DX = Ẋ` | `eq_17_19` |
| (17.20)–(17.22) | individual means; demeaning eliminates `uᵢ` | `eq_17_20`, `eq_17_22` |
| p. 610 | time-invariant regressors vanish | `pnl_time_invariant` |
| p. 611 | `β̂_fe` three forms | `pnlFE`, `pnl_fe_eq_ols`, `asy_fe_eq_pnlFE` |
| (17.23) | FE residuals | `theorem_17_1` (residual part) |
| p. 611 | `β̂_fe − β = (ΣXᵢ'MᵢXᵢ)⁻¹ΣXᵢ'Mᵢεᵢ`; unbiased under (17.18) | `eq_17_35`, `fxe_affine`, `fxe_unbiased` |
| (17.24) | `V_fe` sandwich | `eq_17_24`, `fxeVfe` |
| (17.25)–(17.27) | homoskedastic `V⁰_fe = σ_ε²(ΣẊᵢ'Ẋᵢ)⁻¹` | `eq_17_27` |
| (17.28) | `V⁰_fe ≥ V_pool` | `eq_17_28` ("Exercise 17.28" reference: corrections, item 6) |
| (17.29)–(17.30) | first differences; `β̂_Δ` | `difD`, `dif_D_mulVec`, `dif_D_one`, `eq_17_29`, `difEst`, `eq_17_30` |
| p. 613 | `β̂_Δ = β̂_fe` for `T = 2` | `exercise_17_6`, `dif_two` |
| (17.31) | `var(Δεᵢ) = Hσ_ε²`, `H = DᵢDᵢ'` | `dif_var`, `eq_17_31` |
| p. 613 | `Dᵢ'(DᵢDᵢ')⁻¹Dᵢ = Mᵢ`; GLS on differences = FE | `dif_M_eq` (Hayashi `exercise_5_2_11`), `dif_gls_eq_fe` |
| p. 613 | any transformation eliminating `uᵢ`: GLS after it = FE, FE Gauss–Markov efficient | `dif_proj`, `dif_gls_any`, `dif_gls_any_gls`, `dif_model`, `dif_errorMoments`, `dif_fe_efficient`, `dif_fe_efficient_diff`, `dif_instance` |
| (17.32), p. 614 | dummies only: `û = (Ȳᵢ)`, residuals `Ẏ` | `pnl_dummy_only` |
| (17.33)–(17.34) | dummy-variable regression | `fromCols (pnlD N τ) (pnlStack X)` in `theorem_17_1` |
| Theorem 17.1 | FE = dummy-variable estimator, same residuals | `theorem_17_1` (Hayashi `fwl`; balanced case Hayashi `exercise_5_1_a`) |
| p. 615 | memory of `D` | narrative; not formalised |
| (17.35) | `β̂_fe = β + (X'M_DX)⁻¹X'M_Dε`, free of `u` | `eq_17_35` |
| (17.36)–(17.37) | `V̂⁰_fe`, `σ̂_ε²` with `n − N − k`; unbiased | `eq_17_37` (Exercise 17.8) |
| (17.38)–(17.40) | cluster-robust estimators | `fxeCluster`, `fxeCluster39`, `fxeCluster40` |
| p. 616 | idealised cluster estimator unbiased | `fxe_resid_true`, `fxe_cluster_unbiased`, `fxe_cluster_instance` |
| §17.13 | Stata, `R²` variants | not formalised (software) |

## §§17.14–17.19 Between, FGLS, intercept, fixed effects, GMM, identification (pp. 617–622) — `Between`, `RandomEffects`, `Basics`, `TimeInvariant`, `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| (17.41) | individual-mean equation | `eq_17_41`, `btwXbar`, `btwYbar` |
| p. 617 | `β̂_be`, `β̃_be`; WLS with weights `Tᵢ`; equal when balanced | `btwBE`, `btw_be_eq`, `btwBEw`, `btw_obs`, `btw_wls`, `btw_balanced`, `btw_gram`, `btw_cross` |
| p. 618 | unbiased, `V_be`, `σᵢ² = σ_u² + σ_ε²/Tᵢ`; balanced form | `btw_var_ebar`, `btw_ebar_moments`, `btw_var`, `btw_var_balanced`, `btw_instance` |
| p. 618 | `σ_b² = σ_u² + σ_ε²/T̄`, harmonic mean | `btw_sigma_b`, `btwTbar`, `btw_Tbar_balanced` |
| (17.42)–(17.44) | `σ̂_b²`, `σ̂_u²`, truncated `σ̂_u²` | `eq_17_42`, `btwS2u`, `btwS2uPos`, `eq_17_44`; balanced unbiasedness of `σ̂_b²`: `btw_s2b_unbiased` |
| (17.45) | GLS as OLS on `Ω^{-1/2}`-transformed data | `eq_17_45` (Hayashi `eq_1_6_5`) |
| (17.46) | `Ωᵢ = Mᵢ + ρᵢ⁻²Pᵢ`, `ρᵢ` | `eq_17_46`, `rndP`, `rndRho`, `rnd_rho_sq`, `rnd_rho_pos`, `rnd_Q_add_P`, `rnd_P_idem`, `rnd_Q_mul_P`, `rnd_P_mul_Q`, `rnd_P_transpose`, `rnd_P_mulVec`, `rnd_QP_mul` |
| (17.47) | `Ωᵢ⁻¹ = Mᵢ + ρᵢ²Pᵢ`, `Ωᵢ^{-1/2} = I − (1 − ρᵢ)Pᵢ` | `eq_17_47` |
| (17.48)–(17.50) | feasible transformation; `ρ̂ = 1` pooled, `ρ̂ = 0` FE | `rnd_trans_one`, `rnd_trans_zero` (the plug-in `ρ̂ᵢ` is a definition) |
| §17.16 | intercept `α̂_fe = Ȳ − X̄'β̂_fe` | `eq_17_52` |
| (17.51)–(17.52) | `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe (− α̂_fe)` | `eq_17_51`, `eq_17_52` |
| (17.53), §17.18 | 2SLS with block instruments = FE | `tivZ`, `tivS`, `tiv_Z_mul_S`, `tiv_ZZ`, `tiv_tsls_col`, `eq_17_53`, `tiv_instance` |
| p. 622 | two-step GMM formula with `ê²` weights | definition; not formalised |
| (17.54) | identification `E[Ẋᵢ'Ẋᵢ] > 0`; time-invariant regressors excluded | `eq_17_54` |

## §§17.20–17.25 Asymptotics, robust covariance, Hausman (pp. 623–629) — `Asymptotics`, `FixedEffects`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 17.2 | balanced, iid, strict exogeneity, `Q_T > 0`, fourth moments | `Assumption172`; instance `asy_assumption172_instance` |
| Theorem 17.2 and proof | `√N(β̂_fe − β) →d N(0, Q_T⁻¹Ω_TQ_T⁻¹)` | `theorem_17_2`, `asy_consistent`, `asy_orth`, `asy_memLp_score`, `asy_fe_eq` (Hayashi `feasy_normal`, `feasy_consistent`) |
| §17.21, p. 624 | `Sᵢ`, `Mᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'` idempotent | `asyM`, `asy_M_eq`, `asy_M_transpose`, `asy_M_idem`, `asy_M_one`, `asy_S_annihD_S`, `asy_Fv_M` |
| Assumption 17.3 | random selection with `E[εᵢₜ | Xᵢ, sᵢ] = 0` | `Assumption173` (corrections, item 8); instance `asy_assumption173_instance` |
| Theorem 17.3 and proof | unbalanced asymptotic normality | `theorem_17_3`, `asy_no_select`, `asy_unbModel` (Hayashi `prop_5_4_a`) |
| (17.55)–(17.56) | `Σᵢ = diag(σᵢₜ²)`; `V_fe` | `eq_17_56`, `fxeSand` |
| p. 626 | White-type `V̂_fe` | `fxeWhite` |
| (17.57) | `E[ε̂ᵢₜ² | X] = ((T − 2)/T)σᵢₜ² + σ̄ᵢ²/T` | `eq_17_57` |
| p. 627 | `E[V̂_fe | X] = ((T − 2)/(T − 1))V_fe + B/(T − 1)` | `fxe_white_bias` (corrections, item 9) |
| p. 627 | unbiased when `T = 2` ("algebra omitted") | covered by `eq_17_60` (`Tᵢ = 2` branch, `fxe_pair`, `fxe_colsum`) |
| (17.58)–(17.59) | Stock–Watson `Ṽ_fe`, `σ̂ᵢ²`; unbiased | `fxeSW`, `eq_17_58`, `eq_17_59`, `fxe_sw_instance` |
| p. 627 | consistency of `Ṽ_fe` (Stock and Watson) | not formalised (cited result) |
| (17.60)–(17.62) | unbalanced Stock–Watson; unbiased | `fxeSWu`, `eq_17_60`, `eq_17_61`, `eq_17_62`, `fxe_Q_card_one` |
| §17.24 | Hausman `H →d χ²_k` | Hayashi `prop_5_2`, `prop_5_2_arranged` (and the counterexample `haus_counterexample` to a nonsingular `Avar`); not restated |
| §17.25 | random or fixed effects | narrative; not formalised |

## §§17.26–17.35 Trends, two-way, IV, Hausman–Taylor, jackknife, bootstrap (pp. 629–639) — `TimeInvariant`, `Instrumental`

| Source | Claim | Lean |
| --- | --- | --- |
| §17.26 | time trends; individual trends by FWL | not formalised (FWL is Hayashi `fwl`) |
| (17.63)–(17.64) | two-way model; RE covariance | (17.64) not formalised (corrections, item 11) |
| (17.65)–(17.66) | two-way within transform eliminates `vₜ`, `uᵢ` | `tivTW`, `tiv_TW_add`, `eq_17_65`, `eq_17_66` |
| (17.67) | dummy-variable two-way model | narrative (one-way FE with time dummies) |
| (17.68)–(17.69) | FE-IV model | `eq_17_69` |
| §17.28 | FE-2SLS = 2SLS on within data | `fiv_within`, `fiv_within_eq`, `fiv_tsls_annih` (Hansen Ch 12 `eq_12_32`) |
| §17.29, (17.70)–(17.71) | identification | hypotheses `Assumption174` (`Q_ZZ > 0`, rank `Q_ZX = k`) |
| Assumption 17.4 | FE-IV assumptions | `Assumption174`; `fiv_assumption174_of_172`, `fiv_assumption174_instance` |
| Theorem 17.4 | `√N(β̂_2sls − β) →d N(0, V_β)` | `theorem_17_4`, `fiv_consistent`, `fiv_decomp`, `fiv_plim_SZX`, `fiv_plim_W`, `fiv_Q_det` (corrections, item 10) |
| p. 634 | homoskedastic `V_β` | `fiv_homoskedastic` |
| p. 634 | unbalanced FE-IV | narrative; not formalised |
| §17.31 | moment conditions; `Ż'Du = 0`; just-identified 2SLS solves them | `fiv_moment`, `fiv_Zdot_D`, `fiv_just_solves`, `fiv_orth` |
| (17.72)–(17.73) | FE-GMM with clustered weight | definitions; not formalised |
| (17.74)–(17.79), §17.32 | `Ẋ'Z = 0`; IV = (β̂_fe, `(Z'Z)⁻¹Z'û`) | `tiv_Xdot_Z`, `tiv_Xdot_X`, `tiv_Dt_mulVec`, `tiv_iv`, `tiv_two_step`, `tiv_two_step_instance` |
| (17.80), §17.33 | Hausman–Taylor moments; just-identified case | `exercise_17_14` |
| p. 637 | HT GLS transformation `Z̃ = ρZ`, `Ẋ̃ = Ẋ` | `tiv_ht_trans` |
| §§17.34–17.35 | jackknife, panel bootstrap | algorithms; not formalised |

## §§17.36–17.43 Dynamic panels (pp. 639–650) — `Dynamic`, `Differencing`

| Source | Claim | Lean |
| --- | --- | --- |
| (17.81)–(17.82) | panel AR(p), AR(1) | Hayashi `nickY` |
| (17.83) | MA representation; conditional variance, autocorrelation | `eq_17_83`, `dyn_path_shift`, `dyn_var`, `dyn_autocov`, `dyn_cov` |
| (17.84) | `ΔYᵢ₃ = αΔYᵢ₂ + Δεᵢ₃` | `eq_17_84`, `dyn_diff_rec` |
| p. 641 | `E[ΔYᵢ₂Δεᵢ₃] = −σ²`, `E[(ΔYᵢ₂)²] = 2σ²/(1 + α)` | `dyn_t3_cross`, `dyn_t3_var` |
| (17.85) | `plim(α̂_fe − α) = −(1 + α)/2` | `eq_17_85`, `dyn_fe_plim` (Hayashi `nickell_plim_bias`) |
| (17.86) | Nickell bias for general `T` | misprinted: `eq_17_86_printed_false`; corrected `eq_17_86_corrected`, `dynNickell`, `dyn_nickell_eq`, `dyn_nickell_two`, `dyn_feA_stat`, `dyn_S_closed` (corrections, item 12) |
| p. 641 | bias values for `T = 30, 60` | numeric slips (corrections, item 12); not formalised |
| (17.87)–(17.88) | differenced AR; `E[ΔYᵢ,ₜ₋₁Δεᵢₜ] = −σ²`, `E[Yᵢ,ₜ₋₂Δεᵢₜ] = 0` | `dyn_diff_rec`, `dyn_dY_dε`, `dyn_dY_lag_dε`, `eq_17_88` |
| p. 642 | Anderson–Hsiao consistent | `dynAH`, `dyn_ah_consistent`, `dyn_instance` |
| (17.89)–(17.90) | Arellano–Bond moments | `eq_17_90_moments` |
| (17.91)–(17.96) | one- and two-step AB GMM, covariance estimators | definitions; not formalised (instances of the GMM estimators of Chapter 13) |
| (17.97) | weak-IV reduced form `γ` | `eq_17_97`, `eq_17_97_Yu`, `eq_17_97_Ysq`, `dyn_gamma_num`, `eq_17_97_unit_root`, `eq_17_97_large_effect` |
| Definition 17.2, (17.98) | predetermined regressors; `E[ΔXΔε] = −E[Xₜεₜ₋₁]`; lags valid | `def_17_2_dX_dε`, `def_17_2_lag`, `def_17_2_strict`, `def_17_2_example` |
| (17.99) | instrument matrix | definition; not formalised |
| (17.100)–(17.101) | (17.101) ⇒ (17.100); stationarity ⇒ (17.101) | `eq_17_100`, `eq_17_100_path`, `dyn_dYu`, `eq_17_101_of_stationary` |
| (17.102) | `E[ΔXᵢₜuᵢ] = 0` | `eq_17_102` |
| (17.103)–(17.110) | Blundell–Bond system GMM | definitions; not formalised |
| (17.111) | forward orthogonal deviations; `A1 = 0`, `AA' = I`, `A'A = M` | `difC`, `difA`, `eq_17_111`, `dif_fod_one`, `dif_fod_orth`, `dif_fod_M` |
| (17.112)–(17.113) | transformed model, `var = σ²I` | `dif_fod_model`, `dif_fod_var` |
| §17.44, Table 17.3 | empirical illustration | not formalised (empirical) |

## Exercises (pp. 651–653) — `Exercises` and the modules named

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 17.1 (a), (b) | (17.11), (17.12); (17.13) | `exercise_17_1_a`, `exercise_17_1_b` |
| Ex 17.2 | `E[εᵢₜ | Xᵢₜ] = 0` not sufficient | `exercise_17_2` (counterexample: bias `−1`) |
| Ex 17.3 | `var[Ẋᵢₜ] ≤ var[Xᵢₜ]` | false as stated: `exercise_17_3_printed_false`; true summed over `t`: `exercise_17_3` (corrections, item 7) |
| Ex 17.4 | (17.24) | `exercise_17_4` |
| Ex 17.5 | (17.28) | `exercise_17_5` |
| Ex 17.6 | `T = 2`: `β̂_Δ = β̂_fe` | `exercise_17_6` |
| Ex 17.7 | `σ̂_u²` from levels and FE variances | `exercise_17_7` (population identity) |
| Ex 17.8 | `σ̂_ε²` unbiased | `exercise_17_8` |
| Ex 17.9 | Theorem 17.2 for `β̂_Δ` under weaker orthogonality | `exercise_17_9`, `asy_fd_orth_of_strict`, `asy_fd_weaker` |
| Ex 17.10 | (17.57) | `exercise_17_10` |
| Ex 17.11 (a), (b) | `E[σ̂ᵢ²] = σ̄ᵢ²`; `E[Ṽ_fe] = V_fe` | `exercise_17_11_a`, `exercise_17_11_b` |
| Ex 17.12 (a)–(c) | (17.61), (17.62), unbalanced `Ṽ_fe` unbiased | `exercise_17_12_a`, `exercise_17_12_b`, `exercise_17_12_c` |
| Ex 17.13 | regressing on `(Ẋ)²` is wrong | `exercise_17_13`, `exercise_17_13_x`, `exercise_17_13_X`, `exercise_17_13_W` |
| Ex 17.14 | just-identified Hausman–Taylor | `exercise_17_14` |
| Ex 17.15–17.18 | empirical | not formalised (data) |

## Non-vacuity

| Hypotheses | Instance |
| --- | --- |
| `Assumption172`, `Assumption173` | `asy_assumption172_instance`, `asy_assumption173_instance` (selection `s = (1, 1)`) |
| `Assumption174` | `fiv_assumption174_instance` |
| `exercise_17_9` | `asy_fd_weaker` |
| random-effects covariance, `ErrorMoments` with `Ωᵢ` | `rnd_cov_instance`, `rnd_instance`, `btw_instance` |
| fixed-`X` FE results | Hayashi `moments_gaussian`; `fxe_cluster_instance`, `fxe_sw_instance`, `dif_instance` |
| (17.85), Anderson–Hsiao | `dyn_instance` (`T = 3`) |
| §17.18, §17.32 nonsingularity | `tiv_instance`, `tiv_two_step_instance` |
