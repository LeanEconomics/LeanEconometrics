# Source map: Hansen Chapter 16, Non-Stationary Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages),
Chapter 16, pp. 549–600. Lean names are relative to `Hansen.NonStationaryTimeSeries`; modules are
in `HANNonStationaryTimeSeries/`. "F4" is `Foundations/Asymptotics` (`EMFAsymptotics`), "F5" is
`Foundations/ErgodicStationary` (`EMFErgodicStationary`), "HAY9"/"HAY10" are
`Hayashi/UnitRoots`/`Hayashi/Cointegration` (`HAYUnitRoots`/`HAYCointegration`), "HAN11" is
`Hansen/MultivariateRegression` (`HANMultivariateRegression`), and "MT" is Meyn–Tweedie's
`LimitTheorems` (DynamicProgramming: `martingale_fclt`, `wienerMeasure`, `polygonal`,
`indepFun_brownian_increment`). Departures and printed errors are in
[corrections](corrections.md) (cited as "corrections N" and "D N").

Dependencies used: F4 (`theorem_6_15`, continuous mapping and convergence modes), F5
(`ergthm_comp`, `theorem_14_3`, `eq_6_5_6`, `eq_6_1_2`, `review_6_5_2`, `varhac_lrv`, `armaCoeff`,
`mds_of_iid`, `erg_randomSample`, `as_iid_int`, `stat_randomSample`), HAY9 (`fclt_iid`,
`fclt_linearI1`, `eq_9_2_5`, `eq_9_2_6`, `prop_9_1`, `exercise_9_7`, `bnAlpha`, `psiOne`,
`def_9_3_zero`, `def_9_3_increment`, `pathExt`, `demeanPath`, `detrendPath`, `wInt_demeanPath`,
`wienerMeasure_wSqInt_demeanPath_eq_zero`, `demeanSeq`, `detrendSeq`, `prop_9_2`,
`prop_9_2_of_fclt`, `df_rho_of_fclt`, `df_t_of_fclt`, `df_rhoMu_of_fclt`, `df_tMu_of_fclt`,
`df_rhoTau_of_fclt`, `df_tTau_of_fclt`, `df_rho_generic`, `prop_9_6`, `prop_9_7`), HAY10
(`eq_10_1_14`, `eq_10_1_15`, `eq_10_1_16`, `lagBN`, `vecm_identity`, `eq_10_2_25`, `gr_rows_inv`,
`granger_var`), HAN11 (`theorem_11_7_min`, `theorem_11_7_argmin`, `theorem_11_7_loglik`,
`theorem_11_7_printed_const_false`), MT (`martingale_fclt`, `wienerMeasure`, `polygonal`,
`gaussSeq`, `levyPath`, `indepFun_brownian_increment`).

**Vector results.** The functional CLT in `C([0,1], ℝ^m)` is proved in the modules
`VectorPaths` (vector paths `ι → C([0,1], ℝ)`, uniqueness from linear fidis, tightness of
products, Prokhorov assembly, vector Wiener measure `vfcWiener`, `B = AW`), `VectorFCLT`
(Theorems 16.1 and 16.3, vector), `VectorStochInt` (`∫W dW'`), `VectorStochIntLimit` (Theorem
16.6, vector basic application, via Billingsley's approximation theorem), `VectorGram` (`∫WW'` is
a.s. invertible), `VectorUnitRoot` (Theorem 16.16 for `p = 1`, Theorem 16.22 for `r = 0` in trace
form) and `VectorInstances` (Gaussian instances). MT's `martingale_fidi_clt` arrays
(`martingale_array_clt`), block condition (`martingale_block_condition`) and modulus lemma
(`modulus_condition_polygonal_of_blocks`) are used. Still not formalised: the vector cases of
Theorems 16.5, 16.7, 16.12, Theorem 16.16 with lagged differences, Theorems 16.19, 16.20 and the
general Theorem 16.22 (reasons in the rows below). The joint FCLT for two *independent* scalar
walks (spurious regression) is `spr_tendstoInDistribution_prod`.

## §16.1 Introduction (p. 549)

| Source | Claim | Lean |
| --- | --- | --- |
| §16.1 | motivation, Figure 14.5 | not formalised (narrative) |

## §16.2 Partial sum process and functional convergence (pp. 549–551) — `PartialSums`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 549 | `S_n(r) = n^{−1/2}S_{⌊nr⌋}`, step function with `n` jumps | polygonal version `polygonal n (S/√n)` (MT `polygonal`; D2) |
| p. 549 | largest jump `n^{−1/2}max‖e_t‖ = o_p(1)` (Theorem 6.15) | `psp_max_jump` (F4 `theorem_6_15`), scalar |
| p. 550 | uniform metric, FCLT = finite-dimensional limits + asymptotic equicontinuity | not formalised as stated (the FCLT is taken from MT `martingale_fclt`) |
| p. 550, property 1 | `S_n(0) = 0` | `psp_at_zero` |
| p. 550, property 2 | `S_n(r) →d N(0, rΣ)` | `psp_marginal` (scalar) |
| p. 550, property 3 | `S_n(r_1)`, `S_n(r_2) − S_n(r_1)` asymptotically independent | consequence of `theorem_16_1` and `def_16_1_increment`; not stated separately |
| **Def 16.1** | Brownian motion: `B(0) = 0`, `B(r) ∼ N(0, rΣ)`, independent increments; `B = Σ^{1/2}W` | scalar `B = σW` under MT `wienerMeasure`: `def_16_1_zero`, `def_16_1_law`, `def_16_1_increment` (independence: MT `indepFun_brownian_increment`) (corrections 1); vector `B = AW`, `AAᵀ = Σ`, under `vfcWiener`: `def_16_1_vec_zero`, `def_16_1_vec_law`, `def_16_1_vec_increment` (laws in Cramér–Wold form), `def_16_1_vec_unique` (law depends only on `Σ`), `vfc_fidi_law`; vector independence of increments not restated |
| p. 551 | BM continuous with probability one | `def_16_1_continuous` |
| **Thm 16.1** | `S_n ⇒ B` for a strictly stationary ergodic MDS with `Σ < ∞` | scalar: `theorem_16_1_std`, `theorem_16_1` (corollaries of MT `martingale_fclt`, with F5 `ergthm_comp`); i.i.d. case is HAY9 `fclt_iid`; vector: `theorem_16_1_vec` (tightness `vfc_isTight_pi`, fidis `vfc_fidi_clt`, Prokhorov `vfc_tendstoInDistribution_of_tight_of_fidi`; D20); instances `ins16_theorem_16_1`, `vins_theorem_16_1_vec` |
| p. 551 | `n^{−1/2}Y_{⌊nr⌋} = S_n(r) + o_p(1) ⇒ B` for finite `Y_0` | `psp_initial`, via the converging-together lemma `psp_fclt_add`; vector `theorem_16_1_vec_initial` |
| proof p. 592, (16.25) | equicontinuity via Billingsley's inequality and Markov | not formalised (Hansen's route; the proof uses MT `martingale_fclt` instead) |

## §16.3 Beveridge–Nelson decomposition (pp. 551–553) — `BeveridgeNelson`

| Source | Claim | Lean |
| --- | --- | --- |
| **Asm 16.1**, (16.1) | `Σ_j ‖Σ_{ℓ>j}Θ_ℓ‖ < ∞` | `IsBNSummable` (D3) |
| p. 552 | (16.1) is `Σ‖Θ*_j‖ < ∞` | `bns_iff` |
| p. 552 | (16.1) stronger than absolute summability | `bns_abs_summable` |
| p. 552 | (16.1) holds for stationary AR (one-summable) | `bns_of_oneSummable` (HAY9 `exercise_9_7`) |
| (16.2)–(16.4) | `Θ(z) = Θ(1) + (1 − z)Θ*(z)`, `Θ*_j = −Σ_{ℓ>j}Θ_ℓ` | `eq_16_2` (power series), `eq_16_2_coeff` (HAY9 `eq_9_2_5`); vector: HAY10 `eq_10_1_14`, `lagBN` |
| **Thm 16.2** | `ΔY_t = ξ_t + U_t − U_{t−1}`, `Y_t = S_t + U_t + V_0` | `theorem_16_2` (scalar, a.s., under (16.1); HAY9 `eq_9_2_6`, F5 `theorem_14_3`), `theorem_16_2_white` (`ξ_t` white noise, variance `Θ(1)²σ²`), `theorem_16_2_vec` (vector, one-summable: HAY10 `eq_10_1_16`) |
| p. 553 | MA(1) example | `bn_ma1` |

## §16.4 Functional CLT (pp. 553–554) — `FunctionalCLT`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 553 | `‖U_t‖₂ ≤ ‖e‖₂ Σ‖Θ*_j‖`, `U_t` stationary with finite variance | `fclt_eLpNorm_asFilt_le`, `fclt_memLp_asFilt` |
| p. 553 | `n^{−1/2}max_t‖U_t + V_0‖ = o_p(1)` (Theorem 6.15) | `fclt_remainder` (F4 `theorem_6_15`) |
| **Thm 16.3** | Asm 16.1 + MDS ⇒ `Z_n ⇒ B`, covariance `Ω = Θ(1)ΣΘ(1)'` | scalar: `theorem_16_3` (MDS, (16.1)), `theorem_16_3_iid` (i.i.d., one-summable: HAY9 `fclt_linearI1`), helper `fclt_shift_stat_erg`; instance `ins16_theorem_16_3`; vector: `theorem_16_3_vec` (one-summable matrix coefficients, limit `Θ(1)AW`; `theorem_16_2_vec`, `vfc_shift_stat_erg`, `vfc_tendstoInMeasure_pi`) |
| **Thm 16.4** | FCLT under strong mixing (Davidson 1994, Thms 31.5, 31.15) | not formalised (cited by Hansen to Davidson; tightness for mixing arrays is not available) |
| (16.5), p. 554 | `Ω = Σ + Λ + Λ'` | `eq_16_5` (F5 `eq_6_5_6`) |

## §16.5 Orders of integration (pp. 554–555) — `Trends`

| Source | Claim | Lean |
| --- | --- | --- |
| **Def 16.2** (1) | I(0): weakly stationary, positive long-run variance | `trdIsI0`, `trdLRV` |
| **Def 16.2** (2) | I(d): `Δ^dY_t` is I(0) | `trdIsI`, `trdDiff` |
| p. 554 | white noise is I(0); random walk is I(1) | `trd_whiteNoise_I0`, `trd_randomWalk_I1` |
| p. 554 | `ΔY_t = b(L)e_t` ⇒ `ω² = b(1)²σ²` | `trd_ma_lrv`, `trd_ma_summable` (F5 `review_6_5_2`) |
| p. 555 | over-differenced processes are not I(0) | `trd_overdiff`, `trdDiffLag` |
| p. 555 | AR and ARMA: `ω² = σ²b(1)²/a(1)²`; I(1) if `b(1) ≠ 0` | `trd_arma_lrv`, `trd_tsum_arLag`, `trd_arma_I1` (F5 `armaCoeff`) |
| p. 555 | vector `Ω = Θ(1)ΣΘ(1)'` | the covariance of the limit `Θ(1)AW` of `theorem_16_3_vec` is `Θ(1)AAᵀΘ(1)' = Θ(1)ΣΘ(1)'` (`def_16_1_vec_law`); scalar case `trd_ma_lrv` |
| p. 555 | VAR: `Ω = A(1)⁻¹ΣA(1)⁻¹'` | `trd_var_lrv` (F5 `varhac_lrv`) |
| **Def 16.3** | full rank I(0): `Ω > 0` | `trdIsFullRankI0` (definition only; not used by later results, no instance) |
| p. 555 | I(2), I(−1), fractional orders | not formalised (narrative) |

## §16.6 Means, local means, and trends (pp. 555–557) — `Trends`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 555 | CMT: `f(Z_n) ⇒ f(B)`; `∫Z_n ⇒ ∫B` | `trd_joint_of_tendsto` (path with its sample moments), `trd_moments_sub_le`, `trd_absIncr_le_modulus`, `trd_modulus_tendstoInMeasure`, `trd_eventually_modulus_le` |
| p. 555 | `n^{−1/2}Ȳ_n →d ∫B` | `trd_sampleMean` |
| p. 556 | sub-sample means `→d (2∫₀^{1/2}B, 2∫_{1/2}^1 B)` jointly | `trd_subsampleMeans` (`trdHalfInt`) |
| p. 556 | unstandardised means unbounded, uninformative | not formalised (narrative) |
| p. 557 | `D_n⁻¹(n⁻¹ΣX_tX_t')D_n⁻¹ → ∫XX'` | `trd_design_limit` |
| p. 557 | `(∫XX')⁻¹ = [[4, −6], [−6, 12]]` | `trd_design_inv` |
| p. 557 | `n^{−1/2}D_nβ̂ →d (∫XX')⁻¹∫XB` | `trd_trend_regression`, `trd_trend_coef_eq`, `trdTrendCoef` |
| Figure 16.1 | simulated random walk | out of scope (figure) |

## §16.7 Demeaning and detrending (pp. 557–558) — `Trends`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 557 | `Z_n*(r) = Z_n(r) − Z_n(1)` | corrected to `Z_n − ∫Z_n`: `theorem_16_5_1` (corrections 2) |
| p. 558 | `B* = B − ∫B`, `∫B* = 0` | HAY9 `demeanPath`; `trd_wInt_demeanPath` |
| p. 558 | `B**` detrended | HAY9 `detrendPath`; `trd_detrendSeq_div` |
| p. 558 | Brownian bridge `V = B − rB(1)`, `V(0) = V(1) = 0` | `trdBridge`, `trd_bridge_zero`, `trd_bridge_one`, `trd_bridge_zero_ae`, `trd_bridge_smul` |
| **Thm 16.5** (1) | `Z_n* ⇒ B*` | `theorem_16_5_1` |
| **Thm 16.5** (2) | `Z_n** ⇒ B**` | `theorem_16_5_2` |
| **Thm 16.5** (3) | first-difference detrended `⇒ V` | `theorem_16_5_3` (`trdFirstDiffDetrend`) |
| **Thm 16.5** | under Theorem 16.3 or 16.4 | given the scalar FCLT as hypothesis (any of `theorem_16_3`, `theorem_16_1`); random walk: `theorem_16_5_rw`; under Theorem 16.4 not formalised (Theorem 16.4 not formalised) |
| Figure 16.2 | detrended random walk | out of scope (figure) |

## §16.8 Stochastic integrals (pp. 558–560) — `StochasticIntegral`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 559 | left Riemann–Stieltjes sum | `sti_riemann`, `sti_grid` |
| **Def 16.4** | `∫X dZ` = plim of the Riemann–Stieltjes sums | scalar: `def_16_4` (D11); vector `∫W dW'`: `vsiIto`, `vsi_ito_dyadic` (off-diagonal entries along dyadic grids: `vsi_riemann_succ`, `vsi_integral_incr_sq` (`E(R_{2^{j+1}} − R_{2^j})² = 2^{−j−2}`), `vsi_ae_summable`, `vsi_cross_ae_tendsto`), `∫B dB' = A(∫W dW')Aᵀ`: `vslIto`, `vsi_riemann_lin` (D11) |
| p. 559 | `Σ X_te_{t+1}` as a stochastic integral of `S_n` | `theorem_16_6` (basic application) |
| **Thm 16.6** | `(X_n, S_n) ⇒ (X, B)` ⇒ `Σ X_n dS_n ⇒ ∫X dB` (Kurtz–Protter) | general theorem not formalised (needs weak convergence of stochastic integrals, Kurtz–Protter); the basic application `X_n = S_n`, scalar: `theorem_16_6`, jointly with `n⁻²ΣS_t²`: `theorem_16_6_joint` (`sti_incrSq`); vector, jointly with `S_n(·)`: `theorem_16_6_vec` (Billingsley's approximation theorem `vsl_tendstoInDistribution_of_approx`, block error `vsl_E1_small`, interpolation error `vsl_E2_tendsto`), with `n⁻²ΣS_tS_t'`: `vur_moments_tendsto`; instance `vins_theorem_16_6_vec` |
| **Thm 16.7** | `n⁻¹ΣS_tZ_{t+1}' ⇒ ∫B dB' + Λ` under Thm 16.4 | scalar, linear process in i.i.d. innovations: `theorem_16_7` (HAY9 `prop_9_2`), `theorem_16_7_lambda` (`Λ = Σ_{j≥1}γ_j`, `Ω = Σ + 2Λ`) (D4); mixing case not formalised (Theorem 16.4 not formalised) |
| proof p. 592 | proof of Thm 16.7 via the Wold decomposition | replaced by the identity `n⁻¹ΣS_kZ_{k+1} = ½(S_n²/n − n⁻¹ΣZ_k²)` and HAY9 `prop_9_2` in `theorem_16_7` |

## §16.9 Estimation of an AR(1) (pp. 560–562) — `StochasticIntegral`, `DickeyFuller`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 560 | `n(α̂ − 1) = n⁻¹ΣY_{t−1}e_t / n⁻²ΣY²_{t−1}` | inside `theorem_16_9` (HAY9 `df_rho_of_fclt`) |
| **Thm 16.8** | `∫₀¹W dW = ½(W(1)² − 1)` | `theorem_16_8`, `sti_ito`; quadratic variation `sti_qv_tendsto` (`sti_qv_gaussSeq_tendsto`, `sti_incr_moments`, `sti_incr_indep`) |
| proof p. 593, (16.26) | telescoping `2ΣW_iΔW_i = W(1)² − ΣΔW_i²`; WLLN for `ΣΔW_i²` | `sti_riemann_self`, `sti_qv_tendsto` (Chebyshev with independent `N(0, 1/N)` increments) |
| **Thm 16.9** | `n(α̂ − 1) →d ∫W dW/∫W²` | `theorem_16_9`, `dfh_rhoLimit_eq` (= HAY9 `DF_ρ`); instance `ins16_theorem_16_9` |
| p. 561 | `α̂` superconsistent | consequence of `theorem_16_9`; not stated separately |
| **Thm 16.10** | `T →d ∫W dW/(∫W²)^{1/2}` | `theorem_16_10` (Hansen's `σ̂² = n⁻¹Σê²`, `dfh_sig2`, `dfh_t`), `theorem_16_10_dof` (`s²` with `n − 1`) (D9) |
| proof p. 593 | proof of Thm 16.10 | `theorem_16_10` (HAY9 `df_t_of_fclt`, `dfh_congr_rescale`) |
| Figure 16.3 | DF densities | out of scope (figure) |

## §16.10 AR(1) estimation with an intercept (pp. 562–564) — `StochasticIntegral`, `DickeyFuller`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 562 | `∫W* dW` | `sti_demean_int`, `sti_demean_eq` (= HAY9's (9.3.13) numerator) |
| p. 563 | `∫W** dW` | `sti_detrend_int`, `sti_detrend_eq` (= HAY9's (9.3.19) numerator), `sti_riemann_lin` |
| **Thm 16.11** | intercept: `n(α̂ − 1)`, `T` with `W*` | `theorem_16_11_rho_mu`, `theorem_16_11_t_mu`, `theorem_16_11_t_mu_dof` |
| **Thm 16.11** | intercept and trend: with `W**` | `theorem_16_11_rho_tau`, `theorem_16_11_t_tau`, `theorem_16_11_t_tau_dof` |

## §16.11 Sample covariances of integrated and stationary processes (p. 564) — `Covariances`

| Source | Claim | Lean |
| --- | --- | --- |
| **Thm 16.12** | `X_n ⇒ X` a.s. continuous, `u_t` stationary ergodic mean zero ⇒ `C_n →p 0` | scalar, polygonal: `theorem_16_12`; instance `theorem_16_12_rw`; vector `D_n` not formalised (D12) |
| proof p. 594, (16.27) | block argument with the modulus of continuity | `cov16_block_bound`, `cov16_sum_blocks`, `cov16_tendsto_div_of_le`, `trd_eventually_modulus_le` |

## §16.12 AR(p) models with a unit root (pp. 565–566) — `DickeyFuller`

| Source | Claim | Lean |
| --- | --- | --- |
| (16.6)–(16.7) | `a_1Y_{t−1} + ⋯ + a_pY_{t−p} = ρY_{t−1} + β'X_{t−1}` | `eq_16_7` (any `p`) |
| p. 565 | the matrix `B`, `ρ = a_1 + ⋯ + a_p` | `p = 3`: `dfh_B3`, `dfh_B3inv`, `dfh_B3_mulVec`, `dfh_B3_inv`, `eq_16_7_B3` |
| **Thm 16.13**, (16.8), top | `n(ρ̂ − 1) →d a(1)∫W dW/∫W²` | `theorem_16_13_rho` (i.i.d. innovations, HAY9 `prop_9_6`; D4, D13) |
| **Thm 16.13**, (16.8), bottom | `√n(β̂ − β) →d N(0, V)` | not formalised (the joint limit with the stationary block is not proved in HAY9 in this form) |
| p. 566 | `â = B'(ρ̂, β̂')'` | `dfh_B3_transpose_recover` |
| (16.9) | `√n(â − a) →d N(0, GVG')` | algebra `eq_16_9_G`, `dfh_G3` (`p = 3`); the limit not formalised (needs the bottom block of (16.8)) |

## §16.13 Testing for a unit root (pp. 566–570) — `DickeyFuller`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 567 | ADF = t-ratio for `ρ = 1` in (16.7) | Hayashi's ADF t-ratio (HAY9), used in `theorem_16_14_case1` |
| **Thm 16.14** Case 1 | `U = W` | `theorem_16_14_case1` (HAY9 `prop_9_6`) |
| **Thm 16.14** Case 2 | printed `U = W − r∫W` | corrected `U = W − ∫W`: `theorem_16_14_case2` (HAY9 `prop_9_7`); counterexample `theorem_16_14_case2_printed_false`, `dfh_printedU`, `dfh_printedU_int` (corrections 3) |
| **Thm 16.14** Case 3 | detrended `U` | not formalised (Hayashi's Proposition 9.8 is not formalised in HAY9) |
| **Thm 16.14** | "Reject if ADF < `Z_α`" has asymptotic size `α` | not formalised (needs continuity of the law of `ξ` at `Z_α`) |
| p. 568 | interpolated p-value ≈ 0.13 | `dfh_pvalue_adf`; Intercept column: `dfh_pvalue_adf_intercept` (corrections 4) |
| pp. 568–570 | how to use unit root tests; lag selection; applications | not formalised (narrative, empirical) |
| Tables 16.1–16.2 | critical values; applications | out of scope (numerical tables, empirical); Table 16.1 values used in `exercise_16_8`–`exercise_16_11` |

## §16.14 KPSS stationarity test (pp. 570–573) — `KPSS`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 570 | KPSS1 statistic | `kpss1`, `kpssNum`, `kpssPartial`, `kpss_partial_eq`, `kpss_partial_n`, `kpss_num_eq` |
| p. 570 | LM statistic with `ω̂² = n⁻¹Σê²` | `kpssVar`, `theorem_16_15_1_lm` |
| p. 570 | Newey–West `ω̂²` with lag `M` | not formalised; `ω̂² →p ω²` is a hypothesis of `theorem_16_15_1`/`theorem_16_15_2` (corrections 6) |
| pp. 570–571 | residual partial sums ⇒ Brownian bridge | `kpss_polygonal_eq`, `kpss_bridge` |
| p. 571 | KPSS2 statistic | `kpss2`, `kpssNum2`, `kpssPartial2`, `kpss_num2_eq`, `kpss_sum_mul`, `kpss_partial2_eq`, `kpss2Coef`, `kpss_continuous_coef2`, `kpss_polygonal_halfSq_sub`, `kpss_bridge2` |
| **Thm 16.15** KPSS1 | `→d ∫V²` | `theorem_16_15_1`; instance `theorem_16_15_1_lm` (corrections 6) |
| **Thm 16.15** KPSS2 | `→d ∫V₂²`, `V₂ = W − (∫₀^rX)'(∫XX')'∫X dW` | corrected `(∫XX')⁻¹`: `kpssV2`, `kpss_V2_eq`, `kpss_V2_one`, `kpss_V2_smul`, `theorem_16_15_2`; instance `theorem_16_15_2_mds`; counterexample `kpss_V2_printed_false` (corrections 5) |
| p. 571 | p-value example 3.5% | `dfh_pvalue_kpss` |
| Figure 16.4, Table 16.2 | KPSS density; applications | out of scope (figure, empirical) |

## §16.15 Spurious regression (pp. 573–577) — `Spurious`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 573–574 | empirical examples, Figure 16.5, `T = 26`, `R² = 0.59` | out of scope (empirical, figure) |
| (16.10)–(16.11) | independent random walks | hypotheses of `spr_joint_fclt` (D8); instance `spr_gaussian_hyps` |
| p. 574 | joint FCLT `(Y, X) ⇒ (W₁, W₂)` | `spr_joint_fclt`, `spr_tendstoInDistribution_prod` |
| p. 574 | sample moments ⇒ path moments | `spr_moments_tendsto`, `spr_moments_plim`, `spr_mom_sub_eq`, `spr_cross_polar` |
| p. 574 | `ρ̂ →d ∫W₁*W₂*/(∫W₁*²∫W₂*²)^{1/2}`, non-degenerate | `spr_rho_tendsto`, `spr_rho_eq`, `spr_rhoLim_eq` |
| p. 575 | `β̂ →d ∫W₁*W₂*/∫W₂*²`, does not converge in probability | `spr_beta_tendsto`, `spr_beta_eq`, `spr_betaLim_eq` |
| p. 575 | `n^{−1/2}T →d ∫W₁*W₂*/((∫W₂*²)^{1/2}(∫(W₁* − W₂*b)²)^{1/2})` | `spr_t_tendsto` (null discontinuity set: `spr_cs_null`, HAY9 `wienerMeasure_wSqInt_demeanPath_eq_zero`), `spr_t_eq`, `spr_tLim_eq`; Gaussian instance `spr_t_tendsto_gaussian` |
| p. 575 | the unnormalised t-ratio diverges in probability | `spr_diverge`, `spr_t_diverge` (`liminf P(|T| > M) ≥ P(limit ≠ 0)`); that the limit is a.s. nonzero (`∫W₁*W₂* ≠ 0` a.s.) is not formalised, so `|T| →p ∞` is proved only in this conditional form |
| (16.12) | true `α = β = 0`, error `ξ_t = Y_t` a random walk | `eq_16_12` |
| (16.13) | dynamic regression has `δ = 1`, error `ΔY_t` | `eq_16_13`; the claim that estimating (16.13) breaks the spurious relation is not formalised (simulation, empirical) |
| Figure 16.6 | asymptotic density of `ρ̂`, coverage of t-tests | out of scope (Monte Carlo, figure) |

## §16.16 Non-stationary VARs (pp. 577–578) — `Cointegration`

| Source | Claim | Lean |
| --- | --- | --- |
| (16.14)–(16.15) | levels VAR ⇔ mixed form, `A = A_1 + ⋯ + A_p − I` | `eq_16_15`, `coi_levels_identity` (HAY10 `vecm_identity`) |
| p. 577 | `A = 0` under a unit root in every series: VAR(p−1) in differences | `coi_levels_iff_diff`, `eq_16_14` |
| **Thm 16.16** | `(nÂ, √n(D̂ − D))` limit (Sims–Stock–Watson) | `p = 1` (no lagged differences): `nÂ ⇒ (∫dB B')(∫BB')⁻¹ = A(∫dW W')(∫WW')⁻¹A⁻¹`: `theorem_16_16_p1` (`vurAhat`, `vur_nAhat_eq`, `vur_limit_eq`, a.s. invertibility `vgr_ae_det_lin_ne_zero`); instance `vins_theorem_16_16_p1` (D18, D19); with lagged differences (`p > 1`) and the normal bottom block not formalised (needs the joint limit of the stationary regressors' CLT with the unit-root block); for `m = 1` also `theorem_16_13_rho` |

## §16.17 Cointegration (pp. 578–582) — `Cointegration`

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 16.7, p. 578 | interest rates, spread | out of scope (empirical, figure) |
| **Def 16.5** | `β'Y_t`, `β⊥'ΔY_t` I(0) | `coi_IsCoint`, via the linear-process characterisation (D5) |
| p. 579 | normalisations of `β` | not formalised (narrative) |
| **Thm 16.17** part 1, (16.16) | `Θ(1) = β⊥η'`, `θ = β⊥γ` | `theorem_16_17_part1`, `coi_eta`, `coi_gamma`, `coi_eta_transpose`, `coi_proj` (HAY10 `gr_rows_inv`) |
| **Thm 16.17** part 2, (16.17) | `Y_t = β⊥(γt + η'S_t) + U_t + V_0` | `theorem_16_17_part2` (one-summable `Θ`, HAY10 `eq_10_1_16`; D3) |
| **Thm 16.17** part 3, (16.18) | VAR(∞) representation, `A(1) = −η⊥(β'Θ*(1)η⊥)⁻¹β'`, roots | algebraic core with corrected sign: `theorem_16_17_part3`, `coi_D1`, `coi_D1_eq`, `coi_partitioned`, `coi_blockTri_solve`; counterexample `theorem_16_17_part3_printed_false` (corrections 7); the VMA→VAR(∞) inversion and the root conditions not formalised (D7) |
| **Thm 16.17** part 4, (16.19) | error-correction form, `α = −η⊥(β'Θ*(1)η⊥)⁻¹` | `coi_alpha`, `theorem_16_17_part4` (lag-polynomial identity), `theorem_16_17_part4_vecm` (finite-order VAR); absolute summability of `Γ(L)` for the VAR(∞) not formalised (D7) |
| **Thm 16.17** part 5, (16.20) | `θ = 0` ⇒ `γ = 0`, `a = αµ` | `theorem_16_17_part5` (`a = −αµ`, i.e. still in the column space of `α`); counterexample `theorem_16_17_part5_printed_false` (corrections 10) |
| instance | parts 3 and 5 | `coi_part3_instance` (`coi_u`, `coi_v`, `coi_uu`, `coi_vv`, `coi_vu`, `coi_uv`) |
| pp. 580–582 | interpretation, Figure 16.8 | not formalised (narrative, figure) |
| **Thm 16.18** | VECM with conditions (a)–(c) ⇒ cointegrated | finite-order VECM: `theorem_16_18` (HAY10 `granger_var`), `coi_vecm_iff_var`, `coi_vecmG`, `coi_vecmPhi`, `coi_vecmPhi_tail`, `coi_vecmPhi_sum`, `coi_vecmPhi_varOne`, `coi_vecmPhi_zeta`, `coi_vecmPhi_one`; instance `theorem_16_18_instance` (D6); VAR(∞) case not formalised |
| p. 582 | multi-cointegration remark | not formalised (narrative) |

## §16.18 Role of intercept and trend (pp. 582–583) — `Cointegration`

| Source | Claim | Lean |
| --- | --- | --- |
| Trend Model 1 | no deterministic terms | specification only (used in `theorem_16_22_scalar`) |
| Trend Model 2 | restricted intercept `α(β'Y + µ)` = intercept `αµ` | `coi_trend_model2` |
| Trend Model 3 | unrestricted intercept: levels = trend + unit root | not formalised (narrative) |
| Trend Model 4 | restricted trend `α(β'Y + µt)` | `coi_trend_model4` |
| Trend Model 5 | unrestricted trend ⇒ quadratic trend in levels | `coi_trend_model5` |

## §16.19 Cointegrating regression (pp. 583–586)

| Source | Claim | Lean |
| --- | --- | --- |
| (16.21)–(16.22) | cointegrating regressions with intercept / trend | not formalised (only used by Theorems 16.19–16.20) |
| **Thm 16.19** | `n(β̂ − β) →d (∫XX')⁻¹(∫X dB₁ + Σ₂₁ + Λ₂₁)`, superconsistency | not formalised: the vector FCLT and `∫B₂ dB₁` are now available (`theorem_16_6_vec`), but the theorem assumes the mixing conditions of Theorem 16.4 (not formalised), whose `Λ₂₁` term needs the vector Theorem 16.7; the MDS special case (`Λ₂₁ = 0`) with demeaning is not carried out |
| pp. 584–585 | FM-OLS, DOLS | not formalised (narrative) |
| **Thm 16.20** | Engle–Granger ADF with `p → ∞`, `p³/n → 0` | not formalised: an ADF regression with a lag order growing with `n` (Said–Dickey) on first-stage spurious-regression residuals; cited by Hansen to Phillips–Ouliaris (1990) |
| Table 16.3, p. 586 | EG critical values, interest-rate example | out of scope (numerical table, empirical) |
| proof p. 597 | proof of Thm 16.19 | not formalised (as Thm 16.19) |

## §16.20 VECM estimation (pp. 586–588) — `Johansen`, `Cointegration`

| Source | Claim | Lean |
| --- | --- | --- |
| (16.23) | VECM ⇔ levels VAR | `coi_vecm_iff_var` |
| **Thm 16.21** | `β̂` = first `r` generalised eigenvectors, normalised `β'(Û₁'Û₁/n)β = I_r` | `theorem_16_21_argmin`, `joh_normalisation`, `joh_geneig_scale`, `joh_rrS_smul`, `joh_rrLogLik_smul` (HAN11 `theorem_11_7_argmin`) |
| **Thm 16.21** | MLE minimises `det Σ̂(β)` | `theorem_16_21_min` (HAN11 `theorem_11_7_min`) |
| **Thm 16.21** | maximised log likelihood `ℓ_n(r)` | `theorem_16_21_loglik` (HAN11 `theorem_11_7_loglik`); printed constant and `det`: `theorem_16_21_printed_const_false`, `theorem_16_21_printed_det_false` (corrections 8); instance `joh_instance` (`joh_U0`, `joh_U1`) |
| p. 586 | concentration on the lagged differences (FWL) | not restated (as in HAN11) |
| p. 587 | `α̂`, `Γ̂`, `â` by least squares given `β̂` | not restated (HAN11) |
| p. 587 | asymptotic normality of the estimated coefficients | not formalised (cited by Hansen to Johansen 1995) |
| Tables 16.4–16.5 | interest-rate VECM | out of scope (empirical) |

## §16.21 Testing for cointegration in a VECM (pp. 588–591) — `Johansen`, `DickeyFuller`

| Source | Claim | Lean |
| --- | --- | --- |
| (16.24) | VECM with `Π` | `coi_vecm_iff_var`, `coi_vecmPhi_varOne` (`Π = −Φ(1)`) |
| p. 588 | `LR(r) = −nΣ_{j>r}log(1 − λ̂_j)` | `joh_LR`, `joh_LR_nonneg` |
| **Thm 16.22** | `LR(r) →d tr[∫dW X'(∫XX')⁻¹∫X dW']`, trend models 1–4 | `r = 0`, Trend Model 1, no lagged differences, any `m`, trace form `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) ⇒ tr[∫dW W'(∫WW')⁻¹∫W dW']`: `theorem_16_22_trace` (`vurTrace`, `vur_trace_eq`, `vur_trace_limit_eq`, `vur_S00_tendsto`); instance `vins_theorem_16_22_trace`; scalar `m = 1` LR itself: `theorem_16_22_scalar`, `dfh_lam`, `dfh_lam_nonneg`, `dfh_LR0`, `dfh_nlam` (HAY9 `df_rho_generic`) (D15); `r > 0` and Trend Models 2–4 not formalised (Johansen's analysis of the stationary eigen-directions; cited by Hansen to Johansen 1995) |
| Tables 16.6–16.9, pp. 588–591 | critical values; interest-rate tests | out of scope (numerical tables, empirical) |
| proof p. 597, sketch | `−n log(1 − λ) ≃ nλ` | `joh_log_approx` |
| (16.30), p. 598 | determinantal equation in the limit | `r = 0`: the trace of the limiting eigenvalue matrix, `theorem_16_22_trace`; general `r` not formalised |

## §16.22 Technical proofs (pp. 592–598)

| Source | Claim | Lean |
| --- | --- | --- |
| Thm 16.1, (16.25) | equicontinuity | not followed; `theorem_16_1` from MT `martingale_fclt` |
| Thm 16.7 | | `theorem_16_7` (see §16.8) |
| Thm 16.8, (16.26) | | `sti_riemann_self`, `sti_qv_tendsto`, `theorem_16_8` |
| Thm 16.10 | | `theorem_16_10` |
| Thm 16.12, (16.27) | | `cov16_block_bound`, `trd_eventually_modulus_le`, `theorem_16_12` |
| Thm 16.17, (16.28)–(16.29) | `D(z)`, `H_η`, VAR for `(β'Y, β⊥'ΔY)` | `coi_D1`, `coi_D1_eq`, `coi_partitioned`, `coi_part3_Dz` (corrected relation), `coi_part3_Dz_printed_false` (corrections 9); inversion of `D(L)` (16.29) not formalised (D7); minor slips corrections 11 |
| Thm 16.18 | Hansen's proof via `D(z)` | not followed; `theorem_16_18` from HAY10 `granger_var` (corrections 11, D6) |
| Thm 16.19 | | not formalised |
| Thm 16.22, (16.30) | sketch | scalar: `theorem_16_22_scalar`, `joh_log_approx` |

## §16.23 Exercises (pp. 599–600) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 16.1(a) | `E S_t = 0`, `var S_t = tσ²` | `exercise_16_1_a_mean`, `exercise_16_1_a_var`, `ex16_cross`, `ex16_walk_cross` |
| Ex 16.1(b) | standardised `Y_t` not stationary | `ex16_stdWalk`, `exercise_16_1_b_moments`, `exercise_16_1_b_cov`, `exercise_16_1_b_not_stationary` |
| Ex 16.1(c) | limit of `Y_{⌊nr⌋}` | `exercise_16_1_c` (`N(0, 1)` for each fixed `r > 0`; the joint/functional limit over `r ∈ [δ, 1]` not stated) |
| Ex 16.2 | BN decomposition of an MA(2) | `exercise_16_2`, `exercise_16_2_path`, `exercise_16_2_coeff` (HAY9 `bnAlpha`, `psiOne`) |
| Ex 16.3(a) | `Y_t` is I(1) | `exercise_16_3_a` |
| Ex 16.3(b) | `n^{−1/2}Y_{⌊nr⌋} ⇒ σW` | `exercise_16_3_b` (D16) |
| Ex 16.4(a) | `Y_t` stationary and I(0) | `exercise_16_4_a` |
| Ex 16.4(b) | `ΔY_t` stationary, not I(0) | `exercise_16_4_b`, `ex16_dg`, `ex16_dg_neg`, `ex16_diff_eq`, `ex16_diff_cov` (F5 `eq_6_1_2`); instance `ex16_gaussian_wn` (D16) |
| Ex 16.5 | cointegrating vector `(2, −1)'` | `exercise_16_5`, `exercise_16_5_stationary` (F5 `stat_randomSample`) |
| Ex 16.6 | reconcile `N(0, 1 − α²)` with Thm 16.9 | `exercise_16_6_a`, `ex16_gaussian_degenerate`, `exercise_16_6_b` |
| Ex 16.7 | VECM(1) ⇒ `Z_t = β'Y_t` AR(1) | `exercise_16_7` |
| Ex 16.8 | "t = 2, reject" | `exercise_16_8` (corrections 12) |
| Ex 16.9 | CI `[0.82, 0.98]` | `exercise_16_9` (arithmetic; the conceptual error is the failure of normality under a unit root, Thm 16.9) |
| Ex 16.10 | detrended ADF = −2.5 with critical value −1.9 | `exercise_16_10` |
| Ex 16.11 | non-rejection ≠ unit root | `exercise_16_11` |
| Ex 16.12–16.14 | FRED-MD unit-root, KPSS, Johansen tests | not formalised (empirical) |

## Non-vacuity — `Instances`

| Source | Claim | Lean |
| --- | --- | --- |
| Thms 16.1, 16.5–16.11, 16.15 | hypotheses satisfiable (ℕ-indexed MDS) | `ins16_P`, `ins16_gauss_moments`, `ins16_randomSample`, `ins16_gaussian_mds` (F5 `mds_of_iid`, `erg_randomSample`) |
| Thm 16.3 | hypotheses satisfiable (ℤ-indexed, `e_i = ε_{i+1}`) | `ins16_Q`, `ins16_shift_randomSample`, `ins16_gaussian_mds_int` (F5 `as_iid_int`) |
| Thms 16.1, 16.3, 16.9 | applied to i.i.d. `N(0, 1)` | `ins16_theorem_16_1`, `ins16_theorem_16_3` (AR(1) weights `φ^j`), `ins16_theorem_16_9` |

## Vector limit theory (no separate book items) — `VectorPaths`, `VectorFCLT`, `VectorStochInt`, `VectorStochIntLimit`, `VectorGram`, `VectorUnitRoot`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 550 | FCLT = fidi convergence + tightness, vector case | `vfcFidi`, `vfc_ext_of_evalFinset`, `vfc_ext_of_fidi` (uniqueness), `vfc_isTight_pi` (product tightness), `vfc_tendstoInDistribution_of_tight_of_fidi` (Prokhorov) |
| p. 551 | `B = Σ^{1/2}W` | `vfcWiener`, `vfcLin`, `vfc_lin_apply`, `vfc_fidi_lin`, `vfc_sum_bmVar`, `vfc_var_nonneg`, `vfc_fidi_law`, `vfc_lin_mul` |
| proof of Thm 16.1 | fidis and negligible jumps | `vfc_fidi_clt`, `vfc_max_small`, `vfc_fidi_psp_sub_le`, `vfc_fidi_psp_sub_tendsto`, `vfcPsp`, `vfcCov` |
| §16.8 | `∫W dW'` | `vsi_integral_eval_mul`, `vsi_integral_incr_mul`, `vsiIncr`, `vsi_integral_incr_sq`, `vsi_integral_abs_incr_le`, `vsi_ae_summable`, `vsiIto`, `vsi_ito_dyadic` |
| Billingsley Thm 3.2 | approximation theorem | `vsl_abs_integral_lip_sub_le`, `vsl_tendstoInDistribution_of_approx` |
| §16.16, §16.21 | a.s. invertibility of `∫WW'` (used implicitly) | `vgr_span_null` (finite-dimensional subspaces are Wiener-null), `vgr_depSet_null`, `vgr_ae_det_ne_zero`, `vgr_ae_det_lin_ne_zero` |
| §16.16 | `(S_n, n⁻¹ΣS e', n⁻²ΣSS') ⇒ (B, ∫B dB', ∫BB')` | `vur_moments_tendsto`, `vur_SS_sub_tendsto`, `vur_cross_sub_le` |
| non-vacuity | i.i.d. `N(0, I_m)` errors | `vins_hyps`, `vins_theorem_16_1_vec`, `vins_theorem_16_6_vec`, `vins_theorem_16_16_p1`, `vins_theorem_16_22_trace` (`VectorInstances`); `theorem_16_3_vec` reduces to `theorem_16_1_vec` for `Θ(L) = I` |
