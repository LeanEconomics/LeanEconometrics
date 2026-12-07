# Source map: Hansen Chapter 14, Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 14,
pp. 444–511, with Exercises 14.1–14.22. Lean names without prefix are in `Hansen.TimeSeries`
(modules in `HANTimeSeries/`). "F5" is `Econometrics.ErgodicStationary`
(`Foundations/ErgodicStationary`), which already proves most of §§14.4–14.11, 14.14–14.27 and
14.34–14.35 under the Hansen numbering (its source map has the details; proposal decision 4: the
results are cited, not re-proved). "F4" is `Econometrics.Asymptotics`, "HAY2"
`Hayashi.LargeSampleTheory`, "HAY6" `Hayashi.SerialCorrelation`, "HAN7"
`Hansen.AsymptoticLeastSquares`. Departures and printed errors: [corrections](corrections.md).

Dependencies used: F5 (`IsStrictlyStationary`, `IsErgodicProc`, `procLaw`, `tshift`,
`measurePreserving_tshift`, `erg_abs_sub_inter_preimage_le`, `erg_abs_measureReal_sub_le`,
`theorem_14_1`, `theorem_14_5`, `theorem_14_23`, `stat_identDistrib`, `stat_restrict`,
`erg_restrict`, `covstat_of_stationary`, `autocov`, `autocorr`, `eq_2_2_2`, `eq_6_1_2`,
`eq_6_1_16`, `eq_6_1_17`, `eq_6_1_20`, `prop_6_1_b`, `maInf`, `filtInv`, `arLag`, `IsStableAR`,
`gordinInfo`, `gordin_info_le`, `prop_6_10`, `centLift`, `l2One`, `linproc_*`, `pastSpan`,
`projErr`, `proj_complete`, `IsMDS`, `IsMDSVec`, `mds_mul_predictable`, `as_iid_int`,
`as_gaussian_iid`, `as_gaussian_whiteNoise`); F4 (`sampleMean`, `mulVecE`); HAY2 (`olsB`, `olsErr`,
`olsG`, `sigmaXX`, `avar`, `OLSAssumptions`, `prop_2_1_a`, `ols_asymp_normal`,
`ols_review_2_3_5`, `eq_2_9_6`); HAN7 (`projCoef`, `setup_g_integrable`, `setup_err_memLp`,
`setup_coord_memLp`, `setup_holder_four`); Mathlib (conditional expectation pull-out
`condExp_mul_of_stronglyMeasurable_left`, `integral_condExp`, `indep_iSup_of_disjoint`,
Hölder `integral_mul_le_Lp_mul_Lq_of_nonneg`, `exists_measure_symmDiff_lt_of_generateFrom_isSetRing`,
`MonotoneOn.integral_le_sum`, `integral_rpow`, `Matrix.posDef_gram_of_linearIndependent`,
`memLp_id_gaussianReal'`).

## §§14.1–14.11 (pp. 444–457)

| Source | Claim | Lean |
| --- | --- | --- |
| §§14.1–14.3 | introduction, FRED examples, growth rates `Q_t ≃ 100Δlog Y_t` | not formalised (empirical, approximations) |
| Def 14.1, p. 448 | covariance stationarity, `Γ(−k) = Γ(k)'`, `ρ(k)` | F5 `IsCovStationary`, `IsCovStationaryVec`, `eq_2_2_1`, `eq_2_2_2`, `autocorr` |
| Def 14.2, p. 448 | strict stationarity | F5 `IsStrictlyStationary`, `isStrictlyStationary_iff_isStationary` |
| Thm 14.1 | i.i.d. ⇒ strictly stationary | F5 `theorem_14_1` |
| Examples 14.1–14.6, 14.9 | (non)stationary examples | F5 `stat_comp_future`, `stat_const`, `stat_neg_one_pow_mul`, `stat_not_id`, `stat_not_neg_one_pow`, `stat_not_cos` (F5 correction 2), `mds_randomWalk_not_stationary` |
| Examples 14.7–14.8 | `√t e_t`, `e_t + t^{−1/2}e_{t−1}` not stationary | not formalised (open: variance argument as in F5 `mds_randomWalk_not_stationary`) |
| Thm 14.2 | `φ(Y_t, Y_{t−1}, …)` strictly stationary | F5 `theorem_14_2` |
| Def 14.3, Thm 14.3 | a.s. convergence of `Σ a_jY_{t−j}` | F5 `asFilt`, `theorem_14_3` |
| Thms 14.4–14.6 | ergodicity of i.i.d., of transformations, of filters | F5 `theorem_14_4`, `theorem_14_5`, `theorem_14_6` |
| Thm 14.7 | Cesàro mean of autocovariances `→ 0` | F5 `theorem_14_7` |
| Thm 14.8 | ergodic ⇔ (14.5) (cited) | F5 `theorem_14_8` (proved there) |
| Thm 14.9, (14.6)–(14.9) | ergodic theorem; `var(Ȳ)` formula | F5 `theorem_14_9`, `ergthm_L1`, `ergthm_tendstoInMeasure`, `eq_14_8` |
| §14.9 | information sets, iterated expectations | Mathlib `condExp_condExp_of_le`, `condExp_mul_of_stronglyMeasurable_left` |
| Def 14.4, Thm 14.10 | MDS, serially uncorrelated | F5 `IsMDS`, `theorem_14_10` |
| (14.11), p. 455 | `u_tu_{t−1}` is an MDS; `cov(e_t², e_{t−1}²) = 2` | MDS: F5 `mds_review_2_2_7`; the value `2` not formalised (Gaussian fourth moments; open) |
| p. 456 | `u_t + u_{t−1}u_{t−2}` white noise, not MDS | not formalised (open) |
| Def 14.5 | homoskedastic MDS | F5 `IsHomoskedasticMDS` |
| p. 456 | Student-t homoskedastic non-independent MDS | not formalised (Student t with random degrees of freedom; remark) |
| Thm 14.11 | MDS CLT | F5 `theorem_14_11` (F5 correction 8) |

## §14.12 Mixing (pp. 457–459) — `Mixing`, `MixingInequalities`, `MixingErgodic`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.13) | `α(A, B) = |P[A ∩ B] − P[A]P[B]|` | `mixDisc`, `mix_disc_le_one` |
| p. 457 | `ℱ_{−∞}^t`, `ℱ_t^∞` | `pastSigma`, `futSigma`, `mix_measurable_past`, `mix_measurable_fut` |
| p. 457 | strong mixing coefficients `α(ℓ)` | `alphaMix`, `mix_le_alphaMix`, `mix_alphaMix_nonneg`, `mix_alphaMix_le`, `mix_alphaMix_le_one`, `IsAlphaBound`, `mix_isAlphaBound_alphaMix` |
| p. 458 | strong mixing `α(ℓ) → 0` | `IsStrongMixing` |
| p. 458 | mixing ⇒ ergodic | `mix_ergodic` (corrections 9) |
| p. 458 | rate and summation conditions; β-mixing | definitions; β-mixing not formalised (only defined in the text, not used) |
| Thm 14.12 | `α_X(ℓ) ≤ α_Y(ℓ − q)`; same summation and rate conditions | `theorem_14_12`, `theorem_14_12_summable`, `theorem_14_12_rate`, `mixWindow` (corrections 8) |
| Thm 14.13.1 | `|cov(X_{t−ℓ}, Z_t)| ≤ 4C₁C₂α(ℓ)` | `theorem_14_13_1`; σ-field form `mix_cov_bdd_le` (with `mix_cov_sign_le`, `mix_abs_cov_le_condExp`, `mix_integral_abs_condExp`) |
| Thm 14.13.2 | Davydov `8‖X‖_r‖Z‖_qα^{1−1/r−1/q}` | `theorem_14_13_2`; σ-field form `mix_cov_Lr_Lq`, `mix_cov_Lr_Lq_pos` |
| Thm 14.13.3 | `E|E(Z_t | ℱ_{−∞}^{t−ℓ})| ≤ 6‖Z‖_rα^{1−1/r}` | `theorem_14_13_3`; σ-field form `mix_condExp_L1` |
| (14.72)–(14.73), pp. 502–503 | proof steps | `mix_cov_bdd_le`, `mix_cov_bdd_Lr` (corrections 7) |
| — | mean-square form `‖E(Z | ℱ)‖₂ ≤ 8‖Z‖_rα^{1/2−1/r}` | `mix_condExp_L2` (used for 14.15) |
| Thm 14.14 | i.i.d. ⇒ strong mixing and ergodic | `theorem_14_14`, `theorem_14_14_alpha`, `theorem_14_14_mixing` |

## §14.13 CLT for correlated observations (pp. 459–460) — `MixingCLT`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.14)–(14.16) | `var[S_n]` formulas and Cesàro limit | F5 `eq_14_8`, `eq_6_5_2`, `prop_6_8_b`, `vlin_prop_6_8_b` |
| p. 460 | `Σ‖Γ(ℓ)‖ ≤ 8(E‖u‖^r)^{2/r}Σα(ℓ)^{1−2/r}` | `eq_14_17_bound` (scalar) |
| (14.17) | long-run variance converges | `eq_14_17` (Hansen's condition) |
| Thm 14.15 | mixing CLT | `theorem_14_15` (scalar; summability `Σα^{1/2−1/r}`, corrections 6); instance `theorem_14_15_instance`; vector form HAN15 `mclt_vector` |
| pp. 504–505 | proof via MDS approximation (14.74)–(14.78) | replaced by Gordin's CLT (F5 `prop_6_10`) with `mix_gordin_bound`, `mix_gordinInfo_le`, `mix_sqrt_sub_le`, `mix_strongMixing_of_summable` |

## §§14.14–14.21 (pp. 460–466)

| Source | Claim | Lean |
| --- | --- | --- |
| Thm 14.16, (14.18)–(14.19) | projection on the past, white-noise errors | F5 `theorem_14_16` (constancy of `σ²` and strict stationarity of `e_t`: not formalised, F5 correction 21) |
| Def 14.6 | white noise | F5 `IsWhiteNoise` |
| Thms 14.17–14.18 | Wold decomposition | not formalised (Hansen sketches and cites Brockwell–Davis Thm 5.7.1; as in F5) |
| Def 14.7 | lag operator | F5 `linFilt`, `filtConv` |
| Thm 14.19 | AR(∞) representation (Wiener–Masani) | not formalised (cited by Hansen to Politis–McElroy Cor 6.1.17; its hypotheses are on the Wold coefficients, whose existence is itself not formalised) |
| §14.20, p. 465 | MA(1), MA(q) moments and autocorrelations | `eq_maq_autocov`, `eq_maq_rho`, `maqProc` (from F5 `eq_6_1_2`) |
| p. 465 | MA(q) strictly stationary and ergodic | F5 `theorem_14_6` (finitely supported coefficients) |
| §14.21 | MA(∞) moments | F5 `prop_6_1_b`; `exercise_14_7` |

## §§14.22–14.27 (pp. 466–476) — `AR2`

| Source | Claim | Lean |
| --- | --- | --- |
| Thm 14.20, (14.30) | geometric series, `(1 − α₁z)⁻¹` | F5 `eq_6_1_20`; Mathlib `tsum_geometric_of_lt_one` |
| Thm 14.21, (14.26)–(14.27) | AR(1) stationary ergodic representation | F5 `theorem_14_21` |
| p. 468 | AR(1) moments, `ρ(k) = α₁^k` | F5 `eq_6_2_5` |
| (14.29), p. 469 | invertibility of `1 − α₁z` | F5 `eq_6_1_20` |
| §14.23 | random walk `var Y_t = tσ²`, not stationary | F5 `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |
| §14.23 | explosive AR(1) | narrative; Hayashi Ch 6 `eq_6_2_3`, `eq_6_2_4` (forward solution) |
| (14.32) | Samuelson model, stationary for `0 ≤ b < 1`, `0 ≤ d ≤ 1` | `eq_14_32_stationary` |
| (14.33) | companion matrix, `det(A − λI) = λ² − λα₁ − α₂` | `eq_14_33_det` |
| (14.34)–(14.37), proof p. 506 | eigenvalues inside unit circle ⇔ triangle | `theorem_14_22_iff`, `ar2_triangle_of_roots`, `ar2_roots_of_triangle`, `ar2_isStableAR_iff`, `ar2_sum`, `ar2Coef` |
| p. 473 | real eigenvalues iff `b ≥ 4d/(1 + d)²` | `samuelson_real_iff` (`b > 0`); printed `b ≥ 0` false: `samuelson_real_printed_false` (corrections 5) |
| Thm 14.22 | AR(2) absolutely convergent, stationary, ergodic | `theorem_14_22` (via F5 `theorem_14_23`) |
| (14.38)–(14.41), Thm 14.23 | AR(p) | F5 `theorem_14_23` |
| proof p. 506 | companion eigenvalues are reciprocal roots (general `p`) | not formalised (`p = 2`: `eq_14_33_det`, `ar2_isStableAR_iff`; F5 correction 37) |
| Thm 14.24 | `|b_j| ≤ (j + 1)^pλ^j` | F5 `theorem_14_24` |
| §14.26 | IRF recursion `b_j = α₁b_{j−1} + ⋯ + α_pb_{j−p}`; (14.42) `b_j = S'A^jS` | F5 `eq_6_1_16`, `eq_6_1_17`; companion form F5 `varCompanion`, `var_psi_succ` |
| p. 476 | `IRF_j = σb_j` | definition (scaling), not formalised |
| Thm 14.25, (14.43) | ARMA stationary ergodic, `b_j = O(j^pβ^j)` | F5 `theorem_14_25` |
| §14.27 | ARIMA | definition only, not formalised |
| Thm 14.26, (14.44) | mixing of linear processes (Pham–Tran) | not formalised (cited by Hansen; needs density-smoothness coupling arguments beyond the chapter) |

## §§14.29–14.42 (pp. 477–493) — `Estimation`, `Exercises`, `Trends`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 478 | MA(1) `θ` and `1/θ` give the same `ρ(1)`; `θ = 1/2`, `ω = 2`: `2/5` | `ma1_rho_inv`, `ma1_rho_example` |
| p. 478 | MA(2): inverting a factor leaves `ρ(1)`, `ρ(2)` unchanged | `ma2_rho_inv` |
| p. 479 | ARMA(1,1) cancelling roots, `α = −θ` ⇒ `Y_t = e_t` | `arma11_cancel` |
| (14.45)–(14.46) | AR(p) regression, projection coefficient | `arRegX`, `arRegY`; HAN7 `projCoef` |
| Thm 14.27 | true AR(p) with `σ² > 0`: `Q > 0` | through Thm 14.28 when `Y_t` is not purely deterministic; MDS errors: the projection error is `e_t ≠ 0`, HAN15 `tsc_ar_projErr` (module `TimeSeriesCompletions`), then `theorem_14_28`; i.i.d. errors: HAY6 `arest_sigmaXX_posDef` |
| Thm 14.28, proof p. 507 | non-deterministic ⇒ `Q > 0` | `theorem_14_28`, `ts_linearIndependent_lags`, `tsRegL2`, `ts_regL2_ae`, `ts_sigmaXX_gram`, `ts_regL2_linearIndependent` (corrections 10) |
| (14.47), Thm 14.29 | `α̂ →p α`, `σ̂² →p σ²` | `theorem_14_29`, `ts_ar_stat_erg`, `ts_arRegX_memLp`; instance `theorem_14_29_instance`, `inst_gaussian_projErr` |
| Thm 14.30 | AR(p) with MDS errors: `√n(α̂ − α) →d N(0, Q⁻¹ΣQ⁻¹)` | HAN15 `theorem_14_30` (module `TimeSeriesCompletions`; general form `tsc_ar_mds`; Minkowski `tsc_asFilt_memLp`; `Q > 0` via `tsc_ar_projErr`), from `theorem_14_35_mds`; i.i.d. errors: HAY6 `prop_6_7` |
| Thm 14.31, p. 482 | homoskedastic: `V⁰ = σ²Q⁻¹`; AR(1) `1 − α₁²` | MDS form: HAN15 `theorem_14_31`, `tsc_ar_mds_homoskedastic` (module `TimeSeriesCompletions`); i.i.d. errors: HAY6 `prop_6_7`, `review_6_4_1_a` |
| Thm 14.32 | misspecified AR under mixing | HAN15 `theorem_14_32` (module `TimeSeriesCompletions`, via HAN15 `mclt_vector`; condition `Σα^{1/2−2/r}`, non-determinism added: HAN15 corrections D8) |
| (14.48), Thm 14.33 | `V̂ →p V`, `t`-ratios | F5 `theorem_14_33` (corrected, F5 correction 33; corrections 1); `t`-ratio not formalised (open) |
| §14.35, (14.49)–(14.50) | `Ω̂_M`, Newey–West, PSD | F5 `eq_14_49`, `eq_14_49_consistent`, `eq_14_50`, `nw_posSemidef_hansen`, `nw_hansen_omega_one` |
| Thm 14.34 | Newey–West consistency, `M³/n = O(1)` | F5 `theorem_14_34` under a summable fourth-order dependence bound; deriving that bound from α-mixing is not formalised (open: needs fourth-order cumulant bounds; pairwise Davydov bounds on `cov(u_tu_{t−i}, u_{t−d}u_{t−d−i})` are not uniform in `i`) |
| (14.51) | Andrews' rule | not formalised (numerical rule) |
| §§14.36–14.38 | tests of no serial correlation, omitted serial correlation, AIC | algebra of AR(p)·AR(q) composition: `exercise_14_12`, F5 `eq_6_1_13`; test procedures and AIC not formalised (procedures) |
| §14.39, §14.43, Tables 14.1–14.3 | illustrations | not formalised (empirical) |
| (14.54)–(14.55), Thm 14.35 | time-series regression: unique `β`, consistency, (14.56) | `theorem_14_35`, `ts_olsAssumptions`, `theorem_14_35_mds`, `ts_g_memLp_two` (corrections 11); mixing alternative: HAN15 `theorem_14_35_mixing` (module `TimeSeriesCompletions`) |
| §14.41 | static, DL, AR-DL models, long-run multiplier | definitions (special cases of (14.54)); not formalised separately |
| §14.42, Thm 14.36 | `n^{−1−r}Σ t^r → 1/(1 + r)` | `theorem_14_36`, `trend_lower`, `trend_upper`, `trend_sum_eq` (corrections 12) |
| p. 492 | `n^{−2}Σt → 1/2`, `n^{−3}Σt² → 1/3` | `theorem_14_36_one`, `theorem_14_36_two` |
| p. 493 | trend design matrix `→ [[1, 1/2], [1/2, 1/3]]`; `n^{1/2}`, `n^{3/2}` rates | F4 `eq_2_12_9`, `eq_2_12_10`, `eq_2_12_11`; HAY2 `prop_2_11` (i.i.d. errors); the mixing-error `O_p(1)` claim not formalised |
| §14.44 | Granger causality as zero restrictions | definition (`β_j = 0`); not formalised separately |
| §§14.45–14.46 | tests, time-series bootstrap | not formalised (procedures; no theorem stated) |

## Technical proofs (§14.47, pp. 499–507)

| Source | Lean |
| --- | --- |
| Thms 14.2, 14.3, 14.5, 14.7, 14.9, 14.11 | F5 (see above) |
| Thm 14.13 | `mix_cov_bdd_le`, `mix_cov_bdd_Lr`, `mix_cov_Lr_Lq`, `mix_condExp_L1` |
| Thm 14.15 | `theorem_14_15` (different route, corrections 6) |
| Thm 14.17 | not formalised (Wold) |
| Thms 14.22–14.24 | `theorem_14_22_iff`; F5 `theorem_14_23`, `theorem_14_24` |
| Thm 14.27 | the argument is `ts_linearIndependent_lags` (Thm 14.28 form) |

## Exercises (pp. 508–511) — `Exercises`, `AR2`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 14.1 | `γ̂(k) →p γ(k)`, `ρ̂(k) →p ρ(k)` | F5 `ergthm_autocov`, `ergthm_autocorr` (corrections 2) |
| Ex 14.2 | `X_{t−1}e_t` is an MDS | F5 `mds_mul_predictable` |
| Ex 14.3 | `e_t² − σ_t²` is an MDS | F5 `mds_sq_sub_condExp` |
| Ex 14.4 | CLT for `e_t² − σ_t²`, `v² = E e⁴ − E σ_t⁴` | not formalised (open: needs strict stationarity of `σ_t²`, a fixed function of the past, then F5 `theorem_14_11`) |
| Ex 14.5 | stochastic volatility: MDS information set; stationary ergodic for `|β| < 1` | not formalised (open) |
| Ex 14.6 | MA(1) `ρ(1) = θ/(1 + θ²)` | `exercise_14_6` |
| Ex 14.7 | MA(∞) `ρ(k)` | `exercise_14_7`; printed form `exercise_14_7_printed_false` (corrections 3) |
| Ex 14.8 | random walk, `var Y_t = t`, not stationary | F5 `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |
| Ex 14.9(a) | AR(1) IRF `b_j = α₁^j` | `exercise_14_9_a` |
| Ex 14.9(b)–(c) | plug-in `α̂₁^j`, delta-method CI | not formalised (the delta method is F4 `theorem_6_8`; derivative `jα^{j−1}`) |
| Ex 14.10(a) | AR(2) IRFs `b₁, …, b₄` | `exercise_14_10_a`; printed model `exercise_14_10_printed` (corrections 4) |
| Ex 14.10(b)–(c) | plug-in `b̂₂`, delta-method CI | not formalised (F4 `theorem_6_8` with gradient `(2α₁, 1)`) |
| Ex 14.11 | the two AR forms coincide, `μ = α₀/α(1)` | `exercise_14_11`, `exercise_14_11_mu`; F5 `prop_6_4_b` |
| Ex 14.12 | `γ(L) = β(L)α(L)` of order `p + q` | `exercise_14_12`; F5 `eq_6_1_13` |
| Ex 14.13 | `e_t + u_t + θu_{t−1}` is MA(1); `ψ(θ)`; `θ = 1`: `ψ = (3 − √5)/2` | `exercise_14_13_b`, `exercise_14_13_c` (corrections 14) |
| Ex 14.14 | AR(1) plus noise is ARMA(1,1) | not formalised (open) |
| Ex 14.15 | Gaussian AR(1) stationary law | not formalised (open: needs closure of Gaussian laws under a.s. limits of independent sums) |
| Ex 14.16 | GMM on `(μ, σ_Y², κ)` not identified | `exercise_14_16` (corrections 15) |
| Ex 14.17 | `Y_t = Y_{t−1}^αu_t^{1−α}`: condition and explicit form | not formalised (open: log-AR(1), F5 `theorem_14_21` with `e_t = (1 − α)log u_t`) |
| Ex 14.18–14.22 | FRED-QD/MD empirical exercises | not formalised (empirical) |

## Deferred (proposal decision 6)

None of Hansen Chapter 14 is on the DEFERRED list; α-mixing inequalities and the mixing CLT are
IN (proved: Theorems 14.12–14.15, with the departure of corrections 6). Thms 14.8 (proved in F5),
14.19 and 14.26 are cited results in the book.
