# F5 Ergodic Stationary Processes, in Lean

This is the `Foundations/ErgodicStationary` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It is the
shared time-series layer for the formalisations of Fumio Hayashi, *Econometrics* (Princeton
University Press, 2000) and Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022;
cited by the manuscript's pages). Run the commands below from this directory.
[Return to the library index](../../README.md).

All four passes of F5 are done. Pass 1 covers Hayashi's §2.2 (Fundamental Concepts in
Time-Series Analysis, pp. 97–108, with Review Questions 2.2.1, 2.2.3 and 2.2.5–2.2.9) and
Hansen's §§14.4–14.11 (stationarity, transformations, ergodicity, the ergodic theorem, martingale
difference sequences and the MDS CLT, pp. 448–457, with Exercises 14.1–14.3). Stationarity is
defined for processes indexed by `ℕ` or `ℤ` and linked to the measure-preserving shift on path
space, building on Miao's `IsStationary`, `IsErgodicProcess` and `theorem_4_2_2`
(DynamicProgramming `EconomicDynamics/ErgodicTheory`). The ergodic theorem is glued onto
Meyn–Tweedie's Birkhoff theorem `ae_tendsto_birkhoffAverage_of_ergodic`, and Billingsley's CLT
(Hansen Theorem 14.11) onto Meyn–Tweedie's `martingale_clt`. Pass 2 covers Hayashi's §§6.1–6.3
and 6.5 (linear processes, filters, ARMA processes, sample means of serially correlated
processes, pp. 365–406, with the Analytical Exercises and Review Questions on these topics) and
Hansen's §§14.6 and 14.14–14.27 (convergent series, projection on the past, linear processes,
AR(1), AR(p), ARMA, pp. 450, 460–476). Filters are formal power series acting on
covariance-stationary processes through `L²(P)`; Hayashi's Propositions 6.1–6.5, whose proofs
the book defers to Fuller and Hannan, are proved, including existence and uniqueness of the
covariance-stationary ARMA solution, Hansen's coefficient bound `|b_j| ≤ (j+1)^p λ^j`, the
ergodicity of `ℤ`-indexed i.i.d. sequences and of MA(∞) processes they drive, Hayashi's
Proposition 6.8 with Kronecker's lemma, and the CLT for MA(∞) processes (Proposition 6.9, by a
martingale approximation and Billingsley's CLT). Hansen's Theorem 14.16 is proved for the
projection on the closed span of the past. The departures are recorded in
[corrections](docs/corrections.md): among them, Hayashi's definition of ergodicity (p. 101) is a
mixing condition; Hayashi's footnote 1 on p. 368 wrongly says absolute summability is needed for
Proposition 6.1(b) (it holds under square summability; (c) does fail, with a Lean
counterexample); the AR(1) illustration on p. 374 needs `b = |φ|`. Pass 3 proves Gordin's
CLT (Hayashi's Proposition 6.10, which the book cites to Gordin and White): for an ergodic
stationary process under Gordin's conditions the autocovariances are absolutely summable and
`√n ȳ →d N(0, Σ_j γ_j)`. The proof represents conditional expectations as orthogonal projections
in `L²(P)`, shows that they are one fixed function of the past at every date (Doob–Dynkin and
shift invariance), and uses the Hannan–Heyde martingale approximation with Billingsley's CLT.
Hayashi's AR(1) example (6.5.4)–(6.5.5), the vector Gordin CLT (6.5.8) by Cramér–Wold, the GMM
long-run variance `S = Σ_j Γ_j` of Assumption 3.5′ (6.6.1)–(6.6.2), the vector MA(∞) (6.3.4),
the multivariate Proposition 6.8 and the VAR(p) companion form (absolutely summable MA(∞)
coefficients under companion stability, via Miao's `hasGeomDecay_of_isStableMatrix`) are also
proved. Not done: the time-invariance of the projection-error variance and the strict
stationarity of the projection errors (Hansen Theorem 14.16), the Wold decomposition, the
determinantal form of VAR stability, and matrix filter algebra (6.3.5)–(6.3.7). The
[source map](docs/source-map.md) lists every item. Pass 4 covers the estimation of the
long-run variance, Hayashi §6.6 (pp. 407–412) and Hansen §§14.34–14.35 (pp. 483–485): sample
autocovariances of estimated residuals are consistent for each lag (Hayashi's unproved claim on
p. 408, with the "fourth-moment condition" made explicit), the truncated, Bartlett and
quadratic spectral kernels with their properties (reusing Miao's `gm_bartlett`, `gm_qs`,
`gm_sampleAutocov` and `gm_hac`), the Newey–West estimator is positive semidefinite in every
sample while the truncated-kernel estimator need not be, kernel (HAC) estimators are consistent
with a growing bandwidth (`q(n) → ∞`, `q(n)²/n → 0`) under an explicit dependence condition
(autocovariances of the lag-product processes bounded by one summable sequence), with an i.i.d.
instance showing the hypotheses are satisfiable, Hansen's Theorem 14.34 in that form, the
corrected Hansen Theorem 14.33, and the VARHAC estimator (positive semidefinite by construction;
its population counterpart is the long-run variance of a stable VAR). Neither book proves HAC
consistency; Hansen's α-mixing hypotheses are replaced by the dependence condition (Davydov's
covariance inequality, which would derive it from mixing, belongs to the Hansen Ch 14 project).
The library contains **462 theorems**.

* **Stationarity** (Hayashi pp. 98–99; Hansen Def 14.2, Thms 14.1–14.2): `IsStrictlyStationary`,
  the path-space link (`isStrictlyStationary_iff_map_tshift`, `measurePreserving_tshift`,
  `isStrictlyStationary_tshift_coord`), Hansen's/Miao's window form
  (`isStrictlyStationary_iff_isStationary`), i.i.d. sequences (`theorem_14_1`,
  `stat_randomSample`), functions of the past or future path (`theorem_14_2`, `stat_factor`,
  `stat_comp`, `stat_comp_future`), the `ℕ`-part of a `ℤ`-process (`stat_restrict`) and the
  examples (`stat_const`, `stat_example_2_3`, `stat_neg_one_pow_mul`, `stat_not_id`,
  `stat_not_neg_one_pow`, `stat_not_cos`).
* **Covariance stationarity** (Hayashi pp. 99–101; Hansen Defs 14.1, 14.6): `IsCovStationary`,
  `IsCovStationaryVec`, `autocov`, `autocovMat`, `autocorr`, `IsWhiteNoise`; strict + finite
  variance ⇒ weak (`covstat_of_stationary`, `covstat_vec_of_stationary`), `Γ_{−j} = Γ_j'`
  (`eq_2_2_1`, `covstat_crossCov_lead`), (2.2.2) (`eq_2_2_2`), the band matrix
  (`covstat_toeplitz`), independent white noise (`covstat_whiteNoise_of_iid`).
* **Ergodicity** (Hayashi pp. 101–102; Hansen §14.7, Thms 14.4–14.5): `IsErgodicProc`, its
  equivalence with Miao's definition and with Mathlib's `Ergodic` for the shift
  (`erg_iff_isErgodicProcess`, `erg_iff_ergodic`), functions of ergodic processes
  (`theorem_14_5`, `erg_factor`, `erg_comp`, `erg_comp_future`, `erg_comp_window`), i.i.d. ⇒
  ergodic by Kolmogorov's 0-1 law (`theorem_14_4`, `erg_randomSample`), the `ℕ`-part of a
  `ℤ`-process (`erg_restrict`), a constant series is not ergodic (`erg_not_const`), Hayashi's
  definition (`IsHayashiErgodic`, `erg_of_isHayashiErgodic`, `erg_hayashi_strictly_stronger`).
* **Ergodic theorem** (Hayashi p. 101; Hansen Thms 14.7–14.9, (14.8)): for functions of the path
  (`ergthm_path`, `ergthm_path_L1`), scalars (`ergthm_ae`, `ergthm_L1`, `ergthm_tendstoInMeasure`),
  sample moments (`ergthm_comp`), vectors (`ergthm_vec_ae`, `theorem_14_9`), second and lagged
  moment matrices (`ergthm_second_moment`, `ergthm_lag_moment`), sample autocovariances and
  autocorrelations (`ergthm_autocov`, `ergthm_autocovMat`, `ergthm_autocorr`), Cesàro mixing
  (`theorem_14_8`), the variance of the mean (`eq_14_8`), the mean-square ergodic theorem
  (`varmean_tendsto_sq`) and the Cesàro mean of autocovariances (`theorem_14_7`).
* **Martingale difference sequences** (Hayashi pp. 102–106, RQs 2.2.3, 2.2.5–2.2.8; Hansen Defs
  14.4–14.5, Thm 14.10, Exercises 14.2–14.3): `IsMDS`, `IsMDSVec`, `pastFiltration`,
  `IsHomoskedasticMDS`; mean zero (`mds_integral_eq_zero`), smaller filtrations and the own past
  (`mds_of_le`, `mds_own_past`), no serial correlation (`theorem_14_10`, `mds_vec_uncorrelated`),
  products with independent innovations (`mds_of_indep_mul`, `mds_condExp_sq_indep_mul`,
  `mds_review_2_2_7`), i.i.d. sequences (`mds_of_iid`, `mds_homoskedastic_of_iid`), ARCH(1)
  (`mds_arch_condExp`, `mds_arch_condExp_sq`, `mds_arch_second_moment`, `mds_arch_instance`),
  martingales (`mds_partialSum_martingale`, `mds_of_martingale`, `mds_review_2_2_3`,
  `mds_review_2_2_8`), random walks (`randomWalk`, `mds_randomWalk_martingale`,
  `mds_randomWalk_variance`, `mds_randomWalk_not_stationary`), the hierarchy (2.2.15)
  (`mds_stationary_of_iid`, `mds_whiteNoise`).
* **Billingsley's CLT** (Hayashi p. 106, RQ 2.2.9; Hansen Thm 14.11): `mdsclt_scalar`,
  `theorem_14_11`, `mdsclt_billingsley`, `mdsclt_covMat_eq`, `mdsclt_review_2_2_9`.

* **Filters and lag polynomials** (Hayashi §6.1, pp. 369–375; Hansen Thms 14.20, 14.24):
  `filtConv`, `filtInv`, `arLag`, `arPoly`, `maLag`, `IsStableAR`; (6.1.12)–(6.1.20)
  (`filt_conv_comm`, `filt_summable_conv`, `eq_6_1_14`, `eq_6_1_15a`, `eq_6_1_15b`,
  `eq_6_1_16`, `eq_6_1_17`, `eq_6_1_18'`, `eq_6_1_20`, `filt_inv_one_sub_lag`), Hansen's bound
  (`theorem_14_24`, `filt_inv_coeff_bound`), Proposition 6.3 (`prop_6_3`), Analytical
  Exercise 4(c) (`exercise_6_4_c`), ARMA coefficients (`filt_arma_geom`, `filt_arma_bound`).
* **Linear processes in mean square** (Hayashi §6.1, Props 6.1–6.2, AEs 1–3; Hansen §§14.20–14.21):
  `linFilt`, `centLift`, `filterProc`, `maInf`; (6.1.13) (`eq_6_1_13`), Proposition 6.2
  (`prop_6_2_a`, `prop_6_2_b`, `exercise_6_3_a`, `exercise_6_3_b`), Proposition 6.1
  (`prop_6_1_a`, `prop_6_1_b`, `prop_6_1_c`), square-summable coefficients and the
  counterexample to footnote 1 (`linproc_ma_sq_summable`, `linproc_sq_summable_not_abs`),
  MA(q) (`eq_6_1_2`), uniqueness of mean-square limits (`exercise_6_1`).
* **Almost-sure series and ergodicity** (Hansen Def 14.3, Thms 14.3, 14.6; Hayashi Prop 6.1(d)):
  `asFilt`, `theorem_14_3`, `theorem_14_6`, `as_iid_int`, `as_ae_eq_of_ms`, `prop_6_1_d`, and
  the Gaussian instance (`as_gaussian_iid`, `as_gaussian_whiteNoise`, `as_sq_summable_cex`).
* **AR and ARMA processes** (Hayashi Props 6.4–6.5, RQ 6.2.3, (6.2.5), p. 102; Hansen Thms 14.21,
  14.23, 14.25): `IsARMASolution`, `armaCoeff`, `prop_6_4_a`–`prop_6_4_c`,
  `prop_6_5_a`–`prop_6_5_c`, `arma_phi_one_ne_zero`, `arma_mean_of_solution`, `theorem_14_21`,
  `theorem_14_23`, `theorem_14_25`, `arma_ar1_iid`, `eq_6_2_5`.
* **Sample means** (Hayashi Prop 6.8, (6.5.2), AEs 9–10): `eq_6_5_2`, `prop_6_8_a`, `prop_6_8_b`,
  `exercise_6_9_a`, `exercise_6_10_a`, `smean_lrv_int`, `smean_tendsto_lrv`, `smean_lrv_spec`.
* **CLT for linear processes** (Hayashi Prop 6.9, RQ 6.5.2): `prop_6_9`, `review_6_5_2`,
  `lclt_lrv_identity`, `lclt_remainder_norm_sq`, `lclt_remainder_tendsto`.
* **Projection on the past** (Hansen Thm 14.16): `pastSpan`, `projErr`, `theorem_14_16`,
  `proj_err_uncorr`, `proj_err_norm_le`.
* **Revisions and martingale approximation** (Hayashi pp. 402–404, Hilbert-space core):
  `revOp`, `gordinMD`, the telescoping sum (`rev_telescope`, `rev_tendsto_telescope`),
  autocovariance bounds (`rev_inner_le`, `rev_inner_le2`, `rev_summable_bound2`), the
  Hannan–Heyde bound (`rev_approx_bound`, `rev_approx_tendsto`).
* **Gordin's CLT** (Hayashi Prop 6.10, pp. 402–404): `gordinInfo`, `gordinSub`,
  `gordin_condExp_rep`, `gordin_proj_ae`, `gordin_setup`, `gordin_integral_eq_zero`,
  `gordin_autocov_summable`, `gordin_md_rep`, `gordin_clt`, `prop_6_10`, `gordin_telescope`,
  `gordin_of_mds`; the AR(1) example (`eq_6_5_4`, `eq_6_5_5`, `gar_gordin`, `gar_clt`).
* **Vector Gordin CLT and GMM's `S`** (Hayashi (6.5.6), (6.5.8), Assumption 3.5′, (6.6.1)–(6.6.2)):
  `eq_6_5_8`, `eq_6_5_6`, `eq_6_6_1`, `eq_6_6_2`, `gv_scalar`, `gv_of_coords`, `gv_iid`.
* **Vector linear processes and VAR(p)** (Hayashi §6.3, p. 404; Hansen Thm 15.5): `vecFilt`,
  `vlin_inner_vecFilt_gen`, `IsVecWhiteNoise`, `vlin_vwn_instance`, `vmaInf`, `eq_6_3_4`,
  `vlin_summable_autocov`, `vlin_prop_6_8_a`, `vlin_prop_6_8_b`, `varCompanion`, `varPsi`,
  `var_psi_zero`, `var_psi_succ`, `var_psi_summable`, `var_stationary`, `var_stable_zero`.
* **Kernels and kernel estimators** (Hayashi (6.6.3)–(6.6.9), pp. 408–410; Hansen (14.49)–(14.50),
  p. 484): `hacTrunc`, `hacBartlett`, `hacQS`, `hacEst`, `hacGammaInt`; kernel properties
  (`hack_trunc_props`, `hack_bartlett_props`, `hack_qs_props`, `hack_qs_eq`, `hack_qs_abs_le`,
  `hack_qs_tendsto`, `hack_qs_five_fourths`, `hack_qs_zero_gt_one`), `eq_6_6_4`, `eq_6_6_5`,
  `eq_6_6_7`, `eq_6_6_8`, `eq_6_6_9`, `eq_14_49`, `eq_14_50`.
* **Newey–West** (Hayashi p. 409; Hansen p. 484): `nw_double_sum_lag`, `nw_window_count`,
  `nw_quad_window`, `nw_quad_hac`, `nw_quad_repr`, `nw_posSemidef`, `nw_posSemidef_hansen`,
  `nw_trunc_not_posSemidef`, `nw_hansen_omega_one`.
* **Sample autocovariances with estimated residuals** (Hayashi p. 408; Hansen pp. 483–484):
  `saResid`, `sa_resid_bound`, `sa_resid_op`, `sa_infeasible_ae`, `eq_6_6_3_consistent`,
  `eq_6_6_4_consistent`, `eq_14_49_consistent`, `sa_resid_regression`, `theorem_14_33`
  (corrected).
* **HAC consistency** (Hayashi pp. 408–410; Hansen Thm 14.34): `hacLRV`, `haccComb`,
  `hacc_bias_tendsto`, `hacc_tilde_integral`, `hacc_var_sum_le`, `hacc_tilde_var`,
  `hac_consistent`, `hac_consistent_trunc`, `hac_consistent_bartlett`, `hac_consistent_qs`,
  `theorem_14_34`, `hacc_rate_instance`, `haci_instance`, `hac_consistent_iid`.
* **VARHAC** (Hayashi (6.6.10)–(6.6.15), pp. 410–412): `varhacBIC`, `varhacPhi`,
  `varhac_phi_eq_zero`, `varhacOmega`, `varhacS`, `varhac_omega_posSemidef`, `varhac_posSemidef`,
  `varhac_est_posSemidef`, `varhac_tsum_split`, `varhac_psi_sum_mul`, `varhac_lrv`.

All names are in the namespace `Econometrics.ErgodicStationary`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Stationary](EMFErgodicStationary/Stationary.lean) | 28 | Strict stationarity, the path-space shift, Hansen Thms 14.1–14.2, examples (Hayashi pp. 97–99; Hansen §§14.4–14.5, pp. 448–450) |
| [CovarianceStationary](EMFErgodicStationary/CovarianceStationary.lean) | 14 | Covariance stationarity, autocovariances, (2.2.1)–(2.2.3), white noise (Hayashi pp. 99–101; Hansen Defs 14.1, 14.6) |
| [Ergodic](EMFErgodicStationary/Ergodic.lean) | 23 | Ergodicity, Hansen Thms 14.4–14.5, Hayashi's definition and its correction (Hayashi pp. 101–102; Hansen §14.7, pp. 451–452) |
| [ErgodicTheorem](EMFErgodicStationary/ErgodicTheorem.lean) | 21 | The ergodic theorem, sample moments and autocovariances, Hansen Thms 14.8–14.9, Ex 14.1 (Hayashi pp. 101–102; Hansen §14.8, p. 453) |
| [VarianceOfMean](EMFErgodicStationary/VarianceOfMean.lean) | 7 | Hansen (14.8), the mean-square ergodic theorem, Hansen Thm 14.7 (Hansen pp. 451–453) |
| [MDS](EMFErgodicStationary/MDS.lean) | 28 | Martingales, m.d.s., ARCH(1), random walks, Hansen Thm 14.10, Exs 14.2–14.3, RQs 2.2.3, 2.2.5–2.2.8 (Hayashi pp. 102–106; Hansen §§14.9–14.10, pp. 453–456) |
| [MDSCLT](EMFErgodicStationary/MDSCLT.lean) | 6 | Billingsley's CLT, Hansen Thm 14.11, RQ 2.2.9 (Hayashi pp. 106–108; Hansen §14.11, p. 457) |
| [Filters](EMFErgodicStationary/Filters.lean) | 35 | Convolution, inverse filters, (6.1.12)–(6.1.20), stability, Hansen Thm 14.24, Prop 6.3, ARMA coefficients (Hayashi pp. 369–375; Hansen pp. 469, 475) |
| [LinearProcess](EMFErgodicStationary/LinearProcess.lean) | 42 | Filters in `L²`, (6.1.13), Props 6.1(a)–(c) and 6.2, AEs 1–3, MA(q), footnote 1 (Hayashi pp. 365–370; Hansen pp. 464–466) |
| [AlmostSure](EMFErgodicStationary/AlmostSure.lean) | 12 | Hansen Thms 14.3, 14.6, `ℤ`-indexed i.i.d. ergodicity, Prop 6.1(d), Gaussian instance (Hansen pp. 450–452; Hayashi p. 368) |
| [ARMA](EMFErgodicStationary/ARMA.lean) | 30 | Props 6.4–6.5, RQ 6.2.3, (6.2.5), Hansen Thms 14.21, 14.23, 14.25 (Hayashi pp. 375–382; Hansen pp. 466–476) |
| [SampleMean](EMFErgodicStationary/SampleMean.lean) | 10 | (6.5.2), Prop 6.8, AEs 9–10, long-run variance (Hayashi pp. 400–402, 437–438) |
| [LinearCLT](EMFErgodicStationary/LinearCLT.lean) | 10 | Prop 6.9, RQ 6.5.2 (Hayashi pp. 402, 406) |
| [Projection](EMFErgodicStationary/Projection.lean) | 9 | Projection on the past, Hansen Thm 14.16 (Hansen pp. 460–461) |
| [Revisions](EMFErgodicStationary/Revisions.lean) | 31 | Revisions of expectations, telescoping sum, Gordin's martingale approximation in a Hilbert space (Hayashi pp. 402–404) |
| [Gordin](EMFErgodicStationary/Gordin.lean) | 28 | Information sets, stationarity of conditional expectations, Gordin's condition, Prop 6.10 (Hayashi pp. 402–404) |
| [GordinAR1](EMFErgodicStationary/GordinAR1.lean) | 10 | The AR(1) example (6.5.4)–(6.5.5) (Hayashi pp. 403–404) |
| [VectorGordin](EMFErgodicStationary/VectorGordin.lean) | 10 | Vector Gordin CLT (6.5.8), (6.5.6), Assumption 3.5′, (6.6.1)–(6.6.2) (Hayashi pp. 404–407) |
| [VectorLinear](EMFErgodicStationary/VectorLinear.lean) | 18 | Vector filters, vector MA(∞) (6.3.4), multivariate Prop 6.8, VAR(p) companion form (Hayashi pp. 387–390, 404; Hansen pp. 515–517) |
| [HACKernels](EMFErgodicStationary/HACKernels.lean) | 24 | Truncated, Bartlett and QS kernels, the kernel estimator (6.6.4)–(6.6.9), Hansen (14.49)–(14.50) (Hayashi pp. 408–410; Hansen p. 484) |
| [NeweyWest](EMFErgodicStationary/NeweyWest.lean) | 13 | The Newey–West window representation and positive semidefiniteness; truncated-kernel counterexample (Hayashi p. 409; Hansen p. 484) |
| [SampleAutocov](EMFErgodicStationary/SampleAutocov.lean) | 23 | Sample autocovariances of estimated residuals, consistency for fixed lags, (6.6.4) and (14.49) for known `q`, Hansen Thm 14.33 corrected (Hayashi p. 408; Hansen pp. 483–484) |
| [HACConsistency](EMFErgodicStationary/HACConsistency.lean) | 20 | Consistency of kernel estimators with growing bandwidth, three kernels, Hansen Thm 14.34 (Hayashi pp. 408–410; Hansen p. 484) |
| [HACIid](EMFErgodicStationary/HACIid.lean) | 2 | Non-vacuity: i.i.d. data satisfy the HAC consistency conditions |
| [VARHAC](EMFErgodicStationary/VARHAC.lean) | 8 | (6.6.10)–(6.6.15), VARHAC positive semidefinite, population VARHAC = long-run variance of a stable VAR (Hayashi pp. 410–412) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
