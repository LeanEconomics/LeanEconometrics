# Source map: F5 ErgodicStationary (passes 1–4)

Shared infrastructure for Fumio Hayashi, *Econometrics* (Princeton University Press, 2000) and
Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages). F5 is not a
book chapter: it proves the stationary/ergodic time-series theory that Hayashi Ch 2–4, 6–7, 9–10
and Hansen Ch 14–16 import, and the chapter projects state their own numbered results as
corollaries. Pass 1 covers Hayashi §2.2 (pp. 97–108) and Hansen §§14.4–14.11 (pp. 448–457) with
Exercises 14.1–14.3. Pass 2 covers Hayashi §§6.1–6.3 and 6.5 (pp. 365–406) with the
Analytical Exercises and Review Questions on linear processes and sample means, and Hansen
§§14.6, 14.14–14.27 (pp. 450, 460–476). Pass 3 covers Gordin's condition and Gordin's CLT
(Hayashi §6.5, pp. 402–405, Proposition 6.10, scalar and vector), the vector processes of
Hayashi §6.3 (pp. 387–391: vector MA(∞), multivariate filters, VAR(p) in companion form), the
multivariate Proposition 6.8 and the GMM long-run variance `S = Σ Γ_j` of §6.6
(Assumption 3.5′, (6.6.1)–(6.6.2), pp. 406–407). Pass 4 covers the estimation of the long-run
variance: Hayashi §6.6 (6.6.3)–(6.6.15) (pp. 407–412) and Hansen §§14.34–14.35 (pp. 483–485:
(14.48)–(14.50), Theorems 14.33–14.34). Hayashi's formulas were read from the page images. Lean names are relative
to `Econometrics.ErgodicStationary`; modules are in `EMFErgodicStationary/`. Departures and
printed errors are in [corrections](corrections.md).

Dependencies used: Mathlib v4.34.0 (`IsProjectiveLimit.unique`, `measurableCylinders`,
`exists_measure_symmDiff_lt_of_generateFrom_isSetRing`, Kolmogorov's 0-1 law
`measure_zero_or_one_of_measurableSet_limsup_atTop`, `indep_iSup_of_disjoint`,
`condExp_indep_eq`, `condExp_mul_of_stronglyMeasurable_left`, `Martingale`,
`martingale_of_condExp_sub_eq_zero_nat`, `covariance`, `variance_fun_sum'`,
`tendstoInDistribution_iff_tendstoInDistribution_inner`, `multivariateGaussian`);
DynamicProgramming `ErgodicTheory` (Miao Ch 4: `IsStationary`, `IsErgodicProcess`, `pathLaw`,
`shift`, `window`, `isStationary_iff_map_shift`, `isErgodicProcess_iff_isErgodic`,
`isErgodic_iff_ergodic`, `theorem_4_2_2`, `theorem_4_1_1_ergodic_L1`, `iterate_shift_one`);
DynamicProgramming `LimitTheorems` (Meyn–Tweedie: `ae_tendsto_birkhoffAverage_of_ergodic`,
`birkhoffAverage_eq_div`, `martingale_clt`, `integral_mul_eq_zero_of_condExp`);
`EMFAsymptotics` (F4: `RandomSample`, `sampleMean`, `sampleMeanMat`, `covMat`,
`clt_covMat_quad`, `clt_covMat_posSemidef`, `clt_integral_euclidean_apply`,
`clt_tendstoInDistribution_congr_law`, `lln_memLp_two_coord`, `modes_ae_tendsto_euclidean_iff`).
Pass 2 additionally uses Mathlib's `PowerSeries` inverse, `Polynomial` roots over `ℂ`
(`C_leadingCoeff_mul_prod_multiset_X_sub_C`, `IsAlgClosed.card_roots_eq_natDegree`), `L²`
(`MeasureTheory.L2.inner_def`, `Lp`), orthonormal families
(`OrthogonalFamily.summable_iff_norm_sq_summable`), orthogonal projections
(`Submodule.starProjection`), `Measure.infinitePi` and `iIndepFun_infinitePi`,
`gaussianReal`, `measurableCylinders`, `Filter.Tendsto.cesaro`; F4's `eq_2_1_7` (Slutsky),
`modes_chebychev_wlln`, `RandomSample`; LSTimeSeries' `LS.TimeSeries.spec_density`.
Pass 3 additionally uses Mathlib's `condExpL2`/`MemLp.condExpL2_ae_eq_condExp` (conditional
expectation as an orthogonal projection), `Submodule.starProjection_comp_starProjection_of_le`,
`StronglyMeasurable.exists_eq_measurable_comp` (Doob–Dynkin), `ae_eq_condExp_of_forall_setIntegral_eq`,
`condExp_condExp_of_le`, `tendstoInMeasure_of_tendsto_Lp`, `covarianceBilin_multivariateGaussian`,
`posSemidef_iff_dotProduct_mulVec`; LSTimeSeries' `LS.TimeSeries.lss_IsStable` and Miao's
`Miao.PartialInformation.hasGeomDecay_of_isStableMatrix` (VAR(p) companion form).
Pass 4 additionally uses Miao's `gm_sampleAutocov`, `gm_hac`, `gm_hac_isSymm`, `gm_autocov`,
`gm_bartlett`, `gm_bartlett_mem_Icc`, `gm_continuous_bartlett`, `gm_qs` (DynamicProgramming
`StructuralEstimation`, Table 12.1); F4's `PlimMat`, `cmt_plim_add`, `cmt_plimMat_mul`,
`cmt_plimMat_inv`, `IsOpOne`, `stochorder_isop_add`, `stochorder_isop_mul`,
`stochorder_isop_mul_isOpOne`, `stochorder_isop_of_norm_le_mul`, `lemma_2_2_a`; Mathlib's
`Matrix.PosSemidef` (`posSemidef_sum`, `posSemidef_vecMulVec_self_star`,
`PosSemidef.mul_mul_conjTranspose_same`), `Real.sin_bound`, `Real.cos_bound`,
`intermediate_value_Icc'`, `tendsto_tsum_of_dominated_convergence`,
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `variance_eq_integral`, `variance_const_mul`,
`iIndepFun.indepFun_finset`, `IndepFun.integral_fun_mul_eq_mul_integral`,
`summable_mul_of_summable_norm`, `tsum_mul_tsum_of_summable_norm`, `Summable.tsum_sum`,
`Summable.tsum_prod'`.
Declared but not used: `EMFMatrixAlgebra`, `DifferenceEquations`
(Miao's `lagOp`/`lagSeries` concern bounded deterministic sequences; the stochastic filters here
are built on `L²`).

## The task's pass-1 list (proposal §2.1, row F5)

| Item | Claim | Lean |
| --- | --- | --- |
| 1 | strictly stationary processes, `ℕ`- and `ℤ`-indexed, vector valued | `IsStrictlyStationary` (any time set with `+`, any measurable state space) |
| 1 | law of the process shift invariant ⇔ stationary; measure-preserving shift; back | `isStrictlyStationary_iff_map_tshift`, `measurePreserving_tshift`, `isStrictlyStationary_tshift_coord` |
| 1 | link to Miao's `IsStationary` / Hansen's windows | `isStrictlyStationary_iff_isStationary`, `tshift_eq_shift`, `procLaw_eq_pathLaw` |
| 1 | covariance stationarity, `Γ_j`, `Γ_{−j} = Γ_j'` | `IsCovStationary`, `IsCovStationaryVec`, `autocov`, `autocovMat`, `eq_2_2_1`, `covstat_crossCov_lead`, `eq_2_2_2` |
| 2 | ergodicity on path space; Hansen's and Hayashi's definitions | `IsErgodicProc`, `erg_iff_isErgodicProcess`, `erg_iff_ergodic`, `erg_iff_shift_one`; `IsHayashiErgodic`, `erg_of_isHayashiErgodic`, `erg_hayashi_strictly_stronger` (correction 1) |
| 2 | functions of finitely or infinitely many coordinates are ergodic stationary | `stat_factor`, `erg_factor`, `stat_comp`, `erg_comp`, `stat_comp_future`, `erg_comp_future`, `erg_comp_window`, `theorem_14_2`, `theorem_14_5` |
| 2 | i.i.d. ⇒ ergodic stationary; F4's `RandomSample` is an instance | `theorem_14_1`, `theorem_14_4`, `stat_randomSample`, `erg_randomSample` |
| 2 | `ℤ` to `ℕ` | `stat_restrict`, `erg_restrict`, `erg_preimage_tshift_int` |
| 3 | ergodic theorem a.s., in probability, `L¹`, for vectors and matrices | `ergthm_path`, `ergthm_path_L1`, `ergthm_ae`, `ergthm_tendstoInMeasure`, `ergthm_L1`, `ergthm_comp`, `ergthm_vec_ae`, `theorem_14_9`, `ergthm_second_moment`, `ergthm_lag_moment` |
| 3 | sample autocovariances converge | `ergthm_autocov`, `ergthm_autocovMat`, `ergthm_autocorr` |
| 3 | (extra) mean square, Cesàro mixing | `varmean_tendsto_sq`, `theorem_14_7`, `theorem_14_8`, `eq_14_8` |
| 4 | m.d.s. w.r.t. own past or a filtration | `IsMDS`, `IsMDSVec`, `pastFiltration`, `mds_of_le`, `mds_own_past` |
| 4 | mean zero, uncorrelated | `mds_integral_eq_zero`, `theorem_14_10`, `mds_covariance_eq_zero`, `mds_vec_uncorrelated` |
| 4 | RQ 2.2.3, 2.2.6, 2.2.8 | `mds_review_2_2_3`, `mds_of_martingale`, `mds_review_2_2_8` |
| 4 | random walk | `randomWalk`, `mds_randomWalk_martingale`, `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |
| 4 | ARCH(1) is an m.d.s. | `mds_arch_condExp`, `mds_arch_condExp_sq`, `mds_arch_second_moment`, `mds_arch_instance`; not independent / stationary solution: not formalised (see below) |
| 5 | Billingsley's CLT, scalar and vector (Cramér–Wold) | `mdsclt_scalar`, `theorem_14_11`, `mdsclt_billingsley`, `mdsclt_covMat_eq` |
| P2.1 | MA(q) autocovariances | `eq_6_1_2` |
| P2.1 | MA(∞): square-summable ⇒ `L²` convergence, mean, (6.1.7) | `linproc_wn_summable_sq`, `linproc_ma_sq_summable` |
| P2.1 | MA(∞): absolutely summable ⇒ (a)–(c), a.s. convergence | `prop_6_1_a`, `prop_6_1_b`, `prop_6_1_c`, `theorem_14_3` |
| P2.1 | i.i.d. innovations ⇒ strictly stationary and ergodic | `prop_6_1_d` (with `as_iid_int`) |
| P2.1 | vector MA(∞) `Γ_j = Σ Ψ_{j+k}ΩΨ_k'` (6.3.4) | done in pass 3: `eq_6_3_4` |
| P2.2 | filters on covariance-stationary processes, autocovariances | `prop_6_2_a`, `prop_6_2_b`, `exercise_6_3_a`, `exercise_6_3_b` |
| P2.2 | composition of filters, lag operator, inverses | `eq_6_1_13`, `filtConv`, `filtInv`, `eq_6_1_14`, `eq_6_1_15a`, `eq_6_1_15b` |
| P2.2 | stable lag polynomials: geometric bounds | `prop_6_3`, `theorem_14_24`, `filt_inv_coeff_bound`, `exercise_6_4_c` |
| P2.2 | AR(p)/ARMA(p,q): unique covariance-stationary solution | `prop_6_4_a`–`prop_6_4_c`, `prop_6_5_a`–`prop_6_5_c`, `theorem_14_21`, `theorem_14_23`, `theorem_14_25` |
| P2.3 | Prop 6.8(a)(b), long-run variance, `2π s(0)` | `prop_6_8_a`, `prop_6_8_b`, `smean_tendsto_lrv`, `smean_lrv_spec` |
| P2.3 | vector Prop 6.8 | done in pass 3: `vlin_prop_6_8_a`, `vlin_prop_6_8_b` |
| P2.4 | Prop 6.9 (CLT for MA(∞)) | `prop_6_9` |
| P2.4 | Gordin's condition, Prop 6.10, AR(1) example (6.5.4)–(6.5.5) | done in pass 3: `prop_6_10`, `gordin_clt`, `eq_6_5_4`, `eq_6_5_5` |
| P2.5 | projection on the past, white-noise innovations | `theorem_14_16` (constancy of `σ²` not formalised) |
| P2.5 | Wold decomposition | not formalised (cited by Hansen, sketched only) |
| P3.1 | Gordin's condition and Gordin's CLT (Prop 6.10) | `gordin_clt`, `prop_6_10`, `gordin_autocov_summable`, `gordin_integral_eq_zero`; AR(1) example `eq_6_5_4`, `eq_6_5_5`, `gar_gordin`, `gar_clt` |
| P3.2 | vector MA(∞): convergence, mean, `Γ_j = Σ Ψ_{j+k}ΩΨ_k'`, absolute summability | `vmaInf`, `eq_6_3_4`, `vlin_summable_autocov` (convergence: `vlin_inner_vecFilt`, `linproc_summable`) |
| P3.2 | vector filter result | `vlin_inner_vecFilt_gen` (covariances of `H(L)x_t`), `vlin_inner_vecFilt` |
| P3.2 | vector Prop 6.8 | `vlin_prop_6_8_a`, `vlin_prop_6_8_b` |
| P3.2 | vector Gordin CLT (Cramér–Wold), `S = Σ Γ_j`, Assumption 3.5′ | `eq_6_5_8`, `eq_6_5_6`, `eq_6_6_1`, `eq_6_6_2`; instance `gv_iid` |
| P3.3 | Hansen Thm 14.16: `σ²` constant in `t`; strict stationarity of `e_t` | not formalised (cost: needs a shift isometry on the closed span of the past, resp. a measurable version of the infinite-past projection; correction 21) |
| P3.4 | VAR(p) companion form, absolutely summable MA(∞) | `varCompanion`, `varPsi`, `var_psi_zero`, `var_psi_succ`, `var_psi_summable`, `var_stationary`, `var_stable_zero` |
| pass 4 | long-run variance estimation, kernels, HAC, VARHAC | see the Pass 4 sections below |

## Hayashi §2.2 (pp. 97–108)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 97 | stochastic process, sample path | `procPath`, `procLaw` |
| p. 98 | strict stationarity | `IsStrictlyStationary`, `isStrictlyStationary_iff_map_tshift` |
| p. 98 | the distribution of `z_i` does not depend on `i` | `stat_identDistrib`, `stat_map_pair` |
| p. 98 | `f(z_i)` is stationary (e.g. `z_i z_i'`) | `stat_comp` |
| Example 2.1 | i.i.d. is stationary | `theorem_14_1`, `stat_randomSample` |
| Example 2.2 | constant series is stationary | `stat_const`; not ergodic: `erg_not_const` |
| p. 99 | elements of a stationary vector process are stationary | `stat_comp` (coordinate maps) |
| Example 2.3 | element-wise stationary, not jointly | `stat_example_2_3` |
| p. 99 | trend / difference stationarity | not formalised here (definitions used in Ch 9; Hayashi Ch 9 project) |
| p. 99 | covariance stationarity | `IsCovStationary`, `IsCovStationaryVec` |
| p. 99 | strictly stationary + finite second moments ⇒ weakly stationary | `covstat_of_stationary`, `covstat_vec_of_stationary` |
| p. 100 | `Γ_j = Cov(z_i, z_{i−j})` independent of `i` | `autocovMat`, `covstat_crossCov_eq` |
| (2.2.1) | `Γ_j = Γ'_{−j}` | `eq_2_2_1` (`ℤ`), `covstat_crossCov_lead` (`ℕ`) |
| p. 100 | Examples 2.1/2.2: `Γ_j = 0` (`j ≥ 1`), `Γ_j = Γ_0` | `covstat_whiteNoise_of_iid`, `covstat_const_autocov` |
| (2.2.2) | `γ_j = γ_{−j}` | `eq_2_2_2` |
| p. 100 | autocovariance matrix of `(z_i, …, z_{i+n−1})` is the band matrix | `covstat_toeplitz` |
| (2.2.3) | `ρ_j = γ_j/γ_0`, `ρ_0 = 1` | `autocorr`, `covstat_autocorr_zero` |
| p. 101 | white noise; independent white noise | `IsWhiteNoise`, `covstat_whiteNoise_of_iid` |
| Example 2.4 | `cos(iw)` is white noise, not strictly stationary | not formalised here (Hayashi Ch 2 project, with RQ 2.2.2) |
| p. 101 | ergodicity (Hayashi's definition) | `IsHayashiErgodic`; correction 1: `erg_of_isHayashiErgodic`, `erg_hayashi_strictly_stronger` |
| p. 101 | **Ergodic Theorem** `z̄_n →a.s. μ` | `ergthm_ae`, `ergthm_vec_ae` (and `theorem_14_9`) |
| p. 102 | functions of ergodic stationary processes are ergodic stationary | `stat_comp`, `erg_comp`, `erg_comp_window`, `erg_comp_future` |
| p. 102 | sample moments consistent, e.g. `(1/n) Σ z_i z_i' → E(z_i z_i')` | `ergthm_comp`, `ergthm_second_moment`, `ergthm_lag_moment` |
| p. 102 | independent white noise is ergodic stationary | `theorem_14_4`, `erg_randomSample` |
| p. 102 | AR(1) with independent white noise is ergodic stationary | `arma_ar1_iid` (pass 2) |
| (2.2.4)–(2.2.5) | martingales; with respect to `{z_i}` ⇒ with respect to own past | Mathlib `Martingale`; via `mds_of_martingale`, `mds_of_le`, `mds_partialSum_martingale` |
| Example 2.5 | Hall's martingale hypothesis | narrative, not formalised |
| (2.2.6)–(2.2.7) | random walk, first differences | `randomWalk`, `mds_of_martingale` |
| (2.2.8) | a random walk is a martingale | `mds_randomWalk_martingale` |
| (2.2.9) | m.d.s.; cumulative sums are martingales and conversely | `IsMDS`, `IsMDSVec`, `pastFiltration`, `mds_partialSum_martingale`, `mds_of_martingale` |
| p. 104 | an m.d.s. has no serial correlation | `theorem_14_10`, `mds_covariance_eq_zero`, `mds_vec_uncorrelated` |
| (2.2.10)–(2.2.12) | ARCH(1) is an m.d.s. | `mds_arch_condExp` (general form `mds_of_indep_mul`) |
| (2.2.13) | `E(g_i² \| g_{i−1}, …) = ζ + α g²_{i−1}` | `mds_arch_condExp_sq` (general form `mds_condExp_sq_indep_mul`) |
| p. 105 | ARCH(1) strictly stationary ergodic if `\|α\| < 1` (Engle, cited) | not formalised (cited existence result); correction 4 |
| (2.2.14) | `E g² = ζ/(1 − α)` | `mds_arch_second_moment`; non-vacuity `mds_arch_instance` |
| (2.2.15) | (1) ⇒ (2) ⇒ (3) | `mds_stationary_of_iid`, `mds_whiteNoise`; strictness of the implications not formalised (ARCH not independent; Example 2.4) |
| p. 106 | **Billingsley's CLT** `√n ḡ →d N(0, Σ)` | `theorem_14_11`, `mdsclt_billingsley`, `mdsclt_scalar` |
| p. 107 | `Σ = Var(g_i)` | `mdsclt_covMat_eq` |
| RQ 2.2.1 | `Γ_{−j} = Γ_j'` | `eq_2_2_1` |
| RQ 2.2.2 | Example 2.4 is not an m.d.s. | not formalised here (Hayashi Ch 2 project) |
| RQ 2.2.3 | no anticipated changes in martingales | `mds_review_2_2_3` |
| RQ 2.2.4 | `x_i ε_i`: serially independent, m.d.s., not stationary | not formalised here (Hayashi Ch 2 project); the m.d.s. part is `mds_of_indep_mul` with `h_i = x_i` |
| RQ 2.2.5 | a random walk is nonstationary | `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |
| RQ 2.2.6 | first differences of a martingale are an m.d.s. | `mds_of_martingale` |
| RQ 2.2.7 | `g_i = ε_i ε_{i−1}` is an m.d.s. | `mds_review_2_2_7` |
| RQ 2.2.8 | revisions of expectations are an m.d.s. | `mds_review_2_2_8` |
| RQ 2.2.9 | Billingsley ⇒ Lindeberg–Lévy | `mdsclt_review_2_2_9` |
| (2.10.1) | `γ̂_j` consistent (used in §2.10, RQ 2.10.1) | `ergthm_autocov`, `ergthm_autocorr` |

## Hansen §§14.4–14.11 (pp. 448–457)

| Source | Claim | Lean |
| --- | --- | --- |
| Def 14.1 | covariance stationarity, `Γ(k)` | `IsCovStationary`, `IsCovStationaryVec`, `autocovMat` |
| p. 448 | `Γ(−k) = Γ(k)'`, `γ(−k) = γ(k)` | `eq_2_2_1`, `eq_2_2_2` |
| p. 448 | `ρ(k) = γ(k)/γ(0)`, `ρ(−k) = ρ(k)` | `autocorr`, `covstat_autocorr_neg` |
| Def 14.2 | strict stationarity (windows) | `IsStrictlyStationary`, `isStrictlyStationary_iff_isStationary` |
| p. 449 | strictly stationary with bounded variance ⇒ covariance stationary | `covstat_of_stationary`, `covstat_vec_of_stationary` |
| p. 449, fn 1 | infinite-variance strictly stationary processes are not covariance stationary | not formalised (needs an infinite-variance law; remark) |
| Thm 14.1 | i.i.d. ⇒ strictly stationary | `theorem_14_1` |
| Ex 14.1 | `e_t + θ e_{t−1}` stationary | instance of `stat_comp_future` (window function of an i.i.d. sequence) |
| Ex 14.2 | `Y_t = Z` stationary | `stat_const` |
| Ex 14.3 | `(−1)^t Z`, `Z` symmetric | `stat_neg_one_pow_mul` |
| Ex 14.4–14.5 | `t`, `(−1)^t` not stationary | `stat_not_id`, `stat_not_neg_one_pow` |
| Ex 14.6 | `cos(θt)` not stationary | `stat_not_cos` (needs `cos θ ≠ 1`), `stat_cos_two_pi_mul` (correction 2) |
| Ex 14.7–14.8 | `√t e_t`, `e_t + t^{−1/2} e_{t−1}` not stationary | not formalised here (Hansen Ch 14 project; variance argument as in `mds_randomWalk_not_stationary`) |
| Ex 14.9 | random walk not stationary | `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |
| Thm 14.2 | `φ(Y_t, Y_{t−1}, …)` strictly stationary | `theorem_14_2` (general: `stat_factor`) |
| p. 499, fn 9 | invariance of `P[Ỹ_t ∈ B]` needs measure theory | `isStrictlyStationary_iff_map_tshift` |
| Def 14.3, Thm 14.3 | a.s. convergence of `Σ a_j Y_{t−j}` | `asFilt`, `theorem_14_3` (pass 2) |
| p. 452 | ergodic: invariant events trivial | `IsErgodicProc` |
| p. 452 | `Y_t = Z ~ N(0,1)` not ergodic (`{max Y_t ≤ 0}`) | `erg_not_const` (any non-degenerate `Z`) |
| Thm 14.4 | i.i.d. ⇒ strictly stationary and ergodic | `theorem_14_4` |
| Thm 14.5 | `φ(Y_t, Y_{t−1}, …)` strictly stationary and ergodic | `theorem_14_5` (general: `erg_factor`) |
| Thm 14.6 | filters of ergodic processes are ergodic | `theorem_14_6` (pass 2) |
| Thm 14.7 | Cesàro mean of autocovariances → 0 | `theorem_14_7` (departure 6) |
| Thm 14.8 | ergodic ⇔ Cesàro mixing (cited) | `theorem_14_8` (departure 7) |
| p. 452 | mixing ⇒ ergodic | Miao's `theorem_4_2_3` (DynamicProgramming `ErgodicTheory`) |
| Thm 14.9 | ergodic theorem (14.6) `L¹`, (14.7) in probability | `theorem_14_9`, `ergthm_L1`, `ergthm_tendstoInMeasure` |
| (14.8) | `var(Ȳ) = σ²/n + (2/n) Σ (1 − ℓ/n) γ(ℓ)` | `eq_14_8`, `varmean_double_sum` |
| (14.9) | Toeplitz step of the proof | replaced by `varmean_tendsto_sq` (mean-square ergodic theorem) |
| §14.9 | information sets, iterated expectations, conditioning theorem | Mathlib (`condExp_condExp_of_le`, `condExp_mul_of_stronglyMeasurable_left`) |
| Def 14.4 | MDS | `IsMDS` (departure 9) |
| p. 455 | a MDS is mean zero | `mds_integral_eq_zero` |
| p. 455 | i.i.d. mean zero ⇒ MDS | `mds_of_iid` |
| (14.11) | `e_t = u_t u_{t−1}` is a MDS | `mds_review_2_2_7` (same process) |
| p. 455 | `cov(e_t², e²_{t−1}) = 2`, so (14.11) is not i.i.d. | not formalised here (Hansen Ch 14 project; Gaussian fourth moments) |
| Thm 14.10 | MDS with `E e² < ∞` is serially uncorrelated | `theorem_14_10`, `mds_covariance_eq_zero` |
| p. 456 | `u_t + u_{t−1}u_{t−2}` white noise, not MDS | not formalised here (Hansen Ch 14 project) |
| Def 14.5 | homoskedastic MDS | `IsHomoskedasticMDS`, `mds_homoskedastic_of_iid` |
| p. 456 | `E[e_t² \| ℱ_{t−1}] = u²_{t−1}` for (14.11) | `mds_condExp_sq_indep_mul` |
| p. 456 | Student-t homoskedastic non-independent MDS | not formalised (Student t; Hansen Ch 14 project) |
| Thm 14.11 | MDS CLT | `theorem_14_11`, `mdsclt_scalar` (departure 8) |
| §§14.12–14.13 | mixing, Thms 14.12–14.15 | not in F5 pass 1 (pass 2 / Hansen Ch 14 project, proposal decision 6 IN) |
| Ex 14.1 | `γ̂(k) →p γ(k)`, `ρ̂(k) →p ρ(k)` | `ergthm_autocov`, `ergthm_autocorr` (correction 3) |
| Ex 14.2 | `X_{t−1} e_t` is a MDS | `mds_mul_predictable` (departure 5) |
| Ex 14.3 | `e_t² − σ_t²` is a MDS | `mds_sq_sub_condExp` |
| Ex 14.4 | CLT for `e_t² − σ_t²` | not formalised here (Hansen Ch 14 project; `theorem_14_11` + `mds_sq_sub_condExp` once `σ_t²` is stationary) |
| Ex 14.8 | random walk variance `t`, not stationary | `mds_randomWalk_variance`, `mds_randomWalk_not_stationary` |

## Pass 2: Hayashi §§6.1–6.3, 6.5 (pp. 365–406)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 365 | white noise | `IsWhiteNoise` (pass 1); i.i.d. Gaussian instance `as_gaussian_whiteNoise` |
| (6.1.1)–(6.1.2) | MA(q) and its autocovariances | `eq_6_1_2` |
| (6.1.3)–(6.1.5) | MA(∞) as a mean-square limit; absolute summability | `maInf`, `prop_6_1_a` |
| **Prop 6.1(a)** | mean-square convergence, covariance stationarity | `prop_6_1_a` (square-summable: `linproc_ma_sq_summable`) |
| **Prop 6.1(b)**, (6.1.7) | `E y_t = μ`, `γ_j = σ² Σ ψ_{j+k}ψ_k` | `prop_6_1_b`, core `linproc_ma_core`, `linproc_wn_inner` |
| **Prop 6.1(c)**, (6.1.8) | `Σ|γ_j| < ∞` | `prop_6_1_c` |
| **Prop 6.1(d)** | i.i.d. ⇒ strictly stationary, ergodic | `prop_6_1_d`, `as_iid_int` |
| fn 1 | square summability suffices for (a) only | correction 11: `linproc_ma_sq_summable`, `linproc_sq_summable_not_abs`, `as_sq_summable_cex` |
| p. 369 | two-sided linear processes | not formalised (Hayashi: "rarely encountered") |
| **Prop 6.2(a)** | filtering covariance-stationary processes | `filterProc`, `prop_6_2_a` |
| **Prop 6.2(b)** | absolutely summable autocovariances preserved | `prop_6_2_b` |
| (6.1.10)–(6.1.11) | filters, `a(L)c = a(1)c` | `linFilt`; mean part of `prop_6_2_a` |
| (6.1.12) | convolution, product of filters | `filtConv`, `filt_coeff_mul`, `filt_mk_conv` |
| p. 371 | filters are commutative | `filt_conv_comm` (associativity `filt_conv_assoc`) |
| (6.1.13) | `α(L)β(L)x_t = δ(L)x_t` | `eq_6_1_13` |
| p. 371 | `δ` absolutely summable (Fuller) | `filt_summable_conv`, `filt_tsum_conv` |
| (6.1.14) | inverse filter | `filtInv`, `eq_6_1_14`, `filt_inv_unique` |
| p. 372 | `(1 − L)⁻¹` not absolutely summable | `filt_inv_one_sub_lag` |
| (6.1.15a), (6.1.15b) | inverses commute; solving `α(L)β(L) = δ(L)` | `eq_6_1_15a`, `eq_6_1_15b` |
| (6.1.16) | equations for `ψ = φ(L)⁻¹`, `ψ₁ = φ₁`, `ψ₂ = φ₂ + φ₁²` | `eq_6_1_16` |
| (6.1.17) | homogeneous difference equation for `j ≥ p` | `eq_6_1_17` (departure 14) |
| (6.1.18), (6.1.18') | stability condition, reciprocal roots | `IsStableAR`, `arPoly`, `arLag`, `eq_6_1_18'` |
| (6.1.19), **Prop 6.3** | `|ψ_j| < A bʲ`, absolute summability | `prop_6_3` |
| (6.1.20) | `(1 − φL)⁻¹ = Σ φʲLʲ`; `A = 1.1`, `b = φ` | `eq_6_1_20`; correction 12: `filt_ar1_geom`, `filt_ar1_b_neg` |
| RQ 6.1.1 | Cauchy criterion for absolute summability | not formalised (Mathlib `summable_iff_cauchySeq_finset`; Hayashi Ch 6 project) |
| RQ 6.1.2 | autocovariances of `h₀x_t + h₁x_{t−1}` | special case of `exercise_6_3_a` (`n = 1`) |
| RQ 6.1.3 | (6.1.15b) | `eq_6_1_15b` |
| RQ 6.1.4, 6.1.5 | stability of a quadratic; Vieta | not formalised here (Hayashi Ch 6 project) |
| RQ 6.1.6 | `(1 − φL)⁻¹` | `eq_6_1_20` |
| (6.2.1)–(6.2.2) | AR(1), `|φ| < 1`: unique stationary MA(∞) solution | `prop_6_4_a` (`p = 1`), `theorem_14_21`, `eq_6_1_20`, `arma_stable_ar1` |
| (6.2.3)–(6.2.4), p. 378 | `|φ| > 1` forward solution; `|φ| = 1` no stationary solution | not formalised (Hayashi Ch 6 / Hansen Ch 14 projects; departure 18) |
| (6.2.5) | AR(1) autocovariances, `ρ_j = φʲ` | `eq_6_2_5` |
| (6.2.6)–(6.2.7), **Prop 6.4(a)** | AR(p): unique covariance-stationary solution `ψ(L)ε_t` | `prop_6_4_a`, `IsARMASolution` |
| (6.2.8), **Prop 6.4(b)** | `μ = φ(1)⁻¹c` | `prop_6_4_b`, `arma_mean_of_solution` |
| **Prop 6.4(c)** | geometric bound on `γ_j`, summability | `prop_6_4_c` |
| (6.2.9)–(6.2.10), **Prop 6.5(a)** | ARMA(p,q): unique covariance-stationary solution, `ψ = φ⁻¹θ` geometric | `prop_6_5_a`, `armaCoeff`, `filt_arma_geom`, `arma_conv_arLag_coeff` |
| (6.2.11), **Prop 6.5(b)** | `μ = φ(1)⁻¹c` | `prop_6_5_b` |
| **Prop 6.5(c)** | geometric bound on `γ_j` | `prop_6_5_c` |
| p. 382 | `ψ_j` follow (6.1.17) for `j ≥ max(p, q+1)`; common roots (6.2.12); invertibility (6.2.13) | not formalised (Hayashi Ch 6 project) |
| (6.2.14)–(6.2.20), Prop 6.6 | autocovariance-generating function, spectrum | not formalised (Hayashi Ch 6 project; LS `spec_density` used for `g(1)` only) |
| RQ 6.2.3 | `φ(1) ≠ 0`; mean of the stationary solution | `arma_phi_one_ne_zero`, `arma_mean_of_solution` |
| RQ 6.2.4 | the MA(∞) solves the ARMA equation | `prop_6_5_a` (existence part) |
| RQ 6.2.1, 6.2.2, 6.2.5–6.2.7 | projections, `φ = −1`, `ψ_j` recursions, spectra | not formalised (Hayashi Ch 6 project) |
| (6.3.1)–(6.3.17) | vector processes | pass 3, see the table below |
| AE 1 | mean-square limits are a.s. unique | `exercise_6_1` |
| AE 2 | proof of Prop 6.1(a)–(c) | `prop_6_1_a`–`prop_6_1_c`, `linproc_ma_sq_summable` |
| AE 3(a), 3(b) | autocovariances of `h(L)x_t` | `exercise_6_3_a`, `exercise_6_3_b` |
| AE 4(a),(b),(d) | homogeneous difference equations, geometric bound | (d) is `prop_6_3`/`theorem_14_24` (different proof); (a),(b) not formalised (Hayashi Ch 6 project) |
| AE 4(c) | `jⁿδʲ < A bʲ` | `exercise_6_4_c` |
| AE 5–8 | Yule–Walker, AR(1) without filters, companion form, AR(1) from `t = 0` | not formalised (Hayashi Ch 6 project); AE 7 sign: correction 22 |
| (6.5.1), **Prop 6.8(a)** | `γ_j → 0 ⇒ ȳ →m.s. μ` | `prop_6_8_a` |
| (6.5.2) | `Var(√n ȳ) = γ₀ + 2Σ(1 − j/n)γ_j` | `eq_6_5_2` |
| **Prop 6.8(b)**, fn 6 | `Var(√n ȳ) → Σγ_j`, summability suffices | `prop_6_8_b`, `smean_lrv_int`, `smean_tendsto_lrv` |
| p. 402 | long-run variance `= g(1) = 2π s(0)` | `smean_lrv_spec` |
| **Prop 6.9** | CLT for MA(∞) | `prop_6_9` (departure 19) |
| pp. 402–404, (6.5.3)–(6.5.5) | Gordin's condition, telescoping sum, AR(1) example | pass 3, see the table below |
| **Prop 6.10** | Gordin's CLT | pass 3: `prop_6_10` |
| (6.5.6)–(6.5.8) | multivariate Props 6.8–6.10 | pass 3, see the table below |
| RQ 6.5.1 | `Var(√n ȳ) = 1'Var(·)1/n` | `covstat_toeplitz` + `eq_6_5_2` (pass 1 / pass 2); not stated separately |
| RQ 6.5.2 | `Avar(ȳ) = σ²(Σψ_j)²` | `review_6_5_2` |
| RQ 6.5.3–6.5.5 | AR(1) `Avar`, filtered LRV, unit-root MA | not formalised (Hayashi Ch 6 project) |
| AE 9(a), 9(b) | Cesàro; Prop 6.8(a) | `exercise_6_9_a`, `prop_6_8_a` |
| AE 10(a), 10(b) | Kronecker's lemma; Prop 6.8(b) | `exercise_6_10_a`, `prop_6_8_b` |

## Pass 2: Hansen §§14.6, 14.14–14.27 (pp. 450, 460–476)

| Source | Claim | Lean |
| --- | --- | --- |
| (14.3), Def 14.3 | convergent series `Σ a_j Y_{t−j}` | `asFilt`, `as_measurable_tsum`, `as_measurable_coeff` |
| Thm 14.3 | a.s. convergence, strict stationarity | `theorem_14_3` |
| Thm 14.6 | ergodic input ⇒ ergodic output | `theorem_14_6` |
| §14.14, (14.18) | projection on the infinite past, projection error | `pastSpan`, `projErr`, `proj_err_orth` |
| Thm 14.16, (14.19) | `E e_t = 0`, `E(e_{t−j}e_t) = 0`, `σ² ≤ E Y²` | `theorem_14_16`, `proj_err_uncorr`, `proj_err_norm_le`, `proj_err_orth_of` (departure 21) |
| Def 14.6 | white noise | `IsWhiteNoise` (pass 1) |
| Thms 14.17–14.18 | Wold decomposition | not formalised (Hansen sketches it and cites Brockwell–Davis Thm 5.7.1) |
| Def 14.7 | lag operator | `linFilt` (on processes); Miao's `lagOp` for deterministic sequences |
| Thm 14.19 | AR(∞) representation (Wiener–Masani) | not formalised (cited by Hansen) |
| §14.20 | MA(1), MA(q) moments; MA(q) strictly stationary ergodic | `eq_6_1_2`; stationarity/ergodicity: `theorem_14_6` with finitely supported coefficients |
| §14.21, (14.24) | MA(∞) moments, strictly stationary ergodic | `prop_6_1_b`, `theorem_14_6`, `arma_as_linear` |
| Thm 14.20, (14.30) | geometric series; `(1 − α₁z)⁻¹` | `eq_6_1_20` |
| Thm 14.21, (14.27) | AR(1): convergent representation, strictly stationary ergodic | `theorem_14_21` |
| p. 468 | AR(1) moments, `ρ(k) = α₁^k` | `eq_6_2_5` |
| §14.23 | unit root and explosive AR(1) | not formalised (Hansen Ch 14 project) |
| §14.24, Thm 14.22 | AR(2), stationarity triangle | not formalised (Hansen Ch 14 project, per the task) |
| (14.38)–(14.41), Thm 14.23 | AR(p): absolutely convergent, strictly stationary, ergodic | `theorem_14_23` |
| Thm 14.24 | `|b_j| ≤ (j+1)^p λ^j`, `Σ|b_j| < ∞` | `theorem_14_24`, `filt_inv_coeff_bound`, `filt_exists_lam` |
| §14.26 | impulse responses, recursion `b_j = α₁b_{j−1} + ⋯` | `eq_6_1_16`, `eq_6_1_17`; companion form (14.42): `varCompanion`, `var_psi_succ` with `ι` a singleton (pass 3) |
| (14.43), Thm 14.25 | ARMA: strictly stationary ergodic, `b_j = O(j^pλ^j)` | `theorem_14_25`, `filt_arma_bound`, `arma_summable_coeff` |
| §14.27 | ARIMA | definition only in the book; not formalised |
| Exs 14.6–14.14 | MA/AR/ARMA exercises | not formalised here (Hansen Ch 14 project; the general results above are their tools) |

## Pass 3: Hayashi §§6.3, 6.5–6.6 (pp. 387–391, 402–407), Gordin's CLT

| Source | Claim | Lean |
| --- | --- | --- |
| (6.3.1) | vector white noise `E ε = 0`, `E εε' = Ω`, `E ε_tε_{t−j}' = 0` | `IsVecWhiteNoise` (positive definiteness of `Ω` not required; correction 26); instance `vlin_vwn_instance` |
| (6.3.2), (6.3.3) | vector MA(∞) with absolutely summable `Ψ_j` | `vmaInf`, `vecFilt` (hypothesis `∀ a b, Summable fun k => |Ψ k a b|`) |
| p. 387, (6.3.4) | Prop 6.1 for vectors: `E y = μ`, `Γ_j = Σ_k Ψ_{j+k}ΩΨ_k'` | `eq_6_3_4`, `vlin_inner_vecFilt`, `vlin_wn_inner` |
| p. 387 | `Γ_{−j} = Γ_j'` | `eq_2_2_1` (pass 1) |
| p. 387 | Prop 6.1(c) for vectors: absolutely summable `Γ_j` | `vlin_summable_autocov` |
| p. 388 | multivariate filter, Prop 6.2 for vectors | `vecFilt`, `vlin_inner_vecFilt_gen` |
| (6.3.5)–(6.3.7) | product and inverse of matrix filters, commutativity | not formalised (matrix power-series algebra; Hayashi Ch 6 project, with RQs 6.3.2–6.3.5) |
| (6.3.8), (6.3.8′) | stability (determinantal roots) | stated as stability of the companion matrix (`LS.TimeSeries.lss_IsStable (varCompanion q Φ)`, the eigenvalue form of (6.3.8′)); equivalence with (6.3.8) not formalised (correction 26) |
| p. 389 | Prop 6.3 for vectors: `Ψ = Φ(L)⁻¹` geometrically bounded | `var_psi_summable` (`|Ψ_{j,ab}| ≤ K rʲ`, `r < 1`) |
| (6.3.9), p. 390 | VAR(p): stationary MA(∞) representation, Prop 6.4 for vectors | `varCompanion`, `varPsi`, `var_psi_zero`, `var_psi_succ` (`Φ(L)Ψ(L) = I`), `var_stationary`, `var_stable_zero`; that the MA(∞) solves the VAR in `L²` is not formalised |
| (6.3.10) | VARMA | not formalised (Hayashi Ch 6 project) |
| (6.3.11)–(6.3.17) | autocovariance-generating functions, spectra | not formalised (Hayashi Ch 6 project) |
| RQ 6.3.1 | vector MA(1) autocovariances | `eq_6_3_4` with `Ψ_j = 0` for `j ≥ 2` (not stated separately) |
| RQ 6.3.2–6.3.5 | matrix filter algebra | not formalised (Hayashi Ch 6 project) |
| p. 402 | Gordin's condition (a) `E y_t² < ∞` | hypothesis `hL : MemLp (y 0) 2 P` |
| p. 402 (b) | `E(y_t | y_{t−j}, …) → 0` in m.s.; equivalent at `t = 0` | hypothesis `hb` at `t = 0`; the equivalence is `gordin_setup` with `gordin_norm_eq_of_rep` (correction 25) |
| p. 402 | information set `I_t`, conditional expectations | `gordinInfo`, `gordinSub`, `gordin_proj_ae`, `gordin_condExp_rep` |
| p. 403, fn 9 | (b) implies `E y_t = 0` | `gordin_integral_eq_zero` (`gordin_inner_one_eq_zero`) |
| p. 403 | revisions `r_{tk}`, telescoping sum `y_t = Σ_j r_{tj}` | `revOp`, `rev_telescope`, `rev_tendsto_telescope`, `gordin_telescope` |
| p. 403 (c) | `Σ_j [E r_{tj}²]^{1/2} < ∞` | hypothesis `hc` at `t = 0` |
| p. 403 | AR(1) with independent errors satisfies (a) | `gar_basic` |
| (6.5.4) | `E(y_t | y_{t−j}, …) = φʲ y_{t−j}` | `eq_6_5_4` |
| p. 404 | `E(φʲy_{t−j})² → 0` | `gar_gordin` (first part) |
| (6.5.5) | `r_{tj} = φʲε_{t−j}`; telescoping sum = MA(∞) | `eq_6_5_5` |
| p. 404 | `[E r_{tj}²]^{1/2} = |φ|ʲσ`, `Σ|φ|ʲσ = σ/(1 − |φ|)` | `gar_gordin` |
| **Prop 6.10**, fn 10 | `E y = 0`, `Σ|γ_j| < ∞`, `√n ȳ →d N(0, Σγ_j)` | `prop_6_10`; general `y_t = f(x_t)`: `gordin_clt`, `gordin_autocov_summable`; martingale approximation `gordinMD`, `rev_approx_bound`, `rev_approx_tendsto`, `gordin_md_rep`; AR(1) case `gar_clt` |
| p. 404 | an m.d.s. satisfies Gordin's condition; Prop 6.10 generalizes Billingsley | `gordin_of_mds` |
| p. 404, multivariate Prop 6.8(a) | diagonal `Γ_j → 0` ⇒ `ȳ →m.s. μ` | `vlin_prop_6_8_a` |
| p. 404, multivariate Prop 6.8(b) | `lim Var(√n ȳ) = Σ Γ_j` | `vlin_prop_6_8_b` |
| (6.5.6) | `G_Y(1) = Σ Γ_j = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')` | `eq_6_5_6` (the spectral form: pass 2's `smean_lrv_spec` for scalars; vector ACGF not formalised) |
| (6.5.7) | multivariate Prop 6.9 | not stated separately: a vector MA(∞) with i.i.d. innovations is covered by `eq_6_5_8` only after proving it satisfies Gordin's condition, which is not formalised; scalar `prop_6_9` (pass 2) |
| p. 405 | vector Gordin condition (a)–(c) | hypotheses of `eq_6_5_8`; reduction to `λ'y_t` `gv_scalar`, to coordinates `gv_coord`, `gv_of_coords` |
| (6.5.8) | multivariate Prop 6.10 | `eq_6_5_8`; i.i.d. instance `gv_iid` |
| fn 11, p. 406 **Assumption 3.5′** | Gordin's condition for `g_t`, nonsingular `S` | hypotheses of `eq_6_6_1` (nonsingularity is used by GMM, not by the CLT) |
| (6.6.1) | `S = Avar(ḡ) = Σ Γ_j` | `eq_6_6_1`, `eq_6_5_8` |
| (6.6.2) | `Γ_j = E(g_t g_{t−j}')` | `eq_6_6_2` |
| p. 407 | Ch 3 GMM results carry over with this `S` | Hayashi Ch 3/6 projects (they take `eq_6_6_1` as the CLT input) |
| (6.6.3)–(6.6.15) | estimation of `S`: truncated, Bartlett, QS kernels, VARHAC | see Pass 4 below |
| RQ 6.5.4 | long-run covariance of `(H₀ + H₁L)x_t` | not formalised (Hayashi Ch 6 project; the covariance formula is `vlin_inner_vecFilt_gen`) |

## Pass 3: Hansen leftovers and Ch 15 items used

| Source | Claim | Lean |
| --- | --- | --- |
| Thm 14.16, p. 461 | `σ² = E e_t²` constant; `e_t` strictly stationary | not formalised (correction 21) |
| Thm 15.5, p. 515 | MA recursion `Θ_j = Σ_ℓ A_ℓΘ_{j−ℓ}` | `var_psi_succ` (correction 27) |
| Thms 15.6–15.7, p. 517 | VAR(1)/VAR(p) stationarity | stationarity half under companion stability: `var_stationary`; strict stationarity and ergodicity: Hansen Ch 15 project |

## Pass 4: Hayashi §6.6, estimating `S` (pp. 407–412)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.6.3), p. 408 | `Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}'`, `ĝ_t = x_t ε̂_t` | Miao's `gm_sampleAutocov` (entries `sa_apply`); `ĝ_t = g_t − A_tθ̂` is `saResid` |
| p. 408 | with the true `g_t`, `Γ̂_j →p Γ_j` (ergodic stationarity) | `sa_infeasible_ae` (almost surely) |
| p. 408 | `Γ̂_j` from `ĝ_t` consistent under a "suitable fourth-moment condition (which we will not bother to state)" | `eq_6_6_3_consistent` (condition stated: `E g_a² < ∞`, `E A_{ac}² < ∞`, `θ̂ →p 0`); the `o_p` bound `sa_resid_bound`, `sa_resid_op` (correction 30) |
| (6.6.4), p. 408 | `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')` | `eq_6_6_4` (truncated kernel, `q(n) = q`) |
| p. 408 | "clearly `S` can be consistently estimated by (6.6.4)" when `Γ_j = 0` for `j > q` | `eq_6_6_4_consistent` |
| (6.6.5), p. 408 | kernel estimator `Σ_{j=−n+1}^{n−1} k(j/q(n)) Γ̂_j`, `Γ̂_{−j} = Γ̂_j'` | `hacEst` (Miao's `gm_hac`), two-sided form `eq_6_6_5` with `hacGammaInt`, `hack_sum_Ioo_int` |
| (6.6.6), p. 409 | truncated kernel | `hacTrunc`, `hack_trunc_props` |
| p. 409 | truncated-kernel `Ŝ` not guaranteed PSD | `nw_trunc_not_posSemidef` (counterexample `n = 3`, `q = 1`, `Ŝ = −1/3`) |
| (6.6.7), p. 409 | Bartlett kernel | `hacBartlett` (Miao's `gm_bartlett ∘ |·|`), `eq_6_6_7`, `hack_bartlett_props` |
| p. 409 | Newey–West: Bartlett `Ŝ` is nonnegative definite in finite samples | `nw_posSemidef` (integer `q`); the representation `nw_quad_repr` (`nw_double_sum_lag`, `nw_window_count`, `nw_quad_window`, `nw_quad_hac`) |
| (6.6.8), p. 409 | `q(n) = 3`: `Ŝ = Γ̂₀ + (2/3)(Γ̂₁ + Γ̂₁') + (1/3)(Γ̂₂ + Γ̂₂')` | `eq_6_6_8` |
| p. 409 | Andrews (1991): rates `n^{2/5}`, `n^{1/3}`, optimal `q(n)` | not formalised (cited by the book; Andrews' rate theory beyond its scope) |
| (6.6.9), p. 410 | QS kernel | `hacQS` (Miao's `gm_qs`, `k(0) = 1`), `eq_6_6_9`, `hack_qs_eq`, `hack_qs_abs_le`, `hack_qs_tendsto`, `hack_qs_neg`, `hack_qs_props` |
| p. 410 | "`k(x) ≠ 0` for `|x| > 1` in the QS kernel" | false literally: `hack_qs_zero_gt_one`; intended sense `hack_qs_five_fourths` (correction 31) |
| fn 12, pp. 408–409 | consistency of kernel estimators under technical conditions (Den Haan–Levin) | `hac_consistent` under explicit sufficient conditions; `hac_consistent_trunc`, `hac_consistent_bartlett`, `hac_consistent_qs`; non-vacuity `haci_instance`, `hac_consistent_iid`, `hacc_rate_instance` (correction 32) |
| p. 409 | bias of `Ŝ` vanishes as `q(n) → ∞` | `hacc_bias_tendsto` |
| p. 410 | data-dependent bandwidth (Andrews) | not formalised (no claim stated) |
| (6.6.10), pp. 410–411 | the `k`-th VAR equation | not formalised separately (OLS regression; the coefficients enter through (6.6.13)) |
| (6.6.11), p. 411 | BIC `log(SSR_p/n) + pK log(n)/n` | `varhacBIC` (definition) |
| p. 411 | Den Haan–Levin consistency with `p_max ∼ n^{1/3}` | not formalised (cited) |
| (6.6.12)–(6.6.13), pp. 411–412 | fitted VAR, rows of `Φ̂_p`, `P = max p(k)` | `varhacPhi`, `varhac_phi_eq_zero` |
| (6.6.14), p. 412 | `Ω̂ = (1/n) Σ ê_t ê_t'` | `varhacOmega`, `varhac_omega_posSemidef` |
| (6.6.15), p. 412 | `Ŝ = (I − ΣΦ̂_p)⁻¹ Ω̂ (I − ΣΦ̂_p')⁻¹`, PSD by construction | `varhacS`, `varhac_posSemidef`, `varhac_est_posSemidef` |
| p. 412, (6.3.16) at `z = 1` | long-run variance of a VAR is `(I − ΣΦ)⁻¹Ω(I − ΣΦ')⁻¹` | `varhac_psi_sum_mul` (`Ψ(1) = (I − ΣΦ)⁻¹`), `varhac_lrv`; rearrangement `varhac_tsum_split` |
| p. 412 | VARHAC rates (faster than PSD kernels; `n^{1/2}` for VARMA) | not formalised (cited) |
| RQ 6.6.1, 6.6.2 | efficient GMM with `x_t = z_t`; ignoring serial correlation | Hayashi Ch 6 project (GMM; they use `eq_6_6_1`) |
| (6.3.8) ⇔ (6.3.8′) | determinantal vs companion-eigenvalue VAR stability | not formalised (pass-4 leftover offered "only if cheap"; needs the block determinant of the companion matrix; correction 26) |
| p. 417 | `C′C = V` above (6.7.13) | Hayashi Ch 6 project (§6.7, GLS), as the task directs |

## Pass 4: Hansen §§14.34–14.35 (pp. 483–485)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 483 | `V̂⁰ = σ̂²Q̂⁻¹` | Hansen Ch 14 project (needs Thm 14.31) |
| (14.48), p. 483 | `V̂ = Q̂⁻¹Σ̂Q̂⁻¹`, `Σ̂ = (1/n)Σ X_tX_t'ê_t²` | `theorem_14_33` (with `sa_resid_regression`: `X_tê_t = X_te_t − X_tX_t'(α̂ − α)`) |
| Thm 14.33, p. 483 | `V̂ →p V` and `t`-ratios `→d N(0, 1)` "under the assumptions of Theorem 14.32" | `theorem_14_33` corrected: `V̂ →p Q⁻¹ΣQ⁻¹`, the `V` of Thm 14.30 (correction 33); the `t`-ratio part needs Thm 14.30's CLT: Hansen Ch 14 project |
| p. 483 | `Ω = Σ_ℓ Γ(ℓ)` with `Γ(ℓ) = E u_{t−ℓ}u_t'` | `hacLRV` (one-sided form; `Γ(ℓ) = Γ_ℓ'` in Hayashi's orientation) |
| p. 484 | `Γ̂(ℓ) →p Γ(ℓ)` for fixed `ℓ` "by the ergodic theorem" | `eq_6_6_3_consistent` |
| (14.49), p. 484 | `Ω̂_M = Σ_{ℓ=−M}^{M} Γ̂(ℓ)`, consistent for `Ω_M` | `eq_14_49`, `eq_14_49_consistent` |
| p. 484 | `Ω̂_M` consistent for `Ω` if `M` grows slowly (White–Domowitz) | `hac_consistent_trunc` |
| p. 484 | `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1)) < 0` when `ρ̂(1) < −1/2` | `nw_hansen_omega_one`, `nw_trunc_not_posSemidef` |
| (14.50), p. 484 | Newey–West weights `1 − |ℓ|/(M + 1)` | `eq_14_50` |
| p. 484 | `Ω̂_nw ≥ 0` | `nw_posSemidef_hansen` |
| Thm 14.34, p. 484 | `Ω̂_nw →p Ω` under Thm 14.32 + `Σα(ℓ)^{1/2−4/r} < ∞`, `M → ∞`, `M³/n = O(1)` | `theorem_14_34` with the dependence condition in place of α-mixing (correction 34); the mixing-to-dependence step (Davydov's inequality) is in the Hansen Ch 14 project (proposal decision 6, IN there) |
| p. 485 | MSE-optimal `M = Cn^{1/3}`, Andrews' rule (14.51) | not formalised (cited; numerical rule) |
| Ex 14.18(c) | Newey–West standard errors with `M = 5` (FRED-QD) | empirical: not formalised |

