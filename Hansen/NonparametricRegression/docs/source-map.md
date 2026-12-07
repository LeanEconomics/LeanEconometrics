# Source map: Hansen Chapter 19, Nonparametric Regression

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 19,
pp. 671–706, with Exercises 19.1–19.11. Lean names are relative to
`Hansen.NonparametricRegression`; modules are in `HANNonparametricRegression/`. Departures and
printed errors are in [corrections](corrections.md).

Reused from dependencies. F4 (`Econometrics.Asymptotics`, `EMFAsymptotics`): `RandomSample`,
`randomSample_coord`, `modes_chebychev_wlln` (inside `ka_wlln`), **`lindeberg_clt`** (the
book's Theorem 6.4, inside `norm_clt`), `eq_2_1_7` (Slutsky), `cmt_plim_add`, `cmt_plim_mul`,
`cmt_plim_div`, `modes_tendstoInMeasure_of_tendsto_const`, `modes_tendstoInMeasure_iff_sub`,
`Isop`. DynamicProgramming `ApproximationAndLearning`: `least_squares` (Sargent–Stachurski,
`(Z'Z)⁻¹Z'y` minimises the sum of squares), used for weighted least squares (`wls_min`).
Mathlib: Gaussian integrals and moments, dominated convergence, the mean value theorem,
weighted AM–GM, covariance algebra, Slutsky's
`TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`,
`tendstoInDistribution_of_tendstoInMeasure_sub`, `gaussianReal_map_mul_const`. The declared
dependencies `EMFMatrixAlgebra`, `EMFInequalities`, `HANConditionalExpectation`,
`HANLeastSquaresAlgebra` and `HANAsymptoticLeastSquares` are not used.

The density facts the chapter cites from *Probability and Statistics for Economists* (PSE):
Theorem 17.6 (`f̂ →p f`) is `ka_density_consistent`; Theorem 17.4 (Epanechnikov) is
`epan_roughness_le`.

## §§19.1–19.3 Introduction, binned means, kernel regression (pp. 671–674) — `Kernels`, `KernelTable`, `Estimators`

| Source | Claim | Lean |
| --- | --- | --- |
| §19.1, p. 671 | model `Y = m(X) + e`, `E[e | X] = 0`, `E[e² | X] = σ²(X)`, i.i.d. | `NPModel` (instance `npModel_instance`) |
| (19.1), p. 672 | binned means estimator | `binnedMean` |
| p. 673 | rolling binned means = NW with the rectangular kernel | `eq_19_1_nw`, `binned_eq_nw_rect` (corrections 11) |
| Definition 19.1, p. 673 | second-order kernel | `IsKernel`; `IsKernel.integrable`, `IsKernel.integrable_pow`, `IsKernel.integrable_sq`, `kern_odd_moment`, `kern_moment_one`, `kern_moment_three`, `kern_var_pos`, `kern_roughness_pos`, `kern_roughness_le` |
| Definition 19.2, p. 673 | normalized kernel | `IsNormalizedKernel`; every kernel has a normalized rescaling `kern_normalize` (`kernRescale`, `kern_rescale_isKernel`, `kern_rescale_var`, `kern_rescale_roughness`) |
| Table 19.1, p. 674 | the five kernels are normalized second-order kernels | `rectKernel_isNormalizedKernel`, `gaussKernel_isNormalizedKernel`, `epanKernel_isNormalizedKernel`, `triKernel_isNormalizedKernel`, `biweightKernel_isNormalizedKernel` (with `kern_indicator_isKernel`) |
| Table 19.1, p. 674 | `R_K = 1/(2√3), 1/(2√π), 3√5/25, √6/9, 5√7/49` | `rectKernel_roughness`, `gaussKernel_roughness`, `epanKernel_roughness`, `triKernel_roughness`, `biweightKernel_roughness` |
| (19.2), p. 673 | Nadaraya–Watson estimator | `nw`; scale invariance `nw_smul_kernel` |
| p. 674 | `h → 0`: `m̂(Xᵢ) → Yᵢ` (distinct `Xᵢ`); `h → ∞`: `m̂ → Ȳ` | `nw_eventually_eq_obs` (bounded support), `nw_tendsto_mean` |
| p. 674, last paragraph | Gaussian `h = 1/√3` ≈ binned `h = 1` | narrative; the "standard deviation 1/3" slip is corrections 4 |
| Figure 19.1 | | not formalised (figure) |

## §§19.4–19.5 Local linear and local polynomial (pp. 674–676) — `Estimators`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 674 | NW is weighted least squares on an intercept, uniquely | `nw_wls`, `nw_wls_decomp` |
| pp. 675–676 | `β̂ = (Z'KZ)⁻¹Z'KY` minimises the weighted SSR | `wlsCoef`, `wssr`, `wls_min` (corollary of DP `least_squares`) |
| p. 675 | local linear estimator `m̂_LL(x)` | `lpCoef`, `llEst` |
| p. 676 | local polynomial design `Zᵢ(x)` | `lpDesign` |
| p. 676 | NW (`p = 0`) and LL (`p = 1`) are special cases | `lp_zero_eq_nw`; LL is `lpCoef K 1` |
| p. 676 | LL → full-sample OLS as `h → ∞` | not formalised (limit of a matrix inverse; narrative) |
| p. 682 | LL is exact (unbiased) for linear `m` | `ll_reproduces_line`; local polynomials reproduce polynomials of degree `≤ p`: `wls_reproduces` |

## §19.6 Asymptotic bias (pp. 676–678) — `FiniteSample`, `BiasExpansion`, `AIMSE`

| Source | Claim | Lean |
| --- | --- | --- |
| (19.3), p. 676 | `E[m̂_nw | X] = Σ Kᵢ m(Xᵢ)/Σ Kᵢ` | `eq_19_3` (fixed design, corrections 8) |
| Assumption 19.1, p. 677 | `h → 0`, `nh → ∞`, continuity near `x`, `f(x) > 0` | `IsBandwidth` (instance `bandwidth_instance`) plus continuity hypotheses at `x` (corrections 8) |
| Theorem 19.1.1, p. 677 | NW bias `h²B_nw + o_p(h²) + O_p(√(h/n))`, `B_nw = m''/2 + f'm'/f` | `biasNW`; the expansion of the bias integral `∫K(u)(m(x+hu) − m(x))f(x+hu)du = h²f(x)B_nw(x) + o(h²)` is `bias_integral` with `bias_integral_eq_B`; its stochastic form `√(nh)(b̂ − h²B_nw f̂) →p 0` under (19.15) is `norm_bias_step`. The statement with `o_p(h²) + O_p(√(h/n))` itself is not formalised (open) |
| Theorem 19.1.2, p. 677 | LL bias `h²m''/2` | `biasLL`; not formalised (no proof in the book; Fan–Gijbels) |
| Figure 19.2 | | not formalised (figure) |

## §19.7 Asymptotic variance (pp. 679) — `FiniteSample`, `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| (19.4), p. 679 | `var[m̂_nw | X] = Σ Kᵢ²σ²(Xᵢ)/(Σ Kᵢ)²` | `eq_19_4` (with `fs_cov_linear`, `nw_eq_sum`) |
| Theorem 19.2.1, p. 679 | `var[m̂_nw | X] = R_Kσ²/(fnh) + o_p(1/(nh))` | `theorem_19_2_isop`; equivalently `nh·var →p R_Kσ²/f`: `theorem_19_2` (with `nwCondVar`, `cons_condVar_eq`) |
| Theorem 19.2.2, p. 679 | the same for LL | not formalised (no proof in the book; Fan–Gijbels) |
| p. 679 | roughness `R_K` | `roughness` |

## §19.8 AIMSE (pp. 679–681) — `AIMSE`, `Epanechnikov`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 680 | `AMSE(x) = h⁴B(x)² + R_Kσ²/(nhf)` | definition; integrated form (19.5) |
| (19.5), p. 680 | `AIMSE = h⁴B̄ + R_Kσ̄²/(nh)` | `aimse` |
| Theorem 19.3, (19.6), p. 680 | `h₀ = (R_Kσ̄²/(4B̄))^{1/5}n^{−1/5}` minimises (19.5), uniquely; `AIMSE = O(n^{−4/5})` | `theorem_19_3` (with `aimseD_min`, `aimse_amgm`), `theorem_19_3_rate`, `hOpt` |
| p. 680 | `AIMSE₀ ≃ 1.65(R_K⁴B̄σ̄⁸)^{1/5}n^{−4/5}` | `aimse_at_opt` (exact: `4^{−4/5} + 4^{1/5}`), `aimse_const_bounds` (`1.649 < · < 1.65`) |
| Theorem 19.4, p. 681 | Epanechnikov minimises the AIMSE | `theorem_19_4`, from `epan_roughness_le` (PSE Thm 17.4, proved here), `epan_roughness_add_le`, `epan_cross_nonneg`, `epan_quad_orth`, `epan_pointwise`; scale-free form `epan_roughness_le_scaled` (corrections 9) |
| p. 681 | efficiency losses 1%, 2%, 3% | `epan_efficiency_tri`, `epan_efficiency_gauss`, `epan_efficiency_rect` (corrections 6) |

## §19.9 Reference bandwidth (pp. 681–682) — `AIMSE`

| Source | Claim | Lean |
| --- | --- | --- |
| (19.7), p. 681 | `h₀ = (R_K/4)^{1/5}(σ̄²/(nB̄))^{1/5} ≃ 0.58(…)^{1/5}` | `eq_19_7` |
| footnote 3, p. 681 | `(R_K/4)^{1/5} ∈ [0.58, 0.59]` | `aimse_footnote3_epan`, `_gauss`, `_tri`, `_biweight`; rectangular exception `aimse_footnote3_rect` (corrections 5) |
| (19.8)–(19.9), p. 681 | ROT moment estimator `B̂`, `h_rot` | algorithm (a polynomial pilot fit); not formalised |
| p. 682 | numerical illustration (`h_rot = 0.551`) | not formalised (empirical) |

## §19.10 Estimation at a boundary (pp. 682–684)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 19.5, p. 683 | NW boundary bias `±hm'(x)μ_K` | not formalised (open; the interior machinery `bias_integral` carries over with one-sided integrals) |
| p. 684 | projected kernel `K*`, `σ²_{K*}`, `R_{K*}` | not formalised (definitions for Theorem 19.6) |
| Theorem 19.6, p. 684 | LL boundary bias and variance | not formalised (stated without proof; Cheng–Fan–Marron) |
| p. 684 | optimal boundary kernel; losses 1%, 1%, 3% | not formalised (narrative, cites literature) |
| Figure 19.3 | | not formalised (figure) |

## §§19.11–19.12 Residuals, prediction errors, cross-validation (pp. 685–687) — `FiniteSample`, `CrossValidation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 685 | leave-one-out NW `m̃₋ᵢ(x)` | `nwLoo` |
| (19.10), p. 685 | `ẽᵢ = Yᵢ − m̃₋ᵢ(Xᵢ)` | `looErr` |
| p. 685 | `Ỹᵢ` is not a function of `Yᵢ` | `nwLoo_indep_obs` |
| (19.11), p. 685 | `CV(h)` | `cvCrit` |
| Theorem 19.7, (19.12), p. 686 | `E[CV(h)] = σ² + IMSE_{n−1}(h)` | `theorem_19_7` (sample of `n + 1`, any measurable leave-one-out rule; `cvGen`, `imse`, `cv_term`; corrections 12); the step `ẽᵢ = eᵢ + m(Xᵢ) − m̃₋ᵢ(Xᵢ)` for NW is `looErr_decomp` |
| (19.13), p. 686 | `h_cv = argmin CV` | definition (numerical) |
| Figure 19.4 | | not formalised (figure) |

## §§19.13–19.14 Asymptotic distribution, undersmoothing (pp. 687–689) — `KernelAverages`, `Consistency`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 19.8, p. 687 | `m̂_nw(x) →p m(x)` | `theorem_19_8` (with `cons_nw_decomp`, `cons_error_avg`, `ka_consistent_local`, `ka_density_consistent`) |
| Theorem 19.8, p. 687 | `m̂_LL(x) →p m(x)` | not formalised (no proof in the book) |
| (19.14), p. 688 | `E[|e|ʳ | X = x] ≤ σ̄`, `r > 2` | `CondMomentBound` (instance in `npModel_instance`) |
| (19.15), p. 688 | `nh⁵ = O(1)` | hypothesis `hnh5` of `theorem_19_9` (instance `bandwidth_instance`) |
| Theorem 19.9, (19.16), p. 688 | `√(nh)(m̂_nw − m − h²B_nw) →d N(0, R_Kσ²/f)` | `theorem_19_9` (with `norm_bias_step`, `norm_clt`, `norm_lind_ineq`, `norm_eq_off_null`, `nwSample_measurable`) |
| Theorem 19.9, p. 688 | the LL version | not formalised (no proof in the book) |
| Theorem 19.10, p. 689 | `nh⁵ → 0`: `√(nh)(m̂_nw − m) →d N(0, R_Kσ²/f)` | `theorem_19_10`; LL version not formalised |
| footnote 6, p. 688 | higher smoothness allows `nh⁹ = O(1)` | not formalised (remark) |

## §§19.15–19.18 Variance estimation, standard errors, bands (pp. 689–692) — `FiniteSample`

| Source | Claim | Lean |
| --- | --- | --- |
| (19.17), p. 690 | NW estimator of `σ²(x)` from prediction errors, nonnegative | `sigma2Hat`, `sigma2Hat_nonneg` |
| p. 690 | `β̂ = (Z'KZ)⁻¹Z'Km + (Z'KZ)⁻¹Z'Ke`; `V_β̂ = (Z'KZ)⁻¹(Z'KDKZ)(Z'KZ)⁻¹` | `wlsMat`, `wlsCoef_eq_mulVec`, `wls_cond_mean`, `wls_cond_cov`, `wls_sandwich` |
| (19.18), p. 690 | White-type covariance estimator (positive semidefinite) | `eq_19_18_posSemidef` |
| (19.19), p. 691 | kernel density estimator | `fHat`, `fHat_nonneg`; consistency `ka_density_consistent` |
| (19.20), p. 691 | pointwise 95% interval | definition; not formalised |
| §19.18, pp. 691–692 | local nature | narrative |

## §§19.19–19.25 Applications, clustering, multiple regressors, partially linear (pp. 692–699)

| Source | Claim | Lean |
| --- | --- | --- |
| §19.19, §19.21 | wage and testscore applications | not formalised (empirical) |
| (19.21)–(19.25), pp. 693–695 | clustered LL, delete-cluster errors, covariance | not formalised (the algebra is that of `wlsCoef`, `wls_sandwich` with cluster blocks) |
| Proposition 19.1, p. 697 | multivariate NW/LL asymptotics | not formalised (stated without conditions or proof) |
| p. 697 | `d`-regressor AIMSE | `aimseD` |
| Theorem 19.11, p. 698 | `h ∼ n^{−1/(4+d)}`, `AIMSE = O(n^{−4/(4+d)})` | `theorem_19_11`, `theorem_19_11_rate` |
| §19.24, pp. 698–699 | Robinson's partially linear estimator | not formalised (asymptotics asserted with a reference) |
| §19.25 | software | not formalised |

## §19.26 Technical proofs (pp. 699–704)

| Source | Claim | Lean |
| --- | --- | --- |
| (19.27)–(19.28) | `E[m̂ | X] = m + b̂/f̂` | the same decomposition for `m̂` itself: `cons_nw_decomp` |
| (19.29) | change of variables `v = x + hu` | `ka_kernel_mean`, `ka_change_var`, `ka_integral_law` |
| (19.30) | Taylor expansions | `bias_taylor2`, `bias_taylor1` |
| (19.31)–(19.32) | `E b̂ = h²f B_nw + o(h²)` | `bias_integral`, `bias_product_bound` |
| (19.33)–(19.34) | `var b̂ = O(h/n)` | used in the form `nh·var(b̂ − h²Bf̂) → 0` inside `norm_bias_step` |
| proof of Thm 19.2.1 | `v̂ →p R_Kσ²f` | `ka_consistent_local` in `theorem_19_2` |
| proof of Thm 19.7, (19.35) | cross term vanishes, squared error integrates to the IMSE | `cv_term` (with Mathlib's `measurePreserving_piFinSuccAbove`) |
| (19.36)–(19.38) | `ĝ →p 0`, `nh var ĝ → R_Kσ²f` | `cons_error_avg` |
| proof of Thm 19.9 | Lindeberg condition from (19.14) | `norm_clt`, `norm_lind_ineq` |
| — | approximate identity, kernel-average WLLN | `ka_approx`, `ka_wlln`, `ka_consistent`, `ka_integrable_of_bdd`, `ka_local_bound`, `ka_tendsto_nhdsGT`, `norm_local_integrable` |

## Exercises (pp. 704–706) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 19.1 | rescaling `Y`: `m, B` scale by `c`, `σ², B̄, σ̄²` by `c²`, `h₀` unchanged | `exercise_19_1_bias`, `exercise_19_1_constants`, `exercise_19_1` |
| Exercise 19.2 | (19.6) minimises (19.5) | `exercise_19_2` (Theorem 19.3) |
| Exercise 19.3 | LL bias sign = sign of `m''` | `exercise_19_3` |
| Exercise 19.4 | linear `m`: `B_nw = βf'/f` and its sign | `exercise_19_4` |
| Exercise 19.5 | constant `m`: no finite optimal bandwidth | `exercise_19_5` (corrections 10) |
| Exercise 19.6 | Theorem 19.11 | `exercise_19_6` |
| Exercises 19.7–19.11 | empirical | not formalised (empirical) |

## Deferred material

None of the proposal's decision-6 DEFERRED items arises in Chapter 19.

## Supporting declarations

`ktab_integral_pow`, `ktab_integral_poly`, `ktab_integral_poly0`, `ktab_integral_abs`,
`ktab_sqrt_sq`, `rectKernel_isKernel`, `gaussKernel_isKernel`, `gaussKernel_apply`,
`epanKernel_isKernel`, `triKernel_isKernel`, `biweightKernel_isKernel`, `kern_integral_indicator`,
`kern_indicator_mul`, `kern_integrable_indicator`, `epanQuad`, `epan_integrable_mul`,
`epan_abs_bdd`, `epan_rpow_two_fifths_bounds`, `aimse_rpow_pow`, `aimse_fifth_root_bounds`,
`IsNormalizedKernel.*` accessors, `nwSample`, `NPModel.xSample`, `IsBSKernel`, `uniDens`,
`uniDens_isProb`, `uniDens_continuousAt`, `npInstLaw`, `npInstLaw_isProb`, `fs_mean_linear`.
