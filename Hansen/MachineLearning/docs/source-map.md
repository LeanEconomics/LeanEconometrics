# Source map: Hansen Chapter 29

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 29,
Machine Learning, pp. 922–957, with Exercises 29.1–29.10. Lean names are relative to
`Hansen.MachineLearning`; modules are in `HANMachineLearning/`. Departures and printed errors
are in [corrections](corrections.md).

Reused from dependencies (proposal decision 1, cited and not re-proved): Hayashi Ch 1
(`Hayashi.FiniteSampleOLS`: `ssr`, `olsCoef`, `olsResid`, `rsq`, `tss`, `eq_1_2_1`, `eq_1_2_2`,
`alg_quad_gram`, `alg_dot_mulVec`, `alg_gram_posDef_iff`, `meanVec`, `varMat`, `ErrorMoments`,
`moments_meanVec_affine`, `moments_varMat_affine`, `moments_crossCov_affine`,
`moments_ols_affine`, `moments_gaussian`); F1 (`vnorm`, `eq_A_2` Sherman–Morrison,
`basic_det_add_smul_vecMulVec`); F2 (`vectorsPNorm`, `vectors_vnorm_eq_pnorm`, `eq_B_11`
Hölder, `eq_B_12` Schwarz, `eq_B_13` Minkowski, `eq_B_24` Boole); Hansen Ch 3
(`lev_loo_moments`, `lev_collinear_wide`); Hansen Ch 4 (`exercise_4_23`, ridge mean); Hansen Ch 28
(`mallowsCp`, `mallowsR`, `theorem_28_5`). Mathlib: `HasSubgaussianMGF` and its sums and Chernoff
bound, `mgf_gaussianReal`, `gaussianReal_map_const_mul`, `variance_id_gaussianReal`,
`TendstoInDistribution.continuous_comp`, `iIndepFun_pi`, conditional expectation
(`condExp_condExp_of_le`, `condExp_mul_of_stronglyMeasurable_left`, `integral_condExp`),
`Real.tendsto_one_add_div_pow_exp`, `Real.exp_one_gt_d9`/`lt_d9`.

## §§29.1–29.4 Introduction, high-dimensional regression, p-norms (pp. 922–924) — `Norms`

| Source | Claim | Lean |
| --- | --- | --- |
| §§29.1–29.2 | overview, terminology | narrative; not formalised |
| p. 923 | ten binary variables fully interacted: 1024 regressors; twenty: over a million | `norms_saturated_count` |
| p. 923 | `p > n` ⇒ `X'X` has deficient rank | `norms_gram_singular_of_wide` (Hansen Ch 3 `lev_collinear_wide`) |
| p. 924 | `p`-norm, 1-norm, 2-norm, sup-norm, "0-norm" | `vectorsPNorm` (F2), `l1Norm`, `vnorm` (F1), Mathlib sup norm, `l0Norm`; `norms_pnorm_one`, `norms_pnorm_two` |
| p. 924 | "0-norm" only heuristically a norm | `norms_l0_not_homogeneous` |
| p. 924 | additivity `‖a‖ₚᵖ = ‖a₀‖ₚᵖ + ‖a₁‖ₚᵖ` | `norms_pnorm_additive`, `norms_pnorm_rpow`, `norms_l1_split` |
| (29.1) | Hölder | `eq_29_1` (F2 `eq_B_11`) |
| (29.2) | `|a'b| ≤ ‖a‖₁‖b‖∞` | `eq_29_2` |
| (29.3) | Minkowski | `eq_29_3` (F2 `eq_B_13`) |
| p. 924 | `‖a‖₁ ≥ ‖a‖₂ ≥ ‖a‖∞` | `norms_monotone` (`norms_vnorm_sq`) |
| (29.4) | `‖a‖₁ ≤ ‖a‖₂‖a‖₀^{1/2}` | `eq_29_4`, `norms_l1_on_le` |

## §29.5 Ridge regression (pp. 925–928) — `Ridge`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 925 | `β̂_ridge = (X'X + λIₚ)⁻¹X'Y`, well defined for `λ > 0`, even `p > n` | `ridgeCoef`, `ridge_posDef`, `ridge_smul_one_posDef`, `ridge_gram_posSemidef` |
| p. 925 | spectral argument `X'X + λIₚ = H'(D + Λ)H`, `rⱼ + λ > 0` | `ridge_spectral` |
| p. 925 | `SSE₂(β, λ)` minimised by ridge | `ridgeSSE`, `ridge_sse_expand`, `ridge_sse_decomp`, `ridge_isMin`, `ridge_unique_min`, `ridge_normal_eq` |
| (29.5) | first-order condition | `eq_29_5` |
| pp. 925–926 | constrained (dual) problem; `λ`–`τ` relation | `ridge_constrained`, `ridge_tau_eq` (corrections D4) |
| Figure 29.1 | dual geometry | figure; not formalised |
| p. 927 | group penalties `Λ = diag{λ₁Iₚ₁, …}` | `ridge_group_penalty`, `ridge_group_isMin` |
| p. 927 | leave-one-out estimator, prediction errors, `CV(λ)` | `ridgeLooCoef`, `ridgeLooResid`, `ridgeCV`; printed `XⱼYᵢ`: `theorem_29_1_printed_false` (corrections 2) |
| Theorem 29.1, (29.6) | LOO ridge errors | `theorem_29_1` (general `Λ`), `theorem_29_1_posDef`, `ridge_loo_lev_lt_one`, `ridge_cv_eq` (`ridgeResid`, `ridgeLev`) |
| p. 927 | practical minimisation of `CV(λ)` | remarks; not formalised |
| (29.7) | Mallows criterion | `ridgeMallows`, `ridge_fitted_linear`, `eq_29_7` |
| p. 928 | Li (1986) optimality | cited; not formalised |
| p. 928 | not invariant to rescaling | `ridge_not_scale_invariant` |
| p. 928 | software | not formalised |

## §§29.6–29.7 Statistical properties of ridge; illustration (pp. 928–930) — `RidgeMSE`

| Source | Claim | Lean |
| --- | --- | --- |
| (29.8) | bias `−λ(X'X + λIₚ)⁻¹β` | `eq_29_8` (`rmse_bias_alg`; mean from Hansen Ch 4 `exercise_4_23`) |
| (29.9) | variance `(X'X + λI)⁻¹X'DX(X'X + λI)⁻¹` | `eq_29_9` (`rmse_ridge_affine`) |
| p. 928 | MSE matrix | `mseMat`, `rmse_affine`, `rmse_memLp_affine` |
| Theorem 29.2 | ridge dominates OLS for `0 < λ < 2σ̲²/β'β` | false as printed: `theorem_29_2_printed_false`, `rmse_gaussian_instance`; homoskedastic (Theobald) `theorem_29_2`, `rmse_theobald_posDef` (corrections 1) |
| p. 928 | feasibility of the bound | remark; not formalised |
| (29.10) | HC3 and homoskedastic covariance estimators | `ridgeVarHC3`, `ridgeVarHom` (definitions) |
| p. 929 | pseudo-true `β* = (X'X + λI)⁻¹X'Xβ` | `rmse_pseudo_true` |
| p. 929 | `λ = o(√n)` undersmoothing | remark; not formalised |
| §29.7, Figure 29.2 | CPS illustration | empirical; not formalised |

## §§29.8–29.10 Lasso, penalty selection, computation (pp. 930–934) — `Lasso`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 930 | `SSE₁(β, λ)`, `β̂_Lasso = argmin` | `lassoSSE`, `IsLasso` |
| p. 930 | well defined for `λ > 0` even if `p > n` | `lasso_exists` |
| p. 930 | convexity | `lasso_convexOn` (`lasso_ssr_comb`, `lasso_dot_comb`, `lasso_l1_comb`) |
| p. 930 | first-order conditions | `LassoKKT`, `lasso_kkt_iff_sign`, `lasso_isLasso_of_kkt`, `lasso_kkt_of_isLasso`, `lasso_isLasso_iff_kkt` (`lasso_ssr_add`, `lasso_scalar_kkt`, `lasso_l1_add_single`) (corrections D4) |
| p. 930 | uniqueness | `lasso_fitted_unique` (fit and `‖β̂‖₁`), `lasso_unique_of_posDef` |
| p. 930 | dual constrained problem | `lasso_constrained` |
| Figure 29.3, p. 931 | cross-polytope geometry; Lasso path | figure; narrative; not formalised |
| p. 932 | orthonormal design: soft threshold at `λ/2` | `softThreshold`, `lasso_softThreshold_eq`, `lasso_orthonormal` |
| p. 932 | ridge `(1 + λ)⁻¹β̂_ols` under `X'X = I` | `ridge_orthonormal` (module `Ridge`) |
| p. 932 | selection = hard threshold; Lasso continuous, selection discontinuous | `hardThreshold`, `lasso_softThreshold_continuous`, `lasso_hardThreshold_not_continuous`, `lasso_softThreshold_ne_zero` |
| Figure 29.4 | transformations | figure; formulas above |
| p. 933 | not invariant to scaling or rotation | `lasso_not_scale_invariant`, `lasso_not_rotation_invariant` |
| p. 933 | applications | empirical; not formalised |
| §29.9 | CV and 1se penalty selection; Chetverikov et al. | algorithms; cited; not formalised |
| §29.10 | LARS algorithm and Lasso path | algorithm (Hansen omits the demonstration); not formalised |

## §§29.11–29.12 Asymptotic theory, approximate sparsity (pp. 934–937) — `LassoRates`

| Source | Claim | Lean |
| --- | --- | --- |
| (29.11), (29.12) | model; regression fit `(β̂ − β)'Qₙ(β̂ − β)` | hypotheses of `eq_29_32`, `rates_bounds` |
| p. 935 | partition `β = (β₀, β₁)`, cone `B` | `lassoSupp`, `rates_card_supp`, `rates_supp_compl`, `LassoCone` |
| Assumption 29.1, (29.13) | restricted eigenvalue condition | `RECondition`; instance `rates_rec_instance` |
| p. 935 | `λ_min(Qₙ) ≥ c²` sufficient | `rates_rec_of_eigen` |
| Theorem 29.3, (29.14)–(29.17) | Lasso rates | `theorem_29_3`, `theorem_29_3_det`, `theorem_29_3_prob_small`; instance `theorem_29_3_instance` (corrections 3, D2, D3) |
| pp. 936–937 | discussion: sub-Gaussian, BCCH self-normalised theory, sparsity | cited/remarks; sub-Gaussian maximal inequality proved (`eq_29_30`) |
| Assumption 29.2 | approximate sparsity | statement of `rates_approx_constant` (`r_K` as an `IsLeast`) |
| p. 937 | `Qₙ = I`, `β` constant ⇒ `r_K = δ` | `rates_approx_constant` |
| p. 937 | BCCH (2012) rates | cited; not formalised |

## §§29.13–29.14 Elastic net, post-Lasso (p. 938) — `Lasso`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 938 | elastic net criterion; Lasso (`α = 0`), ridge (`α = 1`) | `enetSSE`, `enet_alpha_zero`, `enet_alpha_one`; uniqueness `enet_unique` |
| p. 938 | `(α, λ)` by CV | algorithm; not formalised |
| p. 938 | post-Lasso | `postLasso` |
| p. 938 | orthonormal regressors: post-Lasso = selection (hard threshold) | `lasso_postLasso_orthonormal` |
| p. 938 | Belloni–Chernozhukov (2013) rates; PMS properties | cited; not formalised |

## §§29.15–29.18 Trees, bagging, random forests, ensembling (pp. 938–944) — `TreesBagging`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 939 | regression sample split; branch means | `branchMean`, `tree_mean_decomp`, `splitSSE`, `tree_split_min` |
| pp. 939–940 | growth and pruning algorithms; `C = Σê² + αN` | algorithms; `pruneCrit` (definition) |
| p. 940 | honest trees | algorithm; not formalised |
| p. 940 | bagging estimator | `bagEst` |
| pp. 940–941 | `E[θ̂_pms] = θ(1 − F₃(c, θ²))` via (28.38) | `bag_mean_pms` (`bagSel`, `bagSmooth`; from Hansen Ch 28 `eq_28_40`; no atoms `bag_nc_singleton`); the bagging estimator `θ̂_bag = g(θ̂)` under the parametric bootstrap: `bag_bagging` (corrections D6) |
| p. 941, Figure 29.5 | bagging smooths; MSE comparison | figure / numerical; not formalised |
| p. 942 | OOB: ≈63% in, ≈37% out | `bag_oob_count`, `bag_oob_tendsto`, `bag_oob_bounds` |
| (29.18) | infinitesimal jackknife | `ijVar` (definition) |
| p. 942 | subsampling | remark; not formalised |
| §29.17 | correlated bootstrap trees: variance of the average stays high | `forest_var_mean`, `forest_var_tendsto` |
| §29.17 | random forest algorithm; Wager–Athey normality; IJ consistency | algorithm; cited; not formalised |
| §29.18 | stacking = JMA | Hansen Ch 28 `avg_jma`; not restated |

## §29.19 Lasso IV (pp. 944–945) — `Inference`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 944 | model; `Γ` is `p × k` (printed `p × n`) | `lassoIV` (corrections 6) |
| p. 944 | `p > n` ⇒ 2SLS = least squares | `inf_tsls_eq_ols_of_wide` |
| p. 944 | Lasso IV, split-sample, cross-fit SSIV | `lassoIV`, `lassoSSIV` |
| Theorem 29.4, (29.19)–(29.21) | asymptotic normality | **deferred (proposal decision 6)**; normaliser misprint: `eq_29_20`, `eq_29_20_printed_false` (corrections 4, D1, D7) |
| p. 945 | interpretation; ivlasso | remarks; not formalised |
| proof of Thm 29.4, (29.35)–(29.40) | sketch | algebra: `eq_29_37`, `inf_schwarz`, `eq_29_40`, variance step `eq_29_27_moments`; the limits deferred (D1) |

## §§29.20–29.21 Double selection, post-regularisation (pp. 945–949) — `Inference`

| Source | Claim | Lean |
| --- | --- | --- |
| (29.22)–(29.24) | reduced form `η = β + γθ`, `U = e + Vθ`, `E[U | X] = 0` | `eq_29_24`, `inf_reduced_form_mean` |
| p. 946 | Figure 28.1(c) → 28.2 | corrections 7 |
| p. 946 | double-selection algorithm; BCH (2014) | algorithm; cited; not formalised |
| (29.25) | partialled-out equation | `eq_29_25` |
| p. 947 | post-regularisation algorithm | `postRegCoef` |
| pp. 947–948 | `m(θ, β)`, `∂m/∂β = −E[DX']` | `naiveMoment`, `inf_naive_moment_shift`, `inf_moment_shift` |
| p. 948 | `m_PR` two forms; Neyman orthogonality | `prMoment`, `inf_mPR_two_forms`, `inf_EVX_zero`, `inf_neyman_orthogonal` |
| Theorem 29.5, (29.26) | asymptotic normality of `θ̂_PR` | **deferred (proposal decision 6)**; REC for `η` (corrections 9, D1) |
| (29.41)–(29.44) | decomposition and negligibility | `eq_29_41` (exact); Hölder/Schwarz steps `eq_29_40`, `inf_schwarz`, `eq_29_2`; rates from `theorem_29_3`; the `o_p` limits deferred |
| p. 949 | PR vs DS comparison | narrative; not formalised |

## §29.22 Double/debiased machine learning (pp. 949–950) — `Inference`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 949 | DML2 by folds; stacked form | `dml2`, `inf_dml2_stack` |
| p. 950 | DML1 (missing `1/K`) | `dml1`, `dml1Printed`, `inf_dml_agree`, `inf_dml1_printed_false` (corrections 5) |
| Theorem 29.6 | asymptotic normality | **deferred (proposal decision 6)** (D1) |
| (29.27) | improved rate under sample splitting | conditional mean/variance step `eq_29_27_moments`; the `O_p` conclusion deferred |
| p. 950 | discussion; software | remarks; not formalised |

## §29.23 Technical proofs (pp. 951–955)

| Source | Claim | Lean |
| --- | --- | --- |
| proof of Thm 29.2 | MSE formulas; (29.28); `λ_min` step | `rmse_ridge`, `rmse_ols`, `eq_29_28`; invalid step (corrections 1) |
| proof of Thm 29.3, (29.29)–(29.30) | Gaussian tail, Boole | `rates_gaussian_subgaussian`, `rates_tail_abs`, `rates_column_subgaussian`, `rates_subgaussian_mono`, `eq_29_29`, `eq_29_30`, `eq_29_30_power`, `eq_29_30_printed_exponent` |
| (29.31)–(29.34) | basic inequality, cone, REC, rates | `eq_29_32`, `rates_cone`, `rates_bounds`, `theorem_29_3_det` (`rates_sqrt_div`) |
| proof of Thm 29.4 | sketch | see §29.19 |
| proof of Thm 29.5 | (29.41)–(29.44) | see §29.21 |

## §29.24 Exercises (p. 956) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 29.1 | prove Theorem 29.1 | `exercise_29_1` |
| Exercise 29.2 | (29.7) is Mallows | `exercise_29_2` (Hansen Ch 28 `theorem_28_5`) |
| Exercise 29.3 | (29.8), (29.9) | `exercise_29_3` |
| Exercise 29.4 | augmented least squares | `exercise_29_4` |
| Exercise 29.5 | OLS has the higher `R²` | `ridgeRsq`, `exercise_29_5` |
| Exercise 29.6 | duplicated regressors, ridge | `exercise_29_6` |
| Exercise 29.7 | duplicated regressors, Lasso | `exercise_29_7`, `exercise_29_7_indeterminate`, `exercise_29_7_sum` (`ex_dup_lassoSSE`, `ex_l1_add_eq_iff`) |
| Exercise 29.8 | `X²` in a tree with `X ≥ 0` | `exercise_29_8` |
| Exercises 29.9–29.10 | empirical | empirical; not formalised |

Deferred under proposal decision 6: the asymptotic distribution theory of Theorems 29.4
(Lasso IV, split-sample Lasso IV), 29.5 (post-regularisation Lasso) and 29.6 (DML).
