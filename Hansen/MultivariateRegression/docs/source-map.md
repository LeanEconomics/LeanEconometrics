# Source map: Hansen Chapter 11, Multivariate Regression

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 11,
pp. 307–331, with Exercises 11.1–11.15. Lean names are relative to
`Hansen.MultivariateRegression`; modules are in `HANMultivariateRegression/`. Departures and
printed errors are in [corrections](corrections.md).

Reused: F1 `Econometrics.MatrixAlgebra` (block-diagonal inverses `part_blockDiagonal_inv`,
`part_block_diag_mul_diag`, Theorem A.1.8 `theorem_A_1_8`, generalised eigenvalues `genEig`,
`genVecMat`, `geneig_reduction`, `minmax_gen_det_one_sub`, Ky Fan `extrema_kyFan_ratio`,
`eigenVec`, `eigen_quadForm`, `loewner_inv_antitone`, `annMat`, `psdSqrt`); F3
`Econometrics.SamplingDistributions` (`wishart`, `wishartStat`, `wish_sampleCov`,
`wish_mean_indep`, `gq_affine`, `gq_quadForm_idempotent`, `gq_mahalanobis`, `chiSq`, `fDist`,
`wish_hotelling_printed_false`); F4 `Econometrics.Asymptotics` (`theorem_6_8`, delta method;
`slutsky_tendstoInDistribution_id_of_hasLaw`); F5 (`erg_randomSample`); Hayashi Ch 1
(`meanVec`, `varMat`, `crossCov`, `moments_meanVec_affine`, `moments_varMat_affine`,
`gls_AVAt`); Hayashi Ch 4 (`mgmm_normal`, `mgmm_avar`, `prop_4_2`, `prop_4_3_a`, `prop_4_6_a`,
`prop_4_6_avar`, `prop_4_6_b`, `minst_all`, `minst_sur`); Hayashi Ch 8 (`mvr_logdet_trace`).

## §11.2 Regression systems (pp. 307–308) — `Systems`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.1)–(11.2) | `Yⱼ = Xⱼ'βⱼ + eⱼ`; `Y = X̄β + e` with block-diagonal `X̄ᵢ` | `sysXi`, `sys_xi_apply`, `sys_mulVec_apply` |
| p. 308 | stacked `Y`, `e`, `X̄` (`mn × k`) | `sysX`, `sysY` |
| (11.3), p. 308 | common regressors `X̄ᵢ = Iₘ ⊗ Xᵢ'` | `sys_common_kron` |

## §11.3 Least squares (pp. 308–310) — `Systems`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.4), p. 309 | `β̂ = (X̄'X̄)⁻¹X̄'Y = (∑X̄ᵢ'X̄ᵢ)⁻¹∑X̄ᵢ'Yᵢ` = equation-by-equation OLS | `sysLS`, `eqOLS`, `eq_11_4` |
| p. 309 | `X̄'X̄ = ∑ᵢX̄ᵢ'X̄ᵢ = diag(Xⱼ'Xⱼ)`; `X̄'Y = ∑ᵢX̄ᵢ'Yᵢ` with blocks `Xⱼ'Yⱼ` | `sys_gram_eq_sum`, `sys_gram_blockDiag`, `sys_moment_eq_sum`, `sys_moment_block` |
| (11.5) | `Σ̂ = n⁻¹∑êᵢêᵢ'` | `sysSigmaHat` |
| (11.6) | `B̂ = (X'X)⁻¹X'Y` | `eq_11_6`, `eq_11_6_sys` |

## §11.4 Expectation and variance (pp. 310–311) — `Systems`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.7), p. 310 | `β̂ − β = (X̄'X̄)⁻¹X̄'e`; `E[β̂ \| X] = β` | `sys_centred`, `sys_unbiased` |
| p. 310 | `var[β̂ \| X] = (X̄'X̄)⁻¹(∑X̄ᵢ'ΣᵢX̄ᵢ)(X̄'X̄)⁻¹` | `obsBlock`, `sys_sandwich_sum`, `sys_var` |
| p. 310 | common regressors: `(I ⊗ (X'X)⁻¹)(∑Σᵢ ⊗ XᵢXᵢ')(I ⊗ (X'X)⁻¹)` | `sys_var_common` (`sys_common_gram_inv`, `sys_common_gram_det`, `sys_common_sandwich_apply`) |
| (11.8), p. 311 | homoskedastic form; `Σ ⊗ (X'X)⁻¹` | `sys_var_homo`, `sys_var_common_homo` |

## §11.5 Asymptotic distribution (pp. 311–312) — `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.9) | equation-wise projection model, i.i.d. sampling ⇒ ergodic stationary | `msys_stationary` (F5 `erg_randomSample`); Hayashi's `MEAssumptions` |
| p. 311 | CLT `n^{-1/2}∑X̄ᵢ'eᵢ →d N(0, Ω)` | inside Hayashi `mgmm_normal` (`me_clt`) |
| (11.10)–(11.12) | `Ω` under homoskedasticity / common regressors | `exercise_11_1`, `exercise_11_2`, `exercise_11_3` |
| **Theorem 11.1** | `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)` | `theorem_11_1` (with `msys_sandwich_one`, `msys_Q_transpose`, `msys_est_ols`); instance `msys_ols_instance` |
| (11.13)–(11.14) | `Q = Iₘ ⊗ E[XX']`; `V_β = Σ ⊗ E[XX']⁻¹` | `exercise_11_5`, `exercise_11_6` (`ex_kron_sandwich`) |
| **Theorem 11.2** | delta method, `V_θ = R'V_βR` | `theorem_11_2` |

## §11.6 Covariance matrix estimation (pp. 312–313) — `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 312 | `V̂_β̂`, `V̂⁰_β̂`; common-regressor forms | the robust estimator is `sandwich (meSxz z z n ω) 1 (meShat …)` (Hayashi); forms not restated |
| **Theorem 11.3** | `nV̂_β̂ →p V_β`; `nV̂⁰_β̂ →p V⁰_β` | `theorem_11_3` (robust); the homoskedastic part not formalised (corrections 13) |
| p. 313 | `V̂_θ̂ = R̂'V̂_β̂R̂` | definitional; not restated |

## §11.7 SUR (pp. 313–315) — `SUR`, `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.15)–(11.16) | GLS after premultiplying by `Σ^{-1/2}` | `eq_11_16` |
| (11.17) | `(X̄'(Iₙ ⊗ Σ⁻¹)X̄)⁻¹X̄'(Iₙ ⊗ Σ⁻¹)Y`, equal to (11.16) | `sysGLSv`, `eq_11_17`, `sur_moment_sum` |
| (11.18) | SUR with `Σ̂` | `sysGLSv X Σ̂⁻¹`; asymptotically Hayashi's `surEst` |
| p. 314 | iterated SUR | `mle_eq_iterated_sur` (fixed point) |
| **Theorem 11.4** | `√n(β̂_sur − β) →d N(0, V*_β)`, `V*_β = E[X̄'Σ⁻¹X̄]⁻¹` | `theorem_11_4`; instance `msys_sur_instance` |
| **Theorem 11.5** | `V*_β ≤ V_β` | `theorem_11_5` (`sysE`, `sur_quad_sysE`, `sur_integrable_sandwich`, `sur_pointwise_nonneg`) |
| p. 315 | `V̂_β̂ = (∑X̄ᵢ'Σ̂⁻¹X̄ᵢ)⁻¹` | Hayashi's `tslsShat` form in `theorem_11_6` |
| **Theorem 11.6** | `nV̂_β̂ →p V*_β` (printed `V_β`) | `theorem_11_6` (corrections 5) |
| p. 315 | Arnold Zellner biography; Stata `sureg` | not formalised (biography, software) |

## §11.8 SUR = least squares (pp. 315–316) — `SUR`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 315 | common regressors: `β̂_sur = β̂_ols` | `sur_eq_ols_common` (`sur_resid_apply`, `sur_ols_normal`, `sur_inv_mulVec_of`) |
| p. 316 | `Σ` diagonal: `Σ^{-1/2}X̄ᵢ = X̄ᵢdiag(I σⱼ^{-1/2})`, SUR = OLS | `sur_diag_scaling`, `sur_eq_ols_diag`; printed `σⱼ^{-1/2}` `sur_diag_printed_false` (corrections 6) |
| p. 316 | nested/restricted models discussion | narrative; not formalised |

## §11.9 Maximum likelihood (pp. 316–317) — `MLE`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 316 | density and log-likelihood `ℓₙ(β, S)` | `sysLogLik`, `sysRSS`, `sysResid`; trace form `mle_rss_trace`, `mle_loglik_trace` |
| p. 316 | FOC in `β` | `mle_normal_eq`, `mle_rss_decomp`, `mle_beta_step` (`sysG`) |
| p. 316 | FOC in `S` (`∂ log det S = S⁻¹`, `∂ tr(AB) = A'`) | `mle_sigma_step` (Hayashi `mvr_logdet_trace`; F1 `calc_logdet_posDef`) |
| p. 316 | `β̂_mle` = GLS at `Σ̂_mle`, `Σ̂_mle` = residual covariance; MLE = iterated SUR | `mle_eq_iterated_sur` |
| p. 316 | common regressors: `β̂_mle = β̂_ols`, `Σ̂_mle = Σ̂_ols` | `mle_common` (also Hayashi `mvr_ml_eq_ols`) |

## §11.10 Restricted estimation (p. 317)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 317 | pointers to minimum distance (Ch 8) and GMM (§13.18) | narrative; not formalised |

## §11.11 Reduced rank regression (pp. 317–320) — `ReducedRank`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.19) | model; `B = GA'` non-uniqueness, normalisation | not restated (definitional) |
| p. 318 | `Â(G)`, `Σ̂(G)` by FWL; concentrated likelihood | `rrS`, `rrA`, `rrLogLik` (the least-squares concentration step is Hayashi's `mvr_ml_eq_ols` with Frisch–Waugh–Lovell; not restated) |
| p. 318, Theorem A.1.8 step | `det Σ̂(G) = det(Ỹ'Ỹ)det(G'(X̃'X̃ − A)G)/det(G'X̃'X̃G)` | `eq_11_20_det`, `rr_det_normalised`, `rr_sub_eq`, `rr_A_isHermitian` |
| (11.20) | `Ĝ` = generalised eigenvectors, `Ĝ'X̃'X̃Ĝ = I` | `theorem_11_7_min`, `theorem_11_7_argmin` |
| **Theorem 11.7** | `Ĝ_mle`; maximised likelihood with `∑log(1 − λ̂ⱼ)` | `theorem_11_7_min`, `theorem_11_7_argmin`, `theorem_11_7_loglik`, `rr_genEig_lt_one`, `rr_det_pos`; printed constant `theorem_11_7_printed_const_false` (corrections 7) |
| (11.21), p. 319 | `Â⊥`, dual eigenvalue relation, `Â⊥'Â = 0`, `Ẽ'Ẽ` form | not formalised (the dual relation is F1 `theorem_A_5`, `theorem_A_5_vec`); corrections 8 |
| p. 318–320 | MATLAB/R commands | software; not formalised |

## §11.12 Principal component analysis (pp. 320–322) — `PCA`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 321 | `var[h'X] = h'Σh` | `pca_var_linear` |
| **Definition 11.1** | principal components | `IsPCWeight` |
| **Theorem 11.8** | `hⱼ` the eigenvectors, variance `λⱼ` | `theorem_11_8` (`pca_bound`) |
| p. 321 | `var[U] = H'ΣH = D`, shares `dⱼ/tr Σ` | `pca_var_U`, `pca_shares` |
| Tables 11.1–11.2, pp. 321–322 | Duflo–Dupas–Kremer application | empirical; not formalised |

## §11.13 Factor models (pp. 322–324) — `Factors`

| Source | Claim | Lean |
| --- | --- | --- |
| (11.22)–(11.23) | factor model `X = ΛF + u` | stacked representation in `eq_11_24` |
| (11.24) | `Σ = ΛΛ' + Ψ` | `eq_11_24`, `factor_block_sandwich` |
| (11.25) | Gaussian log-likelihood; MLE numerical | the log-likelihood depends on the data through `Σ̂` only (the form of (11.25)); MLE computation not formalised (numerical) |
| p. 323 | Bartlett scores: `F̂ = F + (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u`, unbiased, variance `(Λ'Ψ⁻¹Λ)⁻¹` | `factor_bartlett_eq`, `factor_bartlett_var` |
| p. 324 | `A = E[FX']E[XX']⁻¹ = Λ'Σ⁻¹`; `E[FX'] = Λ'` | `factor_proj_coef`, `factor_cov_FX` |
| p. 324 | regression scores biased: `E[F* \| F] = Λ'Σ⁻¹ΛF` | `factor_regscore_bias` |
| p. 324 | MSE `I − Λ'(ΛΛ' + Ψ)⁻¹Λ`, smaller than the Bartlett MSE | `factor_regscore_mse`, `factor_woodbury`, `factor_mse_compare`, `factor_sigma_transpose` |
| p. 324 | rotations not identified | `factor_rotation` |
| p. 324 | choosing `r`; LR test; software | not formalised (advice, software) |

## §11.14 Approximate factor models (pp. 324–327) — `ApproxFactors`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 325 | LS criterion; `F̂ᵢ(Λ) = (Λ'Λ)⁻¹Λ'Xᵢ`; concentrated criterion `tr Σ̂ − tr((Λ'Λ)⁻¹Λ'Σ̂Λ)` | `afmCrit`, `afmSigma`, `afm_sigma_isHermitian`, `afm_proj`, `afm_sum_quad`, `afm_concentrated` |
| **Theorem 11.9** | `Λ̂ = ĤD̂^{1/2}`, `F̂ᵢ = D̂^{-1/2}Ĥ'Xᵢ`, normalisation | `theorem_11_9_lower`, `theorem_11_9`, `afm_H_facts` |
| p. 326 | inconsistency for fixed `k`; parameter counting | remark; not formalised |
| **Assumption 11.1** | `λ_max(Ψ) ≤ B`, `λ_min(Λ'Λ) → ∞` | `Assumption111`; instance `afm_assumption111_instance` |
| p. 326–327 | `F̂ᵢ = F + D⁻¹Λ'u`, unbiased, `var = D⁻¹Λ'ΨΛD⁻¹ ≤ B/λ_min(Λ'Λ) → 0` | `afm_factor_eq`, `afm_factor_var`, `afm_symm_dot`, `afm_quad_bound`, `afm_var_tendsto` |
| p. 326–327 | Bai (2003) joint `n, k → ∞` | cited in the book; not formalised |

## §11.15 Factor models with additional regressors (p. 327)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 327 | iterative algorithm | algorithm; not formalised |

## §11.16 Factor-augmented regression (pp. 327–328) — `ApproxFactors`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 328 | `β̂` second step; `plim β̂ = β*` (11.26) | the probability limit by the WLLN and CMT is not restated |
| (11.26) | `β* = (I + D⁻¹Λ'ΨΛD⁻¹)⁻¹β` | `eq_11_26` |
| p. 328 | `‖D⁻¹Λ'ΨΛD⁻¹‖ ≤ B‖D⁻¹‖ → 0` | `afm_quad_bound`, `afm_var_tendsto` (the same matrix) |
| p. 328 | `β* → β` as `k → ∞`; asymptotic normality needs `n^{-1/2}λ_min → ∞` | the limit of `β*` not formalised (open item); the normality remark is cited |

## §11.17 Multivariate normal (pp. 328–330) — `Wishart`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 329 | `Y ~ N(μ, Iₙ ⊗ Σ)` | F3's stacked-sample representation |
| **Definition 11.2** | `W_m(n, Σ)` | `def_11_2` (F3 `wishart`; corrections 4) |
| p. 329 | `W₁(n, σ²) = σ²χ²ₙ` | F3 `wish_one` |
| **Theorem 11.10** | `Σ̂ ~ W_m(n − 1, Σ/(n − 1))` | `theorem_11_10` (F3 `wish_sampleCov`) |
| **Theorem 11.11** | `(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}/(α'Σ⁻¹α)` | `theorem_11_11`, `theorem_11_11_book`; core `wsh_core`; tools `wsh_congr`, `wsh_mat_kron`, `wsh_householder`, `wsh_hh_norm`, `wsh_inv_entry`, `wsh_det_of_quad`, `wsh_rest_det`, `wsh_gram_det_iff`, `wsh_split`, `wsh_select_law`, `wsh_map_prod_section`, `wsh_quad_fixed`, `wsh_quad_law`, `wsh_quad_split`, `wsh_ae_det`, `wsh_measurable_*`, `wsh_stat_eq`, `wsh_sum_split`, `wsh_mulVec_split` (corrections 3) |
| p. 329 | Hotelling's `T²` | F3 `wishHotelling` |
| **Theorem 11.12** | `T² ~ m(n − 1)/(n − m) F(m, n − m)` | `theorem_11_12` (all `m`; `wsh_mean_law`, `wsh_inv_smul`); printed scaling `theorem_11_12_printed_false` (corrections 1–2) |

## §11.18 Exercises (pp. 330–331) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 11.1 | (11.10) | `exercise_11_1` (`ex_tower`) |
| Ex 11.2 | (11.11) | `exercise_11_2` (`exComX`, `ex_comX_sandwich`) |
| Ex 11.3 | (11.12) | `exercise_11_3` |
| Ex 11.4 | Theorem 11.1 | `theorem_11_1` |
| Ex 11.5 | (11.13) | `exercise_11_5` |
| Ex 11.6 | (11.14) | `exercise_11_6` |
| Ex 11.7 | Theorem 11.2 | `theorem_11_2` |
| Ex 11.8 | Theorem 11.3 | `theorem_11_3` |
| Ex 11.9 | (11.16) | `eq_11_16` |
| Ex 11.10 | (11.17) | `eq_11_17` |
| Ex 11.11 | Theorem 11.4 | `theorem_11_4` |
| Ex 11.12 | Theorem 11.5 via the hint | `theorem_11_5`, `sur_hint_ineq` |
| Ex 11.13 | Theorem 11.6 | `theorem_11_6` |
| Ex 11.14(a) | consistency of `β̂` | `exercise_11_14_tsls` (β̂ is 2SLS) and `exercise_11_14_moment`; consistency is Hayashi Ch 3 2SLS (not restated) |
| Ex 11.14(b) | limit under `β = 0` | not formalised beyond the reduction to 2SLS with error `e` (`exercise_11_14_c`) |
| Ex 11.14(c) | why `β = 0` simplifies | `exercise_11_14_c` |
| Ex 11.14(d) | test of `β = 0` | not formalised (Wald test of the 2SLS coefficients, Hayashi Ch 3) |
| Ex 11.15(a) | the estimators | `exercise_11_15_a` |
| Ex 11.15(b) | joint asymptotic distribution | `theorem_11_1` (common regressors) |
| Ex 11.15(c) | test of `β₁ = β₂` | `exercise_11_15_c` (restriction matrix, full rank); the Wald limit is Hayashi `mgmm_wald` |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
