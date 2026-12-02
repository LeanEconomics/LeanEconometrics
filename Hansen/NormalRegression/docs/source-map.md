# Source map: Hansen Chapter 5

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 5,
Normal Regression, pp. 138–155, with Exercises 5.1–5.12. Lean names are relative to
`Hansen.NormalRegression`; modules are in `HANNormalRegression/`. Departures and printed errors
are in [corrections](corrections.md).

Reused from dependencies. F3 (`Econometrics.SamplingDistributions`, `EMFSamplingDistributions`):
`chiSq`, `studentT`, `fDist`, `ncChiSq`, `quantile`, `gq_affine`, `gq_normSq`, `gq_mahalanobis`,
`gq_quadForm_scaled`, `gq_cochran_indep`, `gq_indepFun_mulVec`, `gq_standardise`,
`gq_orthogonal_scaled`, `gq_whitening`, `nc_quadForm_multivariateGaussian`, `tf_hasLaw_studentT`,
`tf_hasLaw_fDist`, `gc_condDistrib`, `gc_indep`, `gc_condExp`, `gc_resid_law`, `gc_resid_mean`,
`chisq_mean_variance`, `quantile_cdf_neg`, `cv_*`. Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS`,
`HAYFiniteSampleOLS`): `olsCoef`, `olsResid`, `olsS2`, `fitted`, `leverage`, `ssr`, `logLik`,
`tRatio`, `pValueT`, `scoreBeta`, `scoreGamma`, `eq_1_4_2`, `normal_linear`, `normal_q_chiSq`,
`prop_1_3`, `prop_1_5`, `review_1_5_5`, `eq_1_5_13a`, `eq_1_5_13b`, `eq_1_5_15`, `eq_1_5_16`,
`prop_1_6`, `cr_sigma2_bound`, `review_1_4_7`, `cr_s2_not_attained`. F1
(`Econometrics.MatrixAlgebra`): `projMat`, `annMat`, the `idem_*` API,
`part_fromCols_mul_fromRows`. Hansen Chapter 3 (`Hansen.LeastSquaresAlgebra`): `sigmaHat2`,
`eq_3_28`, `looResid`, `theorem_3_7`, `res_projMat_mul_range`, `prt_gram_blocks`. Hansen Chapter 4
(`Hansen.LeastSquaresRegression`): `covHom`, `stdErr`, `covSandwich`, `covHC0`–`covHC3`,
`stdResid`. "Corollary of X" means Hansen's form is stated here with the proof X.

Conditioning on `X` is formalised for a fixed regressor matrix (corrections, item 5); the
hypothesis `hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • 1)) P` is `e | X ~ N(0, Iₙσ²)`.

## §5.1–5.2 Introduction, the normal distribution (pp. 138–140) — `NormalDistribution`

| Source | Claim | Lean |
| --- | --- | --- |
| §5.1 | introduction | narrative; not formalised |
| p. 138 | `φ(x) = (2π)^{−1/2} exp(−x²/2)`, `Φ` | Mathlib `gaussianPDFReal`, `gaussianReal`; F3 `normPDF`, `normCDF`; `nd_pdf_abs` |
| Figure 5.1 | plots of `φ`, `Φ` | not formalised (figure) |
| Theorem 5.1.1, p. 139 | integer moments finite | `theorem_5_1_1` (from Mathlib `memLp_id_gaussianReal`) |
| Theorem 5.1.2 | odd moments zero | `theorem_5_1_2` |
| Theorem 5.1.3 | `E Z^{2m} = (2m − 1)!!` | `theorem_5_1_3` |
| Theorem 5.1.4 | `E|Z|^r = 2^{r/2}Γ((r + 1)/2)/√π` | `theorem_5_1_4` (for `r > −1`; corrections, item 7), with `nd_abs_moment_halfline` |
| Theorem 5.1 | the four parts for a random variable `Z ~ N(0, 1)` | `theorem_5_1` |
| p. 139 | `X = μ + σZ ~ N(μ, σ²)`, density, mean, variance | Mathlib `gaussianReal_map_const_mul`, `gaussianReal_map_add_const`, `integral_id_gaussianReal`, `variance_id_gaussianReal`; density not restated |
| pp. 139–140 | cdf and quantile commands (MATLAB, R, Stata) | software; not formalised (the functions are `cdf` and F3 `quantile`) |

## §5.3 Multivariate normal distribution (pp. 140–141) — `NormalDistribution`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 140 | `Z ~ N(0, Iₖ)`: density, independent coordinates | F3 `gq_coord`; density not derived (corrections, item 15) |
| p. 141 | `X = μ + BZ ~ N(μ, BB')`; density for `Σ > 0` | Mathlib `multivariateGaussian`; density not derived (corrections, item 15) |
| Theorem 5.2, p. 141 | `Y = a + BX ~ N(a + Bμ, BΣB')` | `theorem_5_2` (corollary of F3 `gq_affine`) |
| p. 141 | components of a multivariate normal are normal | Mathlib `measurePreserving_eval_multivariateGaussian` |
| Theorem 5.3.1 | `E[X] = μ`, `var[X] = Σ` | Mathlib `integral_id_multivariateGaussian`, `covariance_eval_multivariateGaussian` |
| Theorem 5.3.2 | jointly normal: uncorrelated ⇔ independent | `theorem_5_3_2` (corrections, item 8) |
| Theorem 5.3.3 | = Theorem 5.2 | `theorem_5_2` |
| Theorem 5.3.4 | `X'X ~ χ²ₖ` | `theorem_5_3_4` (corollary of F3 `gq_normSq`) |
| Theorem 5.3.5 | `X'Σ⁻¹X ~ χ²ₖ` | `theorem_5_3_5` (corollary of F3 `gq_mahalanobis`) |
| Theorem 5.3.6 | `X'Σ⁻¹X ~ χ²_r(μ'Σ⁻¹μ)` | F3 `nc_quadForm_multivariateGaussian` (same statement) |
| Theorem 5.3.7 | `Z/√(Q/k) ~ t_k` | F3 `tf_hasLaw_studentT` (same statement) |
| Theorem 5.3.8 | conditional distributions `Y | X`, `X | Y` | F3 `gc_condDistrib` (same statement; `X | Y` by exchanging roles), `gc_condExp` |

## §5.4 Joint normality and linear regression (p. 142) — `NormalDistribution`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 142 | `Y = X'β + α + e`; `(e, X)` jointly normal, uncorrelated, hence independent; `E[e | X] = 0`, `E[e² | X] = σ²`; `e ~ N(0, σ²)` independent of `X` | `nd_sec_5_4` (vector `Y` allowed; corrections, item 9), instance `nd_sec_5_4_instance` |
| p. 142 | "can also be deduced from Theorem 5.3.7" | should be 5.3.8 (corrections, item 2): F3 `gc_condDistrib` |

## §5.5 Normal regression model (pp. 142–144) — `Likelihood`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.1), p. 142 | `Y = X'β + e`, `e ~ N(0, σ²)` | the hypothesis `hε` with `y = X *ᵥ β + e`; instance `nr_instance` |
| p. 142 | normal regression broader than joint normality | narrative; not formalised |
| p. 142 | `f(y | x) = (2πσ²)^{−1/2} exp(−(y − x'β)²/(2σ²))` | Mathlib `gaussianPDFReal (x'β) σ²` |
| p. 143 | `f(y₁, …, yₙ | x₁, …, xₙ) = Lₙ(β, σ²)` | `lik_density_product`, `lik_ssr_sum` |
| (5.2), p. 143 | `ℓₙ = log Lₙ = −(n/2)log(2πσ²) − (2σ²)⁻¹Σ(Yᵢ − Xᵢ'β)²` | `eq_5_2` (= Hayashi `logLik`) |
| (5.3), p. 143 | `(β̂_mle, σ̂²_mle) = argmax ℓₙ` | `eq_5_3` (corollary of Hayashi `prop_1_5`; corrections, item 6: `lik_unbounded_of_resid_zero`, `lik_resid_pos_ae`) |
| (5.4)–(5.5), p. 143 | first-order conditions | `eq_5_4_5_5` (Hayashi `eq_1_5_13a`, `eq_1_5_13b`, `review_1_5_5`) |
| p. 143 | `β̂_mle = β̂_ols`, `σ̂²_mle = σ̂²` (3.26) | `eq_5_3`, `lik_sigmaHat2_eq` |
| (5.6), p. 144 | `ℓₙ(β̂_mle, σ̂²_mle) = −(n/2)log(2πσ̂²_mle) − n/2` | `eq_5_6` |
| p. 144 | loss functions and likelihoods; Gauss box | narrative, biography; not formalised |

## §§5.6–5.9 Exact sampling distributions (pp. 144–147) — `Distributions`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 144 | `e | X ~ N(0, Iₙσ²)` | the hypothesis `hε` |
| p. 144 | `β̂ − β | X ~ N(0, σ²(X'X)⁻¹)` | Hayashi `eq_1_4_2` |
| Theorem 5.4, p. 145 | `β̂ | X ~ N(β, σ²(X'X)⁻¹)` | `theorem_5_4` |
| (5.7), p. 145 | `β̂ⱼ | X ~ N(βⱼ, σ²[(X'X)⁻¹]ⱼⱼ)` | `eq_5_7` |
| Theorem 5.5, p. 145 | Kinal (1980) | deferred (proposal decision 6) |
| p. 145 | `ê = Me ~ N(0, σ²M)`; stacked `(β̂ − β, ê)` with zero cross-covariance | `theorem_5_6` |
| Theorem 5.6, p. 146 | `ê | X ~ N(0, σ²M)`, independent of `β̂` | `theorem_5_6` |
| p. 146 | `β̂` independent of any function of `ê` (`êᵢ`, `s²`, `σ̂²`) | `theorem_5_7` (for `s²`); `exercise_5_6`, `exercise_5_7`; Mathlib `IndepFun.comp` |
| p. 146 | `(n − k)s² = e'Me`, spectral decomposition, `u = H'e` | Hayashi `normal_q_chiSq` (via F3 `gq_quadForm_scaled`, rank `n − k` F1 `idem_rank_annMat`) |
| Theorem 5.7, p. 146 | `(n − k)s²/σ² ~ χ²_{n−k}`, independent of `β̂` | `theorem_5_7` |
| p. 146 | `(β̂ⱼ − βⱼ)/√(σ²[(X'X)⁻¹]ⱼⱼ) ~ N(0, 1)` | Hayashi `eq_1_4_3` |
| p. 147 | `T = (β̂ⱼ − βⱼ)/s(β̂ⱼ)`, `s(β̂ⱼ)` from (4.42) | `tStat`, `dist_tStat_eq` (= Hayashi `tRatio`), `dist_stdErr_pos_ae` |
| Theorem 5.8, p. 147 | `T ~ t_{n−k}` | `theorem_5_8` (corollary of Hayashi `prop_1_3`) |
| p. 147 | pivotal; robust t-statistics not `t_{n−k}` | discussion; not formalised |

## §§5.10–5.12 Confidence intervals and the t test (pp. 147–151) — `Distributions`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 148 | definition of a `1 − α` interval, coverage | the probabilities in `eq_5_9`, `theorem_5_9`, `theorem_5_11` |
| p. 148 | the "silly" interval with perfect coverage | illustration; not formalised |
| (5.8), p. 148 | `Ĉ = [β̂ − c·s(β̂), β̂ + c·s(β̂)] = {β : |T(β)| ≤ c}` | `eq_5_9` (set identity on `s(β̂) > 0`) |
| (5.9), p. 148 | `P[β ∈ Ĉ] = P[|T| ≤ c] = F(c) − F(−c) = 2F(c) − 1` | `eq_5_9`, `dist_studentT_Icc` |
| Theorem 5.9, p. 148 | `c = F⁻¹(1 − α/2)` gives coverage `1 − α` | `theorem_5_9` |
| (5.10), Theorem 5.10, p. 149 | `n − k ≥ 61` ⇒ coverage of `β̂ ± 2s(β̂)` at least `0.95` | not formalised: certified numerical `t` quantile (corrections, item 14) |
| (5.11)–(5.12), p. 149 | `P[c₁ ≤ (n − k)s²/σ² ≤ c₂] = 1 − α`; `Ĉ = [(n − k)s²/c₂, (n − k)s²/c₁]` | `theorem_5_11` (with `dist_chiSq_quantile_pos`) |
| Theorem 5.11, p. 149 | `P[σ² ∈ Ĉ] = 1 − α` | `theorem_5_11` |
| (5.13)–(5.14), p. 150 | `H₀ : β = β₀`, `|T|` | `theorem_5_12` |
| p. 150 | `P[Reject | H₀] = 2(1 − F(c))` | `theorem_5_12`; F3 `cv_studentT_critical` |
| Theorem 5.12, p. 151 | `T ~ t_{n−k}`; `P[|t_{n−k}| ≥ c] = α` ⇒ size `α` | `theorem_5_12` |
| p. 151 | p-value `p = 2(1 − F_{n−k}(|T|))`; reject iff `p < α` | Hayashi `pValueT`; `dist_pvalue_lt_iff` |
| p. 151 | interpretation of p-values | discussion; not formalised |

## §5.13 Likelihood ratio test (pp. 151–153) — `LikelihoodRatio`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.15)–(5.17), p. 151 | `Y = X₁'β₁ + X₂'β₂ + e`, `H₀ : β₂ = 0`, null model | `X = fromCols X₁ X₂`; `lr_null_mean`, `lr_fromCols_mul_sel` |
| p. 152 | restricted MLE is OLS on `X₁`; `σ̃²`; maximised restricted log-likelihood | `eq_5_3`, `eq_5_6` applied to `X₁` |
| (5.18), p. 152 | `LR = 2(ℓₙ(β̂, σ̂²) − ℓₙ(β̃₁, σ̃²)) = n log(σ̃²/σ̂²)` | `lrStat`, `eq_5_18` |
| (5.19), p. 152 | `F = ((σ̃² − σ̂²)/q)/(σ̂²/(n − k))` | `fStat` |
| p. 152 | `nσ̂² = e'Me`, `nσ̃² = e'M₁e` | Chapter 3 `eq_3_28` (label slip `M` for `M₁`: corrections, item 3) |
| p. 152 | `M₁ − M = P − P₁` idempotent of rank `q`; `(M₁ − M)M = 0` | `lr_annDiff`, `lr_proj_mul` |
| p. 152 | `e'(M₁ − M)e ~ χ²_q`, independent of `e'Me`; `F ~ F_{q,n−k}` | `theorem_5_13` |
| p. 152 | critical value with `P[F_{q,n−k} ≥ c] = α`; p-value `1 − G_{q,n−k}(F)`; reject iff `p < α` | `lr_fDist_critical`, `lr_pvalue_lt_iff` |
| Theorem 5.13, p. 152 | `F ~ F_{q,n−k}` under `H₀`; the test has size `α` | `theorem_5_13` (also Hayashi `prop_1_4` with `R = [0 I_q]`) |
| p. 152 | Stata command | software; not formalised |

## §5.14 Information bound (p. 153) — `InformationBound`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 153 | scores `σ⁻²ΣXᵢeᵢ`, `(2σ⁴)⁻¹Σ(eᵢ² − σ²)` | `ib_scores` (Hayashi `eq_1_5_13a`, `eq_1_5_13b`); at the truth Hayashi `scoreBeta`, `scoreGamma` |
| (5.20), p. 153 | `𝓘 = diag(X'X/σ², 2σ⁴/n)` | corrected `eq_5_20` (`n/(2σ⁴)`); `eq_5_20_printed_false`, `eq_5_20_printed_false_instance` (corrections, item 1) |
| p. 153 | `𝓘⁻¹ = diag(σ²(X'X)⁻¹, 2σ⁴/n)` | Hayashi `eq_1_5_16` |
| p. 153 | lower bounds `σ²(X'X)⁻¹` for `β`, `2σ⁴/n` for `σ²` | Hayashi `prop_1_6` (OLS attains the bound for `β`), `cr_sigma2_bound` (with `cr_sigma2_instance`) |
| p. 153 | `var[s²] = 2σ⁴/(n − k) > 2σ⁴/n`; `s²` not Cramér–Rao efficient | `exercise_5_12` (Hayashi `review_1_4_7`, `cr_s2_not_attained`) |

## §5.15 Exercises (pp. 153–154) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 5.1 | `Q ~ χ²_r`: `E[Q] = r`, `var[Q] = 2r` | `exercise_5_1` (F3 `chisq_mean_variance`) |
| Exercise 5.2 | `H'H = Iₙ` ⇒ `H'e ~ N(0, Iₙσ²)` | `exercise_5_2` (F3 `gq_orthogonal_scaled`) |
| Exercise 5.3 | `Σ = AA'` ⇒ `A⁻¹e ~ N(0, Iₙ)` | `exercise_5_3` (F3 `gq_whitening`) |
| Exercise 5.4 | `argmax ℓₙ = argmax Lₙ` | `exercise_5_4` |
| Exercise 5.5 | `Ŷᵢ | X ~ N(Xᵢ'β, σ²hᵢᵢ)` | `exercise_5_5` |
| Exercise 5.6 | `ẽᵢ`, `ēᵢ` independent of `β̂` | `exercise_5_6` (corrections, item 10) |
| Exercise 5.7 | `V̂^HC0`–`V̂^HC3` independent of `β̂` | `exercise_5_7` (with `dist_covSandwich_continuous`, `dist_covSandwich_indep`; corrections, item 11) |
| Exercise 5.8 | symmetric density ⇒ `F(−u) = 1 − F(u)` | `exercise_5_8` (corrections, item 12) |
| Exercise 5.9 | monotone transformation of an interval; interval for `σ` | corrected `exercise_5_9` (strictly increasing `g`), `exercise_5_9_printed_false`, `exercise_5_9_sigma` (corrections, item 4) |
| Exercise 5.10 | `LR ≥ c₁` ⇔ `F ≥ (exp(c₁/n) − 1)(n − k)/q`; the tests are equivalent | `exercise_5_10` (algebra `lr_lr_ge_iff`) |
| Exercise 5.11 | show (5.20) | `exercise_5_11` (corrected (5.20)) |
| Exercise 5.12 | `var[s²] = 2σ⁴/(n − k)`, strictly above the bound | `exercise_5_12` |

## Not formalised

| Item | Status |
| --- | --- |
| Theorem 5.10 | certified numerical bound on a `t` quantile (corrections, item 14) |
| Theorem 5.5 (Kinal) | deferred (proposal decision 6) |
| multivariate normal density (p. 141) | not derived (corrections, item 15) |
| Figure 5.1, software tables and commands, Gauss box, discussion of p-values | figure, software, biography, discussion |
