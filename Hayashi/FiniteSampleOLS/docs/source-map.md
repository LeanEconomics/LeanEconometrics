# Source map: Hayashi Chapter 1, Finite-Sample Properties of OLS

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 1, pp. 3–87. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.FiniteSampleOLS`; modules are in `HAYFiniteSampleOLS/`. Departures and
printed errors are in [corrections](corrections.md). "F1" is `Econometrics.MatrixAlgebra`
(`EMFMatrixAlgebra`), "F3" is `Econometrics.SamplingDistributions` (`EMFSamplingDistributions`).

Conditioning: statements conditional on `X` are proved for a fixed `X` of full column rank and a
random error (corrections, item 10); the unconditional versions are in `Conditioning`.

## §1.1 The classical linear regression model (pp. 3–14)

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 1.1, (1.1.1), p. 4 | `y = Xβ + ε` | the model `y = X *ᵥ β + ε` in every theorem; `ssr`, `olsCoef` |
| (1.1.2)–(1.1.6), Examples 1.1–1.2 | consumption and wage equations | not formalised (illustrations) |
| Assumption 1.2, (1.1.7), p. 7 | `E(εᵢ | X) = 0` | fixed `X`: `ErrorMoments.mean_zero`; random `X`: hypothesis `μ[ε | m] =ᵐ 0` in `Conditioning` |
| p. 7 | a nonzero conditional mean is absorbed in the intercept | not formalised (remark) |
| Example 1.3, p. 8 | conditioning on constants | not formalised (remark) |
| (1.1.8), p. 8 | `E(εᵢ) = 0` | `eq_1_1_8` |
| (1.1.9)–(1.1.10), pp. 8–9 | `E(x_jk εᵢ) = 0` | `eq_1_1_9` (conditioning on `σ(X)` directly) |
| p. 9 | `Cov(εᵢ, x_jk) = 0` | `cond_cov_zero` |
| (1.1.11), p. 10 | AR(1): `E(yᵢεᵢ) = E(εᵢ²)` | `cond_ar1` |
| Assumption 1.3, p. 10 | `rank X = K` | hypothesis `(Xᵀ * X).det ≠ 0`, equivalent to `rank X = K` by F1's `idem_gram_det_ne_zero_iff`; positive definiteness `alg_gram_posDef_iff` |
| p. 11 | rank `K` implies `n ≥ K` | not formalised separately (immediate from the rank bound) |
| Example 1.4, p. 11 | `TENURE = EXPR` violates 1.3 | not formalised (illustration; cf. `review_1_7_7`) |
| Assumption 1.4, (1.1.12)–(1.1.14), pp. 10–12 | `E(εε' | X) = σ²Iₙ` | `ErrorMoments` with `V = 1`; `E(εᵢεⱼ) = σ²Vᵢⱼ`: `moments_second`; `Var(ε) = E(εε')` given mean zero (p. 11): `moments_second` |
| (1.1.15)–(1.1.17), p. 12 | random-sample simplification | `eq_1_1_15` (first two lines), `review_1_1_2` (third line), `eq_1_1_16_17` (Assumptions 1.2, 1.4 reduce to (1.1.16)–(1.1.17)); module `RandomSample`, from F3's `cei_condExp_sample`, `cei_condExp_mul_sample`, `cei_sample_errors` |
| (1.1.18)–(1.1.19), p. 13 | fixed regressors | the formalisation itself (corrections, item 10) |
| RQ 1.1.1 | units in the semi-log form | `review_1_1_1` |
| RQ 1.1.2 | last equality of (1.1.15) | `review_1_1_2` (the hint is the proof of F3's `cei_condExp_mul_sample`) |
| RQ 1.1.3 | (1.1.20) and converse | `review_1_1_3` |
| RQ 1.1.4 | normal random sample satisfies 1.1, 1.2, 1.4 | `review_1_1_4` (independent jointly normal pairs with common means, variances, covariance; `β₂ = c/v_x`, `σ² = v_y − c²/v_x`; from F3's `gc_biv_condExp`, `gc_biv_indep`, `cei_sample_errors`); `σ² > 0` (non-degenerate pair) is not part of the statement |
| RQ 1.1.5 | rank condition in simple regression | `review_1_1_5` |
| RQ 1.1.6 | unconditional `Var`, `Cov` | `review_1_1_6` |

## §1.2 The algebra of least squares (pp. 15–26)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 15 | `SSR(β̃)` | `ssr` |
| (1.2.1) | `b` minimises `SSR`, uniquely | `eq_1_2_1`, `alg_ols_unique_min`, `alg_ssr_add_subtract` |
| (1.2.2) | expansion of `SSR` | `eq_1_2_2` |
| (1.2.3), p. 17 | gradient `−2a + 2Aβ̃`; normal equations | `eq_1_2_3_grad`, `eq_1_2_3` |
| (1.2.3′) | `X'e = 0`, `(1/n)Σxᵢeᵢ = 0` | `eq_1_2_3`, `eq_1_2_3'` |
| p. 17 | second-order condition, `X'X > 0` | `alg_gram_posDef_iff`, `eq_1_2_1` |
| (1.2.4) | residuals | `olsResid` |
| (1.2.5) | `b = (X'X)⁻¹X'y`, unique solution | `olsCoef`, `alg_normal_eq_unique`, `alg_normal_eq_unique'` |
| (1.2.5′), (1.2.6a–b) | `b = S_xx⁻¹s_xy` | `eq_1_2_5'`, `eq_1_2_6` |
| p. 18 | fitted values `ŷ = Xb` | `fitted` |
| (1.2.7)–(1.2.8) | `P`, `M` | F1 `projMat`, `annMat` |
| (1.2.9)–(1.2.11) | symmetric idempotent, `PX = X`, `MX = 0` | `review_1_2_4` (F1 `idem_projMat_*`, `idem_annMat_*`) |
| (1.2.12) | `SSR = e'e = ε'Mε` | `eq_1_2_12` |
| (1.2.13) | `s²` | `olsS2` |
| (1.2.14) | `b − β = (X'X)⁻¹X'ε` | `eq_1_2_14` |
| (1.2.15) | `y'y = ŷ'ŷ + e'e` | `eq_1_2_15` |
| (1.2.16), p. 20 | `R²_uc = ŷ'ŷ/y'y ∈ [0, 1]` | `rsqUc`, `eq_1_2_16` |
| (1.2.17) | centred decomposition | `eq_1_2_17` (and via Exercise 6(a), `exercise_1_6_a`) |
| (1.2.18), p. 21 | `R² = Σ(ŷ − ȳ)²/Σ(y − ȳ)² ∈ [0, 1]` | `rsq`, `alg_rsq_bounds` |
| p. 21 | `R²` negative without a constant | `alg_rsq_neg_example` |
| p. 21 | `R²` declines when switching (1.2.16) → (1.2.18) | `alg_rsq_le_rsqUc` |
| (1.2.19) (no proof in book) | leave-one-out | `eq_1_2_19`, `alg_leave_one_out` |
| (1.2.20) | `pᵢ = Pᵢᵢ` | `leverage`, `eq_1_2_20` |
| (1.2.21) | `0 ≤ pᵢ ≤ 1`, `Σpᵢ = K` | `eq_1_2_21` |
| Table 1.1, Figure 1.2, pp. 22–24 | DeLong–Summers data | not formalised (empirical); `K/n = 2/13` in `cost_printed_values` |
| pp. 23–25 | floating point, QR | not formalised (computation) |
| RQ 1.2.1 | `X'X > 0` | `review_1_2_1` |
| RQ 1.2.2 | `X'X/n`, `X'y/n` as averages | `review_1_2_2` |
| RQ 1.2.3 | simple-regression OLS formulas | `review_1_2_3` |
| RQ 1.2.4 | (1.2.9)–(1.2.11) | `review_1_2_4` |
| RQ 1.2.5 | `ŷ = Py`, `e = My = Mε`, `SSR = ε'Mε` | `review_1_2_5` |
| RQ 1.2.6 | units and `R²` | `review_1_2_6` (`alg_rsq_units`, `alg_ols_smul`, `alg_ols_mul_right`) |
| RQ 1.2.7 | `1 − R²` vs `1 − R²_uc` | `review_1_2_7` |
| RQ 1.2.8 | `R²_uc = y'Py/y'y` | `review_1_2_8` |
| RQ 1.2.9 | statistics from sample averages | `review_1_2_9` |

## §1.3 Finite-sample properties of OLS (pp. 27–32)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 1.1(a) | `E(b | X) = β` | `prop_1_1_a`; conditional form `cond_unbiased` |
| Proposition 1.1(b) | `Var(b | X) = σ²(X'X)⁻¹` | `prop_1_1_b` |
| Proposition 1.1(c) | Gauss–Markov | `prop_1_1_c` (matrix core `moments_gm_matrix`, `moments_unbiased_CX`) |
| Proposition 1.1(d) | `Cov(b, e | X) = 0` | `prop_1_1_d` |
| fn 13 | the matrix order | Mathlib's `PosSemidef` of the difference |
| (1.3.1) | coefficientwise | `eq_1_3_1` |
| (1.3.2) | `E(b) = β` | `eq_1_3_2` |
| (1.3.3) | `Var(β̂) ≥ Var(b)` unconditionally | `review_1_3_4_b` |
| p. 30 | strict exogeneity is critical | not formalised (remark) |
| Proposition 1.2 | `E(s² | X) = σ²` | `prop_1_2` (trace step `moments_quadForm`; `tr M = n − K` F1 `idem_trace_annMat`) |
| (1.3.4) | estimated variance | `olsS2 X y • (Xᵀ * X)⁻¹` inside `fWald`, `tRatio` |
| RQ 1.3.1 | where Assumption 1.3 is used | not formalised (no claim; every theorem carries `(Xᵀ * X).det ≠ 0`) |
| RQ 1.3.2 | an alternative linear unbiased estimator | `review_1_3_2` |
| RQ 1.3.3 | a constant estimator | `review_1_3_3` |
| RQ 1.3.4 | law of total variance; (1.3.3) | `review_1_3_4_a`, `review_1_3_4_b` |
| RQ 1.3.5 | `ε'ε/n` unbiased | `review_1_3_5` |
| RQ 1.3.6 | Proposition 1.1(d) | `review_1_3_6` |
| RQ 1.3.7 | (1.2.21) | `review_1_3_7` |

## §1.4 Hypothesis testing under normality (pp. 33–46)

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 1.5, (1.4.1), p. 34 | `ε | X ~ N(0, σ²Iₙ)` | hypothesis `HasLaw ε (multivariateGaussian 0 (σ ^ 2 • 1)) P`; it implies 1.2 and 1.4: `cr_errorMoments`, `moments_gaussian` |
| p. 34 | linear maps of normals, uncorrelated ⇒ independent | `normal_linear`, `normal_indep` (F3 `gq_affine`, `gq_linear_quad_indep_scaled`) |
| (1.4.2) | `b − β | X ~ N(0, σ²(X'X)⁻¹)` | `eq_1_4_2` |
| (1.4.3) | `z_k ~ N(0, 1)` | `eq_1_4_3` |
| (1.4.4)–(1.4.5) | `SE(b_k)`, `t_k` | `tRatio` |
| Proposition 1.3 | `t_k ~ t(n − K)` | `prop_1_3`; proof (1) `normal_q_chiSq`, (2) `normal_indep` |
| fn 15, 18 | `t` law; functions of independent variables | F3 `tf_hasLaw_studentT`; Mathlib `IndepFun.comp` |
| fn 16 | `x'Ax ~ χ²` for idempotent `A` | false without symmetry: F3 `gq_fn16_printed_false`; corrected F3 `gq_quadForm_idempotent` (corrections, item 2) |
| fn 17 | rank = trace for idempotents | F1 `idem_rank_eq_trace`, `idem_rank_annMat` |
| p. 37, Steps 1–3 | the `t`-test has size `α` | `normal_t_size` (F3 `cv_studentT_critical`) |
| (1.4.6) | confidence interval | `eq_1_4_6` (open interval; corrections, item 3) |
| p. 38, (1.4.7) | `p`-value rule; `Prob(−|t| < t < |t|) = 1 − p` | `pValueT`, `normal_pvalue_iff`, `eq_1_4_7` |
| (1.4.8), p. 39 | linear hypotheses, full row rank | `review_1_4_3` |
| Example 1.5, p. 40 | redundant and inconsistent restrictions | `rls_example_1_5` |
| Proposition 1.4, (1.4.9) | `F ~ F(#r, n − K)` | `fWald`, `prop_1_4` |
| fn 19 | `(x − μ)'Σ⁻¹(x − μ) ~ χ²(m)` | F3 `gq_mahalanobis` |
| p. 42, Steps 1–3 | the `F`-test has size `α`; `p`-value form | `normal_F_size`, `normal_pvalueF_iff` |
| (1.4.10) | restricted least squares | `rlsCoef`, `rls_min`, `rls_eq_of_min` |
| (1.4.11) | `F = ((SSR_R − SSR_U)/#r)/(SSR_U/(n − K))` | `fSSR`, `eq_1_4_9_eq_1_4_11` |
| pp. 43–44 | `t` versus `F`: `F = t²`, `t² ~ F(1, n − K)` | `rls_F_eq_t_sq`; F3 `tf_studentT_sq` |
| p. 44, Figure 1.5 | confidence regions; overall size of two `t`-tests is not `α` | not formalised (illustration; informal "in general") |
| p. 45 | Durbin–Watson | not formalised (definition and a cited distributional remark) |
| RQ 1.4.1 | laws do not depend on `X` | `review_1_4_1` (the first part, about the marginal law of `b`, has no content in the fixed-`X` formalisation) |
| RQ 1.4.2 | `SE(b_k)` from sample averages | `review_1_2_9` |
| RQ 1.4.3 | `R(X'X)⁻¹R' > 0` | `review_1_4_3` |
| RQ 1.4.4 | one-tailed test has size `α` | `review_1_4_4` |
| RQ 1.4.5 | `F_α(1, m) = t_{α/2}(m)²` | `review_1_4_5` |
| RQ 1.4.6 | `t` versus `F` | not formalised (discussion) |
| RQ 1.4.7 | `Var(s² | X) = 2σ⁴/(n − K)` | `review_1_4_7` |

## §1.5 Relation to maximum likelihood (pp. 47–54)

| Source | Claim | Lean |
| --- | --- | --- |
| (1.5.1)–(1.5.2) | joint likelihood separates | `review_1_5_2_sep` |
| (1.5.3)–(1.5.4) | `y | X ~ N(Xβ, σ²Iₙ)`, density | the law of `X *ᵥ β + ε` under Assumption 1.5; the density itself is not formalised (the log likelihood is used directly) |
| (1.5.5) | log likelihood | `logLik` |
| (1.5.6) | concentrated log likelihood | `eq_1_5_6`, `concLogLik`, `ml_conc_max` |
| Proposition 1.5, (1.5.7) | ML estimator `(b, SSR/n)` | `prop_1_5`, `eq_1_5_7` |
| (1.5.8) | maximised likelihood | `eq_1_5_8` |
| (1.5.9) | score | `eq_1_5_13a`, `eq_1_5_13b`; at the truth `scoreBeta`, `scoreGamma` |
| Cramér–Rao inequality, p. 50 (no proof in book) | `Var(θ̂) ≥ I(θ)⁻¹` | `cramer_rao` (likelihood-ratio form), `cramer_rao_cov`; instance `cr_instance`, `cr_instance_apply` (corrections, item 6) |
| (1.5.10) | information matrix | `Matrix.of fun i j => ∫ sᵢsⱼ` in `cramer_rao` |
| (1.5.11) | information matrix equality | for the regression model `review_1_5_4`; in general (under integrable derivative bounds) F6's `Econometrics.ExtremumEstimators.exercise_7_2_b` (not imported) |
| (1.5.12)–(1.5.14) | Hessian | `eq_1_5_14a`, `eq_1_5_14b`, `eq_1_5_14c` |
| (1.5.15) | `I(θ) = diag(X'X/σ², n/(2σ⁴))` | `eq_1_5_15`, `cr_info_beta` (third moments: `cr_odd_integral`) |
| (1.5.16) | Cramér–Rao bound | `eq_1_5_16` |
| Proposition 1.6 | `b` is BUE | `prop_1_6` (regular unbiased estimators; instance `cr_ols_regular`, `cr_prop_1_6_instance`) |
| p. 52 | `s²` unbiased but does not attain `2σ⁴/n` | `cr_s2_not_attained`; bound for `σ²` `cr_sigma2_bound` with instance `cr_sigma2_instance` |
| p. 52 (Rao 1973, p. 319) | no unbiased `σ²` estimator below `2σ⁴/(n − K)` | not formalised (needs completeness of the normal family, Lehmann–Scheffé; cited by the book) |
| (1.5.17) | restricted maximised likelihood | `eq_1_5_17` |
| (1.5.18)–(1.5.19) | `λ = (SSR_U/SSR_R)^{−n/2}`, `F = ((n − K)/#r)(λ^{2/n} − 1)` | `eq_1_5_19`, `ml_F_strictMono` |
| p. 53 | quasi-ML | not formalised (remark) |
| RQ 1.5.1 | score has mean zero | `review_1_5_1` (instance in `cr_instance`) |
| RQ 1.5.2 | joint likelihood; CR bound for `β` | `review_1_5_2_sep`, `eq_1_5_16`, `prop_1_6` |
| RQ 1.5.3 | concentrating `σ̃²` first | `review_1_5_3` |
| RQ 1.5.4 | information matrix equality | `review_1_5_4` |
| RQ 1.5.5 | likelihood equations | `review_1_5_5` |

## §1.6 Generalized least squares (pp. 54–60)

| Source | Claim | Lean |
| --- | --- | --- |
| (1.6.1) | `E(εε' | X) = σ²V`, `V` nonsingular | `ErrorMoments` (with `V > 0`) |
| p. 55 | Gauss–Markov and `t`/`F` laws fail without 1.4 | not formalised (negative remarks); OLS still unbiased `prop_1_1_a` (needs only 1.1–1.3) |
| (1.6.2) | `V⁻¹ = C'C` | `eq_1_6_2` |
| (1.6.3)–(1.6.4) | transformed model satisfies 1.1–1.5 | `gls_transformed_errors`; rank `review_1_6_1` |
| (1.6.5) | `β̂_GLS = (X'V⁻¹X)⁻¹X'V⁻¹y` = OLS on the transformed model | `glsCoef`, `eq_1_6_5`, `gls_det_ne_zero` |
| (1.6.6) | `Var(β̂_GLS | X) = σ²(X'V⁻¹X)⁻¹` | `prop_1_7_b` |
| p. 57 | `V` may be replaced by `σ²V` | `gls_scale` |
| Proposition 1.7(a)–(c) | GLS unbiased, variance, efficient | `prop_1_7_a`, `prop_1_7_b`, `prop_1_7_c` |
| p. 58 | WLS | `gls_wls` |
| (1.6.7), pp. 58–59 | random samples, FGLS, limits of GLS | not formalised (remarks) |
| RQ 1.6.1 | `rank(CX) = K` | `review_1_6_1` |
| RQ 1.6.2 | GLS minimises the generalised `SSR` | `review_1_6_2` |
| RQ 1.6.3 | `Var(b | X)` and `≥ (X'V⁻¹X)⁻¹` | `review_1_6_3` (F1 `loewner_ols_gls`) |
| RQ 1.6.4 | GLS sampling error | `review_1_6_4` |

## §1.7 Application: returns to scale in electricity supply (pp. 60–71)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 60–62, Figure 1.6 | the industry, data, average-cost argument | not formalised (empirical, informal) |
| (1.7.1)–(1.7.3) | Cobb–Douglas cost function (duality) | `costFn`, `costMu`, `cost_min_le`, `cost_min_attained`, `eq_1_7_2` |
| (1.7.4)–(1.7.5) | regression parameters; `β₃ + β₄ + β₅ = 1` | `eq_1_7_5_homog` |
| p. 65 | homogeneity of degree one iff coefficients sum to one | `cost_homog_iff` |
| p. 64 | are the assumptions satisfied | not formalised (economic discussion) |
| (1.7.6) | restricted LS by substitution | `eq_1_7_6`, general `rls_eq_substitution` |
| (1.7.7)–(1.7.9), Figure 1.7 | Nerlove's estimates | not formalised (empirical); printed `F`, `t`, returns to scale checked: `cost_printed_values` |
| (1.7.4′), p. 67 | average-cost form | `eq_1_7_4'` |
| pp. 67–69 | testing CRS; plotting residuals; later literature | `t` value in `cost_printed_values`; rest not formalised |
| RQ 1.7.1 | duality | `review_1_7_1` |
| RQ 1.7.2 | change of units of output | `review_1_7_2` |
| RQ 1.7.3 | recovering technology parameters | `review_1_7_3` |
| RQ 1.7.4 | `b₅` and its standard error | `review_1_7_4`, `eq_1_7_6` (`β̂₅ = 1 − β̂₃ − β̂₄`) |
| RQ 1.7.5 | numeraire `p₂` instead of `p₃` | `review_1_7_5` |
| RQ 1.7.6 | why `R²` rises | not formalised (different dependent variables; cf. `eq_1_7_4'`) |
| RQ 1.7.7 | constant `p₂` | (a) `review_1_7_7` (perfect multicollinearity); (b) not formalised (discussion) |
| RQ 1.7.8 | estimating `α` from the production function | not formalised (endogeneity discussion) |

## Problem set (pp. 71–84)

| Source | Claim | Lean |
| --- | --- | --- |
| Analytical Exercise 1 | `b` minimises `SSR` | `exercise_1_1` |
| Analytical Exercise 2 | the centring annihilator | `exercise_1_2` (`centering`, `fwl_centering_props`) |
| Analytical Exercise 3 | deviation-from-the-mean regression | `exercise_1_3_a`, `exercise_1_3_b` |
| Analytical Exercise 4(a)–(c) | partitioned regression, Frisch–Waugh | `exercise_1_4_a`, `exercise_1_4_b`, `exercise_1_4_b_inverse`, `exercise_1_4_c` (general `fwl`) |
| Analytical Exercise 4(d) | `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'y`; residuals differ | `exercise_1_4_d` (`fwl_coef_y`, `fwl_counterexample`) |
| Analytical Exercise 4(e) | `ỹ'ỹ − e'e` | `exercise_1_4_e` |
| Analytical Exercise 4(f) | `SSR₁`–`SSR₄` | `exercise_1_4_f` |
| Analytical Exercise 5 | restricted regression and `F` | `exercise_1_5_a`, `exercise_1_5_b`, `exercise_1_5_c` |
| Analytical Exercise 6 | (1.2.17); `R²` as an `F` ratio | `exercise_1_6_a`, `exercise_1_6_b` |
| Analytical Exercise 7(a) | `Cov(β̂_GLS, b − β̂_GLS) = 0` | `exercise_1_7_a` |
| Analytical Exercise 7(b) | Hausman principle | false as printed: `exercise_1_7_b_printed_false`; corrected `exercise_1_7_b`; hint `exercise_1_7_b_hint` (corrections, item 1) |
| Analytical Exercise 7(c) | eigenvector columns ⇒ OLS = GLS | `exercise_1_7_c` |
| Empirical Exercise (a)–(i), Monte Carlo, pp. 76–84 | Nerlove data, simulations | not formalised (empirical) |
| Answers, pp. 84–86 | answers to Exercises 1 and 7; empirical answers | Exercises 1, 7 as above; empirical answers not formalised (the block-diagonal OLS of (e) is the block-diagonal inverse, F1 `part_blockDiagonal_inv`) |
