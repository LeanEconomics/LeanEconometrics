# Source map: Hayashi Chapter 8, Examples of Maximum Likelihood

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 8, pp. 507–556, cited
by printed page. Every formula was read from the page images. Lean names are relative to
`Hayashi.MaximumLikelihoodExamples`; *F1*, *F3*, *F4*, *F6* are `Econometrics.MatrixAlgebra`,
`Econometrics.SamplingDistributions`, `Econometrics.Asymptotics`,
`Econometrics.ExtremumEstimators`; *Ch 7* is `Hayashi.ExtremumEstimators`. Departures are in
[corrections](corrections.md).

## §8.1 Qualitative response models (pp. 507–511) — `Logit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 508, (8.1.1)–(8.1.3) | logit probabilities, `Λ(v) = eᵛ/(1 + eᵛ)`, `f = Λ^y(1 − Λ)^(1−y)` | `logitDensity`, `eq_8_1_1`, `eq_8_1_2`, `eq_8_1_3` (Λ is Mathlib's `Real.sigmoid`) |
| p. 508, (8.1.4)–(8.1.5) | log likelihood, `Qₙ` | `logitM`, `eq_8_1_4`, `eq_8_1_5`, `logit_m_eq`, `logit_log_sigmoid`, `logit_log_one_sub` |
| p. 508, (8.1.6) | `Λ' = Λ(1 − Λ)`, `Λ'' = (1 − 2Λ)Λ(1 − Λ)` | `eq_8_1_6` (Mathlib `Real.hasDerivAt_sigmoid`), `logit_hasDerivAt_sp`, `logit_var_bounds` |
| p. 509, (8.1.7)–(8.1.8) | score and Hessian | `logitDm`, `logitD2`, `eq_8_1_7`, `eq_8_1_8`, `logit_score`, `logit_jac`, `logitL` |
| p. 509 | `H` negative semidefinite, `Qₙ` concave | `logit_hessian_nsd`, `logit_concave`, `logit_sp_convexOn` |
| p. 509, (8.1.9)–(8.1.10), fn 1 | density identification from nonsingular `E(xx')` | `eq_8_1_9`, `eq_8_1_10` (Ch 7 `ebas_measure_ne`, Example 7.8) |
| p. 509, (8.1.11) | `|log Λ(v)| ≤ |log Λ(0)| + |v|` | `eq_8_1_11`, `logit_sp_le`, `logit_le_sp`, `logit_abs_m_le` |
| p. 509 | condition (b): `E|log f| < ∞`; consistency (Proposition 7.6) | `logit_integrable`, `logit_measurable`, `logit_pos`, `logit_density`, `logit_consistent` (F6 `prop_7_6`) |
| p. 510, (8.1.12) | conditional and unconditional information matrix equality | `eq_8_1_12`, `logit_moments` (with `mle_integral_bool`, `mle_lintegral_bool`, `mle_lintegral_count`, `logit_sum`, `logit_abs_resid_le`) |
| p. 510 | `‖H‖ ≤ ‖xx'‖`; local dominance | `logit_hess_le`, `logitDom`, `logit_dom`, `logit_jac_continuous`, `logit_jac_measurable`, `logit_score_measurable` |
| p. 510, fn 2 | `E[Λ(1 − Λ)xx']` positive definite | `footnote_2`, `logitInfo` (corrections 4) |
| p. 510 | asymptotic normality (Proposition 7.9) | `logit_normal` (F6 `prop_7_6`, `prop_7_9`), `logit_popJac` (corrections 3) |
| p. 510, (8.1.13) | `Avar̂ = −[(1/n)ΣH(θ̂)]⁻¹` consistent | `eq_8_1_13` (F6 `eq_7_3_14`, `an_hessian_unif`) |
| non-vacuity | coin tosses with an intercept | `logit_coin_cond`, `logit_consistent_instance`, `logit_normal_instance` |
| pp. 510–511, RQ 8.1.1(a), (b) | general `F`: score, Hessian, conditional IME | `review_8_1_1_a`, `review_8_1_1_b` |
| p. 511, RQ 8.1.2 | verify (8.1.7)–(8.1.8) | `eq_8_1_7`, `eq_8_1_8` |
| p. 511, RQ 8.1.3 | logit consistent for ergodic stationary data; `Avar ≠ −H̄⁻¹` | `logit_consistent` (ergodic stationary hypotheses); `review_8_1_3` |

## §8.2 Truncated regression models (pp. 511–518) — `Truncated`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 511, (8.2.1) | the model | hypotheses of `eq_8_2_6_7`, `trunc_score_mean` |
| p. 512, (8.2.2), Figure 8.1 | truncated density | `eq_8_2_2` (F3 `tn_cond_eq_withDensity`); figure not formalised |
| p. 512, (8.2.3)–(8.2.4) | truncated normal mean and variance | `eq_8_2_3_4` (F3 `tn_hayashi_8_2_3`) |
| p. 513, (8.2.5) | `λ' = λ(λ − v)`, `0 < λ' < 1`, `λ` convex, asymptotes | `eq_8_2_5` (F3 `mills_hasDerivAt_upper`, `mills_upper_deriv_bounds`, `mills_upper_convexOn`, `mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`) |
| p. 513, (8.2.6)–(8.2.7) | conditional moments given `x` | `eq_8_2_6_7` (F3 `tn_mean_Ioi`, `tn_var_Ioi`) |
| p. 513 | OLS inconsistent; NLS possible; ML preferred | not formalised (remarks) |
| p. 513, (8.2.8) | selection on `x` creates no bias | `eq_8_2_8` |
| p. 514, (8.2.9)–(8.2.10) | normal density in standard units; `Prob(y > c | x)` | `eq_8_2_9`, `eq_8_2_10` (F3 `tn_prob_Ioi`) |
| p. 514, (8.2.11)–(8.2.12) | post-truncation density and its log | `truncDens`, `eq_8_2_11`, `truncLogF`, `eq_8_2_12` |
| pp. 514–515, (8.2.13)–(8.2.14) | reparameterisation | `truncLogFt`, `eq_8_2_14` (Ch 7 `eq_7_2_7`), `trunc_logFt_vec`, `trunc_snoc_dot`, `truncU`, `truncE`, `truncK`, `trunc_u_dot`, `trunc_e_dot`, `trunc_k_dot` |
| p. 515, (8.2.15)–(8.2.16) | score and Hessian | `truncS`, `eq_8_2_15`, `trunc_hasDerivAt_tail`, `truncH`, `eq_8_2_16`, `trunc_hess_blocks`, `trunc_quad` |
| p. 515 | Hessian not everywhere NSD, `Q̃ₙ` not concave | `trunc_hess_not_nsd` (corrections 6) |
| p. 515, fn 3 | Orme: Hessian NSD at critical points | deferred (proposal decision 6); wording slip: corrections 1 |
| p. 516 | identification (Proposition 7.5 (a)) | `trunc_ident_pointwise`, `trunc_ident` (corrections 7) |
| p. 516, fn 4 | dominance; consistency (Proposition 7.5) | not formalised (corrections 8) |
| p. 516 | `E[s | x] = 0` | `trunc_score_mean`, `trunc_score_eq_g` |
| p. 516 | `E[ss' | x] = −E[H | x]` | not formalised (corrections 8) |
| p. 516, (8.2.17), fn 5 | asymptotic normality, `Avar̂` | not formalised: conditions (4)–(5) left open by Hayashi (fn 5) |
| p. 517 | recovering `(β, σ²)` by invariance; consistency | F6 `eq_7_2_6` with Ch 7 `example_7_7` (`τ⁻¹` continuous) |
| p. 517, (8.2.18) | Jacobian `J` | `truncTauFlat`, `truncJ`, `eq_8_2_18` |
| p. 517, RQ 8.2.1 | `E(y² | x, in sample)` | `review_8_2_1` (F3 `tn_second_moment_Ioi`) |
| p. 517, RQ 8.2.2(a), (8.2.19)–(8.2.20) | `E g₁ = E g₂ = 0` | `truncG1`, `truncG2`, `trunc_score_mean` |
| pp. 517–518, RQ 8.2.2(b) | likelihood equations ⇔ moment conditions | `review_8_2_2_b`, `trunc_score_eq_g` |

## §8.3 Tobit (pp. 518–521) — `Tobit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 518, (8.3.1)–(8.3.3) | censored model, `y = max{y*, c}` | `eq_8_3_3` |
| pp. 518–519, (8.3.4)–(8.3.7) | mixed density, `D_t` | `tobitDens`, `eq_8_3_5` (F3 `tn_prob_Iic`), `eq_8_3_6`, `eq_8_3_7` (corrections 9) |
| p. 519, (8.3.8)–(8.3.9) | log likelihood; split by limit and nonlimit observations | `tobitLogF`, `tobit_log_pdf`, `eq_8_3_8`, `eq_8_3_9` |
| p. 519, (8.3.10) | reparameterised | `tobitLogFt`, `eq_8_3_10` |
| p. 520 | concave in `(δ, γ)` (Olsen 1978) | `tobit_concave` (Ch 7 `nr_logFt_concave`, F3 `mills_logCdf_strictConcaveOn`) |
| p. 520, (8.3.11)–(8.3.12) | score and Hessian | `tobitS`, `eq_8_3_11`, `tobit_hasDerivAt_logcdf`, `tobitH`, `eq_8_3_12`, `tobit_quad` |
| p. 520 | consistency, asymptotic normality (Amemiya 1973) | not formalised here (Hayashi does not verify the conditions); closed downstream for random samples with censoring point `0` in Hansen Ch 27 (`Hansen.CensoringSelection`): consistency `tobit_consistent`, `tobit_consistent_model`; asymptotic normality with the information matrix equality `tobit_asymptotic_normality` (F6 `prop_7_9`), instance `tobit_asymptotic_normality_instance` |
| pp. 520–521 | recovering `(β, σ²)` | as in §8.2 (`eq_8_2_18`) |
| p. 521, RQ 8.3.1 | `E(y | x)` | `review_8_3_1` |
| p. 521, RQ 8.3.2 | Hessian NSD | `review_8_3_2` (F3 `tn_millsUpper_gt`) |
| p. 521, RQ 8.3.3 | consistent for ergodic stationary data | not formalised (concavity `tobit_concave`; identification and dominance not verified, as in the text) |

## §8.4 Multivariate regressions (pp. 521–526) — `MultivariateRegression`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 522, (8.4.1)–(8.4.3) | the model in data-matrix form | `mvr_resid_row` |
| p. 522 | features (Assumptions 4.2–4.5, 4.7) | Ch 4 (`Hayashi.MultipleEquationGMM`); not restated |
| p. 522, (8.4.4)–(8.4.5) | GMM = OLS `Π̂` | `eq_8_4_5`, `mvrPiHat` (Ch 4 `mvr_ols`) |
| p. 523, (8.4.6)–(8.4.8) | Gaussian density, log likelihood, `Qₙ` | `mvrDens`, `mvrLogF`, `eq_8_4_6_7`, `mvrQ` (corrections 10) |
| p. 523, (8.4.9), RQ 8.4.1 | trace form | `eq_8_4_9` (corrections 2) |
| p. 523, (8.4.10)–(8.4.11) | `Ω̂(Π)`; `Qₙ` in trace form | `mvrOmegaHat`, `eq_8_4_10`, `eq_8_4_11` |
| p. 524 | parameter space; `Ω̂(Π)` PD w.p. 1 for large `n` | `exercise_8_2`; `mvr_omegaHat_psd` |
| p. 524, fn 6 | `log|A| − tr(AB)` uniquely maximised by `A = B⁻¹` | `mvr_logdet_trace` (F1 `calc_logdet_trace_max`; uniqueness new: `mvr_eq_one_of_logdet_trace`) |
| p. 524, (8.4.12), Step 1 | `Ω̂(Π)` maximises `Qₙ(Π, ·)` uniquely | `eq_8_4_12_step1` |
| p. 525, (8.4.13) | concentrated log likelihood | `eq_8_4_13` |
| p. 525, (8.4.14), Step 2 | `|Ω̂(Π)|` minimised by `Π̂` | `eq_8_4_14`, `mvr_omegaHat_decomp`, `mvr_normal_eq`, `mvr_det_add_le`, `mvr_det_add_strict` |
| pp. 524–525 | ML = OLS | `mvr_ml_eq_ols`, instance `mvr_ml_eq_ols_instance` (corrections 11) |
| p. 525 | consistency and asymptotic normality from Ch 4 | Ch 4 `mvr_ols`, `eq_4_5_22`, `prop_4_6` (not restated) |
| pp. 525–526, RQ 8.4.1 | prove (8.4.9) | `eq_8_4_9` |

## §8.5 FIML (pp. 526–538) — `FIML`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 526–527, (8.5.1)–(8.5.3) | the multiple-equation model; `E(xε') = 0` | hypotheses of `fiml_predetermined`, `exercise_8_3_a` |
| pp. 527–528, Examples 8.1–8.2, (8.5.4)–(8.5.7) | market equilibrium; wage equation | (8.5.4)–(8.5.5): `eq_8_5_14`; Example 8.2: not formalised (empirical) |
| p. 529, (8.5.8)–(8.5.11) | structural and reduced forms | `eq_8_5_9_11` |
| p. 530 | `E(xv') = 0` | `fiml_predetermined` |
| p. 530, (8.5.12)–(8.5.14) | `δ`, `(Γ₀, B₀)` of Example 8.1 | `eq_8_5_14` |
| p. 531, (8.5.15)–(8.5.19) | the log likelihood | `fimlLogF`, `eq_8_5_17`, `eq_8_5_18`, `eq_8_5_19`, `fiml_omega_posDef`, `fiml_conj` |
| p. 532, (8.5.20) | `Qₙ(δ, Σ)` | `fimlQ`, `fiml_Q_eq` |
| p. 532, (8.5.21)–(8.5.22) | `Σ̂(δ)` maximises over `Σ` | `fimlSigmaHat`, `eq_8_5_21`, `eq_8_5_22`, `fiml_sigmaHat_eq` |
| p. 532, (8.5.23), fn 7 | concentrated likelihood | `eq_8_5_23` |
| p. 533, (8.5.24)–(8.5.25) | LR test of overidentifying restrictions | `eq_8_5_25` |
| p. 533, (8.5.26) | degrees of freedom | `eq_8_5_26` |
| pp. 533–534 | identification ⇔ rank condition | Analytical Exercise 3 |
| p. 534, fns 8–9 | consistency without normality (Amemiya), Hausman's IV argument, 3SLS equivalence | not formalised (cited) |
| p. 534, (8.5.27)–(8.5.28) | invariance | `fiml_invariant`, `eq_8_5_28` (corrections 14) |
| p. 534 | 3SLS, 2SLS not invariant | not formalised (remark) |
| p. 535, Proposition 8.1(a), (b) | consistency, asymptotic normality, `Avar` = 3SLS | not formalised (stated without proof) |
| p. 535, Proposition 8.1(c) | LR `→d χ²(KM − ΣLₘ)` | statistic and degrees of freedom: `eq_8_5_25`, `eq_8_5_26`; the `χ²` limit not formalised |
| pp. 535–536, (8.5.29)–(8.5.30) | SUR objective, stacked form | `surQ`, `surW`, `eq_8_5_30`, `surW_transpose` |
| p. 536, (8.5.31) | SUR score | `eq_8_5_31` |
| p. 536, (8.5.32) | `δ̂(Σ)` | `surDelta`, `eq_8_5_32` |
| pp. 536–537, (8.5.33) | iterated SUR | `eq_8_5_33` |
| p. 537, RQ 8.5.1 | change of variables; (8.5.16) | `review_8_5_1`, `review_8_5_1_loglik` |
| p. 537, RQ 8.5.2 | instrument outside the system: projections agree | `review_8_5_2` |
| pp. 537–538, RQ 8.5.3 | SUR: no two dependent variables coincide | `review_8_5_3` |

## §8.6 LIML (pp. 538–543) — `LIML`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 538–539, (8.6.1)–(8.6.4) | augmented complete system | `limlGamma`, `limlB`, `eq_8_6_3` |
| p. 539, (8.6.5) | `|Γ̄| = 1` | `eq_8_6_5` |
| p. 539, (8.6.6) | LIML objective | `eq_8_6_6` |
| p. 540 | LIML consistent, normal (Proposition 8.1); LIML = iterated SUR; = SUR if `Σ₀` known | not formalised (Proposition 8.1 cited; RQ 8.6.1 illustrates) |
| pp. 540–541, (8.6.7)–(8.6.11) | data matrices, `M`, `M̃`, `W̃`, `W`, `k` | `limlK`, `liml_W_sub` (F1 `projMat`, `annMat`) |
| p. 541, (8.6.9) | LIML is the `k`-class estimator with this `k` | `kClass`; the identity with LIML not formalised (cited to Davidson–MacKinnon) |
| p. 541, (8.6.12) | `LR = n log k` | not formalised (cited); `k ≥ 1`: `liml_k_ge_one`; `k = 1 ⇒ LR = 0`: `liml_k_eq_one` |
| p. 541 | `k = 1` when just identified | `liml_just_identified`, `limlSel` (via `liml_k_eq_one`) |
| p. 541 | 2SLS is `k = 1`, OLS `k = 0` | `kclass_tsls`, `kclass_ols` |
| p. 541 | LIML ≅ 2SLS asymptotically | not formalised (cited, Amemiya §7.3.4) |
| p. 542 | finite-sample moment facts, Monte Carlo | not formalised (cited; Monte Carlo) |
| pp. 542–543, RQ 8.6.1(a) | SUR sampling error | `review_8_6_1_a` |
| p. 543, RQ 8.6.1(b) | `σ¹¹ȳε + σ¹²ȳv →p 0` | `review_8_6_1_b`, `review_8_6_1_hint` |

## §8.7 Serially correlated observations (pp. 543–551) — `SerialML`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 543–544, (8.7.1)–(8.7.3) | quasi-ML; sandwich | `eq_8_7_3` (F6 `eq_7_3_11`; Proposition 7.8 is F6 `prop_7_8`; consistency F6 `prop_7_5`, `prop_7_6`) |
| pp. 544–545, fn 10 | conditional ML with dependent data | not formalised (remark) |
| p. 545, (8.7.4)–(8.7.8) | prediction-error decomposition | `eq_8_7_7`, `eq_8_7_8` |
| p. 546, (8.7.9)–(8.7.11) | Gaussian AR(1); stationary law of `y₀` | `eq_8_7_10` (corrections 12) |
| p. 546, (8.7.12)–(8.7.13) | exact likelihood | `eq_8_7_13`, `ar_log_pdf` |
| p. 547, (8.7.14)–(8.7.16) | `y₀`-conditional likelihood = regression likelihood | `ar1W`, `eq_8_7_14` |
| pp. 547–548 | conditional ML = OLS, `σ̂² = SSR/n`; consistency and normality via Proposition 6.7 | `eq_8_7_17` (Ch 7 `example_7_2`); Ch 6 `prop_6_7` |
| p. 548, (8.7.17)–(8.7.19), fn 11 | `m`, MDS score, `Avar = −E[H]⁻¹ = E[ss']⁻¹` | `review_8_7_1_a`, `review_8_7_1_b`; information equality Ch 7 `eq_7_3_18` |
| p. 549 | exact and conditional ML asymptotically equivalent (Fuller) | not formalised (cited) |
| p. 549, (8.7.20) | AR(p) | `arpW`, `ar_p_condML` |
| p. 550, (8.7.21)–(8.7.24) | VAR(p) = multivariate regression | `varY`, `varX`, `eq_8_7_23`, `eq_8_7_24` (§8.4 `mvr_ml_eq_ols`; Ch 6 `eq_6_4_9`) |
| p. 550, RQ 8.7.1(a) | the score | `review_8_7_1_a` (Ch 7 `eq_7_3_17_score`) |
| p. 551, RQ 8.7.1(b)–(d) | `E[s | past] = 0`; MDS; AR(p) | `review_8_7_1_b` (regressors any function of the past) |

## Analytical Exercises (pp. 551–555) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 1, (1) | `|Ω̂(Π)| ≥ |Ω̂(Π̂)|`; `|A + B| ≥ |A|` | `exercise_8_1`, `mvr_det_add_le` |
| Ex 2 | `Ω̂(Π)` PD w.p. 1 for large `n` | `exercise_8_2_pop`, `exercise_8_2_posDef`, `exercise_8_2`, `exMom`, `exMom_add_left`, `exMom_add_right`, `exMom_mulVec_left`, `exMom_mulVec_right`, `exYdat`, `exXdat` (F4 `lln_slln`) |
| Ex 3(a), (6) | `E(xz_m') = E(xx')[Π₀S_m' : C_m']`; rank equivalence | `exercise_8_3_a`, `exMom_sumElim` |
| Ex 3(b), (7) | `plim Ω̂(δ)` | `exercise_8_2_pop` (the same identity with `v = Γ₀⁻¹ε`) |
| Ex 3(c) | minimised only if `ΓΠ₀' + B = 0` | `exercise_8_3_c`, `mvr_det_add_strict_needs_posDef` (corrections 13) |
| Ex 3(d), (8) | Example 8.1 | `exercise_8_3_d` |
| Ex 3(e), (9)–(11) | row `m` of `ΓΠ₀' + B = 0` | `exercise_8_3_e` |
| Ex 3(f) | unique solution ⇔ rank condition | `exercise_8_3_f` (with `exercise_8_3_a`) |
| Ex 3(g) | `(Γ₀, B₀)` the only solution | `exercise_8_3_g` |
| Ex 4 | excluded instrument changes neither the rank condition nor the 3SLS/FIML `Avar` | `exercise_8_4` |
| References, pp. 555–556 | — | not formalised |
