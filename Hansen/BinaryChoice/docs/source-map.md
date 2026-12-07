# Source map: Hansen Chapter 25

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 25,
Binary Choice, pp. 811–828, with Exercises 25.1–25.19. Lean names are relative to
`Hansen.BinaryChoice`; modules are in `HANBinaryChoice/`. Departures and printed errors are in
[corrections](corrections.md).

Reused from dependencies (proposal decision 1, cited and not re-proved). F3
(`Econometrics.SamplingDistributions`): `normCDF`, `normPDF`, `millsLower`, `millsUpper`,
`ncdf_*`, `mills_hasDerivAt_logCdf`, `mills_hasDerivAt_lower`, `mills_lower_factor`,
`mills_lower_le`, `mills_neg_log_cdf_le`, `mills_logCdf_strictConcaveOn`, `tn_millsUpper_gt`,
`gc_biv_indep`, `gc_biv_resid_law`, `gc_condDistrib_add`. F4 (`Econometrics.Asymptotics`):
`RandomSample`, `randomSample_coord`, `theorem_6_6`, `theorem_6_8_gaussian`, `mulVecE`. F6
(`Econometrics.ExtremumEstimators`): `IsCondDensity`, `eq_7_2_12` (KL inequality), `eq_7_2_9`,
`mObjective`, `IsExtremumEstimator`, `IsMEstimatorMin`, `isMEstimatorMin_iff`, `lemma_7_1`.
Hansen Ch 22 (`Hansen.MEstimators`): `theorem_22_3`, `theorem_22_4`, `eq_22_3`. Hayashi Ch 7
(`Hayashi.ExtremumEstimators`): `probDensity`, `probLin`, `prob_measurable`,
`example_7_9_integrable`, `probScoreFac`, `probHessFac`, `prob_hasDerivAt_log`,
`prob_hasDerivAt_scoreFac`, `prob_scoreFac_*`, `prob_hessFac_*`, `eq_7_3_24`, `ebasMxx`,
`ebas_integrable_mul`, `ebas_weighted_quad`, `probCoin`, `review_7_2_4`. Hayashi Ch 8
(`Hayashi.MaximumLikelihoodExamples`): `logitDensity`, `logitM`, `logitL`, `logitDm`, `logitD2`,
`eq_8_1_2`, `eq_8_1_7`, `eq_8_1_8`, `logit_score`, `logit_jac`, `logit_dom`, `logitDom`,
`logit_abs_m_le`, `logit_sp_le`, `logit_measurable`, `logit_score_measurable`,
`logit_jac_continuous`, `logit_abs_resid_le`, `logit_moments`, `logitInfo`,
`logit_log_one_sub`. Miao (`StructuralEstimation`): `gm_jacobian`, `gm_popJac`, `gm_covMat`,
`gm_clm_apply_eq_sum`.

## §25.1 Introduction (p. 811)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 811 | binary `Y ∈ {0, 1}`; response probability as goal | definitions; not formalised (overview) |

## §25.2 Binary Choice Models (pp. 811–812) — `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 811 | `P(x) = P[Y = 1 | X = x] = E[Y | X = x]` | `eq_25_1` (`E[1{Y = 1} | 𝓜] = E[Y | 𝓜]`), `models_binary_sq` |
| p. 811 | marginal effect = regression derivative | `models_index_marginal` (index case) |
| p. 811, Figure 25.1(a) | marriage probabilities | not formalised (empirical, figure) |
| p. 812, `Y = P(X) + e`, `E[e | X] = 0` | regression framework | `eq_25_1` |
| (25.1), p. 812 | two-point error | `eq_25_1` |
| (25.2), p. 812 | `var[e | X] = P(1 − P)` | `eq_25_2` (with `models_binary_memLp`) |
| p. 812 | scatterplots useless | not formalised (remark; printed slip "lies", corrections 10) |

## §25.3 Models for the Response Probability (pp. 812–814) — `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 812 | linear probability model; coefficients are marginal effects | `models_lpm_marginal` |
| p. 813 | LPM violates `[0, 1]` | `models_lpm_unbounded` |
| p. 813 | index model, `0 ≤ G ≤ 1`, symmetry `G(−u) = 1 − G(u)` | `models_index_bounds`, `models_symm` |
| p. 813 | index marginal effect `βg(x'β)` | `models_index_marginal` |
| p. 813 | probit `Φ`, logit `Λ(u) = (1 + e^{−u})⁻¹` | `models_logit_def` (Mathlib `Real.sigmoid`); `normCDF` (F3) |
| p. 813 | linear series, index series models | definitions (narrative); approximation claims not formalised (no theorem stated) |
| pp. 813–814, Figure 25.1(b) | fitted models | not formalised (empirical) |
| p. 814, box | history of probit and logit | not formalised (historical; Verhulst date, corrections 8) |

## §25.4 Latent Variable Interpretation (pp. 814–815) — `Models`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 814, (25.3) | `Y = 1` iff `X'β + e > 0`; `P(x) = 1 − G(−x'β) = G(x'β)` | `latent_index`, `latent_response`; instance `latent_normal_instance` |
| p. 815 | choice interpretation; probit/logit as latent models | `latent_normal_instance` (probit); remark otherwise |
| p. 815 | scale not identified, `β* = β/σ` | `latent_scale`, `latent_scale_not_identified` |
| p. 815 | normalisations `σ = 1`, `σ = π/√3 ≃ 1.8` | `latent_logistic_scale` (numeric; the logistic variance `π²/3` not formalised, corrections 12) |
| p. 815 | identified: `β*`, ratios, marginal effects | `latent_identified` |
| p. 815, (25.4) | nonparametric `P(x) = 1 − G(−m(x))`; `G`, `m` not separately identified | `eq_25_4`, `eq_25_4_not_identified` |
| p. 815 | no loss of generality in normal `G` with nonparametric `m` | `latent_normal_wlog` |

## §25.5 Likelihood (pp. 816–817) — `Likelihood`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 816 | Bernoulli mass `p^y(1 − p)^{1−y}` | `eq_25_5` (first equality) |
| (25.5), p. 816 | `π(Y | X) = G(Z'β)`, `Z = ±X` | `zOf`, `linkDensity`, `eq_25_5`; Hayashi's densities `lik_logit_density`, `lik_probit_density` |
| p. 816 | `ℓₙ(β) = Σ log G(Zᵢ'β)`; probit, logit | `logLik`, `lik_logLik_eq`, `lik_logitM_eq`, `lik_probitM_eq` |
| p. 816 | `h_logit = 1 − Λ`, `H_logit = Λ(1 − Λ)` | `hLogit`, `HLogit`, `lik_logit_h` |
| p. 816 | `h_probit = λ`, `H_probit = λ(x + λ)` | `HProbit`, `lik_probit_h` |
| p. 816 | `H > 0`; log-concave density ⇒ log-concave cdf | `lik_logconcave_cdf` (corrections 13), `lik_logit_h`, `lik_probit_h` |
| p. 816, fn 3–4 | `log φ` concave, `Φ` log-concave | `lik_normal_logconcave`, `lik_probit_logconcave`; constant corrected `lik_footnote_4`, `lik_footnote_4_printed_false` (corrections 5) |
| (25.6), p. 817 | score `Sₙ = Σ Zᵢh(Zᵢ'β)` | `eq_25_6`, `lik_score_apply` |
| (25.7), p. 817 | Hessian `Hₙ = Σ XᵢXᵢ'H(Zᵢ'β)` | `eq_25_7`, `lik_zOf_mul` |
| p. 817 | `H > 0 ⇒ Hₙ > 0 ⇒ ℓₙ` globally concave | `lik_hessian_quad`, `lik_logG_concave`, `lik_logG_strictConcave`, `lik_logLik_concave` |
| p. 817 | probit and logit log likelihoods concave, MLE unique | `lik_logit_concave`, `lik_probit_concave`, `lik_mle_unique`, `lik_logLik_mid` |
| p. 817 | Stata/R commands | not formalised (software) |

## §25.6 Pseudo-True Values (pp. 817–818) — `PseudoTrue`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 817 | `ℓ(β) = E log G(Z'β)` | `popLik` |
| (25.8), p. 817 | correct specification ⇒ `β₀` maximises `ℓ` | `eq_25_8` (F6 `eq_7_2_12`), `eq_25_8_logit`, `eq_25_8_probit` (with `pt_link_measurable`, `pt_link_density`, `pt_log_link`) |
| p. 818 | pseudo-true value under misspecification | definition (hypothesis `hmax` of Theorems 25.1–25.4) |
| p. 817 | `Q(β) = E[XX'H(Z'β)] ≥ 0`, `ℓ` concave | `qMat`, `pt_Q_quad`, `pt_concave` |
| (25.9), p. 817 | unique maximiser under full rank | `eq_25_9`, `eq_25_9_Q`, `pt_ident_of_Q` ("minimizer", corrections 4) |
| p. 818 | concavity/uniqueness are model properties | `pt_concave`, `eq_25_9` (no distributional hypothesis on `Y`) |
| p. 818 | `ℓ_probit`, `ℓ_logit`, `β_probit`, `β_logit` | `popLik` with `normCDF`, `Real.sigmoid` |
| (25.10), p. 818 | `H_logit` symmetric; `Q_logit = E[XX'Λ(1 − Λ)]` | `pt_HLogit_neg`, `eq_25_10` ("probit", corrections 3; `pt_HProbit_not_symm`) |
| (25.11), p. 818 | `Q_probit = E[XX'H_probit(Z'β)]` | `eq_25_11` |

## §25.7 Asymptotic Distribution (pp. 818–819) — `Consistency`, `Variance`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 25.1, p. 818 | logit consistency | `theorem_25_1`, `theorem_25_1_ident`; instance `theorem_25_1_instance` (corrections 14) |
| Theorem 25.2, p. 818 | probit consistency | `theorem_25_2`, `theorem_25_2_ident`; instance `theorem_25_2_instance` |
| p. 818 | `V = Q⁻¹ΩQ⁻¹`, `Ω = E[XX'h(Z'β)²]` | `omegaMat`; `theorem_25_3`, `theorem_25_4` |
| (25.12), p. 818 | `Ω_logit = E[XX'(Y − Λ(X'β))²]` | `eq_25_12` |
| (25.13), p. 819 | `Ω_probit = E[XX'λ(Z'β)²]` | `eq_25_13` |
| (25.14), p. 819 | `h(Z'β)² = g²(Y − G)²/(G²(1 − G)²)`; logit `(Y − Λ)²` | `eq_25_14`, `eq_25_14_logit` |
| Theorem 25.3, p. 819 | logit asymptotic normality | `theorem_25_3`; instance `theorem_25_3_instance` (corrections 15) |
| Theorem 25.4, p. 819 | probit asymptotic normality | `theorem_25_4`; instance `theorem_25_4_instance` |
| p. 819 | correct specification: `V = Q⁻¹` | `var_logit_correct_spec`, `eq_25_15`, `var_sandwich_eq`; Hayashi `logit_normal` (correctly specified logit) |
| (25.15), p. 819 | `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]` | `eq_25_15` (Hayashi `eq_7_3_24`; corrections 16), `eq_25_14_probit`, `var_probScore_eq`, `var_probHess_eq` |

## §25.8 Covariance Matrix Estimation (p. 820) — `Variance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 820 | `Q̂_logit`, `Ω̂_logit`, `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`, `V̂⁰ = Q̂⁻¹` | `qHat`, `omegaHat`, `vHat`, `var_qHat_logit`, `var_omegaHat_logit` |
| p. 820 | `Q̂_probit`, `Ω̂_probit`, `Q̂⁰_probit` | `var_qHat_probit`, `var_qHat0_probit` |
| p. 820 | (implicit) the estimators are positive semidefinite | `var_hat_quad`, `var_qHat_psd`, `var_omegaHat_psd` |
| p. 820 | consistency of `V̂` | not stated in the text; not formalised (F6 `eq_22_5` gives the sandwich under uniform convergence) |
| p. 820 | Stata/R options | not formalised (software) |

## §25.9 Marginal Effects (pp. 820–821) — `MarginalEffects`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 820 | `δ(x) = βg(x'β)` | `me_delta_eq` |
| p. 820 | `AME = E[δ(X)] = βE g(X'β)` | `me_ame` |
| p. 821 | estimators `δ̂(x)`, `AME^` | `me_ame_hat`, `meCoord` |
| p. 821 | polynomial index marginal effect | `me_poly` |
| (task) | delta-method variance of `δ̂ⱼ(x)` | `meDeriv`, `meD`, `me_jacobian`, `me_consistent`, `me_delta` (corrections 17) |
| p. 821 | Stata `margins` | not formalised (software) |

## §25.10 Application (pp. 821–822)

| Source | Claim | Lean |
| --- | --- | --- |
| Table 25.1, pp. 821–822 | logit/probit estimates and AMEs | not formalised (empirical) |

## §25.11 Semiparametric Binary Choice (pp. 821–822)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 822 | Manski's maximum score, Klein–Spady | not formalised (cited results, no statement proved in the text) |
| p. 822 | with nonparametric `m`, `G` and `m` not identified | `eq_25_4_not_identified`, `latent_normal_wlog` |

## §25.12 IV Probit (p. 823) — `IVProbit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 823 | the model, joint normal errors | hypotheses of `ivp_decomp`, `ivp_condDistrib` |
| p. 823 | `e₁ = ρe₂ + ε`, `ρ = σ₁₂/σ₂²`, `ε ~ N(0, σ_ε²)`, `σ_ε² = 1 − σ₁₂²/σ₂²` | `ivp_decomp` (F3 `gc_biv_indep`, `gc_biv_resid_law`) |
| (25.16), p. 823 | `Y₁* = μ(θ) + ε` | `ivMu`, `eq_25_16` |
| p. 823 | `ε` independent of `e₂`, `Y₂`; `Y₁* | Y₂ ~ N(μ, σ_ε²)` | `ivp_decomp`, `ivp_condDistrib` |
| p. 823 | joint density `Φ(μ/σ_ε)^{Y₁}(1 − Φ)^{1−Y₁}σ₂⁻¹φ(·/σ₂)` | `ivp_gauss_pos`, `ivp_prob`, `ivp_density` |
| p. 823 | the log likelihood `ℓₙ(θ)` | `ivp_loglik` |
| p. 823 | `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)` | not identified with free `σ_ε²`: `ivIndex`, `ivp_not_identified`; corrected `ivp_sigma_eps`, `ivp_ratio_inj`, `ivp_identified` (corrections 7) |
| p. 823 | logit factorisation not easy; Stata `ivprobit` | not formalised (remark, software) |

## §25.13 Binary Panel Data (pp. 824–825) — `Panel`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 824 | panel latent model; random vs fixed effects | definitions (`chamP`); remarks not formalised |
| p. 824 | `ΔYᵢₜ` does not eliminate `uᵢ` | `panel_diff_not_free` |
| p. 824 | no fixed effects probit estimator | not formalised (remark) |
| p. 824 | `N = 0`, `N = 2` trivial | `panel_cond_zero` (printed `0`: `panel_cond_zero_printed_false`, corrections 1), `panel_cond_two` |
| p. 824 | choice probabilities and their ratio | `panel_choice`, `panel_chamP_pos` |
| p. 824 | odds ratio `exp((X₂ − X₁)'β)` free of `u` | `panel_odds_ratio` |
| p. 825 | `P[Y₁ = 1 | N = 1] = 1 − Λ(ΔX'β)`, `P[Y₁ = 0 | N = 1] = Λ(ΔX'β)` | `chamJoint`, `chamCond`, `panel_filter_one`, `panel_cond_one` |
| p. 825 | conditional log likelihood, free of `uᵢ` | `panel_loglik_term`, `panel_loglik` |
| p. 825 | time-invariant regressors not identified | `panel_time_invariant` |
| p. 825 | `T > 2`; Stata note | not formalised (no derivation given; software, corrections 9) |

## §25.14 Technical Proofs (pp. 825–826) — `Consistency`, `Variance`, `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 825, proof of Theorem 25.1 | `|log Λ(t)| ≤ log 2 + |t|`; envelope | `proof_25_1_bound`, `asy_logit_integrable`, `asy_abs_dot_le` |
| (25.17), p. 826 | `(log Φ)' = λ ≤ 1 + |t|` (P&S 5.7.6) | `eq_25_17` (F3) |
| p. 826, proof of Theorem 25.2 | `|log Φ(t)| ≤ log √(2π) + t²/2 + |t|` | `proof_25_2_bound` (F3 `mills_neg_log_cdf_le`) |
| p. 826, proof of Theorem 25.3 | `|h_logit| ≤ 1`, `|H_logit| ≤ 1` | `proof_25_3_bound` |
| p. 826, proof of Theorem 25.4 | moment bound (cross term dropped); `|H_probit| ≤ 1` (P&S 5.7.7) | `proof_25_4_moment`, `proof_25_4_printed_false` (corrections 6), `proof_25_4_bound` |

## §25.15 Exercises (pp. 826–828) — `Exercises` (25.8 in `Normality`)

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 25.1 | relabelling flips all coefficients | `exFlip`, `exercise_25_1` |
| Exercise 25.2 | dollars → thousands multiplies the slope by 1000 | `exScale`, `exercise_25_2`, `exercise_25_2_thousand` |
| Exercise 25.3 | (25.1), (25.2) | `exercise_25_3` |
| Exercise 25.4 | (25.5) | `exercise_25_4` |
| Exercise 25.5 (a)–(d) | logit derivatives, `|H_logit| ≤ 1` | `exercise_25_5` |
| Exercise 25.6 (a)–(b) | probit derivatives | `exercise_25_6` |
| Exercise 25.7 (a)–(c) | (25.6)–(25.7); `Hₙ > 0`; concavity | `exercise_25_7_a`, `exercise_25_7_b`, `exercise_25_7_c` |
| Exercise 25.8 | FOC `E[Zh(Z'β₀)] = 0` | `exercise_25_8_logit`, `exercise_25_8_probit` (Hansen `eq_22_3`) |
| Exercise 25.9 | logit MLE FOC `Σ Xᵢ(Yᵢ − Λ(Xᵢ'β̂)) = 0` | `exercise_25_9` (`ex_foc`) |
| Exercise 25.10 | probit MLE FOC `Σ Zᵢλ(Zᵢ'β̂) = 0` | `exercise_25_10` |
| Exercise 25.11 | (25.14), logit simplification | `exercise_25_11` |
| Exercise 25.12 | probit by NLLS | `exercise_25_12` (corrections 20) |
| Exercise 25.13 (a)–(c) | (25.16); independence; conditional law | `exercise_25_13` |
| Exercise 25.14 (a)–(d) | heteroskedastic latent model | `exercise_25_14_a`, `exercise_25_14_b`, `exercise_25_14_c`, `exercise_25_14_d`; printed outcome `exercise_25_14_printed_false` (corrections 2) |
| Exercises 25.15–25.19 | CPS data | not formalised (empirical) |

## Supporting declarations

`asy_abs_zOf_dot`, `asy_min_of_max`, `asy_logitM_continuous`, `asy_probitM_continuous`,
`asy_logit_strictConcave`, `asyP`, `asyW`, `asy_randomSample`, `asy_coin_cond`, `asy_coin_Q`,
`asy_coin_estimator`, `lik_zOf_dot`, `lik_zOf_sq`, `norm_logitL_eq_sum`,
`norm_logitL_continuous`, `norm_logitL_le`, `norm_zOf_dot_measurable`, `norm_ball_le`,
`norm_HLogit_continuous`, `norm_HProbit_continuous`, `norm_logit_negjac`, `norm_logit_score_mul`,
`norm_logit_score_z`, `norm_logitDm_aesm`, `probDm`, `probD2`, `norm_prob_hasFDerivAt`,
`norm_prob_score`, `norm_prob_hasFDerivAt2`, `norm_prob_negjac`, `norm_prob_score_mul`,
`norm_probScore_abs_le`, `norm_probScore_measurable`.

## Deferred (proposal decision 6)

None of the decision-6 items occurs in Chapter 25 (the empirical-process route to Theorem 22.4
is replaced by the smooth form, as in Hansen Ch 22).
