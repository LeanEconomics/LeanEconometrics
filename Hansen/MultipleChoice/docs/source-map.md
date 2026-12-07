# Source map: Hansen Chapter 26

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 26,
Multiple Choice, pp. 829–852, with Exercises 26.1–26.18. Lean names are relative to
`Hansen.MultipleChoice`; modules are in `HANMultipleChoice/`. Departures and printed errors are
in [corrections](corrections.md).

Reused from dependencies (proposal decision 1, cited and not re-proved). AKMM SovereignDefault
(`AKMM.SovereignDefault`, DynamicProgramming): `ev_gumbelCDF`, `ev_gumbel`, `ev_integral`,
`ev_logit_pos`, `ev_logit_sum`, `ev_logit_continuous`, `ev_logit_of_gumbel`,
`gp_isProbabilityMeasure`, `gp_measure_Iic`. F3 (`Econometrics.SamplingDistributions`):
`normCDF`, `normPDF`, `ncdf_hasDerivAt`, `ncdf_continuous`, `ncdf_continuous_pdf`, `ncdf_pos`.
Hansen Ch 25 (`Hansen.BinaryChoice`): `latent_index`. Mathlib: `strong_law_ae`, `poissonMeasure`,
`gammaPDFReal`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `covariance` API,
`variance_id_gaussianReal`, `iIndepFun_pi`.

## §26.1 Introduction (p. 829)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 829 | survey of multinomial models | not formalised (overview) |

## §26.2 Multinomial Response (pp. 829–830) — `Logit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 829 | response probabilities `P_j(x) = P[Y = j | X = x]` | `logitProb`, `mlogitP` (parametric forms) |
| p. 829, Figure 26.1(a) | marital status by age | not formalised (empirical, figure) |
| (26.1), p. 830 | latent utility, `Y = j` iff `U_j* ≥ U_ℓ*` | `choiceSet` |
| p. 830 | adding `X'γ` leaves the choice unchanged; only `β_j − β_ℓ` identified | `mr_location_invariant`, `logit_sub_base` |
| p. 830 | scaling all utilities leaves the choice unchanged | `mr_scale_invariant` |

## §26.3 Multinomial Logit (pp. 831–832) — `Logit`, `GEV`, `ChoiceFromCDF`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.2), p. 831 | multinomial logit | `mlogitP`, `logitProb`; `logit_pos`, `logit_le_one`, `logit_sum`, `logit_lt_one`, `logit_log` |
| p. 831 | binary logit is `J = 2` | `logit_binary` |
| Definition 26.1, p. 831 | Type I extreme value `exp(−exp(−ε))` | `def_26_1` (AKMM `ev_gumbelCDF`) |
| Definition 26.2, (26.3), p. 831 | GEV joint distribution | `gevCDF`, `gevS`; `gevCDF_pos`, `gevCDF_lt_one`, `gevCDF_mono`, `gevCDF_eq`; existence of the law for `τ < 1` not constructed (corrections 9) |
| p. 831 | `J = 1`: Type I extreme value | `gev_one_dim` |
| p. 831 | `τ = 1`: product of independent Type I | `gev_tau_one`, `gev_tau_one_law` |
| p. 831 | correlation `1 − τ²` (Kotz–Nadarajah) | not formalised (cited; corrections 10) |
| Theorem 26.1, p. 831 | GEV errors ⇒ logit with `β_j/τ` | `theorem_26_1` (integral (26.27)), `theorem_26_1_law` (any law with c.d.f. (26.3)), instance `theorem_26_1_law_instance`; `τ = 1`: `theorem_26_1_iid` (AKMM `ev_logit_of_gumbel`) |
| p. 832 | coefficients `β_j/τ`; `τ` not identified | `theorem_26_1_scale`, `theorem_26_1_tau_not_identified` |
| p. 832 | i.i.d. Type I ⇒ multinomial logit | `theorem_26_1_iid` |
| p. 832 | extreme value assumption for convenience | not formalised (remark) |
| p. 832 | pmf `π(Y | X, β) = Π_j P_j^{1{Y = j}}` | `logit_pmf` |
| p. 832 | log-likelihood | `logitLogLik`, `logit_loglik_eq` |
| p. 832 | MLE has no closed form | not formalised (computational remark) |
| p. 832 | log-likelihood globally concave | `logit_loglik_concave` (with `lse_convex`, `indexMap`) |
| p. 832, Figure 26.1(b) | multinomial logit estimates | not formalised (empirical) |
| (26.4), p. 832 | marginal effects `P_j(β_j − Σ_ℓ β_ℓ P_ℓ)` | `logitME`, `eq_26_4` (via `logit_hasDerivAt`), `logitME_sum` |
| (26.5), p. 832 | AME estimator | `ameHat` |
| p. 832 | Stata/R commands | not formalised (software) |

## §26.4 Conditional Logit (pp. 833–836) — `ConditionalLogit`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.6)–(26.7), p. 833 | alternative-varying regressors | `condLogitP` (with `W'β_j + X_j'γ`) |
| p. 833 | identification of `γ`, `β_j − β_ℓ` up to scale | `cl_depends_on_differences`, `mr_location_invariant`, `mr_scale_invariant` |
| (26.8), p. 834 | conditional logit probabilities from Theorem 26.1 | `eq_26_8`; footnote 5 (GEV errors): `eq_26_8_gev` |
| p. 834 | log-likelihood, MLE | as `logitLogLik` with indices `W'β_j + X_j'γ` (no separate theorem) |
| p. 834, Table 26.1 | Koppelman estimates | not formalised (empirical) |
| (26.9), p. 834 | `δ_jj = γP_j(1 − P_j)` | `eq_26_9`, `clME`, `clME_hasDerivAt`, `cl_hasDerivAt` |
| (26.10), p. 834 | `δ_jℓ = −γP_jP_ℓ` | `eq_26_10` |
| p. 834 | symmetry `δ_jℓ = δ_ℓj` | `cl_symm` |
| p. 834 | signs of `AME_jj` and `AME_jℓ` | `cl_ame_own`, `cl_ame_cross` |
| pp. 834–835, Table 26.2 | AME estimates and elasticities | not formalised (empirical, numeric) |
| p. 836 | `γ = γ₁ + γ₂W` interaction model | `cl_interaction` |
| p. 836 | Stata/R commands | not formalised (software) |

## §26.5 Independence of Irrelevant Alternatives (pp. 836–837) — `ConditionalLogit`, `NestedLogit`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.11), p. 836 | odds ratio | `eq_26_11` |
| p. 836 | odds depend only on `X_j`, `X_ℓ`; unaltered by other alternatives | `iia_other_inputs`, `iia_add_alternative` |
| p. 836 | Luce (1959) axiomatic derivation | not formalised (cited) |
| p. 837 | red bus/blue bus: 50–50 → 33–33–33 | `red_blue_two`, `red_blue_three`, `logit_const`; nested resolution `nested_red_blue`, `nested_red_blue_limit` |

## §26.6 Nested Logit (pp. 837–840) — `NestedLogit`, `ChoiceFromCDF`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.12), p. 837 | utilities `μ_jk + ε_jk` | `μ : α → ℝ`, groups `grp : α → ι` |
| (26.13), p. 837 | nested GEV distribution | `nestedCDF`, `nestI`; `nestedCDF_continuous` |
| p. 837 | product of `J` GEV distributions; independent across groups | `eq_26_13_prod` |
| p. 837 | all `τ_j = 1`: independent, conditional logit | `nested_tau_one`, `nested_tau_one_law`, `nested_tau_one_logit` |
| p. 837 | single-alternative group: `τ` not identified | `nested_cond_sum` (a singleton group has `P_{k|j} = 1`; remark otherwise) |
| p. 838, Figure 26.2 | nesting tree | not formalised (figure) |
| pp. 838–839 | identification, sequential interpretation | not formalised (remarks) |
| Theorem 26.2, p. 839 | `P_jk = P_{k|j}P_j` | `theorem_26_2` (integral), `theorem_26_2_law`, instance `theorem_26_2_law_instance`; `nestCond`, `nestGroup`, `nestIt`, `nested_hasDerivAt`, `nested_partial_continuous` |
| p. 839 | probabilities sum to one | `nested_cond_sum`, `nested_group_sum`, `nested_prob_sum` |
| p. 839 | log-likelihood `log P_{k|j} + log P_j` | `nested_logLik_term` |
| pp. 839–840 | Koppelman nested logit, `τ = 0.24` ⇒ correlation 0.94 | not formalised (empirical; `1 − 0.24² = 0.9424` is the cited correlation formula, corrections 10) |
| p. 840 | multiple nesting levels, Goldberg (1995) | not formalised (remark) |

## §26.7 Mixed Logit (pp. 840–841) — `MixedLogit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 840 | random coefficients `η ∼ F(η | α)` | `mixedP` (law `F`) |
| p. 840 | `V_j = X_j'(η − γ) + ε_j`; correlated errors | `mixed_cov` (corrected), `mixed_cov_printed_false` (corrections 3) |
| p. 841 | conditional probabilities from (26.8) | `condLogitP` at `η` |
| (26.14), p. 841 | unconditional probabilities | `mixedP`, `mixed_bounds`, `mixed_sum`, `mixed_integrable`, `mixed_continuous` |
| (26.15), p. 841 | log-likelihood | as `logitLogLik` with `mixedP` (no separate theorem; corrections 4) |
| p. 841 | simulation estimator converges as `G → ∞` | `mixed_simulator_ae`, `mixed_simulator_prob` |
| p. 841, footnote 9 | quadrature, computational remarks | not formalised (computational) |

## §26.8 Simple Multinomial Probit (pp. 841–842) — `Probit`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.16)–(26.17), p. 841 | i.i.d. `N(0, 1)` errors | `Measure.pi fun _ => gaussianReal 0 1`; `probit_law_Iic`, `probit_gauss_Iic` |
| p. 842 | identification as multinomial logit | `mr_location_invariant`, `mr_scale_invariant` (any errors) |
| Theorem 26.3, (26.18), p. 842 | one-dimensional integral | `theorem_26_3` (with `probit_hasDerivAt`) |
| p. 842 | log-likelihood, Stata commands | not formalised (no claim; software) |

## §26.9 General Multinomial Probit (pp. 842–843) — `Probit`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.19), p. 842 | differenced utilities | `choiceSet` (differences inside `cfc_choice_prob`) |
| (26.20), p. 843 | `Σ_J = I + 11'` for i.i.d. `N(0, 1)` | `eq_26_20` (uncorrelated unit-variance errors), instance `eq_26_20_normal` |
| p. 843 | `(J − 1)J/2 − 1` free covariance parameters | `probit_free_params`; `J = 4`: five, `probit_free_params_four` |
| p. 843 | GHK simulator, simulated ML | not formalised (computational) |
| p. 843 | estimated covariance table | not formalised (empirical) |

## §26.10 Ordered Response (pp. 844–845) — `Ordered`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 844 | thresholds, `Y = j` iff `α_{j−1} < U* ≤ α_j` | `ordCum`, `ordP` |
| p. 844 | `J = 2` is binary choice | `ord_binary`, `ord_binary_latent` (Ch 25 `latent_index`) |
| p. 844 | `P_j(x) = G(α_j − x'β) − G(α_{j−1} − x'β)` | `ord_latent_first`, `ord_latent_mid`, `ord_latent_last`, `ord_interior`, `ord_sum`, `ord_nonneg` |
| p. 844 | cumulative `P[Y ≤ j | x] = G(α_j − x'β)` | `ordCum`, `ord_cum` |
| p. 844 | marginal effects | `ord_me` |
| p. 844 | marginal cumulative effects | `ord_me_cum` |
| p. 845, Figure 26.3 | ordered choice picture | not formalised (figure) |
| p. 845 | log-likelihood, Stata | not formalised (no claim; software) |

## §26.11 Count Data (pp. 845–847) — `CountData`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 845 | counts `Y ∈ {0, 1, 2, …}`, `Σ_j P_j = 1` | `poisson_hasSum_one`; "positive" corrected: `poisson_zero_pos` (corrections 5) |
| p. 846 | Poisson pmf, `λ(x) = exp(x'β)` | `poisP`, `poisP_eq` |
| p. 846 | mean = variance = `λ` | `poisson_hasSum_mean`, `poisson_hasSum_fact2`, `poisson_hasSum_var`, `poisson_mean`, `poisson_variance`, `poisson_succ` |
| p. 846 | log-likelihood | `poisson_logpmf`, `poissonLogLik`, `poisson_loglik_eq` |
| p. 846 | first and second derivatives | `poisson_score`, `poisson_hessian`, `poisson_line` |
| p. 846 | negative definite Hessian; global concavity | `poisson_hessian_neg` (corrections 11), `poisson_loglik_concave` |
| p. 846 | pseudo-true FOC `E[X(Y − exp(X'β))] = 0` | `poisson_foc`, `poisson_cef_moment`; maximiser `poisson_pseudo_max` |
| p. 846 | series approximation of `log E[Y | X]` | not formalised (heuristic remark) |
| p. 846 | robust covariance advised | not formalised (no claim; Ch 22 sandwich) |
| p. 847 | mixed Poisson; negative binomial as Poisson–Gamma mixture | `poisson_gamma_mixture` ("mixed probit", corrections 6) |
| p. 847 | Stata commands | not formalised (software) |

## §26.12 BLP Demand Model (pp. 847–849) — `BLP`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.21), p. 847 | utility with outside good | `blpShare` (outside good in the denominators) |
| (26.22), p. 848 | `E[Z_jξ_j] = 0` | not formalised (moment assumption for GMM; no claim) |
| (26.23), p. 848 | `δ_j = X_j'γ + ξ_j` | definition (no claim) |
| p. 848, (26.24) | simulated shares | `blpShare`; printed version `blpPrinted`, `blp_printed_shift`, `blp_printed_not_injective` (corrections 1) |
| (26.25), p. 848 | `S_j = P̃_j(δ, α)` | `blpShare_pos`, `blpShare_sum_lt` |
| p. 848 | monotonicity; one-to-one map `δ ↔ S` | `blp_share_mono`, `blp_share_not_mono` (corrections 2), `blp_unique`, `blp_logit_inverse`, `blp_logit_injective`, `blp_logit_share` |
| (26.26), p. 848 | the iteration converges | `blpT`, `blpT_eq`, `blp_fixed_iff`, `blpT_mono`, `blpT_shift_lt`, `blpT_coord_lt`, `blpT_strict`, `blpT_nonexpansive`, `blp_edelstein`, `blp_iterate_tendsto`; `blpPhi`, `blp_log_share`, `blpPhi_anti`, `blpPhi_shift`, `blp_den_pos`; existence for mixed shares not formalised (corrections 13) |
| p. 848 | moment equations | not formalised (GMM setup; Ch 13) |
| p. 849 | GMM estimator | not formalised (definition; Ch 13 GMM) |
| p. 849 | demographics as random coefficients | not formalised (remark) |
| p. 849 | Berry–Linton–Pakes `J → ∞` asymptotics | not formalised (cited, outside the chapter's proofs) |
| p. 849 | software | not formalised |

## §26.13 Technical Proofs (pp. 849–851) — `GEV`, `ChoiceFromCDF`, `NestedLogit`, `Probit`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 849 | `P_j = (Σ_ℓ exp(−μ_jℓ/τ))⁻¹` | inside `eq_26_27_gev` |
| p. 849 | `F_j = ∂F/∂ε_j` for (26.3) | `gevPartial`, `gev_hasDerivAt`, `gev_partial_nonneg`, `gev_partial_continuous`, `gevS_pos`, `gevS_update` |
| (26.27), p. 849 | `P[Y = j] = ∫ F_j(ε_j + μ_{j·}) dε_j` | `cfc_choice_prob` (any law; corrections 8), `cfc_increment`, `cfc_strip` |
| p. 850 | proof of Theorem 26.1 | `eq_26_27_gev` (AKMM `ev_integral`) |
| p. 850 | proof of Theorem 26.2 | `theorem_26_2`, `nested_hasDerivAt`, `nestI_update_self`, `nestI_update_ne`, `nestI_pos`, `nestI_nonneg`, `nestIt_pos`, `nest_den_pos` |
| p. 851 | proof of Theorem 26.3 | `theorem_26_3`, `probit_hasDerivAt` (notation slip, corrections 7) |

## §26.14 Exercises (pp. 851–852) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 26.1 | `0 ≤ P_j ≤ 1`, `Σ P_j = 1` | `exercise_26_1` |
| Exercise 26.2 | depends on `β_j − β_J` | `exercise_26_2` |
| Exercise 26.3 | (26.4) | `exercise_26_3` (`eq_26_4`) |
| Exercise 26.4 | (26.8) | `exercise_26_4` (`eq_26_8`) |
| Exercise 26.5 | (26.9), (26.10) | `exercise_26_5` |
| Exercise 26.6 | depends on `β_j − β_J`, `x_j − x_J` | `exercise_26_6` |
| Exercise 26.7 | estimator of `AME_jj` | `exercise_26_7` |
| Exercise 26.8 | (26.11) | `exercise_26_8` |
| Exercise 26.9 | `P_j/P_ℓ = exp((x_j − x_ℓ)'γ)` | `exercise_26_9` |
| Exercise 26.10 | within-nest odds independent of other groups | `exercise_26_10_a`, `exercise_26_10_b` ("what does this mean": IIA within nests) |
| Exercise 26.11 | between-nest odds independent of other groups | `exercise_26_11_a`, `exercise_26_11_b` (IIA across nests) |
| Exercises 26.12–26.18 | estimation with cps09mar and Koppelman data | not formalised (empirical) |
