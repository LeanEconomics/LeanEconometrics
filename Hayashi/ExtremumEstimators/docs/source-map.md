# Source map: Hayashi Chapter 7, Extremum Estimators

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 7, pp. 445–506, cited
by printed page. Lean names are relative to `Hayashi.ExtremumEstimators`; names marked *F6* are
in `Econometrics.ExtremumEstimators` (`Foundations/ExtremumEstimators`), which proves the
general theory of the chapter; *Ch 1* and *Ch 3* are `Hayashi.FiniteSampleOLS` and
`Hayashi.SingleEquationGMM`; *F3* is `Econometrics.SamplingDistributions`. Departures are in
[corrections](corrections.md).

## §7.1 Extremum Estimators (pp. 446–456)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 446, (7.1.1), Lemma 7.1 | Extremum estimator; measurable maximiser | F6 `IsExtremumEstimator`, `lemma_7_1` |
| p. 447, (7.1.2)–(7.1.3) | M-estimator and GMM objectives | F6 `mObjective`, `gmmObjective`, `gmmObjective_isMaxOn_iff` |
| p. 448–449, (7.1.4)–(7.1.6) | ML as an M-estimator | F6 `eq_7_1_5`, `eq_7_1_6` |
| p. 449, (7.1.7) | GMM from `E(w_t − μ(θ₀)) = 0` | `nmG`, `example_7_1_gmm` |
| pp. 449–450, Example 7.1, (7.1.8) | Normal mean: ML = GMM = sample mean | `eq_7_1_8`, `nm_logF_eq`, `nm_ss_decomp`, `example_7_1_ml`, `example_7_1_gmm` |
| pp. 450–451, (7.1.9)–(7.1.11) | Conditional ML = joint ML when `θ`, `ψ` unrelated | F6 `condML_eq_jointML` |
| p. 451 | Conditional ML less efficient when related (Gouriéroux–Monfort) | Not formalised (cited) |
| p. 451, Example 7.2, (7.1.12)–(7.1.13) | Normal regression: ML = OLS, `σ̂² = SSR/n` | `nrLogF`, `nrDens`, `nr_log_dens`, `eq_7_1_13`, `nr_mObjective`, `example_7_2` (Ch 1 `prop_1_5`) |
| pp. 451–452, Example 7.3, (7.1.14)–(7.1.15) | Probit likelihood | `probDensity`, `eq_7_1_14`, `prob_density`, `prob_pos`, `eq_7_1_15` |
| p. 452–453, (7.1.16)–(7.1.17) | Invariance of extremum estimators and of ML | F6 `eq_7_1_17`, `ml_invariant` |
| p. 453, (7.1.18)–(7.1.19) | NLS: maximising `Qₙ` is minimising SSR | `eq_7_1_19` (F6 `mObjective`) |
| p. 453, Example 7.4, (7.1.20) | CES: monotone (and concave) | `ngmmCES`, `example_7_4` (monotonicity); concavity not formalised (corrections 13) |
| p. 454, (7.1.21)–(7.1.23) | Linear GMM moment | `eq_7_1_23` |
| p. 454, (7.1.24), fn 3 | Generalised nonlinear IV | F6 `gmmObjective` with `g = x·a(y, z; θ)` (definition) |
| pp. 454–455, Example 7.5, (7.1.25)–(7.1.28) | Euler-equation GMM | `ngmm_uprime`, `eq_7_1_26`, `eq_7_1_27`, `eq_7_1_28` |
| p. 455, RQ 7.1.1 | Probit `E(y | x) = Φ(x'θ₀)`; NLS `m` | `prob_condMean`, `review_7_1_1` |
| p. 455, RQ 7.1.2 | Probit orthogonality conditions | `review_7_1_2` |
| p. 455, RQ 7.1.3 | ML not available for the GMM model | Not formalised (no claim) |
| pp. 455–456, RQ 7.1.4 | `E(ε | x) = 0` vs `E(εx) = 0`; NLS inconsistency | `ngmm_orth_of_condMean`, `ngmm_rq714`, `ngmm_not_consistent`, `review_7_1_4` |
| p. 456, RQ 7.1.5 | GMM not invariant | `ngmm_not_invariant`, `review_7_1_5` (corrections 16) |

## §7.2 Consistency (pp. 456–469)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 456–459, (7.2.1)–(7.2.3), Props 7.1–7.2, Lemma 7.2 | Consistency theorems, convexity lemma, ULLN | F6 `prop_7_1`, `prop_7_2`, `convexity_lemma`, `lemma_7_2`, `lemma_7_2_vec` |
| pp. 459–460, Props 7.3–7.4, fn 6 | M-estimators | F6 `prop_7_3`, `prop_7_4`, `mest_concaveOn` |
| p. 460, (7.2.4) | Probit `m` with `Φ(−v) = 1 − Φ(v)` | `eq_7_2_4` |
| pp. 460–461, Example 7.6, (7.2.5) | `(log Φ)' = φ/Φ`, `φ/Φ` decreasing, `log Φ` strictly concave, probit `m` concave | `eq_7_2_5`, `example_7_6` (F3 `mills_lower_strictAnti`, `mills_logCdf_strictConcaveOn`) |
| p. 461, (7.2.6) | Concavity after reparameterisation | F6 `eq_7_2_6`, `prop_7_4_reparam` |
| p. 461, fn 7 | Necessary condition for concavity (sign error) | F6 `footnote_7`, `footnote_7_printed_false`; `example_7_7_not_concave` (corrections 1) |
| pp. 461–462, Example 7.7, (7.2.7) | `γ = 1/σ`, `δ = β/σ`; `m̃` concave | `nrTau`, `nrTauInv`, `nrLogFt`, `nrLin`, `eq_7_2_7`, `nr_logFt_concave`, `example_7_7`, `example_7_7_not_concave` |
| pp. 462–463, (7.2.8)–(7.2.10) | NLS identification | F6 `eq_7_2_8`, `eq_7_2_9`, `eq_7_2_10` |
| p. 463, (7.2.11)–(7.2.13), fn 8 | KL inequality, density identification | F6 `eq_7_2_12`, `eq_7_2_13` |
| p. 464–465, Props 7.5–7.6, remarks | Conditional ML consistency; QML | F6 `prop_7_5`, `prop_7_6`, `kl_unconditional` |
| pp. 465–466, Example 7.8 | Identification and dominance, linear regression | `ebasMxx`, `ebas_quad`, `ebas_measure_ne`, `nr_section_null`, `example_7_8_ident`, `example_7_8_moment`, `example_7_8_integrable` |
| p. 466 | Conditional ML consistent for ergodic stationary data, `E(xx')` nonsingular | `example_7_8`, instance `example_7_8_instance` (corrections 7) |
| pp. 466–467, Example 7.9, (7.2.14), fn 9 | Probit identification, bound on `|log Φ|`, dominance, consistency | `example_7_9_ident`, `eq_7_2_14`, `prob_abs_dot_le`, `footnote_9`, `example_7_9_integrable`, `example_7_9`, instance `example_7_9_instance` |
| p. 467–468, (7.2.15), Prop 7.7 | GMM consistency | F6 `gmm_core`, `gmm_unif`, `prop_7_7` |
| p. 468 | Concave GMM objectives | F6 `prop_7_2` (remark); linear GMM concavity `ngmm_concave` |
| p. 468, RQ 7.2.1 | Necessity of density identification (wording slip) | F6 `review_7_2_1` (corrections 2) |
| p. 468, RQ 7.2.2 | Conditional mean identification necessary and sufficient | F6 `review_7_2_2` |
| p. 468, RQ 7.2.3 | Linear NLS identified if `E(xx')` nonsingular | `review_7_2_3` |
| p. 469, RQ 7.2.4 | Probit NLS identification | `review_7_2_4` |
| p. 469, RQ 7.2.5 | QML consistent for `θ*` | F6 `review_7_2_5` |
| p. 469, RQ 7.2.6 | Rank condition = Prop 7.7(a) for linear GMM | `ngmm_rank`, `review_7_2_6` (Ch 3 `ident_unique_iff`) |
| p. 469, RQ 7.2.7 | Linear GMM objective concave, Hessian `−S'ŴS` | `ngmm_concave`, `ngmm_hessian`, `review_7_2_7` |
| p. 469, RQ 7.2.8 | Identification with singular `W` | F6 `review_7_2_8` |

## §7.3 Asymptotic Normality (pp. 469–487)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 470–476, (7.3.1)–(7.3.15), Props 7.8–7.9, fns 10–13 | Asymptotic normality of M-estimators and conditional ML | F6 `prop_7_8`, `prop_7_8_unif`, `prop_7_9`, `eq_7_3_5`, `footnote_11`, `eq_7_3_11`–`eq_7_3_15` |
| p. 476 | Finite-sample comparison of the two estimators | Not formalised (remark) |
| pp. 476–477, Example 7.10, (7.3.16)–(7.3.17), fn 14 | Score, Hessian, `ss'` of the normal regression | `rnScoreB`, `rnScoreS`, `rnScore`, `rn_score_eq`, `eq_7_3_17_score`, `rnHess`, `eq_7_3_17_hessian`, `eq_7_3_17_outer` |
| p. 477 | `E ε³ = 0`, `E ε⁴ = 3σ₀⁴` | `rn_pow_pdf`, `rn_pow_one_pdf`, `rn_std_moments`, `rn_gauss_map`, `rn_gauss_pow`, `rn_gauss_moments` |
| p. 477, (7.3.18) | `−E[H] = E[ss'] = diag(E(xx')/σ₀², 1/(2σ₀⁴))` | `rn_score_poly`, `rn_hess_poly`, `rn_indep_poly`, `eq_7_3_18`, `eq_7_3_18_instance`, `ebas_bilin` |
| p. 477, (7.3.19) | Average Hessian at consistent estimators | `rnHbarF`, `eq_7_3_19` (with `rn_plim_const`, `rn_plim_sum`, `rn_plim_dot`, `rn_plim_mulVec`) |
| pp. 477–478, Example 7.11, (7.3.20)–(7.3.22) | Probit score and Hessian (`y² = y`) | `probScoreFac`, `eq_7_3_21`, `probHessFac`, `prob_deriv_pdf`, `eq_7_3_22`, `prob_line`, `prob_hasDerivAt_log`, `prob_hasDerivAt_scoreFac`, `prob_scoreFac_true`, `prob_scoreFac_false`, `prob_hessFac_true`, `prob_hessFac_false` |
| p. 478, (7.3.23)–(7.3.24) | Conditional and unconditional information equality, `λ(v)λ(−v)xx'` | `eq_7_3_23`, `prob_cond_pointwise`, `prob_integral_bool`, `eq_7_3_24`, `eq_7_3_24_instance` |
| p. 478, (7.3.25)–(7.3.26) | Braces "between 0 and 2" (false); `‖H‖ ≤ 2‖xx'‖` | `example_7_11_braces`, `example_7_11_printed_false`, `eq_7_3_26` (corrections 3) |
| p. 478 | Conditions (4), (5) of Prop 7.9 for probit (NM fn 29) | `eq_7_3_26`, `example_7_11_nonsing`, `ebas_weighted_det`, `ebas_weighted_quad` |
| pp. 478–480, (7.3.27)–(7.3.33), Prop 7.10, (7.3.34)–(7.3.35) | GMM asymptotic normality | F6 `eq_7_3_28`, `prop_7_10`, `prop_7_10_unif`, `eq_7_3_34`; linear case Ch 3 |
| p. 481, (7.3.36) | Efficient weighting | F6 `eq_7_3_36` (Ch 3 `eq_3_5_11`) |
| p. 481 | `J →d χ²(K − p)` (cited, NM §9.5) | `eff_J`, instance `eff_J_instance` (`effG`, `eff_G_gram`) (Ch 3 `jtest_law`) (corrections 12) |
| p. 481 | Estimation of `S` | Not formalised here (F5 `VARHAC`, `HACConsistency`) |
| pp. 481–482, (7.3.37) | GMM `Avar ≥ E[ss']⁻¹` (cited, NM Thm 5.1) | `eff_info_quad`, `eq_7_3_37`, `eq_7_3_37_instance` (corrections 12) |
| p. 482, (7.3.38)–(7.3.39) | Score as moment: GMM = ML | F6 `review_7_3_4` (variance); numerical equality is the definition |
| pp. 483–486, (7.3.40)–(7.3.49), Table 7.1 | Common format | F6 `prop_7_8_unif`, `review_7_3_5`, `eq_7_3_49` |
| p. 486, RQ 7.3.1 | `E sₙ = 0`, `−(1/n)E Hₙ = E[sₙsₙ']` | `review_7_3_1` |
| p. 486, RQ 7.3.2 | Conditional IME for linear regression | `rn_cond_ime`, `review_7_3_2` |
| p. 486, RQ 7.3.3 | First Avar estimator for linear regression (printed answer wrong) | `rnHbar`, `rn_hbar_ml`, `rnBasis`, `rnHmat`, `rn_first_avar`, `review_7_3_3`; second estimator `rnOPG`, `rnX0`, `rnY0`, `rn_opg_ne` (corrections 4) |
| pp. 486–487, RQs 7.3.4–7.3.6 | GMM with the score; Taylor steps; factor ½ | F6 `review_7_3_4`, `review_7_3_5`, `review_7_3_6` |

## §7.4 Hypothesis Testing (pp. 487–497)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 487–495, (7.4.1)–(7.4.30), Prop 7.11, Table 7.2 | Constrained estimator, trinity | F6 `eq_7_4_4`, `prop_7_11_a`, `prop_7_11`, `eq_7_4_11`, `eq_7_4_25`, `eq_7_4_30` |
| p. 496, RQ 7.4.1 | LM for ML in OPG form | F6 `eq_7_4_25` with the OPG `Σ̃` (F6 `eq_7_3_15`); the display is a substitution |
| p. 496, RQ 7.4.2 | Derive (7.4.18) | ML: F6 `prop_7_11_a`; GMM part: `review_7_4_2` |
| p. 496, RQ 7.4.3 | LR needs `Σ = −Ψ` | `rq_scaled_chisq`, `review_7_4_3` (scalar case, corrections 17) |
| p. 496, RQ 7.4.4 | Serial correlation: none is `χ²` | `review_7_4_4` (scalar case) |
| p. 496, RQ 7.4.5, (7.4.31) | Robust LM `→d χ²(r)` | `review_7_4_5_alg`, `review_7_4_5_inv`, `review_7_4_5` |
| pp. 496–497, RQ 7.4.6, (7.4.32) | (7.4.27) for M-estimators | F6 `trin_taylor2`, `eq_7_4_30` |
| p. 497, RQ 7.4.7, (7.4.33) | (7.4.27) for GMM | `review_7_4_7` (algebra; `o_p` step not formalised, corrections 18) |

## §7.5 Numerical Optimization (pp. 497–500)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 497, (7.5.1)–(7.5.2) | Quadratic approximation | `noptQuad` |
| p. 498, (7.5.3) | Newton–Raphson step maximises the approximation | `noptNR`, `nopt_symm`, `nopt_expand`, `eq_7_5_3`, `eq_7_5_3_max` |
| p. 498 | "Often converges quickly" | `nopt_newton_step`, `nopt_newton_converges`, `nopt_newton_instance` (addition, corrections 20) |
| p. 498 | `Avar` estimate `−Hₙ(θ̂)⁻¹` | F6 `eq_7_3_14` |
| p. 498, (7.5.4)–(7.5.5) | Linearisation of `gₙ` | `eq_7_5_4` |
| p. 498, (7.5.6) | Gauss–Newton step = linear GMM | `eq_7_5_6` |
| p. 499, (7.5.7) | Common format | `eq_7_5_7` |
| p. 499 | GN = NR when `gₙ` linear | `nopt_transpose`, `nopt_gmm_grad`, `nopt_gmm_hess`, `nopt_gn_eq_nr` |
| p. 499, (7.5.8)–(7.5.10) | Nonlinear in parameters only | `eq_7_5_9`, `eq_7_5_10` |
| p. 500 | CPU-time remark | Not formalised (remark) |
| p. 500, RQ 7.5.1 | `Qₙ` increases for concave `Qₙ` | `nopt_nr_gain`, `nopt_concave_nsd`, `review_7_5_1` |
| p. 500, RQ 7.5.2, (7.5.11)–(7.5.12) | Gauss–Newton for NLS | `eq_7_5_11`, `nopt_gn_nls`, `review_7_5_2` (Ch 1 `eq_1_2_1`) |

## Problem Set (pp. 501–505)

| Source | Claim | Lean |
| --- | --- | --- |
| Analytical Exercise 1 | KL inequality | F6 `exercise_7_1_a`, `exercise_7_1_b`, `exercise_7_1_c`, `eq_7_2_12` |
| Analytical Exercise 2 | Score mean zero, information matrix equality | F6 `exercise_7_2_a`, `exercise_7_2_b`, `exercise_7_2_deriv`, `exercise_7_2_hessian` |
| Analytical Exercise 3(a) | ML = OLS, restricted ML = restricted LS | `exercise_7_3_a` (Ch 1 `prop_1_5`, `rls_min`, `eq_1_5_17`) |
| Analytical Exercise 3(b) | `Qₙ(θ̂)`, `Qₙ(θ̃)` in SSR | `exercise_7_3_b` (F6 `exercise_7_3_b`, Ch 1 `review_1_5_3`) |
| Analytical Exercise 3(c) | Consistency of `Σ̂`, `Σ̃` | `exer_const`, `exercise_7_3_c` (corrections 19) |
| Analytical Exercise 3(d) | W, LM, LR in matrix form | `exerSig`, `exer_sig_inv`, `exercise_7_3_d_wald`, `exercise_7_3_d_score`, `exercise_7_3_d_lm`, `exercise_7_3_d_lr` |
| Analytical Exercise 3(e) | W, LM, LR in SSRs | `exercise_7_3_e` (Ch 1 `exercise_1_5_b`; F6 `exercise_7_3_e_LR`) |
| Analytical Exercise 3(f) | `W ≥ LR ≥ LM` | F6 `exercise_7_3_f`; `exercise_7_3_f'` for the regression statistics |
| p. 505, answer 2a | Score mean zero | F6 `exercise_7_2_a` |
| References (pp. 505–506) | — | Not formalised |
