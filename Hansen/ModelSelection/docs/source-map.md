# Source map: Hansen Chapter 28

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 28,
Model Selection, Stein Shrinkage, and Model Averaging, pp. 870–921, with Exercises 28.1–28.12.
Lean names are relative to `Hansen.ModelSelection`; modules are in `HANModelSelection/`.
Departures and printed errors are in [corrections](corrections.md).

Reused from dependencies (proposal decision 1, cited and not re-proved): Hayashi Ch 1
(`Hayashi.FiniteSampleOLS`: `ErrorMoments`, `meanVec`, `varMat`, `moments_quadForm`,
`moments_varMat_affine`, `olsCoef`, `ssr`, `eq_1_2_1`, `eq_1_2_14`, `alg_resid_eq_ann_err`,
`rlsCoef`, `rls_W_det_ne_zero`, `eq_1_4_9_eq_1_4_11`, `rls_F_eq_t_sq`, `tRatio`); F1
(`projMat`, `annMat`, `idem_trace_projMat`, `idem_trace_annMat` and the `idem_*` API); F3
(`stein_div`, `gq_coord`, `ncChiSq`, `nc_hasLaw`, `nc_mono`, `nc_zero`, `chiSq`,
`chisq_gamma_rpow_exp`, `chisq_ae_pos`, `chisq_singleton`, `cv_chiSq_continuous`,
`cv_chiSq_cdf_lt`, `normCDF`, `normPDF`, `millsUpper`, `tn_millsUpper_gt`, `mills_upper_le`); F4
(`cdf_tendstoInDistribution_iff`, `IsOpOne`); F2 (`eq_B_48`, `eq_B_49`, `mzConst_pos`,
`symm_integrable_sum_rpow`, `wq_integrable_quad`, `wq_memLp_two`, `ros_integrable_rpow`); F6 (`kl_integral_log_le`); Hansen Ch 3
(`looSigma2`, `looResid`, `eq_3_46`, `eq_3_34`); Hansen Ch 4 (`theorem_4_6_loo`); Hansen Ch 26
(`logitProb`, `logit_pos`, `logit_sum`). "Corollary of X" means the Hansen form is stated here
with the proof X.

## §28.1–28.2 Introduction, model selection (pp. 870–872) — `WMSE`, `Criteria`

| Source | Claim | Lean |
| --- | --- | --- |
| §28.1 | overview | narrative; not formalised |
| p. 871 | `wmse θ̂ = tr E[(θ̂ − θ)(θ̂ − θ)']W = E[(θ̂ − θ)'W(θ̂ − θ)]` | `wmse`; `wmse_unbiased` (`= tr(WV)`) |
| (28.1) | `wmse θ̂ = K` (`W = V⁻¹`) | `eq_28_1` |
| (28.2) | `wmse θ̃ = θ'V⁻¹θ = λ` for `θ̃ = 0` | `eq_28_2`, `wmseLam`, `wmse_lam_nonneg` |
| p. 871 | `E[λ̂] = λ + K`; `λ̃ = λ̂ − K` unbiased | `wmse_lamHat_mean` (moment identity `wmse_affine_mean`) |
| p. 871 | rule: use `θ̂` iff `W > 2K` (`λ̃ > K`) | `wmse_rule` |
| (28.3), (28.4) | regression BIC and AIC | `bicReg`, `aicReg` |
| (28.5) | `CV = Σẽᵢ²` | `looSigma2` (Hansen Ch 3; normalised by `n⁻¹` as in (3.46)), `cv_closed_form` |
| (28.6), (28.7) | likelihood BIC and AIC | `bicLik`, `aicLik` |

## §28.3 Bayesian information criterion (pp. 872–873) — `Schwarz`, `Criteria`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 28.1 | Schwarz: `−2 log p(Y) = −2ℓₙ(θ̂) + K log n + O(1)` | normal linear regression with known `σ²` and flat prior (the case Hansen proves, pp. 913–914): exact identity `theorem_28_1_normal`, `O(1)` remainder `theorem_28_1_normal_bounded`, Gaussian integral `schwarz_gauss_integral`; the general Laplace approximation for regular likelihoods is not formalised (no Laplace method in Mathlib) (corrections 15, departure D11) |
| p. 873 | BIC of the normal regression is (28.3) with `K = k + 1` (via (5.6)) | `crit_bic_normal` |
| p. 873 | dropping `n log(2π) + n`; dividing by `n` | remarks; not formalised |
| p. 873 | posterior model probabilities `p₁/(p₁ + p₂)`; Bayes selection | `crit_bayes_post_sum`, `crit_bayes_select` |
| p. 873, fn 1 | negative BIC | remark; not formalised |

## §28.4 Akaike information criterion for regression (pp. 873–875) — `KLIC`, `Criteria`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 873 | `KLIC(g, f) ≥ 0`, `= 0` when `f = g` (Jensen) | `klic_nonneg` (F6 `kl_integral_log_le`), `klic_self` |
| (28.8)–(28.10) | `E[KLIC]`, `T = −2E[∫ g log f̂]` = expected log likelihood of an independent copy | `klicT` (iterated integral over the two samples) |
| (28.11) | normal log density | `normLogLik` |
| p. 874 | `T₀ = n log(2πσ²) + n` | `klic_T0`, `klic_inner` |
| Theorem 28.2, (28.12) | `T = T₀ + K` | `eq_28_12` (corrections, departure D1) |
| Theorem 28.2, (28.13) | `E[−2ℓₙ(β̂)] = T₀ − K` | `eq_28_13` |
| p. 875 | `2 < log n` iff `n ≥ 8` | `crit_two_lt_log_iff`, `crit_bic_penalty_gt`, `crit_exp_two_bounds` |
| Theorem 28.3 | `E[AIC] = T` | `theorem_28_3` |
| p. 875 | AIC = (28.4) in regression | `crit_aic_normal` |

## §28.5 AIC for likelihood (pp. 875–876) — `KLIC`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 28.4 | `E[AIC] = T + O(n^{1/2})` — corrected `O(n^{−1/2})` | `theorem_28_4` (sketch assembled with hypotheses, departure D2), `theorem_28_4_printed_rate_uninformative` (corrections 1) |
| p. 875–876 | caveats (quasi-likelihood, identification failure) | remarks; not formalised |

## §28.6 Mallows criterion (pp. 876–877) — `Mallows`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 876 | linear estimator `m̂ = AY`, `ê = Y − m̂` | setting of `mallowsR`, `mallowsCp` |
| (28.14) | `Cₚ = ê'ê + 2σ̃²tr A` | `mallowsCp` |
| (28.15) | least squares: `Cₚ = nσ̂² + 2Kσ̃²` | `eq_28_15` |
| p. 876 | `R = E Σ(m̂ᵢ − mᵢ)²` | `mallowsR`, `mallows_R`, `mallows_affine_mean` |
| p. 877 | `MSFE − MSFE₀ = R` | `mallows_msfe` |
| Theorem 28.5 | `E[C*ₚ] = R` | `theorem_28_5` |

## §28.7–28.9 Hold-out, cross-validation, K-fold (pp. 877–881) — `CrossValidation`

| Source | Claim | Lean |
| --- | --- | --- |
| §28.7, p. 878 | hold-out `σ̃²_{N,P}` unbiased for `MSFE_N` | `cv_holdout_unbiased` |
| p. 878 | flipped average also unbiased | `cv_flip_unbiased`; "reduced variance" not formalised (no claim beyond the remark) |
| p. 878 | disadvantages of hold-out | remarks; not formalised |
| §28.8, p. 879 | `CV = n⁻¹Σẽᵢ²` unbiased for `MSFE_{n−1}` | `cv_unbiased` (corollary of Hansen Ch 4 `theorem_4_6_loo`) |
| p. 879 | `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ`, `CV = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` | `cv_closed_form` (corollary of Hansen Ch 3 `eq_3_46`, Theorem 3.7) |
| p. 879 | kernel CV, series CV, absolute-loss CV | pointers to Chs 19–20; remarks; not formalised |
| §28.9, p. 880 | K-fold algorithm, `CV = K⁻¹ΣCVₖ`; `K = n` gives leave-one-out | `kfoldCV`, `cv_kfold_singletons` |
| p. 880 | `s(CV)` | `kfoldSE` (definition); `var[CV] ≃ K⁻¹var[CVₖ]` heuristic, not formalised |
| pp. 880–881 | repeated CV, one-standard-error rule | algorithms; not formalised |

## §28.10 Many selection criteria are similar (pp. 881–882) — `Criteria`, `CrossValidation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 881 | Shibata, FPE, GCV; `Shibata = Cₚ/n` with `σ̃² = σ̂²` | definitions in `crit_shibata_fpe_gcv` |
| p. 881 | `n log Shibata ≃ AIC` | `crit_log_shibata` (`2Kn/(n + 2K) ≤ n log(1 + 2K/n) ≤ 2K`) |
| p. 881 | `FPE ≃ Shibata`, `nGCV ≃ Shibata` | `crit_shibata_fpe_gcv` (Shibata ≤ FPE ≤ nGCV), `crit_gcv_sub_shibata` (gap `σ̂²x²(3 − 2x)/(1 − x)²`) |
| p. 882 | `CV ≃ Σêᵢ² + 2Σhᵢᵢêᵢ² = nσ̂² + 2tr((X'X)⁻¹ΣXᵢXᵢ'êᵢ²) ≃ … ≃ Shibata` | `cv_inv_sq_ge`, `cv_ge_shibata`, `cv_leverage_trace`; the WLLN step is not formalised |

## §28.11 Relation with likelihood ratio testing (p. 882) — `Criteria`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 882 | AIC selects `M₁` iff `LR < 2r` | `crit_aic_lr` |
| p. 882 | `F < 2` | `crit_aic_F` |
| p. 882 | one coefficient: `LR > 2` iff `|t| > √2 ≈ 1.41` | `crit_aic_t`, `crit_sqrt_two_bounds` |
| p. 882 | 5% test `LR > 3.84`, `t > 1.96` | numerical; not formalised |
| p. 882 | BIC selects `M₁` iff `LR < r log n` | `crit_bic_lr` |

## §28.12 Consistent selection (pp. 883–885) — `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 883–884 | notions of a true model; nested and intersecting models | narrative; the set `T` of true models is a parameter |
| Definition 28.1 | model selection consistent | `SelectionConsistent` |
| p. 883–884 | `IC = −2ℓₙ(θ̂) + c(n, K)`, AIC/BIC/testing | `theorem_28_6` setting; `ic_bic_conditions` |
| Theorem 28.6 | consistent if `c = o(n)` | `theorem_28_6` (via `ic_beaten_false`, `ic_select_union`; corrections 6, departure D3); instance `theorem_28_6_instance` |
| Definition 28.2 | over-selection | `OverSelects` |
| Theorem 28.7 | over-selects if `c = O(1)` | `theorem_28_7` (corrections 7); instance `theorem_28_7_instance` |
| p. 884–885 | parsimonious models `M⁰` | the set `M₀` of `theorem_28_8` |
| Definition 28.3 | consistent for parsimonious models | `ParsimoniousConsistent` |
| Theorem 28.8, (28.16) | consistent for parsimonious models | `theorem_28_8` (`ic_beaten_overfit`); instance `theorem_28_8_instance` |
| p. 885 | BIC satisfies (28.16) and `c = o(n)` | `ic_bic_conditions` |

## §28.13 Asymptotic selection optimality (pp. 885–887) — `Mallows`, `MallowsOptimality`

| Source | Claim | Lean |
| --- | --- | --- |
| (28.17) | `Rₙ(K) = E[(m̂ − m)'(m̂ − m) | X]` | `mallowsR` with `A = P_K` |
| p. 886 | `K_n^opt`, Mallows-selected `K̂ₙ` | `Kh`, `Ko` of `theorem_28_9` (and `theorem_28_9_of_unif`) |
| (28.18) | `Rₙ(K̂ₙ)/Rₙ^opt →p 1` | conclusion of `theorem_28_9` |
| Assumption 28.1 | i.i.d., homoskedastic, `E|e|^{4r} ≤ B`, `Rₙ^opt → ∞`, nested | hypotheses of `eq_28_36`, `theorem_28_9` (conditional on `X`: independent errors, `E[eᵢeⱼ] = σ²δᵢⱼ`; nesting not needed; departure D4); instance `theorem_28_9_instance` |
| p. 887 | correctly specified at `K₀`: `Rₙ(K) = Rₙ(K₀)` — corrected `σ²K` | `mallows_Rn_correct`, `mallows_Rn_printed_false` (corrections 11) |
| Theorem 28.9 | Li (1987) | `theorem_28_9` (complete), via (28.36) `eq_28_36`; ingredients `li_model_bound` (Markov `li_markov` + Whittle (B.48)–(B.49), F2 `eq_B_48`, `eq_B_49`), `li_sum_tendsto` (`Σ_K Rₙ(K)^{−r} → 0`), `li_Cstar_sub_R`, `li_quad_mean`, `li_R_ge`, `mallows_ratio_bound`; abstract final step `theorem_28_9_of_unif`; `Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`, `mallows_Cstar_sub_R`); instance `theorem_28_9_instance` |
| p. 887 | Andrews (1991c) CV optimality | cited; not formalised |

## §28.14 Focused information criterion (pp. 887–889) — `FIC`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 887 | `mse μ̃ = bias² + var`; focus `F = mse μ̃ − mse μ̂`; FIC | `fic` |
| p. 888 | least-squares FIC | `fic_ls` |
| p. 888 | `F* = n(F + 2 mse μ̂) = n(mse μ̃ + mse μ̂)` | `fic_adjusted_focus` |
| (28.19)–(28.20) | FIC* | `eq_28_19_28_20` |
| p. 888 | `V̂_μ̃ = G'(I − VR(R'VR)⁻¹R')VG` | `ficVarR`, `fic_var_diff`, `fic_var_diff_nonneg` |
| p. 888 | two-model rule (printed impossible inequality) | corrected `fic_two_model_rule`; `fic_printed_rule_impossible`, `fic_printed_ratio_false` (corrections 3) |
| p. 889 | heuristic: `E[B̂] = B + var(μ̂ − μ̃)`, `var μ̂ − var μ̃` | `fic_bias_plugin`, `fic_var_diff` |
| p. 889 | local misspecification motivation | cited (Claeskens–Hjort); not formalised |

## §28.15 Best subset and stepwise regression (pp. 889–890) — `Criteria`, `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 889 | `M = 2^K` subsets; `1024`, `≥ 10⁶`, `> 10¹²` | `crit_card_subsets`, `crit_subset_counts` |
| pp. 889–890 | backward stepwise; step (b) by the smallest `|t|` | algorithm; `exercise_28_3` |
| p. 890 | forward stepwise; step (b) by the largest correlation — false as printed | `exercise_28_4`, `exercise_28_4_cos`, `exercise_28_4_printed_false` (corrections 9) |
| p. 890 | AIC via `stepwise, pr(.32)` — level is `0.157` | `crit_aic_pvalue_bounds`, `crit_aic_pvalue_ne_printed`, `crit_pdf_sqrt_two` (corrections 4) |
| p. 890 | `lars` in R | software; not formalised |

## §28.16–28.18 MSE of selection estimators, inference after selection, illustration (pp. 891–895)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 891 | post-model-selection estimator `θ̂ 1{θ̂'θ̂ > c}` | `pmsEst` |
| Theorem 28.10 | `mse = K + (2λ − K)F_{K+2}(c, λ) − λF_{K+4}(c, λ)` | `theorem_28_10` (standardised `bock_pms_mse`), from `eq_28_38`, `eq_28_39` |
| p. 891 | limiting cases `λ = 0`, `c = 0`, `c → ∞`, `λ → ∞` | not formalised (consequences of Theorem 28.10) |
| Figure 28.1, pp. 891–892 | MSE curves | figure; not formalised |
| §28.17, Figure 28.2 | post-selection coverage (simulation) | simulation; not formalised |
| §28.18, Table 28.1 | empirical illustration | empirical; not formalised |

## §28.19–28.22 Shrinkage, James–Stein, positive part (pp. 895–898) — `WMSE`, `JamesStein`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 895 | `θ̃ = (1 − w)θ̂`, `θ̂ ~ (θ, V)` | `ErrorMoments k P u 1 V` setting |
| (28.21) | bias `−wθ` | `eq_28_21` |
| (28.22) | variance `(1 − w)²V` | `eq_28_22` |
| (28.23) | `wmse = K(1 − w)² + w²λ` | `eq_28_23` |
| Theorem 28.11 | 1. `wmse θ̃ < wmse θ̂` if `0 < w < 2K/(K + λ)`; 2. `w₀ = K/(K + λ)`; 3. min `Kλ/(K + λ)` | `theorem_28_11` (iff in part 1), `wmse_shrink_lt_iff`, `wmse_shrink_min`; `λ = K` gives `K/2`: `wmse_shrink_lam_eq_K` |
| (28.24), (28.25) | `ŵ = K/θ̂'V⁻¹θ̂`; Stein rule | `steinWeight`, `steinRule` |
| Theorem 28.12 | James–Stein: 1. dominance for `0 < c < 2(K − 2)`; 2. minimum at `c = K − 2`, `K − (K − 2)²E[Q_K⁻¹]` | `theorem_28_12_std` (`V = I`), `theorem_28_12` (general `V` by whitening, departure D6), `theorem_28_12_instance`; ingredients `js_stein` (F3 `stein_div`), `js_risk`, `js_map_S` (`X'X ~ χ²_K(λ)`), `js_integrable_invS`, `js_invS_pos` |
| p. 897 | the `K > 2` requirement; `E[Q_K⁻¹]` finite | `js_chisq_inv_mean` (`E[χ²_K⁻¹] = 1/(K − 2)`), `js_nc_inv` |
| p. 897 | "improvements are greatest when `λ` is small" | `js_nc_inv`, `js_lintegral_inv_le` (`E[χ²_K(λ)⁻¹] ≤ E[χ²_K⁻¹]`, from F3 `nc_mono`) |
| p. 897 | feasible `θ̃_JS` with `V̂` | definition; finite-sample/asymptotic justification not formalised |
| §28.21 | interpretation (Cramér–Rao, hard vs soft thresholding) | narrative; not formalised |
| §28.22 | positive-part estimator, `(a)₊`, `(a)₁` forms | `steinRulePlus`; `(a)₁` form `sr_one_sub_min` |
| Theorem 28.13, (28.26) | positive part dominates | `theorem_28_13` (general `V` by whitening; any `c > 0`, Hansen's `c = K − 2`), standardised `pp_std`; ingredients `pp_pointwise`, `ppPsi`, `ppGain`, `pp_integrable_risk`, the sign argument `bock_sign` and F3 `ncm_Ioo_pos`; instance `theorem_28_12_instance` |
| Figure 28.3 | WMSE curves | figure; not formalised |

## §28.23–28.25 Shrinkage towards restrictions, group James–Stein, illustrations (pp. 898–904)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 899 | `θ̂_R = θ̂ − VR(R'VR)⁻¹(R'θ̂ − r)`; positive-part estimator | `mdRestricted`, `jsRestrictPlus` (unadjusted `jsRestrict`) |
| Theorem 28.14 | shrinkage towards `q > 2` restrictions dominates | `theorem_28_14`: `wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` (corrections 17); whitening `sr_whiten`, standardised `sr_theorem_28_14_std`; projected-subvector law `sr_core` (`sr_map_orth`, `sr_marginal`, `sr_marginal_fin`, `sr_map_sub`, `sr_integrable_plus`); instance `theorem_28_12_instance` |
| (28.27), (28.28) | feasible version; `J = n(σ̂²_R − σ̂²)/s²` | (28.28) is `q·F` for the homoskedastic Wald `F`: Hayashi `eq_1_4_9_eq_1_4_11`; not restated |
| §28.24 | group James–Stein | `js_group` (unadjusted blocks; WMSE additivity), departure D7 |
| Theorem 28.15 | group positive-part estimator dominates | `theorem_28_15` (positive-part blocks; unadjusted blocks `js_group`) |
| §28.25, Figures 28.4–28.5 | empirical illustrations | empirical; not formalised |

## §28.26–28.30 Model averaging (pp. 904–912) — `Averaging`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 28.4 | probability simplex (printed `wᵢ ≥ 1`) | `probSimplex`; `avg_printed_simplex_empty` (corrections 5); `avg_simplex_compact`, `avg_vertex_mem` |
| Figure 28.6 | simplex in `ℝ²`, `ℝ³` | figure; not formalised |
| p. 905 | unit simplex representation | remark; not formalised |
| (28.29) | averaging estimator; selection at vertices | `avgEst`, `avg_vertex` |
| p. 906 | equal weights | `avg_equal_weights_mem` |
| p. 906 | the optimal average beats the full model "in any given sample" | not formalised (the claim is about the infeasible optimum; Theorem 28.11 is the two-model case) |
| §28.27, p. 907 | BIC weights | `icWeight` (Hansen Ch 26 `logitProb`), `avg_icWeight_mem` |
| p. 907 | weights via `ΔBIC` identical | `avg_icWeight_shift` |
| p. 907 | selected model gets the largest weight | `avg_icWeight_anti` |
| p. 907 | `ΔBICₘ ≥ 10 ⇒ wₘ ≤ 0.01` | `avg_icWeight_small`, `avg_exp_five_gt` |
| p. 908 | AIC weights, `ΔAIC` form (printed stray `AIC_m`) | `icWeight`, `avg_icWeight_shift` (corrections 14) |
| p. 908 | asymptotic behaviour of SBIC/SAIC weights | no theorem in the book; not formalised |
| §28.28, p. 909 | `P(w)`, `ê(w) = Σwₘêₘ`; `C(w) = w'Ê'Êw + 2σ̃²K'w` | `avg_resid`, `avg_gram`, `avg_mma_quad` |
| (28.30) | Mallows weight vector | `avg_mma_exists` |
| p. 910, Figure 28.7 | quadratic programming; corner solutions | numerical remarks, figure; not formalised |
| p. 910 | two nested models: `ê₁'ê₂ = ê₂'ê₂`; criterion (printed constant `2σ̃²`) | `avg_nested_cross`, `avg_mma_two`, `avg_mma_two_printed_false` (corrections 10) |
| p. 911 | minimiser `(σ̃²(K₂ − K₁)/(ê₁'ê₁ − ê₂'ê₂))₁`, a Stein rule | `avg_mma_two_min` |
| p. 911 | Hansen (2014) WMSE dominance, Hansen (2007) optimality | cited; not formalised |
| §28.29, p. 911 | `ẽ(w) = Ẽw`, `CV(w) = w'Ẽ'Ẽw` | `avg_jma` |
| (28.31) | JMA weights | existence as for (28.30) (`avg_mma_exists` with `s2 = 0`) |
| p. 912 | Hansen–Racine (2012) optimality | cited; not formalised |
| §28.30 | Granger–Ramanathan weights | `avg_gr_exists` |
| §28.31, Table 28.2 | empirical illustration | empirical; not formalised |

## §28.32 Technical proofs (pp. 913–919)

| Source | Claim | Lean |
| --- | --- | --- |
| (28.32) and proof of Theorem 28.1 | normal-regression likelihood, marginal likelihood, multivariate normal integral | `schwarzLik`, `schwarz_gauss_integral`, `theorem_28_1_normal` (corrections 15) |
| proof of Theorem 28.2 | `∫ g log f̂ = −(n/2)log(2πσ²) − n/2 − e'Pe/(2σ²)` | `klic_inner`, `klic_fit_sq`, `eq_28_12`, `eq_28_13` |
| (28.33)–(28.35), proof of Theorem 28.4 | expansion with the cross term | `klic_cross_term` (corrected sign), `klic_cross_term_printed_false`, `theorem_28_4` (corrections 2) |
| proof of Theorem 28.5 | `R = m'(I − A)'(I − A)m + σ²tr(A'A)`; `E[C*ₚ] = R` | `mallows_R`, `theorem_28_5` |
| proof of Theorem 28.6 | `α > 0` step | false: `theorem_28_6_proof_step_false`; `α = 0`: `ic_beaten_false` |
| proof of Theorem 28.7 | `B = limsup(c(n, K₁) − c(n, K₂))` | corrected in `theorem_28_7`; `theorem_28_7_proof_printed_false` |
| proof of Theorem 28.8 | `LR = O_p(1)` argument | `ic_beaten_overfit` |
| proof of Theorem 28.9 | `Rₙ(K)`, `C*ₙ(K)`, Boole + Whittle bounds, (28.36), final step | `mallows_Rn`, `mallows_Cstar_sub_R`, `li_Cstar_sub_R`, `li_model_bound`, `li_sum_tendsto`, `eq_28_36`, `theorem_28_9`; `M_K = I_K − P_K` slip (corrections 12) |
| (28.37) | noncentral density as a Poisson mixture | `ncDens`, `poisW`, `chiDens`, `nc_summable`; it is the density of F3's `ncChiSq`: `eq_28_37` (F3 `ncm_density`, `ncm_eq_mix`; `bock_chiDens_eq`) |
| Theorem 28.16 | `f_K(x, λ) = (K/x)f_{K+2} + (λ/x)f_{K+4}` | `theorem_28_16` (with `nc_chiDens_succ`, `nc_chiDens_le`) |
| Theorem 28.17, (28.38)–(28.39) | Bock's identities | `eq_28_38` (bounded measurable `h`; measure form `bock_measure`, tools `bockMeas`, `bock_integral`, `bock_integrable_iff`, `bock_lintegral`, `bock_isFinite`, `bock_integrable_coord`, `bock_coord_exp`, `bock_exp`, `bock_mgf_succ`, `bock_integrable_bdd`), sign form `bock_sign`, `eq_28_39` (corrections 16); proved by moment generating functions instead of Hansen's series (departure D10) |
| (28.40)–(28.41) | `E[Zg(Z²)] = μE[g(Q₃)]` | `eq_28_40` (the case `K = 1` of `eq_28_38`); the change of variables (28.41) is not needed |
| p. 919 | `eˣ − e⁻ˣ = √πxΣ(x²/2)ⁱ/(i!Γ(i + 3/2))` — corrected `(x²/4)ⁱ` | `theorem_28_17_series`, `nc_legendre`, `nc_series_term`; `theorem_28_17_series_printed_false`, `theorem_28_17_series_printed_false_at` (corrections 8) |
| proof of Theorem 28.10 | from (28.38)–(28.39) | `bock_pms_mse` |

## §28.33 Exercises (pp. 920–921) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 28.1 | (28.1)–(28.2) | `exercise_28_1` |
| Exercise 28.2 | Mallows for WLS | `exercise_28_2` |
| Exercise 28.3 | backward stepwise AIC = smallest `|t|` | `exercise_28_3` (`exRow`; departure D9) |
| Exercise 28.4 | forward stepwise AIC = largest `|corr(x, ê)|` | false as printed: `exercise_28_4_printed_false`; corrected `exercise_28_4`, `exercise_28_4_cos` (corrections 9) |
| Exercise 28.5 | interpretation of reported estimates | interpretive; no analytic claim (the distortion is §28.17's simulation) |
| Exercise 28.6 | Theorem 28.11 with (28.21)–(28.23) | `exercise_28_6`, `theorem_28_11` |
| Exercise 28.7 | `λ̂ = θ̂'V⁻¹θ̂ − K` unbiased | `exercise_28_7` |
| Exercise 28.8 | Theorem 28.14 for the unadjusted estimator, `V = I`, `r = 0`; `wmse = K − (q − 2)²J_q(λ_R)` | `exercise_28_8` (module `Restrictions`; the `J_q` notation is undefined in the book, read `E[Q_q⁻¹]`, `Q_q ~ χ²_q(λ_R)`), via the projected-subvector law `sr_core` |
| Exercise 28.9 | (a) optimal two-estimator weights; (b) `M` estimators; (c) interpretation | `exercise_28_9_a`, `exercise_28_9`, `exercise_28_9_mse`; (c) interpretive |
| Exercise 28.10 | (a) Mallows averaging criterion in fitted values; (b) no penalty ⇒ largest model | `exercise_28_10_a`, `exercise_28_10_b` |
| Exercise 28.11 | JMA criterion | `exercise_28_11` |
| Exercise 28.12 | empirical | empirical; not formalised |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
