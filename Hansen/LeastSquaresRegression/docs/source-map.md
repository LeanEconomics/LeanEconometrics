# Source map: Hansen Chapter 4

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 4,
Least Squares Regression, pp. 98–137, with Exercises 4.1–4.26. Lean names are relative to
`Hansen.LeastSquaresRegression`; modules are in `HANLeastSquaresRegression/`. Departures and
printed errors are in [corrections](corrections.md).

Conditioning on `X` follows Hayashi's Chapter 1 (corrections, item 9): a fixed regressor matrix
of full column rank and a random error with `E[e] = 0`, `var[e] = D`. Reused from dependencies:
Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS`, `HAYFiniteSampleOLS`): `olsCoef`, `olsResid`,
`olsS2`, `leverage`, `rsq`, `tss`, `oneCol`, `glsCoef`, `meanVec`, `varMat`, `crossCov`,
`ErrorMoments`, `moments_ols_affine`, `moments_meanVec_affine`, `moments_crossCov_affine`,
`moments_varMat_affine`, `moments_varMat_add`, `moments_gm_matrix`, `moments_gaussian`,
`cr_varMat_posSemidef`, `prop_1_1_a`, `prop_1_1_b`, `prop_1_2`, `prop_1_7_a`–`prop_1_7_c`,
`review_1_6_4`, `gls_AVAt`, `gls_det_ne_zero`, `eq_1_6_5`, `eq_1_2_1`, `eq_1_2_6`, `eq_1_2_12`,
`eq_1_2_20`, `eq_1_2_21`, `alg_resid_eq_ann_err`, `alg_gram_posDef_iff`, `alg_mulVec_eq_zero`;
F1 (`Econometrics.MatrixAlgebra`): `projMat`, `annMat`, `idem_annMat_transpose`,
`idem_annMat_idempotent`, `idem_trace_annMat`; Hansen Chapter 3 (`Hansen.LeastSquaresAlgebra`):
`Assumption31`, `sigmaHat2`, `eq_3_28`, `looCoef`, `looResid`, `looSigma2`, `theorem_3_7`,
`eq_3_45`, `lev_loo_rank_iff`, `lev_single_dummy`, `res_projMat_oneCol`, `exercise_3_2`,
`exercise_3_19`. "Corollary of X" means Hansen's form is stated here with the proof X.

## §§4.1–4.4 Random sampling, the sample mean, the regression model (pp. 98–100) — `Sampling`

| Source | Claim | Lean |
| --- | --- | --- |
| §4.1 | introduction | narrative; not formalised |
| Assumption 4.1, p. 98 | `(Yᵢ, Xᵢ)` i.i.d. | `Assumption41`; instance `smp_assumption41_instance` (product measure) |
| p. 98 | clustered dependence (pointer to §4.21) | see §4.21 |
| §4.3, p. 99 | intercept model; `E[Ȳ] = μ` | `smp_sample_mean` |
| Definition 4.1, p. 99 | unbiased estimator | `IsUnbiasedEst` |
| §4.3, p. 99 | `var[Ȳ] = σ²/n` | `smp_sample_mean` (pairwise independence suffices; corrections, item 14) |
| Assumption 4.2, p. 100 | linear regression model | moments: Chapter 2 `Assumption21`; conditional moments in fixed-`X` form, `E[e] = 0`, `var[e] = D` (corrections, item 9) |
| Assumption 4.3, p. 100 | homoskedasticity | Hayashi `ErrorMoments` with `V = I` (instance Hayashi `moments_gaussian`) |

## §§4.5–4.7 Expectation, variance, unconditional moments (pp. 100–104) — `Moments`, `Sampling`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.4), p. 100 | `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β` | `eq_4_4` (module `RandomSample`; from F3's `cei_condExp_sample`; corrections, item 9) |
| p. 101 | `E[β̂ | X] = β` (summation and matrix derivations) | `theorem_4_1` |
| (4.5) | `E[Y | X] = Xβ`, `E[e | X] = 0` | the fixed-`X` hypotheses (corrections, item 9) |
| (4.6), p. 101 | `β̂ = β + (X'X)⁻¹X'e` | `eq_4_6` (Hayashi `moments_ols_affine`) |
| Theorem 4.1, p. 102 | `E[β̂ | X] = β` | `theorem_4_1` (corollary of Hayashi `prop_1_1_a`) |
| p. 102 | `var[Z]`, `var[Z | X]` definitions | Hayashi `varMat` |
| (4.8), p. 102 | `D = diag(σᵢ²)` under independence | derivation `eq_4_8` (`E[eᵢeⱼ | X] = σᵢ²` if `i = j`, else `0`, with `σᵢ² = E[eᵢ² | Xᵢ]`; the off-diagonal step `E[eᵢ | Xᵢ]E[eⱼ | Xⱼ]` is F3's `cei_condExp_mul_sample`); the fixed-design results take it as the hypothesis `varMat P e = diagonal s` (corrections, item 9) |
| (4.9), p. 103 | `var[A'Y | X] = A'DA` | `eq_4_9` |
| p. 103 | `X'DX = Σ XᵢXᵢ'σᵢ²` | `mom_XDX_sum` |
| Theorem 4.2, (4.10) | `V_β̂ = (X'X)⁻¹X'DX(X'X)⁻¹`; homoskedastic `σ²(X'X)⁻¹` | `theorem_4_2`, `theorem_4_2_sum`, `theorem_4_2_homo` (Hayashi `prop_1_1_b`) |
| p. 102 | `X'X` full rank with probability one | hypothesis `(Xᵀ * X).det ≠ 0` |
| §4.7, p. 103 | dummy regressor: `P[ΣDᵢ = 0] = (1 − p)ⁿ > 0`, no finite moments | `smp_dummy_undefined`; instance `smp_dummy_instance` (`smpBernoulli`) |
| Theorem 4.3, p. 104 | Kinal (1980) | deferred (proposal decision 6) |
| p. 104 | `E[β̂] = β`, `var[β̂] = E[(X'X)⁻¹X'DX(X'X)⁻¹]` (given Theorem 4.3) | not formalised (rests on Theorem 4.3; the law of total variance is Chapter 2 `theorem_2_8`) |

## §§4.8–4.9 Gauss–Markov, GLS (pp. 104–108) — `GaussMarkov`, `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.11)–(4.13) | homoskedastic model | `ErrorMoments … σ2 1` for `Y − Xβ₀` |
| Theorem 4.4, p. 105 | `var[β̃ | X] ≥ σ²(X'X)⁻¹` for unbiased `β̃` | `theorem_4_4` (class `IsUnbiasedLR`; corrections, items 1, 10) |
| p. 105 | linear estimators: unbiased for all `β` iff `A'X = I` | `gm_linear_isUnbiasedLR`; Hayashi `moments_unbiased_CX` |
| (4.14), p. 105 | `A'A ≥ (X'X)⁻¹`, `A'A − (X'X)⁻¹ = C'C` | `eq_4_14` (Hayashi `moments_gm_matrix`) |
| pp. 106–107, Figure 4.1 | sketch with bounded support; auxiliary density (4.15), score (4.16) | the sketch is the proof of §4.24 (`theorem_4_5`); figure not formalised |
| (4.17)–(4.19) | `E[e | X] = 0`, `var[e | X] = Σσ²` | `ErrorMoments … σ2 V` |
| (4.20)–(4.21), p. 107 | OLS mean and variance under (4.19) | `eq_4_20_4_21` |
| Theorem 4.5, p. 108 | `var[β̃ | X] ≥ σ²(X'Σ⁻¹X)⁻¹` | `theorem_4_5` |
| (4.22), p. 108 | GLS = OLS on `Σ^{−1/2}`-transformed data | `eq_4_22` (Hayashi `eq_1_6_5`, any `C` with `C'C = Σ⁻¹`) |
| (4.23)–(4.24) | `E[β̃_gls | X] = β`, `var = σ²(X'Σ⁻¹X)⁻¹` | `eq_4_23_4_24` (Hayashi `prop_1_7_a`, `prop_1_7_b`) |
| p. 108 | GLS attains the bound; efficient among unbiased estimators | `gm_gls_isUnbiasedLR`, `gm_gls_attains`, `gm_theorem_4_5_instance` |
| p. 108 | `Σ = D`: `β̃_gls = (Σσᵢ⁻²XᵢXᵢ')⁻¹(Σσᵢ⁻²XᵢYᵢ)` | `mom_gls_diag` |
| p. 108 | feasible GLS | not formalised (remark) |

## §§4.10–4.12 Residuals, error variance, MSFE (pp. 108–112) — `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.25), p. 108 | `E[ê | X] = 0`, `var[ê | X] = MDM` | `eq_4_25` |
| (4.26)–(4.27), p. 109 | `var[ê | X] = Mσ²`, `var[êᵢ | X] = (1 − hᵢᵢ)σ²` | `eq_4_26_4_27` (`Mᵢᵢ = 1 − hᵢᵢ`: `mom_annMat_diag`) |
| p. 109 | prediction errors `ẽ = M*Me`: mean `0`, variance `M*MDMM*`, homoskedastic `M*MM*σ²`, `var[ẽᵢ] = (1 − hᵢᵢ)⁻¹σ²` | `mom_loo_moments`, `mom_loo_var_homo` |
| (4.28)–(4.29), p. 109 | standardized residuals; `var[ēᵢ | X] = σ²` | `stdResid`, `eq_4_29` |
| (4.30), p. 110 | `E[σ̂² | X] = n⁻¹tr(MD) = n⁻¹Σ(1 − hᵢᵢ)σᵢ²` | `eq_4_30`, `eq_4_30_diag` |
| p. 110 | homoskedastic: `σ²(n − k)/n` | `mom_sigmaHat2_homo` |
| (4.31) | `s²` unbiased | `eq_4_31` (Hayashi `prop_1_2`) |
| (4.32), p. 111 | `σ̄²` unbiased | `sigmaBar2`, `eq_4_32` |
| (4.33)–(4.34), Theorem 4.6, p. 112 | `MSFEₙ = σ² + E[Xₙ₊₁'V_β̂Xₙ₊₁]` | `theorem_4_6` (corrections, item 11) |
| Theorem 4.6, p. 112 | `E[σ̃²] = MSFEₙ₋₁` | `theorem_4_6_loo`, `mom_loo_msfe` (corrections, item 11) |

## §§4.13–4.16 Covariance estimation, standard errors, sparse dummies (pp. 112–119) — `CovarianceEstimation`, `MeasuresOfFit`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.35), p. 112 | `V̂⁰ = (X'X)⁻¹s²` unbiased under homoskedasticity | `covHom`, `eq_4_35` |
| p. 113 | bias under heteroskedasticity | `cov_hom_mean` |
| p. 113 | ratio `ΣXᵢ⁴/(σ²ΣXᵢ²) ≃ κ`; `κ ≥ 1`; `κ = 3` (normal), `30` (CPS) | `cov_ratio_k1`, `cov_kurtosis_ge_one`; the approximation and numbers not formalised (corrections, item 12) |
| p. 113 | `D̃ = diag(eᵢ²)`, `V̂^ideal` unbiased | `covIdeal`, `cov_ideal_unbiased` |
| (4.36)–(4.39), p. 114 | HC0–HC3, and their `ē`, `ẽ` forms | `covHC0`–`covHC3`, `covSandwich`, `eq_4_38_4_39` |
| (4.40), p. 114 | `V̂^HC0 < V̂^HC2 < V̂^HC3` | corrected `eq_4_40` (`≤`); `eq_4_40_printed_false` (corrections, item 2) |
| p. 115 | HC0 biased towards zero under homoskedasticity | `cov_hc0_bias` (strict) |
| (4.41), p. 115 | HC2 unbiased under homoskedasticity | `eq_4_41` |
| p. 115 | HC3 conservative for any `X` | `cov_hc3_conservative` |
| p. 116 | which estimator to use; White box | not formalised (advice, biography) |
| Definition 4.2, p. 116 | standard error | `stdErr` |
| (4.42), p. 116 | `s(β̂ⱼ) = s√[(X'X)⁻¹]ⱼⱼ` | `eq_4_42` |
| Table 4.1, (4.43)–(4.44), p. 117 | CPS standard errors | not formalised (empirical) |
| (4.45), p. 118 | sparse dummy regression | `sparseX`, `sparse_gram` |
| pp. 118–119 | `V_β̂₁ = σ²n/(n − 1)`, `êᵢ = 0`, `Σ XᵢXᵢ'êᵢ²`, `V̂^HC1`, `E[V̂^HC1_β̂₁] = V_β̂₁/(n − 1)`, `V̂^HC1_θ̂ = 0`, `hᵢᵢ = 1` | `sparse_dummy` |
| p. 119 | HC2/HC3 not computable when `hᵢᵢ = 1` | Chapter 3 `lev_loo_rank_iff`, `theorem_3_7_printed_false` |

## §§4.17–4.20 Computation, fit, empirical example, multicollinearity (pp. 119–124) — `MeasuresOfFit`

| Source | Claim | Lean |
| --- | --- | --- |
| §4.17 | Stata, R, MATLAB code | not formalised (software) |
| p. 121 | `R² = 1 − σ̂²/σ̂²_Y`; `ρ²` | Hayashi `rsq`; Chapter 3 `res_rsq_two_forms`; `ρ²` a definition, not formalised |
| p. 121 | `R̄² = 1 − s²/σ̃²_Y` (first form) | `rbarSq`, `fit_rbarSq` |
| p. 121 | second printed form of `R̄²` | `rbarSqPrinted`; false: `fit_rbarSq_printed_false`, `fit_rbarSq_printed_instance` (corrections, item 3) |
| p. 121 | `R̃² = 1 − σ̃²/σ̂²_Y`; can be negative | `rtildeSq`, `fit_rtildeSq_intercept` |
| p. 121 | `R²` increases with added regressors | Chapter 3 `exercise_3_16` |
| p. 121 | model selection remarks; Theil box | not formalised (discussion, biography) |
| §4.19, Table 4.2 | empirical example | not formalised (empirical) |
| §4.20, p. 123 | strict multicollinearity | Chapter 3 `lev_collinear_iff` |
| §4.20, p. 123 | `var[β̂ | X] = σ²/(n(1 − ρ²))[1 −ρ; −ρ 1]`; variance → ∞ as `ρ → 1` | `eq_4_20_var`, `eq_4_20_tendsto` |
| pp. 123–124 | Goldberger quotation and box | not formalised (quotation, biography) |

## §4.21 Clustered sampling (pp. 124–130) — `Clustering`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.46)–(4.47) | DDK2011 regressions | not formalised (empirical) |
| (4.48)–(4.49), p. 125 | cluster notation; `β̂ = (ΣX_g'X_g)⁻¹(ΣX_g'Y_g)` | `clRows`, `clVec`, `eq_4_49` |
| Assumption 4.4, p. 125 | independence across clusters | block-diagonal `D` (`Dᵢⱼ = 0` across clusters) in fixed-`X` form (corrections, item 9) |
| (4.50), Theorem 4.7, p. 126 | `E[β̂ | X] = β` | `theorem_4_7` |
| (4.51), p. 126 | `var[ΣX_g'e_g | X] = ΣX_g'Σ_gX_g = Ω_n` | `eq_4_51` |
| (4.52), p. 127 | `V_β̂ = (X'X)⁻¹Ω_n(X'X)⁻¹` | `eq_4_52` |
| (4.53), p. 127 | Moulton factor `1 + ρ(N − 1)` | `eq_4_53`; "appropriately a multiple `ρN`" (corrections, item 6) |
| p. 127 | `Ω̃_n = ΣX_g'e_ge_g'X_g` unbiased | `cl_omegaTilde_unbiased` |
| (4.54), p. 127 | three forms of `Ω̂_n` | `eq_4_54` |
| (4.55)–(4.56), p. 127 | `V̂_β̂ = a_n(X'X)⁻¹Ω̂_n(X'X)⁻¹`, `a_n`; `G = n` gives `n/(n − k)` | `clusterAdj`, `cl_adj_singletons` |
| (4.57)–(4.58), pp. 127–128 | `ẽ_g = (I − X_g(X'X)⁻¹X_g')⁻¹ê_g`, `β̂₍₋g₎ = β̂ − (X'X)⁻¹X_g'ẽ_g` | `clLooCoef`, `clLooResid`, `eq_4_57_4_58` |
| (4.59), p. 128 | CR3 estimator; conservative | not formalised (corrections, item 17) |
| (4.60), code, pp. 128–130 | DDK2011 standard errors; programs | not formalised (empirical, software) |

## §§4.22–4.24 Cluster inference, level of clustering, proofs (pp. 130–134) — `GaussMarkov`

| Source | Claim | Lean |
| --- | --- | --- |
| §§4.22–4.23 | practical advice | not formalised (discussion); `G = 111` vs `121` (corrections, item 7) |
| §4.24, p. 132 | `ψ_c`, `|ψ_c(y)| ≤ 2c` | false: `gm_printed_psi_unbounded`; repaired truncation `gmTrunc`, `gm_trunc_props` (corrections, item 1) |
| p. 132 | `Σ_c → Σ` as `c → ∞` | `gm_trunc_tendsto` |
| p. 133, (4.61) | `0 < f_β < 2f`; `f_β` a density with mean `Xβ` and finite variance | false as printed: `gm_printed_bound_false`; repaired: `gm_tilt_identity` |
| p. 133 | score `S = X'Σ_c⁻¹ψ_c`, information `I_c` | `gm_submodel_bound` |
| (4.62), p. 133 | `I_c ≤ X'Σ_c⁻¹X` | `gm_submodel_bound` (the step `Σ_c − var[trunc_c] ≥ 0`) |
| p. 134 | Cramér–Rao, `var[β̃] ≥ I_c⁻¹ ≥ (X'Σ_c⁻¹X)⁻¹`, limit | `gm_cr_bound` (covariance inequality, Hayashi `cramer_rao_cov` is the case `K = var[S]`), `theorem_4_5` |

## Exercises (pp. 134–137) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 4.1 | `μ̂ₘ` unbiased; `var = (μ₂ₘ − μₘ²)/n` needs `E[Y²ᵐ] < ∞` | `exercise_4_1`; (d) the plug-in estimator is a definition, not formalised |
| Exercise 4.2 | `E[(Ȳ − μ)³] = μ₃/n²`; zero iff `μ₃ = 0` | `exercise_4_2` (with `ex_third_moment`) |
| Exercise 4.3 | explanation | not formalised (no claim) |
| Exercise 4.4 | `ΣXᵢ²êᵢ = 0`? False | `exercise_4_4` |
| Exercise 4.5 | (4.20)–(4.21) | `exercise_4_5` |
| Exercise 4.6 | Theorem 4.5 for linear estimators | `exercise_4_6` (Hayashi `prop_1_7_c`) |
| Exercise 4.7 | (a)–(b) (4.23)–(4.24); (c) `ẽ = M₁e`; (d) `M₁'Σ⁻¹M₁`; (e) `E[σ̃²] = σ²`; (f) reasonable | `exercise_4_7_ab`, `exercise_4_7_cd`, `exercise_4_7_e`; (f) answered by (e) |
| Exercise 4.8 | WLS discussion | not formalised (discussion; WLS = GLS, Hayashi `gls_wls`) |
| Exercise 4.9 | (4.32) | `exercise_4_9` |
| Exercise 4.10 | (4.40) | corrected `exercise_4_10`; `eq_4_40_printed_false` |
| Exercise 4.11 | (4.41) | `exercise_4_11` |
| Exercise 4.12 | `E[(Ȳ − μ)³] = μ₃/n²` | `exercise_4_2` |
| Exercise 4.13 | `E[(β̂ − β)³ | X] = ΣXᵢ³μ₃ᵢ/(ΣXᵢ²)³` | `exercise_4_13` |
| Exercise 4.14 | `E[β̂² | X] = β² + V`; bias correction; unbiased with HC2 | `exercise_4_14` |
| Exercise 4.15 | orthonormal regressors: (a) `V = n⁻²X'DX`; (b) correlated in general; (c) homoskedasticity suffices | `exercise_4_15_ac`, `exercise_4_15_b` |
| Exercise 4.16 | measurement error in `Y` | `exercise_4_16` |
| Exercise 4.17 | `E[u | X] = 0`, `E[Y² | X] = γ + θX + E[u² | X]`, identification | `exercise_4_17` (at fixed `X = x`; corrections, item 15) |
| Exercise 4.18 | `E[s² | X] = σ² + β₂'X₂'M₁X₂β₂/(n − k₁)` | `exercise_4_18` |
| Exercise 4.19 | `V̂* = C⁻¹V̂C⁻¹'` | `exercise_4_19` |
| Exercise 4.20 | `cov(β̂, β̃ | X) = (X'Σ⁻¹X)⁻¹`; `var(β̂ − β̃ | X)` | `exercise_4_20` (corrections, item 4) |
| Exercise 4.21 | GLS-residual `R²` is smaller | `exercise_4_21`, `ex_tss_le` (corrections, item 5) |
| Exercise 4.22 | i.i.d. does not imply homoskedasticity | `exercise_4_22` (`ex422Law`, `ex422_integral`) |
| Exercise 4.23 | ridge `E[β̂ | X] = (X'X + λI)⁻¹X'Xβ`, biased unless `β = 0` | `exercise_4_23` |
| Exercises 4.24–4.26 | empirical | not formalised (empirical) |

Deferred under proposal decision 6: Kinal's Theorem 4.3 (p. 104).
