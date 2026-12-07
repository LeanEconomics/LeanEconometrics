# Source map: Hansen Chapter 8

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 8,
Restricted Estimation, pp. 196–220, with Exercises 8.1–8.22. Lean names are relative to
`Hansen.RestrictedEstimation`; modules are in `HANRestrictedEstimation/`. Departures and printed
errors are in [corrections](corrections.md).

Reused from dependencies (proposal decision 4: proved once, cited here). Hayashi Chapter 1
(`Hayashi.FiniteSampleOLS`, `HAYFiniteSampleOLS`): `rlsCoef`, `rlsLambda`, `rls_foc`,
`rls_foc_unique`, `rls_min`, `rls_eq_of_min`, `rls_W_det_ne_zero`, `rls_eq_substitution`,
`review_1_4_3`, `ssr`, `olsCoef`, `olsResid`, `sampleMean`, `eq_1_2_1`, `eq_1_2_2`, `eq_1_2_14`,
`alg_dot_mulVec`, `alg_gram_posDef_iff`, `ErrorMoments`, `meanVec`, `varMat`, `crossCov`,
`moments_*_affine`, `moments_ols_affine`, `moments_A_At`, `moments_quadForm`, `moments_gaussian`,
`normal_cov_psd`. F1 (`Econometrics.MatrixAlgebra`): `projMat`, `annMat`, `idem_*`,
`idem_rank_eq_trace`, `theorem_A_4_1`, `theorem_A_6_3`, `loewner_isHermitian_iff`,
`loewner_rank_eq_card_iff_injective`, `loewner_sandwich`. F3
(`Econometrics.SamplingDistributions`): `gq_affine`, `gq_quadForm_scaled`,
`gq_linear_quad_indep_scaled`, `gq_indepFun_mulVec`, `gq_standardise`, `tf_hasLaw_studentT`,
`chiSq`, `studentT`. F4 (`Econometrics.Asymptotics`): `PlimMat`, `mulVecE`, `theorem_6_6`,
`theorem_6_6_pair`, `cmt_plimMat_comp`, `cmt_plimMat_comp₂`, `cmt_plimMat_mul`,
`cmt_plimMat_inv`, `cmt_continuousAt_matrix_inv`, `lemma_2_4_c_gaussian`, `eq_2_1_7`,
`slutsky_isop_mulVecE`, `slutsky_isop_finset_sum`, `stochorder_isop_add`,
`stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`, `slutsky_tendstoInDistribution_id_of_hasLaw`,
`lambdaMin`, `hclt_lambdaMin_pos`, `hclt_lambdaMin_le`, `hclt_norm_sq_eq_dotProduct`. F6
(`Econometrics.ExtremumEstimators`): `eq_7_4_15` (Lagrange conditions), `eq_7_3_5`, `mvJac`,
`mv_dist_le`, `mv_consistent` (row-wise mean value theorem), `trin_isop_mulVecE`,
`trin_det_mul_transpose`, `an_plimMat_const`. Hansen Chapter 7 (`Hansen.AsymptoticLeastSquares`):
`Assumption71`, `Assumption72`, `projCoef`, `theorem_7_1`, `theorem_7_3`, `theorem_7_6`,
`normal_avar_posSemidef`, `vHC0`, `func_measurable_vHC0`, `jd_example_qinv`, `jd_example_vbeta`,
`insth*`, `insth_assumption74`; through it Hayashi Chapter 2's `olsB`, `sxx`, `sigmaXX`, `avar`,
`setup_measurable_*`.

## §§8.1–8.3 Constrained least squares (pp. 196–199) — `CLS`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.1), p. 196 | `R'β = c`, `R` `k × q` of rank `q` | hypotheses `hR : R.rank = Fintype.card q`, `Rᵀ *ᵥ β = c`; `Assumption81` |
| (8.2), p. 196 | exclusion selector `R = [0; I]` | `exclR`, `cls_exclR_mulVec`, `cls_exclR_injective` |
| p. 197 | sum, equality and offsetting restrictions | `sumR` (Exercise 8.3), `ratioR` (Exercise 8.22) |
| (8.3), p. 197 | `β̃_cls = argmin_{R'β=c} SSE(β)` (unique) | `clsCoef`, `eq_8_3` (Hayashi `rls_min`, `rls_eq_of_min`) |
| (8.4), p. 197 | `SSE(β) = Y'Y − 2Y'Xβ + β'X'Xβ` | `eq_8_4` (Hayashi `eq_1_2_2`) |
| (8.5)–(8.7), p. 197 | Lagrangian and first-order conditions | `eq_8_6_8_7` (Hayashi `rls_foc`, `rls_foc_unique`) |
| p. 197 | `λ̃_cls = [R'(X'X)⁻¹R]⁻¹(R'β̂ − c)`; `R'(X'X)⁻¹R > 0` | `clsLambda`, `cls_lambda_eq`; `cls_posDef` (Hayashi `review_1_4_3`); `λ` is `q × 1` (corrections 3) |
| (8.8), p. 198 | closed form | `eq_8_8` |
| (8.9), p. 198 | the `Q̂_XX` form | `eq_8_9` (`cls_weight_smul`) |
| Figure 8.1, p. 198 | contour plot | not formalised (figure, simulated data) |
| p. 198 | Stata `cnsreg` | not formalised (software) |
| (8.10)–(8.13), p. 199 | exclusion: CLS is the short regression `(β̃₁, 0)` | `eq_8_13` (by substitution, Hayashi `rls_eq_substitution`; corrections 12) |
| p. 199 | reparametrised least squares | `cls_substitution` |

## §8.4 Finite sample properties (pp. 199–202) — `FiniteSample`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.14)–(8.15) | linear regression model | fixed `X`, error with `ErrorMoments` (corrections 11) |
| Theorem 8.1.1–8.1.5 | linear representations; `I − P + XAX'` symmetric idempotent, trace `n − k + q` | `theorem_8_1` (`clsA`, `clsM`, `clsL`) |
| Theorem 8.2 | `E[β̃_cls | X] = β` | `theorem_8_2` |
| Theorem 8.3 | `var[β̃_cls | X] = ((X'X)⁻¹ − A)σ²` | `theorem_8_3` (`clsV0`, `cls_clsL_mul_transpose`) |
| p. 200 | `V̂⁰_β̃` | `clsV0 X R * clsS2` in `theorem_8_4`, `clsT` |
| (8.16) | `s²_cls` | `clsS2` |
| p. 201 | standard errors `s(β̃ⱼ)` | in `clsT` (printed `β̂ⱼ`, corrections 4) |
| (8.17) | `(n − k + q)s²_cls = e'(I − P + XAX')e` | `eq_8_17` |
| Theorem 8.4 | `E[s²_cls] = σ²`, `E[V̂⁰] = V⁰` | `theorem_8_4` |
| p. 201 | `β̃_cls ~ N(β, V⁰)`, `ẽ` normal, uncorrelated hence independent, `s²_cls ~ σ²χ²/(n − k + q)`, `T ~ t` | `theorem_8_5` (`cls_clsL_mul_clsM`, `cls_rank_clsM`) |
| Theorem 8.5 | the three exact laws | `theorem_8_5` (`t` law under `[V⁰]ⱼⱼ > 0`, corrections 5; `cls_vzero_excluded`) |
| p. 202 | `cov(β̂ − β̃, β̃ | X) = 0`, `cov(β̂, β̃ | X) = var(β̃ | X)` | `eq_8_18` |
| p. 202 | "uncorrelated and hence independent" | under normality `cls_indep_diff` (corrections 6) |
| (8.18) | Hausman equality, `var(β̂) − var(β̃) = Aσ² ≥ 0` | `eq_8_18` |

## §8.5 Minimum distance (pp. 202–203) — `MinimumDistance`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.19) | `J(β) = n(β̂ − β)'Ŵ(β̂ − β)` | `mdJ` |
| (8.20) | `J⁰` with `Ŵ = Q̂_XX` | `mdJ` with `(card n)⁻¹ • X'X` |
| (8.21) | `SSE(β) = nσ̂² + J⁰(β)` | `eq_8_21` |
| p. 203 | `β̃_md = β̃_cls` when `Ŵ = Q̂_XX` | `exercise_8_10` |
| (8.22)–(8.23) | Lagrange solution; `β̃_md` minimises `J` on `R'β = c` | `mdLambda`, `mdCoef`, `eq_8_22`, `eq_8_23` (`md_decomp`, `md_constraint`) |

## §8.6 Asymptotic distribution (pp. 203–205) — `Asymptotics`, `MinimumDistance`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 8.1 | `R'β = c`, rank `q` | `Assumption81`; instance `inst_asymptotic` |
| Assumption 8.2 | `Ŵ →p W > 0` | `Assumption82` (plus measurability, corrections 13); instances `inst_assumption82_const`, `asy_assumption82_sxx`, `asy_assumption82_emd` |
| Theorem 8.6 | `β̃_md →p β` | `theorem_8_6` (general `md_consistent`) |
| Theorem 8.7, (8.24) | `√n(β̃_md − β) →d N(0, V_β(W))` | `theorem_8_7` (general `md_asymptotic`), `mdV`, `eq_8_24`, `md_sub`, `mdP` |
| Theorem 8.8 | CLS: `V_cls` | `theorem_8_8` |

## §8.7 Variance estimation (p. 205)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 205 | `Ω̃` with `n − k + q`, `Ṽ_β`, `Ṽ_cls` consistent plug-ins | `sec_8_7_consistent` (consistency of `V_β(W)` at `(Ṽ_β, Q̂_XX)` given `Ṽ_β →p V_β`); the df adjustment is a definition (not formalised separately) |
| p. 205 | `s(h'β̃) = (n⁻¹h'Ṽ_clsh)^{1/2}`; `h` outside the range of `R` | definition; not formalised separately |

## §8.8 Efficient minimum distance (pp. 205–206) — `Asymptotics`, `MinimumDistance`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.25) | `β̃_emd = β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)` | `eq_8_25` |
| Theorem 8.9, (8.26) | `√n(β̃_emd − β) →d N(0, V_β,emd)` | `theorem_8_9` (with `V_β > 0`, corrections 14), `emdV`, `exercise_8_14` |
| (8.27) | `V_β,emd ≤ V_β` | `eq_8_27`, in `theorem_8_9` |
| (8.28) | `V_β,emd ≤ V_β(W)` | `eq_8_28` (`md_diff_eq`), in `theorem_8_9`; reparametrised form = F1 `loewner_sandwich` (`md_sandwich`) |
| p. 206 | homoskedastic: CLS efficient (`W = (V⁰_β)⁻¹`) | `md_emd_le` with `exercise_8_14` (`V_β(V_β⁻¹) = V_β,emd`); discussion not formalised |

## §8.9 Exclusion restriction revisited (pp. 206–208) — `MinimumDistance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 206 | `avar[β̂₁]` (cites "Theorem 7.25") | Hansen Ch 7 `theorem_7_3`, `eq_7_14` (corrections 2) |
| (8.29) | `avar[β̃₁] = Q₁₁⁻¹Ω₁₁Q₁₁⁻¹` | general form not formalised (corrections 17); in the example `eq_8_32_8_34` |
| (8.30) | `β̄₁ = β̂₁ − V̂₁₂V̂₂₂⁻¹β̂₂` | `eq_8_30` |
| (8.31) | `avar[β̄₁] = V₁₁ − V₁₂V₂₂⁻¹V₂₁` | `eq_8_31` |
| p. 207 | homoskedastic ranking `Q₁₁⁻¹σ² ≤ Q₁₁·₂⁻¹σ²` | not formalised separately (F1 `loewner_inv_antitone`) |
| (8.32)–(8.34), `Q₁₁·₂ = 3/4` | `2/3`, `1`, `5/8` | `eq_8_32_8_34` (corrections 9) |

## §§8.10–8.12 (pp. 208–212)

| Source | Claim | Lean |
| --- | --- | --- |
| (8.35) | `Ṽ_β,emd` consistent | `eq_8_35` |
| (8.36) | standard error | definition; not formalised separately |
| §8.11, p. 208 | `√n(β̂ − β̃_emd) = V̂R(R'V̂R)⁻¹√n(R'β̂ − c) →d N(0, V_βR(R'V_βR)⁻¹R'V_β)` | `eq_8_37`, `eq_8_37_alg` |
| (8.37) | `avar[β̂ − β̃_emd] = avar[β̂] − avar[β̃_emd]` | `eq_8_37`, `eq_8_37_alg` |
| §8.12, Table 8.1 | Mankiw–Romer–Weil estimates | not formalised (empirical) |
| pp. 210–212 | Stata, R, MATLAB code | not formalised (software) |

## §8.13 Misspecification (pp. 213–214) — `Asymptotics`, `MinimumDistance`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.38) | `β̃_md →p β*_md = β − W⁻¹R(R'W⁻¹R)⁻¹(c* − c)` | `eq_8_38` |
| p. 213 | `β*_md` is the constrained minimiser of `(β − β₀)'W(β − β₀)` | `eq_8_38_argmin` |
| p. 213 | `β*_cls = argmin_{R'β=c} E(Y − X'β)²` | `eq_8_38_argmin` with `W = Q_XX` (population SSE is `E e² + (β − β₀)'Q_XX(β − β₀)`; the expectation step is not restated) |
| (8.39)–(8.40) | `√n(β̃_md − β*ₙ) →d N(0, V_β(W))` | `eq_8_40` (`md_sub_pseudo`) |
| (8.41)–(8.42) | local misspecification `R'βₙ = c + n^{−1/2}δ`; `√n(β̂ − βₙ) →d N(0, V_β)` | hypotheses `hloc`, `hclt` of `eq_8_43` ((8.42) is taken as the input; its derivation for the triangular array `Y = X'βₙ + e` is not formalised, corrections 16) |
| (8.43) | `√n(β̃_md − βₙ) →d N(δ*, V_β(W))` | false sign: corrected `eq_8_43` (`N(−δ*, V_β(W))`, `asy_local_decomp`), `eq_8_43_printed_false` (corrections 10) |

## §8.14 Nonlinear constraints (pp. 215–216) — `Nonlinear`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.44)–(8.47) | `r(β) = 0`; constrained CLS, MD; Lagrangians | hypothesis `hmin` of `theorem_8_10` (MD; CLS is `Ŵ = Q̂_XX` by (8.21)) |
| p. 215 | numerical constrained optimisation | not formalised (algorithms) |
| Assumption 8.3 | `r(β) = 0`, `C¹`, rank `q` | `Assumption83` (corrections 15); instance `inst_theorem_8_10` |
| Theorem 8.10 | `√n(β̃ − β) →d N(0, V_β(W))`; minimised at `W = V_β⁻¹` | `theorem_8_10`, `theorem_8_10_ols`; the minimisation is `eq_8_28` |
| (8.48) | `R̂ = ∂r(β̃_emd)'/∂β`, `V̂*_β` | definitions; not formalised separately |

## §8.15 Inequality restrictions (pp. 216–217) — `Nonlinear`, `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.49)–(8.51) | inequality-constrained CLS/MD | definitions (hypotheses of `sec_8_15_boundary`; consistency over any constraint set: `nl_consistent`) |
| p. 216 | single `β₁ ≥ 0`: `β̃ = β̂` if `β̂₁ ≥ 0`, else impose `β₁ = 0` | `sec_8_15_boundary` |
| p. 216 | quadratic programming | not formalised (algorithms) |
| p. 216 | interior vs boundary dichotomy | not formalised (informal remark); the boundary case below |
| p. 217 | `√nβ̃ →d max[Z, 0]` | `sec_8_15_half_normal` |

## §8.16 Technical proofs (pp. 217–218) — `MinimumDistance`, `Nonlinear`

| Source | Claim | Lean |
| --- | --- | --- |
| Proof of (8.28) | `C'V*_βC`, `C'V_β(W)C` blocks with `R'_⊥V_βR = 0` | `sec_8_16_blocks` (corrected `(2,2)` block); printed block false `sec_8_16_printed_false` (corrections 1); conclusion `eq_8_28` |
| Proof of Theorem 8.10 | consistency (assumed in the book) | proved: `nl_consistent` |
| (8.52)–(8.53) | row-wise mean value expansion, `R*'(β̃ − β) = 0` | in `theorem_8_10` (F6 `eq_7_3_5`, `mvJac`; `r(β) = 0` is Assumption 8.3.1, corrections 8) |
| (8.54) | first-order condition and `β̃ − β = (I − Ŵ⁻¹R̂(R*'Ŵ⁻¹R̂)⁻¹R*')(β̂ − β)` | in `theorem_8_10` (F6 `eq_7_4_15`, `nl_fderiv_quad`) |
| p. 218 | the limit via Theorems 7.3, 7.6 | in `theorem_8_10` (`nl_plim_det`, `nl_prob_eq_zero`, `nl_prob_not_mem_ball`) |

## §8.17 Exercises (pp. 218–220) — `Exercises` and as listed

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 8.1 | exclusion: CLS = OLS on `X₁` | `exercise_8_1`, `eq_8_13` |
| Exercise 8.2 | `β₁ = c`: OLS of `Y − X₁'c` on `X₂` | `exercise_8_2` |
| Exercise 8.3 | `β₁ = −β₂`: OLS on `X₁ − X₂` | `exercise_8_3` |
| Exercise 8.4 | (a) `α̃_cls = Ȳ`; (b) `α̃_emd = α̂ − V̂_αβV̂_ββ⁻¹β̂` | `exercise_8_4_a`, `exercise_8_4_b` |
| Exercise 8.5 | `R'β̃_cls = c` | `exercise_8_5` |
| Exercise 8.6 | Theorem 8.1 | `theorem_8_1` |
| Exercise 8.7 | Theorem 8.2 | `theorem_8_2` |
| Exercise 8.8 | Theorem 8.3 | `theorem_8_3` |
| Exercise 8.9 | Theorem 8.4 | `theorem_8_4` |
| Exercise 8.10 | (8.22), (8.23), MD with `Q̂_XX` is CLS | `eq_8_22`, `eq_8_23`, `exercise_8_10` |
| Exercise 8.11 | Theorem 8.6 | `theorem_8_6` |
| Exercise 8.12 | Theorem 8.7 | `theorem_8_7` |
| Exercise 8.13 | Theorem 8.8 | `theorem_8_8` |
| Exercise 8.14 | (8.26) is `V_β(V_β⁻¹)` | `exercise_8_14` |
| Exercise 8.15 | (8.27) | `eq_8_27` |
| Exercise 8.16 | (8.29), (8.30), (8.31) | `eq_8_30`, `eq_8_31`; (8.29) in the example only (corrections 17) |
| Exercise 8.17 | (8.32)–(8.34) | `eq_8_32_8_34` |
| Exercise 8.18 | (a) `β̃ = (V̂₁⁻¹ + V̂₂⁻¹)⁻¹(V̂₁⁻¹β̂₁ + V̂₂⁻¹β̂₂)`; (b) limit `N(0, (V₁⁻¹ + V₂⁻¹)⁻¹)`; (c) different `n₁`, `n₂` | `exercise_8_18_a`; `exercise_8_18_b` (given joint asymptotic normality of the stacked estimator); the joint step from the independence of the two samples: `exercise_8_18_b_indep` (independent estimators, F4 `indjoint_stack_gaussian`) and `exercise_8_18_b_ols` (OLS on two independent samples under Assumption 7.2 with `β₁ = β₂`; independence `indsamp_indepFun_olsB`), module `IndependentSamples`; (c) not formalised (open question) |
| Exercise 8.19 | cps09mar | not formalised (empirical) |
| Exercise 8.20 | (a) interpretation; (b) `ĝ(x)`; (c) asymptotic law; (d) interval; (e) concavity; (f) monotonicity on `[x_L, x_U]` | (a) not formalised (discussion); `exercise_8_20_b`, `exercise_8_20_c`; (d) Hansen Ch 7 `theorem_7_12` (procedure); `exercise_8_20_e`, `exercise_8_20_f` |
| Exercise 8.21 | (a) ordering of `σ̂², σ̃², σ̄²`; (b) law of `T_n`; (c) homoskedastic case | `exercise_8_21_a`; (b), (c) not formalised |
| Exercise 8.22 | (a) CLS under `β₁/β₂ = 2`; (b) asymptotic law of `β̃₁` | `exercise_8_22_a`, `exercise_8_22_ratio_no_min` (corrections 7); `exercise_8_22_b` |

## Non-vacuity

| Bundle | Instance |
| --- | --- |
| Theorems 8.1–8.5 (fixed `X`, Gaussian error, `R` of rank `q`, `[V⁰]ⱼⱼ > 0`) | `inst_gaussian_model`, `inst_gaussian_vzero` |
| `Assumption81`, `Assumption82`, Assumption 7.2 with `V_β > 0` | `inst_asymptotic` |
| `Assumption83` and all hypotheses of Theorem 8.10 | `inst_theorem_8_10` |

## Supporting declarations

`cls_W_eq`, `cls_det_ne_zero`, `cls_inv_smul`, `cls_gram_mul_det`, `cls_fromRows_mulVec`, `colMat`,
`cls_ols_colMat`, `exclR₁`, `cls_inv_gram_transpose`, `cls_clsA_transpose`, `cls_clsA_gram`,
`cls_clsA_gram_inv`, `cls_affine`, `cls_card_le`, `md_inv_transpose`, `md_lam_transpose`,
`md_RWR_posDef`, `md_RWiR_posDef`, `md_emdV_transpose`, `md_emdV_R`, `md_exclR_RVR`,
`md_exclR_VR`, `exclR2`, `diffR`, `md_inv_add_inv`, `mdE`, `asy_mulVecE_smul`, `asy_mdE_sub`,
`asy_mdE_sqrt`, `asy_continuousAt_mul`, `asy_continuousAt_mdM`, `asy_continuousAt_mdP`,
`asy_measurable_mdP`, `asy_plim_mulVecE_const`, `asy_continuousAt_emdV`, `nl_quad_dev`, `instX`,
`inst_gram`, `inst_gram_inv`, `inst_gram_det`, `inst_exclR2_rank`, `instDr`.

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
