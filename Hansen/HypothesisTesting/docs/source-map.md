# Source map: Hansen Chapter 9

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 9,
Hypothesis Testing, pp. 221–256, with Exercises 9.1–9.29. Lean names are relative to
`Hansen.HypothesisTesting`; modules are in `HANHypothesisTesting/`. Departures and printed errors
are in [corrections](corrections.md).

Reused from dependencies (proposal decision 4: proved once, cited here). Hansen Chapter 7
(`Hansen.AsymptoticLeastSquares`): `Assumption72`, `Assumption73`, `projCoef`, `vTheta`,
`seTheta`, `tStat`, `ciTheta`, `waldTheta`, `theorem_7_3`, `theorem_7_5`, `theorem_7_8`,
`theorem_7_9`, `theorem_7_10`, `theorem_7_11`, `theorem_7_13`, `theorem_7_14`, `eq_7_34`,
`inf_continuousAt_abs_cdf`, `inf_ci_coverage_alpha`, `inf_wald_eq_tsq`, `inf_div_sqrt_eq`,
`inf_homo_posDef`, `inf_measurable_tStat`, `inf_measurable_vTheta`, `func_linear_assumption73`,
`normal_avar_posSemidef`, `exercise_7_8`, `exb_scalar_clt`, `setup_holder_four`, the instances
`insth_assumption74`, `insto_homoskedastic`, `insto_projCoef`. Hansen Chapter 8
(`Hansen.RestrictedEstimation`): `mdJ`, `mdCoef`, `clsCoef`, `diffR`, `Assumption81`, `eq_8_3`,
`eq_8_8`, `eq_8_21`, `eq_8_37_alg`, `cls_det_ne_zero`, `md_RWR_posDef`, `asy_measurable_mdM`,
`nl_plim_det`, `nl_prob_eq_zero`. Hansen Chapter 5 / Hayashi Chapter 1 (through
`HANNormalRegression`): `logLik`, `eq_1_5_13a`, `ssr`, `olsCoef`, `olsResid`, `eq_1_2_1`,
`eq_1_2_3`. Hayashi Chapter 2 (`Hayashi.LargeSampleTheory`): `olsB`, `sxx`, `avar`, `olsErr`,
`olsS2L`, `Assumption27`, `setup_b_sub_beta`, `setup_plim_sxx`, `test_inner_gaussian`,
`test_wald_core` (through Ch 7), `exb_sxx_transpose`, `homo_integral_sq`,
`setup_tendstoInDistribution_congr`, the instance `instP`/`instX`. F1
(`Econometrics.MatrixAlgebra`): `IsGenInverse`, `mp_quadForm_invariant`, `mp_hausman_reflexive`,
`mp_hausman_quadForm`, `mp_hausman_printed_false`, `loewner_isHermitian_iff`. F3
(`Econometrics.SamplingDistributions`): `chiSq`, `ncChiSq`, `ncShift`, `normCDF`, `normPDF`,
`ncdf_*`, `quantile`, `quantile_pit`, `quantile_two_sided`, `quantile_upper_tail`,
`cdf_quantile_eq`, `quantile_cdf_continuous`, `quantile_measureReal_Iio`, `cv_chiSq_quantile`,
`cv_chiSq_continuous`, `chisq_singleton`, `chisq_sq_gaussian`, `gq_affine`,
`nc_quadForm_multivariateGaussian`, `nc_isProbabilityMeasure`, `nc_power_mono`, `nc_zero`. F4
(`Econometrics.Asymptotics`): `cdf_tendstoInDistribution_iff`, `theorem_6_6`, `theorem_6_6_pair`,
`theorem_6_8`, `delta_method_real`, `lemma_2_2_c`, `lemma_2_4_a`, `slutsky_quadForm`,
`slutsky_tendstoInDistribution_id_of_hasLaw`, `cmt_plimMat_mul`, `cmt_plimMat_inv`,
`stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`,
`modes_tendstoInMeasure_euclidean_iff`, `modes_tendstoInMeasure_of_tendsto_const`, `PlimMat`,
`mulVecE`.

## §§9.1–9.3 Hypotheses, acceptance and rejection, Type I error (pp. 221–224) — `Basic`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.1), p. 221 | point hypothesis `θ = θ₀`, `B₀ = {β ∈ B : r(β) = θ₀}` | `nullSet` |
| Definition 9.1, p. 221 | null hypothesis | `nullSet` |
| Definition 9.2, p. 221 | alternative hypothesis | `altSet`, `basic_null_alt` (`H₁ = {r(β) ≠ θ₀}`, disjoint, exhaustive) |
| Figure 9.1, p. 222 | regions | not formalised (figure) |
| p. 223 | test statistic, acceptance/rejection regions, decision rule | `rejProb` |
| (9.2)–(9.3), p. 223 | `T = |T(θ₀)|`, `T(θ) = (θ̂ − θ)/s(θ̂)` | Hansen Ch 7 `tStat` |
| (9.4), p. 223 | size `P[T > c | H₀]` | `rejProb` |
| p. 223 | uniform size | `uniformSize`, `basic_le_uniformSize` |
| (9.5), p. 223 | `T →d ξ`, asymptotic null distribution `G` | hypothesis of `basic_asymptotic_size` |
| p. 224 | asymptotically pivotal; `G(u) = P[|Z| ≤ u] = 2Φ(u) − 1` | Hansen Ch 7 `eq_7_34` |
| p. 224 | asymptotic size `lim P[T > c] = 1 − G(c)` | `basic_asymptotic_size` |
| p. 224 | size of the absolute t-test `2(1 − Φ(c))` | `basic_abs_normal_tail` |
| p. 224 | `c` = `1 − α` quantile; `2(1 − Φ(1.96)) = 0.05` | `basic_two_sided_cv` (exact quantile; the printed value is rounded, corrections 11) |
| p. 224 | MATLAB `norminv` | not formalised (software) |

## §9.4 t tests (pp. 224–225) — `TTests`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 9.1, p. 224 | `T(θ₀) →d N(0, 1)`, `P[|T| > c] → α` | corrected (Assumption 7.4) `theorem_9_1`, `theorem_9_1_alpha`; printed version false `theorem_9_1_printed_false` (corrections 1) |
| p. 224 | student-t critical values are larger | not formalised (remark; the exact t test is Hansen Ch 5 `theorem_5_12`) |
| pp. 224–225 | one-sided tests, `α = 1 − Φ(c)`, `c = 1.645` | `ttest_one_sided`, `basic_one_sided_cv` (1.645 is a rounded quantile) |
| p. 225 | one- versus two-sided critical values | not formalised (discussion) |

## §9.5 Type II error and power (p. 225) — `Basic`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 225 | power `π(θ) = P[T > c | H₁]` = 1 − P[Type II error] | `rejProb`, `basic_power_eq` |
| Table 9.1 | decisions | not formalised (table of definitions) |
| p. 225 | increasing `c` lowers size and power | `basic_rejProb_antitone` |
| p. 225 | the test "reject if `U < α`" has size and power `α` | `basic_randomized_test` (`basic_uniform_Iio`) |

## §§9.6, 9.8 Statistical significance; t-ratios and the abuse of testing (pp. 226–229)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 226–229 | practice and interpretation; wage-regression numbers | not formalised (discussion, empirical) |

## §9.7 P-values (pp. 227–228) — `Basic`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 227 | `p = 1 − G(T)`, decreasing in `T` | `pValue`, `basic_pValue_antitone` |
| p. 227 | reject if `T > c` iff `p < α` | `basic_reject_iff_pValue` |
| p. 227 | `p →d U[0, 1]` (and exact uniformity for a continuous null law) | `basic_pValue_tendsto_uniform`, `basic_pValue_uniform` (`basic_one_sub_uniform`, `basic_uniform_isProbabilityMeasure`; continuity suffices, corrections departure 4) |
| p. 227 | marginal significance | `basic_reject_iff_pValue` (`p < α` for every level `α` at which the test rejects) |
| p. 228 | the seven-step summary | the results above |
| pp. 227–228 | empirical p-values, asterisks | not formalised (empirical, discussion) |

## §9.9 Wald tests (pp. 229–231) — `TTests`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.6), p. 229 | `W = (θ̂ − θ₀)'V̂_θ̂⁻¹(θ̂ − θ₀)` | Hansen Ch 7 `waldTheta` |
| p. 230 | `W = n(θ̂ − θ₀)'V̂_θ⁻¹(θ̂ − θ₀)`; linear form | `ttest_wald_scaled`, `ttest_wald_linear` (`ttest_inv_smul`) |
| p. 230 | `W = T²` for `q = 1` | Hansen Ch 7 `inf_wald_eq_tsq` |
| p. 230 | critical value `α = 1 − G_q(c)` | `ttest_chiSq_cv`, `ttest_chiSq_tail` |
| Theorem 9.2, p. 230 | `W →d χ²_q`, `P[W > c] → α` | `theorem_9_2` |
| p. 230 | 3.84, 5.99, 7.82; `p = 0.19` for `W = 11.2`, `q = 8` | not formalised (rounded numerical quantiles) |
| p. 230 | `F = W/q` | definition (division); `theorem_9_6` for the homoskedastic case |
| pp. 230–231 | Stata; wage-regression statistics | not formalised (software, empirical) |

## §9.10 Homoskedastic Wald tests (pp. 231–232) — `TTests`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.7), p. 231 | `W⁰ = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/s²` | `eq_9_7` (from the `Q̂_XX`/`s²` form); data form `waldHom` |
| p. 231 | `W⁰ = T²` for `q = 1` | Hansen Ch 7 `inf_wald_eq_tsq` (any `V̂`) |
| Theorem 9.3, p. 232 | `W⁰ →d χ²_q`, size `α` | `theorem_9_3` |

## §9.11 Criterion-based tests (p. 232) — `Criterion`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 232 | `J = min_{B₀} J − min_B J = J(β̃) − J(β̂) ≥ 0` | `crit_J_nonneg` |

## §9.12 Minimum distance tests (pp. 232–233) — `Criterion`, `CriterionTests`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.8)–(9.9) | `J(β)`, `J(β̂) = 0`, `J = J(β̃_md)` | Hansen Ch 8 `mdJ`; `eq_9_9` |
| (9.10) | `J*` with `Ŵ = V̂_β⁻¹` | `mdJ` at `mdCoef b V̂⁻¹ R c` |
| p. 233 | `β̂ − β̃_emd = V̂R(R'V̂R)⁻¹(R'β̂ − θ₀)`; `J* = W` | Hansen Ch 8 `eq_8_37_alg`; `crit_jStar_eq_wald` (general weight: `crit_mdJ_eq`, `crit_quad_core`) |
| Theorem 9.4, p. 233 | `J* →d χ²_q` | linear hypotheses: `theorem_9_4` (instance `crit_instance_9_4`); nonlinear hypotheses not formalised (corrections departure 1) |
| p. 233 | proof via (8.54) | not formalised for nonlinear hypotheses (departure 1) |

## §9.13 Minimum distance tests under homoskedasticity (pp. 233–234) — `Criterion`, `CriterionTests`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 233 | `J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)/s²` | `jZeroFn`, `jZero` |
| (9.11), p. 234 | `SSE(β) = nσ̂² + s²J⁰(β)`; `β̃_cls = argmin J⁰ = argmin SSE` | `crit_ssr_decomp`, `eq_9_11` |
| p. 234 | `J⁰ = W⁰` for linear hypotheses | `crit_jZero_eq_waldHom` |
| Theorem 9.5, p. 234 | `J⁰ →d χ²_q` | linear hypotheses: `theorem_9_5` (instance `crit_instance_9_5`); nonlinear not formalised (departure 1) |

## §9.14 F tests (pp. 234–235) — `Criterion`, `CriterionTests`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.12)–(9.13), p. 234 | `F = ((σ̃² − σ̂²)/q)/(σ̂²/(n − k)) = (SSE(β̃) − SSE(β̂))/(qs²)` | `fStat`, `critS2`, `eq_9_12_13` |
| p. 234 | `F = J⁰/q` | `crit_fStat_eq_jZero` |
| p. 234 | `SSE(β̃_cls) − SSE(β̂) = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)` | `crit_ssr_diff` (`crit_cls_eq_md`, `crit_mdJ_smul`) |
| Theorem 9.6, p. 235 | `F = W⁰/q`; `F →d χ²_q/q` | `theorem_9_6` (algebra), `theorem_9_6_asymptotic` (corrections 12, departure 5) |
| p. 235 | `F_{q,n−k}` versus `χ²_q/q`; rule of thumb; software; the regression F statistic | not formalised (discussion, software) |

## §9.15 Hausman tests (pp. 235–236) — `Criterion`, `CriterionTests`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 235 | `√n(β̂ − β̃_emd) →d N(0, V_βR(R'V_βR)⁻¹R'V_β)` | Hansen Ch 8 `eq_8_37` |
| p. 235 | `H` with the Moore–Penrose inverse | `crit_hausman_eq_wald` (every generalised inverse, incl. F1 `pinv`) |
| p. 236 | `(V̂R(R'V̂R)⁻¹R'V̂)⁻ = R(R'V̂R)⁻¹R'` | false for Moore–Penrose: F1 `mp_hausman_printed_false`; reflexive g-inverse F1 `mp_hausman_reflexive`; the statistic is right (`crit_hausman_range`, `crit_hausman_eq_wald`, F1 `mp_hausman_quadForm`) (corrections 2) |
| p. 236 | `H = W` for linear restrictions | `crit_hausman_eq_wald` |
| Theorem 9.7, p. 236 | `H →d χ²_q` | linear hypotheses: `theorem_9_7`; nonlinear not formalised (departure 1) |

## §9.16 Score tests (pp. 236–237) — `Score`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 236 | score statistic `S` | `scoreStat` (`sigmaTilde2`) |
| p. 236 | normal log-likelihood | Hayashi `logLik` (Hansen (5.2), Ch 5 `eq_5_2`) |
| p. 237 | constrained MLE is CLS | `score_cls_mle` |
| p. 237 | derivative `X'ẽ/σ̃²`, Hessian `−X'X/σ̃²` | `score_gradient`, `score_hessian` |
| p. 237 | `X'ẽ = X'X(β̂ − β̃) = R[R'(X'X)⁻¹R]⁻¹(R'β̂ − c)` | `score_Xte` |
| p. 237 | `S = (R'β̂ − c)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − c)/σ̃²` | `score_eq` |
| p. 237 | `S = n(σ̃² − σ̂²)/σ̃² = n(1 − σ̂²/σ̃²) = n(1 − 1/(1 + qF/(n − k)))` | `score_eq_F` |
| p. 237 | `S` and `F` give the same test | `score_strictMono` |
| p. 237 | Wald statistic with restricted residuals | definition; not formalised separately |

## §9.17 Problems with tests of nonlinear hypotheses (pp. 238–241) — `Nonlinear`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 238 | `W = n(β̂ − 1)²/σ̂²` | `waldS` with `s = 1` |
| p. 238 | `H₀ ⇔ H₀(s)` for every positive integer `s` | false for even `s`: `nonlin_equiv_printed_false`; odd `s`: `nonlin_pow_eq_one_odd`; even: `nonlin_pow_eq_one_even` (corrections 3) |
| p. 238 | `W_s = n(β̂ˢ − 1)²/(σ̂²s²β̂^{2s−2})` | `nonlin_wald_s`, `waldS` |
| p. 238, Figure 9.2 | `W_s` varies with `s`; significant for some `s` in each case | `nonlin_fig_9_2` (`β̂ = 0.8`); false for `β̂ = 1.6`: `nonlin_fig_9_2_printed_false` (`nonlin_pow_sub_one_le`) (corrections 4) |
| p. 238 | `W_s →d χ²₁` for every `s` | Theorem 9.2 (`theorem_9_2`) with `r(β) = βˢ`, `R = sβ^{s−1} ≠ 0` at `β = 1`; not restated |
| Table 9.2 | Monte Carlo rejection rates | not formalised (simulation) |
| (9.14), pp. 239–240 | Gregory–Veall `T₁`, `T₂` | `gvT1`, `gvT2`, `nonlin_gregory_veall` |
| Table 9.3 | Monte Carlo rejection rates | not formalised (simulation) |
| p. 241 | `J = W` with `s = 1`; `J = |T₂|` | odd `s`: `nonlin_md_odd`; even: `nonlin_md_even`; `J = T₂²`: `nonlin_md_eq_T2_sq`; `|T₂|` false: `nonlin_md_abs_printed_false` (corrections 5) |

## §9.18 Monte Carlo simulation (pp. 241–243)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 241–243 | the method, (9.15), `s(p̂) = √(p(1 − p)/B)`, the replication example | not formalised (simulation methodology); the standard-error arithmetic of Exercises 9.15 and 9.23 is `exercise_9_15`, `exercise_9_23` |

## §9.19 Confidence intervals by test inversion (pp. 243–244) — `Inversion`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.16), p. 243 | `Ĉ = [θ̂ ± 1.96·s(θ̂)] = {θ : |T(θ)| ≤ 1.96}` | Hansen Ch 7 `inf_mem_ci_iff` (any `c`) |
| p. 243 | coverage of `{θ : T(θ) ≤ c}` = `1 −` Type I error | `inv_coverage`, `inv_coverage_tendsto` |
| p. 244 | "Table 8.2" | Table 9.3 (corrections 8) |
| p. 244 | `θ = β₁/β₂` iff `θβ₂ = β₁`; the linear-form t-statistic | `inv_ratio_linear` |
| p. 244 | wage example intervals | not formalised (empirical) |

## §9.20 Multiple tests and Bonferroni corrections (pp. 244–245) — `Inversion`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 244 | `{min pⱼ < α} = ⋃ {pⱼ < α}` | `bonf_min_lt_iff` |
| p. 245 | Boole's inequality | `bonf_le_sum` (Mathlib `measureReal_iUnion_fintype_le`; index slip, corrections 11) |
| p. 245 | `P[min pⱼ < α] ≤ Σ P[pⱼ < α] → kα` | `bonf_asymptotic` |
| p. 245 | `P[min pⱼ < α/k] → ≤ α` | `bonf_corrected` |
| p. 244 | `lim P[pⱼ < α] = α` | `bonf_uniform_lt` (from `p →d U[0, 1]`; `inv_tendsto_lt`) |
| p. 245 | `0.04 × 2 = 0.08`, `0.01 × 2 = 0.02` | `bonf_examples` |

## §9.21 Power and test consistency (pp. 245–246) — `Power`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 245 | `T = T(θ) + √nθ/σ`, `P[T > c] = 1 − Φ(c − √nθ/σ)` | `power_z_test`, `zPower` |
| p. 245 | monotone in `θ`, `n`, `σ`, `c` | `power_z_mono` |
| p. 245 | power `→ 1` as `n → ∞` | `power_z_consistent`, `power_z_consistentAgainst` |
| Definition 9.3, p. 245 | consistency against fixed alternatives | `ConsistentAgainst` |
| p. 245 | `T →p ∞` suffices | `power_consistent_of_atTop` |
| Definition 9.4, p. 246 | `T →p ±∞` | `TendstoInProbAtTop`, `TendstoInProbAtBot` |
| p. 246 | `T = (θ̂ − θ)/s(θ̂) + √n(θ − θ₀)/√V̂_θ`; `→p ±∞` | `power_sqrt_abs_atTop`, `power_sqrt_atTop`, `power_sqrt_atBot` |
| Theorem 9.8, p. 246 | `|T| →p ∞`; consistency | `theorem_9_8` |
| p. 246 | `W →p ∞` | `power_mul_atTop` |
| Theorem 9.9, p. 246 | `W →p ∞`; consistency | `theorem_9_9` |

## §9.22 Asymptotic local power (pp. 246–249) — `LocalPower`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.17), p. 246 | local alternatives `θₙ = θ₀ + n^{−1/2}h` | `yLocal` with `√n(βₙ − β) → b`; `lp_local_h` (departure 3); `lp_yLocal_err`, `lp_olsB_shift`, `lp_measurable_yLocal` |
| p. 247 | `√n(θ̂ − θ₀) →d N(h, V_θ)` | `lp_clt`, `lp_plim_olsB`, `lp_delta`, `lp_plim_vTheta` |
| (9.18), p. 247 | `T →d Z + δ`, `δ = h/√V_θ` | `theorem_9_10` (`lp_div_sqrt`) |
| p. 247 | `π(δ) = 1 − Φ(c − δ) = Φ(δ − c)` | `lp_power_formulas`, `lp_cdf_shift` |
| p. 247, Figure 9.3(a) | `π(0) = α`, increasing in `δ`; ranking by `α`; figure label | `lp_half_power`; figure not formalised (label slip, corrections 7) |
| p. 248 | `δ ≈ (θₙ − θ₀)/s(θ̂)`; 26%, 9%; 1.65, 2.33; 1.41² = 2 | `lp_half_power` (50% power exactly at `δ = c`); the numbers are rounded quantiles, not formalised |
| p. 249 | `|T| →d |Z + δ|`, two-sided power `Φ(δ − c) + Φ(−δ − c)`, increasing in `|δ|` | `theorem_9_10`, `lp_power_formulas`, `lp_two_sided_mono` |
| Theorem 9.10, p. 249 | the theorem (with `θ₀` for `r₀`) | `theorem_9_10` (corrections 6); instance `lp_instance` |

## §9.23 Asymptotic local power, vector case (pp. 249–250) — `LocalPower`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.19), p. 249 | vector local alternatives | `yLocal`, `lp_local_h` |
| p. 249 | `√n(θ̂ − θ₀) →d Z_h ~ N(h, V_θ)` | `lp_delta` (with F3 `gq_affine` inside `theorem_9_11`) |
| (9.20), p. 249 | `W →d Z_h'V_θ⁻¹Z_h ~ χ²_q(λ)`, `λ = h'V_θ⁻¹h` (Theorem 5.3.6) | `theorem_9_11` (F3 `nc_quadForm_multivariateGaussian`, `lp_inner_mulVecE`) |
| p. 250 | `P[W > c] → P[χ²_q(λ) > c] = π(λ)` | `theorem_9_11` (with `lp_ncChiSq_singleton`, new here) |
| Theorem 9.11, p. 250 | the theorem | `theorem_9_11`; instance `lp_instance` |
| p. 250, Figure 9.3(b) | `π(λ)` increasing in `λ`, `π(0) = α` | F3 `nc_power_mono`, `nc_zero` |
| p. 250 | `λ = 3.85, 4.96, 5.77`; 28%, 50% | not formalised (numerical) |

## §9.24 Exercises (pp. 250–256) — `Exercises`, `TwoSamples`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 9.1 | `R̄²` rises iff `|T_{k+1}| > 1` | `exercise_9_1` (`adjR2`, `ex_adjR2_iff`) |
| Exercise 9.2 | two independent samples: asymptotic law of `β̂₂ − β̂₁`, Wald test | module `TwoSamples`: (a) `exercise_9_2_a` (independent estimators; F4 `indjoint_sub_gaussian`), `exercise_9_2_a_ols` (OLS under Assumption 7.2 for each sample; independence HAN8 `indsamp_indepFun_olsB`); (b) `twoSampleWald`; (c) `exercise_9_2_c`, `exercise_9_2_c_ols` (`W →d χ²_k` under `H₀ : β₁ = β₂`) |
| Exercise 9.3 | (a) size of "reject if `|T| < c₁` or `|T| > c₂`" is `α`; (b) is it good? | (a) `exercise_9_3` (`ex_two_tail`); (b) not formalised (discussion) |
| Exercise 9.4 | (a) the same for `W` with `χ²_q`; (b) | (a) `exercise_9_4`; (b) not formalised (discussion) |
| Exercise 9.5 | test of `β₁ = β₂`: `R = [I, −I]'` | `exercise_9_5` (`ex_rank_of_det`), then `theorem_9_2` |
| Exercise 9.6 | multiple testing with 20 regressors | not formalised (discussion; Bonferroni is `bonf_corrected`) |
| Exercise 9.7 | `θ = 40β₁ + 1600β₂` | `exercise_9_7`, then `theorem_9_1` |
| Exercise 9.8 | `γ₂ = β₂` | `exercise_9_8` (`ex_ols_reparam`) |
| Exercise 9.9 | mixed results across datasets | not formalised (discussion) |
| Exercise 9.10 | (a) t for `σ² = 1`; (b) `√n(σ̂ − σ) →d N(0, V/(4σ²))`; (c) t for `σ = 1`; (d) same null, different tests | (b) `exercise_9_10_b`, `ex_var_sqrt`; (a), (c), (d) `exercise_9_10_d` (the statistics and a disagreement) |
| Exercise 9.11 | experience and its square: joint test | not formalised separately (a two-restriction selector with Theorem 9.2, as `exercise_9_17`) |
| Exercises 9.12–9.13 | interpretation of p-values and power | not formalised (discussion; consistency is `theorem_9_8`, `theorem_9_9`) |
| Exercise 9.14 | (a) interval; (b) reject if `θ₀ ∉ Ĉ` has size `α` | `exercise_9_14` (with Hansen Ch 7 `ciTheta`) |
| Exercise 9.15 | Monte Carlo standard errors, `B = 100, 1000` | `exercise_9_15` |
| Exercise 9.16 | (a)–(b) `θ̂`, `√n(θ̂ − θ) →d N(0, var(e₁² − e₂²))`; (c)–(d) variance estimator, test; (e) | (a)–(b) `exercise_9_16`; (c)–(d) not formalised (the sample-variance consistency step was not carried out); (e) discussion |
| Exercise 9.17 | `H₀ : β₂ = β₄ = β₅ = 0`, `χ²₃` | `exercise_9_17`, then `theorem_9_2` |
| Exercise 9.18 | generated-residual regression | not formalised (the generated-regressor expansion, as Hansen Ch 7 Exercise 7.22(b)) |
| Exercise 9.19 | (a) one degree of freedom; (b) `W = 0.34` and the 1% quantile | `exercise_9_19` |
| Exercise 9.20 | F from two SSEs; assumptions; inconsistent `R²` | `exercise_9_20` (corrections 10); the 5% `F_{3,42}` quantile is numerical, not formalised |
| Exercise 9.21 | `β₁/β₂ = β₃/β₄` as `β₁β₄ − β₂β₃ = 0` | `exercise_9_21` |
| Exercise 9.22 | duplicate of 9.7 | `exercise_9_7` (corrections 9) |
| Exercise 9.23 | `B = 200`, `p̂ = 0.07` | `exercise_9_23` |
| Exercise 9.24 | (a) invariance to `α`; (b)–(c) simulation | (a) `exercise_9_24_a` (`lp_olsB_shift`); (b)–(c) not formalised (simulation) |
| Exercises 9.25–9.29 | Invest1993, Nerlove1963, MRW1992, cps09mar | not formalised (empirical) |

## Non-vacuity

| Bundle | Instance |
| --- | --- |
| Theorems 9.1–9.3, 9.8–9.9 (Assumptions 7.2–7.4, homoskedasticity) | Hansen Ch 7 `insth_assumption74`, `insto_homoskedastic` |
| Theorems 9.4, 9.7 (`V_β > 0`, Assumption 8.1, symmetric consistent `V̂_β`) | `crit_instance_9_4` |
| Theorem 9.5 | `crit_instance_9_5` |
| Theorems 9.10–9.11 (local alternatives) | `lp_instance` |
| Theorem 9.1 without Assumption 7.4 | `ttest_degenerate_assumption72` (the counterexample's design) |

## Supporting declarations

`crit_tendsto_of_eqOn`, `crit_prob_det_zero`, `crit_prob_union`, `crit_plim_const`,
`crit_inner_toLp`, `crit_measurable_mulVec`, `crit_measurable_dot`, `crit_measurable_mdJ`,
`crit_wald_linear_eq`, `crit_dot_symm`, `ttY`, `ttest_inv_smul`.

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
