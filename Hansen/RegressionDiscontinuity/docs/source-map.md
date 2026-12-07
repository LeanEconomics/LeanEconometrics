# Source map: Hansen Chapter 21, Regression Discontinuity

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 21,
pp. 746–759, with Exercises 21.1–21.9. Lean names are relative to
`Hansen.RegressionDiscontinuity`; modules are in `HANRegressionDiscontinuity/`. Departures and
printed errors are in [corrections](corrections.md).

Reused from dependencies. Hansen Ch 19 (`Hansen.NonparametricRegression`): `wlsCoef`, `wssr`,
`wls_min` (unique WLS minimiser), `lpDesign`, `wls_reproduces`, `wlsMat`, `wlsCoef_eq_mulVec`,
`fs_mean_linear`, `fs_cov_linear`, `wls_sandwich`, `eq_19_18_posSemidef`, `kernRescale`,
`rectKernel`, `triKernel`, `roughness`, `rectKernel_roughness`, `triKernel_roughness`,
`hOpt`, `eq_19_7`, `aimse_fifth_root_bounds`. Hansen Ch 2 (`Hansen.ConditionalExpectation`):
`cef`, `theorem_2_3_cond`. Hansen Ch 12 (`Hansen.InstrumentalVariables`): `eq_12_28` (Wald
estimator = IV). F4 (`Econometrics.Asymptotics`): `cmt_continuousAt_matrix_inv`, `theorem_6_6`,
`stochorder_isOpOne_of_tendstoInDistribution`, `stochorder_isop_mul_isOpOne`, `eq_2_1_7`
(Slutsky). Mathlib: `condDistrib` with `condExp_prod_ae_eq_integral_condDistrib` and
`condDistrib_ae_eq_of_measure_eq_compProd`, `Measure.compProd`, `Function.leftLim`/`rightLim`,
`IndepFun.integral_fun_mul_eq_mul_integral`, `gaussianReal_map_div_const`, `variance_fun_sub`.
The declared dependency `EMFMatrixAlgebra` (F1) is not used.

**Framework.** The conditional law of the potential outcomes given `X = x` is a family of
measures `κ x` (a Markov kernel where the CEF is linked to `condExp`); `mⱼ(x) = ∫ Yⱼ d(κ x)`
(`rdCondMean`), `θ(x) = ∫ (Y₁ − Y₀) d(κ x)` (`rdCATE`), `m(c±)` are `Function.rightLim`,
`Function.leftLim`. `rd_cef_eq_kernel` shows these kernel integrals are versions of the
conditional expectations, so the pointwise statements of the chapter are meaningful.

## §§21.1–21.3 Sharp RD and identification (pp. 746–748) — `Sharp`

| Source | Claim | Lean |
| --- | --- | --- |
| §21.1, p. 746 | introduction, history | narrative; not formalised |
| §21.2, p. 746 | potential outcomes, `θ = Y₁ − Y₀`, `θ(x) = E[θ | X = x]` | `rdCATE`, `rdCondMean` |
| §21.2, p. 746 | sharp design `D = 1{X ≥ c}` | `rdSharpY`, `rdSharpCEF` |
| p. 747 | Head Start application, cut-off 59.1984 | not formalised (empirical) |
| p. 747 | `m(x)`, `m₀(x)`, `m₁(x)` as CEFs; `θ(x) = m₁(x) − m₀(x)` | `rdSharpCEF`, `rdCondMean`, `rd_cate_eq`; as conditional expectations `rd_cef_eq_kernel`, `sharp_cef` (instance of the joint-law hypothesis `rd_compProd_law`) |
| Theorem 21.1, p. 747 | continuity of `m₀, m₁` at `c` ⇒ `θ = m(c+) − m(c−)` | `theorem_21_1` (also `sharp_tendsto_right`, `sharp_tendsto_left`); instance `theorem_21_1_instance` (Gaussian, `sharpInstLaw`, `sharp_inst_m0`, `sharp_inst_m1`) |
| p. 748 | "`m(x)` equals `m₀(x)` for `x < c` and `m₁(x)` for `x ≥ 0`" | `sharp_cef_left`, `sharp_cef_right` (`x ≥ c`); printed `x ≥ 0` refuted: `sharp_printed_x_ge_zero_false` (corrections 2) |
| p. 748 | `Y = Y₀1{X < c} + Y₁1{X ≥ c}` | `sharp_obs_eq` |
| (21.1), p. 748 | `m(x) = m₀(x)1{x < c} + m₁(x)1{x ≥ c}` | `eq_21_1`; conditional-expectation form `sharp_cef`, `exercise_21_3` |
| p. 748 | proof: `m(c+) = m₁(c)`, `m(c−) = m₀(c)` | `sharp_tendsto_right`, `sharp_tendsto_left` |
| p. 748 | parametric fits create spurious discontinuities; identification only at `c` | narrative; not formalised |
| Figure 21.1 | | not formalised (figures) |

## §21.4 Estimation (pp. 748–750) — `Estimation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 748 | estimation allowing a discontinuity = separate estimation on each side | `rd_coef0_congr`, `rd_coef1_congr` (each fit uses only its side), `rd_wls_congr` |
| p. 749 | `Zᵢ(x) = (1, Xᵢ − x)'`; `β̂₀(x)`, `β̂₁(x)` | `lpDesign 1` (Ch 19), `rdW0`, `rdW1`, `rdCoef0`, `rdCoef1`; minimisers `rd_coef0_min`, `rd_coef1_min` |
| p. 749 | `m̂(x) = [β̂₀(x)]₁1{x < c} + [β̂₁(x)]₁1{x ≥ c}` | `rdMhat` |
| (21.2), p. 749 | `θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁ = m̂(c+) − m̂(c−)` | `rdEst`; the limits `eq_21_2` (with `rd_wls_continuousAt`, `rd_gram_apply`) |
| p. 749 | triangular kernel recommended; rectangular loses 3% | narrative, cites Ch 19 §19.10 (not formalised there); not formalised |
| p. 749–750 | plots, confidence bands, binned means as NW with a rectangular kernel | narrative (binned means = NW: Ch 19 `binned_eq_nw_rect`); not formalised |
| footnote 2, p. 750 | normalized triangular kernel at `h` = `[−1, 1]` triangular at `√6h`; `h = 8 ↔ 19.6` | `rd_est_tri` (via `rd_est_rescale`, `tri_eq_rescale`), `rd_bandwidth_numbers` |
| p. 750 | Head Start estimates, Figure 21.1(b) | not formalised (empirical) |

## §21.5 Inference (pp. 750–751) — `Estimation`, `Bandwidth`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 750 | asymptotic bias `h²σ²_{K*}(m''(c+) − m''(c−))/2` | definition `rdBias`; the asymptotic statement is **not formalised** (open item 1) |
| p. 750 | asymptotic variance `R_{K*}/(nh)(σ²(c+)/f(c+) + σ²(c−)/f(c−))` | definition `rdAvar`, `rd_avar_nonneg`; the asymptotic statement is **not formalised** (open item 1) |
| p. 750 | (finite-sample counterpart) the variance of `θ̂` is the sum of the two boundary variances | `rd_cond_var` (with `rd_est_eq_sum`, `rd_wlsMat_disjoint`, `rd_sandwich_apply`); conditional mean `rd_cond_mean`; unbiased for linear `m₀, m₁`: `rd_est_unbiased`, exact on lines `rd_est_line`, `rd_wls_line` |
| p. 750 | `ẽᵢ`, `Zᵢ = (1, Xᵢ − c)'`, `Kᵢ = K((Xᵢ − c)/h)` | `lpDesign 1 X c`, `rdW0`, `rdW1` |
| p. 751 | `V̂₀`, `V̂₁` | `rdVhat`; sandwich form `rd_varHat_sandwich` |
| p. 751 | variance estimator `[V̂₀]₁₁ + [V̂₀]₁₁` (printed) | corrected `rdVarHat` = `[V̂₀]₁₁ + [V̂₁]₁₁`, `rd_varHat_eq_sum`, `rd_varHat_nonneg`; printed refuted `rd_varHat_printed_false` (with `rd_wlsMat_row_sum`, instance `rd_design_instance`) (corrections 1) |
| p. 751 | common bandwidth + continuous `m''` ⇒ zero first-order bias | `rd_bias_common_zero`; different bandwidths `rd_bias_different_bw` |
| p. 751 | undersmoothing advice | narrative; not formalised |
| Table 21.1, p. 751 | estimates | not formalised (empirical) |

## §21.6 Bandwidth selection (pp. 751–753) — `Bandwidth`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 751 | reference model: polynomial of order `q` plus a level shift | `rotPoly` |
| p. 752 | `m̂''(x) = 2β̂₂ + 6β̂₃x + ⋯ + q(q − 1)β̂_qx^{q−2}` | `rot_second_deriv` (with `rot_hasDerivAt_poly`; valid for `x ≠ c`) |
| p. 752 | `B̂ = n⁻¹Σ(m̂''(Xᵢ)/2)²1{ξ₁ ≤ Xᵢ ≤ ξ₂}` | algorithm (sample moment of the pilot fit); not formalised beyond `rot_second_deriv` |
| (21.3), p. 752 | `h_rot = 0.58(σ̂²(ξ₂ − ξ₁)/B̂)^{1/5}n^{−1/5}` | `eq_21_3` (Ch 19's `hOpt` with `σ̄² = σ̂²(ξ₂ − ξ₁)`; `0.58` is Ch 19 footnote 3) |
| p. 752 | constants 1.00 (rectangular), 1.42 (triangular) for unnormalized kernels | exact constants `rot_const_rect` (`(9/8)^{1/5} ∈ (1.02, 1.03)`), `rot_const_tri` (`6^{1/5} ∈ (1.43, 1.44)`); printed values explained `rot_const_printed` (corrections 7) |
| p. 752 | cross-validation | Ch 19's `theorem_19_7` (any measurable leave-one-out rule); no new claim |
| pp. 752–753 | advice on bandwidth choice, robustness | narrative; not formalised |
| p. 753 | Head Start ROT values 24.6, 11.0, 5.2, `h = 8` | not formalised (empirical) |

## §21.7 RDD with covariates (pp. 753–754) — `Sharp`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 753 | partially linear CEFs `E[Yⱼ | X = x, Z = z] = mⱼ(x) + β'z` | hypotheses of `eq_21_7_cef`, `rd_covariates` (`rdCovCEF`) |
| p. 753 | `m(x, z) = m₀(x)1{x, c} + m₁(x)1{x ≥ c} + β'z` | `eq_21_7_cef` with `1{x < c}` (corrections 3) |
| p. 753 | "minor extension of Theorem 21.1": `θ = m(c+, z) − m(c−, z)` | `rd_covariates` (for every `z`; also `= E[θ | X = c, Z = z]` and its average over `Z`) |
| pp. 753–754 | Robinson's five-step estimator; semiparametric efficiency | not formalised (algorithm; efficiency cited to Robinson 1988, Ch 19 §19.24 also not formalised) |
| p. 754, Figure 21.2(a), Table 21.1 | Head Start with covariates | not formalised (empirical) |

## §21.8 A simple RDD estimator (pp. 754–755) — `SimpleEstimator`, `Bandwidth`

| Source | Claim | Lean |
| --- | --- | --- |
| (21.4), p. 754 | `Y = β₀ + β₁X + β₃(X − c)D + θD + e` on `|X − c| ≤ h` equals LL with the rectangular kernel | `exercise_21_4` (with `rdSimpleDesign`, `rdWin`, `rectU`, `simpleTL`, `simpleTR`, `simple_rectU_eq`, `simple_wssr_split`, `simple_gram_isUnit`) |
| p. 755 | conventional regression standard errors are valid | `simple_se_eq` (White variance of `θ̂` = `[V̂₀]₁₁ + [V̂₁]₁₁`) |
| p. 755 | ROT: (21.3) with 1.00 | `rot_const_rect` (corrections 7) |
| p. 755 | `h = 8` normalized triangular ↔ `8√3 ≃ 13.8` unnormalized rectangular | `rd_est_rect` (normalized rectangular at `h` = unnormalized at `√3h`), `rd_bandwidth_numbers` (`8√3 ∈ (13.85, 13.86)`) (corrections 8) |
| p. 755 | window `59.1984 ± 13.8 = [45.4, 72.0]` | `rd_window_printed_false` (`[45.4, 73.0]`, corrections 6) |
| (21.5), p. 755 | estimates | not formalised (empirical) |

## §21.9 Density discontinuity test (p. 755)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 755 | manipulation, histogram check, McCrary (2008) test | not formalised (described without a statement; the test's asymptotics are cited) |
| Figure 21.2(b) | | not formalised (figure) |

## §21.10 Fuzzy RD (pp. 756–757) — `Fuzzy`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 756 | `p(x) = P[D = 1 | X = x]`, `p(c±)` | `rdCondMean κ D`; `rd_prop_eq_prob`; limits as hypotheses / `Function.rightLim` |
| Theorem 21.2, p. 756 | `θ = (m(c+) − m(c−))/(p(c+) − p(c−))` | corrected `theorem_21_2` (existence of `p(c±)`, `p(c+) ≠ p(c−)`, independence conditional on `X = x`); instance `theorem_21_2_instance` (`fuzzyInstLaw`, `fuzzy_inst_integral`, `fuzzy_inst_isProb`, `fuzzy_inst_facts`); printed hypotheses refuted `theorem_21_2_printed_false` (corrections 5) |
| p. 757 | `Y = Y₀1{D = 0} + Y₁1{D = 1} = Y₀ + θ1{D = 1}` | `fuzzy_obs_eq`, `rdFuzzyY` |
| p. 757 | `m(x) = m₀(x) + θ(x)p(x)` | `fuzzy_cef_eq` |
| p. 757 | `m(c±) = m₀(c) + θp(c±)` | `theorem_21_2` (first two parts) |
| p. 757 | Hahn–Todd–Van der Klaauw's constant `θ` is a special case | the instances have constant `θ`; `theorem_21_2` allows random `θ` |
| Figure 21.3 | | not formalised (figures) |

## §21.11 Estimation of FRD (pp. 757–758) — `FuzzyEstimation`

| Source | Claim | Lean |
| --- | --- | --- |
| (21.7), p. 757 | `θ̂ = (m̂(c+) − m̂(c−))/(p̂(c+) − p̂(c−))` | `frdEst` |
| p. 757 | "regression of Y on D" for `p̂` | the treatment `D` as the outcome of `rdEst` (corrections 4) |
| p. 757 | generalises the sharp estimator, `p(c+) − p(c−) = 1` | `frd_sharp` |
| pp. 757–758 | Wald/IV resemblance; "IV of Y on X with instrument D" | corrected (`Y` on `D`, instrument `1{X ≥ c}`): `frd_wald_eq_iv` (local constant, rectangular window; Ch 12 `eq_12_28`); the local linear IV identity is not formalised (open item 3) (corrections 4) |
| p. 758 | four LL regressions; bandwidth choice; first stage | `frdEst` (bandwidths `h`, `b`); `rd_est_linear`; narrative otherwise |
| p. 758 | weak-instrument problem when the jump in `p` is small | narrative; not formalised (Ch 12 weak-IV results are for the global IV model) |
| p. 758 | standard error `s(θ̂)/|p̂(c+) − p̂(c−)|` | delta-method variance `frdAvar`, `frd_avar_eq`; printed formula valid iff `θ(θV_pp − 2V_mp) = 0` (`frd_se_printed_iff`), not in general (`frd_se_printed_false`) (corrections 9); asymptotic distribution `frd_tendstoInDistribution`, `frd_limit_gaussian`, linearisation `frd_linearize` |
| p. 758 | no discontinuity in `m` ⇒ `θ = 0` | `fuzzy_theta_eq_zero_iff` |

## Exercises (pp. 758–759) — `Exercises`, `SimpleEstimator`, `Bandwidth`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 21.1 | `D = 1{X ≤ c}`: `θ = m(c−) − m(c+)`; the estimator changes sign | `exercise_21_1`, `exercise_21_1_est` (`rdSharpCEFle`, `rdEstLe`) |
| Exercise 21.2 | `D = 1{c₁ ≤ X ≤ c₂}`: `θ(c₁)`, `θ(c₂)` identified | `exercise_21_2` (`rdTwoCEF`) |
| Exercise 21.3 | (21.1) by conditional expectation | `exercise_21_3` (Ch 2 `theorem_2_3_cond`); kernel form `eq_21_1` |
| Exercise 21.4 | (21.4) on the window = rectangular LL | `exercise_21_4` |
| Exercise 21.5 | LM2007 regressions | not formalised (empirical) |
| Exercise 21.6 | LM2007; bandwidths `8 ↔ 19.6`, `4 ↔ 9.8`, `12 ↔ 29.4` | empirical part not formalised; conversions `rd_est_tri`, `rd_bandwidth_numbers` |
| Exercises 21.7–21.9 | LM2007 placebo outcomes | not formalised (empirical) |

## Open items (not formalised, with reasons)

1. **Asymptotic bias, variance and normality of `θ̂` (§21.5).** They rest on Hansen's Theorems
   19.6 and 19.9 for the *boundary local linear* estimator. Hansen Ch 19 does not prove the
   local linear asymptotics (Theorems 19.1.2, 19.2.2, 19.6 and the LL parts of 19.8–19.10 are
   "not formalised" in its source map: the book gives no proof and cites Fan–Gijbels and
   Cheng–Fan–Marron). Proving them here would mean building the one-sided kernel moments
   `∫₀^∞ uʲK(u)du`, the projected kernel `K*` with `σ²_{K*}` and `R_{K*}`, the limit of the
   scaled `Z'KZ/(nh)` and its inverse at a boundary, and the Lindeberg step for the LL weights,
   i.e. the whole LL theory of Ch 19 in a one-sided form; this was beyond the budget. What is
   proved: the exact finite-sample conditional mean and variance (`rd_cond_mean`,
   `rd_cond_var`), unbiasedness for linear `m` (`rd_est_unbiased`), the algebra of the bias with
   common and different bandwidths (`rd_bias_common_zero`, `rd_bias_different_bw`), and the
   variance estimator (`rd_varHat_*`). The joint step from the two one-sided estimators to `θ̂`
   is now available: F4's `indjoint_sub_gaussian` (joint convergence in distribution of
   independent sequences, module `IndependentJoint`) gives `√(nh)(θ̂ − θ) →d N(0, V₀ + V₁)` from
   the two one-sided limits when the two one-sided estimators are independent (as for the
   errors on the two sides of the cutoff given the regressors; in a single i.i.d. sample the
   numbers of observations on each side are random, and the one-sided boundary CLT would be
   stated jointly for the pair, which the same Lindeberg step delivers). The asymptotic
   normality of `θ̂` therefore lacks only the HAN19 boundary local linear asymptotics (the
   one-sided Theorems 19.6 and 19.9) described above.
2. **Consistency of `V̂₀ + V̂₁`** (p. 751): needs the same boundary LL theory.
3. **The local linear FRD estimator as a just-identified IV estimator** (p. 758) with regressors
   `(1, X − c, (X − c)T, D)` and instruments `(1, X − c, (X − c)T, T)`: a `4 × 4` indirect least
   squares identity; only the local constant (Wald) form `frd_wald_eq_iv` is proved.
4. **FRD asymptotic normality** is proved conditionally on the convergence of the linearised
   numerator (`frd_tendstoInDistribution`), which is the sharp RD CLT for the outcome `Y − θD`
   (`frd_linearize`) and so inherits open item 1.
5. **Robinson's estimator** (§21.7), **McCrary's test** (§21.9) and the **CV bandwidth** for RD
   (§21.6): algorithms and cited results without a stated theorem.

## Deferred material

None of the proposal's decision-6 DEFERRED items arises in Chapter 21.

## Supporting declarations

`rdCondMean`, `rdCATE`, `rdSharpY`, `rdSharpCEF`, `sharp_gauss_integrable`, `sharpInstLaw`,
`rdCovCEF`, `rdFuzzyY`, `rdFuzzyCEF`, `fuzzyInstLaw`, `rdW0`, `rdW1`, `rdCoef0`, `rdCoef1`,
`rdMhat`, `rdEst`, `rd_wls_congr`, `rd_gram_apply`, `rd_wls_continuousAt`, `rd_wls_line`,
`rd_est_eq_sum`, `rd_wlsMat_apply`, `rd_wlsMat_disjoint`, `rd_sandwich_apply`, `rdVhat`,
`rdVarHat`, `rd_wlsMat_row_sum`, `rd_wls_smul`, `rd_est_rescale`, `rectU`, `triU`,
`rd_est_congr_kernel`, `tri_eq_rescale`, `rdBias`, `rdAvar`, `rotPoly`, `rdSimpleDesign`,
`rdWin`, `simpleTL`, `simpleTR`, `frdEst`, `rd_est_linear`, `frdAvar`, `rdSharpCEFle`,
`rdEstLe`, `rdTwoCEF`.
