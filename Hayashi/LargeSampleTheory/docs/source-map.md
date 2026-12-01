# Source map: Hayashi Chapter 2, Large-Sample Theory

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 2, pp. 88–185. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.LargeSampleTheory`; modules are in `HAYLargeSampleTheory/`. "F4" is
`Econometrics.Asymptotics` (`EMFAsymptotics`), "F5" is `Econometrics.ErgodicStationary`
(`EMFErgodicStationary`), "Ch 1" is `Hayashi.FiniteSampleOLS`, "LS" is
`LS.LinearProjections`. Departures and printed errors are in [corrections](corrections.md).

Sample convention: observations `i = 0, …, n − 1` (the book's `1, …, n`); the data are
`(yᵢ, xᵢ)` with `xᵢ ∈ EuclideanSpace ℝ k`.

## §2.1 Review of limit theorems (pp. 88–97) — proved in F4

| Source | Claim | Lean |
| --- | --- | --- |
| (2.1.1)–(2.1.5), pp. 89–90 | modes of convergence, element by element | F4 `modes_tendstoInMeasure_iff_gt`, `modes_tendstoInMeasure_euclidean_iff`, `PlimMat`, `TendstoMS` (F4 source map) |
| p. 90 | convergence in distribution | F4 `cdf_tendstoInDistribution_iff` (real); weak convergence for vectors |
| p. 91 | multivariate convergence in distribution theorem | F4 `clt_multivariate_conv_dist` |
| Lemma 2.1, p. 91 | moments of the limit | false: F4 `lemma_2_1_printed_false`; corrected F4 `lemma_2_1` (corrections 1) |
| Lemma 2.2(a)–(c) | relations among modes | F4 `lemma_2_2_a`, `lemma_2_2_b`, `lemma_2_2_c` |
| Lemma 2.3(a)–(b) | continuous mapping | F4 `lemma_2_3_a`, `lemma_2_3_b`; matrices `cmt_plimMat_mul`, `cmt_plimMat_inv`; here `setup_plim_mulVecE`, `setup_plim_det`, `setup_plim_sum`, `setup_plim_prod` |
| Lemma 2.4(a)–(d), (2.1.7)–(2.1.8) | Slutsky | F4 `lemma_2_4_a`–`lemma_2_4_d`, `eq_2_1_7`, `eq_2_1_8`, `lemma_2_4_c_gaussian`; scalar form here `test_div_sqrt` |
| Lemma 2.5 | delta method | F4 `lemma_2_5` (proof's MVT false: `lemma_2_5_mvt_false`, corrections 2) |
| pp. 94–95 | consistency, CAN | F4 `IsConsistent`, `IsAsymptoticallyNormal` |
| p. 95 | Chebychev WLLN, Kolmogorov SLLN | F4 `modes_chebychev_wlln`, `lln_slln` |
| p. 96 | Lindeberg–Lévy CLT | F4 `theorem_6_3` |
| RQ 2.1.1–2.1.4 | | F4 `modes_tendstoInMeasure_of_tendsto_const`, `modes_tendstoMS_iff_norm_sq`, proof of `lemma_2_4_c`, `stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution` |
| RQ 2.1.5, p. 97 | `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` | `review_2_1_5` |

## §2.2 Fundamental concepts in time-series analysis (pp. 97–108) — proved in F5

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 97–101 | stationarity, covariance stationarity, (2.2.1)–(2.2.3), white noise | F5 `IsStrictlyStationary`, `IsCovStationary`, `eq_2_2_1`, `eq_2_2_2`, `autocorr`, `IsWhiteNoise` (F5 source map) |
| Example 2.4, p. 101 | `zᵢ = cos(iw)`, `w ~ U(0, 2π)`: `E zᵢ = 0`, `Var zᵢ = 1/2`, `Cov(zᵢ, zⱼ) = 0`; white noise, not strictly stationary | `example_2_4_whiteNoise` (`ex24_mean`, `ex24_cross`), `example_2_4_not_stationary` (F5's `stat_not_cos` is a different, deterministic example) |
| p. 101 | ergodicity, Ergodic Theorem | F5 `IsErgodicProc` (Hayashi's definition: `IsHayashiErgodic`, corrections 12), `ergthm_ae`, `ergthm_vec_ae` |
| p. 102 | functions of ergodic stationary processes, sample moments | F5 `stat_comp`, `erg_comp`, `ergthm_comp`, `ergthm_second_moment`; here `setup_erg_comp`, `setup_plim_sxx`, `setup_plim_gbar` |
| (2.2.4)–(2.2.15) | martingales, random walk, m.d.s., ARCH(1) | F5 (`IsMDS`, `IsMDSVec`, `mds_*`, `randomWalk`) |
| p. 106 | Billingsley's ergodic stationary m.d.s. CLT | F5 `theorem_14_11`, `mdsclt_billingsley`, `mdsclt_scalar` |
| RQ 2.2.1, 2.2.3, 2.2.5–2.2.9 | | F5 `eq_2_2_1`, `mds_review_2_2_3`, `mds_randomWalk_not_stationary`, `mds_of_martingale`, `mds_review_2_2_7`, `mds_review_2_2_8`, `mdsclt_review_2_2_9` |
| RQ 2.2.2 | `E(zᵢ | z₁)` is known exactly (`z₂ = 2z₁² − 1`); not an m.d.s. | `review_2_2_2` |
| RQ 2.2.4 | `xᵢεᵢ` with nonrandom `xᵢ`: m.d.s., not stationary | `review_2_2_4_mds`, `review_2_2_4_not_stationary`; "not i.i.d." and "serially independent" not formalised |

## §2.3 Large-sample distribution of the OLS estimator (pp. 109–117)

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 2.1, p. 109 | linearity | `olsErr` (definition of `εᵢ`) |
| Assumptions 2.2–2.4, pp. 109–110 | ergodic stationarity, predetermined regressors, rank | `OLSAssumptions`; instance `inst_assumptions` |
| Assumption 2.5, p. 110 | `gᵢ` m.d.s., `S` finite nonsingular | `Assumption25`, `olsG`, `smat`; instance `inst_assumptions`, `inst_mdsVec_of_iid` |
| p. 110 | i.i.d. sample is ergodic stationary | F5 `erg_randomSample`; `exercise_2_3` |
| p. 110 | `E(εᵢ | xᵢ) = 0` ⇒ `E(f(xᵢ)εᵢ) = 0` | `review_2_8_1` (any square-integrable `f(xᵢ)`) |
| p. 111 | `S_xx →a.s. Σ_xx`; `b` arbitrary when `S_xx` singular | `setup_plim_sxx` (via F5 `ergthm_second_moment`); `olsB` (corrections 6) |
| (2.3.1)–(2.3.2), pp. 111–112 | `E(εᵢ | ℱᵢ) = 0` with `xᵢ ∈ ℱᵢ` ⇒ `gᵢ` m.d.s. | `eq_2_3_2` |
| (2.3.3), p. 112 | with a constant, `gᵢ` m.d.s. ⇒ `εᵢ` m.d.s. (own past) | `eq_2_3_3` |
| p. 112 | `S = E(εᵢ²xᵢxᵢ')` | `smat` |
| Proposition 2.1(a), p. 113 | `plim b = β` | `prop_2_1_a` |
| Proposition 2.1(b), (2.3.4) | `√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)` | `prop_2_1_b`, `ols_asymp_normal`, `avar` |
| Proposition 2.1(c), (2.3.5)–(2.3.6) | `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` | `prop_2_1_c`, `avarHat`, `sxx` (corrections 5) |
| (2.3.7)–(2.3.8), p. 114 | `b − β = S_xx⁻¹ḡ`, `√n(b − β) = S_xx⁻¹√nḡ` | `eq_2_3_7`, `setup_b_sub_beta`, `ols_sqrt_smul_gbar` (corrections 6) |
| Proposition 2.2, p. 115 | `s² →p E(εᵢ²)` | `prop_2_2`, `olsS2L` |
| (2.3.9)–(2.3.11), pp. 115–116 | residual algebra | `eq_2_3_9`, `eq_2_3_10`, `ols_resid_sq_mean` |
| RQ 2.3.1 | `E(y | x) = x'β` ⇒ `E(xε) = 0` | `review_2_3_1` |
| RQ 2.3.2(a) | Assumptions 2.1–2.5 need not imply finite `E(εᵢ²)` | not formalised: a counterexample needs an i.i.d. model satisfying 2.1–2.5 with `E(εᵢ²) = ∞` (e.g. `εᵢ = 1/Zᵢ`, `xᵢ = Zᵢ²/(1 + Zᵢ²)`, `Zᵢ ~ N(0, 1)`, so that `gᵢ = Zᵢ/(1 + Zᵢ²)` is bounded) and the non-integrability of `1/Z²` under the Gaussian law; not carried out |
| RQ 2.3.2(b) | constant regressor ⇒ `E(εᵢ²)` finite | `review_2_3_2_b` |
| RQ 2.3.3 | `S = E[f(xᵢ)xᵢxᵢ']` | `review_2_3_3` |
| RQ 2.3.4 | complete the proof of Proposition 2.2 | `prop_2_2` (with `ols_review_2_3_5`) |
| RQ 2.3.5 | `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)` for any consistent `β̂` | `ols_review_2_3_5` |

## §2.4 Hypothesis testing (pp. 117–123)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.4.1), p. 117 | robust `t`-ratio, `SE*(bₖ)` | `tRobust` |
| Proposition 2.3(a), p. 118 | `tₖ →d N(0, 1)` | `prop_2_3_a` (with `test_coord_clt`, `test_div_sqrt`, `test_avar_posDef`) |
| Steps 1–3, p. 118 | test procedure | not formalised (procedure; sizes follow from `prop_2_3_a` with F3 critical values) |
| Proposition 2.3(b), (2.4.2) | `W →d χ²(#r)` | `prop_2_3_b`, `waldStat`, `test_wald_core` |
| p. 119 | `Q = R Avar(b) R'` invertible | in `prop_2_3_b` (F1 `theorem_A_4_1`) |
| p. 120 | consistency of the `t`-test | `test_t_consistent` |
| (2.4.3)–(2.4.5), pp. 120–121 | Pitman drift, `tₖ →d N(μ, 1)` | `eq_2_4_4` |
| (2.4.6), p. 121 | asymptotic power `→ P(|x| > t_{α/2})`, `x ~ N(μ, 1)` | `eq_2_4_6` |
| p. 121 | Wald statistic under local alternatives is noncentral `χ²`; power increases with `λ` | `eq_2_4_wald_local` (abstract form: `cₙ →d N(δ, Q)`); monotonicity F3 `nc_power_mono` |
| (2.4.7)–(2.4.10), pp. 121–122 | delta method for `a(b)` | `eq_2_4_7`; (2.4.9)–(2.4.10) in the proof of `prop_2_3_c` |
| Proposition 2.3(c), (2.4.11) | nonlinear Wald `→d χ²(#a)` | `prop_2_3_c`, `waldNL` (corrections 9) |
| p. 122 | non-uniqueness of `a(·)`; Gregory–Veall | not formalised (remark, Monte Carlo) |
| RQ 2.4.1 | `SE*(bₖ) →p 0` | `test_review_2_4_1` |
| RQ 2.4.2 | s.e. of `λ̂ = −log b` is `(1/b)√(Avar(b)^/n)` | `test_review_2_4_2` |
| RQ 2.4.3 | Wald statistic invariant to `R̃ = FR`, `r̃ = Fr` | `test_review_2_4_3` |

## §2.5 Estimating `E(εᵢ²xᵢxᵢ')` consistently (pp. 123–126)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.5.1), p. 123 | `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` | `sHat` |
| Assumption 2.6, p. 123 | finite fourth moments of the regressors | `Assumption26`; instance `inst_assumptions` |
| Proposition 2.4, p. 124 | `Ŝ →p S` | `prop_2_4` (any `K`) |
| (2.5.2)–(2.5.3), p. 124 | expansion of `ε̂ᵢ²` | `estS_entry` (general `K`) |
| (2.5.4), p. 124 | `Avar(b)^` with OLS residuals consistent | `eq_2_5_4` |
| (2.5.1′), p. 125 | `Ŝ = X'BX/n` | `eq_2_5_1'` |
| (2.5.4′), p. 125 | `Avar(b)^ = n(X'X)⁻¹(X'BX)(X'X)⁻¹` | follows from `eq_2_5_1'` and `homo_XtX`; not stated separately |
| (2.5.5), p. 125 | HC degrees-of-freedom / leverage adjustments | not formalised: finite-sample proposals justified by Monte Carlo evidence; the text makes no mathematical claim about them (the degrees-of-freedom factor `n/(n − K) → 1` is `ols_tendsto_n_div`) |
| RQ 2.5.1 | can robust s.e. be computed from `S_xx`, `s_xy`, `y'y/n`, `ȳ`? | not formalised: a question about computation (the answer, no, is that `Ŝ` needs `(1/n) Σ eᵢ²xᵢxᵢ'`, fourth-order sample moments) |
| RQ 2.5.2 | compare `Var(b | X)` with (2.5.4′) | not formalised: a verbal comparison (`σ²V` versus `B`), no claim to prove |

## §2.6 Implications of conditional homoskedasticity (pp. 126–130)

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 2.7, (2.6.1), p. 126 | `E(εᵢ² | xᵢ) = σ² > 0` | `Assumption27`; `homo_integral_sq` (corrections 7) |
| Example 2.6, p. 127 | `E(εᵢ² | xᵢ) = f(xᵢ)²E(ηᵢ²)` | `example_2_6` |
| (2.6.2)–(2.6.3), p. 127 | `Ŝ = s²S_xx`: `Avar(b)^ = n s²(X'X)⁻¹`; robust `t` = Ch 1 `t` | `sHom`, `eq_2_6_2`, `eq_2_6_3` (bridge: `dataX`, `homo_olsCoef_eq`, `homo_olsS2_eq`) |
| p. 128 | `W = #r·F = (SSR_R − SSR_U)/s²` | `homo_wald_eq_F` (first equality); second: Ch 1 `eq_1_4_9_eq_1_4_11` |
| (2.6.4), p. 128 | `S = σ²Σ_xx` | `eq_2_6_4` |
| p. 128 | `Σ_xx` nonsingular is implied | `homo_rank_of_S` |
| p. 128 | `s²S_xx →p σ²Σ_xx` without Assumption 2.6 | `homo_plim_sHom` |
| (2.6.5), p. 128 | `Avar(b) = σ²Σ_xx⁻¹` | `eq_2_6_5` |
| Proposition 2.5(a)–(c), p. 129 | | `prop_2_5_a`, `prop_2_5_b`, `prop_2_5_c_t`, `prop_2_5_c_F` |
| pp. 129–130 | variations (`n` for `n − K`, `t(n − K)` tables) | not formalised (asymptotically equivalent variants; `ols_tendsto_n_div` gives `n/(n − K) → 1`) |
| RQ 2.6.1 | (2.6.2) inconsistent without 2.7 | `homo_review_2_6_1` (limit `E(εᵢ²)Σ_xx⁻¹`, equal to `Avar(b)` iff `S = E(εᵢ²)Σ_xx`); the `t`-ratio part not formalised |
| RQ 2.6.2 | (2.3.5) consistent under 2.7 | `review_2_6_2` |
| RQ 2.6.3 | 5% critical values of `F(10, ∞)` and `χ²(10)` | not formalised: table look-up of numerical quantiles (the relationship `χ²(m)/m ~ F(m, ∞)` is the definition of `F(m, ∞)`) |
| RQ 2.6.4 | `(SSR_R − SSR_U)/s²` not `χ²` without 2.7 | not formalised: the negative answer needs an explicit heteroskedastic model and the identification of its limit law (a weighted sum of `χ²(1)` variables); not carried out |
| RQ 2.6.5 | `nR² →d χ²(K − 1)` (regression with a constant, slopes zero) | `review_2_6_5` (`nR² = W·n/(n − K + W)`, `W = (SSR_R − SSR_U)/s²`: `rqb_nR2_eq`, `rqb_dataX_fromCols`; Chapter 1 `rls_constant_only`, `exercise_2_5`); "can you use it without 2.7? No": not formalised (the negative answer, like RQ 2.6.4, needs an explicit heteroskedastic limit law) |

## §2.7 Testing conditional homoskedasticity (pp. 131–133)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.7.1), p. 131 | `Ŝ − s²S_xx →p 0` | `eq_2_7_1` |
| (2.7.2), p. 131 | `cₙ →p 0` | `eq_2_7_2` (every element) |
| (2.7.3)–(2.7.4) | `ncₙ'B̂⁻¹cₙ →d χ²(m)`, auxiliary regression | not formalised (heuristic, "under some conditions"; see Proposition 2.6) |
| Proposition 2.6, p. 132 | White's `nR² →d χ²(m)` | not formalised (corrections 4): the book cites White (1980) and leaves condition (c) unstated. With explicit conditions (i.i.d., `εᵢ` independent of `xᵢ`, `E εᵢ⁴ < ∞`, `E‖ψᵢ‖⁴ < ∞`, `Var(ψᵢ)` nonsingular) the proof needs (i) the Frisch–Waugh form of `nR²` for the auxiliary regression and (ii) the perturbation bounds `n^{−1/2} Σ (eᵢ² − εᵢ²)(ψᵢ − ψ̄) →p 0` and `(1/n) Σ (eᵢ² − ē²)² →p Var(εᵢ²)`, fourth-power expansions in `b − β`; not carried out in this pass. Hall–Heyde generality deferred (proposal decision 6). The infeasible statistic (with `εᵢ²` for `eᵢ²`) is `review_2_6_5` applied to the auxiliary regression, whose error `εᵢ² − σ²` is then conditionally homoskedastic |
| Example 2.7, p. 132 | `m = 9` | `example_2_7`, `whiteM` |
| RQ 2.7.1 | `m = 8` for `(1, q, q², p)` | `review_2_7_1` |

## §2.8 Estimation with parameterized conditional heteroskedasticity (pp. 133–137, optional)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.8.1)–(2.8.2), Example 2.8 | functional forms of `E(εᵢ² | xᵢ)` | definitions (`zᵢ = ζ(xᵢ)`, hypothesis `hcond` of `exercise_2_6_a`) |
| (2.8.3)–(2.8.7) | WLS with known `α` is OLS on the transformed data; `Avar(β̂(V)) = E(x̃x̃')⁻¹` | not formalised as a separate theorem: the transfer of Assumptions 2.1–2.5 and 2.7 to `(ỹᵢ, x̃ᵢ)` (with `σ² = 1`) was not carried out; the efficiency comparison with this `Avar` is `exercise_2_7` |
| (2.8.8), p. 136 | auxiliary regression of `εᵢ²` on `zᵢ`; `α̃` consistent | `exercise_2_6_a` (`alphaTilde`) |
| p. 136 | `α̂` (from `eᵢ²`) consistent | `exercise_2_6` (`alphaHat`) |
| p. 136, (a)–(b) | WLS with estimated `α`: `√n(β̂(V̂) − β̂(V)) →p 0`, `(1/n)X'V̂⁻¹X →p plim (1/n)X'V⁻¹X` | not formalised: the book states them "under suitable additional conditions" (Amemiya, 1977) without giving them; a proof needs such conditions (e.g. `zᵢ'α` bounded away from `0`, bounded `zᵢ`) and a uniform expansion of `1/zᵢ'α̂`; not carried out |
| p. 137 | WLS asymptotically more efficient than OLS | `exercise_2_7` |
| RQ 2.8.1 | `E(ηᵢ | xᵢ) = 0`, `zᵢ = f(xᵢ)` ⇒ `E(zᵢηᵢ) = 0` | `review_2_8_1` |
| RQ 2.8.2 | homoskedasticity of the auxiliary regression | not formalised: discussion question (in general `E(ηᵢ² | xᵢ)` depends on the fourth conditional moment; it does not affect the WLS limit) |

## §2.9 Least squares projection (pp. 137–141)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 2.7, (2.9.1)–(2.9.4), p. 138 | `E(y | x)` is the best predictor | `prop_2_7` |
| (2.9.5)–(2.9.6), p. 139 | orthogonality; `β* = E(xx')⁻¹E(xy)` | `eq_2_9_6` |
| Proposition 2.8, p. 139 | best linear predictor | `prop_2_8` (`proj_memLp_inner`) |
| (2.9.7), p. 140 | projection with a constant | `exercise_2_8` (LS `theorem_B_1_1`) |
| p. 140 | OLS consistent for `β*` | `proj_ols_consistent` |
| RQ 2.9.1 | forecast error orthogonal to `φ(x)` | `review_2_9_1` |
| RQ 2.9.2 | projection of white noise on its lags is zero; `E(εᵢ | lags)` need not be | `review_2_9_2`, `review_2_9_2_example` |
| RQ 2.9.3 | linear CEF is the projection | `review_2_9_3` |
| RQ 2.9.4 (a)–(b) | the `x`-coefficient is `β` in both projections | `review_2_9_4_a`, `review_2_9_4_b` |
| RQ 2.9.4 (c) | which projection to use | not formalised (discussion) |

## §2.10 Testing for serial correlation (pp. 141–149)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.10.1)–(2.10.2), p. 142 | `γ̂ⱼ`, `ρ̂ⱼ`, consistency | `gammaHat`, `rhoHat` (known mean); consistency with sample mean F5 `ergthm_autocov`, `ergthm_autocorr`; `serial_plim_gamma0` |
| Proposition 2.9, p. 142 | `√nγ̂ →d N(0, σ⁴Iₚ)`, `√nρ̂ →d N(0, Iₚ)` | under the ergodicity of Anal. Ex. 9 (`SerialHyp`, instance `serial_instance`, no fourth moment): known mean `prop_2_9_gamma`, `prop_2_9_rho` (any `p`; `p = 1`: `exercise_2_9_c`, `exercise_2_9_d`); with the sample mean `z̄ₙ` of (2.10.1), as printed: `prop_2_9_rho_mean`. The non-ergodic Hall–Heyde version: not formalised (corrections 8) |
| (2.10.3) | `√nρ̂₁ →d N(0, 1)` | `exercise_2_9_d`, `prop_2_9_rho` |
| (2.10.4)–(2.10.5) | Box–Pierce, Ljung–Box `→d χ²(p)` | `eq_2_10_4_p`, `eq_2_10_5_p` (sample mean: `eq_2_10_4_mean`; `p = 1`: `eq_2_10_4`, `eq_2_10_5`) |
| (2.10.6)–(2.10.7), p. 144 | `ρ̃ⱼ`, `γ̃ⱼ` from the errors | `rhoVec`, `gammaVec`; consistency F5 `ergthm_autocov` |
| (2.10.8)–(2.10.9) | `ρ̂ⱼ`, `γ̂ⱼ` from the OLS residuals | `rhoResVec`, `gammaResVec`, `modqRes` |
| (2.10.10)–(2.10.12), p. 145 | `γ̂ⱼ = γ̃ⱼ − cⱼ'(b − β) + (b − β)'Dⱼ(b − β)` | `modq_resid_prod`, `modq_decomp` |
| (2.10.13), p. 146 | `cⱼ →p E(xₜ₋ⱼεₜ) + E(xₜεₜ₋ⱼ)` | `modq_plim_C` (with (2.10.15): `0 + μⱼ`) |
| (2.10.14) | strict exogeneity makes the correction vanish | the case `μ = 0` (`Φ = 0`) of Proposition 2.10, e.g. a constant regressor (`modq_mean_phi`) |
| (2.10.15)–(2.10.16), p. 146 | stronger predeterminedness and homoskedasticity | `ModQHyp` (filtration form), instance `modq_instance`; consequences `modq_serialHyp`, `modq_assumption25` |
| Proposition 2.10, (2.10.17)–(2.10.18), p. 147 | `√nγ̂ →d N(0, σ⁴(Iₚ − Φ))`, `√nρ̂ →d N(0, Iₚ − Φ)` | `prop_2_10_gamma`, `prop_2_10_rho` (`modqMu`, `modqPhi`) |
| (2.10.19) | `Φ̂ →p Φ` | `eq_2_10_19` (`modqMuHat`, `modqPhiHat`) |
| (2.10.20) | modified Box–Pierce `→d χ²(p)` | `eq_2_10_20` (with `Iₚ − Φ` nonsingular; corrections 15: `modq_phi_singular`, `modq_phi_singular_instance`) |
| (2.10.21)–(2.10.23), pp. 147–149 | Breusch–Godfrey auxiliary regression, `pF`, `nR²` | not formalised: see Analytical Exercise 11 |
| RQ 2.10.1 | `γ̂ⱼ` consistent | F5 `ergthm_autocov` |
| RQ 2.10.2 | Ljung–Box − Box–Pierce `→p 0` | `review_2_10_2` (any `p`) |
| RQ 2.10.3 | `√nρ̃ⱼ − √nρ̂ⱼ →p 0` | `review_2_10_3` |

## §2.11 Application: rational expectations econometrics (pp. 150–160)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150 | definitions; `r_{t+1} ≈ R_t − π_{t+1}` | `remhEta`; the approximations are not formalised |
| (2.11.1), (a)–(c), p. 152 | `E(η_{t+1} | I_t) = 0`; `η` m.d.s. | `eq_2_11_1`, `remh_eta_mds` |
| (2.11.2), Implication 1 | ex-post real rate: mean `r`, serially uncorrelated | `eq_2_11_2`, `remh_implication_1` |
| (2.11.3), Implication 2 | `E(π_{t+1} | I_t) = −r + R_t` | `eq_2_11_3` |
| (2.11.4)–(2.11.7), p. 156 | Fama regression, `β = (−r, 1)'`, Assumption 2.3 | `review_2_11_2`, `eq_2_11_6`, `eq_2_11_7` |
| (2.11.8), p. 157 | `det E(xₜxₜ') = Var(R_t)` | not formalised |
| Table 2.1, (2.11.9), Figures 2.2–2.4 | estimates | not formalised (empirical) |
| p. 158 | `R_t` not strictly exogenous (AR(1) inflation) | not formalised |
| RQ 2.11.1, 2.11.3–2.11.6 | numerical/discussion questions | not formalised |
| RQ 2.11.2 | `Ê*(π_{t+1} | 1, R_t) = −r + R_t` | `review_2_11_2` |

## §2.12 Time regressions (pp. 160–164)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.12.1)–(2.12.3) | time regression, `b` | `timeX`, `timeY`, `time_y_eq`, `timeB` (Ch 1 `olsCoef`) |
| (2.12.4) | sampling error | Ch 1 `eq_1_2_14` with `time_det_XtX` |
| (2.12.5) | `Σ xₜxₜ'` closed form | `time_XtX` with F4 `eq_2_12_9`, `fixreg_sum_succ`, `fixreg_sum_succ_sq` |
| (2.12.6)–(2.12.8) | `Υₙ`, `Qₙ`, `vₙ` | `timeU`, `timeQ`, `time_XtX`, `time_Xte`, `time_U_inv` |
| (2.12.7) | `Υₙ(b − β) = Qₙ⁻¹vₙ` | `eq_2_12_7` (`time_det_Q`, `time_det_U`) |
| (2.12.9)–(2.12.11) | `Qₙ → Q`, `vₙ →d N(0, σ²Q)` | F4 `eq_2_12_9`, `eq_2_12_10`, `eq_2_12_11`; `time_plim_Qinv`, `time_Q_posDef` |
| Proposition 2.11, pp. 162–163 | joint asymptotic normality | `prop_2_11` (corrections 10) |
| (2.12.12)–(2.12.13), (2.12.15) | `t`-values in scaled form | `time_t_eq` |
| (2.12.14)–(2.12.15) | `t`-values `→d N(0, 1)` | `time_t_clt` |
| RQ 2.12.1 | `s² →p σ²` | `time_review_2_12_1`, `time_ssr` |
| RQ 2.12.2 | general errors: `Υₙ(b − β) →d N(0, Q⁻¹VQ⁻¹)`; `t`-values `→d N(0, (Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ))` | `time_review_2_12_2`, `review_2_12_2_t` (with `s² →p σ²` assumed) |

## Appendix 2.A Asymptotics with fixed regressors (p. 165) — F4

| Source | Claim | Lean |
| --- | --- | --- |
| Assumptions 2.A.1–2.A.2 | | hypotheses of F4 `fixreg_sqrt_n_gbar` |
| Proposition 2.A.1 | conclusions of Proposition 2.5 | CLT step F4 `fixreg_sqrt_n_gbar` (Lindeberg condition derived, corrections 11); the remaining conclusions not restated |

## Appendix 2.B Proof of Proposition 2.10 (pp. 165–168)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.B.1), p. 166 | `√nγ̂ ~ₐ C'√n ḡ`, stacked `gₜ` | `modqG`, `modq_decomp`, `modq_clt_B` (with `A = [Iₚ, −μ'Σ_xx⁻¹]`, `modqA`) |
| p. 167 | `gₜ` is an ergodic stationary m.d.s.; CLT | `modq_mds`, `modq_erg`, `modq_memLp`, `modq_clt` |
| (2.B.2), p. 167 | `E(gⱼₜgₖₜ')` | `modqV`, `modq_cov` |
| p. 168 | `Avar(γ̂) = σ⁴(Iₚ − Φ)` | `modq_AVA` |

## Analytical Exercises (pp. 168–176)

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 1 | `zₙ = n²` w.p. `1/n` | F4 `moments_exercise_2_1` |
| Exercise 2 | Chebychev's WLLN | F4 `modes_chebychev_wlln`, `modes_mean_sq_eq_variance_add` |
| Exercise 3 | Proposition 2.1 for random samples | `exercise_2_3` (part (a); the direct proof (b) is the same chain with F4's laws) |
| Exercise 4 | Proposition 2.4 (`K = 1`) | `prop_2_4` (any `K`) |
| Exercise 5 | `SSR_R − SSR_U = (√nḡ)'S_xx⁻¹R'(RS_xx⁻¹R')⁻¹RS_xx⁻¹(√nḡ)`, `(SSR_R − SSR_U)/s² →d χ²(#r)` | `exercise_2_5_identity` (on `det S_xx ≠ 0`), `exercise_2_5_event` (probability → 1), `exercise_2_5` |
| Exercise 6(a)–(d) | consistency of `α̃`, `α̂ − α̃` formula, `√n(α̂ − α̃) →p 0` | `exercise_2_6_a`, `exercise_2_6_b`, `exercise_2_6_c`, `exercise_2_6_d`, `exercise_2_6` (any `K`) |
| Exercise 7 | `Avar(β̂(V)) ≤ Avar(b)` | `exercise_2_7` (via F1 `loewner_ols_gls` and `exb_psd_of_plim`), `exercise_2_7_S`; `Avar(β̂(V̂)) = Avar(β̂(V))` is the unformalised estimated-`α` result |
| Exercise 8 | (2.9.7) | `exercise_2_8` |
| Exercise 9(a)–(d) | Proposition 2.9 for `p = 1` | `exercise_2_9_a`–`exercise_2_9_d` |
| Exercise 10(a) | MA(2) covariance stationary; `γ₀, γ₁, γ₂`, `γⱼ = 0` (`j ≥ 3`) | `exercise_2_10_a` (`ma2`) |
| Exercise 10(b) | revisions `rₜ₀ = εₜ`, `rₜ₁ = θ₁εₜ₋₁`, `rₜ₂ = θ₂εₜ₋₂`, `rₜⱼ = 0` (`j ≥ 3`) | not formalised: needs the hint's identity `σ(y₋₁, …, yₜ₋ⱼ) = σ(ε₋₁, …, εₜ₋ⱼ)` (the triangular one-to-one map) and conditional expectations of sums of independent terms; not carried out |
| Exercise 10(c) | `Var(√nȳₙ)` | corrected `exercise_2_10_c` (`n ≥ 2`); false for `n = 1`: `exercise_2_10_c_printed_false` (corrections 3) |
| Exercise 10(d) | `√nȳₙ` asymptotically `N(0, σ²(1 + θ₁ + θ₂)²)`, mean `0`, `Avar = γ₀ + 2γ₁ + 2γ₂` | `exercise_2_10_d`, `exercise_2_10_d_avar` (proved directly, not via the false Lemma 2.1; corrections 1) |
| Exercise 11(a)–(g) | Breusch–Godfrey `pF` ≈ modified `Q` | not formalised: (a), (e), (f) are data-matrix identities for the auxiliary regression on `[X ⋮ E]` (lagged residuals), (b)–(d), (g) their limits, which would combine Chapter 1's partitioned regression with `eq_2_10_19` and `prop_2_10_gamma`; not carried out |
| Exercise 12(a)–(e) | Chow test in large samples | not formalised: (c)–(e) need the joint convergence of the two partial sums `n^{−1/2}Σ_{t≤r}` and `n^{−1/2}Σ_{t>r}`, which the book cites (Stock, 1994); with weights depending on `n` this needs a martingale CLT for triangular arrays, which the declared dependencies do not provide (F5 `theorem_14_11` and Meyn–Tweedie `martingale_clt` are for a single stationary sequence); (a), (b), (d) were not carried out separately |
| Empirical and Monte Carlo exercises | | not formalised (empirical) |

## Deferred (proposal decision 6)

| Source | Claim | Status |
| --- | --- | --- |
| Proposition 2.6 | White's test in Hall–Heyde generality | deferred (proposal decision 6) |
