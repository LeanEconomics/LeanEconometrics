# Source map: Hayashi Chapter 3, Single-Equation GMM

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 3, pp. 186–257. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.SingleEquationGMM`; modules are in `HAYSingleEquationGMM/`. "F1" is
`Econometrics.MatrixAlgebra`, "F3" `Econometrics.SamplingDistributions`, "F4"
`Econometrics.Asymptotics`, "F5" `Econometrics.ErgodicStationary`, "F6"
`Econometrics.ExtremumEstimators`, "Ch 1" `Hayashi.FiniteSampleOLS`, "Ch 2"
`Hayashi.LargeSampleTheory`. Departures and printed errors are in [corrections](corrections.md).

Sample convention: observations `i = 0, …, n − 1` (the book's `1, …, n`); the data are
`(yᵢ, zᵢ, xᵢ)` with `zᵢ ∈ EuclideanSpace ℝ l` (`L` regressors) and `xᵢ ∈ EuclideanSpace ℝ k`
(`K` instruments), for arbitrary finite index types `k`, `l`. The GMM estimator is
`gmmCoef A W b = (A'WA)⁻¹A'Wb` evaluated at `A = S_xz`, `W = Ŵ`, `b = s_xy` (`gmmEst`); Lean's
inverse of a singular matrix is `0`, so it is defined in every sample.

## §3.1 Endogeneity bias: Working's example (pp. 186–193) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1.2)–(3.1.3), p. 187 | reduced form for the equilibrium price | `eq_3_1_3` |
| (3.1.4), p. 188 | `Cov(pᵢ, uᵢ)`, `Cov(pᵢ, vᵢ)` | `eq_3_1_4` |
| (3.1.6), p. 188 | `Cov(pᵢ, qᵢ) = α₁Var(pᵢ) + Cov(pᵢ, uᵢ)` | `eq_3_1_6` |
| (3.1.7)–(3.1.8), p. 188 | endogeneity (simultaneity) bias of OLS for demand and supply slopes | `eq_3_1_7`, `eq_3_1_8` |
| (3.1.9), p. 189 | plim of OLS as a weighted average of `α₁`, `β₁` | `review_3_1_3` |
| (3.1.10a)–(3.1.12), pp. 189–191 | observable supply shifter, `Cov(xᵢ, pᵢ)`, `α₁ = Cov(xᵢ, qᵢ)/Cov(xᵢ, pᵢ)` | `eq_3_1_11` |
| (3.1.12) as an IV estimator | ratio of sample covariances | `review_3_4_1` |
| RQ 3.1.1, p. 192 | without `Cov(u, v) = 0`, sign of `Cov(pᵢ, uᵢ)`; instance | `review_3_1_1`, `review_3_1_1_instance` |
| RQ 3.1.2, p. 193 | the intercept is biased too | `review_3_1_2` |
| RQ 3.1.3, p. 193 | derive (3.1.9) | `review_3_1_3` |
| RQ 3.1.4, p. 193 | (3.1.11) without `Cov(uᵢ, ζᵢ) = 0` | `review_3_1_4` |
| covariance algebra | linearity lemmas | `endog_cov_lin`, `endog_cov_lin'`, `endog_cov_lin2` |

## §3.2 More examples (pp. 193–198) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.2.1)–(3.2.2), p. 194 | Haavelmo: bias of OLS for the MPC | `eq_3_2_2` |
| (3.2.3) and instruments, p. 194 | rank condition with `(1, Iᵢ)` | `review_3_3_1` |
| (3.2.4)–(3.2.8), p. 195 | Friedman's PIH: errors-in-variables bias | `eq_3_2_8` |
| (3.2.9)–(3.2.10), pp. 195–196 | IV recovers `k` | `eq_3_2_9` |
| (3.2.11)–(3.2.12), p. 197 | labour demand solves the FOC | `eq_3_2_12` |
| (3.2.13)–(3.2.14), p. 197 | log labour demand | `eq_3_2_14` |
| RQ 3.2.1, p. 197 | slope of `Cᵢ` on `(1, Yᵢ)` | `review_3_2_1` |
| RQ 3.2.2, p. 197 | `plim φ̂₁ = 1` | `review_3_2_2` |
| RQ 3.2.3, pp. 197–198 | firm observes `vᵢ`: exact linear relation | `review_3_2_3` |

## §3.3 The general formulation (pp. 198–204) — `Setup`, `Identification`, `Transform`, `Instance`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumptions 3.1–3.4, pp. 198–200 | linearity, ergodic stationarity, orthogonality, rank | `GMMAssumptions` |
| Assumption 3.5, p. 203 | `gᵢ` m.d.s. with nonsingular `S` | `Assumption35` |
| Assumption 3.6, p. 212 | finite fourth moments | `Assumption36` |
| Assumption 3.7, p. 226 | conditional homoskedasticity | `Assumption37` |
| instances | 3.1–3.7 jointly satisfiable, over-identified (`K = 2 > L = 1`, endogenous regressor); just identified; subset of instruments for Prop 3.7 | `ginst_over`, `ginst_just`, `ginst_over_subset` |
| (3.3.1)–(3.3.2), p. 201 | `gᵢ = xᵢεᵢ` | `gmmG`, `gset_integral_g` |
| (3.3.3)–(3.3.4), p. 201 | orthogonality as `Σ_xzδ = σ_xy` | `eq_3_3_4` |
| p. 202 (Searle) | unique solution iff full column rank; identification iff Assumption 3.4 | `ident_unique_iff`, `ident_identified_iff` |
| (3.3.5), p. 202 | order condition `K ≥ L` | `eq_3_3_5` |
| p. 202 | `S` finite, `ḡ` CLT (key observations) | `gset_plim_sxz`, `gset_plim_gbar`, `gset_clt` (F5 `theorem_14_11`) |
| RQ 3.3.1, p. 203 | demand and supply equations identified | `review_3_3_1`, `review_3_3_1_supply` |
| RQ 3.3.2, p. 203 | wage equation, `K ≥ L` | `review_3_3_2` |
| RQ 3.3.3, p. 203 | production function: infinitely many solutions | `review_3_3_3` |
| RQ 3.3.4, p. 203 | §3.2 examples as special cases | `review_3_3_1` (Haavelmo), `review_3_3_4_pih` |
| RQ 3.3.5, p. 204 | `rank Σ_xz = rank [Σ_xz ⋮ σ_xy]` | `review_3_3_5` |
| RQ 3.3.6, p. 204 | irrelevant instruments keep the rank | `review_3_3_6` |
| RQ 3.3.7, p. 204 | linearly dependent instruments: `S` singular, rank may hold | `review_3_3_7`, `review_3_3_7_example` |
| RQ 3.3.8, p. 204 | linear combinations `Axᵢ` satisfy 3.1–3.6 | `review_3_3_8`, `trans_assumption35`, `trans_assumption36` (with `trans_*`) |
| RQ 3.3.9, p. 204 | `zᵢ = xᵢ` gives the regression model of Ch 2 | `review_3_3_9` |

## §3.4 GMM defined (pp. 204–208) — `Setup`, `GMMAlgebra`, `Asymptotics`, `Identification`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.4.1)–(3.4.2), p. 205 | `gₙ(δ̃) = s_xy − S_xzδ̃` | `gnG`, `eq_3_4_2` |
| (3.4.3)–(3.4.4), pp. 205–206 | just identified: IV estimator `S_xz⁻¹s_xy` | `eq_3_4_4` |
| Definition 3.1, (3.4.5)–(3.4.6), p. 206 | `J(δ̃, Ŵ)` and the GMM estimator | `jStat`, `gmmJ`, `gmmEst` |
| (3.4.7)–(3.4.8), p. 207 | FOC, closed form, unique minimiser | `eq_3_4_7`, `galg_foc_unique`, `eq_3_4_8`, `galg_argmin_unique` |
| p. 207 | `S_xz'ŴS_xz` nonsingular with probability → 1 | `review_3_4_5` |
| (3.4.9)–(3.4.11), p. 207 | sampling error | `eq_3_4_9`, `eq_3_4_11`, `galg_gmmEst_sub` |
| RQ 3.4.1, p. 207 | (3.1.12) is the IV estimator | `review_3_4_1` |
| RQ 3.4.2, p. 207 | just identified: minimised `J = 0` | `galg_just_identified_J` |
| RQ 3.4.3–3.4.4, pp. 207–208 | sample system need not be solvable; flawed argument | `review_3_4_3` |
| RQ 3.4.5, p. 208 | singular `W` with `Σ'WΣ` nonsingular | `review_3_4_5` |

## §3.5 Large-sample properties of GMM (pp. 208–217) — `Asymptotics`, `EstimatingS`, `Testing`, `Efficiency`, `Transform`, `TwoSLS`

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 3.1 (a)–(c), p. 209 | consistency, asymptotic normality, consistent Avar | `prop_3_1_a`, `prop_3_1_b`, `prop_3_1_c` |
| (3.5.1)–(3.5.3), pp. 209–210 | sandwich and its derivation | `sandwich`, `gasy_MSM`, `eq_3_5_3` |
| Proposition 3.2, p. 210 | consistency of `(1/n)Σε̂ᵢ²` | `prop_3_2` (corollary of Ch 2 `ols_review_2_3_5`) |
| (3.5.4)–(3.5.6), footnote 10, p. 210 | residual algebra; Cauchy–Schwarz | `eq_3_5_4`, `eq_3_5_5`, `eq_3_5_6`, `gestS_integrable_zε` |
| Proposition 3.3 (a)–(c), p. 211 | robust `t`, Wald, nonlinear Wald | `prop_3_3_a`, `prop_3_3_b`, `prop_3_3_c` (general: `gtest_t`, `gtest_wald`, `gtest_wald_nl`) |
| (3.5.7)–(3.5.9), p. 211 | the statistics | `tStat`, `waldLin`, `waldNLin` |
| Assumption 3.6, Proposition 3.4, p. 212 | `Ŝ →p S` | `prop_3_4` |
| (3.5.10), p. 212 | `Ŝ` | `sHatG`, `gestS_entry` |
| Proposition 3.5, (3.5.11), pp. 212–213 | efficient weight `S⁻¹` | `prop_3_5`, `eq_3_5_11` (F1 `loewner_sandwich`) |
| footnote 11, p. 212 | efficiency iff `Σ'W = CΣ'S⁻¹` | `footnote_11_suff`, `footnote_11_nec` |
| (3.5.12)–(3.5.16), p. 213 | efficient GMM, Avar, `t`, Wald | `eq_3_5_13`, `eq_3_5_14`, `eq_3_5_15`, `eq_3_5_16` |
| two-step efficient GMM, p. 213 | procedure is efficient | `gEff_two_step` |
| p. 214 | consistency of the `t`-test | `gtest_gmm_t_consistent`, `gtest_t_consistent` |
| (3.5.17)–(3.5.20), p. 214 | local alternatives, power | `eq_3_5_20`, `gtest_mu_antitone` |
| RQ 3.5.1, p. 215 | Ch 2 results as special cases | `review_3_5_1` |
| RQ 3.5.2, p. 215 | singular `W` | `review_3_5_2` |
| RQ 3.5.3, p. 215 | asymptotically equivalent `Ŵ` | `review_3_5_3` |
| RQ 3.5.4, p. 216 | three-step GMM | `review_3_5_4` |
| RQ 3.5.5, p. 216 | efficient GMM ≠ OLS (numeric counterexample) | `review_3_5_5` |
| RQ 3.5.6, p. 216 | data-matrix form with `B = diag(ε̂ᵢ²)` | `review_3_5_6` (Ch 2 `eq_2_5_1'`) |
| RQ 3.5.7, p. 216 | efficient GMM is FGLS | `review_3_5_7`, `tsls_gmmCoef_gls` |
| RQ 3.5.8, pp. 216–217 | linear combination of orthogonality conditions | `review_3_5_8_a`, `review_3_5_8_b` |

## §3.6 Testing overidentifying restrictions (pp. 217–221) — `JTest`, `CTest`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.6.1), p. 217 | `J(δ, Ŝ⁻¹) →d χ²(K)` | `eq_3_6_1` |
| Proposition 3.6, p. 217 | Hansen's `J →d χ²(K − L)` | `prop_3_6` (F3 `gq_quadForm_idempotent`) |
| (3.6.2), p. 218 | `√n gₙ(δ̂) = B̂√nḡ` | `eq_3_6_2` |
| (3.6.3)–(3.6.10), pp. 218–220 | subsets of instruments; `C = J − J₁` | `cStat`, `trans_*` |
| Proposition 3.7, p. 220 | `C →d χ²(K − K₁)` | `prop_3_7` |
| p. 220 | `C ≥ 0` with the same `Ŝ` | `exercise_3_7_d` |
| RQ 3.6.1, p. 221 | two different consistent `Ŝ` | `review_3_6_1` |
| RQ 3.6.2, p. 221 | `J = n s_xy'Ŝ⁻¹(s_xy − S_xzδ̂)` | `review_3_6_2` |
| RQ 3.6.3, p. 221 | degrees of freedom of `C` ≤ `K − L` | `review_3_6_3` |
| RQ 3.6.4, p. 221 | `K₁ = L`: `J₁ = 0`, `C = J` | `review_3_6_4`, `ctest_bMat_zero` |

## §3.7 Hypothesis testing by the LR principle (pp. 222–225) — `LRTest`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.7.1)–(3.7.2), p. 222 | restricted estimator, `LR` | `rCoef`, `lrStat`, `lrGMM` |
| Proposition 3.8 (c), p. 222 | `LR = W` numerically (linear) | `prop_3_8_c` |
| Proposition 3.8 (a)–(b), linear `Rδ = r` | `LR →d χ²(#r)`, `LR − W →p 0` | `prop_3_8_a_linear`, `prop_3_8_b_linear` |
| Proposition 3.8 (a)–(b), nonlinear `a(δ) = 0` | — | not formalised: the book defers the proof to §7.4 and it needs the constrained nonlinear GMM estimator, which no dependency provides (F6's GMM results are unconstrained) |
| (3.7.3), p. 224 | just identified: `LR = J(δ̄)` | `eq_3_7_3` |
| (3.7.4)–(3.7.6), pp. 224–225 | variable addition test | `lrt_variable_addition`, `lrt_jStat_comp` |
| RQ 3.7.1, p. 225 | LR for the regression model | `review_3_7_1` |
| RQ 3.7.2, p. 225 | choice of `Ŝ` in the variable addition test | `review_3_7_2` |

## §3.8 Implications of conditional homoskedasticity (pp. 225–235) — `Homoskedasticity`, `TwoSLS`, `Hausman`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.8.1), p. 226 | `S = σ²Σ_xx` | `eq_3_8_1`, `homo3_sigmaXX_det` |
| (3.8.2), p. 226 | `Ŝ = σ̂²S_xx` consistent | `sHomG`, `eq_3_8_2` |
| (3.8.3), p. 226 | efficient GMM = 2SLS | `tsls`, `eq_3_8_3`, `homo3_gmmCoef_smul` |
| (3.8.3′), p. 230 | data form `(Z'PZ)⁻¹Z'Py` | `eq_3_8_3'`, `tsls_gmmCoef_scale` |
| (3.8.4)–(3.8.6), p. 227 | Avar of 2SLS and its estimate | `eq_3_8_4`, `avarTsls`, `sig2` |
| (3.8.7)–(3.8.8), p. 227 | `t` and Wald for 2SLS | `prop_3_9_c_t`, `prop_3_9_c_wald` |
| (3.8.9)–(3.8.10), (3.8.10′), pp. 227–230 | Sargan's statistic | `eq_3_8_9`, `sargan`, `homo3_sargan_eq`, `review_3_8_6` |
| Proposition 3.9 (a)–(d), p. 228 | 2SLS: consistency, normality, efficiency; Avar; `t`/Wald; Sargan `χ²(K − L)` | `prop_3_9_a`, `prop_3_9_a_efficient`, `prop_3_9_b`, `prop_3_9_c_t`, `prop_3_9_c_wald`, `prop_3_9_d` |
| (3.8.11), p. 228 | `LR` for 2SLS | `eq_3_8_11` |
| (3.8.12)–(3.8.13), p. 231 | 2SLS as IV with `Ẑ = PZ`; two regressions | `eq_3_8_12`, `tsls_two_regressions`, `tsls_second_stage_resid` |
| p. 231 | predetermined regressors are their own fitted values | `tsls_predetermined` |
| (3.8.14), p. 232 | `J` as a difference in SSR when `PZ = Z`; 2SLS = OLS | `eq_3_8_14`, `tsls_ols` |
| (3.8.15)–(3.8.17), p. 232 | `C` as a difference of two Sargan statistics, nonnegative | special case of `cStat`, `exercise_3_7_d` and `prop_3_7` with `Ŝ = σ̂²S_xx` (not restated in data form) |
| (3.8.18), p. 233 | `Avar(δ̄ − δ̂) = Avar(δ̄) − Avar(δ̂)` | `eq_3_8_18` |
| (3.8.19)–(3.8.20), p. 233 | consistent Avar estimates | `prop_3_9_b` (for `x_{i1}`: the same theorem with `F'xᵢ`) |
| (3.8.21), p. 233 | `(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹ ≥ 0` | `eq_3_8_21` |
| (3.8.22), p. 233 | `H` invariant to the generalized inverse | `tsls_ginv_invariant` (for vectors in the range); that `δ̄ − δ̂` lies in that range is not formalised (stated without proof, Hausman–Taylor 1980) |
| p. 233–234 | `H →d χ²(min(K − K₁, L − s))`; `H = C` when `K − K₁ ≤ L − s` | not formalised: stated without proof, citing Hausman–Taylor (1980) and Newey (1985) |
| p. 234 | tests of conditional homoskedasticity and serial correlation | not formalised: discursive, no claim derived (White 1982) |
| RQ 3.8.1, p. 235 | two-step GMM under homoskedasticity | `review_3_8_1` |
| RQ 3.8.2, p. 235 | 2SLS without homoskedasticity | `review_3_8_2` |
| RQ 3.8.3, p. 235 | 2SLS as GLS | `review_3_8_3` (Ch 1 `glsCoef`) |
| RQ 3.8.4, p. 235 | two cases of asymptotic equivalence | `review_3_8_4_homo`, `review_3_8_4_just` |
| RQ 3.8.5, p. 235 | just identified: 2SLS = IV | `review_3_8_5` |
| RQ 3.8.6, p. 235 | Sargan = `nR²_uc` | `review_3_8_6` (Ch 1 `alg_rsqUc_proj`) |
| RQ 3.8.7, p. 235 | without homoskedasticity, efficient GMM ≠ OLS | `review_3_5_5`, with `tsls_ols` for the homoskedastic case |

## §3.9 Application: returns from schooling (pp. 236–243) — `Examples`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.9.1)–(3.9.3), p. 238 | omitted variable bias | `eq_3_9_3` |
| (3.9.4)–(3.9.7), pp. 239–242 | errors in variables with IQ as a proxy | `eq_3_9_7` |
| RQ 3.9.1, p. 243 | list the assumptions of the section | not formalised: a request to list assumptions, no claim |
| RQ 3.9.2, p. 243 | `IQᵢ = φ + πAᵢ + ηᵢ` | `review_3_9_2` |
| Tables 3.1–3.3, estimates, discussion | empirical results | not formalised (empirical) |

## Analytical exercises (pp. 244–250)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 1, p. 244 | symmetric idempotent ⇒ PSD | `exercise_3_1` (F1 `idem_posSemidef`) |
| Ex 2 (a)–(d), pp. 244–245 | proof of Proposition 3.4 (any `K`, `L`) | `exercise_3_2_a`, `exercise_3_2_b`, `exercise_3_2_c`, `exercise_3_2_d`, `gestS_entry` |
| Ex 3 (a)–(b), p. 245 | proof of (3.5.11) | `gEff_exists_C`, `exercise_3_3_a`, `exercise_3_3_b`, `exercise_3_3` |
| Ex 4, pp. 245–246 | OLS vs efficient GMM | `exercise_3_4` |
| Ex 5 (a)–(d), p. 246 | proof of Proposition 3.6 | `exercise_3_5_a`, `exercise_3_5_b`, `exercise_3_5_c`, `exercise_3_5_d` |
| Ex 6, p. 246 | `J = n s_xy'B̂'Ŝ⁻¹B̂s_xy` | `exercise_3_6` |
| Ex 7 (a)–(j), pp. 246–247 | proof of Proposition 3.7 | `exercise_3_7_a`, `exercise_3_7_c`, `exercise_3_7_d` (d, i, j), `ctest_algebra` (e–g, j), `prop_3_7` (h); (b) is Ex 5(b) for `x_{i1}` (`exercise_3_5_b`) |
| Ex 8 (a)–(c), p. 248 | `LR = W` | `exercise_3_8_a`, `exercise_3_8_b`, `exercise_3_8_c` |
| Ex 9 (a)–(c), pp. 248–249 | GMM Hausman principle | `exercise_3_9_a`, `exercise_3_9_b`, `exercise_3_9_c`, `exercise_3_9_c_law` |
| Ex 10 (a)–(f), pp. 249–250 | weak instruments (Staiger–Stock) | `exercise_3_10_a` … `exercise_3_10_f`, `exercise_3_10_e_printed`, `weak_instance` |
| Empirical exercises, pp. 250–254 | data work | not formalised (empirical) |
