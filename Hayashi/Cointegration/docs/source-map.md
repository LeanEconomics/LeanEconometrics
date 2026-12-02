# Source map: Hayashi Chapter 10, Cointegration

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 10, pp. 623–669. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.Cointegration`; modules are in `HAYCointegration/`. "Ch 9" is
`Hayashi.UnitRoots`, "F5" is `Econometrics.ErgodicStationary`. Departures and printed errors are
in [corrections](corrections.md). The chapter has no propositions and one definition; it names the
Granger representation theorem without proof, and that theorem is proved here.

Dependencies used: Ch 9 (`IsOneSummable`, `psiOne`, `bnAlpha`, `bn_abs_summable`, `eq_9_2_5`,
`exercise_9_7`, `eq_9_2_6_ae`), F5 (`asFilt`, `IsStrictlyStationary`, `stat_comp`, `filtConv`,
`filtInv`, `filt_tsum_conv`, `filt_summable_conv`, `filt_inv_coeff_bound`,
`filt_pow_mul_lt_geom`) and Mathlib (`Matrix.rank`, `Matrix.adjugate`, `PowerSeries`,
`Matrix.PosDef`, `fromBlocks`/`fromRows`/`fromCols`, Bochner integrals).

## §10.1 Cointegrated systems (pp. 624–633)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.1.1) | VMA `u_t = Ψ(L)ε_t` | lag series `Matrix ι ι ℝ⟦X⟧` (`lagCoeff`); pathwise process `vmaPath` |
| (10.1.2) | `ε_t` i.i.d., `E(εε') = Ω` PD | hypotheses (strict stationarity, integrable coordinates; `Ω.PosDef` where used) (corrections 7) |
| (10.1.3), fn 1 | one-summability of a matrix sequence | `LagOneSummable` (Ch 9 `IsOneSummable` entrywise); absolutely summable `lagOneSummable_abs` |
| (10.1.4) | `Ψ(1) ≠ 0` | `lagOne`; hypothesis of `coint_rank_lt` |
| p. 625 | multivariate Prop 6.1(d): `u_t` stationary ergodic | F5 (vector filters, `stat_comp`); not restated |
| (10.1.5) | long-run variance `Ψ(1)ΩΨ(1)'` | the matrix in `coint_lrv_posDef_iff`; `= Σ Γ_j` is F5 `eq_6_5_6`, `vlin_prop_6_8_b` |
| p. 626 | some diagonal element of the LRV is positive | `coint_lrv_diag_pos` (when not cointegrated); general case not stated separately |
| Example 10.1, (10.1.6)–(10.1.8) | `Ψ(1) = [[0, γ], [0, 1]] ≠ 0` | `exPsi1`, `exPsi`, `example_10_1` |
| p. 626 | `γ = 0`: `u₁` is I(−1) | not formalised (remark) |
| (10.1.9)–(10.1.12) | I(1) system `Δy_t = δ + u_t`, levels | hypothesis `hy` of `eq_10_1_16` |
| Example 10.2, (10.1.13) | levels of the bivariate system | `example_10_2_levels` |
| (10.1.14) | `Ψ(L) = Ψ(1) + (1 − L)α(L)`, `α_j = −(Ψ_{j+1} + ⋯)` | `lagBN`, `lagBN_coeff`, `eq_10_1_14`; `α` absolutely summable `lagBN_abs` |
| (10.1.15) | `u_t = Ψ(1)ε_t + η_t − η_{t−1}` | `eq_10_1_15` (a.s., all `t`) |
| (10.1.16) | multivariate BN decomposition | `eq_10_1_16` |
| (10.1.17)–(10.1.18) | `α(L) = −Ψ₁`; common stochastic trend | `example_10_2_alpha`, `example_10_2_trend` |
| (10.1.19)–(10.1.21) | `a'y_t`; stochastic trend eliminated iff `a'Ψ(1) = 0'` | `eq_10_1_19`, `eq_10_1_21` |
| Def 10.1 | cointegration | `IsCointVec` via (10.1.20) (corrections 6) |
| p. 629 | `η_t`, `η₀` asymptotically independent | not formalised (remark) |
| (10.1.22) | `rank Ψ(1) = n − h` | `leftKer`, `cointRank`, `coint_rank_add_leftKer`, `eq_10_1_22` |
| p. 630 | `y₂` not cointegrated iff the rows of `Ψ₂(1)` are linearly independent | `coint_sub_not_iff` |
| (10.1.23)–(10.1.25) | `a'δ = 0`; `δ` in the column space; `rank[δ ⋮ Ψ(1)] = n − h` | `eq_10_1_24`, `eq_10_1_25_mem`, `eq_10_1_25` |
| Example 10.2 (cont.), p. 631 | rank 1; vectors `(c, −cγ)`; `rank[δ ⋮ Ψ(1)] = 1` | `example_10_2_coint`, `example_10_2_rank` |
| p. 631 (`h < n`) | cointegration rank below `n` | `coint_rank_lt` |
| p. 631 | not cointegrated iff LRV PD; each element I(1) | `coint_not_iff_det`, `coint_lrv_posDef_iff`, `coint_not_iff_lrv_posDef`, `coint_lrv_diag_pos`; subsystem `coint_sub_lrv_posDef_iff` |
| fn 6 | equivalence specific to linear processes | not formalised (cited to Phillips 1986) |
| p. 632 | `y₁` cointegrated with `y₂`: `y₂` cointegrated iff `h > 1` | `coint_rest_iff` |
| (10.1.26), p. 632 | stationary VAR in differences is not cointegrated | `eq_10_1_26` |
| RQ 10.1.1 | `y₁ + y₂` is I(1) when `γ = 0` | `review_10_1_1` |
| RQ 10.1.2 | common-trend representation | `review_10_1_2` (corrections 9) |
| RQ 10.1.3 | `Cov(η_t, η₀)`, `Var(a'y_t)` for `η_t = ε_t − ε_{t−1}` | not formalised (open; covariance arithmetic checked by hand in the survey) |
| RQ 10.1.4 | a stationary element gives `h ≥ 1` | `review_10_1_4` |
| RQ 10.1.5 | columns of `AF` are cointegrating vectors | `review_10_1_5` |

## §10.2 Alternative representations (pp. 633–643)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.2.1)–(10.2.4) | normalised cointegrating vector, cointegrating regression (`h = 1`) | `eq_10_2_8` with `κ = Unit`; uniqueness of `γ` (p. 650) `coint_gamma_unique` |
| (10.2.5) | `Δy_{2t} = δ₂ + Ψ₂(L)ε_t` | rows of the VMA (definition) |
| (10.2.6) | `A = [I_h; −Γ]` after reordering (Hamilton) | `eq_10_2_6` (corrections 8) |
| (10.2.7)–(10.2.9) | the `h` cointegrating regressions | `eq_10_2_8` |
| Example 10.3, (10.2.10)–(10.2.11) | triangular representation of Example 10.2 | `example_10_3` |
| (10.2.12) | VAR in levels | `varLag`, `varOne` |
| (10.2.13)–(10.2.14) | `α* = (Φ₁ + 2Φ₂ + ⋯ + pΦ_p)δ + Φ(1)α`, `δ* = Φ(1)δ` | `eq_10_2_13` |
| (10.2.15)–(10.2.17) | `Φ(L)Ψ(L) = (1 − L)I` | first conclusion of `granger_representation`, `granger_var` |
| (10.2.18) | `Φ(1)Ψ(1) = 0` | `eq_10_2_18`, `lag_eval_zero` |
| (10.2.19), fn 8 | Engle–Yoo factorisation `U(L)M(L)V(L)` | deferred (proposal decision 6); not needed for (10.2.20) (corrections 4) |
| p. 637 | `n − h` unit roots are not sufficient (RQ 10.2.4) | `review_10_2_4_not_I1` |
| (10.2.20) | `rank Φ(1) = h` | `eq_10_2_20` (corrections 4) |
| (10.2.21) | reduced rank `Φ(1) = BA'`; non-uniqueness; columns of `A` cointegrating | `eq_10_2_21`, `eq_10_2_21_nonunique`, `eq_10_2_21_coint` |
| (10.2.22)–(10.2.24) | VECM, `ρ = ΣΦ_j`, `ζ_s = −(Φ_{s+1} + ⋯ + Φ_p)` | `vecmZeta`, `vecm_telescope`, `vecm_identity`, `eq_10_2_22`; lag form `vecmLag`, `var_lag_decomp` |
| (10.2.25) | `Δξ_t = −Φ(1)ξ_{t−1} + ⋯ = −BA'ξ_{t−1} + ⋯` | `eq_10_2_25` |
| (10.2.26)–(10.2.28) | VECM in `y_t`, `z_t = A'y_t` | `eq_10_2_27` |
| p. 639 | `A'δ = 0 ⇒ δ* = BA'δ = 0` | `vecm_delta_star` |
| p. 639, fn 9 | role of `y₀`; Johansen Thm 4.2 | Granger representation theorem: `granger_representation`, `granger_var`, auxiliary `gr_factor`, `gr_poly_identity`, `gr_N_coeff_zero`, `gr_N_one_det`, `gr_N_roots`; instance `example_10_4_granger` (corrections 5) |
| Example 10.4, (10.2.29)–(10.2.32) | VAR/VECM of Example 10.2 | `exPhi1`, `example_10_4`, `example_10_4_vecm`, `example_10_4_granger` |
| (10.2.33)–(10.2.34) | Johansen log likelihood | `johansenQ` |
| (10.2.35) | `ζ₀ = −Φ(1)`; reduced rank `ζ₀ = −BA'`; one-to-one mapping | `eq_10_2_35_recover`, `eq_10_2_35_reduced` |
| (10.2.36)–(10.2.38) | VECM form of the likelihood | `eq_10_2_36`, `eq_10_2_37` |
| p. 641 | ML under the rank constraint; LR rank test nonstandard | not formalised (summary only; Johansen's asymptotics deferred) |
| RQ 10.2.1(a) | `Ψ₂(1)` has full row rank | `review_10_2_1_a` |
| RQ 10.2.1(b) | `Ψ*(L)` absolutely summable | `review_10_2_1_b` |
| RQ 10.2.1(c) | `Ψ*₀` not diagonal | `review_10_2_1_c` (corrections 1) |
| RQ 10.2.2 | triangular to VMA | `review_10_2_2` |
| RQ 10.2.3 | alternative `B`, `A` | `review_10_2_3`, `review_10_2_3_counterexample` (corrections 2) |
| RQ 10.2.4 | `|Φ(z)| = (1 − z)²(1 − ρz)`; roots; not I(1) | `rq4Phi`, `review_10_2_4_det`, `review_10_2_4_roots`, `review_10_2_4_rho_zero`, `review_10_2_4_not_I1` (corrections 3); the VMA of `Δ²y_t` (I(2)) not stated separately |

## §10.3 Testing the null of no cointegration (pp. 643–650)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.3.1)–(10.3.3) | Engle–Granger regression, residual ADF, lag rate | not formalised (asymptotics cited: Phillips 1986, Phillips–Ouliaris 1990, Hansen 1992a) |
| p. 644 | spurious regression | not formalised (cited, Phillips 1986) |
| fn 13 | trends of several regressors combine into one | not formalised (one-line algebra) |
| Table 10.1, Example 10.5, (10.3.4) | critical values, consumption–income | empirical, out of scope |
| RQ 10.3.1 | compare table entries | not a theorem (table lookup) |

## §10.4 Inference on cointegrating vectors (pp. 650–659)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.4.1) | triangular form, `h = 1` | `eq_10_2_8`; uniqueness of `γ` `coint_gamma_unique` |
| p. 651, fn 17 | SOLS superconsistency (rates `T`, `T^{3/2}`) | not formalised (open: needs the FCLT for `Σy_{2t}z*_t`; cited to Phillips–Durlauf, Stock, Hansen) |
| (10.4.2)–(10.4.3) | `Cov(y_{2t}, z*_t) = Cov(u_{2t}, z*_t)` | `eq_10_4_3` |
| (10.4.4) | projection error `v_t` uncorrelated with `u_{2t}` | `eq_10_4_4` |
| (10.4.5) | augmented cointegrating regression | `eq_10_4_5` |
| (10.4.6)–(10.4.7) | strict exogeneity of `Δy_{2s}` and of `y_{2s}` | `eq_10_4_6`, `eq_10_4_7` |
| (10.4.8) | `t̃` asymptotically equivalent to the `t`-value | not formalised (asymptotic argument sketched in the book) |
| p. 653–654 | `t̃ | (y₂) ~ N(0, 1)` under joint normality | not formalised (open: conditional Gaussian argument) |
| (10.4.9)–(10.4.11) | leads/lags projection; DOLS regression | `eq_10_4_11`; strict exogeneity `eq_10_4_7` |
| (10.4.12)–(10.4.13) | `X'VX/T²`; rescaled `t̃` | not formalised (Phillips 1988 cited) |
| (10.4.14)–(10.4.15) | rescaled `t`-value and standard error | `eq_10_4_15` |
| (10.4.16)–(10.4.17) | AR fit to residuals; `λ̂_v² = σ̂²/(1 − Σφ̂_j)²` | the VARHAC formula with `n = 1`: F5 `varhacS`, `varhac_psi_sum_mul`, `varhac_lrv` (not restated) |
| (10.4.18)–(10.4.19), results 1–3 | general DOLS (Saikkonen, Stock–Watson) | deferred (asymptotics cited, not proved in the book) |
| p. 657 | DGLS asymptotically equivalent to DOLS | not formalised (cited) |
| RQ 10.4.1 | why `t` is `N(0, 1)` here and not in (9.4.6) | explanatory; the strict-exogeneity part is `eq_10_4_7` |

## §10.5 Application: money demand (pp. 659–667)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.5.1)–(10.5.5), Tables 10.2–10.4, Figures 10.2–10.3, Empirical Exercises | data and estimates | empirical, out of scope |
