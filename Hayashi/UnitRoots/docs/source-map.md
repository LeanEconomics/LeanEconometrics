# Source map: Hayashi Chapter 9, Unit-Root Econometrics

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 9, pp. 557–622. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.UnitRoots`; modules are in `HAYUnitRoots/`. "F4" is
`Econometrics.Asymptotics`, "F5" is `Econometrics.ErgodicStationary`, "MT" is Meyn–Tweedie's
`MeynTweedie.LimitTheorems` (DynamicProgramming `StochasticStability/LimitTheorems`).
Departures and printed errors are in [corrections](corrections.md).

## §9.1 Modeling trends (pp. 557–563)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.1.1), p. 558 | I(0): `δ + u_t`, `u` zero-mean stationary with positive long-run variance | not a separate predicate: all results use the linear I(0) class of Definition 9.2 (`IsOneSummable`, `psiOne`, F5 `asFilt`) |
| fn 1, p. 558 | `u_t = d_t ε_t` is not stationary although trendless | `trends_footnote_1` |
| (9.1.2) | difference operator, `Δ²` | `trendsDiff`, `eq_9_1_2` |
| Def 9.1 | I(d) | definition (text); the I(1) case is the setting of every result below; not a separate predicate |
| (9.1.3), RQ 9.1.1 | `v = Δε` has zero long-run variance; `Δu` covariance stationary | `review_9_1_1`, `review_9_1_1_autocov` |
| (9.1.4) | I(1) in levels `ξ_t = ξ_0 + δt + Σu_s` | `eq_9_1_4` |
| (9.1.5) | unit-root AR model | definition (text) |
| (9.1.6)–(9.1.8) | AR(1) with trend; `E(z_{t+s} \| ·) = ρ^s z_t` | `eq_9_1_8_iter`, `eq_9_1_8` (corrections 15) |
| (9.1.9) | forecast of `y_{t+s}` | `eq_9_1_9` |
| (9.1.10)–(9.1.11) | mean-square convergence to the trend (`|ρ| < 1`; `δ = 0` gives the mean) | `eq_9_1_10` |
| (9.1.12)–(9.1.13) | `ρ = 1`: random walk with drift, forecast `δs + y_t` | `eq_9_1_4`, `eq_9_1_13` |
| fn 2 | mean reversion of linear stationary processes | not formalised (cited to Hamilton) |
| (9.1.14) | regression on an I(1) regressor | narrative; Chapter 10 |
| "Which should be the null" | narrative | not formalised |

## §9.2 Tools for unit-root econometrics (pp. 563–572)

| Source | Claim | Lean |
| --- | --- | --- |
| Def 9.2, (9.2.1)–(9.2.3) | linear I(0): `u = ψ(L)ε`, i.i.d. white noise, one-summability, `ψ(1) ≠ 0` | F5 `asFilt`, `IsWhiteNoise`; `IsOneSummable`, `psiOne`; instance `li1_instance` |
| p. 564 | one-summable ⇒ absolutely summable; stationary ergodic (Prop 6.1(c),(d)) | `bn_abs_summable`; F5 `prop_6_1_d`, `theorem_14_6` |
| (9.2.4) | `λ² = γ₀ + 2Σγ_j = σ²ψ(1)²` | F5 `lclt_lrv_identity`, `review_6_5_2`; `λ = ψ(1)σ` in `fclt_linearI1`, `prop_9_2` |
| (9.2.5) | `ψ(L) = ψ(1) + Δα(L)`, `α_j = −(ψ_{j+1} + ⋯)` | `bnAlpha`, `eq_9_2_5` |
| p. 565 / AE 7 | `α(L)` absolutely summable | `exercise_9_7` |
| (9.2.6) | `u_t = ψ(1)ε_t + η_t − η_{t−1}` | `bn_series_eq`, `eq_9_2_6`, `eq_9_2_6_ae` |
| (9.2.7), Prop 9.1 | Beveridge–Nelson decomposition; `η` stationary ergodic | `prop_9_1`, `prop_9_1_eta`, `eq_9_2_7` |
| fn 4 | Hall–Heyde Theorem 5.4 | not formalised (cited) |
| (9.2.8)–(9.2.9) | `ξ_t/√t` dominated by the stochastic trend | `fclt_linearI1` (remainder `max_{t≤T}|η_t| = o_p(√T)`); CLT part F5 `prop_6_9` (`review_9_2_2`) |
| p. 566 | drift: `ξ_t/t →p δ` | not formalised (narrative) |
| (9.2.10)–(9.2.11) | stationary ARMA with `θ(1) ≠ 0` is linear I(0) (geometric bound ⇒ one-summable) | `eq_9_2_11`; F5 `prop_6_4_a`, `prop_6_5_a` |
| (9.2.12)–(9.2.13) | ARIMA(p, d, q): `φ*(z)` has a `d`-fold unit root | not formalised |
| Def 9.3 | standard Wiener process | MT `wienerMeasure`, `brownian`; `def_9_3_zero`, `def_9_3_increment`, `def_9_3_one`, `def_9_3_continuous` (corrections 6) |
| Fig 9.2, p. 568 | FCLT illustration; "the FCLT" | figure not formalised; `fclt_iid` (Donsker, from MT `theorem_D_6_4_identDistrib`) |
| (9.2.14) | demeaned series | `demeanSeq`; RQ 9.2.4 `demeanSeq_add_const` |
| (9.2.15) | demeaned Wiener process | `demeanPath`, `wInt_demeanPath`, `wSqInt_demeanPath` |
| (9.2.16) | detrended series (OLS on `(1, t)`) | `trendSlope`, `trendIntercept`, `detrendSeq`, `detrend_normal_one`, `detrend_normal_t` |
| (9.2.17) | detrended Wiener process, `a = ∫(4 − 6s)W`, `d = ∫(−6 + 12s)W` | `detrendA`, `detrendD`, `detrendA_eq`, `detrendD_eq`, `detrendPath`, `wInt_detrendPath`, `wLinInt_detrendPath`, `wSqInt_detrendPath` |
| p. 570 | `a`, `d` are the limits of `α̂`, `δ̂` (spurious detrending, Phillips–Durlauf) | not formalised (cited); `a`, `d` shown to be the `L²` projection coefficients |
| **Prop 9.2** (a)–(f), joint | limits of `T⁻²Σξ²_{t−1}`, `T⁻¹ΣΔξ_tξ_{t−1}` and demeaned/detrended versions | `prop_9_2` (linear I(1)); `prop_9_2_of_fclt` (from FCLT + LLN), `prop92_base_of_fclt`, `prop92Stats_eq_map`, `prop92Map_limit`, `p92_baseStats_sub_le`; random walk `prop_9_2_randomWalk` |
| (9.2.18) | `E Σ ξ²_{t−1} = σ²T(T−1)/2` | `eq_9_2_18`, `eq_9_2_18_initial` (corrections 2) |
| (9.2.19) | `W(1)² ~ χ²(1)` | `eq_9_2_19` (corrections 12) |
| p. 572 | proof of Prop 9.2 "rather mechanical application of the FCLT" (Stock 1994) | the proof above; `psum_riemann_bound`, `psum_wInt_sub`, `psum_wLinInt_sub`, `psum_wSqInt_sub`, `fclt_I1`, `fclt_linearI1`, `li1_incrSq` |
| RQ 9.2.1 | BN for `1 + ψ₁L` and `(1 − φL)⁻¹` | `review_9_2_1_ma1`, `review_9_2_1_ar1` |
| RQ 9.2.2 | Prop 6.9 from BN under one-summability | `review_9_2_2` (F5 `prop_6_9`) |
| RQ 9.2.3 | `η` of `ψ₀ε_t − 2ε_{t−1} + ε_{t−2}` has zero LRV | `review_9_2_3` |
| RQ 9.2.4 | `ξ_0` does not affect `ξ^μ` | `demeanSeq_add_const` |
| RQ 9.2.5 | `α + δt` does not affect `ξ^τ` | `detrendSeq_add_trend` |

## §9.3 Dickey–Fuller tests (pp. 573–585)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.3.1) | AR(1) model | definition (text) |
| (9.3.2) | `ρ̂ − 1 = ΣΔy y_{−1}/Σy²_{−1}` | `dfRho`, `eq_9_3_2` |
| (9.3.3) | `T(ρ̂ − 1) = w_{1T}/w_{2T}` | `eq_9_3_3` |
| (9.3.4)–(9.3.6) | joint limits, `DF_ρ` | `prop_9_2_randomWalk`, `df_rho_of_fclt`, `dfRhoLimit`, `prop_9_3_rho` |
| (9.3.7)–(9.3.8) | `t`-value, `s²` | `dfT`, `dfS2`, `eq_9_3_7`, `df_s2_eq` |
| (9.3.9) | `DF_t` | `dfTLimit`, `df_t_of_fclt`, `prop_9_3_t` |
| **Prop 9.3** | DF `ρ` and `t` tests, no intercept | `prop_9_3_rho`, `prop_9_3_t`; general I(1): `df_rho_of_fclt`, `df_t_of_fclt` |
| Tables 9.1–9.2, Fig 9.3 | Monte Carlo critical values | out of scope |
| (9.3.10)–(9.3.12) | intercept model, `α* = (1 − ρ)α` | `eq_9_3_12` |
| p. 579 | `ρ̂^μ`, `t^μ` do not depend on `α` | `dfRhoMu_add_const`, `dfTMu_add_const` |
| (9.3.13)–(9.3.14) | `DF^μ_ρ`, `DF^μ_t` | `dfRhoMuLimit`, `dfTMuLimit` |
| **Prop 9.4** | DF tests with intercept | `prop_9_4_rho`, `prop_9_4_t`; general I(1): `df_rhoMu_of_fclt`, `df_tMu_of_fclt`; OLS: `dfRhoMu`, `dfAlphaMu`, `dfMu_normal_one`, `dfMu_normal_y` (corrections 10) |
| Example 9.1 | yen/dollar | empirical, not formalised |
| (9.3.15)–(9.3.18) | trend model, `α* = (1−ρ)α + ρδ`, `δ* = (1−ρ)δ` | `eq_9_3_18` |
| (9.3.19)–(9.3.20) | `DF^τ_ρ`, `DF^τ_t` | `dfRhoTauLimit`, `dfTTauLimit` |
| **Prop 9.5** | DF tests with trend, with or without drift | `prop_9_5_rho`, `prop_9_5_t`; general I(1): `df_rhoTau_of_fclt`, `df_tTau_of_fclt`; OLS: `dfRhoTau`, `dfResidTau`, `dfTau_normal_one`, `dfTau_normal_y` |
| p. 583 | numerical invariance to `(α, δ)` | `dfRhoTau_add_trend`, `dfResidTau_add_trend`, `dfTTau_add_trend` |
| RQ 9.3.1 | superconsistency | `review_9_3_1` |
| RQ 9.3.2 | `T(ρ̂ − 1) ⇒ ½(W(1)² − γ₀/λ²)/∫W²` | `review_9_3_2`, `df_rho_of_fclt` |
| RQ 9.3.3 | `s² →p γ₀` | `review_9_3_3` |
| RQ 9.3.4 | which `t` distribution | `review_9_3_4` (identity), `prop_9_3_t` |
| RQ 9.3.5(a) | `plim T(ρ̂ − 1) = −∞` under I(0) | `review_9_3_5_a` (almost surely) |
| RQ 9.3.5(b) | DF `t` consistent; `s →` a positive number | `review_9_3_5_b` (almost surely, with `|γ₁| < γ₀`, corrections 13), `rq_sqrt_mul_atBot` |
| RQ 9.3.6 | `y_0` does not affect `ρ̂^μ`, `t^μ` when `ρ = 1`; does when `ρ < 1` | `review_9_3_6`, `review_9_3_6_counterexample` |
| RQ 9.3.7 | Sargan–Bhargava | `sbStat`, `dwStat`, `review_9_3_7_a`, `review_9_3_7_a_false` (corrections 1), `review_9_3_7_b`, `review_9_3_7_c` |

## §9.4 Augmented Dickey–Fuller tests (pp. 585–601)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.4.1)–(9.4.3) | ARIMA(p, 1, 0) null; augmented autoregression | definitions (text) |
| (9.4.4)–(9.4.5) | augmented form = AR(p+1), `ρ = Σφ`, `ζ_j = −Σ_{i>j}φ_i` | `adfZeta`, `eq_9_4_5`, `eq_9_4_5_recover` |
| (9.4.6)–(9.4.9) | `p = 1` regression, sampling error | definitions (text) |
| (9.4.10)–(9.4.11) | `Υ_T(b − β) = A_T⁻¹c_T` | `eq_9_4_10` |
| (9.4.12)–(9.4.13) | `Υ_T = diag(T, √T)`, entries of `A_T` | `eq_9_4_13` |
| p. 588 | `(1,1)` element ⇒ `λ²∫W²` | `prop_9_2` (a) |
| p. 588 | `(2,2)` element (`T⁻¹Σzz'` for general `p`) →p `γ₀` (`Γ`) | `adfc_lln_uu` (ergodic theorem, `adfb_erg_lln`) |
| (9.4.14), RQ 9.4.3 | off-diagonal `T^{−3/2}Σ y_{t−1}Δy_{t−j} →p 0` | `adfc_m_isOpOne` (`T⁻¹Σ` is `O_p(1)`, general `p`); `review_9_4_3` (hint form, corrections 14) |
| (9.4.15) | `A_T⁻¹` asymptotically block diagonal | used through the ratio form of `adf_ols_null` and the product rules in `adf_limit` (corrections 17) |
| (9.4.16), (9.4.17), AE 4 | `T⁻¹Σ y_{t−1}ε_t ⇒ ½σ²ψ(1)(W(1)² − 1)` for a general linear I(0) `Δy` | `exercise_9_4` (jointly with Prop 9.2(a), any sample shift); BN reduction `adfc_bn` |
| (9.4.18) | `ψ(1) = 1/(1 − ζ₁)`; general `p`: `ψ(1)(1 − Σζ_j) = 1` | `eq_9_4_18`, `eq_9_4_18_general` |
| (9.4.19), RQ 9.4.4 | `Δy_{t−1}ε_t` ergodic stationary m.d.s.; `T^{−1/2}ΣΔy_{t−1}ε_t ⇒ N(0, γ₀σ²)` | `review_9_4_4` (any lag; stationary, ergodic, m.d.s. for `σ(ε_s, s < t)`, mean zero), `eq_9_4_19` (the m.d.s. CLT, any lag); `adfb_mean_zero`, `adfc_lln_ue` |
| (9.4.8)–(9.4.13) | OLS algebra of the augmented autoregression under the null | `adfDesign`, `adfRhoHat`, `adfZetaHat`, `adfS2`, `adfTStat`, `adf_ols_null` (partitioned normal equations, partitioned inverse) |
| (9.4.20)–(9.4.22) | `T(ρ̂ − 1) ⇒ σ²ψ(1)/λ² · DF_ρ`; `T(ρ̂ − 1)/(1 − ζ̂₁) ⇒ DF_ρ` | generic: `adf_limit` (1), (5); book's model: `prop_9_6`; algebra `eq_9_4_22_ratio` |
| (9.4.21) | `√T(ζ̂₁ − ζ₁) ⇒ N(0, σ²/γ₀)` | consistency `ζ̂ →p ζ` only (`adf_limit` (2), `prop_9_6`); the normal limit not formalised |
| (9.4.23)–(9.4.24), RQ 9.4.5 | ADF `t ⇒ DF_t`, `s² →p σ²` | `adf_limit` (3), (4), `prop_9_6`; algebra `review_9_4_5`, `adf_phi_one_pos` |
| fn 5 | joint convergence of `(A_T, c_T)` (Chan–Wei) | not needed: `adf_limit` uses only `(a_T, b_T) ⇒ (A, B)` jointly (`exercise_9_4`) and stochastic-order bounds (corrections 17) |
| **Prop 9.6** | ADF `ρ` and `t`, no intercept, general `p` | `prop_9_6` (with `ζ̂ →p ζ`, `s² →p σ²`); hypothesis `det Γ ≠ 0` (corrections 16); instance `adf_instance`, `prop_9_6_arima110` |
| (9.4.27), RQ 9.4.6 | `√T(ζ̂ − ζ)` asymptotically normal; `t` on `ζ` | not formalised (Ch 6 `prop_6_7` is the AR part) |
| (9.4.28)–(9.4.32) | Said–Dickey, Ng–Perron lag selection | deferred (cited results, not proved in the book) |
| (9.4.33)–(9.4.35), **Prop 9.7** | ADF with intercept | `prop_9_7`; Frisch–Waugh `adfDesignD`, `adfd_coef_eq`, `adfd_t_eq`, `adfd_gram_det`; demeaned joint limit `adfm_joint`; instance `prop_9_7_arima110` |
| (9.4.36)–(9.4.40), **Prop 9.8** | ADF with trend | not formalised (the Frisch–Waugh step `adfd_coef_eq`, `adfd_t_eq` holds for any deterministic `D`, incl. `[1, t]`) |
| Example 9.2 | ADF on T-bill rate | empirical; arithmetic on the printed inputs `example_9_2_rho` (printed `−4.22`, corrections 18), `example_9_2_t` |
| RQ 9.4.1 | reparameterisation for `p = 2` | `review_9_4_1` |
| RQ 9.4.2 | `ρ > 1` ⇒ root in `(0, 1)` | `adfPoly`, `review_9_4_2` |

## §9.5 Which unit-root test to use? (pp. 601–603)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.5.1)–(9.5.2), pp. 601–603 | local-to-unity power comparisons, size distortions | deferred (cited results and Monte Carlo evidence) |

## §9.6 Application: purchasing power parity (pp. 603–605)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.6.1)–(9.6.4) | PPP tests on data | empirical, not formalised |

## Problem set (pp. 605–622)

| Source | Claim | Lean |
| --- | --- | --- |
| AE 1 | Prop 9.2(b) via (∗) | `smom_sum_diff_mul`, `smom_urCross_eq`, `exercise_9_1` |
| AE 2(a) | `ρ̂^μ − 1 = ΣΔy y^μ/Σ(y^μ)²` | `exercise_9_2_a` |
| AE 2(b) | limit (4) | `df_rhoMu_of_fclt` |
| AE 2(c) | `DF^μ_ρ` for a random walk | `prop_9_4_rho` |
| AE 2(d) | `s² →p γ₀` | `exercise_9_2_d` (corrections 4) |
| AE 2(e) | `(2,2)` element `1/Σ(y^μ)²`; `t^μ ⇒ DF^μ_t` | `exercise_9_2_e`, `dfTMu_eq`, `prop_9_4_t` |
| AE 3(a) | `ρ̂^τ − 1 = ΣΔy y^τ/Σ(y^τ)²` | `exercise_9_3_a` |
| AE 3(b) | limit (11) | `df_rhoTau_of_fclt`, `dfRhoTau_add_trend` |
| AE 3(c) | `DF^τ_ρ` for a random walk with or without drift | `prop_9_5_rho` |
| (9.3.17)–(9.3.20) | `(3,3)` element of `(X'X)⁻¹` for `X = (1, t, y_{t−1})` is `1/Σ(y^τ_{t−1})²` | `adfx_trend_inv33` (Frisch–Waugh `adfd_coef_eq`, `adfx_ann_trend`) |
| AE 4 | (9.4.16) via BN | `exercise_9_4` (with `adfc_bn`) |
| AE 5 | Prop 9.7 with `p = 1` | `exercise_9_5` (via `prop_9_7`; hint's step needs the BN reduction, corrections 19) |
| AE 6(a) | `Z_ρ`, `Z_t` rewritten | `phSE`, `phZrho`, `phZt`, `exercise_9_6_a_rho`, `exercise_9_6_a_t` |
| AE 6(b) | `Z_ρ ⇒ DF_ρ`, `Z_t ⇒ DF_t` | `exercise_9_6_b_rho`, `exercise_9_6_b_t` (with `λ̂ →p λ > 0`), `ex6_denominators` |
| AE 7 | `α(L)` absolutely summable | `exercise_9_7` |
| MC 1–2 | Monte Carlo | out of scope |
| EE (a)–(e) | empirical | out of scope |
| EE (f) | time-averaged random walk, correlation `→ 1/4` | the limit `ee_9_f` (corrections 3); the correlation formula `(n² − 1)/(2(2n² + 1))` not formalised |
