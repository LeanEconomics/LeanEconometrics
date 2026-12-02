# Source map: Hansen Chapter 12

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 12,
Instrumental Variables, pp. 332–413, with Exercises 12.1–12.27. Lean names are relative to
`Hansen.InstrumentalVariables`; modules are in `HANInstrumentalVariables/`. Departures and printed
errors are in [corrections](corrections.md).

Notation bridge: Hayashi's single-equation GMM project (`Hayashi.SingleEquationGMM`) writes the
instruments `x` (`K`) and the regressors `z` (`L`); Hansen writes the instruments `Z` (`ℓ`) and the
regressors `X` (`k`). Hansen's 2SLS is Hayashi's `tsls y X Z`; `Q_ZX = sigmaXZ P Z X`,
`Q_ZZ = sigmaXX P Z`, `Ω = smatG P y X Z β`.

Reused from dependencies (proposal decision 4: proved once, cited here). Hayashi Chapter 3
(`Hayashi.SingleEquationGMM`): `GMMAssumptions`, `Assumption35`–`Assumption37`, `gmmCoef`,
`tsls`, `sig2`, `sHomG`, `sHatG`, `sargan`, `avarTsls`, `sandwich`, `cStat`, `waldNLin`,
`eq_3_2_8`, `review_3_1_3`, `ident_unique_iff`, `eq_3_3_5`, `eq_3_4_4`, `eq_3_8_3'`, `eq_3_8_12`,
`tsls_two_regressions`, `tsls_predetermined`, `tsls_ols`, `eq_3_8_1`, `eq_3_8_2`, `prop_3_1_c`,
`prop_3_2`, `prop_3_4`, `prop_3_7`, `prop_3_9_a`, `prop_3_9_a_efficient`, `prop_3_9_d`,
`gtest_wald_nl`, `gtest_sandwich_posDef`, `gasy_QW_posDef`, `homo3_*`, `gset_*`, `ginst*`
(Gaussian design), `WeakIVAssumptions`, `exercise_3_10_e`, `exercise_3_10_f`,
`weak_marginal_null`. Hayashi Chapter 8 (`Hayashi.MaximumLikelihoodExamples`): `limlK`, `kClass`,
`kclass_ols`, `kclass_tsls`, `liml_W_sub`, `liml_k_ge_one`, `liml_k_eq_one`,
`liml_just_identified`. Hayashi Chapters 1–2: `olsCoef`, `ssr`, `eq_1_2_1`, `olsErr`, `sxx`,
`sxy`, `sigmaXX`, `inst_mdsVec_of_iid`. Hansen Chapter 2 (`Hansen.ConditionalExpectation`):
`causalEffect`. Hansen Chapter 3: `prt_coef_inr`, `eq_3_39`. Hansen Chapter 5:
`theorem_5_8`, `theorem_5_13`, `fStat`, `tStat`. Hansen Chapter 7: `Assumption73`, `qXY`,
`projCoef`, `setup_err_memLp`, `setup_coord_memLp`, `setup_holder_four`. Hansen Chapter 9:
`ttest_chiSq_tail`, `ttest_chiSq_cv`, `ttest_inv_smul`. F1: `projMat`, `annMat`, `idem_*`,
`loewner_inv_antitone`, `loewner_rank_eq_card_iff_injective`, `basic_rank_eq_card_iff`,
`geneig_rayleigh_min`, `genEig`. F3: `chiSq`, `fDist`, `studentT`. F4: `RandomSample`,
`theorem_6_6`, `theorem_6_7`, `theorem_6_8_gaussian`, `PlimMat`, `cmt_*`. F5:
`erg_randomSample`, `theorem_14_11`.

## §§12.1–12.4 Endogeneity (pp. 332–336) — `Endogeneity`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.1)–(12.2), p. 332 | `β* = E[XX']⁻¹E[XY] = β + E[XX']⁻¹E[Xe]`; `β* = β` iff `E[Xe] = 0` | `eq_12_2` (`endo_qXY_eq`) |
| p. 333 | least squares estimates `β*` | Hansen Ch 7 `eq_7_2` |
| p. 333 | measurement error: `E[Xv] = −E[uu']β`, `β* = β(1 − E[u²]/E[X²])`, attenuation | `endo_measurement_error` (Hayashi `eq_3_2_8`) |
| pp. 334–335 | supply and demand: solution, `β* = (β₂ − β₁)/2` | `endo_supply_demand_solve`, `endo_supply_demand` |
| Figure 12.1(b), p. 335 | the four equilibria, regression slope zero | `endo_figure_12_1b` |
| Figure 12.1(a) | measurement-error illustration | not formalised (figure) |
| pp. 335–336 | choice variables; (12.3)–(12.4) notation | narrative; not formalised |

## §§12.5–12.8 Instruments, reduced form, identification (pp. 336–340) — `Identification`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 12.1, p. 336 | `E[Ze] = 0`, `E[ZZ'] > 0`, `rank E[ZX'] = k` | `IsInstrument`; instance with an endogenous regressor, `ℓ > k`: `ident_instance_over` (`ident_ginst_sigmaXX`) |
| p. 336 | necessary condition `ℓ ≥ k` | Hayashi `eq_3_3_5` |
| §12.6, pp. 337–338 | college proximity, Table 12.1 | not formalised (empirical) |
| (12.10)–(12.11), p. 339 | `Γ = E[ZZ']⁻¹E[ZY₂']` | `ident_gammaBar_eq` |
| (12.12)–(12.17), p. 339 | `λ₁ = β₁ + Γ₁₂β₂`, `λ₂ = Γ₂₂β₂`, `λ = Γ̄β` | `gammaBar`, `eq_12_16`, `ident_lambda_eq` |
| (12.18)–(12.21), pp. 339–340 | least squares / moment forms of `Γ̂`, `λ̂` | definitions (`est_ils_eq_iv`, `exercise_12_4`) |
| (12.22), p. 340 | unique `β` iff `rank Γ = k` | `eq_12_22` (Hayashi `ident_unique_iff`) |
| (12.23), p. 340 | `rank E[ZX'] = rank Γ` | `ident_rank_eq` |
| p. 340 | `β = (Γ'Γ)⁻¹Γ'λ`; `rank Γ̄ = k` iff `rank Γ₂₂ = k₂`; `β₂ = (Γ₂₂'Γ₂₂)⁻¹Γ₂₂'λ₂`, `β₁ = λ₁ − Γ₁₂β₂`; just identified `β₂ = Γ₂₂⁻¹λ₂` | `ident_solution_ls`, `ident_rank_gammaBar_iff` (`ident_gammaBar_injective_iff`), `ident_solution`, `ident_solution_just` |

## §§12.9–12.12, 12.25 IV and 2SLS algebra (pp. 341–347, 363–364) — `Estimators`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.24), p. 341 | `β̂_iv = (Z'X)⁻¹Z'Y` (moment and data forms) | `ivData`, `eq_12_24` |
| p. 341 | ILS `Γ̂⁻¹λ̂ = β̂_iv` | `est_ils_eq_iv` |
| (12.25), p. 341 | `Z'ê = 0` | `eq_12_25` |
| Table 12.2, pp. 341–343 | reduced-form estimates | not formalised (empirical) |
| (12.26), p. 343 | demeaned representation | `eq_12_26` |
| (12.27), p. 344 | `β = (E[Y|Z=1] − E[Y|Z=0])/(E[X|Z=1] − E[X|Z=0])` | `eq_12_27` (module `LATE`) |
| (12.28), p. 344 | Wald estimator = IV; `Ȳ₁ − Ȳ = (1 − Z̄)(Ȳ₁ − Ȳ₀)` | `eq_12_28`, `est_wald_step` |
| (12.29), p. 345 | 2SLS via `Γ̂`; moment form | `tslsData`, `eq_12_29`, `est_tsls_gmm` (Hayashi `eq_3_8_3'`) |
| p. 345 | just identified: 2SLS = IV | `est_tsls_just` (Hayashi `eq_3_4_4`, `review_3_8_5`) |
| (12.30)–(12.31), p. 346 | `P_Z` form | `tslsData` (definition) |
| p. 346 | `X̂ = P_ZX = ZΓ̂`; IV with `X̂`; two-stage regression | `est_fitted_eq` (Hayashi `eq_3_8_12`, `tsls_two_regressions`) |
| p. 346 | `X̂₁ = Z₁` | Hayashi `tsls_predetermined` |
| p. 346 | FWL: `β̂₂ = (Y₂'(P_Z − P₁)Y₂)⁻¹Y₂'(P_Z − P₁)Y₁` | `est_tsls_fwl` (`est_projMat_nested`; Hansen Ch 3 `prt_coef_inr`) |
| (12.32), p. 346 | `P_Z = P₁ + P₂`, `Z̃₂ = M₁Z₂` | `est_projMat_split` (`est_projMat_char`), `eq_12_32` |
| p. 347 | `X̂'ê = 0` | `est_fitted_resid` |
| p. 347 | collinear instruments violate (12.6) | remark; not formalised |
| §12.25, pp. 363–364 | `β̂ − β = (X'P_ZX)⁻¹X'Z(Z'Z)⁻¹Σ_g Z_g'e_g`; cluster-robust `V̂` | `est_cluster`; the estimator is a definition |

## §12.13 LIML (pp. 347–349) — `LIML`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.33), p. 347 | reduced form `Ỹ = Π₁'Z₁ + Π₂'Z₂ + u`, `Π₂γ = 0` | `eq_12_16` (with `γ = (1, −β₂')'`, `limlGam`, `liml_Yt_gam`) |
| (12.34), p. 348 | the MLE of `γ` minimises the variance ratio (via Theorem 11.7) | the variance ratio is Hayashi's `limlK`; the minimum is attained at the smallest generalised eigenvector: `liml_attained`; the reduction of the reduced-rank MLE (Theorem 11.7, Hansen Ch 11 `theorem_11_7_min`) to this minimisation is **not formalised** (see Open items) |
| (12.35), p. 348 | `β̂₁ = (Z₁'Z₁)⁻¹Z₁'(Y₁ − Y₂β̂₂)` | in `eq_12_37`, `liml_eq_kclass` |
| (12.36), p. 348 | `κ̂` = smallest generalised eigenvalue | `limlK`; `liml_attained` |
| (12.37), p. 348 | LIML is the `k`-class estimator with `κ̂` | `eq_12_37`, `liml_eq_kclass` (the identity Hayashi cites to Davidson–MacKinnon) |
| p. 348 | `κ = 0` OLS, `κ = 1` 2SLS | Hayashi `kclass_ols`, `kclass_tsls` |
| p. 348 | `κ̂ ≥ 1` | `liml_kappa_ge_one` (Hayashi `liml_W_sub`, `liml_k_ge_one`) |
| p. 349 | just identified: LIML = IV = 2SLS | Hayashi `liml_just_identified` (`κ̂ = 1`) with `kclass_tsls`, `est_tsls_just` |
| p. 349 | IV form with `X̃ = (I − κ̂M_Z)X = [X₁, X₂ − κ̂Û₂]` | `liml_iv_form` |
| (12.38), p. 349 | the first-order condition | `eq_12_38` (via `liml_kernel`; corrections 4) |
| p. 349 | (12.37) ⇔ (12.35) + (12.38) | `eq_12_37` |
| p. 349 | finite-sample behaviour of LIML vs 2SLS | remark; not formalised |

## §12.14 Split-sample IV and JIVE (pp. 350–351)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 350 | ideal IV, SSIV, JIVE1, JIVE2 definitions; "lower bias" | not formalised: algorithms and bias claims without a stated theorem (the leave-one-out formula is Hansen Ch 3's Theorem 3.7) |

## §§12.15–12.21 Asymptotic theory (pp. 351–359) — `Asymptotics`, `Instance`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 12.1, p. 351 | i.i.d., second moments, `E[ZZ'] > 0`, rank, `E[Ze] = 0` | `Assumption121`; reduction `asy_gmmAssumptions`; instance `inst_assumption122_over` (`.base`) |
| Theorem 12.1, p. 352 | `β̂_2sls →p β` | `theorem_12_1` (Hayashi `prop_3_9_a`) |
| (12.39), p. 352 | `β̂_2sls − β = (X'P_ZX)⁻¹X'P_Ze` | `est_cluster` (first part) |
| Assumption 12.2, p. 353 | fourth moments, `Ω > 0` | `Assumption122`; `asy_assumption35`, `asy_assumption36`; instances `inst_assumption122_over` (`ℓ = 2 > k = 1`), `inst_assumption122_just` (`ℓ = k = 1`) (`inst_sample_over`, `inst_sample_just`, `inst_memLp_*`) |
| Theorem 12.2, p. 353 | `√n(β̂ − β) →d N(0, V_β)` | `theorem_12_2`, `asy_vbeta_eq` |
| p. 353 | homoskedastic `Ω = Q_ZZσ²`, `V⁰_β` | `asy_homoskedastic` (instance `inst_homoskedastic_over`) |
| p. 354 | `E‖Ze‖² < ∞` by Minkowski and Cauchy–Schwarz | `asy_err_memLp_four`, `asy_g_memLp_two` |
| §12.17, p. 354 | `V⁰_β` invariant to `Z ↦ CZ` | `var_rotation` (module `Variance`) |
| §12.17, pp. 354–355 | more (uncorrelated) instruments reduce `avar` | `var_more_instruments` (module `Variance`) |
| (12.40), p. 355 | `V̂_β`, `V̂⁰_β` | `vHatTsls`, Hayashi `avarTsls` |
| Theorem 12.3, p. 355 | `V̂_β →p V_β`, `V̂⁰_β →p V⁰_β` | `theorem_12_3` (Exercise 12.6), `asy_measurable_vHat` |
| (12.41), p. 356 | `v̂ᵢ = êᵢ + ûᵢ'β̂_2sls` | `eq_12_41` (module `Variance`) |
| §12.19, pp. 356–357 | `nμ̂ = O_p(1)`, LIML ≈ 2SLS; (12.42) | not formalised (see Open items); `μ̂ = κ̂ − 1` form: `liml_mu`, `liml_mu_form` |
| Theorem 12.4, p. 358 | `θ̂ →p θ` | `theorem_12_4` (departure 3) |
| Theorem 12.5, p. 358 | `√n(θ̂ − θ) →d N(0, R'V_βR)`, `V̂_θ →p V_θ` | `theorem_12_5` |
| Theorem 12.6, p. 359 | `W →d χ²_q`, size `α` | `theorem_12_6` |
| pp. 358–359 | wage-equation numbers | not formalised (empirical) |

## §§12.22–12.24 Finite sample theory and the bootstrap (pp. 359–363)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 12.7, p. 359 | Kinal: moments exist iff `r < ℓ₂ − k₂ + 1` | deferred (proposal decision 6) |
| p. 360 | Fuller's estimator, HFUL | definitions; not formalised |
| (12.43)–(12.47), pp. 360–361 | the bootstrap 2SLS expansion; `E*[Z*e*] = n⁻¹Z'ê` | not formalised (see Open items) |
| Theorem 12.8, p. 362 | bootstrap 2SLS `→d* N(0, V_β)`; bootstrap `t` | not formalised (see Open items) |
| p. 362 | Hall–Horowitz recentred estimator | not formalised |
| §12.24, Table 12.3 | bootstrap standard errors | not formalised (empirical; the moment claim is Kinal's theorem) |

## §§12.26–12.28 Generated regressors, expectation errors, control function (pp. 364–372) — `Generated`, `Exact`, `Tests`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.48)–(12.50), pp. 364–365 | `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'((W − Ŵ)β + v)` | `eq_12_50` |
| p. 365 | `β₂ = 0` ⇒ `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'v` | `gen_beta2_zero` (corrections 6) |
| (12.51)–(12.52), Theorem 12.9, p. 365 | asymptotics with a general `Â →p A`, Wald test of `β₂ = 0` | not formalised (see Open items) |
| (12.53), Theorem 12.10, p. 366 | exact `F_{q,n−k}`, `t` | `theorem_12_10` (corrected, corrections 5) |
| (12.54)–(12.55), p. 366 | least squares `Â`: `β̂ − β = (Â'Z'ZÂ)⁻¹Â'Z'e`, `e = Y − X'β` | `gen_ls` |
| (12.56), p. 366 | `V_β = (A'QA)⁻¹(A'ΩA)(A'QA)⁻¹` | `gen_vbeta_eq` |
| (12.57), p. 367 | `V̂_β` equals (12.40) | `gen_vhat_eq` |
| Theorem 12.11, p. 367 | asymptotics with least squares `Â` | `theorem_12_11` (departure 5) |
| §12.27, Theorem 12.12, pp. 367–370 | expectation errors: joint normality of `(β̂, α̂)` | not formalised (see Open items) |
| (12.59)–(12.61), pp. 370–371 | control function regression gives 2SLS | `eq_12_61`, `tests_ann_control` |
| Theorem 12.13, (12.62), pp. 371–372 | asymptotics of `α̂` | not formalised (see Open items) |

## §§12.29–12.33 Endogeneity and overidentification tests (pp. 372–382) — `Tests`, `DWH`, `Exact`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 373 | `E[X₂e] = 0` iff `α = 0` | moment algebra; `exercise_12_10_a` for the related `E[Xν] = 0` |
| (12.63), Theorem 12.14, p. 373 | `W →d χ²_{k₂}` | not formalised (see Open items) |
| Theorem 12.15, p. 373 | exact `F(k₂, n − k₁ − 2k₂)` | `theorem_12_15` |
| p. 374 | `β̂₁ − β̃₁` linear in `β̂₂ − β̃₂` | `tests_dwh_contrast`, `tests_tsls_normal_X1` |
| (12.64), pp. 374–375 | `T = W⁰`: `Δ = X₂'PM_XY`, `Q* = X₂'PM_XPX₂`, `σ̂²T = Δ'Q*⁻¹Δ` | `dwh_delta`, `dwh_qstar`, `dwh_T_eq` (`dwh_facts`, `dwh_quad`); the Wald side `α̂'(Û₂'M_XÛ₂)α̂` with `M_XÛ₂ = −M_XPX₂` not restated |
| §12.30, pp. 375–376 | subset endogeneity test, `χ²_{k₂}` | not formalised (stated without proof) |
| (12.65)–(12.67), p. 377 | Sargan's statistic; Basmann's version monotone in it | Hayashi `sargan`; `tests_basmann` |
| Theorem 12.16, p. 377 | `S →d χ²_{ℓ−k}`, size `α` | `theorem_12_16` (Hayashi `prop_3_9_d`) |
| p. 378 | invariance to `Z ↦ ZC` | `tests_rotation` |
| Theorem 12.17, p. 380 | `N = C*` algebraically; `N, C →d χ²_{ℓ_b}` | `C*`: `theorem_12_17` (Hayashi `prop_3_7`); `N = C*` and `C = C* + o_p(1)` not formalised (see Open items) |
| §12.33, pp. 381–382 | bootstrap overidentification test | algorithm; not formalised |

## §12.34 LATE (pp. 382–385) — `LATE`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 382 | potential outcomes `Y = h(X, U)`, `X = g(Z, U)`, `C = Y(1) − Y(0)` | Hansen Ch 2 `causalEffect` |
| Assumption 12.3, p. 384 | independence, no defiers | `Assumption123`; instance `late_instance` |
| (12.68), pp. 383–385 | `LATE` = Wald ratio | `eq_12_68` (`late_setIntegral_indep`, `late_diff`, `lateCondMean`) |
| p. 384 | `Y = Y(0) + X(0)C + Z(X(1) − X(0))C` | `late_identity`; printed version false: `late_identity_printed_false` (corrections 1) |
| p. 385 | `E[X | X = 1] − E[X | Z = 0]` | false: `late_step_printed_false` (corrections 2) |
| pp. 384–385 | LATE depends on the instrument; extensions | narrative; not formalised |

## §§12.35–12.39 Identification failure and weak instruments (pp. 385–401) — `WeakIV`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.69)–(12.70), p. 385 | the model; identified iff `γ ≠ 0` | `exercise_12_13`-type injectivity; scalar case trivial |
| p. 386 | `β̂_ols − β →p ρ` | not formalised (see Open items) |
| p. 386 | `β̂_iv − β →d ξ₁/ξ₂` | `eq_12_35_iv` (`failure_U_conv`, `failU`) |
| p. 386 | inconsistency (non-degenerate limit) | `failure_not_consistent` |
| p. 386 | `ξ₀ = ξ₁ − ρξ₂` independent of `ξ₂`; Cauchy law; median bias | not formalised |
| p. 386 | `σ̂²` and `t` limits | not formalised |
| (12.71)–(12.72), Theorem 12.18, pp. 387–389 | weak-instrument limits of OLS, 2SLS, LIML | 2SLS/IV for `k = ℓ = 1`, `C = 1`: `theorem_12_18_iv` (Hayashi `exercise_3_10_e`, `exercise_3_10_f`); OLS, LIML, general `C` not formalised |
| (12.73)–(12.81), Theorem 12.19, pp. 389–393 | many instruments | deferred (proposal decision 6) |
| (12.82)–(12.83), p. 394 | `S₁ = ξ|1 + ξ/μ|` at `ρ = 1` | `eq_12_83` |
| (12.84), p. 395 | the event `|S₁| ≥ x` in terms of `(ξ + μ/2)²` | `eq_12_84_event` (the noncentral `χ²` law is F3's `ncChiSq`, not restated) |
| pp. 395–399, Tables 12.4–12.5 | Stock–Yogo thresholds and critical values | not formalised (numerical) |
| §12.39, pp. 399–401 | `k₂ > 1`, Cragg–Donald | not formalised (sketch without proof) |
| §§12.40–12.42 | AJR (2001), Angrist–Krueger (1991), programming | not formalised (empirical, software) |

## Exercises (pp. 407–413) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 12.1 | dummy instrument: `β̂ = Ȳ₁/Z̄₁` | `exercise_12_1` |
| Exercise 12.2 | GLS as IV with `Z = X/σ²(X)` | `exercise_12_2` |
| Exercise 12.3 | IV never fits better than OLS | `exercise_12_3` (Hayashi `eq_1_2_1`) |
| Exercise 12.4 | MoM estimator of `Γ` | `exercise_12_4` |
| Exercise 12.5 | `rank Γ < k` ⇒ not identified | `exercise_12_5` |
| Exercise 12.6 | Theorem 12.3, robust part | `theorem_12_3` |
| Exercise 12.7 | (a) `E[Xe] = E[X²e] = 0` from `E[e | X] = 0`; (b) 2SLS = OLS | (b) `exercise_12_7_b` (Hayashi `tsls_ols`); (a) not formalised (a direct consequence of the tower property) |
| Exercise 12.8 | supply–demand identification | `exercise_12_8` |
| Exercise 12.9 | IV unbiased, conditional variance | `exercise_12_9` (algebra; the expectation step is linearity) |
| Exercise 12.10 | (a) `E[Xν] = 0`; (b) asymptotics | (a) `exercise_12_10_a`; (b) not formalised |
| Exercise 12.11 | (a)–(b) counting, (c) reduced form of `X²`, `γ₁ ≠ 0` | (c) `exercise_12_11_c`; (a)–(b) not formalised (discussion) |
| Exercise 12.12 | forbidden regression plim | not formalised (see Open items) |
| Exercise 12.13 | test via `λ₂ = 0` | `exercise_12_13` |
| Exercise 12.14 | (a) decomposition; (b)–(e) limits | (a) `exercise_12_14_a`; (b)–(e) not formalised |
| Exercise 12.15 | (a) not estimable; (b)–(d) `(Z, Z²)`; (e) opinion | (a) `exercise_12_15_a`; (d) `exercise_12_15_d`; (b)–(c), (e) not formalised (counting, discussion) |
| Exercise 12.16 | ILS: (a) `β = λ/γ`, `E[Zu] = 0`; (b)–(d) joint CLT; (e)–(f) delta method = 2SLS variance | (a) `exercise_12_16_a`; (e)–(f) `exercise_12_16_f`; (b)–(d) not formalised |
| Exercise 12.17 | second-stage `σ̂²` wrong; correct one uses `Y − Xβ̂` | `eq_12_41`, `exercise_12_20` |
| Exercise 12.18 | two-sample Wald test | not formalised: needs joint convergence of two independent sequences (as Hansen Ch 7 Ex 7.19) |
| Exercise 12.19 | state-of-residence instrument | not formalised (discussion) |
| Exercise 12.20 | two-step SEs wrong | `exercise_12_20`, `est_fitted_eq` |
| Exercise 12.21 | = Exercise 12.2 (scalar) | `exercise_12_2` |
| Exercises 12.22–12.27 | data work | not formalised (empirical) |

## Open items (not formalised, budget)

* Theorem 12.8 (bootstrap 2SLS) and (12.43)–(12.47): a 2SLS version of Hansen Ch 10's
  `pb_core`/`theorem_10_18` (recentred bootstrap moment condition).
* Theorems 12.9, 12.12, 12.13, 12.14 (generated-regressor asymptotics with a general `Â`, expectation
  errors, control-function asymptotics, the endogeneity Wald test).
* §12.19: `nμ̂ = O_p(1)` and the asymptotic equivalence of LIML and 2SLS; (12.42).
* The Anderson–Rubin step: the reduced-rank MLE (Hansen Ch 11's Theorem 11.7 with `r = k₂`)
  equals the least-variance-ratio estimator, and `LR = n log κ̂` (Hayashi (8.6.12)).
* Theorem 12.17: `N = C*` (Woodbury algebra) and `C = C* + o_p(1)`.
* §12.35: the OLS limit `ρ`, the independence of `ξ₀` and `ξ₂`, the Cauchy law and the limits of
  `σ̂²` and the `t`-ratio; the OLS and LIML parts of Theorem 12.18 and general `C`.
* Exercises 12.7(a), 12.10(b), 12.12, 12.14(b)–(e), 12.16(b)–(d).
