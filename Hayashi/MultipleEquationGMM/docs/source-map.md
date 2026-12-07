# Source map: Hayashi Chapter 4, Multiple-Equation GMM

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 4, pp. 258–322. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.MultipleEquationGMM`; modules are in `HAYMultipleEquationGMM/`. "F1" is
`Econometrics.MatrixAlgebra`, "Ch 1" `Hayashi.FiniteSampleOLS`, "Ch 2"
`Hayashi.LargeSampleTheory`, "Ch 3" `Hayashi.SingleEquationGMM`. Departures and printed errors
are in [corrections](corrections.md).

Conventions: equations are indexed by a finite type `ι`; equation `m` has instruments
`EuclideanSpace ℝ (kk m)` and regressors `EuclideanSpace ℝ (ll m)`; stacked vectors and
partitioned matrices are indexed by `Σ m, kk m` and `Σ m, ll m` (F1's `partBlock`, `partVec`,
Mathlib's `blockDiagonal'`). Observations are `i = 0, 1, …`. With common instruments the stacked
index is `Σ _ : ι, k` and `Σ ⊗ B` is `kronS Σ B` (rectangular: `exKron`). Lean's inverse of a
singular matrix is `0`, so estimators are defined in every sample; data-matrix identities assume
the relevant matrices nonsingular.

## Linear GMM structures (§4.3 and Table 4.1, pp. 268–270) — `LinearGMM`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 268, Table 4.1 | Props 3.1, 3.3, 3.5–3.8 hold with `S_xz`, `s_xy`, `ḡ` redefined | `LinGMM` (structure), all of `LinearGMM` |
| Prop 3.1 | consistency, asymptotic normality, `Avar̂` consistent | `lgmm_consistent`, `lgmm_normal`, `lgmm_avar` |
| RQ 3.5.3 | weights with the same limit give equivalent estimators | `lgmm_equiv` |
| Prop 3.3 | robust `t`, Wald, nonlinear Wald | `lgmm_t`, `lgmm_wald`, `lgmm_wald_nl` |
| (3.5.13)–(3.5.16), Prop 3.5 | efficient GMM, lower bound | `lgmm_eff`, `lgmm_eff_avar`, `lgmm_eff_t`, `lgmm_eff_wald`, `lgmm_G_posDef` |
| Prop 3.6 | `J →d χ²(K − L)` | `lgmm_J_eq`, `lgmm_J_approx`, `lgmm_jtest`, `lgmm_jtest_two` |
| Prop 3.7 | `C →d χ²(K − K₁)` | `lgmm_sub`, `lgmm_ctest` |
| Prop 3.8 (linear) | `LR = W`, `LR →d χ²` | `lgmm_lr_eq_wald`, `lgmm_lr_sub_wald`, `lgmm_lr` |
| (4.4.4), p. 274 | `plim δ̂ − δ = (Σ'WΣ)⁻¹Σ'W E(gᵢ)` | `lgmm_bias` |

## §4.1 The multiple-equation model (pp. 259–265) — `Setup`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 4.1 (4.1.1) | linearity | definition of the error `olsErr`; data form `exercise_4_1_a` |
| Assumptions 4.2–4.3 | joint ergodic stationarity; `E(xᵢₘεᵢₘ) = 0` | `MEAssumptions` (with `meW`) |
| (4.1.4)–(4.1.6) | `gᵢ`, stacked `δ` | `meGmap`, `meG`, `meStack`, `me_G_apply` |
| (4.1.8) | `E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` | `eq_4_1_8` |
| (4.1.9) | stacked `σ_xy`, block-diagonal `Σ_xz` | `meSigmaXY`, `meSigmaXZ` |
| (4.1.10), Assumption 4.4 | identification ⇔ full column rank ⇔ each block full rank | `Assumption44`, `eq_4_1_10`, `me_rank_iff`, `me_blockDiag_injective_iff`, `me_sigma_eq` |
| Assumption 4.5 | joint m.d.s., `S` nonsingular | `Assumption45` |
| (4.1.11) | `(m, h)` block of `S` is `E(εᵢₘεᵢₕxᵢₘxᵢₕ')` | `meSmat`, `eq_4_1_11`, `me_smat_posDef` |
| joint vs. single ergodicity, p. 261 | each equation is ergodic stationary | `me_erg_eq`, `me_erg_G`, `me_integral_G` |
| Example 4.1, pp. 259–260 | wage equations, data description | not formalised (empirical illustration) |
| Example 4.2, pp. 264–265 | cross-equation restrictions written as `Rδ = r` | covered by the Wald tests `mgmm_wald`, `mgmm_wald_nl` (any `R`, `r`); the empirical specification is not formalised |

## §4.2 Multiple-equation GMM defined (pp. 265–268) — `Setup`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.2.1)–(4.2.2) | `gₙ(δ̃) = s_xy − S_xzδ̃`, block-diagonal `S_xz` | `meSxy`, `meSxz`, `eq_4_2_2`, `me_sxz_mulVecE` |
| (4.2.3) | the GMM estimator | `meEst` |
| (4.2.4)–(4.2.5) | `ḡ`, sampling identity | `meGbar`, `eq_4_2_4`, `eq_4_2_5`, `me_gbar_apply` |
| (4.2.6) | written-out form | `eq_4_2_6` |
| key limits | `S_xz →p Σ_xz`, `ḡ →p 0`, `√nḡ →d N(0, S)` | `me_plim_sxz`, `me_plim_gbar`, `me_clt` |
| reduction to Ch 3 | the system is a linear GMM structure; each equation satisfies Ch 3's assumptions | `me_linGMM`, `me_eq_gmmAssumptions` |

## §4.3 Large-sample theory (pp. 268–271) — `Asymptotics`

| Source | Claim | Lean |
| --- | --- | --- |
| Props 3.1, 3.3 | consistency, normality, tests of cross-equation restrictions | `mgmm_consistent`, `mgmm_normal`, `mgmm_avar`, `mgmm_t`, `mgmm_wald`, `mgmm_wald_nl` |
| Prop 3.5 | efficiency bound | `mgmm_prop_3_5` |
| (4.3.3)–(4.3.4) | efficient GMM and its `Avar̂` | `eq_4_3_3`, `eq_4_3_4` |
| Props 3.6–3.8 | `J` with `Σₘ(Kₘ − Lₘ)` d.f., `C`, LR | `mgmm_df`, `mgmm_jtest`, `mgmm_ctest`, `mgmm_lr` |
| **Proposition 4.1** | `σ̂ₘₕ →p σₘₕ` | `prop_4_1` (via `me_resid_algebra`, `me_resid_cross`) |
| Assumption 4.6, (4.3.2) | fourth moments; `Ŝ` | `Assumption46`, `meShat` |
| **Proposition 4.2** | `Ŝ →p S` | `prop_4_2` |
| p. 271 | two-step efficient GMM | `mgmm_two_step` |

## §4.4 Single-equation versus multiple-equation estimation (pp. 271–274) — `SingleVsMultiple`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.4.1) | equation-by-equation GMM = multiple-equation GMM with block-diagonal `Ŵ` | `me_M_blockDiag`, `me_gmmCoef_blockDiag`, `eq_4_4_1`, `meEbe` |
| RQ 4.4.1 | equation-by-equation 2SLS as such | `review_4_4_1` |
| **Proposition 4.3(a)** | just identified ⇒ both equal IV | `prop_4_3_a` |
| (4.4.2)–(4.4.3) | unrelated equations: block-diagonal `S`, `S⁻¹` | `eq_4_4_3`, `me_partBlock_posDef` |
| **Proposition 4.3(b)** | asymptotic equivalence | `prop_4_3_b`, `eq_4_4_4_equiv` |
| (4.4.4) | joint estimation can be hazardous | `eq_4_4_4`, `eq_4_4_4_ebe` |

## §4.5 Conditional homoskedasticity (pp. 274–286)

### FIVE (pp. 274–276) — `FIVE`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 4.7 | conditional homoskedasticity | `Assumption47` |
| (4.5.1)–(4.5.2) | `Sₘₕ = σₘₕE(xᵢₘxᵢₕ')` | `eq_4_5_1`, `eq_4_5_2`, `homo_sigma_eq`, `homoS` |
| p. 275 | `E(xᵢₘxᵢₕ')` finite and nonsingular, `σₘₘ > 0` | `homo_x_memLp`, `homo_xx_integrable`, `homo_sigmaXX_posDef`, `homo_sigma_pos`, `homo_diag_pos` |
| (4.5.3)–(4.5.4) | FIVE `Ŝ`, FIVE estimator | `fiveShat`, `fiveEst`, `meSigmaHat` |
| **Proposition 4.4** (a)–(d) | consistency of `Ŝ`, efficiency, `Avar̂`, Sargan | `prop_4_4_a`–`prop_4_4_d` |
| p. 276 | 2SLS as the first step | `five_tsls_consistent` |

### 3SLS (pp. 276–279) — `ThreeSLS`

| Source | Claim | Lean |
| --- | --- | --- |
| (A.11)–(A.15) | Kronecker products | `kronS`, `kronS_reindex`, `kronS_mul`, `kronS_one`, `kronS_inv`, `kronS_det`, `kronS_partBlock`, `kronS_transpose`, `kronS_posDef` |
| (4.5.8) | `gᵢ = εᵢ ⊗ xᵢ` | `eq_4_5_8` |
| (4.5.9) | `S = Σ ⊗ E(xᵢxᵢ')`, nonsingular | `eq_4_5_9`, `tsls_nonsingular` |
| (4.5.10)–(4.5.11) | `Ŝ = Σ̂ ⊗ S_xx`, `Ŵ` blocks | `tslsShat`, `eq_4_5_10`, `five_eq_tslsShat`, `eq_4_5_11` |
| (4.5.12)–(4.5.14) | normal equations with `Âₘₕ`, `ĉₘₕ` | `tslsAhat`, `tslsChat`, `eq_4_5_12` |
| (4.5.15)–(4.5.17) | `Avar(δ̂_3SLS)` | `tslsA`, `eq_4_5_15` |
| **Proposition 4.5** | 3SLS consistent, normal, efficient; `Avar̂`; Sargan | `tslsEst`, `tslsFirst`, `tsls_eq_five`, `prop_4_5_a`–`prop_4_5_c`, `prop_4_5_df` |

### SUR and the multivariate regression (pp. 279–283) — `ThreeSLS`, `SUR`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.5.18) | SUR assumption, `zᵢₘ = Dₘ'xᵢ` | `surZ` |
| (4.5.13′), (4.5.14′), (4.5.16′) | `x` disappears | `eq_4_5_13'`, `eq_4_5_14'`, `eq_4_5_16'` (with `sur_sxz`, `sur_sxy`) |
| p. 281 | 2SLS is OLS; first step OLS consistent; `E(zz')` finite | `sur_tsls_ols`, `sur_ols_consistent`, `sur_z_memLp` |
| **Proposition 4.6** | SUR consistent, normal, efficient; `Avar̂`; Sargan | `surEst`, `sur_eq_five`, `prop_4_6_a`, `prop_4_6_avar`, `prop_4_6_b`, `prop_4_6_c` |
| p. 282 | SUR vs. OLS: unrelated iff `σₘₕ = 0` | `sur_unrelated_iff` |
| (4.5.19)–(4.5.23) | multivariate regression = OLS; `Avar = Σ ⊗ E(xx')⁻¹` | `mvr_ols`, `mvr_avar_alg`, `eq_4_5_22`, `eq_4_5_23` |
| Figure 4.1, Table 4.2 | summaries | not formalised (summaries of the results above) |
| Example 4.3, p. 283 | SUR with exclusion restrictions | illustrative; the algebra is `review_4_5_6` |

### Review Questions for §4.5 (pp. 283–286)

| Source | Claim | Lean |
| --- | --- | --- |
| RQ 4.5.1 | (4.5.3) not consistent for `S` without 4.7; (4.3.2) consistent for (4.5.2) with it | `review_4_5_1_a`, `review_4_5_1_a'`, `review_4_5_1_b` |
| RQ 4.5.2 | FIVE consistent and asymptotically normal without 4.7; efficient only if `plim Ŵ = S⁻¹` | `review_4_5_2` (efficiency failure via `review_4_5_1_a'`) |
| RQ 4.5.3 | just identified: FIVE = equation-by-equation 2SLS numerically | `review_4_5_3` |
| RQ 4.5.4 | `σₘₕ = 0` ⇒ FIVE and 2SLS asymptotically equivalent | `review_4_5_4` |
| RQ 4.5.5 | Assumption 4.7 under SUR | `review_4_5_5` |
| RQ 4.5.6 | adding `MEDᵢ` to `xᵢ` leaves SUR unchanged; Sargan d.f. grow | `review_4_5_6`, `review_sur_formula`, `prop_4_5_df` |
| RQ 4.5.7 | Assumptions 4.5 and 4.7 imply 4.4 under SUR | `review_4_5_7` |
| RQ 4.5.8(a) | SUR without 4.7: consistent, normal, not necessarily efficient | `review_4_5_8_a` |
| RQ 4.5.8(b) | just identified SUR = multivariate regression | `mvr_ols` |
| RQ 4.5.9 | only `E(zᵢₘεᵢₘ) = 0`: SUR not necessarily consistent; efficient GMM is OLS | `review_4_5_9_b`, `review_4_5_9_c` (with `lgmm_bias`) |
| RQ 4.5.10 | Sargan statistic of the multivariate regression is zero | `review_4_5_10` |

## §4.6 Common coefficients (pp. 286–296) — `Setup`, `CommonCoefficients`, `PooledOLS`, `Beautify`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumption 4.1′, (4.6.1)–(4.6.2) | common coefficients | `ll := fun _ => l`, `δₘ = δ` in `Setup` |
| (4.6.3)–(4.6.5) | stacked `Σ_xz`, `S_xz` | `cc_eq_4_6_3`, `ccSigmaXZ`, `ccSxz`, `cc_eq_4_6_5`, `cc_plim_sxz`, `cc_linGMM`, `ccEst` |
| Assumption 4.4′, footnote 8 | full column rank; weaker than 4.4 | `Assumption44'`, `footnote_8`, `cc_44_of_44` |
| (4.6.6) | GMM formula with (A.8) | `ccRows`, `eq_4_6_6` |
| (4.6.7) | 3SLS with common coefficients | `cc_kron_quad`, `cc_kron_vec`, `eq_4_6_7` |
| (4.6.8)–(4.6.10) | random effects, `Avar` | `reEst`, `eq_4_6_8`, `reEst_eq`, `eq_4_6_9`, `eq_4_6_10'` |
| **Proposition 4.7** | RE consistent, normal, efficient; Sargan | `prop_4_7_a`–`prop_4_7_c` (with `cc_plim_sxx`, `cc_plim_kronS`, `cc_measurable_kronS`) |
| (4.6.11)–(4.6.14) | pooled OLS | `pooledEst`, `pooledGMM`, `eq_4_6_11`, `eq_4_6_11_pooled`, `eq_4_6_12`, `eq_4_6_13`, `eq_4_6_14` |
| (4.6.15)–(4.6.18), (4.6.8′)–(4.6.14′) | beautified formulas | `ccZ`, `eq_4_6_1'`, `eq_4_6_16a`, `eq_4_6_16b`, `eq_4_6_17`, `eq_4_6_18`, `eq_4_6_8'`, `eq_4_6_9'`, `eq_4_6_10'`, `eq_4_6_11'`, `eq_4_6_13'` |
| (4.6.19) | a subset of common coefficients | `review_4_6_5_a`–`review_4_6_5_c` (padding embedding `ccEmbed`) |
| RQ 4.6.1 | identification with a constant regressor | `review_4_6_1_a`, `review_4_6_1_b` |
| RQ 4.6.2 | RE without cross orthogonalities: not necessarily consistent | `review_4_6_2_a`, `review_4_6_2_b` |
| RQ 4.6.3 | efficient GMM from `E(zᵢₘεᵢₘ) = 0` is neither pooled OLS nor RE | `review_4_6_3` |
| RQ 4.6.4 | Kronecker forms of `Σ_xz`, `s_xy`, `S_xz` | `review_4_6_4` |
| RQ 4.6.5 | the restriction that isn't | `review_4_6_5_a`, `review_4_6_5_b`, `review_4_6_5_c`, `review_4_6_5_c'` |
| RQ 4.6.6 | 4.5 and 4.7 imply 4.4′ | `review_4_6_6` |
| RQ 4.6.7 | `E(Zᵢ'Σ⁻¹Zᵢ)`, `E(Zᵢ'Zᵢ)` nonsingular | `review_4_6_7_a`, `review_4_6_7_b` |

## §4.7 Application: interrelated factor demands (pp. 296–307) — `FactorDemand`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.7.1), footnote 9 | translog cost; only the symmetric part matters | `translog`, `footnote_9` |
| (4.7.2)–(4.7.3) | symmetry; output elasticity | `eq_4_7_3`, `translog_line`, `factor_poly2_deriv` |
| (4.7.4)–(4.7.6), RQ 4.7.1 | cost shares | `eq_4_7_5`, `eq_4_7_6`, `translogShare`, `review_4_7_1` |
| (4.7.7)–(4.7.9), footnote 10 | substitution elasticities; Cobb–Douglas | `translogC`, `translog_dC`, `translog_d2C_ne`, `translog_d2C_eq`, `translogEta`, `eq_4_7_9`, `eq_4_7_9_cobbDouglas`, `translog_update`, `factor_update_eq`, `translogShare_update`, `translogDC`, `factor_log_update` |
| footnotes 11–12 | concavity conditions | `footnote_11`, `footnote_12`, `footnote_12_eta`, `factor_shares_nsd` |
| (4.7.10), RQ 4.7.2 | homogeneity restrictions | `translog_shift`, `review_4_7_2` |
| (4.7.11)–(4.7.14), RQ 4.7.3 | adding up; restrictions counted | `review_4_7_3`, `factor_seven_free` |
| (4.7.15) | homogeneity imposed | `eq_4_7_15` |
| p. 300 | errors sum to zero; `Σ` singular | `factor_errors_sum_zero`, `factor_sigma_singular` |
| (4.7.16)–(4.7.17) | common-coefficient format | `eq_4_7_17` |
| p. 300, monotonicity | violated for some coefficients | `factor_monotonicity_violated`, `factor_monotonicity_cobbDouglas` |
| RQ 4.7.4 | OLS respects singularity | `review_4_7_4` |
| pp. 300–302 | invariance to the dropped equation (Barten) | not formalised: asserted without proof and refers to maximum likelihood, outside the chapter's GMM theory |
| Table 4.3, pp. 303–306 | empirical estimates | not formalised (data) |

## Non-vacuity — `Instance`

| Claim | Lean |
| --- | --- |
| Assumptions 4.1–4.7 hold (two equations, endogenous regressor for `c = 1`, `K = 4 > L = 2`) | `minst_all`, `minst_endogenous`, `minst_KL`, `minst_smat` |
| the system is a linear GMM structure | `minst_linGMM` |
| SUR assumption and Assumption 4.4′ | `minst_surZ`, `minst_sur` |
| conditional moments used | `minst_indep_xi_zeta`, `minst_condExp_const`, `minst_condExp_eps_zeta`, `minst_sigma_le`, `minst_xi_le` |
| Ch 1's `ErrorMoments` with `V = Σ ⊗ Iₙ` | `exercise_4_3_instance` |

## Analytical exercises (pp. 308–316)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 1 | `y = Zδ + ε` | `exercise_4_1_a` |
| Ex 1 | `Ŝ = Σ̂ ⊗ X'X/n`; hint `S_xz = (I ⊗ X)'Z/n`, `s_xy = (I ⊗ X)'y/n` | `exercise_4_1_b`, `ex_meSxz`, `ex_meSxy`, `ex_XtZ`, `ex_sxz_eq`, `ex_sxx_eq`, `ex_sxy_eq` |
| Ex 1 | `δ̂_3SLS = [Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹Z'(Σ̂⁻¹ ⊗ P)y` | `exercise_4_1_c` (with `ex_core`, `ex_kron_sandwich`) |
| Ex 1 | `Avar̂ = n[Z'(Σ̂⁻¹ ⊗ P)Z]⁻¹` | `exercise_4_1_avar` |
| Ex 1 | `Âₘₕ = Zₘ'PZₕ/n`, `ĉₘₕ = Zₘ'Pyₕ/n` | `exercise_4_1_A`, `exercise_4_1_chat` |
| Ex 1 | `J = (y − Zδ̂)'(Σ̂⁻¹ ⊗ P)(y − Zδ̂)` | `exercise_4_1_J` |
| (A.11) on stacked indices | Kronecker algebra | `exKron`, `ex_kronS_eq`, `ex_kron_mul`, `ex_kron_transpose`, `ex_kron_smul`, `ex_kron_mulVec`, `ex_kron_blockDiag`, `ex_one_kron_blockDiag`, `ex_blockDiag_const` |
| Ex 2(a) | `PZₘ = Zₘ`, (4.5.13′), (4.5.14′) | `exercise_4_2_a`, `ex_dataX_surZ`, `ex_kron_P`, `ex_kron_P_left` (with `eq_4_5_13'`, `eq_4_5_14'`) |
| Ex 2(b) | SUR in data form, `Avar̂` | `exercise_4_2_b` |
| Ex 2(c) | `Z = I ⊗ X`: multivariate regression | `exercise_4_2_c` (and `mvr_ols`) |
| Ex 2(d) | RE in data form, `Avar̂` | `exZc`, `ex_Zc_quad`, `ex_Zc_vec`, `exercise_4_2_d` |
| Ex 2(e) | pooled OLS `(Z'Z)⁻¹Z'y`, `Avar̂` | `ex_Zc_one`, `exercise_4_2_e` |
| Ex 2(f) | rows ordered by observation: `Iₙ ⊗ Σ̂` | `exReorder`, `exercise_4_2_f` |
| Ex 3(a) | stronger assumptions | `exercise_4_3_a` (conditional mean zero ⇒ orthogonality); i.i.d. ⇒ ergodic stationary is F5's `erg_randomSample` |
| Ex 3(b) | `E(ε | Z) = 0`, `E(εε' | Z) = Σ ⊗ Iₙ` | `exercise_4_3_b` (module `SURRandomSample`; entry `((m, i), (h, j))` of `kronS Σ 1`; from F3's conditional independence lemma `cei_condExp_sup_indep_eq` via `cei_sample_errors_vec`); parts (c)–(d) take the resulting fixed-`Z` moments as Ch 1's `ErrorMoments` |
| Ex 3(c)(i) | GLS assumptions: `Σ ⊗ Iₙ` positive definite, `Z` full rank | `exercise_4_3_c_i` |
| Ex 3(c)(ii), (d)(ii) | SUR, RE are GLS | `exercise_4_3_c_ii` (any stacked `Z`; with `exercise_4_2_b`, `exercise_4_2_d`) |
| Ex 3(c)(iii), (d)(iii) | unbiased; `Var = [Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹` | `exercise_4_3_c_iii` (Ch 1's `prop_1_7_a`, `prop_1_7_b`) |
| Ex 3(c)(iv) | `Avar = plim n·Var(δ̂_SUR | Z)` | `exercise_4_3_c_iv`, `exercise_4_3_c_iv'` (with `eq_4_5_16'`) |
| Ex 3(d)(iv) | `n·Var(δ̂_RE | Z) = (ΣΣσᵐʰS_{zₘzₕ})⁻¹` | `exercise_4_3_d_iv` (limit as in `prop_4_7_a`, `eq_4_6_9`) |
| Ex 4(a) | `(S_xz'Ŝ⁻¹S_xz)⁻¹` consistent; assumptions 4.1–4.6 | `exercise_4_4_a` |
| Ex 4(b) | (∗) consistent for `Avar(δ̃ₘ)` | `exercise_4_4_b` |
| Ex 4(c) | (∗) is the `(m, m)` block of (∗∗) | `exercise_4_4_c` |
| Ex 4(d) | multiple-equation standard errors no larger | `exercise_4_4_d` |
| Ex 4(e) | holds under misspecification | `exercise_4_4_d` is purely algebraic (no model hypotheses) |
| Ex 4(f) | FIVE and 2SLS | `exercise_4_4_f` (with `exercise_4_4_d`) |
| Ex 5(a) | `LW69` alone not identified | `exercise_4_5_a` |
| Ex 5(b) | four conditions linear in `β`; rank condition; identification by the restriction | `exM5`, `exercise_4_5_b` (the linear system is `cc_eq_4_6_3`, the rank condition `Assumption44'`) |
| Ex 5(c) | `IQ`, `MED` uncorrelated ⇒ not identified | `exercise_4_5_c` |
| Ex 6 | Proposition 4.1 | `prop_4_1` |
| Ex 7(a) | 2SLS = 3SLS with common `zᵢ`, `xᵢ` | `exercise_4_7_a`, `exercise_4_7_a'` |
| Ex 7(b) | fails without conditional homoskedasticity | `exercise_4_7_b` (`exB7`, `exL7`, `ex_L7_injective`) |
| Ex 8(a) | efficient GMM with `E(zᵢₘεᵢₘ) = 0` is equation-by-equation OLS, homoskedastic or not | `review_4_5_9_b` (any nonsingular weight) |
| Ex 8(b) | differs from SUR in the orthogonality conditions | `review_4_5_9_c` (SUR uses the cross orthogonalities and is biased when they fail) |
| Ex 9(a) | `y = X̄β + β₃d + ε` | `exXbar`, `exD9`, `exercise_4_9_a` |
| Ex 9(b) | SUR omitting `x₃` | `exercise_4_9_b` |
| Ex 9(c) | `β̂ = β + β₃a + b`, moment forms | `exercise_4_9_c` |
| Ex 9(d) | `plim b = 0`; `plim a ≠ 0` in general | `exercise_4_9_d_b`, `exercise_4_9_d_a` |
| Ex 10(a) | `Avar(δ̂₁,2SLS) = σ₁₁A₁₁⁻¹` | `exercise_4_10_a` |
| Ex 10(b) | `Avar(δ̂₁,3SLS) = Avar(δ̂₁,2SLS)` | `exercise_4_10_A`, `exercise_4_10_sigma`, `exercise_4_10_b` |
| Ex 11 | pooled OLS as efficient GMM from (1) | `exercise_4_11` |
| Empirical exercises, pp. 317–322 | data work | not formalised (data) |
