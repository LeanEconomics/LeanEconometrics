# Source map: Hayashi Chapter 5, Panel Data

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 5, pp. 323–364. All
formulas were read from the page images (the text layer drops displayed equations). Lean names
are relative to `Hayashi.PanelData`; modules are in `HAYPanelData/`. "Ch 4" is
`Hayashi.MultipleEquationGMM`. Departures and errors in the text are in
[corrections](corrections.md).

Conventions: the `M` periods are indexed by any finite type `ι`, the variables of `xᵢ` by `k`,
the coefficients `β` by `p` and `γ` by `q`. The panel is an i.i.d. sample `Xᵢ` of observations
in a measurable space `O`, from which `yᵢ`, `xᵢ`, `αᵢ` are read by measurable maps; `fᵢₘ = Aₘ'xᵢ`,
`bᵢ = B'xᵢ`. Stacked indices are `Σ _ : ι, k`; `Σ ⊗ B` is Ch 4's `kronS` (`exKron` when
rectangular). Lean's inverse of a singular matrix is `0`, so estimators are defined in every
sample. Analytical Exercises are cited as "Ex."; review questions as "RQ".

## §5.1 The error-components model (pp. 323–329) — `ErrorComponents`, `Within`, `Identification`, `ReviewQuestions`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.1.1)–(5.1.1″), (5.1.12) | the system with `zᵢₘ = (fᵢₘ', bᵢ')' = Dₘ'xᵢ`, `δ = (β', γ')'` | `ecY`, `ecX`, `ecD`, `ecZ`, `ecDelta`, `ecF`, `ecEps`, `ec_olsErr` |
| (5.1.2) | random sample | `ECModel.iid` |
| (5.1.3) | `xᵢ` the union; orthogonality of `xᵢ` and `εᵢₘ` | `ecX`, `ec_orth_eps` |
| (5.1.4) | identification `E(Zᵢ ⊗ xᵢ)` full column rank | `ECModel.ident` (Ch 4 Assumption 4.4′) |
| (5.1.5) | conditional homoskedasticity | `ECModel.homo` |
| (5.1.6), (5.1.6′) | `E(gᵢgᵢ')` nonsingular ⇔ `Σ`, `E(xᵢxᵢ')` nonsingular | `ECModel.S_nonsing`, `eq_5_1_6'` |
| (5.1.7) | `εᵢₘ = αᵢ + ηᵢₘ` | `ecEta` |
| (5.1.8a)–(5.1.8b) | orthogonality of `xᵢ` to `αᵢ`, `ηᵢₘ` | `ECModel.orth_α`, `ECModel.orth_η` |
| p. 324 | random-effects estimator: Prop 4.7 applies | `ec_prop_4_7` |
| p. 329 | the error-components model | `ECModel` |
| (5.1.9) | the regression in Example 5.2 (definition only) | instance of `ecZ` |
| (5.1.10) | `Q = I_M − 1_M(1_M'1_M)⁻¹1_M'` | `withinQ`, `eq_5_1_10`, `within_Q_idem`, `within_Q_transpose`, `within_Q_rank` |
| (5.1.11) | `Qyᵢ` = deviations from group means | `eq_5_1_11` |
| (5.1.12) | `Zᵢ = (Fᵢ ⋮ 1_Mbᵢ')`, `γ` unidentified after `Q` | `ecD`, `eq_5_2_1` |
| (5.1.13)–(5.1.14) | reparameterisation of the intercepts in Example 5.2 | `eq_5_1_14` |
| (5.1.15) | fixed-effects identification `E(QFᵢ ⊗ xᵢ)` full column rank | `FEIdent`, `ecQFx` |
| RQ 5.1.1 | the error-components model satisfies Prop 4.7's conditions | `review_5_1_1` |
| RQ 5.1.1 | (5.1.4) under `E(xᵢxᵢ')` nonsingular (corrected) | `review_5_1_1_ident`, `review_5_1_1_counter` |
| RQ 5.1.2 | another reparameterisation | `review_5_1_2` |
| RQ 5.1.3 | without reparameterisation (5.1.15) fails | `review_5_1_3`, `review_5_1_3_dummies` |

## §5.2 The fixed-effects estimator (pp. 329–337) — `FixedEffects`, `Asymptotics`, `Propositions`, `Hausman`, `ReviewQuestions`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.2.1)–(5.2.2) | `Qyᵢ = QFᵢβ + Qηᵢ`; transformed data | `eq_5_2_1`, `prop_Qy`, `ecFt`, `ecEt` |
| (5.2.3) | pooled transformed sample | `pStack`, `vStack`, `fe_pStack_mul`, `fe_pStack_gram` |
| (5.2.4) | the fixed-effects estimator; pooled OLS on transformed data | `feCoef`, `eq_5_2_4`, `feEstT`, `ecFE` |
| (5.2.5) | sampling error | `eq_5_2_5`, `eq_5_2_5_generic`, `feasy_decomp` |
| (5.2.6) | `E(fᵢₘηᵢₕ) = 0` | `FEModel.orth` |
| Prop 5.1(a), (5.2.7) | consistency, asymptotic normality under (5.1.5) | `prop_5_1_a` |
| Prop 5.1(b), (5.2.8)–(5.2.9) | consistent `Avar̂` with `V̂` | `prop_5_1_b`, `feAvarHomo`, `feVhat`, `feasy_plim_Vhat`, `feasy_homo_avar` |
| (5.2.10) | `E(Fᵢ'Qηᵢ) = 0` | `eq_5_2_10` |
| (5.2.11) | `E(η̃ᵢη̃ᵢ') = QΣQ`, the middle matrix | `eq_5_2_11` |
| (5.2.12)–(5.2.14) | spherical case | `eq_5_2_12`, `eq_5_2_13`, `eq_5_2_14` |
| (5.2.15) | the within SSR | `feSSR`, `eq_5_2_15`, `feSSRn` |
| (5.2.16)–(5.2.17), p. 334 | `SSR/(Mn − n − #β)`; degrees of freedom | `eq_5_2_17`, `fe_sum_transformed`, `fe_tvalue_overstatement` |
| (5.2.18)–(5.2.20) | Hausman: `q̂ = β̂_FE − β̂_RE`, `D` | `hausQ`, `hausD`, `haus_hausD_delta` |
| (5.2.21) | `Avar(q̂) = Avar(β̂_FE) − Avar(β̂_RE)` | `eq_5_2_21`, `haus_alg` |
| (5.2.22), p. 335 | the Hausman statistic and its `Avar̂` | `hausAvarHat`, `haus_avar_consistent`, `haus_q_normal` |
| Prop 5.2 | Hausman statistic → `χ²(#β)` | `prop_5_2` (PD hypothesis), `prop_5_2_arranged` |
| p. 335 | the statistic is nonnegative in any sample (corrected) | `haus_H_nonneg`, `haus_diff_not_psd` |
| Prop 5.3(a), (5.2.23) | without (5.1.5) | `prop_5_3_a`, `feasy_consistent`, `feasy_normal` |
| Prop 5.3(b), (5.2.24) | robust `Avar̂` | `prop_5_3_b`, `feAvarRob`, `feasy_plim_Srob`, `feasy_robust_avar` |
| p. 331 | the error-components model with (5.1.15) satisfies Props 5.1, 5.3 | `prop_feModel_of_ecModel`, `FEModel` |
| RQ 5.2.1 | no `αᵢ`–`ηᵢ` orthogonality needed | `review_5_2_1` |
| RQ 5.2.2 | dropping one transformed equation is not FE | `review_5_2_2` |
| RQ 5.2.3 | cross orthogonalities matter | `review_5_2_3`, `exercise_5_4_d` |
| RQ 5.2.4 | `E(η̃ᵢη̃ᵢ')` singular | `review_5_2_4` |
| RQ 5.2.5 | consistency of (5.2.9) | `review_5_2_5` |
| RQ 5.2.6 | what the Hausman test tests | `review_5_2_6_a`, `review_5_2_6_b`, `review_5_2_6_c`, `review_5_2_6_d` |

## §5.3 Unbalanced panels (pp. 337–341) — `Unbalanced`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.3.1)–(5.3.4) | `dᵢ`, `Mᵢ`, zero-filled data, the model | `UnbModel` (`d01`, `fill_F`, `fill_e`, `model`) |
| (5.3.5) | `Q = I_M − dᵢ(dᵢ'dᵢ)⁻¹dᵢ'` | `annihD`, `eq_5_3_5`, `unb_annihD_idem`, `unb_annihD_transpose`, `unb_annihD_mulVec_self`, `unb_annihD_one` |
| (5.3.6) | deviations from the available-observation mean | `eq_5_3_6` |
| (5.3.7) | no selectivity bias | `UnbModel.no_select` |
| (5.3.8)–(5.3.10) | `E(Fᵢ'Qηᵢ) = 0` | `eq_5_3_8`, `eq_5_3_9`, `eq_5_3_10` |
| Prop 5.4 | conclusions of Prop 5.3 | `prop_5_4_a`, `prop_5_4_b` |
| p. 340 | identification (corrected) | `unb_single_obs`, `unb_balanced_Q_ne` |
| RQ 5.3.1 | `Q` for `dᵢ = (1, 0, 1)'` | `review_5_3_1` |
| RQ 5.3.2 | compressed data give FE | `review_5_3_2`, `unb_sel_Q` |
| RQ 5.3.3 | pooled OLS on unbalanced panels | `review_5_3_3_ab`, `review_5_3_3_c` |

## §5.4 Application: convergence (pp. 341–346) — `Growth`, `Nickell`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.4.1)–(5.4.3) | partial adjustment solution, `ρ < 1` | `eq_5_4_2`, `growth_rho_lt_one` |
| (5.4.4)–(5.4.5) | output per effective worker | `eq_5_4_5` |
| (5.4.6)–(5.4.7), (5.4.6′) | the convergence equation, growth form | `eq_5_4_6`, `eq_5_4_6'` |
| (5.4.8)–(5.4.9) | the dynamic panel form | `eq_5_4_8` |
| footnote 6 | measurement error in output | `growth_footnote_6` |
| (5.4.10)–(5.4.11) | first differencing removes `αᵢ` | `eq_5_4_11` |
| p. 345 | `E(yᵢ₁ηᵢ₁) = Var(ηᵢ₁)` | `nickell_p345` |
| RQ 5.4.1 | technical progress need not be constant | `review_5_4_1` |
| RQ 5.4.2 | the two-equation system and its instruments | `review_5_4_2_a`, `review_5_4_2_b` |

## Appendix 5.A (pp. 346–350) — `Hausman`, `Instance`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.A.1)–(5.A.4) | `√n(β̂_FE − β)` and `√n(δ̂_RE − δ)` as linear functions of `√n ḡ`; `QZᵢ = (QFᵢ ⋮ 0)` | `haus_struct`, `haus_Sxz_eq`, `haus_sxz_eq` |
| (5.A.5)–(5.A.7) | `√n q̂ = M_q√n ḡ + o_p(1)` and `Avar(q̂)` | `hausMq`, `haus_q_normal`, `eq_5_2_21` |
| (5.A.8)–(5.A.10) | the algebraic identity (with `B'`) | `haus_alg`, `haus_H_nonneg` |
| (5.A.11)–(5.A.14) | arrangement of `xᵢ`, `A`, `B`, `H` | `arrA`, `arrB`, `ecH`, `haus_arr_H_rank`, `haus_arr_Aq_rank` |
| (5.A.15) | linear independence of `[(U ⊗ I)H ⋮ (Q ⊗ I)A]` | `appendix_5_A_15` |
| Newey's Lemma A.5 (cited) | `rank(AB) = rank[C ⋮ B] − #cols(C)` | `haus_newey_lemma_A5` |
| (i) | `Avar(q̂)` nonsingular under the arrangement; false in general | `appendix_5_A_posDef`, `haus_counterexample` |

## Analytical exercises (pp. 350–358)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex. 1(a) | LSDV: `M_D = Iₙ ⊗ Q`, the `F` coefficients are FE | `lsdvD`, `exercise_5_1_MD`, `lsdv_MD_stack`, `exercise_5_1_a` |
| Ex. 1(b) | `aᵢ = ȳᵢ − f̄ᵢ'b` | `exercise_5_1_b` |
| Ex. 1(c) | SSR equality; small-sample unbiasedness, variance, `s²` | `exercise_5_1_c_ssr`, `exercise_5_1_c_unbiased`, `exercise_5_1_c_var`, `exercise_5_1_c_s2` |
| Ex. 1(c) | `E(η | W) = 0`, `E(ηη' | W) = σ²I` from i.i.d. sampling | `exercise_5_1_c_cond` (module `FixedEffectsRandomSample`; `σ(W) = σ(F₁, …, Fₙ)`, `D` non-random; from F3's `cei_sample_errors_vec`; corrections, item 11) |
| Ex. 2, (8), (11) | `C(C'C)⁻¹C' = Q` | `exercise_5_2_11` |
| Ex. 2(a) | first differences and truncated `Q` satisfy (8) | `firstDiff`, `exercise_5_2_a_diff`, `truncQ`, `exercise_5_2_a_trunc` |
| Ex. 2(b), (9) | the `M − 1` transformed equations | `gmA`, `gmY`, `gm_F`, `gm_eps`, `gm_eta`, `exercise_5_2_b` |
| Ex. 2(c) | the transformed system satisfies the random-effects assumptions | `exercise_5_2_c`, `gm_ident_iff`, `gm_rank_eq`, `exercise_5_2_c_S` |
| Ex. 2(d), (10) | FE as GMM with `Ŵ = (C'C)⁻¹ ⊗ S_xx⁻¹` | `exercise_5_2_d`, `gm_re_fe`, `gm_block_SFF`, `gm_block_SFy` |
| Ex. 2(e), (12)–(13) | efficient GMM and its `Avar` | `exercise_5_2_e_formula`, `exercise_5_2_e`, `exercise_5_2_e_avar` |
| Ex. 2(f), (14) | `Ψ̂` consistent | `gmPsiHat`, `gm_PsiHat_eq`, `exercise_5_2_f` |
| Ex. 2(g) | Sargan's statistic | `exercise_5_2_g` |
| Ex. 2(h), (15)–(16) | `Ψ̂ = σ̂²C'C` gives FE | `exercise_5_2_h`, `exercise_5_2_h_psi` |
| Ex. 2(i) | invariance to `C ↦ CA` | `exercise_5_2_i` |
| Ex. 3 | `plim SSR/n = (M − 1)σ_η²` | `exercise_5_3`, `exercise_5_3_hint` |
| Ex. 4(a) | the dynamic model as (5.1.1″) | `nickY`, `nickF`, `exercise_5_4_a` |
| Ex. 4(b) | `E(yᵢₘηᵢₕ) = 0`, `m < h` | `exercise_5_4_hint`, `exercise_5_4_b` |
| Ex. 4(c) | `E(yᵢₘηᵢₕ) = ρ^{m−h}σ²`; `E(Fᵢ'Qηᵢ)` exactly | `exercise_5_4_c`, `exercise_5_4_bc`, `exercise_5_4_c_bias`, `nickell_double_sum`, `nickell_pos` |
| Ex. 4(d) | FE inconsistent in the dynamic model | `exercise_5_4_d`, `nickell_plim_bias`, `nickell_not_tendsto` |
| Ex. 5(a) | `E(F̃ᵢ'F̃ᵢ)` positive definite under (5.1.15) | `exercise_5_5_a`, `exercise_5_5_a_hint` |
| Ex. 5(b) | `E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ]` nonsingular | `exercise_5_5_b` |
| Ex. 5(c) | `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)` nonsingular | `exercise_5_5_c` |
| Ex. 6(a) | `Fᵢ = (I_M ⊗ xᵢ')A` | `ecAst`, `exercise_5_6_a` |
| Ex. 6(b) | (5.1.15) ⇔ `rank[(Q ⊗ I_K)A] = #β` | `ecAq`, `idn_Aq_eq`, `idn_QFx_eq`, `exercise_5_6_b` |
| Ex. 7(a) | `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` | `exercise_5_7_a` |
| Ex. 7(b) | `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` nonsingular | `exercise_5_7_b` |
| Empirical exercises (pp. 358–364) | data analysis | not formalised: numerical work on a data set, not mathematical claims |

## Non-vacuity — `Instance`

| Bundle | Instance |
| --- | --- |
| `ECModel` (and Prop 4.7 via `review_5_1_1`) | `pinst_ecModel`, `pinst_arranged`, `pinst_cx_model` |
| `FEModel` (Props 5.1, 5.3) | `pinst_feModel` |
| `ECModel` with `arrA`, `arrB` and `FEIdent` (Prop 5.2 arranged) | `pinst_arranged` |
| `UnbModel` (Prop 5.4) | `pinst_unbModel`, via `unb_of_feModel` |
