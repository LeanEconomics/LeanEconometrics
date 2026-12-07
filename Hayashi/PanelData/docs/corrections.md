# Corrections and departures: Hayashi Chapter 5

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 5, pp. 323–364. Every
formula was read from the page images. Lean names are relative to `Hayashi.PanelData`; every
book item is located in the [source map](source-map.md).

## Errors in the text

1. **Proposition 5.2 and Appendix 5.A (i), pp. 335, 348: `Avar(q̂)` need not be nonsingular.**
   The appendix proves nonsingularity using the arrangement (5.A.12) of `xᵢ` as the distinct
   variables `(fᵢ₁', …, f_{iM}', bᵢ')'`; Proposition 5.2 asserts it for the general
   error-components model. It is false there: the two-period panel with `fᵢ = (ξᵢ, −ξᵢ)'`,
   `xᵢ = (ξᵢ, 1)`, `yᵢ = (εᵢ, ζᵢ)'` (independent standard normals) and `Σ = I₂` satisfies every
   assumption of the error-components model and (5.1.15), but `F̃ᵢ = Fᵢ` and
   `Avar(q̂) = Avar(β̂_FE) − D'Avar(δ̂_RE)D = 1/2 − 1/2 = 0` (`haus_counterexample`). So
   `prop_5_2` takes the positive definiteness of `Avar(q̂)` as a hypothesis, and
   `prop_5_2_arranged` proves it, via `appendix_5_A_posDef`, under the arrangement (5.A.12)
   with `M ≥ 2` (which the instance `pinst_arranged` satisfies).
2. **Appendix 5.A, (5.A.7), (5.A.9), (5.A.10), pp. 347–348: a missing transpose.** `B S B` and
   `B(Q ⊗ Σ_xx⁻¹)Σ_xz D` should read `B' S B` and `B'(Q ⊗ Σ_xx⁻¹)Σ_xz D` (`B` is not square in
   general). The algebra is proved with `B'` (`haus_alg`, `eq_5_2_21`).
3. **p. 335: "the Hausman statistic is guaranteed to be nonnegative in any finite sample".** This
   holds when `Avar̂(β̂_FE)` is computed with `V̂ = QΣ̂Q` for the same `Σ̂` used in `δ̂_RE`
   (`haus_H_nonneg`, with `hausAvarHat`). With another consistent `V̂` (such as the
   fixed-effects residual covariance (5.2.9)) the difference of the two variance estimates can
   be negative definite, and the statistic negative (`haus_diff_not_psd`: `2 − 3 = −1`).
4. **Review Question 5.1.1, p. 329: "(5.1.4) is satisfied when `E(xᵢxᵢ')` is nonsingular".**
   (5.1.4) is equivalent, given a nonsingular `E(xᵢxᵢ')`, to the stacked selection matrix
   `H = (D₁', …, D_M')'` having full column rank (`review_5_1_1_ident`); this fails when one
   variable is both a time-varying regressor and a common regressor (`review_5_1_1_counter`).
   The hint ("`zᵢₘ` is a subset of `xᵢ`") needs the regressors to be distinct.
5. **Analytical Exercise 2(f), (14), p. 354.** The residual is `ŷᵢ − F̂ᵢβ̂_FE`; the printed
   `F̂ᵢδ̂_FE` should read `F̂ᵢβ̂_FE` (`gmPsiHat`, `exercise_5_2_f`).
6. **Proposition 5.4, p. 340: identification for unbalanced panels.** The proof needs
   `E(F̃ᵢ'F̃ᵢ)` nonsingular with the group-specific `Q` of (5.3.5); (5.1.15), stated with the
   balanced `Q` of (5.1.10), does not imply it: a group observed in one period has `F̃ᵢ = 0`
   (`unb_single_obs`) although the balanced `Q` does not annihilate its `Fᵢ`
   (`unb_balanced_Q_ne`). `UnbModel` assumes the nonsingularity of `E(F̃ᵢ'F̃ᵢ)` directly.

## Departures (hypotheses made explicit)

7. **Proposition 5.4: a singular middle matrix.** The asymptotic normality of `β̂_FE` does not
   need `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` nonsingular; the limit `N(0, A⁻¹SA⁻¹)` is proved with `S` positive
   semi-definite (`feasy_normal`). In the balanced error-components model it is positive
   definite (`exercise_5_7_b`), but not necessarily for unbalanced panels.
8. **Orthogonality (5.1.8) and conditional homoskedasticity (5.1.5).** Stated, as in (5.1.3),
   with `xᵢ` the union of the regressors (`ECModel.orth_α`, `ECModel.orth_η`), and (5.1.5) as
   Chapter 4's Assumption 4.7 conditioning on `(xᵢ, xᵢ)` (`ECModel.homo`). The finiteness of
   the second moments the book takes for granted is assumed (`x_sq`, `α_sq`, `eps_sq`, `g_sq`).
9. **Proposition 5.3(b) and Proposition 5.4(b): "some appropriate finite fourth-moment
    assumption".** Stated as the integrability of the products
    `f̃ₘₐη̃ₘf̃ₕᵦη̃ₕ`, `f̃ₘₐη̃ₘf̃ₕᵦf̃ₕ꜀`, `f̃ₘₐf̃ₘᵦf̃ₕ꜀f̃ₕ_d` (`prop_5_3_b`, `prop_5_4_b`).
10. **Proposition 5.3(a) / 5.4: `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` finite.** Assumed as the square integrability of
    `F̃ᵢ'η̃ᵢ` (`UnbModel.g_sq`); for the balanced model it follows from (5.1.6)'s
    `E(gᵢgᵢ')` finite (`prop_memLp_Fv`).
11. **Analytical Exercise 1(c), p. 351.** The conditional moments `E(ηᵢ | W) = 0` and
    `E(ηᵢηᵢ' | W) = σ²I` are derived in the book from the i.i.d. sampling; Mathlib has no
    conditional-independence lemma for conditional expectations given the whole sample, so
    the small-sample results (unbiasedness, the variance, the unbiased `s²`) are proved for a
    fixed design `W` with `E(η) = 0` and `E(ηη') = σ²I` (`exercise_5_1_c_unbiased`,
    `exercise_5_1_c_var`, `exercise_5_1_c_s2`). The conditioning step itself is now proved,
    `E(η | W) = 0` and `E(ηη' | W) = σ²I_{Mn}` from (i)–(iii) (`exercise_5_1_c_cond`, from F3's
    conditional independence lemma `cei_condExp_sup_indep_eq`).
12. **Analytical Exercise 2(c)–(g).** The transformed `M − 1` equation system is represented as
    an error-components model with no common regressors (`B` with no columns, `γ` empty), no
    individual effect and error covariance `C'ΣC`; its coefficient is indexed by
    `p ⊕ PEmpty`, and `gm_block_SFF`, `gm_block_SFy`, `gm_inl_inv` translate to the `β`
    block. The equivalence of its identification condition with (5.1.15) uses `E(xᵢxᵢ')`
    nonsingular (`gm_ident_iff`).
13. **Numerical identities.** Lean's inverse of a singular matrix is `0`, so every estimator is
    defined in every sample. The numerical equalities of Analytical Exercise 2(d), (e), (h)
    (`exercise_5_2_d`, `exercise_5_2_e_formula`, `exercise_5_2_h`) are stated on samples with
    `S_xx` (and `Ψ̂`, `σ̂²`) nonsingular.
14. **Analytical Exercise 4.** The dynamic model is stated with `|ρ| < 1`, `M ≥ 2` and
    `σ_η² ≠ 0`, and the exact bias formula needs `ρ ≠ 1` (`exercise_5_4_c_bias`,
    `exercise_5_4_d`); the inconsistency also needs `E(F̃ᵢ'F̃ᵢ)` nonsingular, as the book says.
15. **Unbalanced panels (5.3.7).** "No selectivity bias" is stated as
    `E(fᵢₘₐηᵢₕ | dᵢ) = 0` almost surely, with the conditional expectation given `σ(dᵢ)`
    (`UnbModel.no_select`); the missing rows are zero as in (5.3.3) (`fill_F`, `fill_e`).
16. **Review Question 5.3.2.** The starred (compressed) vectors have a group-specific length
    `Mᵢ`, so the statement is the equality of each group's summands of (5.2.4)
    (`review_5_3_2`); the estimators are then equal.
