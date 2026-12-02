# Corrections and departures: Hansen Chapter 8

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 8,
Restricted Estimation, pp. 196–220. Formulas were read from the clean TeX text layer and, for the
displays below, from the page images (pp. 197, 201, 206, 217, 218). Lean names are relative to
`Hansen.RestrictedEstimation`; every book item is located in the [source map](source-map.md).

## Printed errors

1. **§8.16, p. 217 — the `(2,2)` block in the proof of (8.28).** With `R'_⊥V_βR = 0` the book
   prints
   `R'_⊥V*_β(W)R_⊥ = R'_⊥V_βR_⊥ + R'_⊥WR(R'WR)⁻¹R'V_βR(R'WR)⁻¹R'WR_⊥`, and the same `W` in the
   next display. From (8.24), `V_β(W) = P_WV_βP_W'` with `P_W = I − W⁻¹R(R'W⁻¹R)⁻¹R'`, so the
   block is
   `R'_⊥V_βR_⊥ + R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥` (`W⁻¹` throughout,
   `sec_8_16_blocks`); the blocks are labelled `V*_β(W)` where `V_β(W)` is meant. The printed
   block is false: with `R = (1, 0)'`, `R_⊥ = (0, 1)'`, `V_β = I₂`, `W = [[2, 1], [1, 1]]` the
   printed term is `1/4` and the correct one `1` (`sec_8_16_printed_false`). The conclusion
   (8.28) is unaffected (`eq_8_28`, proved through
   `V_β(W) − V_β,emd = (P_W − P_{V⁻¹})V_β(P_W − P_{V⁻¹})'`, `md_diff_eq`).

2. **§8.9, p. 206 — "From Theorem 7.25 and equation (7.14)".** Chapter 7 has no Theorem 7.25;
   the asymptotic variance of `β̂₁` is the `(1,1)` block of `V_β` from Theorem 7.3, written out in
   (7.14) (Hansen Ch 7's `theorem_7_3`, `eq_7_14`). (8.25)–(8.34) are unaffected.

3. **§8.2, p. 197 — "λ is an s × 1 vector".** There are `q` constraints, so `λ` is `q × 1`
   (`clsLambda : q → ℝ`, `eq_8_6_8_7`).

4. **§8.4, p. 201 — the CLS `t`-statistic.** The book writes `s(β̂ⱼ) = √[V̂⁰_β̃]ⱼⱼ` and
   `T = (β̂ⱼ − βⱼ)/s(β̂ⱼ) ~ t_{n−k+q}`. For the CLS result both must use the CLS estimator,
   `T = (β̃ⱼ − βⱼ)/s(β̃ⱼ)` (`clsT`, `theorem_8_5`). On the same page, "from Exericise 8.1 we know
   `ẽ = (I − P + XAX')e`" should cite Theorem 8.1.3 (`theorem_8_1`).

5. **§8.4, pp. 201–202 — Theorem 8.5, the `t` law needs `[V⁰_β̃]ⱼⱼ > 0`.** When the
   restrictions fix `βⱼ` (e.g. an excluded regressor, (8.2)), `β̃ⱼ = βⱼ` and `[V⁰_β̃]ⱼⱼ = 0`
   (`cls_vzero_excluded`; in the instance `inst_gaussian_vzero`, `[V⁰]₂₂ = 0`), so `T` is `0/0`.
   Theorem 8.5's fourth part is proved under `[V⁰_β̃]ⱼⱼ > 0` (cf. §8.7's own proviso that `h` not
   lie in the range space of `R`).

6. **§8.4, p. 202 — "uncorrelated and hence independent".** In the homoskedastic linear
   regression model `β̂_ols − β̃_cls` and `β̃_cls` are uncorrelated (`eq_8_18`), but they are
   independent only under normality (e.g. `e₁, e₂` uncorrelated but dependent with `X = I₂` and
   the exclusion `β₂ = 0` gives `β̂ − β̃ = (0, e₂)`, `β̃ = (e₁, 0)`). Independence is proved for
   the normal regression model (`cls_indep_diff`); the Hausman equality (8.18) itself needs only
   the zero covariance (`eq_8_18`). No Lean counterexample to the non-normal claim is given.

7. **Exercise 8.22, p. 220 — the ratio restriction `β₁/β₂ = 2`.** As a set, `{β₁/β₂ = 2}`
   excludes `β₂ = 0`, and least squares over it need not have a minimiser: with `X = I₂`,
   `Y = (1, −2)'`, `SSE(2t, t) = 5t² + 5` has infimum `5` only at the excluded `t = 0`
   (`exercise_8_22_ratio_no_min`). The intended restriction is the linear `β₁ − 2β₂ = 0`
   (`exercise_8_22_a`, `exercise_8_22_b`).

8. **Proof of Theorem 8.10, p. 218 — "r(β) = 0 by Assumption 8.1".** Assumption 8.1 is the
   linear restriction `R'β = c`; `r(β) = 0` is Assumption 8.3.1 (`Assumption83.zero`, used in
   `theorem_8_10`).

9. **Consistency with Chapter 7 (§8.9, p. 207).** (8.32) `avar[β̂₁] = 2/3` agrees with the
   corrected `V_β = (2/3)[[1, 1/4], [1/4, 1]]` of Hansen Ch 7 (`jd_example_vbeta`; the printed
   `(4/3)[…]` on p. 169 is Chapter 7's corrections item 1). `Q₁₁·₂ = 3/4`, (8.33) `= 1` and
   (8.34) `= 5/8` are correct (`eq_8_32_8_34`).

10. **§8.13, p. 214 — the sign of the local-alternative bias.** From (8.41),
   `R'β̂ − c = R'(β̂ − βₙ) + δn^{−1/2}`, so
   `β̃_md = β̂ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R'(β̂ − βₙ) − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹δn^{−1/2}`; the book prints `+` before
   the last term, and hence (8.43) `√n(β̃_md − βₙ) →d N(δ*, V_β(W))`. The correct limit is
   `N(−δ*, V_β(W))` (`eq_8_43`, with the exact decomposition `asy_local_decomp`). The printed sign
   is impossible: `R'β̃_md = c` exactly, so `R'√n(β̃_md − βₙ) = −δ` for every `n ≥ 1`, whereas
   `R'δ* = δ` (`eq_8_43_printed_false`). (The display `N(0, V_β) + W⁻¹R(R'W⁻¹R)⁻¹δ` also omits
   the factor `I − W⁻¹R(R'W⁻¹R)⁻¹R'` in front of `N(0, V_β)`.)

## Departures and made-precise statements

11. **Conditioning on `X`.** As in Hansen Chapters 4–5 and Hayashi Chapter 1, statements
    "conditional on `X`" (Theorems 8.1–8.5, (8.16)–(8.18)) are proved for a fixed `X` of full
    column rank and a random error with `ErrorMoments … σ² 1` (homoskedastic regression) or
    `e ~ N(0, Iₙσ²)` (normal regression).

12. **CLS through Hayashi's restricted least squares.** Hansen's `R'β = c` (`R` is `k × q`) is
    Hayashi's `Rβ = r` with `R'` in place of `R`; `clsCoef` is defined as Hayashi's `rlsCoef` for
    `R'`, and (8.3), (8.6)–(8.8) are corollaries of Hayashi's `rls_min`, `rls_eq_of_min`,
    `rls_foc`, `rls_foc_unique`. (8.13) is proved from the definition (8.3) by substitution
    (Hayashi's `rls_eq_substitution`) instead of the book's block-inverse computation.

13. **Assumption 8.2 includes measurability of `Ŵ`.** Convergence in distribution of `β̃_md`
    (Theorems 8.7–8.10) needs measurable random variables; `Assumption82` records that `Ŵ` is
    measurable. All weights used (`Q̂_XX`, `V̂_β⁻¹`, constants) are measurable
    (`asy_assumption82_sxx`, `asy_assumption82_emd`, `inst_assumption82_const`).

14. **Theorem 8.9 assumes `V_β > 0`.** The weight `W = V_β⁻¹` requires `V_β` nonsingular, which
    Assumption 7.2 does not imply (`Ω` may be singular). `theorem_8_9` and `eq_8_37` take
    `V_β > 0` as a hypothesis (satisfied by the heteroskedastic design, `inst_asymptotic`).

15. **Theorem 8.10: consistency proved, not assumed.** The book's proof assumes `β̃ →p β`
    ("this can be shown with more effort"). `nl_consistent` proves it for minimum distance over
    any constraint set containing `β`, from `J(β̃) ≤ J(β)` and `Ŵ →p W > 0`. The theorem is
    proved for a given measurable minimiser `β̃` of the constrained problem (existence of a
    measurable minimiser is not addressed in the book), with a symmetric `Ŵ` (Hansen's weight
    matrices are symmetric; the gradient of `J` is `−2Ŵ(β̂ − β)` only then). "Continuously
    differentiable at the true `β`" (Assumption 8.3.2) is read as strict differentiability on a
    ball around `β` with Jacobian continuous at `β` (`Assumption83`), which is what the mean
    value expansion (8.52) and the Lagrange condition need. The CLS case is `Ŵ = Q̂_XX` by (8.21).

16. **Local alternatives: (8.42) as an input.** `eq_8_43` takes (8.42),
    `√n(β̂ − βₙ) →d N(0, V_β)`, as a hypothesis on the unrestricted estimator; Hansen's
    justification (the right side of (8.42) does not involve `βₙ`) for the triangular array
    `Y = X'βₙ + e` is not formalised. The misspecified-constraint results (8.38)–(8.40)
    (`eq_8_38`, `eq_8_40`) are proved in Hansen Ch 7's setting.

17. **(8.29).** The general partitioned identity `avar[β̃₁] = Q₁₁⁻¹Ω₁₁Q₁₁⁻¹` (the `(1,1)` block of
    `V_cls` under an exclusion restriction) is not formalised in general; it is verified in the
    heteroskedastic design ((8.33), `eq_8_32_8_34`). (8.30) and (8.31) are proved in general
    (`eq_8_30`, `eq_8_31`).
