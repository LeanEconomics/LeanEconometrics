# Corrections and departures: Hansen Chapter 9

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 9,
Hypothesis Testing, pp. 221–256. Theorems, formulas and exercises were read from the page images
(pp. 224–225, 230, 232–239, 241, 244–246, 248–250, 253). Lean names are relative to
`Hansen.HypothesisTesting`; every book item is located in the [source map](source-map.md).

## Printed errors

1. **Theorem 9.1, p. 224 — Assumption 7.4 is missing.** The theorem lists Assumptions 7.2 and
   7.3 only, but it is an application of Theorem 7.11, which needs `V_θ > 0`. Without it the
   conclusion is false: in the regression of `Y = 0` on a constant (Assumptions 7.2 and 7.3 hold
   for `r(β) = β`, `V_θ = 0`) the t-statistic with the consistent estimator `V̂_β = 0` is
   identically `0`, so `P[|T| > c] = 0` does not tend to `2(1 − Φ(c)) > 0`
   (`theorem_9_1_printed_false`, with `ttest_degenerate_assumption72`, `ttest_degenerate_avar`).
   The corrected theorem assumes Assumption 7.4 (`theorem_9_1`, `theorem_9_1_alpha`). The
   survey's remark that Theorems 9.2 and 9.8–9.11 also omit it was checked against the page
   images: they list Assumption 7.4; only Theorem 9.1 omits it.

2. **§9.15, p. 236 — the Moore–Penrose step.** "Let `A⁻` denote the Moore–Penrose generalized
   inverse … `(V̂R̂(R̂'V̂R̂)⁻¹R̂'V̂)⁻ = R̂(R̂'V̂R̂)⁻¹R̂'`" is false for the Moore–Penrose inverse
   (F1 `Econometrics.MatrixAlgebra.mp_hausman_printed_false`); `R̂(R̂'V̂R̂)⁻¹R̂'` is only a
   reflexive generalised inverse (F1 `mp_hausman_reflexive`). The Hausman statistic is
   nevertheless right: `β̂ − β̃_emd` lies in the column space of `A = V̂R(R'V̂R)⁻¹R'V̂`
   (`crit_hausman_range`), where the quadratic form is the same for every generalised inverse
   (F1 `mp_quadForm_invariant`), so `H` with the Moore–Penrose inverse, with
   `R(R'V̂R)⁻¹R'`, and the Wald statistic coincide (`crit_hausman_eq_wald`).

3. **§9.17, p. 238 — "`H₀ : β = 1` is equivalent to `H₀(s) : βˢ = 1` for any positive integer
   `s`".** False for even `s`: `β = −1` satisfies `β² = 1` (`nonlin_equiv_printed_false`). The
   equivalence holds for odd `s` (`nonlin_pow_eq_one_odd`); for even `s`, `βˢ = 1` iff `β = ±1`
   (`nonlin_pow_eq_one_even`), so the minimum distance statistic for `H₀(s)` is
   `n·min((β̂ − 1)², (β̂ + 1)²)/σ̂²` (`nonlin_md_even`) and equals `W₁` only when `β̂ ≥ 0`. (The
   asymptotic statements are unaffected when `β = 1` is the true value, since then `β̂ → 1`.)

4. **§9.17, p. 238 and Figure 9.2 — "in each case there are values of `s` for which the test
   statistic is significant".** With `n/σ̂² = 10` this holds for `β̂ = 0.8` (`W₁ = 0.4`,
   `W₁₀ > 3.84`, `nonlin_fig_9_2`) but fails for `β̂ = 1.6`: `W_s ≤ 3.6 < 3.84` for every
   `s ≥ 1` (`nonlin_fig_9_2_printed_false`, from `β̂ˢ − 1 ≤ sβ̂^{s−1}(β̂ − 1)`,
   `nonlin_pow_sub_one_le`); the plotted curve starts at `3.6` and decreases.

5. **§9.17, p. 241 — "the minimum distance statistic `J` which equals `W` with `r = 1` in the
   first example, and `|T₂|` in the second".** `J` equals `T₂²` (`nonlin_md_eq_T2_sq`; it is the
   Wald statistic of the linear form, `crit_jStar_eq_wald`), not `|T₂|`
   (`nonlin_md_abs_printed_false`: `T₂ = 2` gives `J = 4`); the two give the same test. "`r = 1`"
   should read "`s = 1`".

6. **Theorem 9.10, p. 249 — `θₙ = r(βₙ) = r₀ + n^{−1/2}h`.** `r₀` should be `θ₀`, as in (9.17)
   (`theorem_9_10`).

7. **Figure 9.3(a) and p. 248 (record only).** The second curve is labelled `α = 0.1`; the text
   and the curve (50% power at `δ = 2.33`, `π(1) = 9%`) are for `α = 0.01`. The text has "26% for
   `α = 0.0`" for `α = 0.05`.

8. **§9.19, p. 244 (record only).** "as shown in Table 8.2": the relevant table is Table 9.3
   (Chapter 8 has only Table 8.1).

9. **Exercise 9.22, p. 254 (record only).** It repeats Exercise 9.7 almost verbatim
   (`exercise_9_7` answers both).

10. **Exercise 9.20, p. 253 — the reported `R²`.** `R² = 0.20` with `SSE = 106` and `R² = 0.26`
    with `SSE = 100` imply total sums of squares `132.5` and `135.1…` for the same `Y`; no total
    sum of squares fits both (`exercise_9_20`). The F statistic `0.84` uses the SSEs only.

11. **Minor slips (record only).** p. 232: "`B₀ ⊂ β`" for `B₀ ⊂ B`; p. 245: Boole's inequality
    `P[⋃ⱼ Aⱼ] ≤ Σⱼ P[A_k]` (index `k` for `j`); p. 245: the power function is "increasing in
    `µ`" for `θ` (`power_z_mono`); p. 224: `2(1 − Φ(1.96)) = 0.05` is a rounding (as in Hansen
    Ch 7, corrections 4): the exact critical value is the quantile `Φ⁻¹(1 − α/2)`
    (`basic_two_sided_cv`).

12. **Theorem 9.6, p. 235 — implicit rank condition.** "Under 7.2, `E[e² | X] = σ² > 0` and `H₀`"
    omits the word "Assumption" and Assumption 7.3; for the linear hypothesis `R'β = θ₀` the rank
    condition `rank R = q` of (8.1) is needed for `W⁰` and `F` (otherwise `R'(X'X)⁻¹R` is
    singular). The formalised statements assume it (`theorem_9_6`, `theorem_9_6_asymptotic`).

## Departures

1. **Linear hypotheses for Theorems 9.4, 9.5, 9.7.** These are proved for `H₀ : R'β = θ₀`
   (`theorem_9_4`, `theorem_9_5`, `theorem_9_7`), where `J* = W`, `J⁰ = W⁰` and `H = W`
   algebraically. The nonlinear cases are not formalised: Hansen's proof (p. 233) needs the
   expansion (8.54) of `√n(β̂ − β̃)` jointly with `√n(β̂ − β)`, which Hansen Ch 8 proves only
   inside `theorem_8_10`.

2. **Covariance estimators.** As in Hansen Ch 7, the statistics take any consistent measurable
   `V̂_β` (HC0–HC3 qualify by Theorems 7.6–7.7). For Theorems 9.4 and 9.7 `V̂_β` is also taken
   symmetric and `V_β > 0` (as for Theorem 8.9 in Hansen Ch 8); the efficient minimum distance
   estimator is (8.25).

3. **Local alternatives (§§9.22–9.23).** The sequence of data-generating processes is
   `Yᵢ⁽ⁿ⁾ = Xᵢ'βₙ + eᵢ` with `e` the projection error of a sample satisfying Assumption 7.2
   (`yLocal`) and `√n(βₙ − β) → b`; then `√n(θₙ − θ₀) → h = R'b`, and if Hansen's exact form
   `θₙ = θ₀ + n^{−1/2}h` holds, this `h` is forced (`lp_local_h`). Hansen's (9.17)/(9.19) alone
   do not determine the behaviour of `βₙ` in directions that leave `θ` unchanged; the rate
   condition on `βₙ` is the one Hansen Ch 8 uses for (8.42). The covariance estimator on the
   `n`-th sample is any `V̂_β →p V_β`.

4. **p-values.** Uniformity of the asymptotic p-value `p = 1 − G(T) →d U[0, 1]` is proved for
   any continuous null distribution function (`basic_pValue_tendsto_uniform`); the book also
   assumes `G` strictly increasing, which is used only for the equivalence "`T > c` iff `p < α`"
   (`basic_reject_iff_pValue`).

5. **Theorem 9.6.** The algebraic identity `F = W⁰/q` is proved for the data-matrix statistics
   (`theorem_9_6`); the limit `F →d χ²_q/q` is proved for `F = W⁰/q` with Hansen Ch 7's
   sample-moment homoskedastic Wald statistic (`theorem_9_6_asymptotic`), the two forms of `W⁰`
   being related by (9.7) (`eq_9_7`).

6. **The exact power of §9.21.** "`Yᵢ` i.i.d. `N(θ, σ²)`" is the hypothesis
   `Y − θ𝟙 ~ N(0, σ²Iₙ)` on `ℝⁿ` (`power_z_test`).

7. **Bonferroni (§9.20).** The asymptotic bounds use the book's hypothesis
   `lim P[pⱼ < α] = α` (`bonf_asymptotic`, `bonf_corrected`); this holds for asymptotically
   uniform p-values (`bonf_uniform_lt`).

8. **`χ²_q(λ)` has no atoms** (`lp_ncChiSq_singleton`): needed for `P[W > c] → P[χ²_q(λ) > c]` in
   Theorem 9.11 and not in F3; proved here by the product decomposition of the standard Gaussian.
