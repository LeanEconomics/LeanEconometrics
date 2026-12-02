# Corrections and departures: Hansen Chapter 5

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 5,
Normal Regression, pp. 138–155. Every formula used was read from the page images or the (clean
TeX) text layer. Lean names are relative to `Hansen.NormalRegression`; every book item is located
in the [source map](source-map.md).

## Printed errors

1. **(5.20), p. 153 — the information matrix is misprinted.** The lower-right entry of
   `𝓘 = var[(∂ℓ/∂β, ∂ℓ/∂σ²) | X]` is printed as `2σ⁴/n`. The variance of the `σ²`-score
   `(2σ⁴)⁻¹Σᵢ(eᵢ² − σ²)` is `n·2σ⁴/(4σ⁸) = n/(2σ⁴)`, so
   `𝓘 = diag(X'X/σ², n/(2σ⁴))` (`eq_5_20`, also `exercise_5_11`; the computation is Hayashi's
   `eq_1_5_15`). The printed entry is false whenever `n ≠ 2σ⁴`, e.g. `n = 1`, `σ = 1`
   (`eq_5_20_printed_false`, with `eq_5_20_printed_false_instance`). The printed inverse
   `𝓘⁻¹ = diag(σ²(X'X)⁻¹, 2σ⁴/n)` is the inverse of the corrected matrix (Hayashi's `eq_1_5_16`),
   and the text's conclusions (the bound `2σ⁴/n` for `σ²`) are correct.

2. **§5.4, p. 142 — wrong cross-reference.** "This result can also be deduced from Theorem 5.3.7."
   Theorem 5.3.7 is the Student `t` law; the conditional normal distribution is Theorem 5.3.8
   (F3's `gc_condDistrib`; the section's result is `nd_sec_5_4`).

3. **§5.13, p. 152 — label slip.** "Similarly, under `H₀`, `nσ̃² = e'M₁e` where `M = Iₙ − P₁`":
   the matrix defined there is `M₁ = Iₙ − P₁` (used as such in `lr_annDiff`, `theorem_5_13`).

4. **Exercise 5.9, p. 154 — false as printed for weakly increasing `g`.** "where `g(·)` is
   monotonically increasing … show that `P[θ ∈ Ĉ_θ] = P[β ∈ Ĉ_β]`." For a weakly increasing `g` the
   transformed interval `[g(L), g(U)]` can cover `θ = g(β)` when `[L, U]` does not cover `β`:
   with `g = 0`, `L = U = 1`, `β = 0` the coverage probabilities are `1` and `0`
   (`exercise_5_9_printed_false`). For strictly increasing `g` the events coincide
   (`exercise_5_9`); the confidence interval for `σ` is `exercise_5_9_sigma`.

## Departures

5. **Conditioning on `X`.** As in Hayashi's Chapter 1 project (its corrections, item 10) and
   Hansen's Chapter 4 project (item 9), "`| X`" is formalised for a fixed `n × k` regressor matrix
   `X` with `X'X` nonsingular and a random error `e ~ N(0, Iₙσ²)`; `Y = Xβ + e`. The laws obtained
   do not depend on `X`. The model is non-vacuous (`nr_instance`).

6. **(5.3), p. 143 — existence of the MLE.** The maximiser of the log-likelihood over `σ² > 0`
   exists only if the residual vector is nonzero; with a perfect fit the log-likelihood is
   unbounded above (`lik_unbounded_of_resid_zero`). Under the normal regression model with `n > k`
   the residual vector is nonzero almost surely (`lik_resid_pos_ae`), and the MLE statements
   (`eq_5_3`, `eq_5_4_5_5`, `eq_5_6`, `eq_5_18`, `exercise_5_10`) carry the hypothesis
   `ê'ê > 0`.

7. **Theorem 5.1.4, p. 139** is proved for every `r > −1` (`theorem_5_1_4`), which contains the
   printed range `r > 0`; Theorem 5.1.3 also holds for `m = 0`.

8. **Theorem 5.3.2, p. 141** ("uncorrelated if and only if independent") is stated with
   "uncorrelated" meaning that every cross-covariance `cov(Xᵢ, Yⱼ)` vanishes (`theorem_5_3_2`).

9. **§5.4, p. 142** is proved for vector `Y` as well as scalar `Y`: `E[e | X] = 0` and
   `E[eeᵀ | X] = E[eeᵀ]` coordinatewise (`nd_sec_5_4`); the scalar case is `κ = Fin 1`.

10. **Exercise 5.6, p. 153** needs every leverage `hᵢᵢ < 1`, so that the leave-one-out errors are
    defined and equal `(1 − hᵢᵢ)⁻¹êᵢ` ((3.45)); this is a hypothesis of `exercise_5_6`.

11. **Exercise 5.7, p. 154** is stated entrywise: every entry of `V̂^HC0`, …, `V̂^HC3` is
    independent of `β̂` (`exercise_5_7`).

12. **Exercise 5.8, p. 154** is proved for a law with a density `f` satisfying `f(−x) = f(x)`
    (`exercise_5_8`), by reducing it to F3's `quantile_cdf_neg` (symmetric law without atoms).

13. **Theorem 5.13, p. 152** is proved with the book's own argument (Cochran's theorem for
    `e'(M₁ − M)e` and `e'Me`); the critical value with `P[F_{q,n−k} ≥ c] = α` exists
    (`lr_fDist_critical`).

## Not formalised

14. **Theorem 5.10, p. 149** (`n − k ≥ 61` ⇒ the `±2` standard-error interval (5.10) has coverage at
    least `0.95`). It rests on a certified numerical bound on a Student `t` quantile,
    `q_{0.975}(t₆₁) ≤ 2` (the true value is about `1.9996`, so the margin in coverage is about
    `4·10⁻⁵`), and on monotonicity of `t` quantiles in the degrees of freedom; neither the `t`
    density nor certified quadrature for it is available (F3, departure 3). The claim itself is
    correct by standard tables (`q_{0.975}(t₆₀) ≈ 2.0003 > 2`, so the threshold 61 is sharp).

15. **The multivariate normal density** (p. 141) is not derived; Mathlib defines
    `multivariateGaussian` as a pushforward (F3, departure 3). The univariate density and the
    likelihood are used directly (`lik_density_product`, `eq_5_2`).

16. **Theorem 5.5 (Kinal), p. 145** is deferred (proposal decision 6).
