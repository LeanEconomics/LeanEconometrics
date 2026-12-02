# Corrections and departures: Hayashi Chapter 7

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 7, pp. 445–506. Every
formula was read from the page images. Lean names are relative to `Hayashi.ExtremumEstimators`
unless prefixed; F6 names are relative to `Econometrics.ExtremumEstimators`
(`Foundations/ExtremumEstimators`). Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Footnote 7, p. 461 — sign.** "A necessary condition for a twice differentiable function
   `h(x₁, …, x_p)` to be concave is that `∂²h/(∂x_j)²` be non-negative" should read
   non-positive. Proved in F6 (its corrections, item 1): the corrected `footnote_7` and the
   counterexample `footnote_7_printed_false`. The footnote's point, that the normal regression
   log likelihood is not concave in `(β, σ²)`, is `example_7_7_not_concave` here.
2. **Review Question 7.2.1, p. 468 — wording.** The question titled "Necessity of density
   identification" asks to "show the necessity of conditional mean identification"; the hint and
   the title concern conditional *density* identification. Formalised as such in F6
   (`review_7_2_1`, F6 corrections item 2).
3. **After (7.3.25), p. 478 — the braces term.** "The term in braces in (7.3.22) is between 0
   and 2" is false: the term equals `−m(v)(v + m(v))` for `y = 1` (`m = φ/Φ`) and
   `−λ(v)(λ(v) − v)` for `y = 0` (`λ = φ/(1 − Φ)`), and lies in `(−1, 0)` for every `v`
   (`prob_hessFac_true`, `prob_hessFac_false`, `example_7_11_braces`, from F3's truncated-normal
   variance bounds). Counterexample to the printed claim: `example_7_11_printed_false` (the term
   is never `≥ 0`). The conclusion (7.3.26) `‖H(w; θ)‖ ≤ 2‖xx'‖` holds, and with the constant 1:
   `eq_7_3_26`.
4. **Review Question 7.3.3, p. 486 — printed answer.** The question asks whether the first
   estimator (7.3.14) of `Avar(θ̂)` in the linear regression model gives
   `Avar(β̂) = σ̂²((1/n)Σ x_t x_t')⁻¹`; the printed answer is "No". At the ML estimate the average
   Hessian is block diagonal (the cross block `−(1/n)Σ x_tε̂_t/σ̂⁴` vanishes by the normal
   equations, and `(1/n)Σ(1/(2σ̂⁴) − ε̂_t²/σ̂⁶) = −1/(2σ̂⁴)`), so
   `−[(1/n)ΣH(w_t; θ̂)]⁻¹ = diag(σ̂²((1/n)Σ x_t x_t')⁻¹, 2σ̂⁴)` and the answer is **yes**
   (`rn_hbar_ml`, `rn_first_avar`, `review_7_3_3`). The answer "No" is correct for the second
   estimator (7.3.15): with an intercept only and `y = (0, 1, 5)`, the `β`-entry of
   `{(1/n)Σ s s'}⁻¹` is `7203/450 ≠ 14/3 = σ̂²` (`rn_opg_ne`).

## Departures (formulation)

5. **Vectors and data.** Parameters and regressors are `Fin p → ℝ` with the dot product, as in
   F6; the binary `y` of the probit model is a `Bool` (`y.toNat` in the formulas). Asymptotic
   results that use F4's Slutsky machinery (`review_7_4_5`, `eff_J`) use `EuclideanSpace`.
6. **Derivatives along lines.** Scores and Hessians ((7.3.17), (7.3.21)–(7.3.22)) are stated as
   derivatives of `t ↦ m(w; θ + td)` and of the directional score, for every direction `d`; the
   Hessian is a bilinear form `(d, d') ↦ d'Hd'` (`rnHess`) or `{braces}·(x'h)(x'k)`
   (`probHessFac`).
7. **Example 7.8.** The consistency theorem `example_7_8` assumes `E(y_t²) < ∞` and
   `E‖x_t‖² < ∞` (Hayashi takes `E(ε_t²) = σ₀²` finite as given), and is proved for the
   estimator computed in Example 7.7's parameters, `θ̂ = τ⁻¹(λ̂)` (F6's `prop_7_4_reparam`, which
   also shows that `θ̂` maximises the original objective). Conditional density identification is
   proved from the normal density directly (two normal densities with different parameters agree
   at finitely many `y` unless `σ² = σ₀²` and `x'β = x'β₀`, `nr_section_null`).
8. **Example 7.9.** `E‖x_t‖² < ∞` is assumed ("`E(x_t x_t')` exists and is finite").
9. **(7.3.18).** "`ε_t | x_t ~ N(0, σ₀²)`" is formalised as `ε_t` independent of `x_t` with law
   `N(0, σ₀²)`; Review Question 7.3.2 is the conditional statement given `x`. The Gaussian moments
   `E ε³ = 0`, `E ε⁴ = 3σ⁴` are proved by integration by parts (`rn_std_moments`).
10. **(7.3.19).** Proved from the convergence of the sample moments `(1/n)Σ x_t x_t'`,
    `(1/n)Σ x_tε_t`, `(1/n)Σ ε_t²` (which the ergodic theorem supplies) and of `(β̃, σ̃²)`; the
    average Hessian is written as a function of these moments (`rnHbarF`).
11. **(7.3.23)–(7.3.24).** The conditional identities are proved for the probit probabilities
    given `x` (`eq_7_3_23`); the unconditional (7.3.24) assumes the expectations exist and uses
    `E(y | x) = Φ(x'θ₀)` with the law of total expectations (`eq_7_3_24`).
12. **(7.3.37) and the `J` statistic.** Hayashi cites both (Newey–McFadden Theorem 5.1 and §9.5).
    `eq_7_3_37` assumes the "technical condition" in the form of its two consequences: the
    interchange `G = −E[gs']` and positive semidefinite joint second moments of `(s, g)`.
    `eff_J` assumes the first-order condition and the row-wise mean value expansion (F6's
    `eq_7_3_5` supplies one), `Ĝ, Ḡ →p G` and the CLT for `√ngₙ(θ₀)`; the event where
    `Ĝ'Ŝ⁻¹Ḡ` is singular is handled (its probability tends to zero).
13. **Example 7.4 (CES).** Only the monotonicity of the CES function in `K` (and by symmetry `L`)
    is proved (`example_7_4`, for any `ρ ≠ 0`); its concavity, Hayashi's other "usual property",
    is not formalised.
14. **Example 7.5.** The Euler-equation argument is formalised with conditional expectations
    given a sub-σ-algebra `I_t` (`eq_7_1_26`–`eq_7_1_28`); `u'(c) = c^(−α)` for `α ≠ 1`.
15. **Review Question 7.1.4.** The counterexample is concrete: `x` uniform on `{−1, 0, 1}`,
    `ε = x² − 2/3` (`ngmm_rq714`); NLS inconsistency is the statement that an estimator
    converging to the population minimiser `θ* ≠ θ₀` cannot converge to `θ₀`
    (`ngmm_not_consistent`).
16. **Review Question 7.1.5.** The answer "No" is confirmed with explicit sample moments
    (`ngmm_not_invariant`). Remark: in this just-identified scalar model the GMM *estimators* are
    still related by `λ̂ = 1/θ̂`; only the objective functions fail (7.1.17).
17. **Review Questions 7.4.3–7.4.4.** Formalised in the scalar case: without `Σ = −Ψ` the limit
    of the statistic is `(Σ/(−Ψ))Z²`, which is `χ²(1)` if and only if `Σ = −Ψ`
    (`rq_scaled_chisq`).
18. **Review Question 7.4.7.** The exact algebraic identity behind (7.4.27) for GMM is proved
    (`review_7_4_7`); the final `o_p` step is not formalised.
19. **Analytical Exercise 3(c).** The consistency of `σ̂²` (of `θ̂`, Example 7.8) and of
    `(1/n)X'X` are hypotheses of `exercise_7_3_c`.
20. **Newton–Raphson.** Hayashi states no convergence result; `nopt_newton_converges` (local
    quadratic convergence for a root of the score) is an addition.

## Non-vacuity

21. Instances: `example_7_9_instance` (fair coin tosses with an intercept, probit with
    `θ₀ = 0`), `eq_7_3_24_instance`, `example_7_8_instance` (i.i.d. `N(0, 1)` with an intercept),
    `eq_7_3_18_instance`, `eq_7_3_37_instance`, `eff_J_instance` (with `effG`, `eff_G_gram`),
    `nopt_newton_instance`. The remaining theorems
    carry no hypothesis bundles; their hypotheses are satisfied by the same models (constant
    sequences for the convergence statements `eq_7_3_19`, `exercise_7_3_c`, `review_7_4_5`).
