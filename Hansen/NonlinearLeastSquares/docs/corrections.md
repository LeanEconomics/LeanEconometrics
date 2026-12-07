# Corrections and departures: Hansen Chapter 23

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 23, pp. 772–788. Each item gives
what the book says, what is true, and the Lean names (relative to `Hansen.NonlinearLeastSquares`).
Pages 778, 780, 783–788 were checked on the page images.

## Printed errors

1. **p. 778, the Box–Cox linearised regressor.** For `m(x, β₀, β₁, λ) = β₀ + β₁x^(λ)` the third
   entry of `m_θ` is printed `(x^λ log(x) − x^(λ))/λ` (with the row label `∂/∂β_λ` and a stray
   subscript `xᵢ^(λ)`), "for `λ = 0` the third entry is `log²(x)/2`", and the estimate is printed
   `(1 − x^λ̂ + λ̂x^λ̂ log(x))/λ̂²`. By the chain rule every one of these omits the factor `β₁`
   (resp. `β̂₁`): the bracket is `∂x^(λ)/∂λ`, not `∂m/∂λ`. True: `∂m/∂λ = β₁(x^λ log x − x^(λ))/λ`
   for `λ ≠ 0` (`boxCox_mtheta_lam`, from `boxCox_hasDerivAt`) and `β₁ log²(x)/2` at `λ = 0`
   (`boxCox_mtheta_lam_zero`, from `boxCox_hasDerivAt_zero`, which also proves that the Box–Cox
   transformation is differentiable in `λ` at `0`); the estimated form equals the derivative
   formula (`boxCox_deriv_alt`) and needs `β̂₁`. Counterexample: at `β₁ = 2`, `x = e`, the
   derivative is `2` at `λ = 1` (printed `1`) and `1` at `λ = 0` (printed `1/2`)
   (`boxCox_mtheta_printed_false`). Standard errors computed from the printed `m̂_θi` are wrong
   unless `β̂₁ = ±1`.
2. **p. 780, the regression kink restriction.** "The Regression Kink model imposes the
   restriction `α + βγ = 0`." The simple threshold function `α₁ + β₁X + α₂1{X ≥ γ} + β₂X1{X ≥ γ}`
   is continuous at `γ` iff `α₂ + β₂γ = 0` (`threshold_continuousAt_iff`); the kink function
   (23.4) is such a function with the restriction (`kink_eq_threshold`). Read with the indices
   `1`, the printed restriction `α₁ + β₁γ = 0` is neither sufficient nor necessary
   (`threshold_printed_false`).
3. **p. 787, (23.10).** The second term of `Q(θ)` is printed
   `E[m_θθ(X, θ₀)(m(X, θ₀) − m(X, θ))]`. Differentiating `−m_θ(X, θ)(m(X, θ₀) − m(X, θ))` gives
   `m_θθ(X, θ)`; the two agree only at `θ = θ₀` (where the term vanishes), but (23.10) is used as a
   function of `θ` ("exists and is continuous for `θ ∈ N`"). Corrected: `eq_23_10_pointwise`
   (integrand) and `eq_23_10` (the population derivative on `N`, by differentiation under the
   integral sign). Counterexample: `m(θ) = θ³`, `θ₀ = 0`, no regressor: `ψ(θ) = 3θ⁵` has derivative
   `15` at `θ = 1`, the corrected formula gives `9 + 6 = 15`, the printed one `9`
   (`eq_23_10_printed_false`).
4. **p. 783, `c.95 = 7.35` and `c.99 = 10.6`.** Checked, not errors: `c₁₋α = −2 log(1 − √(1 − α))`
   solves `(1 − exp(−c/2))² = 1 − α` uniquely on `[0, ∞)` (`xiQuantile_spec`,
   `xiQuantile_unique`), and `7.35 < c.95 < 7.36` (`xi_c95`), `10.59 < c.99 < 10.6` (`xi_c99`;
   `c.99 = 10.5916…`, so `10.6` is a rounding, `10.59` would be the two-decimal value).
5. **p. 783, the confidence interval.** "A valid `1 − α` asymptotic confidence interval for `γ` is
   the set of F statistics which are less than `c₁₋α`" should read "the set of `γ` whose F
   statistics are at most `c₁₋α`". The displayed set identity holds when `S*ₙ(γ̂) > 0` and `n > 0`
   (`ci_threshold_eq`); its validity (the asymptotic coverage) rests on Hansen (2000) and is
   deferred (proposal decision 6).
6. **p. 773, the negative part.** `(a)₋` is not defined; with `(a)₋ = max(−a, 0)` the slope below
   the kink would be `−β₁`. The reading `(a)₋ = min(a, 0)` is the one under which "the slopes are
   `β₁` and `β₂` on the two sides of the kink" (`kinkFn`, `kink_slope_left`,
   `kink_slope_right`).
7. **p. 786, the bootstrap remark.** "In step 2b you can alternatively set `Yᵢ* = β̂'Zᵢ + êᵢξᵢ*`.
   Tests on `δ` are invariant to the bootstrap value of `δ`." The regressor is `Xᵢ` (no `Zᵢ` is
   defined in §23.8) and the invariance is in `β`: adding `Xᵢ'b` to every `Yᵢ` leaves `S̃ₙ`,
   `S*ₙ(γ)` and hence `Fₙ(γ)` unchanged (`ssrMin_shift`, `ssrMin₂_shift`,
   `fStat_shift_invariant`). The clustered algorithm's steps are numbered "1. (a), (b)"; they
   replace steps 2(a), 2(b).
8. **p. 788, Exercise 23.10.** "For values much above `β₇`, the regression slope is `β₂ + β₄`":
   `β₇` should be `γ` (there is no `β₇` in (23.11)). Proved: the slope of
   `β₂ log Q + β₄ log Q · G(log Q − γ)` tends to `β₂` as `log Q → −∞` and to `β₂ + β₄` as
   `log Q → ∞` (`exercise_23_10_deriv`, `exercise_23_10_below`, `exercise_23_10_above`).

## Departures

9. **Theorem 23.2 (p. 778) and its proof (p. 787): envelopes instead of pointwise moments.**
   Hansen's Theorem 22.4 is formalised in its smooth form (F6 corrections 27; the Lipschitz route
   through stochastic equicontinuity is deferred, proposal decision 6), which needs the Hessian
   continuous and dominated on a closed ball and the score dominated on `N`. Assumption 23.2.4
   (`E|m(X, θ)|⁴ < ∞` etc. for each `θ ∈ N`) gives neither: pointwise moments do not dominate a
   family. `theorem_23_2` therefore assumes envelopes on `N = B(θ₀, r) ⊆ Θ`: `|m| ≤ m̄`,
   `‖m_θ‖ ≤ M₁`, `|m_θθ,ij| ≤ M₂` with `E m̄⁴, E M₁⁴, E M₂⁴, E Y⁴ < ∞`, and `m_θθ` continuous on
   `N` (Hansen's proof asserts "this exists and is continuous"; Assumption 23.2.3 only asks for
   differentiability). Hansen's condition-4 argument also calls the neighbourhood `N` compact;
   the closed ball `B̄(θ₀, r/2)` is used. Under these envelopes the population Hessian of
   `ρ = (Y − m)²` is `2Q` (`E[e m_θθ(X, θ₀)] = 0` from `E[e | X] = 0`), the score variance is `4Ω`,
   and `V = Q⁻¹ΩQ⁻¹`. The non-vacuity instance is `theorem_23_2_instance`.
10. **Theorem 23.1 (p. 777).** Assumption 23.1 is taken as separate hypotheses, not a bundle;
    measurability of `Y`, `X` and of each `m(·, θ)` (implicit in Hansen) is explicit, and
    Assumption 23.1.6 is stated with `θ₀ ∈ Θ` (`IsIdentifiedBy`). Instance:
    `theorem_23_1_instance`.
11. **Exercises 23.2 and 23.6(a): interpretation.** Exercise 23.2 asks a yes/no question; the
    formal content proved is (i) at `λ = 0` with a Rademacher error, `E[Y | X] = cosh(1)e^{β₀+β₁X}`,
    not the back-transformed index (`exercise_23_2_jensen`), and (ii) least squares in
    `(λ, β₀, β₁)` is degenerate: when all `Yᵢ > 1` the criterion tends to `0` as `λ → −∞`
    (`exercise_23_2_degenerate`). Exercise 23.6(a): "necessary for identification" is formalised
    as the rank (local identification) condition: an `ℓ × k` Jacobian with `ℓ < k` is not
    injective (`exercise_23_6_a`).
12. **§23.6 (p. 779).** The within transformation is formalised for one individual observed at `T`
    periods (`Fin T`), i.e. Hansen's `Sᵢ` with `Tᵢ` elements (`withinTr`, `eq_23_7`).
