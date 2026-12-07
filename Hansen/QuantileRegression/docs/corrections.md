# Corrections and departures: Hansen Chapter 24

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 24, pp. 789–810. Each item gives
what the book says, what is true, and the Lean names (relative to `Hansen.QuantileRegression`).
Pages 790, 794, 795, 797, 798, 800, 808 and 809 were checked on the page images.

## Printed errors

1. **p. 800, the misspecification-robust `Ω̂_τ`.** Printed `Ω̂_τ = (1/h) Σ XᵢXᵢ'ψ̂²ᵢτ`. No
   bandwidth enters `Ω̂_τ`: the sample analogue of `Ω_τ = E[XX'ψ_τ²]` is `(1/n) Σ XᵢXᵢ'ψ̂²ᵢτ`
   (`omegaHat`). The printed matrix is `(n/h)` times it (`omegaHat_printed_eq`); with one
   observation `X = 1`, `ψ̂ = 1`, `h = 1/2` it is `2` against the correct `1`
   (`omegaHat_printed_false`).
2. **p. 808, the derivative in the proofs of Theorems 24.1 and 24.2.** Printed
   `d/dθ E|Y − θ| = E sgn(Y − θ)` and `d/dθ E ρ_τ(Y − θ) = E ψ_τ(Y − θ)`. Since
   `∂|Y − θ|/∂θ = −sgn(Y − θ)`, the signs are wrong: `d/dθ E ρ_τ(Y − θ) = F(θ) − τ =
   −E ψ_τ(Y − θ)` at every `θ` without an atom (`pop_hasDerivAt`, `pop_hasDerivAt_neg_psi`) and
   `d/dθ E|Y − θ| = 2F(θ) − 1 = −E sgn(Y − θ)` (`pop_hasDerivAt_abs`). The printed displays are
   false wherever `F(θ) ≠ τ` (`pop_deriv_printed_false`, `pop_deriv_abs_printed_false`). The
   second-order argument ("`E sgn(Y − θ)` is decreasing, so a minimum") works only with the
   corrected sign (the derivative `2F(θ) − 1` is increasing). The minimisation itself is proved
   without differentiation, from the subgradient bounds (`pop_bound_left`, `pop_bound_right`).
3. **Theorems 24.1–24.2 (pp. 790, 795) and their proofs: "`m` (`q_τ`) is the unique
   minimizer".** Continuity of `Y` does not give uniqueness: if `F` is flat at level `τ`, every
   point of the flat stretch minimises. Counterexample: the law `flatLaw` (half the mass uniform on
   `[0, 1]`, half on `[2, 3]`) has no atoms and a finite mean, and both `1` and `2` minimise
   `E|Y − θ|` (`theorem_24_1_unique_printed_false`). True: the minimisers are exactly the `θ` with
   `F(θ−) ≤ τ ≤ F(θ)` (`pop_isMinOn_iff`), and the minimiser is unique when `F < τ` to the left
   of `q` and `F > τ` to its right (`theorem_24_2_unique`, `theorem_24_1_unique`).
4. **p. 809, proof of Theorem 24.3: "The right-hand-side of (24.22) is bounded below `E[XX']D`".**
   With the conditional density bounded by `D`, (24.22) is bounded **above** by `D·E[XX']`
   (`eq_24_22_bound`); "bounded below" is false (`eq_24_22_printed_false`: `X = 1`, `f = 0`,
   `D = 1`).
5. **p. 794: "For `τ > 0` it is tilted to the left".** The condition is `τ > 0.5`: for `x > 0`,
   `ρ_τ(−x) < ρ_τ(x)` iff `τ > 1/2` (`check_tilt_iff`); `τ = 0.2 > 0` has the opposite tilt
   (`check_tilt_printed_false`).
6. **p. 797: "These quantile functions are parabolic".** The random-coefficient quantile
   functions `x'β + z_τ√(x'Σx)` satisfy `(q − x'β)² = z_τ² x'Σx` (`random_coef_hyperbola`):
   hyperbola branches, not parabolas; with one regressor, `β = 0`, `Σ = 1` the function is
   `z_τ|x|`, not of the form `ax² + bx + c` (`random_coef_not_parabolic`). Wording only.
7. **p. 809, proof of Theorem 24.5.** The proof cites Assumptions 24.1.2 and 24.1.3, but the step
   `Q_τ[h(d, X, U) | X = x] = q_τ(d, x)` (the conditional quantile given `D = d, X = x` equals the
   one given `X = x`) uses Assumption 24.1.4 (`D ⊥ U | X`). The result is correct; Lean uses 24.1.4
   explicitly, in the form "the conditional law of `U` given `(D, X) = (d, x)` is that given
   `X = x`" (`theorem_24_5_qreg`, hypothesis `h4`).
8. **p. 794, equivariance: "if `φ(y)` is nondecreasing then `Q_τ[Y₂ | X = x] = φ(Q_τ[Y₁ | X = x])`".**
   False for a nondecreasing `φ` that is not left-continuous: `Y ~ U[0, 1]`, `τ = 1/2`,
   `φ = 1{y ≥ 1/2}` give `Q_{1/2}[φ(Y)] ≤ 0` but `φ(Q_{1/2}[Y]) = 1`
   (`equivariance_printed_false`; with Hansen's own definition `P(Y₂ ≤ q) = τ`, the solutions are
   `q ∈ [0, 1)`, which exclude `φ(Q_τ[Y₁]) = 1`). True for nondecreasing left-continuous `φ`
   (in particular continuous `φ` such as `log`), for every law (`quantile_map_eq`,
   `quantile_map_eq_of_continuous`, conditional form `condQuantile_comp`). The monotonicity
   conditions of Theorem 24.5 need the same left continuity.
9. **Theorem 24.3 (p. 798), density conditions.** The theorem assumes only that `f_τ(e | x)`
   exists with `f_τ(e | x) ≤ D`, but the uniqueness step (24.20) evaluates `f_τ(0 | x)` and uses
   the Hessian at `β_τ`, which needs the conditional distribution to be differentiable at the
   quantile (a density continuous at `0`; Hansen assumes continuity only in Theorem 24.4). Lean's
   identification (`beta_tau_unique`) and Theorem 24.3 (`theorem_24_3`, `theorem_24_3_convex`)
   assume: no conditional atoms, and a bounded derivative `f_τ(0 | x)` of `F(· | x)` at `x'β_τ`,
   with `Q_τ = E[XX'f_τ(0 | X)] ≻ 0`. These follow from a bounded density continuous at the
   quantile. The proof avoids the second derivative (24.22) altogether: Knight's remainder
   `r(e, s) ≥ 0`, the first-order condition and a positive slope of `F(· | x)` at the quantile on
   a set where `X'v ≠ 0`.

## Departures (statements made precise)

10. **Definition of the quantile (p. 792, Definition 24.2).** "`q_τ` is the value such that
    `P(Y ≤ q_τ) = τ`" need not have a solution or may have many (F3 `quantile_printed_def_false`).
    The quantile is F3's generalised inverse `q_τ = inf {x : F(x) ≥ τ}` (`quantile`); the
    conditional quantile `condQuantile` is that of Mathlib's regular conditional distribution
    `condDistrib Y X P x`. `P(Y ≤ q_τ(x) | X = x) = τ` when `F(· | x)` is continuous (`def_24_2`).
11. **"Continuously distributed"** is read as "no atoms" (`∀ y, P(Y = y) = 0`), which is what the
    proofs use.
12. **(24.6), (24.15): moments.** Hansen assumes `E|Y| < ∞` only; then `E ρ_τ(Y − X'b)` can be
    infinite. Lean assumes `E‖X‖ < ∞` as well (`theorem_24_2_eq_24_15`, `theorem_24_1_eq_24_6`).
    No continuity of `Y` is needed for (24.12), (24.14), (24.15): the generalised-inverse quantile
    always minimises (`quantile_isMinOn`).
13. **The first-order condition (24.8), p. 796 `E[Xψ_τ(e)] = 0`.** It needs `P(e = 0) = 0`
    (`eq_24_16_foc`, `eq_24_8`); with an atom at zero it fails (`eq_24_16_foc_needs_noatom`:
    `Y = 0`, `X = 1`, `τ = 1/4`). (24.17) holds exactly when no residual is zero (`eq_24_17`).
14. **Theorem 24.5.** Hansen takes `D` binary; Lean allows any two treatment values `d₁`, `d₀`
    of any measurable treatment variable. The conclusion holds at almost every `(d, x)` (resp.
    `x`) where the conditional quantiles are defined (`theorem_24_5_ae`).
15. **Theorem 24.3, routes.** Hansen's compact-parameter-space route (Theorem 22.3) is
    `theorem_24_3`; the convexity route (no compactness, F6 `prop_7_2_min`) is
    `theorem_24_3_convex` and gives existence of the estimator with probability approaching one.
16. **Theorem 24.4, route and assumptions.** Hansen's proof applies Theorem 22.6 (stochastic
    equicontinuity, deferred by proposal decision 6). Lean proves Theorem 24.4 by the convexity
    route (Pollard 1991; Hjort and Pollard 1993) with F6's convexity lemma: Knight's remainder
    sum `Rₙ(u)` is convex and converges pointwise in probability to `½u'Q_τu`
    (`knightSum_tendsto`), the argmin lemma (`argmin_close`) gives the Bahadur representation
    `√n(β̂_τ − β_τ) = Q_τ⁻¹Wₙ + o_p(1)` (`theorem_24_4_bahadur`), and the CLT for the score gives
    `theorem_24_4`. Assumptions: those of item 9, plus a `D`-Lipschitz conditional distribution
    function (Hansen's `f_τ(e | x) ≤ D`) and a measurable minimiser `β̂_τ` over `ℝᵏ` ("`β_τ` in the
    interior"; no compact parameter space is needed). Hansen's continuity of `f_τ(e | x)` in `e` is
    used only at `e = 0`, as differentiability of `F(· | x)` at the quantile.
