# Corrections and departures: Hansen Chapter 10

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 10,
Resampling Methods, pp. 257–306. Theorems, formulas and exercises were read from the page images
(pp. 259, 271, 273, 288, 294) and the text layer. Lean names are relative to `Hansen.Resampling`;
every book item is located in the [source map](source-map.md).

## Printed errors

1. **BCa exactness, pp. 282–283 — a missing sign condition.** The argument that the BCa interval
   has exact coverage under (10.28) divides by `1 + aψ(θ)` without assuming it positive. If
   `1 + aψ(θ) < 0` (and the BCa denominators `1 − a(z_α + z₀)` are positive) the interval never
   contains `θ`, so its coverage is `0`, not `1 − α` (`int_bca_printed_false`; an instance with
   `ψ = id`, `a = −1`, `θ = 2`, `z₀ = 2`, `z_{α/2} = −2`, `z_{1−α/2} = 2`, where the printed
   coverage `Φ(2) − Φ(−2)` is positive: `int_bca_printed_false_instance`). The corrected
   theorem assumes `1 + aψ(θ) > 0` (`int_bca_exact`).

2. **Theorem 10.18, p. 294 — `θ̂*` for `β̂*`.** The first display reads `√n(θ̂* − θ̂) →d*
   N(0, V_β)`; it is the statement for the coefficient vector, `√n(β̂* − β̂) →d* N(0, V_β)`, which
   is what `theorem_10_18` proves. (The preceding paragraph also writes `θ̂ = g(β̂)` but
   `θ̂* = r(β̂*)`.)

3. **Theorem 10.17, p. 288 — rejection probabilities.** `P[|T| > z̄_{1−α} | H₀] = 1 − α +
   O(n⁻¹)` and `P[|T| > q*_{1−α} | H₀] = 1 − α + o(n⁻¹)` are rejection probabilities of size-`α`
   tests; the leading term is `α`. The same slip is in the derivation below the theorem and in
   §10.22, p. 289 (`P[W > q*_{1−α} | H₀] = 1 − α + o(n⁻¹)`). Theorem 10.17 is deferred (proposal
   decision 6: Edgeworth expansions), so this is recorded, not formalised.

4. **Theorem 10.17, p. 288 — the order of `q* − z̄`.** `q*_{1−α} = z̄_{1−α} + o_p(n⁻¹)` is false:
   the Cornish–Fisher term `n⁻¹p₂₁(z̄)` makes the difference `O_p(n⁻¹)`; the derivation shows
   `q*_{1−α} = q_{1−α} + o_p(n⁻¹)`, the exact quantile of `|T|`. Deferred with Theorem 10.17;
   recorded, not formalised.

5. **p. 284 — "the percentile-t interval is not translation preserving".** It is: the bootstrap
   t-ratios are unchanged by `θ ↦ a + cθ` (`c > 0`) and the standard error scales by `c`, so the
   interval for `a + cθ` is the image of the interval for `θ` (`exercise_10_13`, the statement of
   Exercise 10.13). What it lacks is being transformation-respecting for nonlinear `m`.

6. **Exercises 10.5 and 10.13 — the sign of `c`.** "The percentile (percentile-t) interval for
   `a + cβ` is `[a + cL, a + cU]`" holds for `c > 0` (`exercise_10_5`, `exercise_10_13`); for
   `c < 0` the endpoints swap and `[a + cL, a + cU]` is empty whenever `L < U`
   (`exercise_10_5_printed_false`). Exercise 10.13 also prints `[a + bL, a + bU]`.

7. **(10.14), p. 271 — notation.** The sixth-moment line contains `κ₂` where the sample cumulant
   `κ̂₂` is meant (`eq_10_14` uses the sample cumulants throughout).

8. **Theorem 10.5, p. 273 — the null set condition.** The discontinuity condition is printed
   `P*[Z* ∈ D_g] = 0`; it is a condition on the limit, `P[Z ∈ D_g] = 0`, which is what
   `theorem_10_5` assumes (`ν(D_g) = 0` for the limit law `ν`, `g` measurable).

9. **§10.17, p. 280.** "If `z₀ > 0` then `x(α) > α`, and conversely when `x(α) < 0`" should read
   "`x(α) < α` when `z₀ < 0`" (`x(α) = Φ(z_α + 2z₀)` and `Φ` is strictly increasing; `int_bc_quantile`).

10. **Proof of Theorem 10.10, p. 300.** "`n^{−r/2} Σ |hᵢ − h̄|ʳ = o_p(1)` for any `r ≥ 1`" is false
    for `r = 2` (it is `σ̂²`); it holds for `r > 2` (Theorem 10.20), and only `r ≥ 4` is used. In
    the proof of Theorem 10.12 the limit `var[Z] = V_β` should be `V_θ`. Theorems 10.10 and 10.12
    are not formalised; recorded only.

11. **Cross-references and names.** "Proof of Theorem 10.7" on p. 278 means Theorem 10.13;
    "Figure 13.1" (pp. 265, 267) and "Table 13.2" (pp. 267, 281, 283, 285) mean Figure 10.1 and
    Table 10.2; "Mammon (1993)" (p. 296) is Mammen (1993); the wild cluster bootstrap error
    `e*_g = êᵢξ*_g` (p. 297, twice) should be `ê_gξ*_g`; the Edgeworth delta method is cited as
    *Probability and Statistics for Economists* Theorem 9.12 on p. 285 and Theorem 11.12 on
    p. 288. Exercise 10.15 has parts (a) and (c) but no (b).

## Departures

12. **Sample sizes.** Samples have size `n + 1` (observations `Y₀, …, Yₙ`), so that the uniform
    law on the sample is a probability measure for every `n`; Hansen's `n` is our `n + 1`, his
    `n − 1` our `n`. Asymptotic statements are unaffected.

13. **The bootstrap draw.** All bootstrap draws live on one product space (`BootSpace`,
    `bootMeasure`): the draw is independent of the sample, the bootstrap probability is the
    section of `P ⊗ P*` (`boot_prod_apply`), and conditional laws are explicit.

14. **Definition 10.2.** For a real statistic Hansen's distribution-function form is
    `BootTendstoInDistrCdf`. The bootstrap CLTs are proved in the vector form
    `BootTendstoInDistr` (`E* f(Z*ₙ) →p E f(Z)` for every bounded continuous `f`, "convergence in
    distribution, in probability"), which is the standard multivariate form; it implies the
    printed form (`pm_cdf_of_bootTendstoInDistr`), through the portmanteau step in bootstrap
    probability `pm_tendstoInMeasure_of_lipschitz`.

15. **Assumptions weakened.** Theorem 10.4 does not need `Σ > 0` (`theorem_10_4`); Theorems 10.2
    and 10.20 do not need independence (`theorem_10_2`, `theorem_10_20`); uniform integrability
    is stated as `supᵢ E[|uᵢ|1{|uᵢ| > M}] ≤ ε` for large `M`.

16. **Theorem 10.2, second part.** `Ȳ* →p* μ = E[Y]` is proved for identically distributed
    samples (`theorem_10_2_mean`, `dm_wlln_real`): the statement presupposes a common mean
    `μ = E[Y]`, and the book's proof uses the WLLN `Ȳ →p μ`; an i.i.d. integrable sample is
    uniformly integrable (`dm_ui_of_randomSample`).

17. **Theorems 10.6 and 10.8 — weaker hypotheses.** Theorem 10.6 is proved as printed
    (`theorem_10_6`, `g` continuously differentiable near `μ`, i.e. `ContDiffAt ℝ 1 g μ`), using
    only strict differentiability at `μ`; `g` is also assumed measurable (so that `g(μ̂*)` is a
    bootstrap statistic). Theorem 10.8 (`theorem_10_8`) uses only `E‖h(Y)‖² < ∞` and continuity
    of `G(·)` at `μ`. Theorem 10.7 (`theorem_10_7`) is stated with `θ̂* − θ̂` normalised by
    `√(n + 1)`, the sample size (item 12).

18. **Theorem 10.18, second and third statements.** Assumption 7.3 (as formalised in Chapter 7)
    gives differentiability of `r` at `β` only, so the delta method is applied in the form for a
    `√n`-consistent centre (`dm_root_n_remainder`, `theorem_10_18_theta`). The bootstrap
    t-ratio statement is proved for any bootstrap variance estimator with `V̂*_β →p* V_β`
    (`theorem_10_18_t`); with the sample HC0 estimator this hypothesis holds by Theorems 7.6 and
    10.1 (`theorem_10_18_t_hc0`). The bootstrap consistency of the HC0 estimator recomputed on
    each bootstrap sample (`s(θ̂*)` in the book) is not formalised.

19. **Theorem 10.9.** `var[ξ]` is assumed to exist (`E‖ξ‖² < ∞`); "uniformly integrable" is
    formalised in bootstrap probability (`BootUnifSqIntegrable`: for each `ε` there is `M` with
    `P[E*[‖Z*ₙ‖²1{‖Z*ₙ‖² > M}] ≥ ε] → 0`), with `E*‖Z*ₙ‖² < ∞`. Since `var*[Z*ₙ]` is a function of
    the sample, `→p*` is `→p` (`theorem_10_9`). The `B → ∞` statement is proved for any i.i.d.
    sequence of replications with finite second moments, with divisor `B` for `B − 1` and almost
    sure convergence (`theorem_10_9_B`, `theorem_10_11`). (10.15) is not used.

20. **Convergence of bootstrap quantiles, (10.20) p. 278, p. 284 and Theorem 10.16, p. 287.**
    "The `α`-th quantile of `aₙ(θ̂* − θ̂)` converges in probability to the `α`-th quantile `q_α` of
    `ξ`" and "`q*_{1−α} →p q_{1−α}`" need the quantile to be unique (the distribution function
    of `ξ`, resp. `|ξ|`, strictly increasing through the level); "continuously distributed" does
    not give it. What holds in general is concentration: `P[a ≤ q* ≤ b] → 1` whenever
    `H(a) < α < H(b)` (`qt_concentration`), and this suffices for the coverage and size
    statements, which are proved as printed (`theorem_10_13`, `theorem_10_14`, `theorem_10_16`).
    The critical-value statement of Theorem 10.16 is proved under uniqueness
    (`theorem_10_16_quantile`). The bootstrap quantile is that of the ideal bootstrap
    (`B = ∞`): `q*_α = inf {x : P*[S* ≤ x] ≥ α}` (`bootQuantile`); symmetry of `ξ` in
    Theorem 10.13 is `law(−ξ) = law(ξ)`.

21. **Proof of Theorem 10.12, p. 301 — the trimming rate.** With `τₙ = O(e^{n/8})` (pp. 276,
    295) the last step "`τₙ⁴ P*[‖h̄* − h̄‖ > η] = O_p(exp(−n^{1/2})) o_p(exp(n^{1/2}))`" does not
    follow: `τₙ⁴` may be of order `e^{n/2}`, while the Bernstein bound (10.38) decays only like
    `exp(−cₙn^{1/2})` with `cₙ →p ∞` at an unspecified rate. The argument goes through if
    `τₙ⁴ = O(exp(c n^{1/2}))` for some `c` (for instance `τₙ = O(e^{n^{1/8}})`). Theorems 10.12 and
    10.19 are not formalised; recorded only.

22. **Exercise 10.10.** `E[μ̂⁻¹]` need not be finite (for instance when `n = 1` and `Y` has a
    positive density at `0`); the bias statement is proved when it is (`exercise_10_10`), for any
    positive `μ̂` with `E μ̂ = μ > 0`: `E μ̂⁻¹ ≥ μ⁻¹`, with equality only if `μ̂ = μ` almost
    surely.
