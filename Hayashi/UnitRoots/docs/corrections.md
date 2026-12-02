# Corrections and departures: Hayashi Chapter 9

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 9, pp. 557–622. Every
formula was read from the page images. Lean names are relative to `Hayashi.UnitRoots`; modules
are in `HAYUnitRoots/`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **Review Question 9.3.7(a), p. 585: SB is not the reciprocal of the Durbin–Watson
   statistic.** With the printed normalisations,
   `SB = (T⁻² Σ_{t=0}^T y_t²)/(T⁻¹ Σ_{t=1}^T (Δy_t)²)` and, for the series `y_0, …, y_T`,
   `DW = Σ_{t=1}^T (Δy_t)²/Σ_{t=0}^T y_t²`, so `SB = 1/(T · DW)` (`review_9_3_7_a`, for every
   sample and `T ≥ 1`). The printed claim `SB = 1/DW` is false: for `T = 2`, `y = (0, 1, 2)`,
   `SB = 5/4` while `1/DW = 5/2` (`review_9_3_7_a_false`).
2. **(9.2.18), p. 571: `E[Σ_{t=1}^T ξ_{t−1}²] = σ²T(T−1)/2` needs `ξ_0 = 0`.** The display uses
   `E(ξ_t²) = Var(ξ_t) = σ²t`, which holds for `ξ_t = ε_1 + ⋯ + ε_t`, not for the random walk
   with a general initial value `ξ_0` that the surrounding text allows. Proved with `ξ_0 = 0`
   (`eq_9_2_18`); with `ξ_0 = 1` the mean is `T + σ²T(T−1)/2` (`eq_9_2_18_initial`). The
   heuristic (the mean grows at rate `T²`) is unaffected.
3. **Empirical Exercise (f), p. 618: "→d 0.25".** The correlation
   `Corr(ȳ_{j+1} − ȳ_j, ȳ_{j+2} − ȳ_{j+1}) = (n² − 1)/(2(2n² + 1))` is a number, not a random
   variable; the limit is an ordinary limit (`ee_9_f`). Notational slip.
4. **Analytical Exercise 2(d), display (5), p. 607: `1/(T − 1)`.** The standard error of
   regression of the AR(1) equation with intercept (two regressors) divides by `T − 2`
   (Hayashi's own convention, as in (9.3.8) for one regressor). The formalisation uses `T − 2`
   (`dfS2Mu`) and `T − 3` for the equation with trend (`dfS2Tau`); the limits are unaffected
   (`exercise_9_2_d`).

## Departures and made-explicit assumptions

5. **Samples and dates.** A sample `ξ_0, …, ξ_T` is a sequence `ξ : ℕ → ℝ`; the book's sums over
   `t = 1, …, T` of `ξ_{t−1}` and `Δξ_t` are sums over `k = t − 1 < T` (`urSq`, `urCross`). In
   the random-walk results the i.i.d. sequence `e_i` is the book's `ε_{i+1}`. The trend
   regressor of the detrending regressions is `t − 1` instead of `t`; the two span the same
   space with `(1)`, which changes only the intercept.
6. **The Wiener process** (Definition 9.3) is the identity process on `C([0,1], ℝ)` under
   Meyn–Tweedie's `wienerMeasure`; properties (1)–(3) are `def_9_3_zero`, `def_9_3_increment`,
   `def_9_3_one`, `def_9_3_continuous`. Limits "→d f(W)" are `TendstoInDistribution … f … `
   with that limit law.
7. **Proposition 9.2(b) and the limits involving `W(0)`.** The moment map gives
   `(λ²/2)(W(1)² − W(0)²) − γ₀/2` for every path; it equals the book's `(λ²/2) W(1)² − γ₀/2`
   almost surely because `W(0) = 0` a.s. (`prop_9_2_of_fclt`). The demeaned and detrended limits
   (c)–(f) keep `W^μ(0)`, `W^τ(0)` as printed.
8. **Hypotheses of Proposition 9.2.** `ψ(1) ≠ 0` (9.2.3b) is not needed for the convergence
   (`prop_9_2`); `E(ξ_0²) < ∞` is replaced by measurability of `ξ_0` (any initial value).
   `γ₀ = E u_t²` (`u` has mean zero). `λ = ψ(1)σ`, whose square is the long-run variance
   (9.2.4).
9. **Proposition 9.2 is proved through two hypotheses** that the book's argument uses: the FCLT
   for the partial-sum process and the law of large numbers for `(Δξ_t)²`
   (`prop_9_2_of_fclt`). Both are proved for linear I(1) processes (`fclt_linearI1`,
   `li1_incrSq`) and for random walks (`prop_9_2_randomWalk`), so the abstract form is
   non-vacuous; it also covers other FCLT settings (e.g. martingale-difference increments, via
   Meyn–Tweedie's `theorem_D_6_4`).
10. **OLS estimates through Frisch–Waugh.** `ρ̂^μ` and `ρ̂^τ` are defined by the Frisch–Waugh
    formulas and shown to satisfy the normal equations of the full regressions
    (`dfMu_normal_one`, `dfMu_normal_y`, `dfTau_normal_one`, `dfTau_normal_y`). The `t`-values
    use the Frisch–Waugh standard error `s/√Σ(y^μ_{t−1})²`, resp. `s/√Σ(y^τ_{t−1})²`; for the
    intercept model this is the `(2,2)` element of `s²(X'X)⁻¹` (`exercise_9_2_e`), for the
    trend model the `(3,3)` element (`adfx_trend_inv33`).
11. **Division by zero.** The OLS ratios are Lean expressions (`x/0 = 0`). The identities
    between the OLS statistics and the Proposition 9.2 statistics hold where the denominators
    do not vanish; the probability of a vanishing denominator tends to zero
    (`df_measure_eq_zero_tendsto`), which is all the limits need (`df_limit`).
12. **(9.2.19)** is stated as the law of `W(1)²` being that of `Z²`, `Z ~ N(0,1)`
    (`eq_9_2_19`); the name `χ²(1)` for that law is F3's `chiSq 1` (`chisq_sq_gaussian`), F3
    not being a dependency of this project.
13. **Review Question 9.3.5(b)**: for a strictly stationary ergodic `y` with `E y_0² > 0`, almost
    surely `s² → γ₀ − γ₁²/γ₀` and `t → −∞` (`review_9_3_5_b`). The hint's "s converges to some
    positive number" needs `|γ₁| < γ₀`; part (a)'s `γ₁ < γ₀` alone does not suffice, since
    `γ₁ = −γ₀` (`y_t = (−1)^t y_0`, stationary and ergodic for a symmetric two-point `y_0`)
    gives `s² → 0`. That process has non-summable autocovariances, so it is not I(0) in the
    book's sense (Definition 9.1); the formalisation states `−γ₀ < γ₁` as a hypothesis.
14. **Review Question 9.4.3** is proved in its hint's form, `T⁻¹ Σ Δy_t y_t ⇒
    (λ²/2)W(1)² + γ₀/2` (`review_9_4_3`); (9.4.14) itself differs by boundary terms involving
    `y_{−1}`.
15. **Forecasts (9.1.8)–(9.1.13)** are stated with a filtration `ℱ_t` to which `z_t` is adapted
    and future innovations with conditional mean zero (e.g. independent white noise), in place
    of "`E(· | y_t, y_{t−1}, …)`" (`eq_9_1_8`, `eq_9_1_9`, `eq_9_1_13`).
16. **Proposition 9.6: nonsingularity of `Γ`.** The book uses, without stating it, that the
    autocovariance matrix `Γ = (γ_{|j−k|})` of `(Δy_{t−1}, …, Δy_{t−p})` is nonsingular (it is
    the limit of the lower-right block of `A_T` in (9.4.13) and is inverted in (9.4.15) and
    (9.4.27)). For general `p` it is a hypothesis of `prop_9_6` and `prop_9_7` (`hΓ`); for the
    ARIMA(1,1,0) instance it is proved (`Γ = γ₀ = E(Δy_t)² ≥ σ² > 0`, `adf_instance`). The
    other made-explicit assumption, `ζ_1 + ⋯ + ζ_p < 1`, follows from the stationarity condition
    (`adf_phi_one_pos`) and fixes the sign of `ψ(1) = 1/(1 − Σζ_j)` (`eq_9_4_18_general`), on
    which the `t` limit depends. The MA coefficients `ψ` of `(1 − ζ_1L − ⋯ − ζ_pL^p)⁻¹` enter
    through their recursion (`ψ_0 = 1`, `ψ_{k+1} = Σ_{j ≤ k} ζ_{j+1}ψ_{k−j}`) with
    one-summability, from which the AR(p) equation (9.4.1) is derived (`adfc_ar_ae`).
17. **Footnote 5, p. 589, and (9.4.15)–(9.4.19).** The book derives (9.4.20) from the joint
    convergence of `(A_T, c_T)`, citing Chan and Wei (1988), and the CLT (9.4.19). Neither is
    needed for the `ρ` and `t` limits: with `a = T⁻²Σy²_{t−1}`, `b = T⁻¹Σy_{t−1}ε_t`,
    `m = T⁻¹Σz_t y_{t−1}`, `G = T⁻¹Σz_tz_t'`, `v = T⁻¹Σz_tε_t`, the normal equations give
    `T(ρ̂ − 1) = (b − m'G⁻¹v)/(a − T⁻¹m'G⁻¹m)` exactly (`adf_ols_null`), and `m = O_p(1)`,
    `G →p Γ`, `v →p 0` make the corrections `o_p(1)`; only `(a, b)` must converge jointly
    (`adf_limit`, `exercise_9_4`). The CLT (9.4.19) is proved separately (`eq_9_4_19`); the
    `√T`-normality of `ζ̂` ((9.4.21), (9.4.27)) is not formalised.
18. **Example 9.2, p. 596: `ADF ρ^μ = −4.22`.** On the printed inputs,
    `221 × (0.97705 − 1)/(1 + 0.20) = −4.226625`, i.e. `−4.23` to two decimals; the printed
    value truncates (`example_9_2_rho`). The conclusion (the null is accepted) is unaffected.
19. **Analytical Exercise 5, hint, p. 610.** "Apply Proposition 9.2(c) and (d) with `ξ_t = y_t`"
    covers the `(1, 1)` element of `A_T`, but the first element of `c_T` is
    `T⁻¹Σ y^μ_{t−1} ε_t`, not `T⁻¹Σ Δy_t y^μ_{t−1}`; as in Analytical Exercise 4 the
    Beveridge–Nelson reduction is needed. The formalisation applies Proposition 9.2(c)–(d) to the
    random walk `ε_1 + ⋯ + ε_t` (`adfm_joint`).
20. **Design conventions for §9.4.** The sample `y_0, …, y_{T+p}` is the book's
    `y_{−p}, …, y_T`; the design is `[Z ⋮ y_{t−1}]` (lagged changes first) and, with
    deterministic regressors, `[D ⋮ Z ⋮ y_{t−1}]`, which only relabels coefficients. OLS
    estimates are `(X'X)⁻¹X'y` with Lean's inverse (`0` for a singular matrix); the identities
    hold off events whose probability tends to zero, which is all the limits need. With the
    intercept the `t`-value's `s²` divides by `T − p − 2`, the demeaned regression's by
    `T − p − 1`; the ratio tends to one (`adfd_t_eq`).
21. **Analytical Exercise 6(b), `Z_t`.** The statistic uses `λ̂`, the square root of the
    consistent estimator `λ̂²` of the long-run variance; the formalisation assumes `λ̂ →p λ` with
    `λ > 0` (which follows from `λ̂² →p λ²` for `λ̂ = √λ̂²`), the sign the limit `DF_t` requires
    (`exercise_9_6_b_t`).
