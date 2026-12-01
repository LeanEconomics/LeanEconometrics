# Corrections and departures: F5 ErgodicStationary (passes 1–4)

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000) and Bruce E. Hansen,
*Econometrics* (Princeton University Press, 2022; manuscript pages). Lean names are relative to
`Econometrics.ErgodicStationary`. Every book item is located in the [source map](source-map.md).
Hayashi's statements were read from the page images (pp. 98–108 in pass 1; pp. 365–406 in
pass 2; pp. 387–389, 403–405 and 407 in pass 3; pp. 408–412 in pass 4). Items 1–10 are from
pass 1, items 11–24 from pass 2, items 25–29 from pass 3, items 30–37 from pass 4.

## Printed errors

1. **Hayashi, definition of ergodicity, p. 101 (strictly stronger than ergodicity).** Hayashi
   calls a stationary process ergodic if for all bounded `f : ℝᵏ → ℝ`, `g : ℝˡ → ℝ`,
   `lim_n |E[f(z_i, …, z_{i+k}) g(z_{i+n}, …, z_{i+n+l})]| = |E f(z_i, …, z_{i+k})| |E g(z_{i+n},
   …, z_{i+n+l})|` ("asymptotically independent"). This is a mixing condition (with `f, g`
   shifted by constants it forces `E[f g_n] → E f E g`), not ergodicity, which is the triviality
   of invariant events (Hansen p. 452) and is what the Ergodic Theorem and Billingsley's CLT
   need. What is true: Hayashi's condition implies ergodicity (`erg_of_isHayashiErgodic`, via
   approximation of an invariant event by cylinder sets), but not conversely. Counterexample
   (`erg_hayashi_strictly_stronger`): `z_i = (i + B) mod 2` with `B` uniform on `{0, 1}`
   (`ergCexProc` under `ergCexMeasure`) is strictly stationary and ergodic, yet with
   `f = g = 1{z = 1}`, `E[f(z_0) g(z_n)]` alternates between `1/2` and `0` and does not converge
   to `|E f| |E g| = 1/4`. The library therefore uses Hansen's definition (`IsErgodicProc`) as
   *the* definition and keeps Hayashi's as `IsHayashiErgodic`. Hayashi's statements that use
   ergodicity (the Ergodic Theorem, p. 101; Billingsley's CLT, p. 106) hold under the weaker
   definition (`ergthm_ae`, `theorem_14_11`) and a fortiori under his.

2. **Hansen, Example 14.6, p. 449 (needs a condition).** "`Y_t = cos(θt)`" is listed as not
   stationary. For `θ ∈ 2πℤ` the series is identically `1`, hence stationary
   (`stat_cos_two_pi_mul`). Corrected: if `cos θ ≠ 1` it is not stationary (`stat_not_cos`).

3. **Hansen, Exercise 14.1, p. 508 (misprint).** The exercise asks to show `ρ̂(k) →p γ(k)`; the
   limit is `ρ(k) = γ(k)/γ(0)` (they differ whenever `γ(0) ≠ 1`). Proved: `γ̂(k) → γ(k)` almost
   surely (`ergthm_autocov`) and in probability, and `ρ̂(k) → ρ(k)` almost surely when
   `γ(0) ≠ 0` (`ergthm_autocorr`). The hypothesis list repeats "strictly stationary" (harmless).
   (Checked against the text layer; the survey's reading is confirmed.)

4. **Hayashi, ARCH(1), p. 105 (imprecise).** "The process is strictly stationary and ergodic if
   `|α| < 1`": the model `g_i = √(ζ + α g_{i−1}²) ε_i` needs `α ≥ 0` (and `ζ > 0`) for the square
   root to be defined for all values of `g_{i−1}`; the condition should read `0 ≤ α < 1`.
   (2.2.13) is proved for `ζ, α ≥ 0` (`mds_arch_condExp_sq`) and (2.2.14),
   `E g² = ζ/(1 − α)`, needs only `α ≠ 1` given stationarity of the second moment
   (`mds_arch_second_moment`). The existence of the stationary ergodic solution (cited to Engle,
   1982) is not formalised; `mds_arch_instance` shows the hypotheses are jointly satisfiable.

## Departures (statements made precise)

5. **Hansen, Exercise 14.2, p. 508.** "`u_t = X_{t−1} e_t` is a MDS" needs `E|X_{t−1} e_t| < ∞`,
   which Definition 14.4 requires and the exercise omits; it is a hypothesis of
   `mds_mul_predictable`.

6. **Hansen, Theorem 14.7, p. 451, and its proof, p. 500.** The proof treats discrete `Y` and
   says the general case follows "using the monotone convergence theorem". `theorem_14_7` is
   proved for every square-integrable stationary ergodic `Y`, by a different route: the
   mean-square ergodic theorem (`varmean_tendsto_sq`) and the bound
   `|(1/n) Σ_{ℓ=1}^n γ(ℓ)| ≤ (δσ² + E(Ȳ'_n − μ)²/δ)/2`.

7. **Hansen, Theorem 14.8, p. 452 (cited, here proved).** Stated for all events `A, B`; here `A`
   and `B` are events of the path `(Y_t, Y_{t+1}, …)` of an `ℕ`-indexed stationary process, which
   is the setting of the ergodic theorem (`theorem_14_8`).

8. **Hansen, proof sketch of Theorem 14.11, p. 501.** The sketch approximates moment generating
   functions, which need not exist under `E u² < ∞`. The theorem is proved with characteristic
   functions, through Meyn–Tweedie's `martingale_clt` (McLeish's method): the a.s. convergence
   `(1/n) Σ u_t² → σ²` is the ergodic theorem for `u_t²`, and `Σ_{t<n} E u_t² ≤ Cn` follows from
   stationarity (`mdsclt_scalar`, `theorem_14_11`).

9. **Time indexing.** Processes are indexed from `0`. A filtration `ℱ k` is the information
   *before* date `k` (Hansen's `ℱ_{t−1}`), so an m.d.s. has `g k` measurable for `ℱ (k+1)` and
   `E[g k | ℱ k] = 0` (`IsMDS`), the convention of `martingale_clt`. Hayashi's "m.d.s." (with
   respect to its own past) is `IsMDS P (pastFiltration g _) g`. Hansen's `X_t = φ(Y_t, Y_{t−1},
   …)` (Theorems 14.2, 14.5) is stated for `ℤ`-indexed processes; for `ℕ`-indexed processes the
   analogue uses the current and future path (`stat_comp_future`, `erg_comp_future`). The
   window form of Hansen's Definition 14.2 is proved equivalent for `ℕ`
   (`isStrictlyStationary_iff_isStationary`).

10. **Sample autocovariances** are Hayashi's (2.10.1) and Hansen's Exercise 14.1 form
    `γ̂_j = (1/n) Σ_{t=j}^{n−1} (z_t − z̄)(z_{t−j} − z̄)` (dates shifted to start at `0`).

## Survey items checked

* Hayashi Lemma 2.1 (false without uniform integrability) and Proposition 2.6 belong to F4 and the
  Hayashi Ch 2 project; not in F5.
* Hansen Theorem 14.33 (wrong cross-reference) concerns HAC/covariance estimation: pass 2 / Hansen
  Ch 14 project.
* Hansen Exercise 14.7 (`Σ_{j=0}^{q}` should be `Σ_{j=0}^{∞}`) and Exercise 14.10 (`Y_{t−1}`
  printed twice, the second should be `Y_{t−2}`): confirmed in the text layer; they concern MA(∞)
  and AR(2) processes (pass 2 / Hansen Ch 14 project).
* Hansen Exercise 14.1: item 3 above.

## Pass 2: printed errors

11. **Hayashi, Proposition 6.1, footnote 1, p. 368 (partly false).** "Square summability ... is
    enough to ensure that the infinite sum is well defined as a mean square limit. However, for
    the other parts of this proposition to hold, absolute summability is needed." Part (b) does
    not need it: for square-summable `ψ` the MA(∞) converges in mean square, is covariance
    stationary, has mean `μ` and `γ_j = σ² Σ_k ψ_{j+k}ψ_k` (`linproc_ma_sq_summable`; the
    `ε̃_{t−k}/σ` are orthonormal in `L²`). Part (c) does need more than square summability:
    `ψ_j = 1/(j+1)` gives `γ_j ≥ σ²/(j+1)`, so `Σ|γ_j| = ∞` (`linproc_sq_summable_not_abs`),
    realised with i.i.d. `N(0,1)` innovations (`as_sq_summable_cex`).

12. **Hayashi, p. 374, after (6.1.20) (survey error 3, confirmed on the page image).** "set
    `A = 1.1` and `b = φ`" needs `b = |φ|` (and `φ ≠ 0`): for `φ < 0` the printed `b` is
    negative, outside `0 < b < 1`. Corrected: `filt_ar1_geom`; the printed choice fails for
    `φ = −1/2`: `filt_ar1_b_neg`.

## Pass 2: departures (statements made precise)

13. **Filters as power series.** A filter is a real sequence; the product (6.1.12) is the product
    of formal power series and `α(L)⁻¹` is the power-series inverse (`filtInv`, defined when
    `α₀ ≠ 0`). Applying a filter to a process is done in the Hilbert space `L²(P)` (`linFilt`,
    `filterProc`, `maInf`): the process `h(L)x_t` is `(Σh_k)E x_0` plus the `L²` limit of
    `Σ_k h_k(x_{t−k} − E x_0)`, and statements about it hold for its `L²` representative. The
    almost-sure series of Hansen (14.3) is `asFilt`; the two agree almost surely
    (`prop_6_1_d`, `arma_as_linear`).

14. **Hayashi (6.1.17), p. 373.** "For `j ≥ p`, `ψ_j` follows the homogeneous difference
    equation": for `p = 0` and `j = 0` this would say `ψ₀ = 0`; `eq_6_1_17` assumes `j ≥ p` and
    `j ≥ 1` (only the degenerate `p = 0` case is affected).

15. **Stability condition.** `IsStableAR p φ` quantifies over every complex `z` with
    `1 − φ₁z − ⋯ − φ_pz^p = 0`. Hayashi's (6.1.18') (reciprocal roots inside the unit circle) is
    equivalent when `φ_p ≠ 0` (`eq_6_1_18'`). Hansen's Theorem 14.24 sets
    `λ = max_j |r_j⁻¹|`; `theorem_14_24` gives some `0 ≤ λ < 1` with `|r⁻¹| ≤ λ` for every root,
    and `filt_inv_coeff_bound` gives `|b_j| ≤ (j+1)^{deg α} λ^j` for every such `λ` (in
    particular the maximum). The proof differs from Hansen's (stars and bars): it bounds the
    coefficients of a product of geometric series by induction on the number of factors.

16. **Hayashi, Proposition 6.2, p. 369 (proof cited to Fuller).** Proved: (a) as `prop_6_2_a`
    (mean-square convergence of `Σ_{k<n} h_k x_{t−k}`, mean, covariance stationarity), the
    autocovariance formula of Analytical Exercise 3(b) as `exercise_6_3_b`, (b) as `prop_6_2_b`.
    (6.1.13) is proved for any bounded family in a Hilbert space (`eq_6_1_13`).

17. **Hayashi, Proposition 6.1(d), p. 368 (proof cited to Hannan).** Proved (`prop_6_1_d`) for
    `ℤ`-indexed i.i.d. white noise; the ergodicity of `ℤ`-indexed i.i.d. sequences
    (`as_iid_int`) is proved by approximating an invariant event by cylinders, since Kolmogorov's
    0-1 law does not apply directly on `ℤ` (an invariant event need not be a forward tail event).

18. **Hayashi, Propositions 6.4–6.5, pp. 379–381.** "The unique covariance-stationary solution"
    is uniqueness up to almost sure equality at each date (`prop_6_5_a`, `prop_6_4_a`); the
    equation is required to hold almost surely at every date (`IsARMASolution`). The proof is
    Hayashi's (apply `φ(L)⁻¹` to the equation). Hansen's Theorems 14.21, 14.23 and 14.25 are proved
    under his standing assumption (§14.19, p. 464) that `e_t` is strictly stationary and ergodic
    white noise; Theorem 14.21's extra hypothesis `E|e_t| < ∞` is then automatic. The unit-root
    and explosive AR(1) cases (Hayashi pp. 377–378, Review Question 6.2.2; Hansen §14.23), the
    AR(2) triangle and the worked examples are left to the chapter projects.

19. **Hayashi, Proposition 6.9, p. 402 (proof cited to Anderson and Brockwell–Davis).** Proved
    (`prop_6_9`) for `ȳ` the mean of `y_0, …, y_{n−1}`, with the limit stated as any random
    variable of law `N(0, σ²(Σψ_j)²)` (equal to `Σ_j γ_j` by `review_6_5_2`). The proof is a
    martingale approximation (`ψ(1)ε_t`) with an explicit second-moment bound for the remainder
    (`lclt_remainder_norm_sq`), not the truncation argument of the cited proofs.

20. **Hayashi, Proposition 6.8, p. 401.** (a) is stated as `Var(ȳ) → 0` and `E(ȳ − μ)² → 0`;
    (b) assumes only that `Σ_{j≥1} γ_j` converges (footnote 6), and the `ℤ`-indexed form with
    the two-sided sum assumes summability (`smean_tendsto_lrv`).

21. **Hansen, Theorem 14.16, p. 461.** Proved for the projection of the centred `Y_t` on the
    closed span of the centred past (equivalent to Hansen's projection on `(1, Ỹ_{t−1})`):
    decomposition, `E e_t = 0`, `E(e_{t−j}e_t) = 0` for `j ≥ 1`, `E e_t² ≤ E Y_t²`
    (`theorem_14_16`). Not formalised: that `σ² = E e_t²` does not depend on `t` and that `e_t` is
    strictly stationary when `Y_t` is. Hence the "white noise" conclusion of §14.15 is proved
    only up to the constancy of the variance.

## Pass 2: survey items checked

22. Hayashi p. 435, Analytical Exercise 7 (survey error 2): `|F − λI_p| = (−1)^p(λ^p − φ₁λ^{p−1}
    − ⋯ − φ_p)` (cofactor expansion along the first row), so the printed "left-hand side is
    `λ^p − φ₁λ^{p−1} − ⋯`" holds only for even `p`; the root equation is unaffected. The companion
    form is not formalised in F5 (Hayashi Ch 6 project).

23. Hayashi p. 417 (survey error 1, `C'C = V` for `V⁻¹`) is in §6.7, and Hansen Theorem 14.33
    (wrong cross-reference) is covariance-matrix estimation: neither is in pass 2 (Hayashi Ch 6
    project; pass 4).

24. Hansen Exercise 14.7 (`Σ_{j=0}^{q}` for `Σ_{j=0}^{∞}`, recorded in pass 1): the correct MA(∞)
    autocovariances and autocorrelations are `prop_6_1_b` (`ρ(k) = Σ_j θ_{j+k}θ_j / Σ_j θ_j²`
    follows by dividing by `γ(0)`).

## Pass 3: Gordin's CLT, vector processes, VAR(p)

25. **Hayashi, Gordin's condition and Proposition 6.10, pp. 402–404 (proof cited to Gordin 1969
    and White 1984 Theorem 5.15).** Proved (`prop_6_10`, general form `gordin_clt` for
    `y_t = f(x_t)` with the information `I_t = (x_t, x_{t−1}, …)` of a strictly stationary
    ergodic `x`). Conditions (b) and (c) are imposed at `t = 0`; Hayashi's remark that this is
    equivalent by stationarity is proved (`gordin_condExp_rep`: one measurable function of the
    past represents `E(y_{s+j} | I_s)` at every date, so the norms in (b) and (c) do not depend
    on `t`; `gordin_setup`). The proof is the Hannan–Heyde martingale approximation, which uses
    exactly condition (c): `e_t = Σ_j r_{t+j,j}` and `‖Σ_{t<n}(y_t − e_t)‖² ≤ 2(Σ a)Σ_{m<n}T_m`
    (`rev_approx_bound`). The claims "`E(y_t) = 0`", "`{γ_j}` absolutely summable" and "an m.d.s.
    satisfies Gordin's condition" are proved as stated (`gordin_integral_eq_zero`,
    `gordin_autocov_summable`, `gordin_of_mds`); the m.d.s. is with respect to the process's own
    past (for a larger filtration the tower property reduces to this case). `ȳ` is the mean of
    `y_0, …, y_{n−1}`.

26. **Hayashi §6.3, pp. 387–390.** (i) Vector white noise (6.3.1) is defined without the
    positive definiteness of `Ω`, which none of the results uses (`IsVecWhiteNoise`). (ii) The
    VAR(p) stability condition is used in its companion-matrix form: all eigenvalues of the
    companion matrix `F` inside the unit circle (`lss_IsStable (varCompanion q Φ)`), which is
    Hayashi's (6.3.8′) since `det(Iz^p − Φ₁z^{p−1} − ⋯ − Φ_p)` is the characteristic polynomial
    of `F`; this determinant identity, and with it the equivalence with (6.3.8), is not
    formalised. (iii) "It is the unique covariance-stationary solution" (p. 389): the MA(∞) with
    `Ψ_0 = I`, `Φ(L)Ψ(L) = I` and absolutely summable, geometrically bounded `Ψ_j` is constructed
    and its mean and autocovariances computed (`var_stationary`); that it solves the VAR in `L²`
    and is unique is not formalised. (iv) The multivariate Propositions 6.8–6.10 (p. 404–405) are
    stated coordinatewise: (6.8)(a) as mean-square convergence of every coordinate, (6.8)(b) for
    the covariances of `√n ȳ_a, √n ȳ_c`. (v) The multivariate Proposition 6.9 (6.5.7) is not
    stated separately.

27. **Hansen, §15.4, p. 515 (illustration of Theorem 15.5).** "`Θ3 = A1Θ2 + A2Θ2 + A2Θ0`" should
    read `Θ3 = A1Θ2 + A2Θ1 + A3Θ0` (the displayed `Y3` on the line above is correct). Theorem 15.5
    itself is correct; the recursion is `var_psi_succ` (for a VAR(p) written in companion form).

28. **Hayashi, Assumption 3.5′ and (6.6.1), pp. 406–407.** The CLT `√n ḡ →d N(0, S)`,
    `S = Σ_j Γ_j`, does not use the nonsingularity of `S` (`eq_6_6_1`); nonsingularity is needed
    only for the GMM results that invert `S`. Hansen's Theorem 14.16 leftovers (constancy of
    `σ²` and strict stationarity of the projection errors) remain unformalised (item 21).

29. **Survey errors in pass-3 scope, checked.** Hayashi p. 435 Analytical Exercise 7 (item 22):
    the companion form is now formalised (`varCompanion`), but the determinant `|F − λI|` is not,
    so the sign error is recorded without a Lean statement. No other printed error was found in
    the pass-3 material of §6.3 and §§6.5–6.6: the formulas (6.3.4), (6.5.4)–(6.5.6), (6.5.8),
    (6.6.1)–(6.6.2) and the AR(1) values `[E r_{tj}²]^{1/2} = |φ|ʲσ`, `Σ|φ|ʲσ = σ/(1 − |φ|)` were
    checked against the page images and proved as printed.

## Pass 4: estimating the long-run variance (Hayashi §6.6, Hansen §§14.34–14.35)

30. **Hayashi, p. 408 (consistency of `Γ̂_j`).** The book requires "some suitable fourth-moment
    condition (which we will not bother to state)" and omits the proof. Stated and proved: with
    `ĝ_t = g_t − A_t θ̂` (Hayashi: `A_t = x_t z_t'`, `θ̂ = δ̂ − δ`), ergodic stationary data,
    `E g_{ta}² < ∞`, `E A_{t,ac}² < ∞` (for Hayashi `E(x_{ta} z_{tc})² < ∞`) and `θ̂ →p 0`,
    `Γ̂_j →p Γ_j` for every fixed `j` (`eq_6_6_3_consistent`). The estimation error is bounded
    uniformly in `j` by `(T + T²) R_n`, `T = Σ_c |θ̂_c|`, `R_n = (1/n) Σ_t (r_t² + G_t²)`
    (`sa_resid_bound`); this is the `o_p` argument and is reused for growing bandwidths.

31. **Hayashi, p. 410 (QS kernel).** (i) Formula (6.6.9) is undefined at `x = 0`; `hacQS`
    sets `k(0) = 1`, the limit (`hack_qs_tendsto`). (ii) "Since `k(x) ≠ 0` for `|x| > 1` in the
    QS kernel, all the estimated autocovariances enter": read literally the premise is false,
    since `k(x) = 3(sin m − m cos m)/m³` (`m = 6πx/5`, `hack_qs_eq`) vanishes where `tan m = m`;
    `hack_qs_zero_gt_one` exhibits a zero `x* ∈ (1, 5/4]` (intermediate value theorem on
    `[4π/3, 3π/2]`). What is true, and all the argument needs, is that `k` does not vanish
    identically beyond `1` (`hack_qs_five_fourths`: `k(5/4) ≠ 0`); then `k(j/q) ≠ 0` for some
    `j > q`, so autocovariances beyond the bandwidth enter. Miao's `gm_qs` agrees with (6.6.9)
    away from `0` (`eq_6_6_9`).

32. **Hayashi, pp. 408–410 (consistency of kernel estimators, cited to Andrews and Den
    Haan–Levin) and footnote 12.** The book states no conditions. Proved (`hac_consistent`)
    under explicit sufficient conditions: ergodic stationarity; the moments of item 30 and
    `E(g_{ia}g_{0b})² < ∞`; **dependence**: the autocovariances of every lag-product process
    `u_s = g_a(X_{s+i}) g_b(X_s)` are bounded by one summable sequence `c` (uniformly in
    `i, a, b`; this is what absolutely summable fourth-order cumulants together with summable
    autocovariances give); `Σ_j |Γ_j| < ∞`; a kernel with `|k| ≤ B`, `k → 1` at `0` and
    `Σ_{0≤i<N} |k(i/Q)| ≤ BQ` for `Q ≥ 1` (truncated and Bartlett with `B = 2`, QS with
    `B = 48`); a bandwidth with `q(n) → ∞`, `q(n)²/n → 0` and `q(n) Σ_c |θ̂_c| →p 0`. Andrews'
    rates (`n^{2/5}`, `n^{1/3}`) and optimal bandwidths are not formalised. The conditions are
    jointly satisfiable: i.i.d. data with `E g = 0` and fourth moments satisfy the dependence,
    moment and summability conditions (`haci_instance`, `hac_consistent_iid`), and
    `q(n) = n^{1/4}` the bandwidth conditions (`hacc_rate_instance`). The Newey–West
    positive-semidefiniteness (`nw_posSemidef`) is proved for integer bandwidths `q`, the case
    of Hansen's `q = M + 1` and Hayashi's example `q(n) = 3`.

33. **Hansen, Theorem 14.33 (p. 483).** Printed: "Under the assumptions of Theorem 14.32,
    `V̂ →p V`". Theorem 14.32 is the misspecified (best-linear-projection, α-mixing) case with
    `V = Q⁻¹ΩQ⁻¹`, `Ω` the long-run variance of `X_t e_t`; there `V̂ = Q̂⁻¹Σ̂Q̂⁻¹` (14.48)
    converges to `Q⁻¹ΣQ⁻¹`, `Σ = E(X_tX_t' e_t²)`, which differs from `V` whenever the scores are
    serially correlated, as the book itself says at the start of §14.35. The theorem holds under
    the assumptions of Theorem 14.30 (correct specification, MDS errors), where `Ω = Σ`.
    Proved: `V̂ →p Q⁻¹ΣQ⁻¹` for any consistent `α̂` (`theorem_14_33`), which is the corrected
    statement once `Σ` is identified with Theorem 14.30's middle matrix; the `t`-ratio part
    needs Theorem 14.30's CLT (Hansen Ch 14 project). (Survey item confirmed.)

34. **Hansen, Theorem 14.34 (p. 484).** Stated under Theorem 14.32's α-mixing assumptions plus
    `Σ_ℓ α(ℓ)^{1/2−4/r} < ∞`, `M → ∞`, `M³/n = O(1)`, and cited to B. E. Hansen (1992).
    Proved (`theorem_14_34`) with the book's bandwidth hypotheses (`M → ∞`, `M³/n = O(1)`), a
    `√n`-consistent `α̂` (which Theorem 14.32 supplies), and the dependence condition of item 32
    in place of the mixing conditions. Deriving that condition from α-mixing needs Davydov's
    covariance inequality for products of four variables, which is not in Mathlib or the
    declared dependencies and belongs to the Hansen Ch 14 project (proposal decision 6 lists the
    α-mixing covariance inequalities as IN there). The proof needs only `M²/n → 0`; Hansen's
    `M³/n = O(1)` implies it.

35. **Hayashi, p. 412 (VARHAC).** "Positive semidefinite by construction" holds for any
    coefficient matrices `Φ̂_p`, invertible or not, because `(I − ΣΦ̂_p')⁻¹ = ((I − ΣΦ̂_p)⁻¹)'`
    (`varhac_posSemidef`, `varhac_est_posSemidef`). The population counterpart is proved for a
    VAR with stable companion matrix: `Ψ(1) = Σ_j Ψ_j = (I − ΣΦ)⁻¹` (`varhac_psi_sum_mul`) and
    `Γ₀ + Σ_{j≥1}(Γ_j + Γ_j') = (I − ΣΦ)⁻¹Ω(I − ΣΦ')⁻¹` (`varhac_lrv`). The BIC lag selection
    (6.6.11) is a definition (`varhacBIC`); Den Haan–Levin's consistency and rate results are
    cited and not formalised.

36. **Checked and correct as printed:** (6.6.3)–(6.6.8) (in particular (6.6.8): `k(1/3) = 2/3`,
    `k(2/3) = 1/3`, `k(1) = 0`, `eq_6_6_8`), (6.6.13)–(6.6.15), Hansen (14.48)–(14.50) and the
    `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))` example (`nw_hansen_omega_one`). Hansen's `Γ(ℓ) = E(u_{t−ℓ}u_t')` is
    the transpose of Hayashi's `Γ_ℓ = E(g_tg_{t−ℓ}')`; the symmetric sums agree (`eq_14_49`).
    Hayashi's p. 417 `C′C = V` (should be `V⁻¹`) is §6.7 material and is left to the Hayashi
    Ch 6 project, as the task directs.

37. **Leftover from passes 2–3.** The equivalence of the determinantal stability condition
    (6.3.8) with the companion-eigenvalue form (6.3.8′) is still not formalised (it needs the
    block determinant `det(λI − F) = det(λ^pI − λ^{p−1}Φ₁ − ⋯ − Φ_p)`); item 26 stands.
