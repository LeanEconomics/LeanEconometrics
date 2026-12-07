# Corrections and departures: Hansen Chapter 14, Time Series

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 14.
Lean names are relative to `Hansen.TimeSeries`; "F5" is `Econometrics.ErgodicStationary`. Every
book item is located in the [source map](source-map.md). Items 1–4 are the survey's printed
errors, each checked on the page image (pp. 473, 483, 508).

## Printed errors

1. **Theorem 14.33 (p. 483)** cites "the assumptions of Theorem 14.32" (the misspecified,
   α-mixing case), where `V̂ = Q̂⁻¹Σ̂Q̂⁻¹` converges to `Q⁻¹ΣQ⁻¹`, `Σ = E[X_tX_t'e_t²]`, which differs
   from Theorem 14.32's `V = Q⁻¹ΩQ⁻¹` whenever the scores are serially correlated (as §14.35 itself
   says). It holds under Theorem 14.30 (MDS errors, `Ω = Σ`). Proved in F5 as `theorem_14_33`
   (F5 correction 33): `V̂ →p Q⁻¹ΣQ⁻¹` for any consistent `α̂`. The `t`-ratio part is not
   formalised here (it needs Theorem 14.30's CLT in the AR(p) form; see open items).
2. **Exercise 14.1 (p. 508)**: "`ρ̂(k) →p γ(k)`" should be `ρ(k)`; "strictly stationary" is
   repeated. Proved in F5 (`ergthm_autocov`, `ergthm_autocorr`, F5 correction 3).
3. **Exercise 14.7 (p. 508)**: the denominator `Σ_{j=0}^{q} θ_j²` should be `Σ_{j=0}^{∞} θ_j²` for
   an MA(∞). Corrected `exercise_14_7`; the printed formula gives a different value
   (`exercise_14_7_printed_false`: `θ_j = 2^{−j}`, `ρ(1) = 1/2`, printed with `q = 0`: `2/3`).
4. **Exercise 14.10 (p. 508)**: the AR(2) is printed `Y_t = α₁Y_{t−1} + α₂Y_{t−1} + e_t`; the second
   lag should be `Y_{t−2}`. As printed the model is an AR(1) in `α₁ + α₂` with `b₂ = (α₁ + α₂)²`,
   not `α₁² + α₂` (`exercise_14_10_printed`: `4 ≠ 2` at `α₁ = α₂ = 1`). Formalised with
   `Y_{t−2}` (`exercise_14_10_a`).
5. **p. 473, Samuelson model (new).** "If `b ≥ 0`, the model has real eigenvalues iff
   `b ≥ 4d/(1 + d)²`" fails at `b = 0 < d`: then `α₁ = α₂ = 0`, both eigenvalues are `0` (real), but
   `4d/(1 + d)² > 0 = b`. Counterexample `samuelson_real_printed_false` (`b = 0`, `d = 1`);
   corrected for `b > 0`, `d ≥ 0` (`samuelson_real_iff`).

## Departures

6. **Theorem 14.15 (p. 460), the mixing CLT.** Proved for scalar `u_t` (`theorem_14_15`) under
   `Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` instead of Hansen's `Σ_ℓ α(ℓ)^{1−2/r} < ∞`. Since
   `α^{1/2−1/r} = (α^{1−2/r})^{1/2} ≥ α^{1−2/r}`, the condition used is stronger. The proof goes
   through Gordin's CLT (F5 `prop_6_10`): the mean-square form of Theorem 14.13.3
   (`mix_condExp_L2`, `‖E(u₀ | u_{−j}, …)‖₂ ≤ 8‖u‖_r α(j)^{1/2−1/r}`) gives Gordin's conditions,
   and mixing gives ergodicity (`mix_ergodic`). Hansen's own proof (pp. 504–505) has a gap: to
   show `var[e_t] < ∞` it compares `E|n^{−1/2}Σ e_t|` with `E|n^{−1/2}Σ e_{Bt}|` for the truncated
   martingale differences `e_{Bt}`, and no inequality between the two follows from what is shown.
   Hansen's exact condition is Ibragimov's (1962) theorem, whose proof (blocking, or the
   Dedecker–Rio projective criterion) is not formalised. The convergence of the long-run variance
   (14.17) is proved under Hansen's own condition (`eq_14_17`, from `eq_14_17_bound`). The vector
   case (Cramér–Wold) is proved in HAN15 (`Hansen.MultivariateTimeSeries`, `mclt_vector`), which
   imports this project.
7. **Theorem 14.13 (p. 459)** is proved for any two sub-σ-fields with a discrepancy bound
   (`mix_cov_bdd_le`, `mix_cov_Lr_Lq`, `mix_condExp_L1`) and stated for the pair process in
   Hansen's form (`theorem_14_13_1`–`theorem_14_13_3`). Hansen's truncation levels
   `D = α^{−1/r}‖Z‖_r` are undefined when `α = 0` or `‖Z‖_r = 0`; these cases are proved by letting
   the level tend to `0` or `∞`. In part 3 with `r = 1` the bound is the contraction
   `E|E(Z | ℱ)| ≤ E|Z|`. Hansen's proof of part 3 (p. 504) is replaced by `E|E(Z | ℱ)| = cov(η, Z)`
   with `η` the sign of `E(Z | ℱ)` and (14.73).
8. **Theorem 14.12 (p. 458)** is stated for windows `X_t = φ(Y_t, …, Y_{t−q})` with `φ` measurable
   on `E^{q+1}`; "the same summation and rate conditions" are `Σ α^s < ∞` (`s ≥ 0`) and
   `α = O(ℓ^{−r})` (`theorem_14_12_summable`, `theorem_14_12_rate`).
9. **Mixing implies ergodicity (p. 458).** Hansen argues through Theorem 14.8 (Cesàro mixing);
   here a direct cylinder approximation for `ℤ`-indexed strictly stationary processes
   (`mix_ergodic`). Theorem 14.14's "ergodic" part follows (`theorem_14_14`).
10. **Theorems 14.28–14.29 (pp. 479–480).** "Not purely deterministic" (`σ² > 0`, (14.19)) is
    assumed as `projErr (centLift P Y _) t ≠ 0` for every `t`: the constancy of `σ²` in `t` is not
    formalised (F5 correction 21). Hansen's proof is kept: if `Q` were singular, the first lag with a
    nonzero coefficient would lie in the closed span of its past (`ts_linearIndependent_lags`).
11. **Theorem 14.35 (p. 490).** The information set of the MDS part is a filtration `ℱ` in F5's
    indexing (`ℱ t` = information before date `t`): `X_t` is `ℱ t`-measurable, `e_t` is
    `ℱ (t+1)`-measurable, `E[e_t | ℱ t] = 0`. The mixing alternative of (14.56) needs the vector
    mixing CLT and is proved in HAN15 (`theorem_14_35_mixing`, module `TimeSeriesCompletions`,
    under the stronger condition of item 6 with moment order `r/2`; HAN15 corrections D8), as are
    Theorems 14.30–14.32 (`theorem_14_30`, `theorem_14_31`, `theorem_14_32`).
12. **Theorem 14.36 (p. 492)** is proved by comparison with `∫₀ⁿ xʳ dx` and `∫₁^{n+1} xʳ dx`
    rather than as a Riemann sum.
13. **Theorem 14.22 (p. 473)** inherits F5's setting for Theorem 14.23 (a strictly stationary
    ergodic white noise `e_t`); the equivalence with (14.35)–(14.37) is proved for the roots of
    `λ² − α₁λ − α₂` over `ℂ` (`theorem_14_22_iff`).
14. **Exercise 14.13(a)** ("`Y_t` is an MA(1) with white-noise `η_t`") is formalised through the
    hint, the first autocorrelation `ψ/(1 + ψ²) = θ/(2 + θ²)` (`exercise_14_13_b`); the
    construction of `η_t` (inversion of `1 + ψL`) is not formalised.
15. **Exercise 14.16**: the Gaussian fourth moment `κ = 3σ_Y⁴` is taken as the model's moment map;
    the non-identification is the non-injectivity of that map (`exercise_14_16`).
