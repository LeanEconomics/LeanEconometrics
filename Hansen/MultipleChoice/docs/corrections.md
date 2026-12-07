# Corrections and departures: Hansen Chapter 26

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 26, Multiple Choice,
pp. 829–852. Each item gives what the book says, what is true, and the Lean names. The pages
841, 845, 847, 848, 849, 850 and 851 were checked on the page images. Names are relative to
`Hansen.MultipleChoice`.

## Printed errors

1. **§26.12, p. 848, the response probabilities `P_j(δ, α)` and (26.24).** The denominators are
   `Σ_{ℓ=1}^J exp(δ_ℓ + X_ℓ'V)`, which omit the outside good although the text includes it
   (utility normalised to `0`); they should be `1 + Σ_{ℓ=1}^J exp(δ_ℓ + X_ℓ'V)`. As printed,
   `P̃_j(δ + c1) = P̃_j(δ)` (`blp_printed_shift`), so the claimed one-to-one map between `δ` and
   `S` fails (`blp_printed_not_injective`: `δ` and `δ + 1` give the same shares) and (26.25)
   cannot be inverted. With the outside good: `blpShare`; logit inversion `blp_logit_inverse`,
   `blp_logit_injective`; uniqueness of the solution of (26.25) for the simulated mixed shares
   `blp_unique`; and convergence of (26.26) `blp_iterate_tendsto`. The display also writes the
   measure twice ("`dF(V | α)dV`"); `mixedP` integrates against the law `F` only.
2. **§26.12, p. 848: "`P̃_j(δ, α)` is monotonically increasing in each element of `δ`".** `P̃_j`
   is increasing in `δ_j` but decreasing in `δ_ℓ`, `ℓ ≠ j` (`blp_share_mono`); counterexample to
   the printed claim: `blp_share_not_mono` (raising `δ_2` lowers `s_1`). The conclusion drawn
   (invertibility) holds with the outside good, by the strict non-expansion property of (26.26)
   (`blpT_strict`, `blp_unique`), not by coordinatewise monotonicity.
3. **§26.7, p. 840: "`E[V_jV_ℓ | X_j, X_ℓ] = X_j' var[η] X_ℓ`".** On the diagonal this omits
   `var(ε_j)`, and as an uncentred moment it also needs mean-zero errors (Type I extreme value
   errors have mean Euler's constant). True statement (covariances, `ε_j` uncorrelated with each
   other and with `η`): `cov(V_j, V_ℓ) = X_j' var(η) X_ℓ + 1{j = ℓ} var(ε_j)` (`mixed_cov`).
   Counterexample to the diagonal: `mixed_cov_printed_false` (nonrandom coefficient, `N(0, 1)`
   error: `var(V) = 1`, `X' var(η) X = 0`). The off-diagonal statement (`j ≠ ℓ`), which is what
   the text uses ("correlated across alternatives"), is the `j ≠ ℓ` case of `mixed_cov`.
4. **§26.7, p. 841: "`θ` is the list of all parameters including `η`".** `η` is the random
   coefficient; the parameters are `α` (the parameters of `F(η | α)`) and the `β_j`. In `mixedP`
   the law `F` carries `α`. No theorem is affected.
5. **§26.11, p. 845: counts "recorded as positive integers `Y ∈ {0, 1, 2, …}`".** The set given
   is the nonnegative integers, and `0` has positive probability: `poisson_zero_pos`
   (`P[Y = 0] = e^{−λ} > 0`).
6. **§26.11, p. 847: "treat the parameters as random variables, thereby obtaining a mixed probit
   model".** The model is a mixed Poisson model. The negative binomial as a Poisson–Gamma mixture
   is `poisson_gamma_mixture`.
7. **§26.13, p. 851, proof of Theorem 26.3: `μ_{jℓ} = X'(β_j − β_ℓ) + (Z_j − Z_ℓ)'γ`.** Theorem
   26.3 uses `W` for the alternative-invariant regressors and `X_j` for the alternative-varying
   ones: `μ_{jℓ} = W'(β_j − β_ℓ) + (X_j − X_ℓ)'γ`. The displayed `F_j` is also written at the
   shifted point (`F_j(ε) = Π_{ℓ≠j} Φ(ε_ℓ)φ(ε_j)`). `theorem_26_3` uses the theorem's notation.

## Imprecisions and departures

8. **Proofs of Theorems 26.1–26.3, (26.27), p. 849.** The text computes `P[Y = j]` as an iterated
   integral of the joint density and says "the `J − 1` inner set of integrals equals `F_j`".
   Here (26.27) is proved for any probability law on `ℝ^J` whose distribution function has a
   continuous partial derivative `F_j` in the `j`-th argument, without a joint density
   (`cfc_choice_prob`, by differentiating `t ↦ P[ε_j ≤ t, ε_ℓ ≤ ε_j + μ_{jℓ} ∀ℓ]`). Theorems
   26.1–26.3 are then `theorem_26_1_law`, `theorem_26_2_law` and `theorem_26_3`.
9. **Theorem 26.1 and Definition 26.2, `0 < τ ≤ 1`.** The integral identity (26.27) equals the
   logit probability for every `τ > 0` (`eq_26_27_gev`, `theorem_26_1`); `τ ≤ 1` is what makes
   (26.3) a distribution function. The existence of a probability law on `ℝ^J` with distribution
   function (26.3) (and (26.13)) for `τ < 1` is **not constructed**: Mathlib has no multivariate
   Stieltjes construction, and the alternative (a positive-stable mixture of Gumbel variables)
   needs positive stable laws, also absent. `theorem_26_1_law` and `theorem_26_2_law` are stated
   for any law with that distribution function; their hypotheses are satisfied for `τ = 1` (and
   all `τ_j = 1`) by the product Gumbel law (`theorem_26_1_law_instance`,
   `theorem_26_2_law_instance`), so they are not vacuous. Proved properties of (26.3): values in
   `(0, 1)`, monotone in each argument, `J = 1` and `τ = 1` cases.
10. **p. 831: GEV correlation `1 − τ²` (cited to Kotz and Nadarajah).** Not formalised (needs the
    law of item 9).
11. **§26.11, p. 846: "the second derivative is globally negative definite".** The Hessian
    `−Σ_i X_iX_i' exp(X_i'β)` is negative semidefinite, and negative definite exactly when the
    regressors have full rank (`poisson_hessian_neg`: `h'Hh < 0` iff `X_i'h ≠ 0` for some `i`).
    Global concavity holds regardless (`poisson_loglik_concave`).
12. **§26.7, p. 841: the simulator "converges in probability" to (26.14).** Proved in the
    stronger almost-sure form by the strong law (`mixed_simulator_ae`) and in probability
    (`mixed_simulator_prob`).
13. **§26.12, p. 848: "BLP show that the solution can be obtained by iterating on (26.26)".**
    Proved: (26.26) is a strict sup-norm non-expansion (`blpT_strict`; not a contraction with a
    uniform modulus on all of `ℝ^J`, since `Σ_ℓ ∂T_j/∂δ_ℓ → 1` as the outside share vanishes),
    so the solution is unique and, when it exists, the iteration converges to it from every
    starting value (`blp_iterate_tendsto`, by compactness). The existence of a solution of
    (26.25) for the simulated mixed shares is not formalised (it is explicit for logit,
    `blp_logit_inverse`).
14. **§26.3, p. 832: marginal effects (26.4), (26.9)–(26.10) and the ordered-response marginal
    effects** are stated as derivatives in every direction `h` (`eq_26_4`, `eq_26_9`, `eq_26_10`,
    `ord_me`, `ord_me_cum`).
