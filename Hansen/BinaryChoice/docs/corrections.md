# Corrections and departures: Hansen Chapter 25

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 25, Binary Choice,
pp. 811–828. Each item gives what the book says, what is true, and the Lean names. Footnote 4
(p. 816) and the Chamberlain display (p. 824) were checked on the page images. Names are
relative to `Hansen.BinaryChoice` unless qualified.

## Printed errors

1. **§25.13, p. 824: "`P[Yᵢₜ = 0 | Nᵢ = 0] = 0`".** When `Nᵢ = Yᵢ₁ + Yᵢ₂ = 0` both outcomes are
   zero, so the conditional probability is `1`, not `0`. Corrected: `panel_cond_zero`
   (`P[Yᵢ₁ = 0, Yᵢ₂ = 0 | Nᵢ = 0] = 1` for every `β` and fixed effect); counterexample to the
   printed value: `panel_cond_zero_printed_false`. The text's conclusion (the `Nᵢ ∈ {0, 2}`
   observations do not involve `β`) is unaffected (`panel_cond_two`, `panel_loglik`).
2. **Exercise 25.14, p. 828: `Y = Y*1{Y* > 0}`.** This is a censored (Tobit) outcome, not a binary
   one: `Y* = 2` gives `Y = 2` (`exercise_25_14_printed_false`). The exercise is formalised with
   the binary outcome `Y = 1{Y* > 0}` of §25.4 (`exercise_25_14_a`–`exercise_25_14_d`).
3. **p. 818: "For the probit model `H_logit(−x) = H_logit(x)` is symmetric".** The sentence
   concerns the logit model: `H_logit` is symmetric (`pt_HLogit_neg`, giving (25.10),
   `eq_25_10`), while `H_probit` is not (`pt_HProbit_not_symm`: if it were, `λ(t) + λ(−t)` would
   be constant, but `λ(−t) = φ(t)/(1 − Φ(t)) > t`).
4. **p. 817, (25.8), and p. 825: "the minimizer (25.8) is unique"; "`β_logit` uniquely minimizes
   `ℓ_logit(β)`".** `β₀` maximises `ℓ(β)` (it minimises `−ℓ`, the criterion of Theorem 22.3).
   Corrected statements: `eq_25_8`, `eq_25_9`, `eq_25_9_Q` (maximiser), and the proofs of
   Theorems 25.1–25.2 identify `β₀` as the unique minimiser of `−ℓ` (`theorem_25_1_ident`,
   `theorem_25_2_ident`).
5. **p. 816, footnote 4: "`log φ(x) = −log(2π) − x²/2`".** The constant is `−½ log(2π)`:
   `lik_footnote_4`; the printed identity fails at every `x`: `lik_footnote_4_printed_false`. The
   conclusion (concavity of `log φ`) is unaffected (`lik_normal_logconcave`). (Not in the
   survey; found on the page image.)
6. **Proof of Theorem 25.4, p. 826: `E[‖X‖²(1 + |X'β|)²] ≤ E‖X‖² + ‖β‖²E‖X‖⁴`.** The expansion
   drops the cross term `2E[‖X‖²|X'β|]`; the inequality is false (`X ≡ 1`, `β = 1`: `4 ≤ 2`),
   `proof_25_4_printed_false`. Correct bound, from `(1 + a)² ≤ 2 + 2a²`:
   `E[‖X‖²(1 + |X'β|)²] ≤ 2E‖X‖² + 2‖β‖²E‖X‖⁴` (`proof_25_4_moment`). The conclusion
   `E‖Zλ(Z'β)‖² < ∞` holds, and the corrected bound is the one used in `theorem_25_4`.
7. **§25.12, p. 823: the IV probit parameter `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)`.** With the
   normalisation `var(e₁) = 1`, `σ₁₂ = ρσ₂²` and `σ_ε² = 1 − σ₁₂²/σ₂² = 1 − ρ²σ₂²`
   (`ivp_sigma_eps`) is determined by `(ρ, σ₂²)`; it is not a free parameter. If it is treated
   as free, `θ` is not identified: scaling `(β₁, β₂, ρ, σ_ε)` by any `c > 0` leaves the likelihood
   unchanged (`ivp_not_identified`). With `σ_ε = √(1 − ρ²σ₂²)`, relevant instruments
   (`γ₂ ≠ 0`) and the reduced form identified, the probit index determines `(β₁, β₂, ρ)`
   (`ivp_identified`, with `ivp_ratio_inj`).
8. **p. 814, history box: Verhulst "1938".** Pierre-François Verhulst introduced the logistic
   function in 1838 (and named it in 1845); he died in 1849. Historical; not formalised.
9. **p. 825, Stata note.** "Random effects probit is implemented with `xtoprobit` and random
   effects logit with `xtologit`. Fixed effects probit can be implemented with `xtologit, fe` or
   `clogit`": `xtoprobit`/`xtologit` are ordered-response commands (random effects probit/logit
   are `xtprobit`/`xtlogit, re`), and the conditional estimator is fixed effects *logit*
   (`xtlogit, fe`, `clogit`); §25.13 itself says there is no fixed effects probit estimator.
   Software; not formalised.
10. **Minor slips.** p. 823, (25.16): `μ(θ) = Xβ₁ + …` should read `X'β₁` (formalised as
    `X'β₁`, `ivMu`, `eq_25_16`); p. 812: "lie exclusively on the lies `y = 0` and `y − 1`" should
    read "lines `y = 0` and `y = 1`"; p. 824: the odds-ratio display writes `X₁ₜ`, `X₂ₜ` and
    `(X₂ₜ − X₁ₜ)'β` for `Xᵢ₁`, `Xᵢ₂`, `(Xᵢ₂ − Xᵢ₁)'β`, and the log likelihood on p. 825 writes
    `ΔXᵢₜ'β` in its second term for `ΔXᵢ'β` (`panel_odds_ratio`, `panel_loglik`); p. 812 "apparant",
    p. 814 "intruiging", p. 815 "stuctural", p. 822 "Manksi", "intepret", "identifed" (spelling).

## Departures

11. **§25.2: conditioning.** (25.1)–(25.2) are stated for `P = E[Y | 𝓜]` with an arbitrary
    sub-σ-algebra `𝓜` (the text's `𝓜 = σ(X)`), using Mathlib's `condExp` and `condVar`
    (`eq_25_1`, `eq_25_2`).
12. **§25.4: fixed regressors.** The latent-variable response probabilities are probabilities of
    events of the error `e` at a fixed `x` (`latent_response`, `latent_scale`, `eq_25_4`), which
    is `P[Y = 1 | X = x]` when `e` is independent of `X`. The variance `π²/3` of the standard
    logistic law is not formalised; the numerical claim `σ = π/√3 ≃ 1.8` is
    `latent_logistic_scale` (`1.8 < π/√3 < 1.82`).
13. **p. 816: log-concave density ⇒ log-concave distribution function.** Proved for a positive
    differentiable density with `F' = f > 0`, `F > 0` and `F(−∞) = 0` (`lik_logconcave_cdf`), the
    setting needed for the probit (`lik_probit_logconcave`); F3 records the general statement as
    not formalised.
14. **Theorems 25.1–25.2: condition (3).** `Q_logit > 0` and `Q_probit > 0` are used through their
    consequence "`X'δ ≠ 0` with positive probability for every `δ ≠ 0`" (`pt_ident_of_Q`), which
    gives the uniqueness of the maximiser of `ℓ` by strict concavity of `log G` (`eq_25_9`).
    `theorem_25_1`, `theorem_25_2` take the book's condition (for `Q_logit`, with the existence
    of the matrix, its entries integrable; for `Q_probit` this follows from `E‖X‖² < ∞`);
    `theorem_25_1_ident`, `theorem_25_2_ident` take the weaker condition. The pseudo-true value
    is a maximiser of `ℓ` over `ℝᵏ` lying in the compact `B` (the text's `argmax_β ℓ(β)`); the
    estimator maximises `ℓₙ` over `B`.
15. **Theorems 25.3–25.4: Assumption 4 of Theorem 22.4.** Hansen's Theorem 22.4 is applied in
    the smooth form proved in F6 and restated in `Hansen.MEstimators.theorem_22_4` (continuous,
    dominated Hessian entries near `β` replace the Lipschitz condition); all its conditions are
    verified. `theorem_25_3` needs only `E‖X‖² < ∞` (implied by the text's `E‖X‖⁴ < ∞`) since
    `|h_logit| ≤ 1`; `theorem_25_4` uses `E‖X‖⁴ < ∞` for `E‖Zλ(Z'β)‖² < ∞`. Interiority is
    `B(β, r) ⊆ B`.
16. **(25.15).** The information equality `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]` is stated
    with correct specification as `E[Y | X] = Φ(X'β)` (conditional expectation) and the
    expectations assumed to exist, as in Hayashi's (7.3.24), whose proof it uses (`eq_25_15`);
    the logit version `Ω_logit = Q_logit` uses Hayashi's `logit_moments`
    (`var_logit_correct_spec`).
17. **§25.9: the delta method.** The text gives no formula for the standard errors of marginal
    effects. Added: `me_jacobian`, `me_consistent`, `me_delta` (`√n(δ̂ⱼ(x) − δⱼ(x)) →d
    N(0, DVD')`, `D = g(x'β)eⱼ' + βⱼg'(x'β)x'`), for a fixed `x`. Consistency of the AME estimator
    (a uniform law of large numbers for `g(Xᵢ'β̂)`) is not formalised; `me_ame`, `me_ame_hat`
    give the identities of the text.
18. **§25.12: conditioning on `(X, Z)`.** The IV probit derivation holds `(X, Z) = (x, z)` fixed
    (the text's conditioning); the conditional law of `Y₁*` given `Y₂` uses Mathlib's
    `condDistrib` (`ivp_condDistrib`, via F3 `gc_condDistrib_add`).
19. **§25.13: independence over time.** Chamberlain's derivation multiplies `P[Yᵢ₁]P[Yᵢ₂]`; the
    formalisation takes the joint probability to be this product (`chamJoint`) and the
    conditional probability given `Nᵢ` as the ratio (`chamCond`).
20. **Exercise 25.12.** Answered by the consistency of the probit NLLS estimator under correct
    specification (`exercise_25_12`); the asymptotic distribution of NLLS is not restated.
21. **Data.** Observations are `(Y, X)` with `Y` a `Bool`; vectors are `Fin k → ℝ` with the sup
    norm (bounds use `Σᵢ|Xᵢ|` in place of `‖X‖`, equivalent up to constants).
