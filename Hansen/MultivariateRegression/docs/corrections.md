# Corrections and departures: Hansen Chapter 11

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 11, pp. 307–331. Each item
gives what the book says, what is true, and the Lean names. Formulas were checked on the page
images. Names are relative to `Hansen.MultivariateRegression` unless qualified.

## Printed errors

1. **Theorem 11.12 (p. 330), scaling.** Printed: `T² ~ m/((n − m)(n − 1)) F(m, n − m)`. True:
   `T² ~ m(n − 1)/(n − m) F(m, n − m)`, proved for every `m` (`theorem_11_12`, hypotheses
   `Σ > 0`, `n > m`). The printed law is false: `theorem_11_12_printed_false` (at `m = 1`,
   `n ≥ 3`, from F3's `wish_hotelling_printed_false`); the two constants differ for `n ≥ 3`
   (F3 `wish_hotelling_constants`).
2. **Theorem 11.12, statement and proof (p. 330).** The hypothesis "`Y ~ N(μ, Σ)`" should read
   "`Y₁, …, Yₙ` independent `N(μ, Σ)`" (the theorem is stated for the stacked sample law
   `N(1 ⊗ μ, Iₙ ⊗ Σ)`). In the proof, `(Ȳ − Σ)` should be `(Ȳ − μ)`, and the last line
   `n(n − 1)χ²_{n−m}/χ²_m` should be `(n/(n − 1))χ²_{n−m}/χ²_m`: with
   `Z = √n(Ȳ − μ) ~ N(0, Σ)`, `T² = (n − 1)Q/V` with `Q = Z'Σ⁻¹Z ~ χ²_m` and
   `V = (n − 1)Q/T² ~ χ²_{n−m}` independent (the proof of `theorem_11_12`).
3. **Theorem 11.11 (p. 329).** The hypotheses `Σ > 0`, `α ≠ 0` and `n ≥ m` (so that `W` is
   invertible almost surely) are implicit; `theorem_11_11` and `theorem_11_11_book` state them.
   In the proof `M₂ = I_{m−1} − Y₂(Y₂'Y₂)⁻¹Y₂'` should be `M₂ = Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (also F3
   corrections, item 5); the conditional step is `wsh_quad_fixed`/`wsh_quad_law`, the almost-sure
   full rank of `Y₂` (not mentioned in the book) is `wsh_ae_det`.
4. **Definition 11.2 (p. 329).** The definition of `W_m(n, Σ)` from `Y ~ N(μ, Iₙ ⊗ Σ)` needs
   `μ = 0` (with `μ ≠ 0`, `Y'Y` is noncentral Wishart): `def_11_2`; F3 `wish_def_printed_false`.
5. **Theorem 11.6 (p. 315).** Printed limit `nV̂_β̂ →p V_β`; the limit is the SUR variance
   `V*_β` of Theorem 11.4 (`theorem_11_6`).
6. **§11.8 (p. 316).** For `Σ = diag(σ₁², …, σ_m²)` the book writes
   `Σ^{-1/2}X̄ᵢ = X̄ᵢ diag(I_{k₁}σ₁^{-1/2}, …)`; the weights are `σⱼ⁻¹`
   (`sur_diag_scaling` with `wⱼ = σⱼ⁻¹`; `sur_diag_printed_false`). SUR = OLS for diagonal
   weights is `sur_eq_ols_diag`.
7. **§11.11, concentrated likelihood (p. 318) and Theorem 11.7 (p. 320).** The constant
   `(m/2)(n log(2π) − 1)` should be `−(nm/2)(log(2π) + 1)`, and since
   `Σ̂(G) = n⁻¹(Ỹ'Ỹ − …)`, the term `−(n/2) log det(Ỹ'Ỹ)` should be `−(n/2) log det(Ỹ'Ỹ/n)`
   (`rrLogLik`, `theorem_11_7_loglik`); `theorem_11_7_printed_const_false` refutes the printed
   constant (at `n = m = 1`).
8. **Theorem 11.7 (p. 320), `Â⊥`.** The theorem says "the `m − r` smallest eigenvalues" of
   `Ẽ'Ẽ` with respect to `Ỹ'Ỹ`; (11.21) on p. 319 says "the largest `m − r`", which is the
   correct one (an argmax of `det(A'Ẽ'ẼA)/det(A'Ỹ'ỸA)`). The `A⊥` part is not formalised.
9. **§11.9 (p. 316), first-order conditions.** `∑ᵢ X̄ᵢŜ(Yᵢ − X̄ᵢβ̂)` lacks a transpose
   (`X̄ᵢ'`), and the `S`-derivative `(n/2)Ŝ⁻¹ − ½ tr(∑ᵢ(·)(·)')` should not take a trace (it is a
   matrix equation, `(n/2)Ŝ⁻¹ − ½∑ᵢ(·)(·)' = 0`). The formalisation replaces the derivatives by
   exact maximisation (`mle_beta_step`, `mle_sigma_step`, `mle_eq_iterated_sur`).
10. **Exercise 11.12 hint (p. 331).** "`U = Σ^{1/2}X` and `V = Σ^{1/2}X`": the second is
    `V = Σ^{-1/2}X̄`. The hint inequality is `sur_hint_ineq`.

## Departures

11. **Theorems 11.1–11.4, 11.6 (asymptotics).** By proposal decision 4 these are stated as
    corollaries of Hayashi's multiple-equation GMM under Hayashi's Assumptions 4.1–4.5 (and 4.7
    for SUR), which Hansen's i.i.d. Assumption 7.2 implies through `msys_stationary` (F5
    `erg_randomSample`); Hayashi's Assumption 4.5 asks `Ω = E[X̄'ee'X̄]` nonsingular. SUR is
    Hayashi's SUR (regressors linear in the common instruments, the union of the regressors).
    Non-vacuity: `msys_ols_instance`, `msys_sur_instance`.
12. **Theorem 11.2** is proved for any estimator with `√n(β̂ − β) →d N(0, V)`, `V ≥ 0`
    (`theorem_11_2`, F4's delta method `theorem_6_8`).
13. **Theorem 11.3** is proved for the robust estimator `nV̂_β̂` with residuals from any
    consistent first step (`theorem_11_3`); the homoskedastic `nV̂⁰_β̂ →p V⁰_β` is not restated.
14. **§11.4** conditions on the regressors by treating them as fixed (the book's
    "conditional on `X`"); the error moments are those of the stacked error vector.
15. **Theorem 11.5** is proved for population matrices `E[·]` of a random `m × k` regressor
    matrix with square-integrable entries (`theorem_11_5`).
16. **Theorem 11.9** assumes the first `r` eigenvalues of `Σ̂` positive (`D̂^{-1/2}` exists).
17. **§11.14, `‖var[F̂ᵢ]‖ ≤ B/λ_min(Λ'Λ)`** is proved as the quadratic-form bound
    `x'var[F̂]x ≤ (B/c)x'x` (`afm_quad_bound`); Assumption 11.1 is stated with `λ_max(Ψ) ≤ B` as
    `Ψ ≤ B·I` and `λ_min(Λ'Λ) → ∞` as `Λ'Λ ≥ cₖ·I`, `cₖ → ∞` (`Assumption111`).
18. **(11.20)**: the equality of the argmin of `det(G'(X̃'X̃ − A)G)/det(G'X̃'X̃G)` and the argmax of
    `det(G'AG)/det(G'X̃'X̃G)` is not used; Theorem 11.7 is proved in the argmin (determinant of
    `Σ̂(G)`) form.
