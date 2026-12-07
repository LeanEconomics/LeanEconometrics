# Corrections and departures: Hansen Chapter 7

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 7,
Asymptotic Theory for Least Squares, pp. 162–195. Every formula used was read from the page
images or the (clean TeX) text layer; the printed errors below were checked on the page images
(pp. 169, 170, 174, 187). Lean names are relative to `Hansen.AsymptoticLeastSquares`; every book
item is located in the [source map](source-map.md).

## Printed errors

1. **§7.4, p. 169 — the heteroskedastic example.** With `P[X₁ = X₂ = ±1] = 3/8`,
   `P[X₁ = −X₂ = ±1] = 1/8`, `E[e² | X₁ = X₂] = 5/4`, `E[e² | X₁ ≠ X₂] = 1/4`, one has
   `Q_XX = [[1, 1/2], [1/2, 1]]`, `Ω = [[1, 7/8], [7/8, 1]]` (Exercise 7.4, `exercise_7_4`,
   `jd_example_moments`) and `Q_XX⁻¹ = (4/3)[[1, −1/2], [−1/2, 1]]` (`jd_example_qinv`). The book
   prints `V_β = (9/16)[[1, −1/2], [−1/2, 1]]Ω[[1, −1/2], [−1/2, 1]] = (4/3)[[1, 1/4], [1/4, 1]]`.
   The prefactor is `(4/3)² = 16/9`, not `9/16`, and the result is
   `V_β = (2/3)[[1, 1/4], [1/4, 1]]` (`jd_example_vbeta`); both printed lines are false
   (`jd_example_printed_false`). The correlation `1/4`, the only conclusion drawn, is right
   (`jd_example_corr`).

2. **§7.9, p. 174 — HC2 and HC3 weights interchanged.** The text says that `V̂^HC2_β` and
   `V̂^HC3_β` replace `Ω̂` by `Ω̃ = n⁻¹ Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²` and `Ω̄ = n⁻¹ Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²`
   "respectively". By (4.38)–(4.39) (Chapter 4's `covHC2`, `covHC3`) HC2 uses `(1 − hᵢᵢ)⁻¹`, i.e.
   `Ω̄`, and HC3 uses `(1 − hᵢᵢ)⁻²`, i.e. `Ω̃`. The definitions here follow (4.38)–(4.39) (`vHC2`,
   `vHC3`, with `ahc_vHC2_eq`, `ahc_vHC3_eq`); Theorem 7.7 is unaffected since both `Ω̃` and `Ω̄`
   are consistent (`theorem_7_7`).

3. **§7.19, p. 187 — Theorem 7.15.** (a) The Cramér condition is printed as
   `E[exp(t(‖e‖⁴ + ‖X‖⁴))] ≤ B < 1`. For every `t ≥ 0` the left side is at least `1`
   (`edge_cramer_printed_false`), so as printed the theorem is vacuous; the intended condition
   is on the characteristic function, `limsup_{|t|→∞} |E[exp(it(‖e‖⁴ + ‖X‖⁴))]| ≤ B < 1` (the
   imaginary unit, the modulus and the quantifier over `t` are missing). (b) The smoothness
   hypothesis is stated for `g(β)`, which should be `r(β)` (§7.10's notation). (c) "thus
   `Φ(z_{1−α}) − 1 − α`" should read `Φ(z_{1−α}) = 1 − α` (`edge_one_sided`). The expansion
   itself is deferred (proposal decision 6); the cancellation of the `n^{−1/2}` term in the
   two-sided coverage, which the text derives from `p₁` even and `p₂` odd, is `edge_two_sided`.

4. **§7.13, p. 181 — `c = 1.96` and `0.95`.** Theorem 7.12 states `P[θ ∈ Ĉ] → 0.95` for
   `c = 1.96`. The limit is `2Φ(1.96) − 1 ≈ 0.950004`, not exactly `0.95` (`theorem_7_12` gives
   `2Φ(c) − 1` for every `c > 0`; the exact `1 − α` is attained by `c = Φ⁻¹(1 − α/2)`,
   `inf_ci_coverage_alpha`). Also, "an asymptotic `1 − α%` confidence interval" mixes a
   fraction and a percentage. (Numerical slips; no theorem depends on them.)

5. **Exercise 7.27, p. 195 — a missing assumption.** "Show that `β̃ →p β`" needs
   `E[XX'1{‖X‖ ≤ c}] > 0`, which is not stated. Without it the trimmed moment matrix can vanish
   identically: if every `‖Xᵢ‖ > c`, then `n⁻¹ Σ XᵢXᵢ'1{‖Xᵢ‖ ≤ c} = 0` for every `n`, so `β̃` is not
   defined (it is `0` with Lean's convention for the inverse of a singular matrix) and not
   consistent for any `β ≠ 0` (`exercise_7_27_needs_rank`). With the condition (part of
   Assumption 7.1 for the trimmed data) the claim holds (`exercise_7_27`).

## Departures (formalisation choices)

6. **Setting.** Observations are `i = 0, 1, …` (the book's `1, …, n`); `β̂`, `Q̂_XX`, `Q̂_XY`,
   `Q̂_Xe`, `Q_XX`, `Ω`, `V_β` are Hayashi Chapter 2's `olsB`, `sxx`, `sxy`, `gbar`, `sigmaXX`,
   `smat`, `avar`; `β̂` is `Q̂_XX⁻¹Q̂_XY` with Lean's `A⁻¹ = 0` for singular `A` (the book leaves
   `β̂` undefined there; every limit theorem is unaffected, Hayashi's `setup_b_sub_beta`). The
   finite-sample identities (7.3), (7.5), `V̂^HC0_β = nV̂^HC0_β̂` etc. are stated on the event that
   `Q̂_XX` is invertible or for `n ≥ 1`.

7. **Reduction to Hayashi (proposal decision 1).** Hansen's Assumption 7.1 gives Hayashi's
   Assumptions 2.1–2.4 for the projection coefficient (`setup_olsAssumptions`), and the i.i.d.
   mean-zero `Xᵢeᵢ` is an m.d.s. (`setup_mds`). Hayashi's Assumption 2.5 additionally requires
   `S = Ω` nonsingular; Hansen does not, so Theorem 7.3 uses Hayashi's `ols_asymp_normal`
   (Proposition 2.1(b) without that condition), and the inference theorems use Assumption 7.4
   (`R'V_βR > 0`) in place of Hayashi's `test_avar_posDef`.

8. **(7.21)–(7.23) and (7.42): matrix norms.** The book bounds `‖XᵢXᵢ'‖` by `‖Xᵢ‖²` for an
   unspecified matrix norm; here every entry is bounded, `|XₐX_b| ≤ ‖X‖²`
   (`vest_abs_mul_coord_le`, `eq_7_21`, `eq_7_23`). In (7.42) the Quadratic Inequality constant
   `λ_max((X'X)⁻¹)` is replaced by `n⁻¹Σₐ_b|(Q̂_XX⁻¹)ₐ_b|` (`eq_7_42`), which converges by the CMT;
   Theorem 7.17 follows as in the book.

9. **Theorems 7.16–7.17 and (7.24).** Proved for every `r > 0` (Theorem 7.17 is stated for
   `r ≥ 2`); the maxima are of `|êᵢ − eᵢ|` and `|hᵢᵢ|` (F4's `maxNorm`), and `o_p(aₙ)` is F4's
   `Isop`.

10. **Assumption 7.3.** `R` is Hansen's `k × q` matrix `∂r(β)'/∂β`; Lean uses `R' : q × k`
   (`Rf β`). "Continuously differentiable at `β`" is formalised as: `r` is differentiable at `β`
   with derivative `R(β)'`, and the derivative formula `R(·)` is continuous at `β`; `R̂ = R(β̂)`.

11. **t-statistic and intervals.** For a vector `θ = r(β)` the t-statistic and interval are for
   a component `θⱼ` (the book's scalar case is `q = 1`); Assumption 7.4 is `V_θ > 0`. The
   estimator `V̂_β` is any consistent measurable estimator (Theorems 7.6–7.7; HC0 is measurable,
   `func_measurable_vHC0`). `W = T²` for `q = 1` is the scalar identity `inf_wald_eq_tsq`.
   `χ²_q` is F3's `chiSq q`; its being a probability law is an instance argument discharged by
   F3's `chisq_isProbabilityMeasure`.

12. **(7.36).** The forecast-error decomposition is proved for an out-of-sample error
   independent of `x'(β̂ − β)` with mean zero: `E[(e − Z)²] = E e² + E Z²` (`eq_7_36`), the
   unconditional form of `E[ê²_{n+1} | X_{n+1} = x] = σ²(x) + x'V_β̂x`.

13. **(7.9).** `nV_β̂ →p V_β` is proved for any measurable `σ²(·)` with `E[XX'σ²(X)] = Ω`
   (`eq_7_9`); with `σ²(x) = E[e² | X = x]` this is the law of iterated expectations.

14. **Exercises.** 7.9, 7.11, 7.15, 7.23, 7.24 are formalised with a scalar regressor written as
   real sequences; 7.16 for a selection fixed independently of the data (any injective index
   map); 7.20 and 7.25 as least squares on `(√W Y, √W X)`; 7.12–7.14 as the gradients and
   variances that the delta method (Theorem 7.9) uses; 7.17(c) is exact arithmetic on the
   printed numbers.

15. **Exercise 7.19.** Hansen splits the `2n` observations at random. Here the halves are the
   even- and odd-numbered observations (`splitEven`, `splitOdd`): for an i.i.d. sample every
   split into two halves of `n` that does not depend on the data gives the same joint law of
   `(β̂₁, β̂₂)`, so the limit `√n(β̂₁ − β̂₂) →d N(0, 2V_β)` (`exercise_7_19`) is the same. The
   two estimators are independent (`split_indepFun_olsB`) and the joint step is F4's
   `indjoint_sub_gaussian`.
