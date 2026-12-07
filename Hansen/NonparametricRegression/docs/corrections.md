# Corrections and departures: Hansen Chapter 19

Bruce E. Hansen, *Econometrics* (2022), Chapter 19, Nonparametric Regression. Each item states
what the book says, what is proved, and the Lean names (relative to
`Hansen.NonparametricRegression`).

1. **Theorem 19.1, p. 677: "as nn → ∞".** Misprint for "as n → ∞". No formal consequence.

2. **Proof of Theorem 19.8, p. 703: "= o(1) as h → ∞" (twice).** Both limits are as `h → 0`
   (Assumption 19.1.1). The formal proof uses `h ↓ 0` throughout (`ka_approx`,
   `cons_error_avg`, `theorem_19_8`).

3. **Gap: Assumption 19.1.3 gives continuity only on a neighbourhood, while the proofs take
   limits of integrals over the whole line.** The proofs of Theorems 19.1, 19.2, 19.8 and 19.9
   (§19.26) pass from `∫ K(u)g(x + hu)du` to `g(x)∫K` "by continuity". With `g` continuous only
   near `x`, dominated convergence over `ℝ` needs a bound on `g` away from `x`, which the
   assumptions do not give for kernels with unbounded support (the Gaussian). The book's own
   standing assumption for §19.26, "K(u) = 0 for |u| > a" (p. 699), closes the gap: then only
   the values of `g` in `[x − ah, x + ah]` enter. Every asymptotic result here is proved for
   kernels of bounded support (`IsBSKernel`, instance `epanKernel_isBSKernel`), and then
   continuity **at** `x` suffices (`ka_approx`, `ka_consistent_local`: functions that are only
   measurable and continuous at `x` are truncated near `x`, which changes no kernel average once
   `hₙa` is below the truncation radius). The extension to unbounded kernels ("with additional
   technical arguments", p. 699) is not formalised: it needs a global condition (for instance
   `m·f` and `σ²·f` bounded, or `E|Y| < ∞` together with a tail condition `|u|K(u) → 0`), and
   whether the printed statements hold for every Definition 19.1 kernel under Assumption 19.1
   alone was not settled, so no counterexample is claimed.

4. **p. 674: "the rectangular kernel scaled to have a standard deviation of 1/3".** The binned
   estimator with `h = 1` is NW with the kernel `1{|u| ≤ 1}/2`, whose variance is `1/3`
   (standard deviation `1/√3`, which is why the matching Gaussian bandwidth is `1/√3`). The
   equivalence itself is `eq_19_1_nw` and `binned_eq_nw_rect` (rectangular kernel of Table 19.1
   at bandwidth `h/√3`).

5. **Footnote 3, p. 681: "(R_K/4)^{1/5} is bounded between 0.58 and 0.59" for single-peaked
   kernels.** True for the Epanechnikov, Gaussian, triangular and biweight kernels
   (`aimse_footnote3_epan`, `aimse_footnote3_gauss`, `aimse_footnote3_tri`,
   `aimse_footnote3_biweight`); for the rectangular kernel of Table 19.1 the constant is
   `(1/(8√3))^{1/5} = 0.5911… > 0.59` (`aimse_footnote3_rect`). Whether the flat rectangular
   kernel counts as "single-peaked" is not said; recorded as a remark.

6. **p. 681: efficiency losses "1%, 2%, and 3%" (triangular, Gaussian, rectangular).** The
   losses `(R_K/R_{K_E})^{2/5} − 1` lie in `(0.5%, 0.6%)`, `(2.0%, 2.1%)` and `(2.9%, 3.0%)`
   (`epan_efficiency_tri`, `epan_efficiency_gauss`, `epan_efficiency_rect`); the triangular
   figure is rounded up to 1%.

7. **Proof of Theorem 19.2.1, p. 701: "E[v̂(x)] = … = R_Kσ²(x)f(x)".** The last two lines drop
   the `o(1)`; the expectation converges to `R_Kσ²(x)f(x)`. Proved as a limit
   (`ka_consistent_local` inside `theorem_19_2`).

8. **Departures in the hypotheses (all weakenings except where marked).**
   * Theorems 19.8 and 19.2.1 use continuity of `m`, `f`, `σ²` at `x` only (`theorem_19_8`,
     `theorem_19_2`); Theorems 19.9–19.10 assume `m` differentiable near `x` with `m'`
     differentiable at `x`, and `f` differentiable at `x` (the book: `m''`, `f'` continuous on
     `N`), via Peano remainders (`bias_taylor2`, `bias_taylor1`).
   * Kernels have bounded support (item 3); Theorems 19.1 and 19.9 use Definition 19.2
     (variance one), as the book's proof does ("the kernel variance is one", p. 700).
   * Added: `E[e²] < ∞` (`NPModel.err_sq`), implicit in the definition of `σ²(x)`. The
     conditional moments `E[e | X] = 0`, `E[e² | X] = σ²(X)` are stated through bounded test
     functions (`NPModel.cond_mean`, `NPModel.cond_var`), and (19.14) likewise, with the
     integrability that a conditional moment presupposes (`CondMomentBound`).
   * (19.15) `nh⁵ = O(1)` is an eventual bound (`theorem_19_9`).
   * "Conditionally on `X`" in (19.3), (19.4) and §19.16 is modelled by a fixed design with
     uncorrelated errors (`eq_19_3`, `eq_19_4`, `wls_cond_mean`, `wls_cond_cov`); Theorem 19.2.1
     is proved for the formula (19.4) evaluated at the sample (`nwCondVar`), as in the book's
     proof.
   * The model has an i.i.d. sample (F4 `RandomSample`), as the chapter assumes (p. 671).
   Every hypothesis bundle has a proved instance: `npModel_instance` (`X ∼ U[0, 1]`,
   `e ∼ N(0, 1)` independent, with (19.14) for `r = 3`), `epanKernel_isBSKernel`,
   `bandwidth_instance` (`hₙ = (n + 1)^{−1/5}`, with `nhₙ⁵ ≤ 1`), and the five kernels of
   Table 19.1 (`*_isNormalizedKernel`).

9. **Theorem 19.4, p. 681.** The book refers to PSE Theorem 17.4 (calculus of variations).
   Proved directly (`epan_roughness_add_le`, `epan_roughness_le`): for every normalized kernel
   `R_K ≥ R_{K_E} + ∫(K − K_E)²`; the AIMSE statement is `theorem_19_4`. For kernels of any
   scale the invariant form `R_{K_E} ≤ σ_K R_K` holds (`epan_roughness_le_scaled`), so the
   restriction to Definition 19.2 is only a normalization.

10. **Exercise 19.5, p. 705: "h₀ = ∞".** Formalised as: `B_nw = 0`, the AIMSE `R_Kσ̄²/(nh)` is
    strictly decreasing on `(0, ∞)` and has no minimiser (`exercise_19_5`).

11. **Rolling binned means (19.1) versus Table 19.1.** (19.1) uses `|Xᵢ − x| ≤ h`, the table's
    rectangular kernel `|u| < √3`; the two estimators coincide when no observation lies exactly
    at distance `h` (`binned_eq_nw_rect`).

12. **Theorem 19.7, p. 686.** Stated for a sample of `n + 1` observations (so the IMSE is that
    of `n` observations, the book's `IMSE_{n−1}` for a sample of `n`), for any measurable
    leave-one-out rule `est(s, x)` (NW, LL and LP are instances), with the integrability of
    `e²w(X)` and of `(m − est)²w` that the expectations presuppose, and `E[e | X] = 0` in the
    form `E[φ(X)e] = 0` (`theorem_19_7`).
