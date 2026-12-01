# Corrections and departures: F4 Asymptotics

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages) and Fumio
Hayashi, *Econometrics* (Princeton University Press, 2000). Lean names are relative to
`Econometrics.Asymptotics`. Every book item is located in the [source map](source-map.md).
Hayashi's statements were read from the page images (pp. 89–97, 160–165 and 168).

## Printed errors

1. **Hayashi, Lemma 2.1, p. 91 (false as printed).** "Let `αₛₙ` be the `s`-th moment of `zₙ` and
   `lim αₛₙ = αₛ` where `αₛ` is finite. Then `zₙ →d z ⇒ αₛ is the s-th moment of z`." Without
   uniform integrability this fails. On `[0, 1]` with Lebesgue measure let `zₙ = n` on `[0, 1/n]`
   and `0` otherwise (`zₙ = n` with probability `1/n`, `moments_cex 1`). Then `zₙ →d z = 0`, the
   first moments `E zₙ = 1 → α₁ = 1` are finite, but `E z = 0 ≠ 1`; the sequence is not uniformly
   integrable (`lemma_2_1_printed_false`). Corrected (`lemma_2_1`): if `zₙ →d z`, `zₙˢ` is
   uniformly integrable as `n → ∞` (Hansen Definition 6.4, implied by
   `sup E|zₙ|^{s+δ} < ∞`, Hansen Theorem 6.13 = `theorem_6_13`) and `E zₙˢ → αₛ`, then `zˢ` is
   integrable and `αₛ = E zˢ`. The proof is Hansen's Theorem 6.14 (`theorem_6_14_real`). Hayashi's
   own Analytical Exercise 1 (`zₙ = n²` with probability `1/n`, `moments_exercise_2_1`) is an
   example of the same kind.

2. **Hayashi, proof of Lemma 2.5, p. 94 (the proof step is false; the lemma is true).** "By the
   mean-value theorem ... there exists a `K`-dimensional vector `yₙ` between `xₙ` and `β` such
   that `a(xₙ) − a(β) = A(yₙ)(xₙ − β)`." For vector-valued `a` (`r > 1`) no single `yₙ` need
   exist: for `a(t) = (cos t, sin t)`, whose derivative is `A(t) = (−sin t, cos t)`,
   `a(2π) − a(0) = 0` while `A(y)(2π − 0) ≠ 0` for every `y` (`lemma_2_5_mvt_false`). The mean
   value theorem holds row by row, with a different `yₙ` in each row, which is enough for the
   argument. The library proves the lemma without any mean value theorem, from the definition of
   the derivative (`theorem_6_8`, `lemma_2_5`): the remainder `r(x) = a(x) − a(β) − A(β)(x − β)`
   satisfies `‖r(x)‖ ≤ ψ(x)‖x − β‖` with `ψ(x) → 0 = ψ(β)`, so `√n r(xₙ) = o_p(1) O_p(1)`.

3. **Hansen, §6.7, p. 160 (notation).** `Zₙ = O_p(1)` is defined through `P[|Zₙ| > M_ε]` although
   `Zₙ` may be a random vector; the norm `‖Zₙ‖` is meant and is used (`IsOpOne`).

4. **Hansen, Theorem 6.13, p. 161 (imprecise).** "If for some `δ > 0`, `E‖Zₙ‖^{1+δ} ≤ C < ∞`"
   does not say for which `n`; the bound is read as holding for all `n` (`theorem_6_13`).

## Departures (statements formalised in a stronger or more explicit form)

5. **Differentiability at a point suffices (Hansen Theorems 6.8 and 6.10, Hayashi Lemma 2.5).**
   Hansen assumes `g` continuously differentiable in a neighbourhood of `μ` (Theorem 6.8) and
   `G(u)` continuous near `μ` (Theorem 6.10); Hayashi assumes continuous first derivatives. Only
   Fréchet differentiability at `μ` (`HasFDerivAt`) is assumed in `theorem_6_8`,
   `theorem_6_8_gaussian`, `theorem_6_10` and `delta_method_real`. Hayashi's `C¹` statement is
   `lemma_2_5` (`ContDiff ℝ 1 a`).

6. **Convergence in distribution (Hansen Definition 6.2; Hayashi p. 90).** Both books define
   `Zₙ →d Z` by convergence of the cdfs at continuity points of the limit cdf. The library uses
   Mathlib's `TendstoInDistribution`, weak convergence of the laws. For real random variables the
   two are proved equivalent (`cdf_tendstoInDistribution_iff`, both directions, each `Zₙ` on its
   own probability space if desired). For random vectors, weak convergence implies convergence of
   the multivariate cdf `F(u) = P[Z ≤ u]` (coordinatewise order) at its continuity points
   (`cdf_tendsto_of_tendstoInDistribution_euclidean`); the converse for vectors is classical but
   not formalised (see the source map), so all vector results are about weak convergence.

7. **Measurability.** Random elements whose law is taken are measurable (or a.e. measurable): the
   observations of a `RandomSample`, the statistics in `TendstoInDistribution` (Mathlib's
   definition requires this), `g(Zₙ)` in Theorem 6.7 (`g` measurable), the products `Aₙxₙ`,
   quadratic forms `Zₙ'WₙZₙ` and `g(μ̂ₙ)` in the Slutsky and delta-method statements, and `g` in
   Theorem 6.10. Random matrices that only enter through a plim (`PlimMat`) need not be
   measurable, nor do the sequences in the `o_p`/`O_p` algebra.

8. **Moments in `[0, ∞]`.** Theorems 6.12–6.13 and Definition 6.4 are stated with lower Lebesgue
   integrals (`∫⁻`), so `E‖Z‖` may be `∞`; Theorem 6.14 also concludes that the limit is
   integrable. Theorem 6.11 assumes `aₙ > 0` and `E‖Zₙ‖^δ < ∞`, and reads `E‖Zₙ‖^δ = o(aₙ)` as
   `E‖Zₙ‖^δ / aₙ → 0`. The rule "`O_p(aₙ)` and `aₙ/bₙ → 0` give `o_p(bₙ)`" assumes `aₙ ≠ 0`.

9. **`O_p(1)`.** `IsOpOne` asks for `P[‖Zₙ‖ > M] ≤ ε` for all large `n`;
   `stochorder_isOpOne_iff_limsup` proves it equivalent to Hansen's `limsup P[‖Zₙ‖ > M_ε] ≤ ε`.

10. **Indexing and limits.** A random sample is `X 0, X 1, …`, so Hansen's `Y₁, …, Yₙ` is
    `X 0, …, X (n − 1)` and `Ȳₙ = n⁻¹ ∑_{i<n} Xᵢ`. Normal limits are stated with the identity on
    `(ℝ^ι, N(0, V))`; any limit variable with that law works (`theorem_6_3_hasLaw`,
    `clt_tendstoInDistribution_congr_law`).

11. **Vectors and matrices.** Random vectors live in `EuclideanSpace ℝ ι` for any finite index
    type; a random matrix acts by `mulVecE A x = Ax`; `Aₙ →p A` is element-by-element convergence
    (`PlimMat`), as Hayashi defines it (p. 89), equivalent to convergence in the max-entry metric
    (`cmt_plimMat_iff`). Hayashi's Lemma 2.4(b) and (2.1.8) use the Euclidean inner product
    `yₙ'xₙ = ⟪yₙ, xₙ⟫`.

12. **Hayashi Lemma 2.5, hypotheses.** The hypothesis `xₙ →p β` is kept as stated but is implied
    by `√n(xₙ − β) →d z` (Review Question 2.1.4, `stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`);
    measurability of `xₙ` is added (item 7).

13. **Hayashi Analytical Exercise 1.** `zₙ = n²` with probability `1/n` is realised on `[0, 1]`
    with Lebesgue measure as `n²` on `[0, 1/n]`; for `n = 0` the variable is `0` (Hayashi starts
    at `n = 1`). The conclusion `E zₙ = n` holds for every `n`.

## Pass 2: heterogeneous central limit theorems, the maximum bound, fixed regressors

14. **Hansen, Theorem 6.4, p. 158 (made explicit; generalised).** `Vₙ^{−1/2}` is read as the
    symmetric square root (`(psdSqrt _)⁻¹` of `EMFMatrixAlgebra`, Hansen §A.13) and
    `νₙ² = λ_min(Vₙ)` as the smallest eigenvalue (`lambdaMin`, an infimum over the eigenvalues);
    "`νₙ² > 0`" is the hypothesis `Vₙ ≻ 0` (equivalent, `hclt_lambdaMin_pos`). The rows may have
    any finite index type (Hansen: `i = 1, …, rₙ`) and each row its own probability measure; `k ≥ 1`
    (`[Nonempty κ]`). The proof (`theorem_6_4`) checks that `Vₙ^{−1/2}Yₙᵢ` has row variance
    exactly `I` and satisfies the Lindeberg condition because
    `λ_min(Vₙ) ‖Vₙ^{−1/2}y‖² ≤ ‖y‖²` (`hclt_lambdaMin_mul_norm_sq_le`). The unnormalised
    statements `lindeberg_clt_vector` (`Σᵢ Vₙᵢ → V`, `V` possibly singular) and `lindeberg_clt`
    (scalar) are the general forms.

15. **Hansen, Theorem 6.5, p. 158 (hypothesis weakened).** Hansen assumes the limit `V > 0`;
    `theorem_6_5` assumes only `n⁻¹ Σᵢ Vₙᵢ → V` (the limit is then positive semidefinite,
    `lindv_posSemidef_of_tendsto`, and may be singular). (6.3) `sup_{n,i} E‖Yₙᵢ‖^{2+δ} < ∞` is
    stated as integrability of `‖Yₙᵢ‖^{2+δ}` with `E‖Yₙᵢ‖^{2+δ} ≤ C` for all `n, i`. The
    observations `i = 1, …, n` are indexed by `Fin n`.

16. **Hansen, Theorem 6.15, p. 161 (generalised).** `|Yᵢ|` is read as `‖Yᵢ‖` (the `Yᵢ` may be
    vectors), `max_{1≤i≤n}` is over the observations `Y 0, …, Y (n − 1)` (`maxNorm`), and the
    norms are assumed measurable. As printed the theorem needs no independence and uses the
    asymptotic uniform integrability of Definition 6.4 (`AsympUI`); `theorem_6_15` proves exactly
    that, so finitely many early observations may even lack `r` moments. The i.i.d. use pattern is
    `theorem_6_15_randomSample` and `maxbound_isop` (`max ‖Yᵢ‖ = o_p(n^{1/r})`).

17. **Hayashi, Proposition 2.A.1, p. 165 (redundant hypothesis).** Hayashi adds "an assumption
    called the Lindeberg condition on `{gᵢ}`" to Assumptions 2.1, 2.A.1 and 2.A.2. That condition
    is implied by Assumptions 2.A.1 and 2.A.2: `S_xx → Σ_xx` forces `max_{i≤n} ‖xᵢ‖²/n → 0`
    (`fixreg_max_norm_le`), and then for i.i.d. errors with finite variance
    `n⁻¹ Σᵢ E[‖xᵢ‖²εᵢ² 1{‖xᵢεᵢ‖ ≥ η√n}] ≤ tr(S_xx) E[ε² 1{|ε| ≥ K}]` for every `K` once `n` is
    large, which tends to `0` (`fixreg_weighted_clt`, `fixreg_tail_tendsto`). So
    `√n ḡ →d N(0, σ²Σ_xx)` holds without it (`fixreg_sqrt_n_gbar`); the nonsingularity of `Σ_xx`
    is not needed for this step either. The remaining conclusions of Proposition 2.5 (consistency,
    t and Wald statistics) are Hayashi Chapter 2 material.

18. **Hayashi, (2.12.11), p. 162 (hypothesis weakened).** Hayashi (citing Hamilton) assumes
    independent white noise with `E εₜ⁴ < ∞`. Independent white noise is an i.i.d. sequence with
    mean zero and finite variance (Hayashi, p. 101), a `RandomSample`; `eq_2_12_11` needs only
    `E εₜ² < ∞`. The vector `vₙ = Υₙ⁻¹ Σₜ xₜεₜ` is written `Σₜ εₜ (Υₙ⁻¹xₜ)` with
    `Υₙ⁻¹xₜ = n^{−1/2}(1, t/n)'` (`trendWeight`), as in (2.12.9); `εₜ`, `t = 1, …, n`, is
    `ε (t − 1)`. `eq_2_12_9` holds for `n ≥ 1`.

19. **Hansen, §6.4 and Hayashi, Appendix 2.A: the Lindeberg–Feller theorem.** Neither book states
    the scalar theorem; `lindeberg_clt` proves it for rows `Xₙₖ` of independent, square
    integrable, mean-zero variables with `Σₖ E Xₙₖ² → v ≥ 0` (not necessarily `1`) under the
    Lindeberg condition `Σₖ E[Xₙₖ² 1{|Xₙₖ| ≥ ε}] → 0`. Lyapunov's condition is stated as
    `Σₖ E‖Yₙₖ‖^{2+δ} → 0` (`lindv_lindeberg_of_lyapunov`).

No printed errors (false statements) were found in Hansen §6.4 (Theorems 6.4–6.5), §6.8
(Theorem 6.15), Hayashi §2.12 ((2.12.5)–(2.12.11), entries checked by `eq_2_12_9`,
`eq_2_12_10`) or Appendix 2.A; the survey lists none for these items either.
