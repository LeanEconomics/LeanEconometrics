# Corrections and departures: F6 ExtremumEstimators

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000) and Bruce E. Hansen,
*Econometrics* (Princeton University Press, 2022; manuscript pages). Lean names are relative to
`Econometrics.ExtremumEstimators`. Every book item is located in the
[source map](source-map.md). Hayashi's displayed formulas were read from the page images
(pp. 447, 457–458, 461, 463, 467, 470–497, 502–504). Pass 1 covers consistency (Hayashi §§7.1–7.2,
Hansen §§22.1–22.5, the consistency half of Hansen Proposition 13.1), items 1–17; pass 2 covers
asymptotic normality and testing (Hayashi §§7.3–7.4 with Analytical Exercises 2–3, Hansen
§§22.6–22.8 and Exercises 22.1–22.4, the distribution half of Hansen Proposition 13.1), items
18–38.

## Printed errors

1. **Hayashi, footnote 7, p. 461 (sign).** "A necessary condition for a twice differentiable
   function `h(x₁, …, x_p)` to be concave is that `∂²h/(∂x_j)²` be non-negative for all `j`."
   The condition is non-positivity. Counterexample to the printed statement
   (`footnote_7_printed_false`): `h(x) = −x²` is concave on `ℝ` and `h''(x) = −2 < 0`
   everywhere. Corrected statement (`footnote_7`): if `h` is concave on `ℝ^p`, every second
   partial derivative `∂²h/(∂x_j)²` (of the restriction `t ↦ h(x + t e_j)`, assumed
   differentiable) is `≤ 0`. The footnote's point (the second derivative of the normal
   log likelihood in `σ²` can be positive, so it is not concave) needs the corrected sign.

2. **Hayashi, Review Question 7.2.1, p. 468 (wording).** The question, titled "Necessity of
   density identification", asks to "show the necessity of conditional mean identification";
   its hint concerns `f(y_t | x_t; θ₁) = f(y_t | x_t; θ₀)`, i.e. conditional *density*
   identification (conditional mean identification is Review Question 7.2.2). Formalised as
   the necessity of density identification (`review_7_2_1`); Review Question 7.2.2 is
   `review_7_2_2`.

3. **Hayashi, Analytical Exercise 1(a), p. 501 (order of the argument).** Part (a) concludes
   from `a(w) ≠ 1` with positive probability that `a(w)` is non-constant; this uses
   `E a(w) = 1`, which is part (c). `exercise_7_1_a` proves the event identity
   `{a(w) ≠ 1} = {f(y|x;θ) ≠ f(y|x;θ₀)}`, `exercise_7_1_b` is strict Jensen for a non-constant
   `a` (`P(a ≠ E a) > 0`), `exercise_7_1_c` is `E a(w) = 1`, and (d) is `eq_7_2_12`, which needs
   no Jensen step (it uses `log u ≤ u − 1`, strict for `u ≠ 1`, `kl_integral_log_le`).

4. **Hansen, §22.3, p. 762 (empirical example; Hansen Ch 22 project).** Checked by hand, not
   formalised (empirical estimates). The probit intercept printed `+3.73` is almost surely
   `−3.73`: with `+3.73` the index is at least `6.1` for every education `≥ 0` and age in
   `[18, 80]` (the age terms `16.4x − 16.7x²`, `x = age/100`, are at least `2.41` on
   `[0.18, 0.80]`), so the fitted marriage probability is `≈ 1` for everyone. The statement that
   the probability is "an increasing yet concave function of age" fails beyond the peak at
   `x = 16.4/(2 · 16.7) ≈ 0.491`, i.e. about age 49.

5. **Hansen, Theorem 22.5 / (22.4), p. 767 (notation; deferred item).** `ψ` denotes both the
   score and the exponent in `C δ^ψ`, and in Theorem 22.6 a regressor transformation. Recorded
   only: Theorems 22.5–22.6 are deferred (proposal decision 6).

## Departures (formulation)

6. **Uniform convergence in probability and consistency use Mathlib's outer measure** (Hayashi
   (7.2.1)–(7.2.2), Hansen Definition 22.1). `UnifTendstoInProb P Q Q₀ Θ` is
   `P{∃ θ ∈ Θ, ε ≤ |Qₙ(θ) − Q₀(θ)|} → 0` for every `ε > 0`, with no measurability of the
   supremum; when the suprema are finite it is `sup_Θ |Qₙ − Q₀| →p 0` (`unif_iff_sup`), and for
   vector functions it is elementwise uniform convergence (`unif_vec_iff`, sup norm; Hayashi's
   Euclidean norm is equivalent). Consistency (`TendstoInMeasure`) of any extremum estimator
   holds without measurability of `θ̂`. Where a uniform law is derived from almost-sure
   convergence, the bad events are bounded by measurable ones (`unif_of_subset_measurable`):
   almost-sure convergence does not imply convergence in outer probability for arbitrary
   events.

7. **Hayashi, Proposition 7.1, p. 457.** True as stated; Hayashi does not assume `Q₀`
   continuous, and it follows from (ii) and (b) (`unif_continuousOn_limit`: a uniform-in-
   probability limit of continuous random functions is continuous). Condition (iii) is used only
   for the existence of a measurable estimator (Lemma 7.1); `prop_7_1` proves both the existence
   and the consistency of every extremum estimator. The book cites Amemiya; the proof here is
   Hansen's (p. 768).

8. **Hayashi, Proposition 7.2, p. 458.** "`θ̂` exists with probability approaching 1" is proved
   in the strong (outer-measure) form: `P*{Qₙ has no maximiser on Θ} → 0`; "θ̂ →p θ₀" for every
   estimator that is a maximiser whenever one exists; and a measurable such estimator exists
   (Lemma 7.1 on a fixed ball around `θ₀`, using condition (iii)) (`prop_7_2`). The parameter
   space is `ℝ^p` as `Fin p → ℝ` (sup norm), as in the convexity lemma.

9. **Hayashi, (7.2.5)–(7.2.6), p. 461 (concavity after reparameterisation).** Hayashi asserts
   that for a continuous one-to-one `τ`, `λ₀ = τ(θ₀)` is an interior point of `Λ = τ(Θ)` and
   `τ⁻¹` is continuous. For `Θ` open in `ℝ^p` both follow from Brouwer's invariance of domain,
   which is not in Mathlib; they are hypotheses of `eq_7_2_6` and `prop_7_4_reparam` (in
   Example 7.7 both are checked directly in the chapter project).

10. **Dominance conditions in envelope form** (Hayashi Lemma 7.2, Props 7.3, 7.5, 7.7; Hansen
    Theorem 22.2). `E[sup_Θ |m(w_t; θ)|] < ∞` is stated as the existence of an integrable `d`
    with `|m(w; θ)| ≤ d(w)` on `Θ` (Lemma 7.2's own form); the supremum over an uncountable `Θ`
    need not be measurable, and when it is, it is such an envelope (`mest_envelope_of_sup`,
    Miao's `assumption_12_1_7_of_sup`). For vector `g` the sup norm on `ℝ^K` is used (implied by
    the Euclidean-norm condition).

11. **Hansen, Theorem 22.2, p. 764 (continuity with probability one).** Read as
    `P(θ ↦ ρ(Y, X, θ) is continuous on Θ) = 1` (`ulln_ae`, `theorem_22_2`), strictly weaker than
    Hayashi's continuity for every observation. The weaker reading of Newey–McFadden's Lemma 2.4
    (continuity at each `θ` with probability one, a null set depending on `θ`) would need outer
    integrals of the bracketing functions and is not formalised. Measurability of `ρ(·; θ)` is
    implicit in Hansen and explicit here.

12. **Hansen, Theorem 22.1, condition 2, p. 764.** `inf_{‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` is stated with
    an explicit gap (`IsWellSeparatedMin`: some `η > 0` with `S(θ) ≥ S(θ₀) + η`), which is the
    intended meaning and avoids the junk value of `sInf` on empty or unbounded sets.

13. **Hayashi, Proposition 7.7, p. 467.** The symmetry of `Ŵ` is not needed and is dropped;
    `W` symmetric positive definite is `Matrix.PosDef`. Measurability of `Ŵ` is needed only for
    the existence of a measurable estimator (`prop_7_7_exists`), which Hayashi attributes to
    Lemma 7.1 without listing it.

14. **Hansen, Proposition 13.1, p. 432.** Hansen states it "under general regularity
    conditions" without listing them. The consistency half is proved with: i.i.d. observations,
    a compact parameter space, `g(w; β)` continuous in `β` and measurable in `w`,
    `E sup ‖g‖ < ∞`, `E g(β) = 0` iff `β = β₀`, `Ŵ →p W > 0` (`prop_13_1_consistency`). Since
    `J(β) = n gₙ'Ŵgₙ` vanishes identically at `n = 0`, minimisation is used only for `n ≥ 1`
    (`cons_eventually`). The distributional half is pass 2.

15. **Conditional densities** (Hayashi (7.2.11), footnote 8). The data are pairs `w = (y, x)`;
    `IsCondDensity P W μx ν f₀` says that `E g(y, x) = ∫∫ g(y, x) f₀(y | x) dν(y) dμx(x)` for
    measurable `g ≥ 0`. As in footnote 8, the densities are assumed positive (on `Θ`), and each
    `f(· | x; θ)` integrates to one.

16. **Parameter spaces.** The abstract results (Lemma 7.1, Prop 7.1, Hansen Theorem 22.1) hold
    for any compact subset of a metric space; the results that use the convexity lemma or Miao's
    uniform law take `Θ ⊆ ℝ^p` as `Fin p → ℝ` with the sup norm (topologically the same as
    Hayashi's Euclidean space).

## Miao's GMM results

17. **Miao, Theorem 12.1.1** (DynamicProgramming `StructuralEstimation`) is recovered as an
    instance of Proposition 7.7 (`miao_theorem_12_1_1`). The abstract route was used for
    Proposition 7.7 (rather than importing Miao's theorem) because Hayashi's hypotheses are
    weaker than Miao's (no positive semidefiniteness of `Ŵ`); Miao's uniform law
    (`gm_ulln_scalar`), perturbation bound (`gm_quadForm_perturb`) and quadratic-form lemmas are
    reused.

## Pass 2: printed errors

18. **Hayashi, the Mean Value Theorem, pp. 470–471 (false as displayed; footnote 10 corrects
    it).** The displayed statement gives one mean value `x̄` for the whole vector
    `h : ℝ^p → ℝ^q`; for `q ≥ 2` it is false: for `h(t) = (cos t, sin t)` on `[0, 2π]` no `x̄`
    works (`footnote_10`, a corollary of F4's `lemma_2_5_mvt_false`). Footnote 10 says the mean
    value differs from element to element; that is the statement proved (`eq_7_3_5`): row `i`
    of `∂h/∂x'` is evaluated at its own `x̄ᵢ` (`mvJac`). Consequently `H̄` in (7.3.5)–(7.3.8), `Ḡ`
    in (7.3.30)–(7.3.32), `A(θ̄)` in (7.4.6) and the corresponding matrices of the LM derivation
    have rows evaluated at different points; each row's mean value is consistent
    (`mv_consistent`) and the row-wise matrix converges by footnote 11 (`footnote_11_rows`).
    "This complication does not affect the discussion in the text" is confirmed.
19. **Hayashi, (7.3.22)–(7.3.26), p. 478 (Example 7.11; checked here, formalised in the Hayashi
    Ch 7 project).** "The term in braces in (7.3.22) is between 0 and 2" is false as a signed
    statement: with `m = φ/Φ` and `λ = φ/(1 − Φ)` (`φ' (v) = −vφ(v)`) the braces equal
    `−m(v)(m(v) + v)` for `y = 1` and `−λ(v)(λ(v) − v)` for `y = 0`, both in `(−1, 0)`. Its absolute
    value is below `1 ≤ 2`, so (7.3.26) `‖H‖ ≤ 2‖xx'‖` holds (indeed with constant 1). No F6
    theorem depends on it.
20. **Hansen, Exercises 22.2–22.4, p. 771 (implicit condition).** The asymptotic covariance
    asked for is that of Theorem 22.4 at the true `θ₀`, which requires `θ₀` to minimise
    `S(θ) = E g(Y − X'θ)`; at an interior minimiser `E[X g'(e)] = 0` is necessary
    (`exercise_22_2_center`, from `eq_22_3`), and it fails in general: for `g(u) = u⁴/4`, `X = 1`
    and `e ∈ {2, −1}` with probabilities `1/3, 2/3` (`E e = 0`, `E e³ = 2`), `S'(θ₀) = −2 ≠ 0`
    (`exercise_22_3_counterexample`). Exercise 22.4 has a further identification failure: the
    criterion is `2π`-periodic (`exercise_22_4_periodic`).

## Pass 2: departures

21. **The "technicalities" of p. 473 are proved.** Hayashi ignores that (i) `θ̂` is interior and
    (ii) `(1/n) Σ H(w_t; θ̄)` is nonsingular only with probability approaching one. The engine
    `an_taylor` handles both: if `Aₙ Uₙ = −Bₙ cₙ` with probability approaching one, `Aₙ →p A`
    nonsingular, `Bₙ →p B` and `cₙ →d Z`, then `Uₙ + A⁻¹Bcₙ →p 0` (no measurability of the
    random matrices is needed, so the row-wise mean value matrices of item 18, chosen by choice,
    are allowed). The first-order conditions (7.3.4) and (7.3.28) are derived from interior
    maximisation (`eq_7_3_4`, `eq_7_3_28`), not assumed.
22. **Proposition 7.8, conditions (2) and (4).** "Twice continuously differentiable" is used as:
    `m(w; ·)` twice differentiable on a ball `B(θ₀, r) ⊆ Θ` (for the mean value theorem), Hessian
    entries continuous on a closed ball `B̄(θ₀, ρ)`, `ρ < r`, and the local dominance condition on
    that closed ball (a compact neighbourhood, so that Lemma 7.2 applies; `an_hessian_unif`). The
    dominance is in envelope form (as item 10). Consistency of `θ̂` and the CLT (3) are hypotheses,
    as in the book. Condition (4) may instead be given in its uniform form (7.3.8)
    (`prop_7_8_unif`), as the text allows. Positive definiteness of `Σ` is not needed (the
    text's remark); the limit law is stated as `N(0, Ψ⁻¹ΣΨ⁻¹')`, which is Hayashi's `Ψ⁻¹ΣΨ⁻¹` for
    symmetric `Ψ` (`prop_7_8_symm`; a Hessian is symmetric).
23. **Proposition 7.9.** Condition (3) is a hypothesis, as in the book, in the form
    `E s(w_t; θ₀) = 0` and `−E H(w_t; θ₀) = E[ss']`, plus `E s_i(w_t; θ₀)² < ∞` (needed by the
    Lindeberg–Lévy CLT (7.3.12); implicit in "the information matrix `E[ss']`"). The symmetry of
    `E[H]` follows from (3). The conclusion is `√n(θ̂ − θ₀) →d N(0, −E[H]⁻¹)` with
    `−E[H]⁻¹ = E[ss']⁻¹` ((7.3.13)).
24. **Analytical Exercise 2.** The interchange of differentiation and integration that the
    exercise assumes is proved under integrable bounds on the first and second derivatives of
    `f(y | x; θ)` on a ball (`exercise_7_2_deriv`; the "technical condition" of p. 475,
    Newey–McFadden Lemma 3.6). The identities are proved per conditioning value `x`, for a
    density with respect to any measure `ν` (`exercise_7_2_a`: `∫ s f dy = 0`;
    `exercise_7_2_b`: `−∫ H f dy = ∫ ss' f dy`, with `H` the Hessian of `log f`,
    `exercise_7_2_hessian`); this is the conditional version `E[s | x] = 0`,
    `−E[H | x] = E[ss' | x]`. The final "Law of Total Expectations" step to the unconditional
    expectations is not formalised here (it needs a signed form of `IsCondDensity`, whose
    pass-1 form is for nonnegative functions).
25. **(7.3.15).** Hayashi does not prove the consistency of the second estimator of
    `Avar(θ̂)`; it is proved (`eq_7_3_15`) under uniform convergence in probability of the sample
    outer product of the scores near `θ₀` (the role of the assumption cited from Newey–McFadden
    Theorem 4.4).
26. **Proposition 7.10.** `Ŵ` is assumed symmetric for every `n` (needed for the first-order
    condition (7.3.28) as printed: the gradient of `−½gₙ'Ŵgₙ` is `−Gₙ'Ŵgₙ` only for symmetric `Ŵ`;
    Hayashi's `Ŵ` is symmetric by construction). Conditions (2) and (4) are read as in item 22
    (`prop_7_10`) or in uniform form (`prop_7_10_unif`). This generalises Miao's
    `theorem_12_1_2` (which also proves consistency and assumes compactness and stationarity).
27. **Hansen, Theorem 22.4, p. 766 (Assumption 4 replaced).** Hansen's Lipschitz condition on
    `ψ` is used through the stochastic equicontinuity of PSE Theorem 18.5, an empirical-process
    result deferred with Theorems 22.5–22.6 (proposal decision 6). `theorem_22_4` proves the
    theorem for i.i.d. data with `ψ` differentiable near `θ₀`, its derivative continuous and
    dominated on a closed ball (Hansen's "sufficient condition for Assumption 3"). Hansen's
    proof also uses (22.3) `E ψ(θ₀) = 0`, which needs `∂S/∂θ = E ψ` (not stated; survey gap 4):
    it is proved (`eq_22_3`) under an integrable bound on `‖∂ρ/∂θ‖` on a ball, stated as
    hypotheses of `theorem_22_4`. `Q > 0` is `Matrix.PosDef` (symmetric positive definite).
28. **Hansen, (22.5), p. 767.** Hansen states no conditions for `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`; consistency is
    proved (`eq_22_5`) under uniform convergence in probability of `Q̂(θ)` and `Ω̂(θ)` near `θ₀`.
29. **The constrained estimator (7.4.4) and working assumption (C).** Hayashi cites consistency
    and asymptotic normality of `θ̃` (Newey–McFadden Theorems 9.1–9.2, Gallant–White, Amemiya).
    Consistency is proved (`eq_7_4_4`). For M-estimators (ML included), the Lagrange
    first-order conditions (7.4.15) are derived from Mathlib's Lagrange multiplier theorem
    (`eq_7_4_15`), which needs strict (here: continuous) differentiability of `m(w; ·)` and `a`
    and full row rank of `A(θ̃)` (true with probability approaching one). The bordered system
    (7.4.20) is solved with the partitioned inverse (`trin_bordered`), giving (7.4.21)–(7.4.22)
    and hence (C) (`prop_7_11_a`), instead of assuming (C).
30. **Proposition 7.11.** Proved for M-estimators (conditional and unconditional ML) with (D)
    as the hypothesis `Ψ(θ₀) = −Σ` (the information matrix equality, `prop_7_9` /
    `exercise_7_2_b`) (`prop_7_11`). Part (c) is proved in the stronger form "each statistic is
    `q*(dₙ) + o_p`" with the common quadratic form `q*(d) = (A₀Σ⁻¹d)'V⁻¹(A₀Σ⁻¹d)`,
    `V = A₀Σ⁻¹A₀'`; part (b) states convergence in distribution to `q*(Z)` with
    `q*(Z) ~ χ²(r)` (F3's `gq_mahalanobis`), for statistics assumed measurable (convergence in
    distribution requires it). `Σ̂`, `Σ̃` are any consistent estimators of `Σ` (Table 7.2's
    (7.4.12)–(7.4.14), (7.4.26) are instances; `eq_7_3_14`, `eq_7_3_15`).
31. **Efficient GMM in Proposition 7.11.** The Wald part is covered by `eq_7_4_11`, whose
    hypotheses (A), (B), (D) hold for efficient GMM by `review_7_3_5` and `eq_7_3_49`. The LM
    and LR statistics for GMM (the GMM halves of Review Questions 7.4.2 and 7.4.7, a separate
    constrained-GMM expansion) are not formalised in F6.
32. **Review Question 7.4.6.** The "second-order mean value expansion" that Hayashi says to take
    for granted is proved (`trin_taylor2`, Rolle's theorem twice); the LR expansion (7.4.27)
    for M-estimators is then derived in `eq_7_4_30`.
33. **The J statistic (p. 481) and (7.3.37).** Hayashi cites both (Newey–McFadden §9.5 and
    Theorem 5.1). Not formalised in F6; the J test belongs to the GMM chapter projects
    (Hayashi Ch 3/7, Hansen Ch 13), which have the linear-GMM infrastructure.
34. **Analytical Exercise 3 (linear regression trinity).** Parts (b), (e) (the LR form) and (f)
    (`W ≥ LR ≥ LM` from `x − 1 ≥ log x ≥ 1 − 1/x`) are proved (`exercise_7_3_b`,
    `exercise_7_3_e_LR`, `exercise_7_3_f`). Parts (a), (c), (d) and the SSR identities of the
    hint to (e) are restricted-least-squares algebra of Hayashi Ch 1 (`Hayashi/FiniteSampleOLS`,
    not a dependency of F6); they are left to the Hayashi Ch 7 chapter project.
35. **Hansen, Exercise 22.1 (a).** "The conditional density of `Y` given `X = x` is
    `f(y − x'θ)`" (a translation of a density) is not formalised; parts (b)–(c) are
    (`exercise_22_1`, `exercise_22_1_omega`; with independence of `e` and `X`,
    `Ω = E[XX'] I_f`, and the information equality gives `V = (E[XX'] I_f)⁻¹`).
36. **Measurability of estimators** is assumed where a convergence in distribution is
    concluded (`TendstoInDistribution` requires a.e.-measurability); `o_p` statements need none.
37. **Vectors.** Parameters are `Fin p → ℝ` (as in pass 1 and Miao); random vectors whose laws
    are taken are `EuclideanSpace ℝ (Fin p)` (`WithLp.toLp 2`), as in F4; matrices act through
    F4's `mulVecE`.

## Pass 2: Miao's GMM results

38. **Miao, Theorem 12.1.2** is generalised by `prop_7_10_unif` / `prop_7_10` (consistency is a
    hypothesis, no compactness); Miao's row-wise `eq_12_3`, `gm_jacobian`, `gm_sampleJac`,
    `gm_popJac`, `gm_M`, `gm_asymVar_eq`, `gm_efficiency`, `gm_efficient_var`, `eq_12_2`,
    `gm_covMat` and `lemma_12_1_1_iid` (the i.i.d. CLT, as `eq_7_3_12`) are reused.

39. **Non-vacuity (pass 2).** The hypotheses of Propositions 7.8–7.11 and Hansen's Theorem 22.4
    are jointly satisfiable, shown in Lean for i.i.d. fair coin tosses (module `Instances`,
    listed in the source map). The probability-measure instance of the product space enters
    the instance statements as an existential (`∃ (_ : IsProbabilityMeasure instP), …`), since
    the fair-coin law's probability property is a theorem, not a registered instance.
