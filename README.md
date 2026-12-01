# Econometrics in Lean

Checked econometric theory, following Fumio Hayashi, *Econometrics* (Princeton University Press,
2000), and Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022). Each folder is an
independent Lean/Mathlib project for one chapter, with precise statements, a source map to the
book's results and pages, and reproducible proof checks. Shared probability and matrix
infrastructure that both books use lives under `Foundations/`, Hayashi under `Hayashi/`, and
Hansen under `Hansen/`. Where the books state the same result, it is proved once, in the more
general setting, and the other book's statement is a corollary that points to it.

The plan, scope and conventions are in [PROPOSAL-Econometrics.md](PROPOSAL-Econometrics.md).
Projects depend on Mathlib `v4.34.0` and, where they reuse probability or estimation results, on
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) at a
pinned revision (see [PROVENANCE.md](PROVENANCE.md)).

## Foundations

| Project | Content | Checked results | Start here |
| --- | --- | --- | --- |
| [Foundations/MatrixAlgebra](Foundations/MatrixAlgebra/README.md) | F1 Matrix algebra: Hansen App. A, Hayashi App. A | 288 theorems: Hansen's Appendix A in full (partitioned inverses, Woodbury, determinants, eigenvalues, idempotents, Rayleigh–Ky Fan–Poincaré extrema, generalised eigenvalues, Cholesky/QR, norms, matrix calculus) and Hayashi's partitioned-matrix and Kronecker formulas reconstructed from their uses; the projection and annihilator of a data matrix with trace, rank and eigenvalue facts; the Moore–Penrose and generalised inverses with quadratic-form invariance; the Loewner order with inverse and determinant monotonicity and the efficient-weight sandwich inequality; `log det` gradient and the maximum of `log det A − tr(AB)`; twelve printed errors corrected with counterexamples (cofactor transpose, `log det` derivative, generalised eigenvalues real only for `B > 0`, Jordan form, Hansen p. 236 Moore–Penrose step) | [Project overview](Foundations/MatrixAlgebra/README.md) |
| [Foundations/Inequalities](Foundations/Inequalities/README.md) | F2 Inequalities: Hansen App. B | 162 theorems: all of Hansen's (B.1)–(B.52), from Jensen, Hölder, Minkowski and matrix Cauchy–Schwarz to the tools of the asymptotic chapters: Bernstein, the Rademacher law, symmetrisation, Khintchine and maximal Khintchine, Marcinkiewicz–Zygmund, Whittle for linear and quadratic forms, Rosenthal, von Bahr–Esseen, and the Kolmogorov and Billingsley maximal inequalities; printed errors in the Bernstein, Rosenthal and Whittle proofs corrected with counterexamples; explicit constants where the book's come from limit arguments | [Project overview](Foundations/Inequalities/README.md) |
| [Foundations/SamplingDistributions](Foundations/SamplingDistributions/README.md) | F3 Sampling distributions | 240 theorems: the χ² law and its moments, Gaussian quadratic forms `Z'AZ ~ χ²(rank A)` with Cochran's independence theorem and the independence of linear and quadratic forms; Student t and F laws with their symmetries; noncentral χ² and F with stochastic monotonicity (local power increasing in λ); quantile functions, the probability integral transform and critical values; Gaussian conditioning (Hansen Thm 5.3.8, via residual independence and `condDistrib`); Φ, φ and both Mills ratios with Sampford's inequality, convexity, Birnbaum's bound and log-concavity of Φ; truncated-normal means and variances (Hayashi (8.2.3)–(8.2.5), Hansen (27.2)–(27.3)); Stein's lemma; the Wishart law with the sample-covariance theorem and Hotelling's T² at m = 1; corrections with counterexamples to Hayashi's footnote 16 (symmetry needed), Hansen's quantile definition, the Wishart definition and Hotelling's scaling | [Project overview](Foundations/SamplingDistributions/README.md) |
| [Foundations/Asymptotics](Foundations/Asymptotics/README.md) | F4 Asymptotics: Hansen Ch 6, Hayashi §2.1 and App. 2.A | 184 theorems: the shared iid `RandomSample` structure; convergence in probability, almost surely, in mean square and in distribution for vectors and matrices; laws of large numbers incl. sample second moments; the iid multivariate CLT for any finite index type; continuous mapping (also with a null discontinuity set, and for matrix inverses) and Slutsky with random matrices up to the Wald quadratic form; `o_p`/`O_p` algebra; the delta method under differentiability at the point; uniform integrability and convergence of moments; the Lindeberg–Feller CLT for triangular arrays, scalar and multivariate, with Lyapunov (Hansen Thms 6.4–6.5); the max bound Thm 6.15; the cdf characterisation of convergence in distribution; fixed-regressor asymptotics and the time-trend rates (Hayashi App. 2.A, §2.12); Hayashi Lemma 2.1 corrected (needs uniform integrability) and the vector mean value step of Lemma 2.5's proof refuted | [Project overview](Foundations/Asymptotics/README.md) |
| [Foundations/ErgodicStationary](Foundations/ErgodicStationary/README.md) | F5 Stationary and ergodic time series: Hayashi §2.2 and Ch 6, Hansen Ch 14 | 462 theorems: strict and covariance stationarity tied to the shift on path space; ergodicity (iid ⇒ ergodic, factors of ergodic processes), the ergodic theorem for vectors, matrices and sample autocovariances; martingale difference sequences and Billingsley's CLT; MA(∞) processes, absolutely summable filters, stable lag-polynomial inverses, AR(p) and ARMA(p, q) solutions (Hayashi Props 6.1–6.5); the variance of the sample mean and the long-run variance (Prop 6.8); the MA(∞) CLT (Prop 6.9) and Gordin's CLT (Prop 6.10), scalar and vector; VAR(p) stationarity; sample autocovariances with estimated residuals, truncated, Bartlett and QS kernels, Newey–West positive semidefiniteness, HAC consistency with growing bandwidth (Hansen Thm 14.34) and VARHAC; Hayashi's p. 101 ergodicity definition shown strictly stronger than ergodicity, and corrections to Hayashi pp. 368, 374, 410 and Hansen Thm 14.33 | [Project overview](Foundations/ErgodicStationary/README.md) |
| [Foundations/ExtremumEstimators](Foundations/ExtremumEstimators/README.md) | F6 Extremum estimators: Hayashi Ch 7, Hansen Ch 22 | 232 theorems: extremum, M-, ML and GMM estimators in both orientations; a measurable maximiser on compact parameter sets (Hayashi Lemma 7.1); consistency under uniform convergence (Prop 7.1, Hansen Thms 22.1, 22.3) and for concave objectives via the convexity lemma (Prop 7.2); uniform laws of large numbers for ergodic stationary and iid data; the Kullback–Leibler inequality and ML/GMM consistency (Props 7.3–7.7, Hansen Prop 13.1); the row-wise mean value expansion, asymptotic normality of M-, ML and GMM estimators (Props 7.8–7.10, Hansen Thm 22.4) and the information matrix equality; the constrained estimator and the Wald, LM and LR trinity with its χ² limit (Prop 7.11); non-vacuity instances for every result; Hayashi's footnote 7, displayed vector mean value theorem and probit bound, and Hansen's Exercises 22.2–22.4, corrected | [Project overview](Foundations/ExtremumEstimators/README.md) |

## Hayashi

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [Hayashi/FiniteSampleOLS](Hayashi/FiniteSampleOLS/README.md) | 1 Finite-Sample Properties of OLS | 238 theorems: the classical linear regression model; the algebra of least squares in general index types (normal equations, P and M, SSR, R², leverage and the leave-one-out formula (1.2.19), partitioned regression and Frisch–Waugh–Lovell, restricted least squares); Propositions 1.1–1.7 (unbiasedness, variance, Gauss–Markov, Cov(b, e) = 0, E s² = σ², exact t and F laws, OLS = ML); the Cramér–Rao bound, which the book states without proof, and b best unbiased among regular unbiased estimators; F as a monotone transform of the LR statistic; GLS and WLS; the Nerlove cost-function duality; Analytical Exercises 1–7 and the review questions; Analytical Exercise 7(b) refuted for nonlinear unbiased estimators and corrected | [Chapter overview](Hayashi/FiniteSampleOLS/README.md) |
| [Hayashi/LargeSampleTheory](Hayashi/LargeSampleTheory/README.md) | 2 Large-Sample Theory | 307 theorems (§2.1, §2.2 and App. 2.A are in F4 and F5): OLS under ergodic stationarity with m.d.s. errors (Props 2.1–2.2), robust t, Wald and nonlinear Wald with local power (Prop 2.3, (2.4.6)), consistent estimation of S for any K (Prop 2.4), conditional homoskedasticity (Prop 2.5), least-squares projection (Props 2.7–2.8), serial-correlation tests for any p with Box–Pierce and Ljung–Box limits (Prop 2.9) and with estimated residuals (Prop 2.10, App. 2.B), rational-expectations tests (§2.11), time regressions (Prop 2.11), Example 2.4, Analytical Exercises 3–10 and review questions; Analytical Exercise 10(c) refuted for n = 1 and (2.10.20)'s unstated nonsingularity condition exhibited failing; open: White's test (Prop 2.6), Exercises 10(b), 11, 12 | [Chapter overview](Hayashi/LargeSampleTheory/README.md) |
| [Hayashi/SingleEquationGMM](Hayashi/SingleEquationGMM/README.md) | 3 Single-Equation GMM | 284 theorems: endogeneity bias, measurement error and simultaneity as exact algebra; identification (rank and order conditions); linear GMM under Assumptions 3.1–3.5 with proved instances; Props 3.1–3.4 (consistency, asymptotic normality, Avar estimation, robust tests); efficient GMM (Prop 3.5) and the two-step estimator; Hansen's J test (Prop 3.6) and the C test (Prop 3.7); LR-type tests for linear restrictions (Prop 3.8); 2SLS and IV under conditional homoskedasticity (Prop 3.9), Sargan's statistic and the GMM Hausman test; weak instruments (Staiger–Stock); Analytical Exercises 1–10 and every review question with a claim; Exercise 10(e)'s ordering and RQ 3.5.7 corrected, Prop 3.9(a)'s missing nonsingularity of Σxx and Props 3.6–3.7's dimension conditions made explicit | [Chapter overview](Hayashi/SingleEquationGMM/README.md) |
| [Hayashi/MultipleEquationGMM](Hayashi/MultipleEquationGMM/README.md) | 4 Multiple-Equation GMM | 339 theorems: the multiple-equation model as one stacked linear GMM problem (Props 4.1–4.2, two-step GMM, J, C and Wald tests via Ch 3); single versus multiple-equation estimation (Prop 4.3); FIVE (Prop 4.4), 3SLS with S = Σ ⊗ E(xx′) (Prop 4.5), SUR and multivariate regression (Prop 4.6); common coefficients, random effects as GMM (Prop 4.7) and pooled OLS; the translog factor-demand system of §4.7; an iid Gaussian two-equation instance of Assumptions 4.1–4.7; Analytical Exercises 1–11 (3(b) excepted) and every review question; RQs 4.7.2 and 4.7.4 hints and the p. 300 monotonicity claim corrected | [Chapter overview](Hayashi/MultipleEquationGMM/README.md) |

## Hansen

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |

## Checking a project

From a project folder, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
python scripts/verify.py
```

`verify.py` builds the library, freshly re-elaborates every contributed theorem, and checks that
each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The same check runs
in CI for every project.

## License

Apache License 2.0; see [LICENSE](LICENSE). Nothing from either book is reproduced: statements are
the authors' results restated in Lean, cited by printed page and number.
