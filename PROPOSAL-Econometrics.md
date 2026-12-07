# Proposal: Hansen, *Econometrics*, and Hayashi, *Econometrics*, in Lean

**Sources.**

- **Hansen:** Bruce E. Hansen, *Econometrics*, Princeton University Press, 2022 (manuscript
  version, 1043 PDF pages). 29 chapters in six parts plus Appendix A (matrix algebra) and B
  (useful inequalities). The text layer is clean TeX. PDF page = printed page + 24.
- **Hayashi:** Fumio Hayashi, *Econometrics*, Princeton University Press, 2000. 10 chapters,
  printed pp. 3–669. The text layer is OCR and **drops every displayed equation**, so every
  Hayashi formula an agent relies on is read from the page image (`emet-work/page.sh hayashi
  <printed page>`). PDF page = printed page + 17. **Appendix A (partitioned matrices and Kronecker
  products) is not in our PDF** (decision 10).

Both PDFs are in `~/Dropbox/Papers_and_Textbooks/Various Textbooks/Econometrics/`. Citations give
the printed page and the book's own numbering. Nothing from either book is reproduced in the
repository.

**Character.** Unlike the macro textbooks, both books are built from numbered Theorems,
Propositions, Assumptions and Definitions, with proofs. Hansen has 486 end-of-chapter
exercises, 385 of them with analytic content. Hayashi has 71 analytical exercises plus about 250 "Review Questions" after
every section; many of these have provable claims. Empirical exercises and applications are out of
scope. The mathematics divides into two layers:

- **(a) Finite-sample and algebraic results:** projections, OLS algebra, FWL, Gauss–Markov, GLS,
  restricted LS, exact normal theory, identification, the algebra of the test statistics, lag
  polynomials, Beveridge–Nelson, the Granger representation. These are cheap.
- **(b) Asymptotic results:** consistency, asymptotic normality, test-statistic limits, HAC,
  unit-root limits, bootstrap and nonparametric rates. These need probability infrastructure that
  is partly missing.

The two books overlap heavily, roughly half of Hayashi:

| Topic | Hansen | Hayashi |
| --- | --- | --- |
| OLS, Gauss–Markov, GLS, exact t/F | Ch 2–5, 8–9 | Ch 1 |
| Large-sample OLS, ergodic theorem, MDS CLT | Ch 6–7, 14 | Ch 2 |
| IV, 2SLS, GMM, J and C tests | Ch 12–13 | Ch 3 |
| SUR, 3SLS | Ch 11–12 | Ch 4 |
| Panel data: FE, RE, Hausman, Nickell | Ch 17 | Ch 5 |
| ARMA, VAR, Wold, HAC | Ch 14–15 | Ch 6 |
| M-estimators, NLS, trinity | Ch 22–23 | Ch 7 |
| Probit/logit, Tobit, selection, LIML/FIML | Ch 11–12, 25, 27 | Ch 8 |
| Unit roots, cointegration, Johansen | Ch 16 | Ch 9–10 |

Hayashi states his large-sample theory for **ergodic stationary** data with martingale-difference
(MDS) errors. Hansen mostly works with **iid** samples and puts dependence in Ch 14–16. A shared
fact is proved once, in the more general setting, and the other book's statement is derived as a
corollary (decision 4).

**What already exists.** The pinned Mathlib has:

- conditional expectation and variance, and the law of total variance
- the iid strong law, the iid scalar CLT and Cramér–Wold
- convergence in distribution with continuous mapping and Slutsky-with-a-constant lemmas
- Lévy continuity
- real and multivariate Gaussians, with "uncorrelated Gaussian ⇒ independent"
- Gamma/Beta laws, KL divergence, sub-Gaussian tail bounds and Brownian motion
- `PosDef`, the Loewner order, the spectral theorem, Kronecker products, block inverses and LDL

`LeanEconomics/DynamicProgramming` (all of it pushed: `origin/main` = `570b1e5`, after PR #8) has:

- **`StochasticStability/LimitTheorems` (Meyn–Tweedie):**
  - Birkhoff's pointwise ergodic theorem: `ae_tendsto_birkhoffAverage_of_ergodic`
  - a martingale-difference CLT: `martingale_clt`
  - martingale functional CLTs, including Lindeberg versions: `martingale_fclt`,
    `martingale_fclt_lindeberg_one`
  - Wiener measure, and tightness and weak convergence on C[0,1]
- **`EconomicDynamics/StructuralEstimation` (Miao, Ch 12 GMM):**
  - an iid multivariate CLT: `lemma_12_1_1_iid`
  - an a.s. uniform LLN for stationary ergodic data: `gm_ulln`
  - argmin stability and GMM consistency and asymptotic normality: `gm_argmin_stable`,
    `theorem_12_1_1`, `theorem_12_1_2`
  - the efficient-weight Loewner inequality: `gm_efficiency`
  - the long-run variance and kernels: `gm_longRunVar_limit`
  - convergence in probability of matrix products and inverses
  - `ml_information_matrix_equality`
- **`EconomicDynamics/ErgodicTheory`** and **`DifferenceEquations`:** lag series and the lag
  matrix formula.
- **`LjungqvistSargent/LinearProjections`:** population linear projection theorems B.1.1–B.1.3, the
  Kalman filter and hidden Markov models.
- **`LjungqvistSargent/TimeSeries`:** spectral density, the companion matrix and VAR moments.
- **`AKMM/SovereignDefault`:** logit from Gumbel errors: `ev_logit_of_gumbel`, `ev_logit_sum`.
- **`HeerMaussner`:** Chebyshev regression and splines.

**Surveys.** On 2026-12-01 seven survey agents read every chapter; Hayashi was read from the page
images. Their notes are in `notes-Econometrics/<book>_chNN.md`, with `summary.tsv` and the check
scripts in `scratch/`. They estimate:

- **Hansen:** about 1,500 new theorems across 31 units.
- **Hayashi:** about 780 across 10 chapters.
- **Combined:** about 1,900 once the overlap is proved once.

They found **about 150 printed errors**, about 135 of them in Hansen. About 15 are claims that are
**false as stated** or whose proofs fail, each checked on the page image or with a script (§3).

**Target.** The new repository `LeanEconomics/LeanEconometrics`, cloned to
`~/Dropbox/Matlab_Codes/MyProjects/LeanEconomicsProject/LeanEconometrics` (only `LICENSE` so far).

Status: decisions settled by the user 2026-12-01 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-12-01; Projects done: F1, F2, F3, F4, F5, F6, HAY1, HAY2, HAY3, HAY4, HAY5, HAY6, HAY7, HAY8, HAY9, HAY10, HAN2, HAN3, HAN4, HAN5, HAN6, HAN7, HAN8, HAN9, HAN10, HAN11, HAN12, HAN13, HAN14, HAN15, HAN16, HAN17, HAN18, HAN19, HAN20, HAN21, HAN22, HAN23, HAN24, HAN25, HAN26, HAN27, HAN28, HAN29.

---

## 1. Layout and conventions

As for MWG, AKMM, Heer–Maußner and Ljungqvist–Sargent:

- **Projects.** One Lean 4 / Mathlib v4.34.0 project per chapter (and per foundation layer), each
  with:
  - a README library map, `docs/source-map.md`, `docs/corrections.md` and `proof-manifest.json`
  - the `scripts/verify.py` audit: build, fresh elaboration, and an axiom audit allowing only
    `propext`, `Classical.choice` and `Quot.sound`
  - one CI matrix line and a row in the root README
- **Folders, libraries and namespaces** (decision 2):

  | Layer | Folder | Library | Namespace |
  | --- | --- | --- | --- |
  | Foundations | `Foundations/<P>` | `EMF<P>` | `Econometrics.<P>` |
  | Hansen | `Hansen/<P>` | `HAN<P>` | `Hansen.<P>` |
  | Hayashi | `Hayashi/<P>` | `HAY<P>` | `Hayashi.<P>` |

- **Docstrings** cite the book, e.g. `/-- Hansen, Theorem 7.3, p. 172: ... -/` or
  `/-- Hayashi, Proposition 2.3, p. 124: ... -/`. Where a fact is proved in the other book's
  project, the citing project gets a short corollary with its own docstring. The source map then
  says "proved as Hayashi.LargeSample.prop_2_3".
- **Corrections.** Where a book is false or imprecise as printed, the corrected statement is
  proved, with a Lean counterexample to the printed one where it is false.
- **Non-vacuity.** No Prop-valued hypothesis structure without a proved concrete instance. This
  matters here because Assumptions are bundled heavily (an "iid sample with finite fourth moments
  and Q > 0" needs a Gaussian or bounded instance).
- **Depend, not copy.**
  - Within this repository: path requires.
  - On DynamicProgramming: a git require pinned at `origin/main` `570b1e5`.
  - Tooling: `newproject.sh` with a co-import test, `drop-deps.py` for unused dependencies,
    `commit-chapter.py`.
  - ONE shared Mathlib (`.lake/packages` links into
    `~/.cache/lean-builds/EconomicGrowth-SolowSwan/packages`); never `lake update` against it.
- **Branches.** Stacked branches `emet-<layer>-<name>`. Commit only after `verify.py` passes;
  the assistant never pushes. The programme runs in a worktree under `~/.cache/lean-builds/worktrees/`.

---

## 2. Projects

Counts are survey estimates of new theorems. Earlier programmes came out at 2–3× their survey
estimates (HM 2×, AKMM 3×, LS 2.2×).

### 2.1 Foundations: shared infrastructure, built first

Every survey came back with the same list of missing pieces. Building them once, before any book
chapter, avoids each chapter agent reinventing them.

| # | Project | Content | Est. | Serves |
| ---: | --- | --- | ---: | --- |
| F1 | `MatrixAlgebra` | Hansen App A and the content of Hayashi's missing App A. Wrappers over Mathlib blocks/Schur/Kronecker/vec/PosDef. NEW: the Moore–Penrose and generalised inverses, rank = trace for idempotents, the projection and annihilator API for n×k data matrices, Loewner monotonicity of the inverse and determinant at matrix level, Courant–Fischer/Ky Fan/generalised Rayleigh, Eckart–Young, and the derivative of log det | 90 | everything; reduced rank and Johansen; LIML |
| F2 | `Inequalities` | Hansen App B. Wrappers: Hölder, Minkowski, Jensen, Chebyshev, Kolmogorov. NEW: Bernstein, symmetrisation, Rademacher law, Khintchine, Marcinkiewicz–Zygmund, Whittle, Rosenthal, von Bahr–Esseen | 55 | Ch 6, 10, 19–20, 28–29 |
| F3 | `SamplingDistributions` | χ² (central and noncentral), Student t, F, quantile functions; Gaussian quadratic forms in idempotent matrices and Cochran's theorem; Gaussian conditioning; Φ and Mills-ratio bounds; truncated-normal moments; Stein's lemma; Wishart and Hotelling T² as far as Ch 11 needs; the quantile function and probability integral transform | 110 | Hansen 5, 8–9, 11, 24–25, 27–28; Hayashi 1, 3, 8 |
| F4 | `Asymptotics` | One `RandomSample` structure (an iid sequence, as in Mathlib's strong law); o_p/O_p calculus; Slutsky with random matrices; the delta method; continuous mapping at a point; the multivariate Lindeberg–Feller CLT for triangular arrays; uniform integrability and convergence of moments (Hansen Thm 6.14, which is also the fix for Hayashi Lemma 2.1); max ‖Xᵢ‖ bounds | 110 | all asymptotic chapters |
| F5 | `ErgodicStationary` | The API linking a strictly stationary ergodic ℤ- or ℕ-indexed process to the shift on path space; the ergodic theorem for functions of the process (glue onto Birkhoff); the Billingsley ergodic stationary MDS CLT (glue onto `martingale_clt`); iid ⇒ ergodic; Gordin's condition; L² covariance-stationary processes with absolutely summable filters; HAC and long-run variance consistency (glue onto `gm_longRunVar_limit`) | 90 | Hayashi 2–4, 6–7, 9–10; Hansen 14–16 |
| F6 | `ExtremumEstimators` | Random objectives; measurable argmax (measurable selection); the consistency theorem under uniform convergence; the convexity lemma (pointwise ⇒ uniform convergence for concave or convex objectives); asymptotic normality; the Wald/LM/LR trinity with o_p bookkeeping. Generalises Miao `gm_*` | 70 | Hayashi 7–8; Hansen 13, 22–27 |

About 525 in total. F1–F2 depend only on Mathlib. F3 needs F1. F4 needs F1–F2. F5 needs F4 and
DynamicProgramming. F6 needs F4–F5.

### 2.2 Hayashi (decision 3: before Hansen)

| Ch | Project | Content | Est. | Diff. | Main obstacle |
| ---: | --- | --- | ---: | --- | --- |
| 1 | `FiniteSampleOLS` | Classical regression, OLS algebra, Gauss–Markov, s², exact t/F, ML and Cramér–Rao, GLS/WLS | 95 | low–med | Cramér–Rao (score and information) |
| 2 | `LargeSampleTheory` | Modes of convergence, LLNs and CLTs, ergodic MDS, large-sample OLS, robust Wald, HAC-free tests, White, time-trend regression | 110 | med | Prop 2.9 (Hall–Heyde) in full generality; Lindeberg parts |
| 3 | `SingleEquationGMM` | IV, 2SLS, GMM consistency and efficiency, J and C tests, LR test, weak instruments | 85 | low–med | χ²(rank) law of v′Mv |
| 4 | `MultipleEquationGMM` | Systems GMM, 3SLS, SUR, random effects as GMM | 70 | low–med | Fin M × Fin n indexing; Σ⊗Iₙ ↔ Iₙ⊗Σ |
| 5 | `PanelData` | FE (= LSDV), RE, Hausman, Nickell bias, unbalanced panels; Newey's Lemma A.5 (cited) | 50 | low–med | Kronecker rank arguments |
| 6 | `SerialCorrelation` | Linear processes, ARMA, VAR, absolute summability, Wold, Gordin, HAC with growing bandwidth | 110 | med | L² stationary-process type; HAC consistency |
| 7 | `ExtremumEstimators` | ML/NLS/GMM as extremum estimators, KL inequality, consistency, asymptotic normality, trinity | 85 | med | mostly in F6 |
| 8 | `MaximumLikelihoodExamples` | Probit/logit, truncated regression, Tobit, FIML/LIML, AR ML | 70 | med | Mills ratio (F3); log det maximisation; LIML eigenproblem |
| 9 | `UnitRoots` | Beveridge–Nelson, the FCLT and Prop 9.2 functionals, DF/ADF, Phillips–Perron, KPSS | 65 | high | Prop 9.2 (cited to Stock 1994): joint convergence of partial-sum functionals |
| 10 | `Cointegration` | Granger representation, VECM, SOLS/DOLS, Johansen ML | 40 | low (high for cited asymptotics) | matrix lag series at L = 1; Smith form (Engle–Yoo, cited) |

### 2.3 Hansen

Ch 1 has no theorems; its two definitions go into F4. Ch 6 (a review chapter with no proofs or exercises) is proved in full by F4 (`theorem_6_1`–`theorem_6_15`), so it has no project of its own; its README row points to F4.

| Ch | Project | Content | Est. | Diff. | Main reuse / obstacle |
| ---: | --- | --- | ---: | --- | --- |
| 2 | `ConditionalExpectation` | CEF, LIE, best predictor, linear projection, omitted variables | 60 | low–med | Mathlib condExp; LS LinearProjections; density-free CEF wrapper m(X) |
| 3 | `LeastSquaresAlgebra` | OLS as projection under the empirical measure, FWL, leverage, leave-one-out | 80 | low | Woodbury; projection API (F1) |
| 4 | `LeastSquaresRegression` | Unbiasedness, Gauss–Markov (classical, and Hansen's version without linearity, Thms 4.4–4.5, whose proof needs a fix), HC estimators, clustering | 90 | med | conditional covariance of random matrices; Cramér–Rao |
| 5 | `NormalRegression` | Exact normal theory, MLE, information | 55 | med–high | F3 |
| 6 | `LargeSampleReview` | LLN/CLT/CMT/delta method | 40 | med | mostly F4 |
| 7 | `AsymptoticLeastSquares` | Consistency, asymptotic normality, covariance estimation; Edgeworth skipped | 55 | med | Hayashi Ch 2 corollaries |
| 8 | `RestrictedEstimation` | CLS, EMD, the Hausman equality, nonlinear restrictions | 60 | low–med | `gm_efficiency` |
| 9 | `HypothesisTesting` | Wald/F/score/LR identities, local power, Bonferroni | 55 | med | F3 noncentral laws |
| 10 | `Resampling` | Jackknife, bootstrap moments and intervals, wild bootstrap, the bootstrap CLT; Edgeworth skipped | 80 | high | the bootstrap law and convergence in probability of conditional laws (decision 6) |
| 11 | `MultivariateRegression` | SUR, reduced rank, factor models, Hotelling | 45 | med | F1 Ky Fan; F3 Wishart |
| 12 | `InstrumentalVariables` | 2SLS, LIML, k-class, LATE, weak and many instruments, generated regressors | 95 | med | Hayashi Ch 3–4, 8; Kinal (decision 6) |
| 13 | `GMM` | Linear and nonlinear GMM, efficiency, J/distance/C tests | 60 | med | Hayashi Ch 3, 7; F6 |
| 14 | `TimeSeries` | Stationarity, ergodicity, MDS CLT, mixing, ARMA, AR estimation, HAC | 110 | high | F5; α-mixing covariance inequalities and mixing CLT |
| 15 | `MultivariateTimeSeries` | VAR, IRFs, Granger causality, SVAR identification | 55 | med | LS TimeSeries; companion roots |
| 16 | `NonStationaryTimeSeries` | FCLT, Dickey–Fuller, KPSS, cointegration, Johansen | 70 | very high | Hayashi Ch 9–10; vector Brownian motion |
| 17 | `PanelData` | FE/RE/Hausman, dynamic panels, Arellano–Bond | 40 | low–med | Hayashi Ch 5 |
| 18 | `DifferenceInDifferences` | Potential outcomes, DiD identification, Moulton | 8 | low | conditional independence |
| 19 | `NonparametricRegression` | Kernel regression bias and variance, local linear, CLT | 35 | high | Lindeberg (F4); bandwidth-indexed o_p |
| 20 | `SeriesRegression` | Approximation rates, series asymptotics, NPIV | 35 | high | Jackson's theorem; matrix concentration (F2) |
| 21 | `RegressionDiscontinuity` | Sharp and fuzzy RD identification and estimation | 13 | low (high for the asymptotics) | Ch 19 |
| 22 | `MEstimators` | Consistency, asymptotic normality, ULLN | 18 | med–high | F6; Thms 22.5–22.6 empirical processes (decision 6) |
| 23 | `NonlinearLeastSquares` | NLS, Box–Cox, threshold models | 20 | med | F6 |
| 24 | `QuantileRegression` | Quantiles, check function, asymptotics via the convexity lemma | 30 | med–high | F3 quantile function; F6 convexity lemma |
| 25 | `BinaryChoice` | Probit/logit, MLE, marginal effects, IV probit | 30 | low–med | Mathlib sigmoid; F3 Mills |
| 26 | `MultipleChoice` | Multinomial/conditional/nested logit, GEV, BLP, count data | 30 | med | AKMM `ev_logit_*`; GEV joint law on ℝᴶ |
| 27 | `CensoringSelection` | Tobit, Heckman, truncation, CLAD (identification) | 25 | med | F3 truncated normal |
| 28 | `ModelSelection` | AIC/BIC, Mallows, CV, James–Stein, FIC, averaging | 55 | med | F3 noncentral χ², Stein's lemma |
| 29 | `MachineLearning` | Ridge, Lasso oracle inequality, double selection, DML | 40 | med | ℓ1 subgradient/KKT; sub-Gaussian unions |

### 2.4 Size

| Layer | Survey estimate | Expected (×2–2.5) |
| --- | ---: | ---: |
| Foundations | ≈525 | ≈1,100–1,300 |
| Hayashi | ≈780 | ≈1,500–1,900 |
| Hansen | ≈1,500, less ≈350 already in Hayashi/Foundations → ≈1,150 | ≈2,300–2,900 |
| **Total** | **≈2,450** | **≈5,000–6,000** |

That is about the size of Ljungqvist–Sargent: 45 projects (6 + 10 + 28 + 1 for Hansen Ch 1 folded
into F4).

---

## 3. What the surveys found

**False as stated, or the proof fails** (the full list is in each survey's §6; there are many
more misprints):

| Book | Item | Problem | Check |
| --- | --- | --- | --- |
| Hayashi | Lemma 2.1, p. 91 | False without uniform integrability: zₙ = n w.p. 1/n | counterexample |
| Hansen | Thm 4.4–4.5 proof, p. 132 | Bound \|ψ_c(y)\| ≤ 2c fails for n > k (y truncated only along X′Σ⁻¹y) | counterexample |
| Hansen | Thm 11.12 (Hotelling T²) | Scaling printed m/((n−m)(n−1)); correct m(n−1)/(n−m) | hand + Monte Carlo |
| Hansen | Thm 13.5 | "> if W ≠ Ω⁻¹" false (W = cΩ⁻¹; the just-identified case) | algebra |
| Hansen | (17.86) Nickell bias | Contradicts (17.85) at T = 3; T = 30/60 values wrong | exact computation |
| Hansen | Ex 17.3 | var Ẋᵢₜ ≤ var Xᵢₜ false for one t (holds summed) | counterexample |
| Hansen | Thm 29.2 (ridge beats OLS) | False under heteroskedasticity (holds homoskedastic, Theobald 1974) | numpy: eigenvalue −0.158 (re-run) |
| Hansen | Thm 24.1–24.2 | Unique minimiser does not follow when the cdf is flat at the quantile; derivative sign wrong in the proof | algebra |
| Hansen | p. 236 Hausman step | (VR(R′VR)⁻¹R′V)⁻ = R(R′VR)⁻¹R′ false for Moore–Penrose (H still right) | algebra |
| Hansen | Thm 7.15 | Cramér condition E exp(t·) ≤ B < 1 false for t ≥ 0 | algebra |
| Hansen | App A: (A.5)–(A.6), generalised eigenvalues, Jordan form, cofactor formula | Need symmetry / B definite; one Jordan block per eigenvalue wrong; C should be C′ | counterexamples |
| Hansen | Thm 18.1 | Proof needs E[ε∣X] = 0, not E[Xε] = 0 (medium confidence) | — |
| Hansen | §10: percentile-t | "Not translation preserving" contradicts Ex 10.13 | algebra |
| Hansen | p. 169 example | Prefactor 9/16 should be 16/9 (result 2/3, confirmed by (8.32)) | algebra |
| Hansen | p. 121 R̄² | Degrees of freedom swapped (as printed R̄² > R²) | algebra |

Hayashi is clean: about 11 misprints, mostly minor, e.g. C′C = V (should be V⁻¹) on p. 417, and
Sargan–Bhargava as 1/DW (should be 1/(T·DW)). Hansen has about 135: many index, notation and
cross-reference slips, a dozen formula errors (Box–Cox derivative, Ω̂/h, HC2/HC3 weights, the
Bernstein and Rosenthal proof exponents, BLP outside good, DML 1/K, …) and the items above.

**Cited, not proved, in the books** (decision 6): Kinal's moment-existence theorem (Hansen 12.7);
Orme's Tobit uniqueness (Hayashi Ch 8); Stock's (1994) functional convergence (Hayashi Prop 9.2);
Engle–Yoo/Smith form (Hayashi Ch 10); Newey's Lemma A.5 (Hayashi App 5.A); White's test (Hayashi
Prop 2.6); stochastic equicontinuity (Hansen 22.5–22.6, *Probability and Statistics* Thm 18.5);
Edgeworth expansions (Hansen 7.15, 10.15, 10.17); empirical-process results (threshold regression,
CLAD, censored quantile regression); Kannai-type bootstrap uniformity.

---

## 4. Decisions (settled by the user, 2026-12-01, as proposed)

1. **Repository and structure:** this repository, three top-level folders `Foundations/`,
   `Hayashi/`, `Hansen/`, one Lake project per chapter. *Proposed: yes.* The alternative (one
   project per book) builds slower and breaks the per-chapter verify/CI pattern.
2. **Names:** `Foundations/<P>`, `EMF<P>`, `Econometrics.<P>`; `Hayashi/<P>`, `HAY<P>`, `Hayashi.<P>`;
   `Hansen/<P>`, `HAN<P>`, `Hansen.<P>`, with project names as in §2. *Proposed: yes.*
3. **Order:** F1 → F6, then Hayashi Ch 1 → 10, then Hansen Ch 2 → 29 in book order, **one
   chapter at a time**. Hayashi first because his ergodic-MDS setting is the general one; Hansen's
   iid statements then become corollaries. *Proposed: yes.* The alternative is Hansen first
   (broader, gentler), proving the general versions in Hansen's Ch 14 and back-deriving.
4. **Overlap:** prove each shared fact once, in the earlier project and in the more general setting.
   The later book gets a corollary with its own docstring and source-map entry pointing to the
   proof. *Proposed: yes.*
5. **Foundations first, as separate projects** (§2.1), not grown inside the first chapter that
   needs them. *Proposed: yes.* F1–F6 are the reason the estimate is manageable at all.
6. **Hard and cited material** (proposed):
   - **IN:**
     - the multivariate Lindeberg–Feller CLT
     - the ergodic stationary MDS CLT and Gordin
     - HAC consistency
     - the convexity lemma
     - measurable argmax
     - the bootstrap CLT for the mean and for OLS (finite-dimensional, conditional Lindeberg)
     - Hayashi Prop 9.2 and the DF/ADF/PP/KPSS limits. Meyn–Tweedie's martingale FCLT exists, so
       the FCLT is proved, not assumed.
     - Johansen's ML algebra and the reduced-rank regression
     - Newey's Lemma A.5
     - α-mixing covariance inequalities and the mixing CLT (Hansen 14.13, 14.15)
     - Jackson's theorem (for Ch 20)
     - Wishart/Hotelling only as far as Thm 11.12 needs
   - **DEFERRED, listed in corrections/source-map with a reason:**
     - Edgeworth expansions (Hansen 7.15, 10.15, 10.17)
     - empirical-process results: stochastic equicontinuity in Thms 22.5–22.6, threshold
       regression, CLAD, censored quantile regression
     - Kinal's theorem (Hansen 12.7)
     - Orme's uniqueness
     - the Engle–Yoo Smith form
     - many-instrument asymptotics (Hansen 12.19)
     - high-dimensional Lasso IV/DML asymptotics. The Lasso oracle inequality is IN.
     - White's test in Hall–Heyde generality

   The non-vacuity rule applies throughout: no deferred result is taken as a hypothesis structure
   without an instance.
7. **Exercises:** all Hansen exercises with analytic content (385 of 486), all Hayashi
   analytical exercises, and the Review Questions with provable claims, in each project's
   `Exercises.lean` (`exercise_N_k_*`, `review_N_k_*`). Empirical parts are out. *Proposed: yes.*
8. **Errors:** recorded in `docs/corrections.md`; corrected statement proved, counterexample in
   Lean where the printed claim is false. Nothing is sent to the authors by the assistant. Numeric
   misprints in empirical tables are recorded but not formalised. *Proposed: yes.*
9. **Dependencies:** a git require on `LeanEconomics/DynamicProgramming` pinned at `origin/main`
   `570b1e5`, which contains every module listed above. ONE shared Mathlib (v4.34.0), as everywhere
   else. *Proposed: yes.*
10. **Hayashi Appendix A** is missing from the PDF. *Proposed:* F1 covers its content from Hansen
    App A and Mathlib, and Hayashi citations of (A.6)–(A.15) are matched by statement, not page.
    Alternative: you install `djvulibre-bin` (needs sudo) so the `.djvu` copy can be rendered.
11. **Hansen edition:** the PDF is the 2022 manuscript (1043 pp.). Citations give its printed
    pages, which may differ from the published book. *Proposed: cite as "Hansen (2022)" with these
    pages.*
12. **Branch and push:** stacked branches on `main` of LeanEconometrics in a worktree; you push.
    *Proposed: yes.*

---

## 5. Plan

**Phase 0.**

1. Create a worktree of LeanEconometrics on branch `emet-scaffold`.
2. Add a root README (with Foundations, Hayashi and Hansen sections), this proposal, `.gitignore`
   (`**/.lake`), the CI workflow and the AGENTS/PROVENANCE files, as in the DynamicProgramming
   pattern.
3. Port the LS tooling to `~/.cache/lean-builds/emet-work`:
   - `newproject.sh <layer> <P>`
   - `setup-fn.sh`, `mktask.sh`, `check.sh`, `finish.sh`, `drop-deps.py`, `commit-chapter.py`
   - a common brief stressing that Hayashi formulas come from page images
4. Run a stub co-import test (Mathlib + the DynamicProgramming git require at 570b1e5 +
   `LimitTheorems` + `StructuralEstimation`).

**Phase 0 done (2026-12-01).** Branch `emet-scaffold`. Locally, every DynamicProgramming git
require (direct or inherited through a path require) resolves to ONE shared checkout at the pin,
`~/.cache/lean-builds/emet-deps/DynamicProgramming`, linked from each project's `.lake/packages`,
with its builds seeded from the existing DynamicProgramming build directories. A stub test (stub A:
`LimitTheorems` + `StructuralEstimation`; stub B: stub A by path + `LSLinearProjections`) built and
passed `verify.py` with no Mathlib or DynamicProgramming module rebuilt; the stubs were deleted.

**Then, one project at a time:**

1. Declare the dependencies and run the co-import test.
2. Run a chapter agent: one pass, or two or three passes for the large chapters (F3, F4, F5,
   Hayashi 2 and 6, Hansen 4, 10, 12, 14).
3. Run `verify.py`.
4. Drop unused dependencies and re-verify.
5. Commit on a stacked branch, with the README row, CI line and proposal status updated.

One Lean process at a time; ONE shared Mathlib. At the end, a sequential rebuild of all projects.
