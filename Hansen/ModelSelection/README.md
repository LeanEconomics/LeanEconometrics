# Hansen Chapter 28: Model Selection, Stein Shrinkage, and Model Averaging, in Lean

This is the `Hansen/ModelSelection` proof project in LeanEconometrics. It covers Chapter 28 of
Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the manuscript's
printed pages (870–921). Run the commands below from this directory.

The chapter compares estimators by weighted mean squared error, derives the BIC, AIC, Mallows,
cross-validation and focused criteria, studies consistent and optimal selection, proves the
James–Stein phenomenon and builds model-averaging weights. The exact AIC and Mallows results
use Hayashi's Chapter 1 moment algebra, cross-validation Hansen's Chapters 3–4 leave-one-out
results, the James–Stein theorem Foundations F3's Stein lemma and noncentral chi-square law, the
consistency theorems F4's convergence notions, Li's optimality theorem F2's Whittle
inequalities, and the smoothed weights Hansen Chapter 26's logit
probabilities. Seventeen printed errors and imprecisions are corrected, with Lean counterexamples
to the FIC two-model rule, the AIC stepwise significance level, Definition 28.4, steps in the
proofs of Theorems 28.4, 28.6, 28.7 and 28.17, the forward-stepwise rule of Exercise 28.4 and the
two-model Mallows criterion; see [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The library contains **213 theorems**.

* **Schwarz's theorem** (§28.3): Theorem 28.1 for the normal regression with known `σ²` and a
  flat prior, exactly (`theorem_28_1_normal`), via the Gaussian integral on `ℝ^K`
  (`schwarz_gauss_integral`).
* **Criteria** (§§28.2–28.4, 28.10–28.11, 28.15): (28.3)–(28.7) (`bicReg`, `aicReg`, `bicLik`,
  `aicLik`), Bayes selection (`crit_bayes_select`), `2 < log n ↔ n ≥ 8`
  (`crit_two_lt_log_iff`), the LR, `F` and `t` forms of AIC/BIC (`crit_aic_lr`, `crit_aic_t`,
  `crit_bic_lr`), the AIC significance level `0.157` (`crit_aic_pvalue_bounds`), `2^K` subsets,
  Shibata/FPE/GCV (`crit_shibata_fpe_gcv`, `crit_log_shibata`).
* **WMSE and linear shrinkage** (§§28.2, 28.19): (28.1)–(28.2) (`eq_28_1`, `eq_28_2`),
  `E[λ̂] = λ + K` (`wmse_lamHat_mean`), (28.21)–(28.23), Theorem 28.11 (`theorem_28_11`).
* **KLIC and AIC** (§§28.4–28.5): KLIC ≥ 0 (`klic_nonneg`), Theorems 28.2–28.3 (`eq_28_12`,
  `eq_28_13`, `theorem_28_3`), Theorem 28.4 with the corrected remainder (`theorem_28_4`).
* **Mallows and Li** (§§28.6, 28.13): Theorem 28.5 (`theorem_28_5`), `MSFE − MSFE₀ = R`
  (`mallows_msfe`), (28.15), `Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`), and Li's Theorem 28.9
  in full: (28.36) from Whittle's inequalities (F2) and Boole's inequality (`eq_28_36`) and
  asymptotic optimality (`theorem_28_9`, with an instance).
* **Cross-validation** (§§28.7–28.10): hold-out (`cv_holdout_unbiased`), CV closed form and
  unbiasedness (`cv_closed_form`, `cv_unbiased`), K-fold (`cv_kfold_singletons`).
* **Consistent selection** (§28.12): Definitions 28.1–28.3, Theorems 28.6–28.8 (`theorem_28_6`,
  `theorem_28_7`, `theorem_28_8`) with instances.
* **FIC** (§28.14): `fic_ls`, `fic_var_diff_nonneg`, (28.19)–(28.20), the corrected two-model
  rule (`fic_two_model_rule`).
* **James–Stein** (§§28.20, 28.24): the law of `X'X` (`js_map_S`), `E[χ²_K(λ)⁻¹] ≤ 1/(K − 2)`
  (`js_nc_inv`), Stein's identity for `x/‖x‖²` (`js_stein`), the risk (`js_risk`), Theorem 28.12
  (`theorem_28_12_std`, `theorem_28_12`), group shrinkage (`js_group`).
* **Noncentral density series** (§28.32): (28.37) (`ncDens`), Theorem 28.16 (`theorem_28_16`),
  the corrected series in the proof of Theorem 28.17 (`theorem_28_17_series`).
* **Bock's identities and selection MSE** (§§28.16, 28.32): (28.37) is the density of F3's
  `χ²_K(λ)` (`eq_28_37`), (28.38)–(28.40) (`eq_28_38`, `eq_28_39`, `eq_28_40`), the sign form
  `θⱼE[Xⱼψ(X'X)] ≥ 0` (`bock_sign`), Theorem 28.10 (`theorem_28_10`).
* **Positive part** (§§28.22, 28.24): Theorem 28.13 (`pp_std`, `theorem_28_13`) and the
  positive-part group estimator of Theorem 28.15 (`theorem_28_15`).
* **Shrinkage towards restrictions** (§28.23): the law of the projected subvector (`sr_core`),
  Theorem 28.14 (`theorem_28_14`, `sr_theorem_28_14_std`) and Exercise 28.8 (`exercise_28_8`).
* **Model averaging** (§§28.26–28.30): Definition 28.4 (`probSimplex`), (28.29), SBIC/SAIC
  weights (`avg_icWeight_mem`, `avg_icWeight_shift`, `avg_icWeight_small`), the Mallows
  quadratic and two-model Stein form (`avg_mma_quad`, `avg_mma_two_min`), JMA (`avg_jma`),
  Granger–Ramanathan (`avg_gr_exists`).
* **Exercises**: 28.1–28.4, 28.6–28.11 (`exercise_28_1` … `exercise_28_11`; 28.8 in
  `Restrictions`); 28.5 is interpretive, 28.12 empirical.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Criteria` | 20 | (28.3)–(28.7), Bayes selection, `log n > 2`, LR forms, AIC level, subsets, §28.10 |
| `Schwarz` | 3 | Gaussian integral on `ℝ^K`, Theorem 28.1 (normal regression) |
| `WMSE` | 18 | (28.1)–(28.2), `E[λ̂]`, (28.21)–(28.25), Theorem 28.11 |
| `KLIC` | 12 | KLIC ≥ 0, Theorems 28.2–28.4 |
| `Mallows` | 11 | Theorem 28.5, (28.15), `MSFE − MSFE₀ = R`, the last step of Theorem 28.9 |
| `CrossValidation` | 8 | hold-out, CV closed form and unbiasedness, K-fold, CV vs Shibata |
| `Consistency` | 12 | Definitions 28.1–28.3, Theorems 28.6–28.8, instances |
| `FIC` | 9 | FIC, least-squares FIC, FIC*, corrected two-model rule |
| `JamesStein` | 26 | law of `X'X`, inverse moments, Stein identity, Theorem 28.12, group rule |
| `MallowsOptimality` | 12 | Whittle bounds per model, (28.36), Theorem 28.9, instance |
| `NoncentralDensity` | 10 | (28.37), Theorem 28.16, series of Theorem 28.17 |
| `Averaging` | 20 | Definition 28.4, (28.29), SBIC/SAIC, Mallows and jackknife averaging |
| `Exercises` | 14 | Exercises 28.1–28.4, 28.6, 28.7, 28.9–28.11 |
| `Bock` | 18 | (28.37) as the density of `χ²_K(λ)`, Bock's identities (28.38)–(28.40), sign lemma, Theorem 28.10 |
| `PositivePart` | 9 | positive-part Stein rule, Theorems 28.13 and 28.15 (positive part) |
| `Restrictions` | 11 | rotation and marginals of `N(μ, I)`, projected subvector, Theorem 28.14, Exercise 28.8 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`verify.py` builds the library, elaborates all sources afresh and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
