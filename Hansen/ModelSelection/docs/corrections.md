# Corrections and departures: Hansen Chapter 28

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 28, Model Selection, Stein
Shrinkage, and Model Averaging, pp. 870–921. Each item gives what the book says, what is true,
and the Lean names (relative to `Hansen.ModelSelection`). The items were checked against the text
and the page images (pp. 876, 888, 890, 900, 905, 908, 910, 913, 915, 916, 918, 919, 920);
items 9, 17 and the second slip of item 10 were not in the survey.

## Printed errors

1. **p. 876, Theorem 28.4: "`E[AIC] = T + O(n^{1/2})`".** The proof sketch (pp. 914–915)
   produces a remainder `O(n^{−1/2})`; a bias of order `n^{1/2}` would swamp the `2K` penalty
   and not make AIC approximately unbiased. Corrected rate: `theorem_28_4`; the printed bound is
   satisfied by the divergent bias `√n`: `theorem_28_4_printed_rate_uninformative`.
2. **p. 915, proof of Theorem 28.4: cross term `+2E[n(θ̃ − θ)'H(θ̂ − θ)]`.** Expanding
   `(θ̃ − θ̂)'H(θ̃ − θ̂)` gives `−2` (harmless, the term has mean zero): `klic_cross_term`;
   the printed identity fails for `K = 1`, `H = 1`, `a = b = 1` (`0 ≠ 4`):
   `klic_cross_term_printed_false`.
3. **p. 888, FIC with two models: "selects the restricted model if `(μ̃ − μ̂)² + 2V̂_μ̃ < 0`
   which is the same as `(μ̃ − μ̂)²/V̂_μ̃ < 2`".** The first inequality can never hold. Comparing
   FIC* of the restricted model, `n(μ̃ − μ̂)² + 2nV̂_μ̃`, with that of the unrestricted model,
   `2nV̂_μ̂`, the rule is `(μ̃ − μ̂)² + 2V̂_μ̃ < 2V̂_μ̂`, i.e. `(μ̃ − μ̂)²/(V̂_μ̂ − V̂_μ̃) < 2` — a
   squared t-ratio with the variance of the difference (`V̂_μ̂ − V̂_μ̃ ≥ 0`), not the restricted
   variance. `fic_two_model_rule`, `fic_var_diff`, `fic_var_diff_nonneg`;
   `fic_printed_rule_impossible`; the printed ratio rule differs from FIC:
   `fic_printed_ratio_false` (`μ̃ − μ̂ = 1`, `V̂_μ̃ = 1`, `V̂_μ̂ = 6/5`).
4. **p. 890: "AIC selection can be implemented by setting the significance level equal to
   `p = 0.32`" (`stepwise, pr(.32)`, `pe(.32)`).** AIC adds one coefficient iff `|t| > √2`
   (`crit_aic_t`), i.e. at level `2(1 − Φ(√2)) = 0.157`; `0.32` is the level of `|t| > 1`.
   Proved: `0.14 < 2(1 − Φ(√2)) < 0.21` (`crit_aic_pvalue_bounds`, from F3's Mills-ratio
   bounds) and so `≠ 0.32` (`crit_aic_pvalue_ne_printed`). The Stata options should read
   `pr(.157)`, `pe(.157)`.
5. **p. 905, Definition 28.4: "`wᵢ ≥ 1`".** Read `wᵢ ≥ 0`: `probSimplex`. As printed the set is
   empty for `M ≥ 2`: `avg_printed_simplex_empty`.
6. **p. 916, proof of Theorem 28.6: "for any `α > 0`, `n^{−1+α}LR → ∞` … the assumptions
   imply `n^{−1+α}(c(n, K₁) − c(n, K₂)) → 0`".** The second claim does not follow from
   `c(n, K) = o(n)`: with `c(n, K) = Kn/log n` and `α = 1` the sequence is `−n/log n`
   (`theorem_28_6_proof_step_false`). The argument works with `α = 0`: `n⁻¹LR →p` a positive
   constant and `n⁻¹(c(n, K₂) − c(n, K₁)) → 0` (`ic_beaten_false`, `theorem_28_6`).
7. **p. 916, proof of Theorem 28.7: "`B = limsup(c(n, K₁) − c(n, K₂))`".** The step
   `P[LR > c(n, K₂) − c(n, K₁)] ≥ P[LR > B]` needs `B ≥ c(n, K₂) − c(n, K₁)` eventually, i.e.
   `B = limsup(c(n, K₂) − c(n, K₁))`: `theorem_28_7`. With the printed `B` (AIC: `B = −2r`) the
   step fails: `theorem_28_7_proof_printed_false`.
8. **p. 919, proof of Theorem 28.17: "`eˣ − e⁻ˣ = √π x Σ (x²/2)ⁱ/(i!Γ(i + 3/2))`".** By
   Legendre's duplication formula the coefficient is `(x²/4)ⁱ` (`nc_legendre`,
   `theorem_28_17_series`); the printed series equals `√2 sinh(√2x)`, strictly larger than
   `2 sinh x` for `x > 0` (`theorem_28_17_series_printed_false`; at `x = 1.3`, `4.3331` against
   `3.3968`: `theorem_28_17_series_printed_false_at`). The subsequent display is consistent
   with the corrected series. Also "using (28.41)" (p. 919) should cite (28.40).
9. **p. 920, Exercise 28.4 (and p. 890): "the regressor in the inactive set with the greatest
   absolute correlation with the residual" maximises the decrease in SSE.** Adding `x` to an
   active set with annihilator `M` lowers the SSE by `(x'ê)²/(x'Mx) = ‖ê‖²cos²(Mx, ê)`
   (`exercise_28_4`, `exercise_28_4_cos`), so the rule is right for the residualised regressor
   `Mx` (partial correlation) and for the raw regressor only when `x'Mx = x'x` (e.g. at the first
   step); it fails in general (`exercise_28_4_printed_false`: active set `e₁` in `ℝ³`,
   `ê = (0, 1, 1)`, `x_a = (0, 1, 0)` has correlation `0.707` and lowers SSE by `1`,
   `x_b = (2, 1, 1)` has correlation `0.577` and lowers SSE by `2`). Not in the survey.
10. **p. 910, Mallows averaging with two nested models.** The final display ends in `+ 2σ̃²`; it
    should be `+ 2σ̃²K₂` (`avg_mma_two`; the printed expression fails at `w = 0`:
    `avg_mma_two_printed_false`). The middle display also multiplies by the vector `(1 − w, w)'`
    instead of `(w, 1 − w)'` (a slip; not formalised separately). The minimiser on p. 911 is
    unaffected (`avg_mma_two_min`).
11. **p. 887: "for `K ≥ K₀`, `Rₙ(K) = Rₙ(K₀)` does not change with `n`".** When the model is
    correctly specified at `K₀`, `M_Km = 0` and `Rₙ(K) = σ²K` (bounded in `n`, which is the point
    being made), not `Rₙ(K₀)`: `mallows_Rn_correct`, `mallows_Rn_printed_false`.
12. **p. 916, proof of Theorem 28.9: "`M_K = I_K − P_K`".** `P_K` is `n × n`; read
    `M_K = I_n − P_K` (F1 `annMat`, `mallows_Rn`).
13. **p. 918: "`f_r(x) = …` is the `χ²_K` density function".** Read `χ²_r` (`chiDens`).
14. **p. 908: AIC weights "`exp(−ΔAICₘ AICₘ/2)`".** A stray `AICₘ`; the weights are
    `exp(−ΔAICₘ/2)/Σⱼ exp(−ΔAICⱼ/2)` (`icWeight`, `avg_icWeight_shift`).
15. **p. 913, proof of Theorem 28.1: "`… + log det(n⁻¹X'X) + log C`".** Taking `−2 log` of the
    marginal likelihood the prior constant enters as `−2 log C`: `theorem_28_1_normal`.
16. **p. 918, Theorem 28.17: "for any function `h(u)`".** The expectations must exist (e.g.
    bounded measurable `h`, which is the case used, `h = 1{u ≤ c}`). Proved for bounded measurable
    `h` (`eq_28_38`, `eq_28_39`, `eq_28_40`) and, in the sign form, for measurable `h ≥ 0` with
    `Xⱼh(X'X)` integrable (`bock_sign`).
17. **p. 900, Theorem 28.14: "`wmse[θ̃⁺] < wmse[θ̃]`".** No `θ̃` is defined in §28.23; the
    surrounding text ("achieves uniformly smaller MSE") and Exercise 28.8 compare with `θ̂`. Both
    readings hold: `wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` with `θ̃` the unadjusted rule
    `θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)` (`theorem_28_14`). Not in the survey.

## Departures

D1. **Conditioning and known variance (Theorems 28.2–28.3, 28.5, §28.13).** As in Hansen Ch 4,
statements conditional on `X` are proved for a fixed regressor matrix and an error vector with
`E e = 0`, `var e = σ²Iₙ` (Hayashi's `ErrorMoments n P e σ2 1`); the independent copy `Ỹ` of
(28.10) is a second error vector on its own probability space and `T` is the iterated integral
(`klicT`), which is the expectation under the product (independent) law. No normality is
assumed, as Hansen notes.

D2. **Theorem 28.4.** The book gives "a sketch … not a full proof" and leaves the
uniform-integrability conditions unidentified. `theorem_28_4` takes the expansion (28.34) with
its remainder, the zero mean of the cross term and the rates `E[Wald] = K + O(n^{−1/2})` as
hypotheses and proves the conclusion with the corrected rate; the regularity conditions that
would deliver these (F6 asymptotic normality, F4 uniform integrability) are not assembled.

D3. **Theorems 28.6–28.8.** "Standard regularity conditions for maximum likelihood" are replaced
by the facts the proofs use: for a false model and a true one, `n⁻¹LR →p g > 0`; for nested true
models `LR →d χ²_r` (Theorem 28.7) or `LR = O_p(1)` (Theorem 28.8). Selection is any minimiser of
`IC` over a finite set of models. Model selection consistency is proved as `P[M̂ₙ ∉ T] → 0` and
Definition 28.1 follows when the events are measurable. Definition 28.2's `liminf P > 0` is
stated as "eventually at least `δ > 0`" (equivalent). Theorem 28.7 is proved for the comparison
of the two nested models, as in Hansen's proof. Instances: `theorem_28_6_instance`,
`theorem_28_7_instance`, `theorem_28_8_instance`.

D4. **Theorem 28.9** (`theorem_28_9`, with (28.36) `eq_28_36`) is proved conditional on the
regressors, as Hansen's proof is: along the sample-size index the errors are independent with
mean zero, `E[eᵢeⱼ] = σ²δᵢⱼ` (Assumption 28.1.2–28.1.3) and `E|eᵢ|^{4r} ≤ B`, `r > 1`
(28.1.4); `σ²` is known (as in the book). The candidate models form a finite set `Sₙ` of
dimensions `K ≥ 1`, model `K` being any symmetric idempotent `P_K` with `tr P_K = K` —
nesting (28.1.6) is not used. Assumption 28.1.5 enters as `Rₙ(Kₙ^{opt}) → ∞`. Hansen's choice of
a sequence `Bₙ` is replaced by a fixed cutoff `M` with a small tail of `ΣK^{−r}`
(`li_sum_tendsto`); the bounds use F2's Whittle inequalities with exponent `2r`, where
`E|eᵢ|^{2r} ≤ 1 + B` is derived from the `4r` moment. Instance: `theorem_28_9_instance`.

D5. **Theorem 28.11, part 1** is proved as an equivalence (`iff`).

D6. **Theorem 28.12.** The book states `θ̂ ~ N(θ, V)`. The proof standardises: for any `C` with
`C'C = V⁻¹` such that `Cθ̂ ~ N(Cθ, I_K)` (for `θ̂ ~ N(θ, V)` take `C = V^{−1/2}`), the WMSE with
`W = V⁻¹` is the standardised risk; the standardised law is the product of `N(θₖ, 1)`
coordinates, the form of F3's Stein lemma. `theorem_28_12_instance` discharges the hypotheses
(`V = C = I`).

D7. **Group James–Stein (§28.24).** `js_group` proves dominance for the unadjusted blockwise
Stein rule and `theorem_28_15` for the positive-part blocks of Theorem 28.15, both for
standardised blocks `X_g ~ N(θ_g, I)` (the WMSE with `W = diag(V_g⁻¹)` is the sum of the blocks'
whitened risks; no independence across blocks is needed).

D8. **§28.10.** Hansen's first-order approximations ("`≃`") are proved as exact two-sided
inequalities and exact gap formulas.

D9. **Exercise 28.3.** "Dropping regressor `j`" is least squares under the restriction
`βⱼ = 0` (Hayashi `rlsCoef`, which minimises SSR on the restriction set, `rls_min`).

D10. **(28.37), Theorems 28.16–28.17.** (28.37) is formalised as a convergent series of the
`χ²` density formula (`ncDens`), and it is the density of the noncentral law `ncChiSq` of F3 on
`(0, ∞)` (`eq_28_37`; F3 proves `χ²_K(λ)` is the Poisson mixture by moment generating
functions, `ncm_eq_mix`, `ncm_density`). Bock's identity (28.38) is proved by comparing moment
generating functions of the measures `B ↦ E[Xⱼ±1{X'X ∈ B}]` (`bock_measure`) rather than by
Hansen's change of variables (28.41) and the conditioning on `J`; (28.39) uses Theorem 28.16 at
the level of laws (F3 `ncm_withDensity_id`).

D11. **Theorem 28.1** is proved in the case Hansen proves it, the normal linear regression with
known `σ²` and a flat prior `π(β) = C` (an improper "diffuse" prior), as an exact identity
(`theorem_28_1_normal`); the `O(1)` remainder converges when `det(n⁻¹X'X)` has a positive limit
(`theorem_28_1_normal_bounded`). The general statement under "standard regularity conditions" is
not formalised.

D12. **Theorems 28.13–28.14.** Proved for every `c > 0` (Theorem 28.13) and for Hansen's
`c = q − 2` (Theorem 28.14), with known `V` as in Theorem 28.12 (whitening by any `C` with
`C'C = V⁻¹` and `Cθ̂ ~ N(Cθ, I)`). The book refers to *Probability and Statistics for
Economists*, Theorem 15.6, for the proof of 28.13; the proof here uses the sign argument
`θⱼE[Xⱼψ(X'X)] ≥ 0` for `ψ ≥ 0` from Bock's identity (`bock_sign`), with no monotonicity of `ψ`.
Theorem 28.14 is reduced to `q` dimensions by the eigenvectors of `P = B(B'B)⁻¹B'`, `B = CVR`
(`sr_whiten`, `sr_core`).
