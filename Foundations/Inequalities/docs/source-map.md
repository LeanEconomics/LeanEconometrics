# Source map: F2 Inequalities

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Appendix B,
Useful Inequalities, pp. 979–998, with its proofs in §B.5. Lean names are relative to
`Econometrics.Inequalities`; modules are in `EMFInequalities/`. Departures and printed errors are
in [corrections](corrections.md). Dependency: F1 `EMFMatrixAlgebra` (`vnorm`, `fnorm`, `snorm`,
the spectral decomposition, Rayleigh bounds, (A.18)–(A.19), `IsGenInverse`, `pinv`). Appendix B
has no exercises. Hayashi's uses of these inequalities (Ch. 2, 6) are covered by the same results.

## §B.1 Inequalities for real numbers (pp. 979–980; proofs p. 985) — `RealNumbers`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.1) | `\|∑ xⱼ\| ≤ ∑ \|xⱼ\|`; proof: case `m = 2`, then induction | `eq_B_1`, `realnum_abs_add_le` |
| (B.2) | Jensen, convex `g`, weights summing to one; concave reversed | `eq_B_2`, `eq_B_2_concave` |
| (B.3) | equal weights `1/m` | `eq_B_3`, `eq_B_3_concave` |
| (B.4) | weighted geometric–arithmetic mean | `eq_B_4` |
| (B.5) | `c_r`, `0 < r ≤ 1` | `eq_B_5` (from (B.8)) |
| (B.6) | `c_r`, `r ≥ 1`, factor `m^{r−1}` | `eq_B_6` |
| (B.7) | `\|a + b\|^r ≤ C_r(\|a\|^r + \|b\|^r)`, `C_r = max(1, 2^{r−1})` | `eq_B_7` |
| (B.8) | norm monotonicity `0 < t ≤ s` (proof deferred by the book) | `eq_B_8`, `realnum_sum_rpow_le_one` |

## §B.2 Inequalities for vectors (p. 980; proofs pp. 985–986) — `Vectors`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.9) | `‖a‖ ≤ ∑ \|aⱼ\|` (proof: (B.5) with `r = 1/2`) | `eq_B_9` |
| (B.10) | `c₂`: `(a + b)′(a + b) ≤ 2a′a + 2b′b` | `eq_B_10` |
| (B.11) | Hölder `\|a′b\| ≤ ‖a‖_p‖b‖_q`; (B.53) | `eq_B_11`, `vectorsPNorm` |
| (B.12) | Schwarz | `eq_B_12` |
| (B.13) | Minkowski for `p`-norms | `eq_B_13` |
| (B.14) | triangle inequality (from (B.13), `p = 2`) | `eq_B_14`, `vectors_vnorm_eq_pnorm` |

## §B.3 Inequalities for matrices (p. 981; proofs pp. 986–988) — `Matrices`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.15) | `‖AB‖ ≤ ‖A‖‖B‖`, Frobenius and spectral (generalised shapes, departure 10) | `eq_B_15_frobenius`, `eq_B_15_spectral` |
| (B.16) | triangle inequality, both norms | `eq_B_16_frobenius`, `eq_B_16_spectral` |
| (B.17) | `tr(AB) ≤ ‖A‖ tr(B)`, `A` symmetric, `B ≥ 0` (book's spectral proof) | `eq_B_17`, `matrices_abs_eigenvalue_le` |
| (B.18) | `b′Ab ≤ ‖A‖ b′b` (from (B.17), `B = bb′`) | `eq_B_18` |
| (B.19) | `‖AB‖_F ≤ ‖A‖‖B‖_F` (book's trace proof) | `eq_B_19` |
| (B.20) | `‖A‖ ≤ ‖A‖_F ≤ √r‖A‖` | `eq_B_20` (corollary of F1 `Econometrics.MatrixAlgebra.eq_A_18`, `eq_A_19`) |
| (B.21) | eigenvalues of `AB` (`A, B ≥ 0`) real, in `[λ_min(A)λ_min(B), λ_max(A)λ_max(B)]` | `eq_B_21`, `matrices_eigen_real_form`, `matrices_sq_quad_bounds` |

## §B.4 Probability inequalities (pp. 981–985) and §B.5 proofs (pp. 988–998)

### Events, expectations, moments — `Probability`, `MatrixCauchySchwarz`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.22) | monotonicity | `eq_B_22` |
| (B.23) | inclusion–exclusion | `eq_B_23` |
| (B.24) | Boole | `eq_B_24` |
| (B.25) | Bonferroni | `eq_B_25` |
| (B.26) | `E X = ∫₀^∞ P[X > u] du` | `eq_B_26`, `eq_B_26_lintegral` |
| (B.27) | Jensen (convex/concave `g` on `ℝ^m`) | `eq_B_27`, `eq_B_27_concave`, `probability_convex_continuous` |
| (B.28) | conditional Jensen given `X` | `eq_B_28`, `eq_B_28_concave` |
| (B.29) | `E\|E(Y\|X)\|^r ≤ E\|Y\|^r < ∞` (book's proof) | `eq_B_29`, `probability_convexOn_abs_rpow` |
| (B.30) | `‖E Y‖ ≤ E‖Y‖` | `eq_B_30` |
| (B.31) | Hölder for random matrices | `eq_B_31`, `probability_holder` |
| (B.32) | Cauchy–Schwarz for random matrices | `eq_B_32` |
| (B.33) | matrix Cauchy–Schwarz (Tripathi), any generalised inverse; range condition | `eq_B_33`, `mcs_range`, `mcsMoment`, `mcs_moment_posSemidef` |
| (B.34) | Minkowski for random matrices | `eq_B_34`, `probability_minkowski` |
| (B.35) | Lyapunov | `eq_B_35`, `probability_lyapunov` |
| (B.36) | Markov, standard form | `eq_B_36` |
| (B.37) | Markov, strong form (printed `ε` missing, error 4) | `eq_B_37` |
| (B.38) | Chebyshev | `eq_B_38` |
| (B.39) | Gaussian tail `P[X > t] ≤ exp(−t²/2)` (book's Chernoff proof) | `eq_B_39` |

### Bernstein — `Bernstein`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.40) | Bernstein, scalar | `eq_B_40` |
| (B.54) | one-sided bound | `bernstein_upper` |
| (B.55)–(B.56) | power series bounds | replaced by `bernstein_exp_le` (departure 4) |
| (B.57) | Markov for `exp(t∑Xᵢ)` and independence | inside `bernstein_upper` (Mathlib `measure_ge_le_exp_mul_mgf`, `iIndepFun.mgf_sum`) |
| p. 990 | `εt/2 = ε²/(4σ² + 4Mε)`; printed `4Mε/3` false (error 1) | `bernstein_exponent`, `bernstein_printed_false` |
| (B.58) | lower tail (`−Xᵢ`) | inside `eq_B_40` |
| (B.41) | Bernstein for vectors (book's proof via (B.9), (B.24), (B.40)) | `eq_B_41` |

### Rademacher variables — `Rademacher`, `RademacherVariables`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 983 | Rademacher law `P[ε = ±1] = 1/2` | `rademacher`, `rademacher_isProbabilityMeasure`, `rademacher_singleton_one`, `rademacher_singleton_neg_one`, `rademacher_compl`, `rademacher_integral`, `rademacher_mgf`; existence `rademacher_pi_instance` |
| — | independent Rademacher vector is uniform on sign vectors | `rademacher_integral_eq_radAvg`, `radAvg`, `radAvg_prod` |
| (B.43) | `E exp(∑aᵢεᵢ) ≤ exp(∑aᵢ²/2)` | `eq_B_43`, `radAvg_exp_le` |
| (B.66) | `(e^{−u} + e^u)/2 ≤ e^{u²/2}` | `eq_B_66` |
| (B.67)–(B.68) | factorisation by independence (typos, error 8) | inside `radAvg_exp_le` |
| (B.45) | Khintchine, `K_r = 1` (`r ≤ 2`); explicit `K_r` for `r > 2` (departure 1) | `eq_B_45`, `eq_B_45_le_two`, `radAvg_khintchine`, `radAvg_sq`, `khintchineConst`, `rad_rpow_le_exp` |
| (B.71)–(B.73) | normalisation, replacement of `bᵢ` by `n^{−1/2}`, CLT limit | not formalised: limit argument for the sharp constant (departure 1) |
| (B.46) | maximal Khintchine `2(log J)^{1/2}` (book's proof (B.74)–(B.75)) | `eq_B_46`, `radAvg_max_khintchine` |

### Symmetrisation, Marcinkiewicz–Zygmund, Whittle — `Symmetrization`, `WhittleQuadratic`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.44) | symmetrisation `E\|∑Xᵢ\|^r ≤ 2^r E\|∑Xᵢεᵢ\|^r` | `eq_B_44`, `symm_sign_bound` |
| (B.69)–(B.70), (B.63) | Jensen over the independent copy | `symm_convex_perturb`, `symm_integral_indep` (departure 2) |
| (B.47) | Marcinkiewicz–Zygmund, `M_r = 2^r K_r` (book's (B.76)) | `eq_B_47`, `mzConst` |
| (B.48) | Whittle, linear forms, `C₁ᵣ = M_r B₁ᵣ` | `eq_B_48` |
| (B.49) | Whittle, quadratic forms (decoupling proof, departure 5) | `eq_B_49`, `whittleQuadConst`, `wq_decouple`, `wq_offdiag`, `wq_sum_moment` |
| (B.77)–(B.78) | independent-copy route | not formalised: replaced by decoupling (error 3, departure 5) |
| p. 996 | printed final exponent `((tr A′A)^{r/2})^{r/2}` false | `wq_printed_exponent_false` |

### Rosenthal — `Rosenthal`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.50) | Rosenthal, `R_r = 2^{r(r−2)/8} M_r` | `eq_B_50`, `rosConst`, `rosConst_ge_one` |
| (B.79) | Marcinkiewicz–Zygmund reduction | inside `eq_B_50` (`eq_B_47`) |
| (B.80) | `E Sₙ^{r/2} ≤ c(μ_r + μ₂ E Sₙ^{r/2−1})` (corrected, error 2) | `ros_step` |
| (B.81) | `2 ≤ r ≤ 4` | `ros_base` |
| (B.82) | recursion `E Sₙ^{s/2} ≤ 2^{s(s−2)/8}(μ_s + μ₂^{s/2})` | `ros_recursion` |
| p. 997 | `μ₂μ_{r−2} ≤ μ₂^{r/2} + μ_r` | `ros_interp` |
| pp. 996–997 | printed `c_r` step and exponent `r − 2` false | `ros_printed_false` |

### von Bahr–Esseen — `VonBahrEsseen`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.42) | `E\|∑Xᵢ\|^r ≤ 2∑E\|Xᵢ\|^r`, `0 < r ≤ 2` | `eq_B_42`, `vbe_sum`, `vbe_step`, `vbe_pointwise`, `vbe_core` (departure 7) |
| (B.59)–(B.60) | cosine-integral representation of `E\|X\|^r` | not formalised: not needed by the proof used (departure 7) |
| (B.61) | `1 − \|C\|² ≤ 1 − R² ≤ 2(1 − R)` | `eq_B_61` |
| (B.62)–(B.63) | `E\|X − Y\|^r ≤ 2E\|X\|^r`; Jensen over the copy | not formalised (departure 7); the Jensen step is `symm_convex_perturb` |
| (B.64) | `1 − ∏aᵢ ≤ ∑(1 − aᵢ)`, `\|aᵢ\| ≤ 1` | `eq_B_64` |
| (B.65) | (B.64) for `\|Cᵢ(t)\|²` | not formalised (departure 7) |

### Maximal inequalities — `Maximal`

| Source | Claim | Lean |
| --- | --- | --- |
| (B.51) | Kolmogorov (proof deferred by the book) | `eq_B_51`, `maximal_sq_indicator_mono`, `maximal_sq_sum` |
| (B.52) | Billingsley, `λ > 2√2` (book's proof, plus `σₙ = 0`) | `eq_B_52` |
| p. 998 | first-passage events, disjoint, union | `maximalFirstPassage`, `maximal_firstPassage_disjoint`, `maximal_iUnion_firstPassage`, `maximal_block_indep`, `maximalTrunc` |

## Other text

| Source | Claim | Lean |
| --- | --- | --- |
| p. 979 | introduction | not formalised: prose |
| p. 984 | pointer to B. E. Hansen (2015) matrix Rosenthal | not formalised: citation only |
| p. 981 | (B.21) citation of Zhang and Zhang (2006) | proved directly, `eq_B_21` |
| pp. 985–998 | proofs deferred to *Probability and Statistics for Economists* ((B.2), (B.4), (B.5), (B.8), (B.22)–(B.25), (B.27), (B.30)–(B.32), (B.34)–(B.38), (B.51)) | proved here or from Mathlib as listed above |

Deferred material (proposal decision 6): none in Appendix B.
