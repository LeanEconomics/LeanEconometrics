# Corrections and departures: Hansen Chapter 3

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 3,
The Algebra of Least Squares, pp. 61–97. Theorems, displays and exercises were read from the page
images. Lean names are relative to `Hansen.LeastSquaresAlgebra`; every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Theorem 3.3, p. 74 — hypothesis too weak.** "The projection matrix `P = X(X'X)⁻¹X'` for any
   `n × k` `X` with `n ≥ k` has the following algebraic properties." `n ≥ k` does not make `X'X`
   invertible; the theorem needs `rank X = k`. Counterexample: `X = 0` with `n = 2`, `k = 1`
   satisfies `n ≥ k`, but `(X'X)⁻¹` does not exist, and with Lean's convention `0⁻¹ = 0` (so
   `P = 0`) parts 3, 5 and 6 fail: `tr P = 0 ≠ k`, `rank P = 0 ≠ k`
   (`theorem_3_3_printed_false_rank`). Corrected statement, all six parts under `rank X = k`:
   `theorem_3_3`.

2. **Theorem 3.3.4, p. 74 — false as printed when `k = n`.** "The eigenvalues of `P` are 1 and 0."
   Every eigenvalue is `0` or `1`, but `0` occurs only when `k < n` (and `1` only when `k > 0`):
   for `X = I₁` (`n = k = 1`, rank 1), `P = I₁` has no zero eigenvalue
   (`theorem_3_3_part4_printed_false`). Corrected: `theorem_3_3` (each eigenvalue is `0` or `1`;
   exactly `k` equal `1` and `n − k` equal `0`) and `res_theorem_3_3_part4` (`0` is an eigenvalue
   iff `k < n`, `1` is an eigenvalue iff `0 < k`).

3. **Theorem 3.7, p. 83, and (3.44)–(3.46), (3.48) — hypothesis missing.** The leave-one-out
   formulas need `hᵢᵢ < 1`. When `X'X` is nonsingular, `X₍₋ᵢ₎` has full rank — so that
   `β̂₍₋ᵢ₎ = (X₍₋ᵢ₎'X₍₋ᵢ₎)⁻¹X₍₋ᵢ₎'Y₍₋ᵢ₎` of (3.42) exists — exactly when `hᵢᵢ < 1`, because
   `det(X'X − XᵢXᵢ') = det(X'X)(1 − hᵢᵢ)` (`lev_det_loo`, `lev_loo_rank_iff`). §3.19 itself
   notes that `hᵢᵢ = 1` occurs (a dummy equal to one for a single observation; `lev_single_dummy`).
   Counterexample: `X = I₂`, `i = 0` has `h₀₀ = 1`, `X₍₋₀₎'X₍₋₀₎` singular, and for every `Y` the
   leave-one-out least squares problem has two minimisers with different predictions `X₀'b`, so
   `β̂₍₋₀₎`, `Ỹ₀` and `ẽ₀` are not determined (`theorem_3_7_printed_false`). Corrected:
   `theorem_3_7` (hypothesis `hᵢᵢ < 1`), `eq_3_45`, `eq_3_46`, `eq_3_48`, `lev_fitted_sub_loo`,
   `lev_influence` (hypothesis `hᵢᵢ < 1` for the observations involved), and Exercises 3.17, 3.18,
   3.20 (`exercise_3_17`, `exercise_3_18`, `exercise_3_20`).

4. **§3.17, p. 80 — equation labels swapped.** After deriving `β̂₁ = Q̂₁₁·₂⁻¹Q̂₁Y·₂` the text says
   "Equation (3.38) follows", and after `Q̂₂Y·₁`, `Q̂₂₂·₁` "This establishes (3.37)". In
   Theorem 3.4, (3.37) is the formula for `β̂₁` and (3.38) the one for `β̂₂`, so the labels are
   interchanged. `eq_3_39` and `theorem_3_4` carry the correct correspondence. (The same page also
   writes `Q̂₁y·₂` for `Q̂₁Y·₂`.)

5. **§3.24, p. 89 — dimension slip.** Orthogonalised regressors "algebraically satisfy
   `X'X = nIₙ`"; `X'X` is `k × k`, so this should read `X'X = nI_k`. Not formalised (numerical
   advice).

6. **Spelling:** "refered" (p. 64), "the the pair" (p. 67), "occurrance" (p. 82), "orthgonal"
   (p. 82), "centures" (p. 87), "preceeding" (twice, p. 89).

## Numerical remark

7. **§3.7, Table 3.1 and (3.12), pp. 69–70.** The printed column sums are sums of unrounded data:
   the printed entries of wage, log(wage) and education × log(wage) add up to `514.60`, `62.63` and
   `995.85` against the printed `515`, `62.64`, `995.86`; education and education² add up to the
   printed `314` and `5010` (`mom_table_3_1_sums`). Solving the normal equations with the printed
   sums gives `β̂ = (248.24/1604, 1126.36/1604) ≈ (0.1548, 0.7022)`: the slope matches the printed
   `0.155`, but the intercept is `0.702`, not the printed `0.698` (`mom_table_3_1_coef`). The
   printed inverse `(Σ XᵢXᵢ')⁻¹` is rounded; multiplying it out reproduces neither figure exactly.
   Not an error in the method; recorded because (3.12) cannot be reproduced from the printed
   inputs.

## Departures

8. **Rank hypothesis made explicit (Theorems 3.1–3.7).** The chapter writes `(X'X)⁻¹` throughout
   and assumes `X'X > 0` (Theorem 3.1). Every Lean statement carries `(Xᵀ * X).det ≠ 0`, which is
   equivalent to `rank X = k` (F1 `idem_gram_det_ne_zero_iff`) and to `X'X > 0` (Hayashi
   `alg_gram_posDef_iff`, `mom_gram_invertible_iff_posDef`). Theorem 3.6 states no hypothesis; its
   parts 2 and 3 fail without full rank for the same reason as item 1, and part 2's proof also
   inverts `Z*'Z*`. Theorem 3.3 is stated with the book's own form `rank X = k`.

9. **Theorem 3.6.2 — different proof.** The book demeans the regressors and uses the
   block-diagonal inverse; the Lean proof (`theorem_3_6`) uses `hᵢᵢ = Σⱼ Pⱼᵢ²`
   (`lev_leverage_eq_sum_sq`) and `Σⱼ Pⱼᵢ = 1` (`lev_sum_projMat_col`, since `P1ₙ = 1ₙ` with an
   intercept) and the Cauchy–Schwarz inequality `1 = (Σⱼ Pⱼᵢ)² ≤ n Σⱼ Pⱼᵢ²`. Part 1 is proved
   from `M ≥ 0` (Hayashi's (1.2.21)) rather than the Quadratic Inequality (B.18).

10. **Theorem 3.1 and Definition 3.1.** `β̂` is formalised as Hayashi's `olsCoef`, and
    Definition 3.1 as `IsLSEstimator` (minimiser of `Ŝ(β)`). Theorem 3.1 is proved twice: in the
    book's form (`theorem_3_1`), and as Chapter 2's Theorem 2.9.2 applied to the empirical
    distribution (`mom_theorem_3_1_projection`), which makes precise the text's reading of `β̂` as
    the moment (analogue) estimator of the projection coefficient.

11. **Exercises with questions.** Answers are stated as `↔` and include degenerate cases the text
    does not mention: Exercise 3.18 — `β̂₍₋ᵢ₎ = β̂` iff `êᵢ = 0` **or `Xᵢ = 0`**; Exercise 3.21 —
    `β̃ⱼ = β̂ⱼ` for both `j` iff `Σ X₁ᵢX₂ᵢ = 0` **or `β̂ = 0`**; Exercise 3.16 — `R₂² = R₁²` iff
    `β̂₂ = 0`; Exercise 3.17 — equality iff `êᵢ = 0` whenever `hᵢᵢ > 0`; Exercise 3.22 — "No" in
    general (`exercise_3_22_counterexample`), "Yes" when `X₁'X₂ = 0` (`exercise_3_22`).

12. **Side conditions of exercises.** Exercises 3.12–3.13 need both groups non-empty
    (`n₁, n₂ > 0`) for (3.53)–(3.54) to be estimable and `Ȳ₁`, `Ȳ₂` defined; Exercise 3.15 needs a
    constant and `Σ (Yᵢ − Ȳ)² > 0`; Exercise 3.16 uses `R² = 1 − Σ êᵢ²/Σ (Yᵢ − Ȳ)²` with
    `Σ (Yᵢ − Ȳ)² > 0` (no constant needed); Exercise 3.19 needs `n ≥ 2`; Exercise 3.14 needs no
    extra condition, since `1 + Xₙ₊₁'(Xₙ'Xₙ)⁻¹Xₙ₊₁ ≥ 1`.

13. **Survey check.** The survey's verification of Exercise 3.20 (correct as printed) is confirmed
    by the proof `exercise_3_20`; Exercise 3.14's update formula is correct as printed
    (`exercise_3_14`).
