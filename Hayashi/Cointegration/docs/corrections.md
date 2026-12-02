# Corrections and departures: Hayashi Chapter 10

Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), Chapter 10, pp. 623–669. Every
formula was read from the page images. Lean names are relative to `Hayashi.Cointegration`;
modules are in `HAYCointegration/`. Every book item is located in the [source map](source-map.md).

## Printed errors and unstated conditions

1. **Review Question 10.2.1(c), p. 642: `Ψ*₀` is not diagonal only when `γ ≠ 0`.** In
   Example 10.3, `z*_t = ε_{1t} − γε_{2t}` and `u_{2t} = ε_{2t}`, so `Ψ*₀ = [[1, −γ], [0, 1]]`
   (`review_10_2_1_c`). The example allows any `γ`; for `γ = 0`, `Ψ*₀ = I₂` is diagonal. The
   corrected claim "not diagonal iff `γ ≠ 0`" is proved (`review_10_2_1_c`, third part).
2. **Review Question 10.2.3, p. 642: the alternative decomposition needs `γ ≠ 0`.**
   `B = (γ, 0)'`, `A = (1/γ, −1)'` gives `BA' = Φ(1)` and the same error-correction term when
   `γ ≠ 0` (`review_10_2_3`). For `γ = 0` (allowed in Example 10.4), `1/γ` is undefined and
   `B = 0`, so `BA' = 0 ≠ Φ(1) = [[1, 0], [0, 0]]` (`review_10_2_3_counterexample`).
3. **Review Question 10.2.4, p. 643: "three roots" needs `ρ ≠ 0`.** `|Φ(z)| = (1 − z)²(1 − ρz)`
   (`review_10_2_4_det`). For `0 < |ρ| < 1` the roots are the double unit root and `1/ρ`, outside
   the unit circle (`review_10_2_4_roots`). The question allows `|ρ| < 1`, including `ρ = 0`; then
   `|Φ(z)| = (1 − z)²` and `z = 1` is the only root (`review_10_2_4_rho_zero`). The conclusion that
   the system is not I(1) holds for every `ρ` (`review_10_2_4_not_I1`).

No other printed error was found. Checked and correct: Examples 10.1–10.4, (10.1.8), (10.1.13),
(10.1.17)–(10.1.18), (10.2.10)–(10.2.11), (10.2.14), (10.2.29)–(10.2.32), (10.2.35)–(10.2.38),
(10.4.3)–(10.4.7), (10.4.15). The survey's arithmetic checks of RQ 10.1.3 (`2Ω`, `−Ω`, `0`;
`0`, `6a'Ωa`, `4a'Ωa`) and of §10.5 (`λ̂_v = 0.277`, factor `2.89`) were not re-done in Lean (see
the source map).

## Departures

4. **(10.2.20) without the Engle–Yoo factorisation.** The book obtains `rank Φ(1) = h` from the
   Smith-form factorisation `Φ(L) = U(L)M(L)V(L)` (10.2.19), cited to Engle and Yoo (deferred,
   proposal decision 6). Here it is proved directly from `Φ(L)Ψ(L) = (1 − L)I` with one-summable
   `Φ`, `Ψ` and the Beveridge–Nelson identity `Φ(1)α_Ψ(1) + α_Φ(1)Ψ(1) = I` (`eq_10_2_20`,
   `lag_bn_identity`): every `a` with `a'Φ(1) = 0'` is in the row space of `Ψ(1)`. The statement
   is `rank Φ(1) = cointRank Ψ(1)`.
5. **The Granger representation theorem is proved, not cited.** The book names it (p. 639). It is
   proved in the finite-order VAR form with the usual conditions (`granger_representation`,
   `granger_var`): `Φ(1) = BA'` with full-column-rank `A`, `B`; roots of `|Φ(z)| = 0` equal to `1`
   or outside the unit circle; `|B⊥'Φ*(1)A⊥| ≠ 0` with `Φ(L) = Φ(1)L + (1 − L)Φ*(L)`
   (`var_lag_decomp`: for the VAR, `Φ*(L) = I − ζ₁L − ⋯ − ζ_{p−1}L^{p−1}`). The conclusion is at
   the level of lag series: the unique `Ψ(L)` with `Φ(L)Ψ(L) = (1 − L)I` is geometrically
   bounded with `Ψ₀ = I`, `rank Ψ(1) = n − h` and cointegrating space the column space of `A`.
   That the stationary solution of the VAR in `L²` is `Δξ_t = Ψ(L)ε_t` (as a process) is not
   formalised (F5 likewise leaves the `L²` solution of the VAR open).
6. **Cointegrating vectors through (10.1.20).** Definition 10.1 ("`a'y_t` can be made trend
   stationary by a suitable choice of `y₀`") is used through its characterisation
   `a'Ψ(1) = 0'`, which the book derives on p. 630 ("As the preceding discussion shows…")
   (`IsCointVec`, `cointRank`). The sufficiency direction is proved at the level of paths: with
   `a'Ψ(1) = 0'` and `a'δ = 0`, `a'y_t = a'η_t + a'(y₀ − η₀)` almost surely (`eq_10_1_24`), with
   `η_t = α(L)ε_t` absolutely summable (`lagBN_abs`). The necessity direction
   (a nonzero `a'Ψ(1)` leaves a stochastic trend whose variance grows like `t`) is not formalised.
7. **Processes.** The VMA (10.1.1) is evaluated pathwise (`vmaPath`, Ch 9's `asFilt` in each
   coordinate), with a strictly stationary innovation process with integrable coordinates in
   place of "i.i.d. with `E(εε') = Ω` positive definite"; the BN results hold almost surely for
   all `t`. Positive definiteness of `Ω` enters only where the book uses it (long-run variance
   statements, `coint_lrv_posDef_iff`).
8. **Triangular reordering (10.2.6).** "By changing the order of the elements … it is possible
   to select `h` cointegrating vectors with `A = [I_h; −Γ]`" is proved as: there are `h` distinct
   variables `σ(1), …, σ(h)` and a nonsingular `F` with rows `σ(i)` of `A₀F` equal to `I_h`
   (`eq_10_2_6`); the reordering itself is not built.
9. **Review Question 10.1.2.** The linear-algebra fact the question quotes (existence of `G`
   and `F` with `CG = [F ⋮ 0]`) is taken as given, as in the book; the question's claims are
   proved from it (`review_10_1_2`).
10. **§10.4 moments.** "`(z*_t, u_{2t})` i.i.d." is used only through the second moments it
   implies (zero means, no correlation across dates), which are the hypotheses of
   `eq_10_4_3`–`eq_10_4_7`.
