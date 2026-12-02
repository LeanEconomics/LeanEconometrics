/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Restricted
import HAYSingleEquationGMM.JTest
import HAYSingleEquationGMM.CTest

/-!
# Distance, overidentification, subset and endogeneity tests (Hansen §§13.19–13.24)

Hansen, *Econometrics* (2022), §§13.19–13.24 and §13.28, pp. 427–431 and 435–436. Notation as in
`HANGMM.Asymptotics`. These are corollaries of Hayashi's Propositions 3.6–3.8
(`Hayashi.SingleEquationGMM`) through Hansen Chapter 12's bridges.

* §13.19: the GMM distance statistic `D = J̃(β̃_cgmm) − Ĵ(β̂_gmm)` for `R'β = c` with the same
  `Ω̂` in both criteria is Hayashi's `lrGMM` (`distStat`). **Theorem 13.13** (`theorem_13_13`):
  `D ≥ 0`, and `D` equals the Wald statistic with `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (Hayashi's
  `prop_3_8_c`). **Theorem 13.12** (`theorem_13_12`, proof §13.28): `D →d χ²_q` and the test has
  asymptotic size `α`, for linear hypotheses with `Ω̃ = Ω̂` (Hayashi's `prop_3_8_a_linear`).
* §13.20: the continuously-updated criterion (`cuJ`).
* **Theorem 13.14** (`theorem_13_14`, Exercise 13.13): Hansen's `J = J(β̂_gmm) →d χ²_{ℓ−k}`, with
  asymptotic size `α` (Hayashi's `prop_3_6`).
* **Theorem 13.15** (`theorem_13_15`, proof §13.28): the subset statistic `C = Ĵ − J̃`, `J̃` from
  the instruments `Z_a = R'Z`, has `C →d χ²_{ℓ_b}` (Hayashi's `prop_3_7`); if `Z_a` just identifies
  `β` then `J̃ = 0` and `C = Ĵ` (`gtst_C_just`).
* **Theorems 13.16–13.17** (`theorem_13_16`, `theorem_13_17`): the endogeneity tests are subset
  tests with the suspect regressors added to the instruments. Hansen's rank condition
  "`E[Z₂Y₂']` has full rank `k₂`" does not give the rank condition `rank E[Z_aX'] = k` that the
  proof uses (`gtst_endog_rank_printed`; corrections); the theorems are stated with the latter.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.HypothesisTesting

variable {Ω : Type*} [MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l] [Fintype q]
  [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-! ### The distance test -/

/-- Hansen, §13.19, p. 428: the GMM distance statistic `D = J̃(β̃_cgmm) − Ĵ(β̂_gmm)` for the
hypothesis `R'β = c`, with the same efficient weight `Ω̂⁻¹` in both criteria (Hayashi's `lrGMM`
with Hayashi's `R` = Hansen's `R'`); the constrained estimator is (13.16)/(13.19)
(`grest_rCoef_eq`, `exercise_13_6`). -/
noncomputable def distStat (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix l l ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  lrGMM y X Z Shat Rᵀ (toLp 2 c) n ω

omit [MeasurableSpace Ω] in
/-- Hansen, **Theorem 13.13** (p. 428): if `Ω̃ = Ω̂` (with `Ω̂⁻¹ ≥ 0` and the relevant matrices
nonsingular) then `D ≥ 0`, and for the linear hypothesis `R'β = c`, `D` equals the Wald statistic
`n(R'β̂ − c)'(R'V̂_βR)⁻¹(R'β̂ − c)` with `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (13.11) (Hayashi's
`prop_3_8_c`). -/
theorem theorem_13_13 (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix l l ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) (n : ℕ) (ω : Ω) (hSt : (Shat n ω).transpose = Shat n ω)
    (hSpsd : ((Shat n ω)⁻¹).PosSemidef)
    (hQ : ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω).det ≠ 0)
    (hH : (Rᵀ * ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹ * R).det ≠ 0) :
    0 ≤ distStat y X Z Shat R c n ω ∧
      distStat y X Z Shat R c n ω = waldLin Rᵀ (toLp 2 c)
        (gmmEst y X Z (fun n ω => (Shat n ω)⁻¹))
        (fun n ω => ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹) n ω := by
  refine ⟨?_, ?_⟩
  · simp only [distStat, lrGMM, lrStat, sub_nonneg]
    exact eq_3_4_8 (Nat.cast_nonneg n) _ hSpsd hQ _ _
  · exact prop_3_8_c y X Z Shat Rᵀ (toLp 2 c) n ω hSt hQ (by rwa [Matrix.transpose_transpose])

/-- Hansen, p. 428: the general form of `D ≥ 0` when `Ω̃ = Ω̂`: a constrained minimum of a
criterion is never below its unconstrained minimum. -/
theorem gtst_dist_nonneg {B : Type*} (J : B → ℝ) {βh βt : B} (hmin : IsGMMEst J βh) :
    0 ≤ J βt - J βh :=
  sub_nonneg.2 (hmin βt)

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, **Theorem 13.12** (p. 428) and its proof in §13.28, (13.25)–(13.28): under
Assumption 12.2 and `H₀ : R'β = c` (rank `q`), with a measurable symmetric `Ω̂ →p Ω` used in
both criteria, `D →d χ²_q`, `P[D > c'] → 1 − G_q(c')`, and the test "reject if `D > c'`" with
`α = 1 − G_q(c')` has asymptotic size `α` (Hayashi's `prop_3_8_a_linear`). -/
theorem theorem_13_12 [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n))
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Hansen.RestrictedEstimation.Assumption81 R β c) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    TendstoInDistribution (distStat y X Z Shat R c) atTop id (fun _ => P)
        (chiSq (Fintype.card q)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        distStat y X Z Shat R c n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hR : Rᵀ.rank = Fintype.card q := by rw [Matrix.rank_transpose]; exact h81.rank
  have h0 : mulVecE Rᵀ β = toLp 2 c := by
    ext i
    simpa [mulVecE] using congrFun h81.constraint i
  have hD := prop_3_8_a_linear (asy_gmmAssumptions h.base) (asy_assumption35 h) hS hSm hSt Rᵀ
    hR (toLp 2 c) h0
  refine ⟨hD, ?_⟩
  have h1 := ttest_chiSq_tail hm hD (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-! ### Continuously-updated GMM -/

/-- Hansen, §13.20, p. 429: the continuously-updated criterion
`J(β) = n ḡₙ(β)'(n⁻¹Σ gᵢ(β)gᵢ(β)')⁻¹ḡₙ(β)`; the CU-GMM estimator minimises it. -/
noncomputable def cuJ (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (b : EuclideanSpace ℝ k) : ℝ :=
  gmmJ y X Z (fun n ω => (sHatG y X Z (fun _ _ => b) n ω)⁻¹) n ω b

/-! ### The overidentification test -/

/-- Hansen, **Theorem 13.14** (p. 429) and Exercise 13.13: under Assumption 12.2 with `ℓ > k`
and a measurable `Ω̂ →p Ω`, Hansen's statistic `J = n ḡₙ(β̂)'Ω̂⁻¹ḡₙ(β̂)`, `β̂` the efficient GMM
estimator with weight `Ω̂⁻¹`, satisfies `J →d χ²_{ℓ−k}`, and the test "reject if `J > c`",
`α = 1 − G_{ℓ−k}(c)`, has asymptotic size `α` (Hayashi's `prop_3_6`). -/
theorem theorem_13_14 [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card k))]
    (hlk : Fintype.card k < Fintype.card l) [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (jHansen y X Z Shat Shat) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card k)) ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α) <
          jHansen y X Z Shat Shat n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card k := Nat.sub_pos_of_lt hlk
  have hJ := prop_3_6 hlk (asy_gmmAssumptions h.base) (asy_assumption35 h) hS hSm
  refine ⟨hJ, ?_⟩
  have h1 := ttest_chiSq_tail hm hJ
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-! ### Subset overidentification and endogeneity tests -/

/-- Hansen, **Theorem 13.15** (p. 430) and its proof in §13.28: partition the instruments by a
selector `R` (`ℓ × ℓ_a`, rank `ℓ_a < ℓ`) with `Z_a = R'Z` and `E[Z_aX'] = R'Q` of rank `k`. Under
Assumption 12.2, with `Ω̂ →p Ω` and `Ω̃ →p R'ΩR` (measurable; e.g. (13.8) for each instrument
set), `C = Ĵ − J̃ →d χ²_{ℓ_b}`, `ℓ_b = ℓ − ℓ_a`, and the test has asymptotic size `α` (Hayashi's
`prop_3_7`). -/
theorem theorem_13_15 {la : Type*} [Fintype la] [DecidableEq la]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card la))]
    (hK : Fintype.card la < Fintype.card l) [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) (R : Matrix l la ℝ) (hR : R.rank = Fintype.card la)
    (hRQ : (R.transpose * sigmaXZ P Z X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil (R.transpose * smatG P y X Z β * R))
    (hStm : ∀ n, Measurable (Stil n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (cStat y X Z R Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card la)) ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card l - Fintype.card la))) (1 - α) <
          cStat y X Z R Shat Stil n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card la := Nat.sub_pos_of_lt hK
  have hC := prop_3_7 hK (asy_gmmAssumptions h.base) (asy_assumption35 h) R hR hRQ hS hSm hSt
    hStm
  refine ⟨hC, ?_⟩
  have h1 := ttest_chiSq_tail hm hC
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card la))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

omit [MeasurableSpace Ω] in
/-- Hansen, p. 430: if the smaller instrument set `Z_a` just identifies `β` (`ℓ_a = k`) then
`J̃ = 0` and `C = Ĵ` is the overidentification statistic (Hayashi's `review_3_6_4`). -/
theorem gtst_C_just {la : Type*} [Fintype la] [DecidableEq la] (R : Matrix l la ℝ)
    (Shat : ℕ → Ω → Matrix l l ℝ) (Stil : ℕ → Ω → Matrix la la ℝ) (n : ℕ) (ω : Ω)
    (hKL : Fintype.card la = Fintype.card k)
    (hQ₁ : ((R.transpose * sxz Z X n ω).transpose * (Stil n ω)⁻¹ *
      (R.transpose * sxz Z X n ω)).det ≠ 0) :
    jHansen y X (xTrans R.transpose Z) Stil Stil n ω = 0 ∧
      cStat y X Z R Shat Stil n ω = jHansen y X Z Shat Shat n ω :=
  review_3_6_4 y X Z R Shat Stil n ω hKL hQ₁

/-- The selector of the first block of an instrument vector indexed by `la ⊕ lb`: `Z_a = R'Z`. -/
def selA (la lb : Type*) [DecidableEq la] [DecidableEq lb] : Matrix (la ⊕ lb) la ℝ :=
  fun i j => if i = Sum.inl j then 1 else 0

omit [Fintype k] [Fintype l] [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- The selector has full column rank. -/
theorem gtst_selA_rank {la lb : Type*} [Fintype la] [Finite lb] [DecidableEq la]
    [DecidableEq lb] : (selA la lb).rank = Fintype.card la := by
  have := Fintype.ofFinite lb
  rw [Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective]
  intro u v huv
  funext j
  have := congrFun huv (Sum.inl j)
  simpa [selA, Matrix.mulVec, dotProduct] using this

/-- Hansen, **Theorem 13.16** (p. 431): the endogeneity test. The regressors are `X = (Z₁, Y₂)`;
the maintained instruments `Z_a = (Z₁, Z₂)` (index `la`) and the full instrument vector
`Z = (Z_a, Y₂)` (index `la ⊕ lb`, `ℓ_b = k₂`). Under Assumption 12.2 for the full instrument set
(which includes `H₀ : E[Y₂e] = 0`) and `rank E[Z_aX'] = k` (the condition the proof uses; see
`gtst_endog_rank_printed`), `C →d χ²_{k₂}`, with asymptotic size `α`. -/
theorem theorem_13_16 {la lb : Type*} [Fintype la] [Fintype lb] [DecidableEq la]
    [DecidableEq lb] [Nonempty lb]
    [IsProbabilityMeasure (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))]
    [IsProbabilityMeasure P] {Zf : ℕ → Ω → EuclideanSpace ℝ (la ⊕ lb)}
    (h : Assumption122 P y X Zf β)
    (hRQ : ((selA la lb).transpose * sigmaXZ P Zf X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix (la ⊕ lb) (la ⊕ lb) ℝ} (hS : PlimMat P Shat (smatG P y X Zf β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil ((selA la lb).transpose * smatG P y X Zf β * selA la lb))
    (hStm : ∀ n, Measurable (Stil n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (cStat y X Zf (selA la lb) Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la)) ∧
      Fintype.card (la ⊕ lb) - Fintype.card la = Fintype.card lb ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))) (1 - α) <
          cStat y X Zf (selA la lb) Shat Stil n ω}) atTop (𝓝 α) := by
  have hK : Fintype.card la < Fintype.card (la ⊕ lb) := by
    rw [Fintype.card_sum]
    have := Fintype.card_pos (α := lb)
    omega
  obtain ⟨h1, h2⟩ := theorem_13_15 hK h (selA la lb) gtst_selA_rank hRQ hS hSm hSt hStm hα0 hα1
  exact ⟨h1, by rw [Fintype.card_sum]; omega, h2⟩

/-- Hansen, **Theorem 13.17** (p. 431): the subset endogeneity test. The regressors are
`X = (Z₁, Y₂, Y₃)`; the maintained instruments `Z_a = (Z₁, Z₂)` and the full set
`Z = (Z_a, Y₂)` (`ℓ_b = k₂`). It is again a subset test: under Assumption 12.2 for the full set
and `rank E[Z_aX'] = k`, `C →d χ²_{k₂}` with asymptotic size `α` (`theorem_13_16`, which does not
depend on how `X` is partitioned). -/
theorem theorem_13_17 {la lb : Type*} [Fintype la] [Fintype lb] [DecidableEq la]
    [DecidableEq lb] [Nonempty lb]
    [IsProbabilityMeasure (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))]
    [IsProbabilityMeasure P] {Zf : ℕ → Ω → EuclideanSpace ℝ (la ⊕ lb)}
    (h : Assumption122 P y X Zf β)
    (hRQ : ((selA la lb).transpose * sigmaXZ P Zf X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix (la ⊕ lb) (la ⊕ lb) ℝ} (hS : PlimMat P Shat (smatG P y X Zf β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil ((selA la lb).transpose * smatG P y X Zf β * selA la lb))
    (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (cStat y X Zf (selA la lb) Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la)) ∧
      Fintype.card (la ⊕ lb) - Fintype.card la = Fintype.card lb :=
  let h3 := theorem_13_16 h hRQ hS hSm hSt hStm (α := 1 / 2) (by norm_num) (by norm_num)
  ⟨h3.1, h3.2.1⟩

/-- Hansen, Theorems 13.16–13.17, the printed rank condition (corrections): "`E[Z₂Y₂']` has full
rank `k₂`" does not imply `rank E[Z_aX'] = k`. With `k₁ = k₂ = ℓ₂ = 1`, `Z₂ = Z₁ + U`, `Y₂ = Z₁`
(`Z₁, U` independent standard normal) the moments are `E[Z₂Y₂] = 1 ≠ 0` but
`E[Z_aX'] = E[(Z₁, Z₂)'(Z₁, Y₂)] = [[1, 1], [1, 1]]` is singular. -/
theorem gtst_endog_rank_printed :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≠ Fintype.card (Fin 2) := by
  refine ⟨by simp, fun h => ?_⟩
  have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).1 h
  have h0 : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, -1] =
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have := congrFun (hinj h0) 0
  simp at this

end Hansen.GMM
