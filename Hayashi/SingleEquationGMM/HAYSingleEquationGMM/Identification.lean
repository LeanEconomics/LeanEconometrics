/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Instance
import HAYLargeSampleTheory.EstimatingS

/-!
# Identification

Hayashi, *Econometrics* (2000), §3.3, pp. 200–204, with Review Questions 3.3.1–3.3.9, 3.4.3–3.4.4
and 3.5.1.

Proved:
* (3.3.4): the orthogonality conditions are the linear system `Σ_xzδ = σ_xy` (`eq_3_3_4`), and
  the matrix fact of p. 202 (Searle): a solution of `Ax = b` is unique if and only if `A` has
  full column rank (`ident_unique_iff`), so `δ` is identified if and only if Assumption 3.4
  holds (`ident_identified_iff`);
* the order condition (3.3.5): the rank condition forces `K ≥ L` (`eq_3_3_5`);
* **Review Questions** 3.3.1–3.3.2 and 3.3.4 (the identification status of the examples,
  `review_3_3_1` (which also covers Haavelmo), `review_3_3_1_supply`, `review_3_3_2`,
  `review_3_3_4_pih`), 3.3.3 (infinitely
  many solutions, `review_3_3_3`), 3.3.5 (`rank Σ_xz = rank [Σ_xz ⋮ σ_xy]`, `review_3_3_5`), 3.3.6
  (an irrelevant instrument keeps the rank, `review_3_3_6`), 3.3.7 (linearly dependent
  instruments: `S` is singular but the rank condition may hold, `review_3_3_7`,
  `review_3_3_7_example`), 3.3.9 and 3.5.1 (the model of Chapter 2 when `zᵢ = xᵢ`,
  `review_3_3_9`, `review_3_5_1`);
* **Review Questions 3.4.3–3.4.4**: with `K > L` the sample system `S_xzδ = s_xy` need not have a
  solution even though `S_xz` has full column rank, and the solution of the premultiplied system
  (3.4.12) does not solve (3.4.3) (`review_3_4_3`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 202 (Searle, 1982): if `Aδ = b`, then `δ` is the only solution of `Ad = b` if
and only if `A` has full column rank. -/
theorem ident_unique_iff [Finite k] (A : Matrix k l ℝ) {δ : l → ℝ} {b : k → ℝ} (hδ : A *ᵥ δ = b) :
    (∀ d, A *ᵥ d = b → d = δ) ↔ A.rank = Fintype.card l := by
  rw [loewner_rank_eq_card_iff_injective]
  constructor
  · intro h d e hde
    have h1 := h (δ + d - e) (by rw [Matrix.mulVec_sub, Matrix.mulVec_add, hde]; simp [hδ])
    have h2 := congrArg (fun v => v - δ) h1
    have h3 : δ + d - e - δ = d - e := by abel
    simp only [sub_self] at h2
    rw [h3] at h2
    exact sub_eq_zero.1 h2
  · intro h d hd
    exact h (hd.trans hδ.symm)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.3.3)–(3.3.4), p. 201: under Assumptions 3.1–3.3 (with `E(xᵢyᵢ)` existing),
`E[g(wᵢ; δ̃)] = σ_xy − Σ_xzδ̃` and the orthogonality conditions say `Σ_xzδ = σ_xy`. -/
theorem eq_3_3_4 {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) :
    (sigmaXZ P x z) *ᵥ δ.ofLp = (sigmaXY P y x).ofLp := by
  funext a
  have hint : ∀ b, Integrable (fun ω => x 0 ω a * z 0 ω b * δ b) P := fun b =>
    (h.xz_int a b).mul_const _
  have hge : Integrable (fun ω => x 0 ω a * olsErr y z δ 0 ω) P := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp h.g_int
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [gmmG, mul_comm]
  have hy : (fun ω => x 0 ω a * y 0 ω) =
      fun ω => ∑ b, x 0 ω a * z 0 ω b * δ b + x 0 ω a * olsErr y z δ 0 ω := by
    funext ω
    have hi : inner ℝ (z 0 ω) δ = ∑ b, z 0 ω b * δ b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    simp only [olsErr, hi]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  simp only [sigmaXY, sigmaXZ, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
  rw [hy, integral_add (integrable_finsetSum _ fun b _ => hint b) hge, h.orthogonality 0 a,
    add_zero, integral_finsetSum _ fun b _ => hint b]
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, p. 202: under Assumptions 3.1–3.3, `δ` is identified (the only solution of (3.3.4))
if and only if the rank condition (Assumption 3.4's full column rank) holds. -/
theorem ident_identified_iff {P : Measure Ω} {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) :
    (∀ d, (sigmaXZ P x z) *ᵥ d = (sigmaXY P y x).ofLp → d = δ.ofLp) ↔
      (sigmaXZ P x z).rank = Fintype.card l :=
  ident_unique_iff _ (eq_3_3_4 h)

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.3.5), p. 202, the order condition: the rank condition implies `K ≥ L`
(#orthogonality conditions ≥ #parameters). -/
theorem eq_3_3_5 (A : Matrix k l ℝ) (hA : A.rank = Fintype.card l) :
    Fintype.card l ≤ Fintype.card k :=
  hA ▸ Matrix.rank_le_card_height A

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.5** (p. 204): since `Σ_xzδ = σ_xy`, adding the column `σ_xy`
does not raise the rank: `rank [Σ_xz ⋮ σ_xy] = rank Σ_xz`. -/
theorem review_3_3_5 [Finite k] (A : Matrix k l ℝ) (δ : l → ℝ) :
    (Matrix.fromCols A (Matrix.replicateCol (Fin 1) (A *ᵥ δ))).rank = A.rank := by
  have hc : ∀ c : Fin 1 → ℝ, Matrix.replicateCol (Fin 1) (A *ᵥ δ) *ᵥ c = c 0 • (A *ᵥ δ) :=
    fun c => by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol, mul_comm]
  have hr : LinearMap.range (Matrix.fromCols A (Matrix.replicateCol (Fin 1) (A *ᵥ δ))).mulVecLin =
      LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro v ⟨u, rfl⟩
      refine ⟨(fun i => u (Sum.inl i)) + u (Sum.inr 0) • δ, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, hc, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      rfl
    · rintro v ⟨u, rfl⟩
      refine ⟨Sum.elim u 0, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, hc]
      simp [Function.comp_def]
  rw [Matrix.rank, Matrix.rank, hr]

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.6** (p. 204, irrelevant instruments): appending rows (e.g. the
row `E(ξᵢzᵢ') = 0` of an instrument unrelated to the regressors) to a matrix of full column rank
leaves it of full column rank: the rank condition still holds. -/
theorem review_3_3_6 [Finite k] {m : Type*} [Finite m] (A : Matrix k l ℝ)
    (hA : A.rank = Fintype.card l) (r : Matrix m l ℝ) :
    (Matrix.fromRows A r).rank = Fintype.card l := by
  rw [loewner_rank_eq_card_iff_injective] at hA ⊢
  intro d e hde
  apply hA
  funext i
  have := congrFun hde (Sum.inl i)
  simpa [Matrix.fromRows_mulVec] using this

omit [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.7** (p. 204, linearly dependent instruments): if `α'xᵢ = 0`
for some `α ≠ 0` (e.g. `AGEᵢ = EXPRᵢ + Sᵢ`), then `α'E(gᵢgᵢ') = 0`, so `S` is singular and
Assumption 3.5 fails (`E‖gᵢ‖² < ∞`). -/
theorem review_3_3_7 {P : Measure Ω} {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) {α : k → ℝ} (hα : α ≠ 0)
    (hdep : ∀ ω, ∑ a, α a * x 0 ω a = 0) :
    smatG P y z x δ *ᵥ α = 0 ∧ (smatG P y z x δ).det = 0 := by
  have hint : ∀ a b, Integrable (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) P :=
    fun a b => (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have hk : smatG P y z x δ *ᵥ α = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, smatG, Matrix.of_apply, Pi.zero_apply]
    have e : ∀ b, (∫ ω, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b ∂P) * α b =
        ∫ ω, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b * α b ∂P := fun b =>
      (integral_mul_const _ _).symm
    simp_rw [e]
    rw [← integral_finsetSum _ fun b _ => (hint a b).mul_const _]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    have hz : ∑ b, gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b * α b =
        gmmG y z x δ 0 ω a * olsErr y z δ 0 ω * ∑ b, α b * x 0 ω b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [gmmG, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [Pi.zero_apply]
    rw [hz, hdep ω, mul_zero]
  exact ⟨hk, Matrix.exists_mulVec_eq_zero_iff.1 ⟨α, hα, hk⟩⟩

/-- Hayashi, **Review Question 3.3.7** (p. 204): linearly dependent instruments need not violate
the rank condition: `Σ = [1 0; 0 1; 0 2]` has full column rank although `(0, 2, −1)Σ = 0`. -/
theorem review_3_3_7_example :
    (!![1, 0; 0, 1; 0, 2] : Matrix (Fin 3) (Fin 2) ℝ).rank = Fintype.card (Fin 2) ∧
      Matrix.vecMul ![0, 2, -1] (!![1, 0; 0, 1; 0, 2] : Matrix (Fin 3) (Fin 2) ℝ) = 0 := by
  refine ⟨?_, by ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
  rw [loewner_rank_eq_card_iff_injective]
  intro d e hde
  funext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hde 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hde 1

/-- Hayashi, p. 201 and **Review Questions 3.3.1 and 3.3.4**: with an intercept and one
regressor `pᵢ` instrumented by `(1, xᵢ)`, `Σ_xz = [1 E(pᵢ); E(xᵢ) E(xᵢpᵢ)]` and
`det Σ_xz = E(xᵢpᵢ) − E(xᵢ)E(pᵢ) = Cov(xᵢ, pᵢ)`: the (exactly identified, `K = L = 2`) demand
equation of Example 3.1 is identified iff `Cov(xᵢ, pᵢ) ≠ 0`; the same computation with
`(1, Iᵢ)` and `(1, Yᵢ)` gives the rank condition `Cov(Iᵢ, Yᵢ) ≠ 0` for Haavelmo's model. -/
theorem review_3_3_1 (Ep Ex Exp : ℝ) :
    (!![1, Ep; Ex, Exp] : Matrix (Fin 2) (Fin 2) ℝ).det = Exp - Ex * Ep := by
  simp [Matrix.det_fin_two]
  ring

/-- Hayashi, **Review Question 3.3.1** (p. 203): the supply equation of Example 3.1 (regressors
`(1, pᵢ, xᵢ)`, instruments `(1, xᵢ)`, `K = 2 < L = 3`) is not identified: no `2 × 3` matrix has
rank `3` (the order condition fails). -/
theorem review_3_3_1_supply (A : Matrix (Fin 2) (Fin 3) ℝ) : A.rank ≠ Fintype.card (Fin 3) := by
  intro h
  have := eq_3_3_5 A h
  simp at this

/-- Hayashi, **Review Question 3.3.2** (p. 203): if the rank condition holds for the wage
equation of Example 3.2 (`K = 5`, `L = 4`), the equation is overidentified (`K > L`). -/
theorem review_3_3_2 (A : Matrix (Fin 5) (Fin 4) ℝ) (_hA : A.rank = Fintype.card (Fin 4)) :
    Fintype.card (Fin 4) < Fintype.card (Fin 5) := by
  simp

/-- Hayashi, **Review Question 3.3.3** (p. 203): in the production function example `K = 1`,
`L = 2`, and the orthogonality condition `E(log Qᵢ − φ₀ − φ₁ log Lᵢ) = 0` (`A(φ₀, φ₁)' = b` with
`A = [1 E(log Lᵢ)]`) has infinitely many solutions once it has one. -/
theorem review_3_3_3 (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (d₀ : Fin 2 → ℝ)
    (h₀ : A *ᵥ d₀ = b) : {d : Fin 2 → ℝ | A *ᵥ d = b}.Infinite := by
  have hni : ¬ Function.Injective A.mulVec := by
    rw [← loewner_rank_eq_card_iff_injective]
    intro h
    have := eq_3_3_5 A h
    simp at this
  obtain ⟨v₁, v₂, hv, hne⟩ : ∃ v₁ v₂, A *ᵥ v₁ = A *ᵥ v₂ ∧ v₁ ≠ v₂ := by
    by_contra hc
    push Not at hc
    exact hni fun a b hab => hc a b hab
  set v := v₁ - v₂
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  have hAv : A *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => d₀ + t • v) ?_ fun t => ?_
  · intro s t hst
    have : (s - t) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa using congrArg (fun w => w - d₀) hst
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)
  · simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, h₀]

/-- Hayashi, **Review Question 3.3.4** (p. 203), Friedman's model with the constant as the
instrument (`xᵢ = 1`, `zᵢ = Yᵢ`, `K = L = 1`): `Σ_xz = [E(Yᵢ)]`, of full rank iff `E(Yᵢ) ≠ 0`. -/
theorem review_3_3_4_pih (EY : ℝ) :
    (!![EY] : Matrix (Fin 1) (Fin 1) ℝ).rank = Fintype.card (Fin 1) ↔ EY ≠ 0 := by
  rw [loewner_rank_eq_card_iff_injective]
  constructor
  · intro h h0
    have h1 : (![1] : Fin 1 → ℝ) = ![0] := h (by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, h0])
    simpa using congrFun h1 0
  · intro h d e hde
    funext i
    fin_cases i
    have := congrFun hde 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at this
    exact (mul_right_inj' h).1 this

/-- Hayashi, **Review Question 3.3.9** (p. 204): with `zᵢ = xᵢ` the model of Assumptions
3.1–3.5 is the regression model of Chapter 2: Assumptions 2.1–2.4 give Assumptions 3.1–3.4
(the rank condition is `det Σ_xx ≠ 0`), `gᵢ` and `S` are those of Chapter 2, and Assumption 2.5
is Assumption 3.5. -/
theorem review_3_3_9 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) :
    GMMAssumptions P y x x β ∧ gmmG y x x β = olsG y x β ∧ smatG P y x x β = smat P y x β ∧
      sigmaXZ P x x = sigmaXX P x ∧ (Assumption25 P y x β → Assumption35 P y x x β) := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, w.2, w.2) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
  have hst := stat_comp (fun t => (h.meas_y t).prodMk (h.meas_x t)) h.stationary hf
  have herg := erg_comp h.ergodic hf
  have hS : sigmaXZ P x x = sigmaXX P x := rfl
  refine ⟨⟨h.meas_y, h.meas_x, h.meas_x, hst, herg, fun a b => ?_, h.g_int,
    h.predetermined, ?_⟩, rfl, rfl, hS, fun h5 => ⟨h5.mds, h5.g_sq, h5.S_nonsing⟩⟩
  · exact (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  · rw [hS]
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 h.rank))

omit mΩ in
/-- Hayashi, **Review Question 3.5.1** (p. 215): with `zᵢ = xᵢ` (`Σ_xz = Σ_xx` square, symmetric
and nonsingular), the GMM estimator is OLS whatever the nonsingular `Ŵ` (`S_xx` nonsingular), the
sandwich (3.5.1) reduces to (2.3.4), `Σ_xx⁻¹SΣ_xx⁻¹`, and (3.5.10) is Chapter 2's (2.5.1). -/
theorem review_3_5_1 {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) (hxx : (sxx x n ω).det ≠ 0)
    (hW : (What n ω).det ≠ 0) {Sxx W S : Matrix k k ℝ} (hSxx : Sxx.det ≠ 0)
    (hSt : Sxx.transpose = Sxx) (hW0 : W.det ≠ 0) (βhat : ℕ → Ω → EuclideanSpace ℝ k) :
    gmmEst y x x What n ω = olsB y x n ω ∧ sandwich Sxx W S = Sxx⁻¹ * S * Sxx⁻¹ ∧
      sHatG y x x βhat = sHat y x βhat := by
  have hSu : IsUnit Sxx.det := isUnit_iff_ne_zero.2 hSxx
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW0
  refine ⟨?_, ?_, rfl⟩
  · rw [gmmEst, olsB, show sxz x x n ω = sxx x n ω from ?_, eq_3_4_4 _ _ hxx hW]
    ext a b
    simp [gset_sxz_apply, setup_sxx_apply]
  · rw [sandwich, hSt, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc Sxx⁻¹ * (W⁻¹ * Sxx⁻¹) * (Sxx * W * S * W * Sxx) * (Sxx⁻¹ * (W⁻¹ * Sxx⁻¹))
        = Sxx⁻¹ * W⁻¹ * (Sxx⁻¹ * Sxx) * W * S * W * (Sxx * Sxx⁻¹) * W⁻¹ * Sxx⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Sxx⁻¹ * S * Sxx⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one,
            Matrix.mul_one]
          calc Sxx⁻¹ * W⁻¹ * W * S * W * W⁻¹ * Sxx⁻¹
              = Sxx⁻¹ * (W⁻¹ * W) * S * (W * W⁻¹) * Sxx⁻¹ := by simp only [Matrix.mul_assoc]
            _ = Sxx⁻¹ * S * Sxx⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hWu, Matrix.mul_nonsing_inv _ hWu, Matrix.mul_one,
                  Matrix.mul_one]

/-- Hayashi, **Review Questions 3.4.3–3.4.4** (pp. 207–208): with `K > L` the sample system
`S_xzδ = s_xy` (3.4.3) need not have a solution although `S_xz` has full column rank; the
solution `δ = (S_xz'S_xz)⁻¹S_xz's_xy` of the premultiplied system (3.4.12) solves (3.4.12) but not
(3.4.3). Here `S_xz = (1, 0)'`, `s_xy = (0, 1)'`. -/
theorem review_3_4_3 :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let b : Fin 2 → ℝ := ![0, 1]
    A.rank = Fintype.card (Fin 1) ∧ (∀ d, A *ᵥ d ≠ b) ∧
      (A.transpose * A) *ᵥ ((A.transpose * A)⁻¹ *ᵥ (A.transpose *ᵥ b)) = A.transpose *ᵥ b ∧
      A *ᵥ ((A.transpose * A)⁻¹ *ᵥ (A.transpose *ᵥ b)) ≠ b := by
  intro A b
  have hAA : A.transpose * A = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun d hd => ?_, ?_, fun hd => ?_⟩
  · rw [loewner_rank_eq_card_iff_injective]
    intro d e hde
    funext i
    fin_cases i
    simpa [A, Matrix.mulVec, dotProduct] using congrFun hde 0
  · have := congrFun hd 1
    simp [A, b, Matrix.mulVec, dotProduct] at this
  · rw [hAA, inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
  · have := congrFun hd 1
    simp [A, b, Matrix.mulVec, dotProduct] at this

end Hayashi.SingleEquationGMM
