/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Hausman
import HAYPanelData.Nickell

/-!
# Review questions of §§5.1–5.2

Hayashi, *Econometrics* (2000), Review Questions 5.1.1–5.1.3 (p. 329) and 5.2.1–5.2.6
(pp. 336–337), and the reparameterisation (5.1.13)–(5.1.14) of Example 5.2 (p. 328).

Proved:
* **5.1.1**: the conditions of Proposition 4.7 hold (`review_5_1_1`, in `ErrorComponents`); the
  identification condition (5.1.4) is equivalent to the stacked selection matrix `H` having full
  column rank once `E(xᵢxᵢ')` is nonsingular (`review_5_1_1_ident`). Correction: it is not
  implied by the nonsingularity of `E(xᵢxᵢ')` alone — a regressor that appears both in `fᵢₘ` and
  in `bᵢ` makes `H` rank deficient (`review_5_1_1_counter`);
* **(5.1.13)–(5.1.14)** and **5.1.2**: two reparameterisations of the equation-specific
  intercepts reproduce the same regression functions (`eq_5_1_14`, `review_5_1_2`);
* **5.1.3**: with all three intercept dummies in `Fᵢ` the dummies sum to `1_M`, `QFᵢ` loses rank
  and (5.1.15) fails (`review_5_1_3`, `review_5_1_3_dummies`);
* **5.2.1**: the fixed-effects results need no orthogonality between `αᵢ` and `ηᵢ`
  (`review_5_2_1`);
* **5.2.2**: OLS on the pooled sample with one transformed equation dropped is not the
  fixed-effects estimator (`review_5_2_2`);
* **5.2.3**: the contemporaneous orthogonality `E(fᵢₘηᵢₘ) = 0` alone does not give consistency
  (the dynamic model of Analytical Exercise 4) (`review_5_2_3`);
* **5.2.4**: `E(η̃ᵢη̃ᵢ') = QΣQ` is singular (`review_5_2_4`);
* **5.2.5**: the conditions for consistent estimation of `E(η̃ᵢη̃ᵢ')` hold (`review_5_2_5`);
* **5.2.6**: without (5.1.8a) the random-effects (GLS) estimator converges to
  `δ + E(Zᵢ'Σ⁻¹Zᵢ)⁻¹E(Zᵢ'Σ⁻¹εᵢ)` (`review_5_2_6_a`); (5.1.8a) is sufficient for
  `E(Zᵢ'Σ⁻¹εᵢ) = 0` (`review_5_2_6_b`) but not necessary (`review_5_2_6_c`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-! ### Review Question 5.1.1 -/

omit [DecidableEq p] [DecidableEq q] [MeasurableSpace O] in
omit [Fintype ι] [DecidableEq ι] in
/-- Hayashi, **Review Question 5.1.1** (p. 329), identification: with `E(xᵢxᵢ')` nonsingular,
(5.1.4) holds if and only if the stacked `H = (D₁', …, D_M')'`, `Dₘ = [Aₘ ⋮ B]`, has full column
rank (`Σ_xz = (I_M ⊗ E(xᵢxᵢ'))H`, (5.A.14)). -/
theorem review_5_1_1_ident [Finite ι] {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (hxx : (sigmaXX P (ecX xO X)).det ≠ 0)
    (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) :
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X) (ecZ A B xO X) ↔
      (ecH A B).rank = Fintype.card (p ⊕ q) := by
  have := Fintype.ofFinite ι
  classical
  rw [Assumption44', haus_Sxz_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _
    (idn_kron_one_det hxx)]

/-- Correction to Review Question 5.1.1: the nonsingularity of `E(xᵢxᵢ')` does not by itself
give (5.1.4). With one regressor `xᵢ` that is both the time-varying `fᵢₘ = xᵢ` and the common
`bᵢ = xᵢ`, the two columns of `H` coincide and `H` has rank `1 < 2`. -/
theorem review_5_1_1_counter :
    (ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank ≠
      Fintype.card (Fin 1 ⊕ Fin 1) := by
  rw [Ne, loewner_rank_eq_card_iff_injective]
  intro hinj
  have h0 : ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim (fun _ => 1) (fun _ => -1) =
      ecH (fun _ : Fin 2 => (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0 := by
    ext r
    simp [ecH, ecAst, ecBst, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have := congrFun (hinj h0) (Sum.inl 0)
  simp at this

/-! ### (5.1.13)–(5.1.14) and Review Questions 5.1.2–5.1.3 -/

/-- Hayashi, **(5.1.13)–(5.1.14)**, p. 328: in Example 5.2 (`yᵢₘ = φₘ + βSᵢₘ + γIQᵢ + …`), the
reparameterisation `Fᵢ = [[1, 0, S69], [0, 1, S80], [0, 0, S82]]`, `bᵢ = (1, IQᵢ)'`,
`β = (φ₁ − φ₃, φ₂ − φ₃, β)'`, `γ = (φ₃, γ)'` reproduces the regression functions. -/
theorem eq_5_1_14 (S69 S80 S82 IQ φ₁ φ₂ φ₃ β γ : ℝ) :
    !![1, 0, S69; 0, 1, S80; 0, 0, S82] *ᵥ ![φ₁ - φ₃, φ₂ - φ₃, β] +
        (fun _ => ![1, IQ] ⬝ᵥ ![φ₃, γ]) =
      ![φ₁ + β * S69 + γ * IQ, φ₂ + β * S80 + γ * IQ, φ₃ + β * S82 + γ * IQ] := by
  ext m
  fin_cases m <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-- Hayashi, **Review Question 5.1.2** (p. 329): with `Fᵢ = [[0, 0, S69], [1, 0, S80],
[0, 1, S82]]`, take `bᵢ = (1, IQᵢ)'` and `δ = (β', γ')'` with `β = (φ₂ − φ₁, φ₃ − φ₁, β)'`,
`γ = (φ₁, γ)'`. -/
theorem review_5_1_2 (S69 S80 S82 IQ φ₁ φ₂ φ₃ β γ : ℝ) :
    !![0, 0, S69; 1, 0, S80; 0, 1, S82] *ᵥ ![φ₂ - φ₁, φ₃ - φ₁, β] +
        (fun _ => ![1, IQ] ⬝ᵥ ![φ₁, γ]) =
      ![φ₁ + β * S69 + γ * IQ, φ₂ + β * S80 + γ * IQ, φ₃ + β * S82 + γ * IQ] := by
  ext m
  fin_cases m <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-- Hayashi, **Review Question 5.1.3** (p. 329), algebra: without reparameterisation,
`Fᵢ = [I₃ ⋮ Sᵢ]`; the three dummy columns sum to `1₃`, so `QFᵢ(1, 1, 1, 0)' = Q1₃ = 0`. -/
theorem review_5_1_3_dummies (S69 S80 S82 : ℝ) :
    (withinQ (Fin 3) * !![1, 0, 0, S69; 0, 1, 0, S80; 0, 0, 1, S82]) *ᵥ ![1, 1, 1, 0] = 0 := by
  rw [← Matrix.mulVec_mulVec]
  have e : !![(1 : ℝ), 0, 0, S69; 0, 1, 0, S80; 0, 0, 1, S82] *ᵥ ![1, 1, 1, 0] =
      fun _ => 1 := by
    ext m
    fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [e, within_Q_mulVec_one]

omit [DecidableEq k] [DecidableEq p] [MeasurableSpace O] in
/-- Hayashi, **Review Question 5.1.3** (p. 329): if some nonzero combination `Fᵢv` of the columns
of `Fᵢ` is constant across `m` (e.g. the three intercept dummies of Example 5.2), then
`E(QFᵢ ⊗ xᵢ)v = 0` and (5.1.15) is not satisfied. -/
theorem review_5_1_3 [Nonempty ι] {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) {v : p → ℝ} (hv : v ≠ 0)
    (c : O → ℝ) (hF : ∀ o, ecF A (xO o) *ᵥ v = fun _ => c o) : ¬ FEIdent P xO X A := by
  rw [FEIdent, loewner_rank_eq_card_iff_injective]
  intro hinj
  refine hv (hinj ?_)
  rw [Matrix.mulVec_zero]
  ext ⟨m, j⟩
  have hi : ∀ a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * xO (X 0 ω) j) P := fun a =>
    (prop_memLp_Ft hx A m a).integrable_mul (lln_memLp_two_coord hx j)
  have e : (ecQFx P xO X A *ᵥ v) ⟨m, j⟩ =
      ∫ ω, (ecFt A (xO (X 0 ω)) *ᵥ v) m * xO (X 0 ω) j ∂P := by
    have hi' : ∀ a, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * v a * xO (X 0 ω) j) P :=
      fun a => ((hi a).mul_const (v a)).congr (ae_of_all _ fun ω => by simp only; ring)
    simp only [Matrix.mulVec, dotProduct, ecQFx, Matrix.of_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun a _ => hi' a]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)
  have hz : ∀ ω, (ecFt A (xO (X 0 ω)) *ᵥ v) m = 0 := fun ω => by
    rw [ecFt, ← Matrix.mulVec_mulVec, hF]
    have := within_Q_mulVec_one (ι := ι)
    have h2 : (fun _ : ι => c (X 0 ω)) = c (X 0 ω) • fun _ => (1 : ℝ) := by
      funext; simp
    rw [h2, Matrix.mulVec_smul, this, smul_zero]
    rfl
  rw [e]
  simp [hz]

/-! ### Review Questions 5.2.1–5.2.6 -/

omit [DecidableEq q] in
/-- Hayashi, **Review Question 5.2.1** (p. 336): no orthogonality between `αᵢ` and `ηᵢ` is
needed. The hypotheses of Proposition 5.3 (`FEModel`) restrict `αᵢ` only through
`E(αᵢ²) < ∞`; under them the fixed-effects estimator is consistent (`prop_5_3_a`). -/
theorem review_5_2_1 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    TendstoInMeasure P (ecFE yO xO A X) atTop (fun _ => β) :=
  (prop_5_3_a h).1

/-- Hayashi, **Review Question 5.2.2** (p. 336): dropping one transformed equation changes the
estimator. With `M = 3`, one group, `Fᵢ = (1, 0, 0)'` and `yᵢ = (0, 1, 0)'`, the fixed-effects
estimate is `−1/2` while OLS on the first two transformed equations gives `−4/5`. -/
theorem review_5_2_2 :
    let Ft := withinQ (Fin 3) *ᵥ ![(1 : ℝ), 0, 0]
    let yt := withinQ (Fin 3) *ᵥ ![(0 : ℝ), 1, 0]
    (∑ m, Ft m * yt m) / (∑ m, Ft m ^ 2) = -1 / 2 ∧
      (Ft 0 * yt 0 + Ft 1 * yt 1) / (Ft 0 ^ 2 + Ft 1 ^ 2) = -4 / 5 := by
  simp only [Matrix.mulVec, dotProduct, within_Q_apply, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Hayashi, **Review Question 5.2.3** (p. 337): (5.2.6) for `m = h` only does not give
consistency. In the dynamic model of Analytical Exercise 4 (`fᵢₘ = yᵢ,ₘ₋₁`), the contemporaneous
orthogonality `E(fᵢₘηᵢₘ) = E(yᵢ,ₘ₋₁ηᵢₘ) = 0` holds for every `m ≥ 1` (`exercise_5_4_b`), yet the
fixed-effects estimator is inconsistent (`exercise_5_4_d`). -/
theorem review_5_2_3 {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m : ℕ) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (m + 1) ω ∂P = 0 :=
  exercise_5_4_b hY0 hα hη hαη hy0η hηη (Nat.lt_succ_self m)

/-- Hayashi, **Review Question 5.2.4** (p. 337): `E(η̃ᵢη̃ᵢ') = QΣQ` is singular, since `Q1_M = 0`.
(Nevertheless `E[F̃ᵢ'E(η̃ᵢη̃ᵢ')F̃ᵢ]` and `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)` are nonsingular: `exercise_5_5_b`,
`exercise_5_7_b`.) -/
theorem review_5_2_4 [Nonempty ι] (σ : Matrix ι ι ℝ) :
    (withinQ ι * σ * withinQ ι).det = 0 := by
  have hQ : (withinQ ι).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary ι),
      within_Q_mulVec_one⟩
  rw [Matrix.det_mul, Matrix.det_mul, hQ, mul_zero]

omit [DecidableEq q] in
/-- Hayashi, **Review Question 5.2.5** (p. 337): in the error-components model the moments
`E(f̃ᵢₘₐf̃ᵢₕᵦ)` are finite (`f̃ᵢₘ` is a linear transformation of `xᵢ`), and (5.2.9) is consistent
for `E(η̃ᵢη̃ᵢ')`. -/
theorem review_5_2_5 [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ} {A : ι → Matrix k p ℝ}
    {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    (h : FEModel P X yO xO αO A B β γ) :
    (∀ m a h' b, Integrable (fun ω => ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h' b) P) ∧
    PlimMat P (feVhat (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω)))
      (feV P (ecEt yO xO αO A B β γ) X) := by
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable h
  refine ⟨hFF, ?_⟩
  have hV := feasy_plim_Vhat h.iid (prop_measurable_Ft h.meas_x A)
    (prop_measurable_Et h.meas_y h.meas_x h.meas_α A B β γ) hFF hFe hee (eq_5_2_10 h)
    (prop_feA_det h) β
  have hyt : (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) =
      fun i ω => withinQ ι *ᵥ yO (X i ω) := by
    funext i ω; exact (prop_Qy yO xO αO A B β γ (X i ω)).symm
  rwa [hyt] at hV

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.2.6** (p. 337), the hint: with `Σ` known (`Σ⁻¹ = L'L`), the
random-effects estimator is the GLS estimator `(ΣZᵢ'Σ⁻¹Zᵢ)⁻¹ΣZᵢ'Σ⁻¹yᵢ`, the least-squares
estimator on `(LZᵢ, Lyᵢ)`; without (5.1.8a),
`plim δ̂_RE − δ = E(Zᵢ'Σ⁻¹Zᵢ)⁻¹E(Zᵢ'Σ⁻¹εᵢ)`. -/
theorem review_5_2_6_a {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {ZO : O → Matrix ι p ℝ} (hZ : Measurable ZO) {eO : O → ι → ℝ}
    (he : Measurable eO) (L : Matrix ι ι ℝ)
    (hZZ : ∀ m a b, Integrable (fun ω => (L * ZO (X 0 ω)) m a * (L * ZO (X 0 ω)) m b) P)
    (hZe : ∀ m a, Integrable (fun ω => (L * ZO (X 0 ω)) m a * (L *ᵥ eO (X 0 ω)) m) P)
    (hA : (feA P (fun o => L * ZO o) X).det ≠ 0) (δ : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => L * ZO (X i ω))
      (fun i ω => L *ᵥ (ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω)))) atTop
      (fun _ => δ + mulVecE (feA P (fun o => L * ZO o) X)⁻¹
        (∫ ω, feFv (L * ZO (X 0 ω)) (L *ᵥ eO (X 0 ω)) ∂P)) ∧
    (∀ o, (L * ZO o)ᵀ * (L * ZO o) = (ZO o)ᵀ * (Lᵀ * L) * ZO o) ∧
    (∀ o, feFv (L * ZO o) (L *ᵥ eO o) = WithLp.toLp 2 ((ZO o)ᵀ *ᵥ ((Lᵀ * L) *ᵥ eO o))) := by
  have hm : Measurable fun o => L * ZO o :=
    Measurable.of_eval_matrix _ fun m a => by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul hZ.eval_matrix
  have hem : Measurable fun o => L *ᵥ eO o := feasy_measurable_mulVec measurable_const he
  refine ⟨?_, fun o => ?_, fun o => ?_⟩
  · have hyt : (fun i ω => L *ᵥ (ZO (X i ω) *ᵥ δ.ofLp + eO (X i ω))) =
        fun i ω => (L * ZO (X i ω)) *ᵥ δ.ofLp + L *ᵥ eO (X i ω) := by
      funext i ω; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [hyt]
    exact nickell_plim_bias hX hm hem hZZ hZe hA δ
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [feFv, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): with no common regressors (`zᵢₘ = fᵢₘ = Aₘ'xᵢ`),
(5.1.8a) `E(xᵢαᵢ) = 0` and (5.1.8b) `E(xᵢηᵢₕ) = 0` make `E(Zᵢ'Wεᵢ) = 0` for every `W`, in
particular for `W = Σ⁻¹`: (5.1.8a) is sufficient. -/
theorem review_5_2_6_b {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    {α : Ω → ℝ} (hα : MemLp α 2 P) {η : Ω → ι → ℝ} (hη : ∀ m, MemLp (fun ω => η ω m) 2 P)
    (h8a : ∀ j, ∫ ω, x ω j * α ω ∂P = 0) (h8b : ∀ h j, ∫ ω, x ω j * η ω h ∂P = 0)
    (A : ι → Matrix k p ℝ) (W : Matrix ι ι ℝ) (a : p) :
    ∫ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a ∂P = 0 := by
  have hxj : ∀ j, MemLp (fun ω => x ω j) 2 P := lln_memLp_two_coord hx
  have hi : ∀ m h j, Integrable (fun ω => A m j a * W m h * (x ω j * (α ω + η ω h))) P :=
    fun m h j => ((((hxj j).integrable_mul hα).add ((hxj j).integrable_mul (hη h))).const_mul
      (A m j a * W m h)).congr (ae_of_all _ fun ω => by
        simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have e : ∀ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a =
      ∑ m, ∑ j, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) := fun ω => by
    simp only [ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_eq_zero fun h _ => ?_
  have h0 : ∫ ω, x ω j * (α ω + η ω h) ∂P = 0 := by
    simp only [mul_add]
    rw [integral_add (f := fun ω => x ω j * α ω) (g := fun ω => x ω j * η ω h)
      ((hxj j).integrable_mul hα) ((hxj j).integrable_mul (hη h)), h8a, h8b, add_zero]
  rw [integral_const_mul, h0, mul_zero]

omit [DecidableEq ι] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): (5.1.8a) is not necessary. Under (5.1.8b),
`E(Zᵢ'Wεᵢ) = Σₘ (W1_M)ₘE(zᵢₘαᵢ)` depends on the `E(zᵢₘαᵢ)` only through one linear
combination; with `M ≥ 2` there are `cₘ = E(zᵢₘₐαᵢ)` not all zero with `Σₘ(W1_M)ₘcₘ = 0`. So
the Hausman test is a test of `E(Zᵢ'Σ⁻¹εᵢ) = 0`, not of (5.1.8a). -/
theorem review_5_2_6_c (hM : 2 ≤ Fintype.card ι) (W : Matrix ι ι ℝ) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ ∑ m, (W *ᵥ fun _ => (1 : ℝ)) m * c m = 0 := by
  classical
  set w : ι → ℝ := W *ᵥ fun _ => (1 : ℝ)
  obtain ⟨m₀, m₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  by_cases hw : w m₁ = 0
  · refine ⟨Pi.single m₁ 1, fun h => by simpa using congrFun h m₁, ?_⟩
    simp [Pi.single_apply, hw]
  · refine ⟨Pi.single m₀ (w m₁) - Pi.single m₁ (w m₀), fun h => hw ?_, ?_⟩
    · have := congrFun h m₀
      simpa [Pi.single_apply, hne] using this
    · simp only [Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Review Question 5.2.6** (p. 337): under (5.1.8b),
`E(Zᵢ'Wεᵢ)ₐ = Σₘ (W1_M)ₘE(zᵢₘₐαᵢ)` (`εᵢ = 1_Mαᵢ + ηᵢ`). -/
theorem review_5_2_6_d {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    {α : Ω → ℝ} (hα : MemLp α 2 P) {η : Ω → ι → ℝ} (hη : ∀ m, MemLp (fun ω => η ω m) 2 P)
    (h8b : ∀ h j, ∫ ω, x ω j * η ω h ∂P = 0) (A : ι → Matrix k p ℝ) (W : Matrix ι ι ℝ)
    (a : p) :
    ∫ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a ∂P =
      ∑ m, (W *ᵥ fun _ => (1 : ℝ)) m * ∫ ω, ecF A (x ω) m a * α ω ∂P := by
  have hxj : ∀ j, MemLp (fun ω => x ω j) 2 P := lln_memLp_two_coord hx
  have hi : ∀ m h j, Integrable (fun ω => A m j a * W m h * (x ω j * (α ω + η ω h))) P :=
    fun m h j => ((((hxj j).integrable_mul hα).add ((hxj j).integrable_mul (hη h))).const_mul
      (A m j a * W m h)).congr (ae_of_all _ fun ω => by
        simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have e : ∀ ω, ((ecF A (x ω))ᵀ *ᵥ (W *ᵥ fun h => α ω + η ω h)) a =
      ∑ m, ∑ j, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) := fun ω => by
    simp only [ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
  have hfa : ∀ m, ∫ ω, ecF A (x ω) m a * α ω ∂P = ∑ j, A m j a * ∫ ω, x ω j * α ω ∂P :=
    fun m => by
      simp only [ecF, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => ((hxj j).integrable_mul hα).const_mul (A m j a) |>.congr
        (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [e, hfa]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun h _ => hi m h j]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hi m h j]
  have hh : ∀ j, ∫ ω, ∑ h, A m j a * W m h * (x ω j * (α ω + η ω h)) ∂P =
      (∑ h, W m h) * (A m j a * ∫ ω, x ω j * α ω ∂P) := fun j => by
    rw [integral_finsetSum _ fun h _ => hi m h j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h0 : ∫ ω, x ω j * (α ω + η ω h) ∂P = ∫ ω, x ω j * α ω ∂P := by
      simp only [mul_add]
      rw [integral_add (f := fun ω => x ω j * α ω) (g := fun ω => x ω j * η ω h)
        ((hxj j).integrable_mul hα) ((hxj j).integrable_mul (hη h)), h8b, add_zero]
    rw [integral_const_mul, h0]
    ring
  simp only [hh, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]

end Hayashi.PanelData
